// ============================================================================
//  ntg_core.hpp — محرك NTgCalls لأداة Aflatoon (C++17 خالص، بدون أي ObjC)
//  يجمع من المشروعين اللذين رُفعا:
//   • ntgcalls : مصدر EXTERNAL (إطارات PCM خام)، RTMP، اتصال مجموعات عبر الجسر،
//                حالة الاتصال، CPU، Ping، البروتوكول، الأجهزة، مراقبة الاستقبال
//   • tgcalls  : مصدر Raw بإطارات 10ms، مصادر File/FFmpeg، كتم/إيقاف مؤقت/مستوى الصوت،
//                كشف الكلام (VAD)، ومنطق «الجسر» لانضمام/مغادرة المحادثة الصوتية عبر Pyrogram
//  القيم الافتراضية للتأخير مستلهمة من ثوابت مكتبة Telegram المرفوعة:
//   jitter أدنى 50ms (Balanced) ، ptime 120ms (Stable) ، إطار 10ms (Raw device)
//  عند DS_HAS_NTGCALLS=0 يبقى المحرك كاملاً عدا الجلسة (تُرجع «غير مرتبطة»).
// ============================================================================
#pragma once
#ifndef DS_HAS_NTGCALLS
#define DS_HAS_NTGCALLS 0
#endif

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <condition_variable>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <functional>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
#include <sys/socket.h>
#include <unistd.h>

#if DS_HAS_NTGCALLS
#include "ntgcalls.h"
#endif

namespace dsntg {

constexpr int kRate  = 48000;            // معدل العينة المرسَل إلى NTgCalls
constexpr int kFrame = 480;              // 10ms @ 48k (نفس إطار RawAudioDevice في tgcalls)
constexpr int kRingCap = kRate;          // ثانية واحدة كحد أقصى للمخزن

inline int64_t nowMs() {
    using namespace std::chrono;
    return duration_cast<milliseconds>(system_clock::now().time_since_epoch()).count();
}

inline float softLimit(float x) {        // نفس ليميتر الأداة: tanh فوق 0.85
    float a = std::fabs(x);
    if (a <= 0.85f) return x;
    float y = 0.85f + 0.15f * std::tanh((a - 0.85f) / 0.15f);
    return x < 0 ? -y : y;
}

inline int16_t toS16(float x) {
    float v = x * 32767.0f;
    if (v > 32767.0f) v = 32767.0f;
    if (v < -32768.0f) v = -32768.0f;
    return (int16_t)std::lrintf(v);
}

// ---------------------------------------------------------------- دوال الشبكة «الحقيقية»
// الأداة تخطف connect/getaddrinfo (بروكسي + قواعد DNS). سوكت الجسر يجب أن يتجاوزها فيذهب مباشرة للشبكة
// المحلية؛ Tweak.xm يضبط المؤشرين على orig_connect/orig_getaddrinfo قبل أول استخدام.
using ConnectFn = int (*)(int, const struct sockaddr*, socklen_t);
using GaiFn = int (*)(const char*, const char*, const struct addrinfo*, struct addrinfo**);
inline ConnectFn& realConnect() { static ConnectFn f = &::connect; return f; }
inline GaiFn& realGai() { static GaiFn f = &::getaddrinfo; return f; }

// ---------------------------------------------------------------- Base64 (للجسر)
inline std::string b64enc(const std::string& in) {
    static const char* T = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    std::string o; o.reserve(((in.size() + 2) / 3) * 4);
    size_t i = 0;
    while (i + 2 < in.size()) {
        uint32_t v = ((uint8_t)in[i] << 16) | ((uint8_t)in[i + 1] << 8) | (uint8_t)in[i + 2];
        o += T[(v >> 18) & 63]; o += T[(v >> 12) & 63]; o += T[(v >> 6) & 63]; o += T[v & 63];
        i += 3;
    }
    if (i + 1 == in.size()) {
        uint32_t v = (uint8_t)in[i] << 16;
        o += T[(v >> 18) & 63]; o += T[(v >> 12) & 63]; o += "==";
    } else if (i + 2 == in.size()) {
        uint32_t v = ((uint8_t)in[i] << 16) | ((uint8_t)in[i + 1] << 8);
        o += T[(v >> 18) & 63]; o += T[(v >> 12) & 63]; o += T[(v >> 6) & 63]; o += '=';
    }
    return o;
}

inline bool b64dec(const std::string& in, std::string& out) {
    out.clear();
    uint32_t acc = 0; int bits = 0;
    for (char c : in) {
        int v;
        if (c >= 'A' && c <= 'Z') v = c - 'A';
        else if (c >= 'a' && c <= 'z') v = c - 'a' + 26;
        else if (c >= '0' && c <= '9') v = c - '0' + 52;
        else if (c == '+') v = 62;
        else if (c == '/') v = 63;
        else if (c == '=') break;
        else if (c == '\r' || c == '\n' || c == ' ') continue;
        else return false;
        acc = (acc << 6) | (uint32_t)v; bits += 6;
        if (bits >= 8) { bits -= 8; out += (char)((acc >> bits) & 0xFF); }
    }
    return true;
}

// ---------------------------------------------------------------- الإعدادات المسبقة للتأخير
// paced=false: يُرسَل فور وصول الإطار (أقل تأخير).  paced=true: مخزن جتر على جهة الإرسال
// بإيقاع ثابت 10ms (يمتص تكتلات المصدر مقابل تأخير ثابت = prebuf).
struct Preset { const char* name; bool paced; int prebuf; int maxQ; };
inline const Preset& preset(int i) {
    static const Preset P[4] = {
        { "فوري",    false, 0,  4  },   // 10ms إطار، بلا مخزن
        { "منخفض",   true,  2,  8  },   // ≈20ms
        { "متوازن",  true,  5,  16 },   // ≈50ms (مثل jitter الأدنى في مكتبة Telegram)
        { "ثابت",    true,  12, 40 },   // ≈120ms (مثل ptime المجموعات)
    };
    return P[i < 0 ? 0 : (i > 3 ? 3 : i)];
}

// ================================================================ Engine: المخزن + المعالجة + VAD
class Engine {
public:
    using Sink = std::function<bool(const int16_t*, size_t)>;
    struct Stats {
        uint64_t fedSamples = 0, sentFrames = 0, droppedFrames = 0, underruns = 0, sinkFail = 0;
        float levelDb = -120.f; bool speaking = false; int queueMs = 0; uint32_t maxSendUs = 0;
    };

    ~Engine() { stop(); }

    void configure(int presetIdx, float gain, bool gate) {
        presetIdx_.store(presetIdx); gain_.store(std::max(0.f, std::min(4.f, gain))); gate_.store(gate);
    }
    void setMuted(bool m) { muted_.store(m); }
    bool muted() const { return muted_.load(); }
    bool running() const { return run_.load(); }

    bool start(Sink s) {
        if (run_.load()) return false;
        { std::lock_guard<std::mutex> lk(m_); sink_ = std::move(s); head_ = 0; count_ = 0; rs_.reset(); }
        resetStats();
        run_.store(true);
        th_ = std::thread([this] { loop(); });
        return true;
    }

    void stop() {
        if (!run_.exchange(false)) { if (th_.joinable()) th_.join(); return; }
        cv_.notify_all();
        if (th_.joinable()) th_.join();
    }

    // يُستدعى من خيط الصوت (Agora). خفيف: إعادة تقطيع + إعادة تعيين معدل + دفع للمخزن.
    void feed(const int16_t* pcm, int n, int sr) {
        if (!run_.load(std::memory_order_relaxed) || !pcm || n <= 0 || sr < 4000 || sr > 192000) return;
        std::lock_guard<std::mutex> lk(m_);
        tmp_.clear();
        rs_.process(pcm, n, sr, tmp_);
        for (int16_t s : tmp_) {
            if (count_ == kRingCap) { head_ = (head_ + 1) % kRingCap; count_--; dropSamples_++; }
            ring_[(head_ + count_) % kRingCap] = s; count_++;
        }
        fed_ += (uint64_t)n;
        if (!preset(presetIdx_.load()).paced) cv_.notify_one();
    }

    Stats stats() const {
        Stats s;
        s.fedSamples = fed_.load(); s.sentFrames = sent_.load();
        s.droppedFrames = dropped_.load() + dropSamples_.load() / kFrame;
        s.underruns = under_.load(); s.sinkFail = fail_.load();
        s.levelDb = level_.load(); s.speaking = speaking_.load();
        s.queueMs = (int)(queuedSamples_.load() * 1000 / kRate); s.maxSendUs = maxUs_.load();
        return s;
    }

private:
    // مُعيد معدل خطّي متدفق (كافٍ للصوت البشري؛ 48k يمرّ بدون تغيير)
    struct Resampler {
        double pos = 0; int16_t prev = 0; bool have = false; int inRate = 0;
        void reset() { pos = 0; have = false; inRate = 0; }
        void process(const int16_t* in, int n, int sr, std::vector<int16_t>& out) {
            if (sr == kRate) { out.insert(out.end(), in, in + n); inRate = sr; have = false; pos = 0; return; }
            if (sr != inRate) { inRate = sr; pos = 0; have = false; }
            if (!have) { prev = in[0]; have = true; }
            const double step = (double)sr / (double)kRate;
            double p = pos;
            auto at = [&](long i) -> double { return i == 0 ? (double)prev : (double)in[i - 1]; };
            for (;;) {
                long i = (long)std::floor(p);
                if (i + 1 > n) break;
                double f = p - (double)i;
                double v = at(i) * (1.0 - f) + at(i + 1) * f;
                out.push_back((int16_t)std::lrint(v));
                p += step;
            }
            prev = in[n - 1];
            pos = p - (double)n;
        }
    };

    void resetStats() {
        fed_ = 0; sent_ = 0; dropped_ = 0; dropSamples_ = 0; under_ = 0; fail_ = 0;
        level_ = -120.f; speaking_ = false; queuedSamples_ = 0; maxUs_ = 0;
        gateG_ = 1.f; vadAbove_ = 0; vadHold_ = 0;
    }

    void trimLocked(int keepFrames) {                      // يسقط الأقدم حتى يبقى keepFrames
        int keep = std::max(0, keepFrames) * kFrame;
        if (count_ > keep) {
            int drop = count_ - keep; drop -= drop % kFrame;
            if (drop > 0) { head_ = (head_ + drop) % kRingCap; count_ -= drop; dropped_ += (uint64_t)(drop / kFrame); }
        }
    }
    void popLocked(int16_t* out) {
        for (int i = 0; i < kFrame; i++) out[i] = ring_[(head_ + i) % kRingCap];
        head_ = (head_ + kFrame) % kRingCap; count_ -= kFrame;
    }

    void emit(int16_t* fr) {
        // 1) مستوى + VAD قبل أي تعديل (مثل audioLevelsUpdated في tgcalls)
        double acc = 0; for (int i = 0; i < kFrame; i++) { double v = fr[i] / 32768.0; acc += v * v; }
        float db = (float)(10.0 * std::log10(acc / kFrame + 1e-12));
        level_.store(db);
        if (db > kVadDb) { if (vadAbove_ < 1000) vadAbove_++; if (vadAbove_ >= 2) vadHold_ = kVadHold; }
        else { vadAbove_ = 0; if (vadHold_ > 0) vadHold_--; }
        bool sp = vadHold_ > 0; speaking_.store(sp);
        // 2) كتم + مستوى + بوابة ضوضاء بمنحدر خطي داخل الإطار + ليميتر
        const float g = muted_.load() ? 0.f : gain_.load();
        const bool gateOn = gate_.load();
        const float tgt = (gateOn && !sp) ? 0.f : 1.f;
        const float g0 = gateOn ? gateG_ : 1.f, g1 = tgt; gateG_ = g1;
        for (int i = 0; i < kFrame; i++) {
            float gg = g0 + (g1 - g0) * ((float)(i + 1) / (float)kFrame);
            fr[i] = toS16(softLimit((fr[i] / 32768.0f) * g * gg));
        }
        // 3) الإرسال + قياس زمنه
        Sink s; { std::lock_guard<std::mutex> lk(m_); s = sink_; }
        if (!s) return;
        auto t0 = std::chrono::steady_clock::now();
        bool ok = s(fr, (size_t)kFrame);
        auto us = (uint32_t)std::chrono::duration_cast<std::chrono::microseconds>(std::chrono::steady_clock::now() - t0).count();
        if (us > maxUs_.load()) maxUs_.store(us);
        if (ok) sent_++; else fail_++;
    }

    void loop() {
#ifdef __APPLE__
        pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
        using clk = std::chrono::steady_clock;
        std::vector<int16_t> fr(kFrame);
        auto next = clk::now();
        bool primed = false;
        while (run_.load()) {
            const Preset& P = preset(presetIdx_.load());
            if (!P.paced) {
                std::unique_lock<std::mutex> lk(m_);
                cv_.wait_for(lk, std::chrono::milliseconds(20), [&] { return !run_.load() || count_ >= kFrame; });
                if (!run_.load()) break;
                while (count_ >= kFrame && run_.load()) {
                    if (count_ > P.maxQ * kFrame) trimLocked(1);   // سقف التأخير: يُفحص قبل كل إطار (مستقبِل بطيء)
                    popLocked(fr.data()); queuedSamples_.store(count_);
                    lk.unlock(); emit(fr.data()); lk.lock();
                }
                queuedSamples_.store(count_);
                primed = false; next = clk::now();
                continue;
            }
            next += std::chrono::milliseconds(10);
            auto now = clk::now();
            if (next < now - std::chrono::milliseconds(50)) next = now;   // تأخرنا كثيراً: أعد المزامنة
            std::this_thread::sleep_until(next);
            std::unique_lock<std::mutex> lk(m_);
            int frames = count_ / kFrame;
            if (!primed) { if (frames >= std::max(1, P.prebuf)) primed = true; else { queuedSamples_.store(count_); continue; } }
            if (frames > P.prebuf + 3 || frames > P.maxQ) { trimLocked(P.prebuf + 1); frames = count_ / kFrame; }
            if (frames <= 0) { under_++; primed = false; queuedSamples_.store(count_); continue; }
            popLocked(fr.data()); queuedSamples_.store(count_);
            lk.unlock(); emit(fr.data());
        }
    }

    static constexpr float kVadDb = -48.f;   // عتبة الكلام
    static constexpr int   kVadHold = 25;    // 250ms بعد آخر صوت

    std::atomic<bool> run_{false};
    std::atomic<int> presetIdx_{1};
    std::atomic<float> gain_{1.f};
    std::atomic<bool> gate_{false}, muted_{false};
    mutable std::mutex m_;
    std::condition_variable cv_;
    std::thread th_;
    Sink sink_;
    std::vector<int16_t> ring_ = std::vector<int16_t>(kRingCap);
    int head_ = 0, count_ = 0;
    std::vector<int16_t> tmp_;
    Resampler rs_;
    float gateG_ = 1.f; int vadAbove_ = 0, vadHold_ = 0;
    std::atomic<uint64_t> fed_{0}, sent_{0}, dropped_{0}, dropSamples_{0}, under_{0}, fail_{0};
    std::atomic<float> level_{-120.f};
    std::atomic<bool> speaking_{false};
    std::atomic<int> queuedSamples_{0};
    std::atomic<uint32_t> maxUs_{0};
};

// ================================================================ Link: عميل TCP للجسر (أسطر نصية)
// بروتوكول الأسطر:  CMD arg1 arg2 …  (النصوص الحرة بـ Base64)
//  الأداة→الجسر : HELLO 1 | JOIN <chat> <payload> | LEAVE | MUTE 0/1 | PING <n>
//  الجسر→الأداة : HELLO 1 <name> | PARAMS <b64> | OK | ERR <b64> | STATE <b64> | PONG <n>
class Link {
public:
    using LineCb = std::function<void(const std::string&)>;
    ~Link() { close(); }

    bool open(const std::string& addr, int timeoutMs, LineCb onLine, std::string& err) {
        close();
        auto c = addr.rfind(':');
        if (c == std::string::npos || c == 0 || c + 1 >= addr.size()) { err = "عنوان الجسر يجب أن يكون host:port"; return false; }
        std::string host = addr.substr(0, c), port = addr.substr(c + 1);
        struct addrinfo hints; std::memset(&hints, 0, sizeof hints);
        hints.ai_family = AF_UNSPEC; hints.ai_socktype = SOCK_STREAM;
        struct addrinfo* res = nullptr;
        if (realGai()(host.c_str(), port.c_str(), &hints, &res) != 0 || !res) { err = "تعذّر حلّ عنوان الجسر"; return false; }
        int fd = -1;
        for (auto* p = res; p; p = p->ai_next) {
            fd = ::socket(p->ai_family, p->ai_socktype, p->ai_protocol);
            if (fd < 0) continue;
            int fl = fcntl(fd, F_GETFL, 0); fcntl(fd, F_SETFL, fl | O_NONBLOCK);
            int r = realConnect()(fd, p->ai_addr, p->ai_addrlen);
            if (r != 0 && errno == EINPROGRESS) {
                struct pollfd pf = { fd, POLLOUT, 0 };
                if (poll(&pf, 1, timeoutMs) == 1) {
                    int e = 0; socklen_t l = sizeof e; getsockopt(fd, SOL_SOCKET, SO_ERROR, &e, &l);
                    r = e == 0 ? 0 : -1;
                } else r = -1;
            }
            if (r == 0) break;
            ::close(fd); fd = -1;
        }
        freeaddrinfo(res);
        if (fd < 0) { err = "تعذّر الاتصال بالجسر (" + addr + ")"; return false; }
        int one = 1;
        setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
#ifdef SO_NOSIGPIPE
        setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one);
#endif
        fd_ = fd; onLine_ = std::move(onLine); run_.store(true);
        rd_ = std::thread([this] { readLoop(); });
        return true;
    }

    bool send(const std::string& line) {
        std::lock_guard<std::mutex> lk(wm_);
        if (fd_ < 0) return false;
        std::string s = line + "\n"; size_t off = 0;
        while (off < s.size()) {
#ifdef MSG_NOSIGNAL
            ssize_t n = ::send(fd_, s.data() + off, s.size() - off, MSG_NOSIGNAL);
#else
            ssize_t n = ::send(fd_, s.data() + off, s.size() - off, 0);
#endif
            if (n < 0) { if (errno == EAGAIN || errno == EINTR) { struct pollfd pf = { fd_, POLLOUT, 0 }; poll(&pf, 1, 200); continue; } return false; }
