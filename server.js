/* =====================================================================
   NOXBALL MAÇ SUNUCUSU  (Render)   v2.9
   - SADECE maçı yönetir: fizik, skor, geri sayım, gol, bitiş. Hesap/kupa/eşleşme YOKTUR (hepsi Hugging Face'te).
   - Hugging Face oyuncuları eşleyince her oyuncuya İMZALI BİR BİLET verir (HMAC, MAC_SECRET ile).
   - Maç bitince sonuç, imzalı bir HTTP isteğiyle Hugging Face'e bildirilir.
   v2.9: BOTLAR YAVAŞLATILDI (hız 6.0->4.5, topu daha geç görür, daha çok dalgın/ıska) • çarpan aralığı 0.88..1.12 • yeni karakterler c4 c5 r4 l4 l5.
   v2.8: KARAKTER İSTATİSTİKLERİ. Bilette oyuncunun karakteri (ko) gelir; her diskin
         BÜYÜKLÜĞÜ (yarıçap), HIZI (üst hız sınırı + yumuşatma) ve ŞUT GÜCÜ (topa vuruş hızı) buna göre ayarlanır.
         Her istatistik 0-100; çarpan 0.92 .. 1.08 (50 = standart). KSTAT tablosu oyun.html'deki ile AYNI olmalıdır.
         Disk hız sınırı: KSTAT_HIZ_TAVAN (1v1 ölçeğinde hız 50 iken adım başına 14 birim). Beğenmezsen yalnızca bu sayıyı değiştir (oyun.html'de de!).
   v2.7: HIZLI KAYDIRMADA TOPUN İÇİNDEN GEÇME HATASI düzeltildi (yol üzeri çarpışma). Bot ZEKASI düşürüldü (hız aynı): topu gecikmeli görür, hızı yanlış tahmin eder, ara sıra dalgınlaşır, nişanı bozuk, kaleci kayık durur. Takım modlarında saha DİKEYDE neredeyse 1v1 kadar (top yetişir), YATAYDA biraz geniş (2v2: x1.35, 3v3: x1.75). Kale yatay genişlemeye göre ayarlandı.
         İstemcide yalnızca yatay, yumuşak kamera var. ZW / ZH / DK / KH değerleri oyun.html'deki TAKIM_FW / TAKIM_FH / TAKIM_DK / TAKIM_GK ile AYNI olmalıdır.
   v2.5: yarı saha kuralı 5 sn -> 8 sn.
   v2.4: bot biraz daha yavaş • takım arkadaşı insan topa yakınsa bot topa atlamaz.
   v2.3: bot yavaşlatıldı • bot duvar sıkışması kırıcı (rastgele geri çekilme).
   v2.2: SANTRA (rakip diskler santra çemberini geçemez) • YARI SAHA KURALI • botun duvardaki topa vuruşu.
   v2.1: takım modları • "vurdum ama top gitmedi" duvar kayma düzeltmesi • bot zekası yeniden yazıldı.
   Biletteki  m: 2|3  takım boyutu (2v2 / 3v3), s = takım içi sıra (0..m-1). m yoksa 1v1.  ko = karakter kimliği (c1..s1, boş = standart).
   Roller: 1v1 a,b | 2v2 mavi=a,b kırmızı=c,d | 3v3 mavi=a,b,c kırmızı=d,e,f | bot maçı: insanlar a,b,c...
   v3.0: ETKİNLİK MODLARI (büyük kafa / buz saha / 2x hız). Biletteki dm alanından okunur; index.html ile birlikte güncellenmeli.
   Ortam değişkenleri: MAC_SECRET, HF_URL, PORT
   ===================================================================== */
'use strict';
const http = require('http');
const crypto = require('crypto');
const zlib = require('zlib');
const { WebSocketServer } = require('ws');

const PORT = +process.env.PORT || 10000;
const SECRET = process.env.MAC_SECRET || '';
const HF_URL = (process.env.HF_URL || '').replace(/\/+$/, '');
if (!SECRET) console.warn('[UYARI] MAC_SECRET tanımlı değil: hiçbir oyuncu odaya alınmaz.');
if (!HF_URL) console.warn('[UYARI] HF_URL tanımlı değil: maç sonuçları Hugging Face\'e iletilemez.');

/* ---------------- Oyun sabitleri (oyun.html ile aynı olmalı) ---------------- */
const STEP = 1000 / 60;
/* ===== NOXBALL FİZİĞİ (joystick + şut + güçlü şut + koşu) — index.html ve render-server.js içinde AYNIDIR ===== */
const NF = (function () {
    // HaxBall modeli: az ivme + az sürtünme (kayma/ağırlık hissi), top hafif, vuruş sabit itme ekler
    const R = 15, BR = 9.5, A = { azami: 2.12, takip: 0.55, atilSon: 0.955, sut: 5, guclu: 8, bekleme: 240, tavan: 14, atil: 4.4, atilBek: 120, xs: 13, xk: 1.2, sutTavan: 10.5, sert: 5.5, menzil: 6, sekme: 0.45, agir: 0.08, itis: 0.6, yumusak: 0.12, itisTavan: 3.6 };
    const kis = (v, a, b) => v < a ? a : v > b ? b : v;
    const SIFIR = () => ({ sbek: 0, bek: 0, sp: false, o1: false, o2: false, u1: false, u2: false, xa: 0, xt: 0, kt: 0, ss: 0, k1p: 0, k2p: 0, up: 0, gw: 0, gs: 0, t1: 0, t2: 0 });
    function hazirla(d) { if (d.sbek === undefined) Object.assign(d, SIFIR()); if (!d.gir) d.gir = { x: 0, y: 0, b: 0 }; return d; }
    function sifirla(d) { Object.assign(d, SIFIR()); d.gir = { x: 0, y: 0, b: 0 }; }
    function carp(a, b, ka, kb, e) {   // a-b daire çarpışması (ka, kb: ters kütle)
        const dx = b.x - a.x, dy = b.y - a.y, m = Math.hypot(dx, dy), mn = a.r + b.r;
        if (m >= mn) return false;
        const nx = m > 1e-4 ? dx / m : 0, ny = m > 1e-4 ? dy / m : 1, t = ka + kb, ic = mn - m;
        a.x -= nx * ic * ka / t; a.y -= ny * ic * ka / t; b.x += nx * ic * kb / t; b.y += ny * ic * kb / t;
        const v = (b.vx - a.vx) * nx + (b.vy - a.vy) * ny;
        if (v < 0) { const j = -(1 + e) * v / t; a.vx -= nx * j * ka; a.vy -= ny * j * ka; b.vx += nx * j * kb; b.vy += ny * j * kb; }
        return true;
    }
    /* oyuncu–top: top oyuncuyu neredeyse hiç itemez (A.agir). Durgun/yavaş topa dokununca top oyuncunun hızından biraz hızlı açılır (yapışmaz, koşu hızıyla orantılı);
       sert gelen top ise oyuncuda yumuşar. Tuş basılıyken eski esneklik (0,25). */
    function topCarp(d, t) {
        const dx = t.x - d.x, dy = t.y - d.y, m = Math.hypot(dx, dy);
        if (m >= d.r + t.r) return false;
        const gel = m > 1e-4 ? -(t.vx * dx + t.vy * dy) / m : 0;   // topun KENDİ geliş hızı
        const e = (d.gir.b & 3) ? 0.25 : A.itis - (A.itis - A.yumusak) * kis((gel - 1.5) / 3.5, 0, 1);
        const once = Math.hypot(t.vx, t.vy), c = carp(d, t, A.agir, 1, e);
        if (!(d.gir.b & 3)) { const h = Math.hypot(t.vx, t.vy), ust = Math.max(once, A.itisTavan); if (h > ust) { t.vx *= ust / h; t.vy *= ust / h; } }   // sprintle dokununca top sahanın öbür ucuna fırlamaz
        return c;
    }
    function sikisma(S) {   // topu duvar/köşe/direk tuttuysa geri çekilen oyuncudur: iç içe geçme olmaz
        const t = S.top;
        for (const d of S.D) {
            const dx = d.x - t.x, dy = d.y - t.y, m = Math.hypot(dx, dy), mn = d.r + t.r;
            if (m >= mn - 0.01 || m < 1e-4) continue;
            const nx = dx / m, ny = dy / m; d.x = t.x + nx * mn; d.y = t.y + ny * mn;
            const v = d.vx * nx + d.vy * ny; if (v < 0) { d.vx -= v * nx; d.vy -= v * ny; }
        }
    }
    const direkler = G => [{ x: G.kSol, y: G.ust }, { x: G.kSag, y: G.ust }, { x: G.kSol, y: G.alt }, { x: G.kSag, y: G.alt }];
    function diskAdim(d, G, dm, k) {
        const g = d.gir; let jx = g.x, jy = g.y; const m = Math.hypot(jx, jy); if (m > 1) { jx /= m; jy /= m; }
        const buz = dm === 'buz', guc = (d.C && d.C.hiz) || 1, V = A.azami * guc * k;
        if (d.sbek > 0) d.sbek--;
        if ((g.b & 4) && !d.sp && d.sbek <= 0) {          // SPRINT: joystick yönüne (yoksa gidiş yönüne) ani atılış
            const v = Math.hypot(d.vx, d.vy), ax = m > 0.15 ? jx : v > 0.1 ? d.vx / v : 0, ay = m > 0.15 ? jy : v > 0.1 ? d.vy / v : 0, u = Math.hypot(ax, ay);
            if (u > 0) { const gu = A.atil * Math.sqrt((d.C && d.C.hiz) || 1); d.vx += ax / u * gu; d.vy += ay / u * gu; d.sbek = A.atilBek; d.ss = 30; }
        }
        d.sp = !!(g.b & 4);
        if (buz) { d.vx += jx * 0.042 * guc * k; d.vy += jy * 0.042 * guc * k; d.x += d.vx; d.y += d.vy; d.vx *= 0.985; d.vy *= 0.985; }   // yalnız buz etkinliğinde kayma var
        else {
            if (Math.hypot(d.vx, d.vy) > V + 0.25) { d.vx = d.vx * A.atilSon + jx * 0.1; d.vy = d.vy * A.atilSon + jy * 0.1; }   // sprint atılışı / sert itilme: hızla normale döner
            else { d.vx += (jx * V - d.vx) * A.takip; d.vy += (jy * V - d.vy) * A.takip; if (Math.abs(d.vx) < 0.02) d.vx = 0; if (Math.abs(d.vy) < 0.02) d.vy = 0; }   // sürtünme/kayma yok: joystick ne derse o
            d.x += d.vx; d.y += d.vy;
        }
        const p = 12;   // oyuncu çizginin biraz dışına çıkabilir
        if (d.x < G.sol - p) { d.x = G.sol - p; d.vx = 0; } if (d.x > G.sag + p) { d.x = G.sag + p; d.vx = 0; }
        if (d.y < G.ust - p) { d.y = G.ust - p; d.vy = 0; } if (d.y > G.alt + p) { d.y = G.alt + p; d.vy = 0; }
    }
    function santraKisit(S, d) {   // santra: topa ilk dokunuşa kadar rakip kendi yarısında ve çemberin dışında
        const G = S.G, mavi = d.renk === 'mavi';
        if (mavi) { if (d.y < G.mid + d.r) d.y = G.mid + d.r; } else if (d.y > G.mid - d.r) d.y = G.mid - d.r;
        const dx = d.x - G.cx, dy = d.y - G.mid, m = Math.hypot(dx, dy), mn = 60 * G.f + d.r;
        if (m < mn) { const nx = m > 1e-4 ? dx / m : 0, ny = m > 1e-4 ? dy / m : (mavi ? 1 : -1); d.x = G.cx + nx * mn; d.y = G.mid + ny * mn; }
    }
    function vurus(S, d, sonuc) {
        if (d.bek > 0) d.bek--; if (d.kt > 0) d.kt--; if (d.xt > 0) d.xt--; else d.xa = 0;
        const k1 = !!(d.gir.b & 1), k2 = !!(d.gir.b & 2), yeni1 = k1 && !d.o1, yeni2 = k2 && !d.o2, t = S.top;
        d.o1 = k1; d.o2 = k2; if (!k1) d.u1 = false; if (!k2) d.u2 = false;
        const dx = t.x - d.x, dy = t.y - d.y, m = Math.hypot(dx, dy), yakin = m <= d.r + t.r + A.menzil && m > 1e-4;
        const carpan = ((d.C && d.C.sut) || 1) * (1 + (S.G.f - 1) * 0.2);
        // XK: SPRINT + KICK ya da SPRINT + POWERKICK → normalden biraz hızlı şut.
        // XS (karşı vuruş): SPRINT + KICK + POWERKICK; top SERT geliyorsa sprintsiz KICK + POWERKICK yeter. Bir tuş basılı tutulabilir, öteki anında basılmalı (~0,4 sn).
        d.k1p = yeni1 ? 24 : d.k1p > 0 ? d.k1p - 1 : 0; d.k2p = yeni2 ? 24 : d.k2p > 0 ? d.k2p - 1 : 0;
        d.t1 = yeni1 ? 12 : d.t1 > 0 ? d.t1 - 1 : 0; d.t2 = yeni2 ? 12 : d.t2 > 0 ? d.t2 - 1 : 0;   // kısa dokunuş 0,2 sn hatırlanır
        if (d.ss > 0) d.ss--;
        if (d.gw > 0) d.gw--;
        const xsOlur = !d.xsYok && d.gw > 0 && (d.ss > 0 || d.gs >= A.sert);
        const yukselt = d.up > 0 && m <= d.r + t.r + 60;   // ilk tuş vurdu, ikincisi ~0,1 sn içinde yetişti → XS
        if (d.up > 0) d.up--;
        if ((xsOlur && m <= d.r + t.r + (d.gs ? 18 : 5) || yukselt) && (k1 || d.k1p > 0) && (k2 || d.k2p > 0) && (d.k1p > 0 || d.k2p > 0) && d.xa !== 3 && !d.xsYok && m > 1e-4) {
            const h = kis(9 + d.gs * 0.45 + Math.max(0, (d.vx * dx + d.vy * dy) / m) * 0.5, 11.5, 12.5) * carpan;   // en hızlı vuruş XS
            t.vx = dx / m * h; t.vy = dy / m * h; d.bek = A.bekleme; d.u1 = d.u2 = true; d.gw = d.k1p = d.k2p = d.up = d.ss = 0; d.xa = 3; d.xt = 45; d.kt = 30;   // 3: XS atıldı (efekt)
            sonuc.vur = d.renk; sonuc.dokunan = d.renk; sonuc.guclu = true; sonuc.xs = true; return;
        }
        if (!yakin) return;
        let guc = 0;
        if ((k2 || d.t2 > 0) && !d.u2 && d.bek <= 0) { guc = A.guclu; d.u2 = k2; d.t2 = 0; d.bek = A.bekleme; sonuc.guclu = true; }
        else if ((k1 || d.t1 > 0) && !d.u1) { guc = A.sut; d.u1 = k1; d.t1 = 0; }
        if (!guc) return;
        if (xsOlur) d.up = 7;
        if (d.ss > 0) { guc *= A.xk; d.ss = 0; sonuc.xk = true; }   // XK: sprintten hemen sonra vuruş
        t.vx += dx / m * guc * carpan; t.vy += dy / m * guc * carpan; d.kt = 30;
        const sh = Math.hypot(t.vx, t.vy), st = A.sutTavan * carpan; if (sh > st) { t.vx *= st / sh; t.vy *= st / sh; }   // XS olmayan şut XS'i geçemez
        sonuc.vur = d.renk; sonuc.dokunan = d.renk;
    }
    /* S: { G, top:{x,y,vx,vy,r,aci,surtunme}, D:[diskler], dm, santra:''|'mavi'|'kirmizi', donuk (geri sayım) } */
    function adim(S) {
        const G = S.G, t = S.top, k = 1, sonuc = { gol: '', vur: '', dokunan: '', direk: false };
        for (const d of S.D) { hazirla(d); diskAdim(d, G, S.dm, k); if (S.santra && d.renk !== S.santra) santraKisit(S, d); }
        for (let i = 0; i < S.D.length; i++) for (let j = i + 1; j < S.D.length; j++) carp(S.D[i], S.D[j], 0.5, 0.5, 0.25);
        const dr = 5 * G.f;
        for (const p of direkler(G)) for (const d of S.D) carp({ x: p.x, y: p.y, vx: 0, vy: 0, r: dr }, d, 0, 1, 0.3);
        if (S.donuk) return sonuc;
        for (const d of S.D) {   // topun oyuncuya geliş hızı (çarpışma hızı değiştirmeden ÖNCE ölçülür)
            const dx = t.x - d.x, dy = t.y - d.y, m = Math.hypot(dx, dy);
            if (m > 1e-4 && m <= d.r + t.r + 18) { const gel = -(t.vx * dx + t.vy * dy) / m; if (gel >= 2.2) { d.gw = 9; d.gs = Math.min(15.75, Math.round(gel * 4) / 4); }
                else if (Math.hypot(t.vx, t.vy) < 0.6 && d.ss > 0 && (d.vx * dx + d.vy * dy) / m >= 2.5) { d.gw = 4; d.gs = 0; } }   // DURAN XS: duran topa sprintle dalış (gs 0)
        }
        for (let i = 0; i < S.D.length; i++) if (topCarp(S.D[i], t)) { sonuc.dokunan = S.D[i].renk; (sonuc.temas || (sonuc.temas = [])).push({ i: i, vur: false }); }
        for (let i = 0; i < S.D.length; i++) { const d = S.D[i]; vurus(S, d, sonuc); if (d.kt === 30) (sonuc.temas || (sonuc.temas = [])).push({ i: i, vur: true }); }   // çarpışmadan sonra
        const h = Math.hypot(t.vx, t.vy); if (h > A.tavan) { t.vx *= A.tavan / h; t.vy *= A.tavan / h; }
        t.x += t.vx; t.y += t.vy; t.aci += (t.vx + t.vy) * 0.035;
        const ix = t.x, iy = t.y;
        t.vx *= t.surtunme; t.vy *= t.surtunme;
        if (Math.abs(t.vx) < 0.01) t.vx = 0; if (Math.abs(t.vy) < 0.01) t.vy = 0;
        for (const p of direkler(G)) { const v = Math.hypot(t.vx, t.vy); if (carp({ x: p.x, y: p.y, vx: 0, vy: 0, r: dr }, t, 0, 1, 0.5) && v > 1) sonuc.direk = true; }
        const E = G.sekme || A.sekme, KR = 22, agiz = t.x > G.kSol && t.x < G.kSag;
        if (!agiz && (t.y < G.ust + KR || t.y > G.alt - KR) && (t.x < G.sol + KR || t.x > G.sag - KR)) {   // yuvarlak köşe
            const cx = t.x < G.cx ? G.sol + KR : G.sag - KR, cy = t.y < G.mid ? G.ust + KR : G.alt - KR, dx = t.x - cx, dy = t.y - cy, m = Math.hypot(dx, dy), mx = KR - t.r;
            if (m > mx) { const nx = dx / m, ny = dy / m; t.x = cx + nx * mx; t.y = cy + ny * mx; const n = t.vx * nx + t.vy * ny; if (n > 0) { t.vx -= (1 + E) * n * nx; t.vy -= (1 + E) * n * ny; } }
        } else {
            if (t.x - t.r < G.sol) { t.x = G.sol + t.r; t.vx = Math.abs(t.vx) * E; }
            else if (t.x + t.r > G.sag) { t.x = G.sag - t.r; t.vx = -Math.abs(t.vx) * E; }
            if (agiz) {
                if (t.y + t.r < G.ust) sonuc.gol = 'mavi'; else if (t.y - t.r > G.alt) sonuc.gol = 'kirmizi';
                file(t, G);
            } else {
                if (t.y - t.r < G.ust) { t.y = G.ust + t.r; t.vy = Math.abs(t.vy) * E; }
                else if (t.y + t.r > G.alt) { t.y = G.alt - t.r; t.vy = -Math.abs(t.vy) * E; }
            }
        }
        if (Math.abs(t.x - ix) + Math.abs(t.y - iy) > 0.001) sikisma(S);
        return sonuc;
    }
    /* GOL / ASİST: L = son temaslar (oyuncu sırası: önce mavi takım, sonra kırmızı), k = maç adımı */
    function golKaydi(L, temas, k) {
        for (const x of temas || []) {
            const s = L[L.length - 1];
            if (s && s.i === x.i) { s.k = k; if (x.vur) s.vur = true; }
            else { L.push({ i: x.i, vur: x.vur, k: k, k0: k }); if (L.length > 8) L.shift(); }
        }
    }
    function golBul(L, T, golRenk) {   // g: golü atan, a: asist (-1 yok), kk: kendi kalesine
        const bizim = i => (i < T) === (golRenk === 'mavi');
        let j = L.length - 1;
        if (j < 0) return { g: -1, a: -1, kk: 0 };
        if (!bizim(L[j].i)) {   // son dokunan golü yiyen takım: az önceki hücum vuruşundan sekme mi, kendi kalesine mi?
            let h = j - 1; while (h >= 0 && !bizim(L[h].i)) h--;
            if (!L[j].vur && h >= 0 && L[j].k - L[h].k <= 240) j = h; else return { g: L[j].i, a: -1, kk: 1 };
        }
        const g = L[j].i; let a = -1;
        for (let h = j - 1; h >= 0; h--) {
            if (L[h].i === g) continue;
            if (bizim(L[h].i) && L[j].k0 - L[h].k <= 480) a = L[h].i;   // pas en fazla 8 sn önce, araya rakip girmeden
            break;
        }
        return { g: g, a: a, kk: 0 };
    }
    function file(t, G) {   // kale ağı: topu yumuşakça karşılar (HaxBall ağı gibi çok az geri verir)
        const ag = 24 * G.f - t.r;
        if (t.y < G.ust - ag) { t.y = G.ust - ag; t.vy = Math.abs(t.vy) * 0.15; t.vx *= 0.7; } else if (t.y > G.alt + ag) { t.y = G.alt + ag; t.vy = -Math.abs(t.vy) * 0.15; t.vx *= 0.7; }
        if (t.y < G.ust - t.r || t.y > G.alt + t.r) { if (t.x < G.kSol + t.r) { t.x = G.kSol + t.r; t.vx = Math.abs(t.vx) * 0.15; } else if (t.x > G.kSag - t.r) { t.x = G.kSag - t.r; t.vx = -Math.abs(t.vx) * 0.15; } }
    }
    /* Bot: takımın topa en yakını hücum eder, diğerleri mevzi tutar. seviye: {hiz, gec, hata, sut} */
    function bot(S, renk, diskler, seviye) {
        for (const d of diskler) d.xsYok = !seviye.guclu || seviye.hata > 25;   // XS'i yalnız zor bot atar
        const G = S.G, t = S.top, yon = renk === 'mavi' ? -1 : 1, kendi = renk === 'mavi' ? G.alt : G.ust, rakip = renk === 'mavi' ? G.ust : G.alt;
        const hx = t.x + t.vx * (14 - seviye.gec), hy = t.y + t.vy * (14 - seviye.gec);
        let yakin = null, en = 1e9; for (const d of diskler) { const m = Math.hypot(d.x - hx, d.y - hy); if (m < en) { en = m; yakin = d; } }
        let sira = 0;
        for (const d of diskler) {
            hazirla(d);
            const git = (x, y, guc) => { const dx = x - d.x - d.vx * 2, dy = y - d.y - d.vy * 2, m = Math.hypot(dx, dy), k = Math.min(1, m / 14) * guc * seviye.hiz; d.gir.x = m > 1 ? dx / m * k : 0; d.gir.y = m > 1 ? dy / m * k : 0; return Math.hypot(x - d.x, y - d.y); };
            let b = 0, m;
            if (d === yakin) {
                const ax = G.cx + seviye.hata * Math.sin((d.x + d.y) / 90) - hx, ay = rakip - hy, am = Math.hypot(ax, ay) || 1;
                if (!d.ref || Math.hypot(t.x - d.ref.x, t.y - d.ref.y) > 30) d.ref = { x: t.x, y: t.y, n: 0 }; else d.ref.n++;
                const sikisti = d.ref.n > 50;   // top ~2.5 sn'dir yerinde: doğrudan topa git ve vur
                const geride = (d.y - t.y) * yon < 6;   // top ile kendi rakip kalesi arasında doğru tarafta mı
                if (sikisti) m = git(t.x, t.y, 1);
                else if (geride) m = git(hx - ax / am * (d.r + t.r - 4), hy - ay / am * (d.r + t.r - 4), 1);
                else { const yan = d.x < t.x ? -1 : 1, hizada = Math.abs(d.x - t.x) < d.r + t.r + 12; m = git(t.x + yan * 56, hizada ? d.y : t.y - yon * 46, 1); }   // topun arkasına GENİŞ dolan: değip kendi kalesine sürmesin
                if (m > 90 && d.sbek <= 0 && !d.sp && seviye.kos) b |= 4;
                const dx = t.x - d.x, dy = t.y - d.y, u = Math.hypot(dx, dy);
                if (!d.u1 && u < d.r + t.r + A.menzil && (sikisti || dy * yon > u * 0.45)) { b |= 1; if (seviye.guclu && Math.abs(t.y - rakip) < (G.alt - G.ust) * 0.42) b |= 2; }
                if (!d.xsYok && d.sbek <= 0 && !d.sp && u < d.r + t.r + 34 && u > 1e-4 && -(t.vx * dx + t.vy * dy) / u >= 2.2 && dy * yon > 0) b = 7;   // XS: sprint + şut + güçlü şut
            } else {
                const n = sira++, yan = t.x < G.cx ? 1 : -1, ileri = y => Math.max(G.ust + 40, Math.min(G.alt - 40, y));
                if (n === 0) git(G.cx + (t.x - G.cx) * 0.5, kendi + yon * (55 + Math.max(0, (t.y - kendi) * yon) * 0.2), 0.95);        // kaleci
                else if (n === 2) git(G.cx + yan * G.w * 0.28, ileri(t.y + yon * 110 * G.f), 0.9);                                      // forvet: boş kanatta, önde
                else git(G.cx - yan * G.w * 0.22, ileri(t.y - yon * 100 * G.f), 0.85);                                                   // orta saha: geride, diğer kanatta
            }
            d.gir.b = b;   // bas sonrası tuşu bırakır
        }
    }
    return { R: R, BR: BR, AYAR: A, diskAdim: diskAdim, santraKisit: santraKisit, file: file, golKaydi: golKaydi, golBul: golBul, adim: adim, bot: bot, hazirla: hazirla, sifirla: sifirla };
})();
const KOSE_R = 30, DIREK_R = 5;
const SEKME = 0.94;
const MAX_TOP_HIZI = 17;
const TOP_TAVAN = MAX_TOP_HIZI * 1.08;   // en güçlü şutun mutlak top hızı sınırı
const HEDEF_GOL = 3;
const GERI_SAYIM = 180;
const SANTRA_R = 60;          // santra çemberi yarıçapı (saha büyüklüğü f ile çarpılır): rakip disk bu çizgiyi geçemez
const SANTRA_SURE = 600;      // santra hakkı en fazla 10 sn (60 adım/sn); top oynanmazsa kısıt kalkar
const YARIM_CEZA = 480;       // top bir takımın yarı sahasında 8 sn kalırsa rakibe +1 gol (istemci 5. sn'de uyarır)
const GOL_KUTLAMA = 180;
const MAC_SURE = 120 * 60, ALTIN_SURE = 30 * 60;   // 2 dk maç, eşitlikte 30 sn altın gol (sonra da ilk gol kazanır)
const MIN_MAC_MS = 15000;
const KOPMA_TOLERANS = 12000;
const SUSKUNLUK_MS = 15000;
const ODA_BEKLEME_MS = 80000;

/* ---------------- KARAKTER İSTATİSTİKLERİ (0-100) ----------------  [büyüklük, hız, şut gücü]
   50 = standart (çarpan 1.00). Çarpan = 0.88 + değer * 0.0024  ->  0.88 .. 1.12.
   Büyüklük = disk yarıçapı • Hız = disk üst hız sınırı + yumuşatma katsayısı • Şut = topa vuruş hızı.
   Bu tablo oyun.html'deki KSTAT ile AYNI olmalıdır. Bilinmeyen / boş karakter = [50,50,50]. */
const KSTAT = { c1: [60, 36, 44], c2: [54, 34, 52], c3: [40, 58, 42], c4: [64, 38, 50], c5: [46, 54, 40],
                r1: [58, 56, 51], r2: [48, 58, 59], r3: [42, 70, 53], r4: [52, 64, 62],
                l1: [80, 52, 58], l2: [55, 62, 73], l3: [45, 80, 65], l4: [72, 66, 70], l5: [58, 76, 80],
                s1: [76, 64, 75] };
const KSTAT_HIZ_TAVAN = 14;   // 1v1 ölçeğinde bir adımda (1/60 sn) disk en fazla bu kadar yol alır (hız 50 iken); büyük sahada sqrt(f) ile artar
function statC(ko) {
  const s = KSTAT[ko] || [50, 50, 50], m = v => 0.88 + v * 0.0024, hz = 0.94 + s[1] * 0.0012;
  return { boy: m(s[0]), hiz: hz, sut: m(s[2]), k: 0.35 * hz, tavan: KSTAT_HIZ_TAVAN * hz };
}
const STAT_STD = statC('');

/* ---- ETKİNLİK MODLARI (index.html ile aynı olmalı) ---- */
const KAFA_CARPAN = 1.55, BUZ_SURTUNME = 0.998, BUZ_KAYMA = 0.88;

// Takım modları geometrisi. oyun.html'deki TAKIM_FW / TAKIM_FH / TAKIM_DK / TAKIM_GK ile AYNI olmalı.
// Saha 320*ZW x 530*ZH dünya birimidir: DİKEY neredeyse 1v1 gibi (top yetişir), YATAY biraz geniş. İstemcide dikey kamera yoktur, yatay kamera yumuşaktır.
//   2v2: saha 300x460 | 3v3: saha 360x550 | 4v4: saha 480x740 | 1v1: saha 230x350. Hepsinde aynı disk ve top boyu.
const ZW = { 1: 230, 2: 300, 3: 360, 4: 480 };       // saha genişliği (dünya birimi)
const ZH = { 1: 350, 2: 460, 3: 550, 4: 740 };       // saha uzunluğu
const ZF = { 1: 1, 2: 1.15, 3: 1.3, 4: 1.55 };       // çizgi / direk / santra ölçeği
const DK = { 1: 1, 2: 1, 3: 1, 4: 1 };              // disk / top katsayısı
const KH = { 1: 52, 2: 66, 3: 78, 4: 102 };         // kale yarı genişliği (dünya birimi)
function geo(T) {
  const f = ZF[T], dk = DK[T], bir = T === 1;                         // 1v1 sahası daha küçük (index.html SAHA/KALE ile AYNI)
  const sol = bir ? 85 : 40, ust = bir ? 125 : 35, w = bir ? 230 : ZW[T], h = bir ? 350 : ZH[T], cx = sol + w / 2, kh = bir ? 52 : KH[T];
  return { f, dk, dr: NF.R * dk, br: NF.BR * dk, direk: DIREK_R * f, sol, ust, w, h, sag: sol + w, alt: ust + h, mid: ust + h / 2, cx, kSol: cx - kh, kSag: cx + kh, sekme: bir ? 0.5 : 0 };
}
const GEO = { 1: geo(1), 2: geo(2), 3: geo(3), 4: geo(4) };
const R6 = ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h'];

/* ---------------- Bilet doğrulama ---------------- */
function biletCoz(tk) {
  if (!SECRET || typeof tk !== 'string' || tk.length > 400) return null;
  const i = tk.indexOf('.');
  if (i < 1) return null;
  const yuk = tk.slice(0, i), imza = tk.slice(i + 1);
  const bek = crypto.createHmac('sha256', SECRET).update(yuk).digest('base64url');
  const a = Buffer.from(imza), b = Buffer.from(bek);
  if (a.length !== b.length || !crypto.timingSafeEqual(a, b)) return null;
  let p; try { p = JSON.parse(Buffer.from(yuk, 'base64url').toString('utf8')); } catch (_) { return null; }
  if (!p || typeof p.mid !== 'string' || !(p.r === 'mavi' || p.r === 'kirmizi') || !(p.exp > Date.now())) return null;
  if (p.m === 2 || p.m === 3 || p.m === 4) {
    if (!R6.slice(0, p.m * 2).includes(p.p) || !(Number.isInteger(p.s) && p.s >= 0 && p.s < p.m)) return null;
    if (p.bot === 1) { const n = p.n | 0; if (!(n >= 1 && n <= p.m) || R6.indexOf(p.p) >= n) return null; }
  } else if (p.p !== 'a' && p.p !== 'b') return null;
  if (!p.m && p.bot === 1 && p.p !== 'a') return null;   // 1v1 bot maçı: insan hep 'a'
  p.dm = (!p.m && ['kafa', 'buz', 'hiz'].includes(p.dm)) ? p.dm : '';   // etkinlik modu (yalnızca 1v1)
  p.ko = (typeof p.ko === 'string' && /^[a-z0-9_]{1,24}$/.test(p.ko)) ? p.ko : '';   // karakter kimliği (yoksa standart)
  return p;
}

/* ---------------- Odalar ---------------- */
const odalar = new Map();
const bitenler = new Map();
const kisitla = (v, a, b) => Math.max(a, Math.min(b, v));

function baslangic(G, T, renk, slot) {
  return { x: T === 1 ? G.cx : G.sol + G.w * (slot + 1) / (T + 1), y: renk === 'mavi' ? G.alt - (T === 1 ? 65 : 85 * G.f) : G.ust + (T === 1 ? 65 : 85 * G.f) };
}
function yeniDisk(p, r) { return { x: p.x, y: p.y, r: r, vx: 0, vy: 0, hedefX: p.x, hedefY: p.y, ox0: p.x, oy0: p.y, C: STAT_STD }; }
function yeniOda(id, T, bot, botRenk, insan) {
  const G = GEO[T];
  const o = {
    id, T, v2: T > 1, G, bot: !!bot, botRenk: botRenk || '', insan: Math.max(1, Math.min(T, insan || T)),
    olusma: Date.now(), t0: 0, basladi: false, bitti2: false,
    oy: {}, roller: [],
    top: { x: G.cx, y: G.mid, r: G.br, vx: 0, vy: 0, surtunme: 0.99, aci: 0 },
    dk: { mavi: [], kirmizi: [] }, liste: [],
    gol: { aktif: false, kim: '', z: 0 },
    skorM: 0, skorK: 0, mt: MAC_SURE, altin: false, bitenKim: null, sonVuran: 'mavi', sayac: GERI_SAYIM, tick: 0,
    santra: Math.random() < 0.5 ? 'mavi' : 'kirmizi', santraBek: '', santraT: 0, ySide: '', yTick: 0,   // maç da santrayla başlar
    sSonAnahtar: '', sSonG: 0, sSonV: 0, sSonZaman: 0,
    botTohum: Math.random() * 100, bs: {}
  };
  for (const renk of ['mavi', 'kirmizi']) for (let s = 0; s < T; s++) { const d = yeniDisk(baslangic(G, T, renk, s), G.dr); o.dk[renk].push(d); o.liste.push([d, renk]); }
  o.roller = T === 1 ? (o.bot ? ['a'] : ['a', 'b']) : (o.bot ? R6.slice(0, o.insan) : R6.slice(0, T * 2));
  return o;
}
const zaman = o => Math.round(o.tick * STEP * 10) / 10;
function gonder(ws, obj) { if (ws && ws.readyState === 1) { try { ws.send(typeof obj === 'string' ? obj : JSON.stringify(obj)); } catch (_) {} } }
function yayin(o, obj, hizli) {
  const s = JSON.stringify(obj);
  for (const r of o.roller) {
    const oy = o.oy[r];
    if (!oy || !oy.ws || oy.ws.readyState !== 1) continue;
    if (hizli && oy.ws.bufferedAmount > 4096) continue;     // hat tıkandı: eski görüntüyü biriktirme
    try { oy.ws.send(s); } catch (_) {}
  }
}
const diskOf = (o, oy) => o.dk[oy.renk][oy.slot];

/* ---------------- FİZİK ---------------- */
function diskKisit(o, d, renk) {
  const G = o.G, r = d.r;
  d.x = kisitla(d.x, G.sol + r, G.sag - r);
  d.y = renk === 'mavi' ? kisitla(d.y, G.mid + r, G.alt - r) : kisitla(d.y, G.ust + r, G.mid - r);
}
// Aynı takımdaki diskler birbirinin içine giremez (eşit itiş). Rakip diskler zaten ayrı yarı sahalarda.
function diskAyir(o) {
  for (const renk of ['mavi', 'kirmizi']) {
    const a = o.dk[renk];
    for (let pas = 0; pas < 4; pas++) for (let i = 0; i < a.length; i++) for (let j = i + 1; j < a.length; j++) {
      const p = a[i], q = a[j]; let dx = q.x - p.x, dy = q.y - p.y, m = Math.hypot(dx, dy); const min = p.r + q.r;
      if (m >= min) continue;
      if (m < 0.001) { dx = 1; dy = 0; m = 1; }
      const ov = (min - m) / 2, nx = dx / m, ny = dy / m;
      p.x -= nx * ov; p.y -= ny * ov; q.x += nx * ov; q.y += ny * ov;
      diskKisit(o, p, renk); diskKisit(o, q, renk);
    }
  }
}
// SANTRA: gol yiyen takım santra yapar. Rakip takımın diskleri santra çemberine (çizgiye) giremez; top oynanınca / 10 sn sonra kısıt kalkar.
function santraKisit(o) {
  if (!o.santra) return;
  const G = o.G, R = SANTRA_R * G.f;
  for (const [d, renk] of o.liste) {
    if (renk === o.santra) continue;
    let dx = d.x - G.cx, dy = d.y - G.mid, m = Math.hypot(dx, dy);
    const min = R + d.r;
    if (m >= min) continue;
    if (m < 0.001) { dx = 0; dy = renk === 'mavi' ? 1 : -1; m = 1; }
    d.x = G.cx + dx / m * min; d.y = G.mid + dy / m * min;
    diskKisit(o, d, renk);
  }
}
function diskleriHareket(o) {
  const hf = Math.sqrt(o.G.f);                    // büyük sahada hız sınırı sahayla birlikte büyür
  for (const [d, renk] of o.liste) {
    d.ox0 = d.x; d.oy0 = d.y;
    const C = d.C || STAT_STD;
    let sx = (d.hedefX - d.x) * C.k, sy = (d.hedefY - d.y) * C.k;
    const m = Math.hypot(sx, sy), tv = C.tavan * hf;      // karakterin hızı: adım başına en fazla tv birim
    if (m > tv) { sx *= tv / m; sy *= tv / m; }
    if (o.dm === 'buz') { sx = d.vx * BUZ_KAYMA + sx * (1 - BUZ_KAYMA); sy = d.vy * BUZ_KAYMA + sy * (1 - BUZ_KAYMA); }   // buz: diskler kayar (index.html ile aynı)
    d.x += sx; d.y += sy;
    if (o.dm === 'buz') diskKisit(o, d, renk);
  }
  if (o.T > 1) diskAyir(o);
  santraKisit(o);
  for (const [d] of o.liste) { d.vx = d.x - d.ox0; d.vy = d.y - d.oy0; }
}
function olay(o, s) { yayin(o, { k: 'a', t: zaman(o), s: s, w: o.sonVuran === 'kirmizi' ? 1 : 0 }); }

function carpismayiCoz(o, disk, renk) {
  const t = o.top, G = o.G;
  // Disk bir adımda uzun yol alabilir (hızlı kaydırma). Topun İÇİNDEN GEÇİP vuruşu kaçırmasın diye: diskin bu adımdaki yolu üzerinde
  // topa en yakın nokta (cx,cy) çarpışma merkezi olarak kullanılır. (oyun.html'deki simDiskCarp ile aynı mantık)
  const sx = disk.x - disk.ox0, sy = disk.y - disk.oy0, sl = sx * sx + sy * sy;
  let cx = disk.x, cy = disk.y, yol = false;
  if (sl > 1) { const u = kisitla(((t.x - disk.ox0) * sx + (t.y - disk.oy0) * sy) / sl, 0, 1); cx = disk.ox0 + sx * u; cy = disk.oy0 + sy * u; yol = u < 1; }
  const dx = t.x - cx, dy = t.y - cy, mesafe = Math.sqrt(dx * dx + dy * dy), minM = t.r + disk.r;
  if (!(mesafe < minM)) return;
  const ileri = renk === 'mavi' ? -1 : 1;                       // diskin rakip kaleye doğru yönü (y ekseninde)
  let nx, ny;
  if (yol && mesafe < minM * 0.35) { const sm = Math.sqrt(sl); nx = sx / sm; ny = sy / sm; }   // disk topun tam üstünden geçti: top diskin gittiği yöne gider
  else if (mesafe > 0.0001) { nx = dx / mesafe; ny = dy / mesafe; } else { nx = 0; ny = ileri; }
  const px = cx + nx * minM, py = cy + ny * minM, kapi = t.x > G.kSol && t.x < G.kSag;
  // Top duvara/köşeye sıkışıyorsa (disk topu duvara doğru itiyorsa) normali duvar boyunca çevir: "vurdum ama top gitmedi" hatası
  const bx = (px - t.r < G.sol && nx < 0) || (px + t.r > G.sag && nx > 0);
  const by = !kapi && ((py - t.r < G.ust && ny < 0) || (py + t.r > G.alt && ny > 0));
  if (bx && by) {                                               // köşe: sahanın içine doğru
    nx = G.cx >= t.x ? 1 : -1; ny = G.mid >= t.y ? 1 : -1; const m = Math.hypot(nx, ny); nx /= m; ny /= m;
    t.x = kisitla(cx + nx * minM, G.sol + t.r, G.sag - t.r); t.y = kisitla(cy + ny * minM, G.ust + t.r, G.alt - t.r);
  } else if (bx) {                                              // yan duvar: topu duvar boyunca (rakip kaleye doğru) kaydır
    ny = Math.abs(ny) < 0.15 ? ileri : (ny >= 0 ? 1 : -1); nx = 0;
    t.y = cy + ny * Math.sqrt(Math.max(1, minM * minM - dx * dx));
    t.x = kisitla(t.x, G.sol + t.r, G.sag - t.r);
  } else if (by) {                                              // üst/alt duvar (kale ağzı dışında)
    nx = Math.abs(nx) < 0.15 ? (G.cx >= t.x ? 1 : -1) : (nx >= 0 ? 1 : -1); ny = 0;
    t.x = cx + nx * Math.sqrt(Math.max(1, minM * minM - dy * dy));
    t.y = kisitla(t.y, G.ust + t.r, G.alt - t.r);
  } else {
    t.x = kisitla(px, G.sol + t.r, G.sag - t.r); t.y = py;
    if (yol) {                                                  // top diskin son konumunun da içinde kalmasın
      const ex = t.x - disk.x, ey = t.y - disk.y, em = Math.sqrt(ex * ex + ey * ey);
      if (em < minM && em > 0.001) { t.x = kisitla(disk.x + ex / em * minM, G.sol + t.r, G.sag - t.r); t.y = disk.y + ey / em * minM; }
    }
  }
  const vg = Math.sqrt(disk.vx * disk.vx + disk.vy * disk.vy);
  const SUT = (disk.C || STAT_STD).sut;                         // karakterin şut gücü çarpanı
  t.vx = (nx * (vg * 0.95 + 4.2) + disk.vx * 0.35) * SUT;
  t.vy = (ny * (vg * 0.95 + 4.2) + disk.vy * 0.35) * SUT;
  o.sonVuran = renk; olay(o, 1);
  if (o.santra) o.santra = '';                                  // topa dokunuldu: santra kısıtı biter
  const mh = Math.sqrt(t.vx * t.vx + t.vy * t.vy), mx = MAX_TOP_HIZI * SUT;
  if (mh > mx) { t.vx = (t.vx / mh) * mx; t.vy = (t.vy / mh) * mx; }
}
function direkCarpismasi(o, px, py) {
  const t = o.top, dr = o.G.direk, dx = t.x - px, dy = t.y - py, dist = Math.sqrt(dx * dx + dy * dy), minD = t.r + dr;
  if (dist < minD && dist > 0) {
    const nx = dx / dist, ny = dy / dist;
    t.x = px + nx * minD; t.y = py + ny * minD;
    const dot = t.vx * nx + t.vy * ny;
    if (dot < 0) { t.vx = (t.vx - 2 * dot * nx) * SEKME; t.vy = (t.vy - 2 * dot * ny) * SEKME; olay(o, 2); }
  }
}
function koseCarpismasi(o, cx, cy) {
  const t = o.top, dx = t.x - cx, dy = t.y - cy, dist = Math.sqrt(dx * dx + dy * dy), maxD = KOSE_R - t.r;
  if (dist > maxD && dist > 0) {
    const nx = dx / dist, ny = dy / dist;
    t.x = cx + nx * maxD; t.y = cy + ny * maxD;
    const dot = t.vx * nx + t.vy * ny;
    if (dot > 0) { t.vx = (t.vx - 2 * dot * nx) * SEKME; t.vy = (t.vy - 2 * dot * ny) * SEKME; }
  }
}
function golBilgi(o, kim, ceza) {   // gi: golü atan, ga: asist (oyuncu sırası: mavi, sonra kırmızı), kk: kendi kalesine
  const b = ceza ? { g: -1, a: -1, kk: 0 } : NF.golBul(o.dok || [], o.T, kim);
  o.dok = [];
  return { gi: b.g, ga: b.a, kk: b.kk };
}
function golBaslat(o, kim, ceza) {
  if (o.gol.aktif) return;
  const t = o.top;
  o.gol.aktif = true; o.gol.kim = kim; o.gol.z = GOL_KUTLAMA;
  o.santraBek = kim === 'mavi' ? 'kirmizi' : 'mavi';   // gol yiyen takım santra yapar
  o.santra = ''; o.ySide = ''; o.yTick = 0;
  for (const [d] of o.liste) { d.gir = { x: 0, y: 0, b: 0 }; d.xa = d.xt = 0; }   // sevinçte oyuncular hareket eder: eski girdi silinir, istemci yenisini hemen gönderir
  const vs = Math.sqrt(t.vx * t.vx + t.vy * t.vy), sallanma = Math.min(18, Math.max(5, vs * 0.8));
  if (kim === 'mavi') o.skorM++; else o.skorK++;
  if (o.rec || o.sayac <= 0) { if (!o.rec) o.rec = { f: [], g: [] }; o.rec.g.push([Math.round(o.tick * STEP / 100) / 10, kim === 'mavi' ? 0 : 1, o.skorM, o.skorK]); }
  yayin(o, { k: 'g', t: zaman(o), w: kim, m: o.skorM, r: o.skorK, s: Math.round(sallanma * 10) / 10, p: ceza ? 1 : 0, ...golBilgi(o, kim, ceza) });
  if (o.altin || o.skorM >= HEDEF_GOL || o.skorK >= HEDEF_GOL) o.bitenKim = kim;   // altın gol: ilk atan kazanır
  t.vx *= 0.55; t.vy *= 0.55;   // top ağa girip filede yaylansın
}
function santraSifirla(o) {
  const t = o.top, G = o.G;
  o.gol.aktif = false;
  o.santra = o.santraBek; o.santraBek = ''; o.santraT = o.tick; o.ySide = ''; o.yTick = 0;
  t.x = G.cx; t.y = G.mid; t.vx = 0; t.vy = 0;
  for (const renk of ['mavi', 'kirmizi']) o.dk[renk].forEach((d, s) => {
    const p = baslangic(G, o.T, renk, s);
    Object.assign(d, { x: p.x, y: p.y, hedefX: p.x, hedefY: p.y, vx: 0, vy: 0, ox0: p.x, oy0: p.y }); NF.sifirla(d);
  });
  o.sonVuran = 'mavi'; o.bs = {}; o.bg = []; o.gorTop = null;
}

/* ---------------- BOT v3 ----------------
   Bakış: botun kendi kalesi y küçük, rakip kalesi y büyük olacak şekilde çevrilir (V()).
   Her tick: topun yörüngesi tahmin edilir -> en erken yetişen disk "forvet" olur, topun ARKASINA geçip rakip kaleye doğru vurur;
   en geride kalan "kaleci" olur (top kaleye gidiyorsa yörüngeyi keser), kalanlar "destek" olur (orta saha).
   Hız insana yakın tutulur; duvar sıkışması her yerde (orta çizgi dahil) kırılır. Botlar standart karakter (istatistik 50) kullanır. */
const BOT_HIZ = 4.5;                       // diskin tick başına gerçek hızı (1v1 ölçeği); büyük sahada sqrt(f) ile büyür
const BOT_VURUS = 1.05;                    // vuruş anı hız çarpanı
const BOT_SAVUNMA = 1.0;                   // tehdit anı savunma hız çarpanı
const BOT_GECIKME = 22;                    // bot topu bu kadar adım (~0.2 sn) GECİKMİŞ görür: yön değişimlerini geç fark eder
const BOT_DALGIN_P = 0.008;                // her adımda dalgınlığa düşme ihtimali (~5 sn'de bir); dalgınken bot yeni karar vermez
const BOT_AKILLI_NISAN = 0.2;              // vuruşta rakibin boşluğunu arayarak nişan alma ihtimali (diğer vuruşlar kale ortasına)
const SIKISMA_ADIM = 75;                   // top duvarda ~1.2 sn kıpırdamazsa geri çekil
function topIz(o, n, bak) {                // topun n tick sonrasını tahmin et (duvar sekmeli, disksiz); bak: bakılan (gecikmeli/yanlış) top durumu
  const t = o.top, G = o.G, r = t.r, out = [], s0 = bak || t;
  let x = s0.x, y = s0.y, vx = s0.vx, vy = s0.vy;
  for (let i = 0; i < n; i++) {
    x += vx; y += vy; vx *= t.surtunme; vy *= t.surtunme;
    if (x - r < G.sol) { x = G.sol + r; vx = -vx * SEKME; } else if (x + r > G.sag) { x = G.sag - r; vx = -vx * SEKME; }
    if (!(x > G.kSol && x < G.kSag)) {
      if (y - r < G.ust) { y = G.ust + r; vy = -vy * SEKME; } else if (y + r > G.alt) { y = G.alt - r; vy = -vy * SEKME; }
    }
    out.push({ x, y });
  }
  return out;
}
function botGit(o, d, alt, tx, ty, hiz) {  // (tx,ty) bot bakışında; diskin gerçek hızı hiz'i geçmez
  const G = o.G, toplam = G.ust + G.alt, wy = alt ? toplam - ty : ty;
  const dx = tx - d.x, dy = wy - d.y, dist = Math.hypot(dx, dy), adim = hiz / 0.35;    // disk hedefe 0.35 oranında yaklaşır
  const k = dist > adim ? adim / dist : 1;
  d.hedefX = kisitla(d.x + dx * k, G.sol + d.r, G.sag - d.r);
  d.hedefY = alt ? kisitla(d.y + dy * k, G.mid + d.r, G.alt - d.r) : kisitla(d.y + dy * k, G.ust + d.r, G.mid - d.r);
}
function botTakim(o, renk, slotlar, insanlar) {
  if (!slotlar.length) return;
  const G = o.G, f = G.f, t = o.top, alt = renk === 'mavi', toplam = G.ust + G.alt;
  const V = y => alt ? toplam - y : y;
  const hiz = BOT_HIZ * Math.sqrt(f), gOr = (G.kSag - G.cx) / (70 * f);   // kale genişliği oranı (nişan noktaları buna göre açılır)
  const D = slotlar.map(s => o.dk[renk][s]);
  const O = o.dk[renk === 'mavi' ? 'kirmizi' : 'mavi'].map(d => ({ x: d.x, y: V(d.y) }));     // rakip diskler (bot bakışı)
  const r = D[0].r, minM = t.r + r, yarim = G.mid + minM * 0.6;   // orta çizgideki (santra) topa da yetişilebilir
  const g = o.gorTop || { x: t.x, y: t.y, vx: t.vx, vy: t.vy };           // bot topu GECİKMİŞ görür (BOT_GECIKME)
  const bx = g.x, by = V(g.y), hizTop = Math.hypot(g.vx, g.vy);

  // Döngü kırıcı: top duvar/köşede (HER YERDE, orta çizgi dahil) ~1.2 sn aynı yerde kalıyorsa geri çekil, açıyı değiştir.
  // Geri çekilme süresi rastgele: iki bot aynı anda dönüp topu yine sıkıştırmasın.
  const st = o.bs[renk] || (o.bs[renk] = { sx: 0, sy: 0, n: 0, geri: 0, varyant: 0, bek: 0, vBas: 0, hata: 0, alg: 1, dalgin: 0, kh: 0, akilli: true });
  if (o.tick % 90 === 0) st.alg = 0.8 + Math.random() * 0.4;                   // topun hızını %20'ye kadar yanlış tahmin eder
  if (o.tick % 120 === 0) st.kh = (Math.random() - 0.5) * 50 * f;              // kaleci duruşu zaman zaman kayar
  if (st.dalgin > 0) { st.dalgin--; return; }                                  // DALGINLIK: yeni karar yok, diskler eski hedefe gidip durur
  if (Math.random() < BOT_DALGIN_P) { st.dalgin = 20 + ((Math.random() * 25) | 0); return; }
  const iz = topIz(o, 32, { x: g.x, y: g.y, vx: g.vx * st.alg, vy: g.vy * st.alg }).map(p => ({ x: p.x, y: V(p.y) }));
  const duvarYakin = (px, py) => px - G.sol < t.r + 36 * f || G.sag - px < t.r + 36 * f || py - G.ust < t.r + 30 * f;
  if (duvarYakin(bx, by) && Math.hypot(bx - st.sx, by - st.sy) < 60 * f) { if (++st.n > SIKISMA_ADIM) { st.n = 0; st.geri = 40 + ((Math.random() * 45) | 0); st.varyant = (st.varyant + 1) % 3; } }
  else { st.sx = bx; st.sy = by; st.n = 0; }
  const geri = st.geri > 0; if (geri) st.geri--;
  // Forvet dışındaki diskler topa yaklaşmaz (iki bot topu sandviçleyip döngüye sokmasın)
  const uzak = (tx, ty) => { const dx = tx - bx, dy = ty - by, m = Math.hypot(dx, dy), mn = minM * 2.6; if (m >= mn) return [tx, ty]; const u = m > 0.001 ? [dx / m, dy / m] : [0, -1]; return [bx + u[0] * mn, by + u[1] * mn]; };

  // NİŞAN: rakip diskler tarafından en az engellenen kale noktasını seç (vuruş çizgisinin rakip disklere uzaklığı en büyük olan)
  const aimY = G.alt + 30;
  const nisan = q => {
    if (st.akilli === false) return G.cx + Math.sin(o.tick * 0.013 + o.botTohum) * 30 * f + st.hata;   // düşünmeden kale ortasına
    let en = G.cx, bc = -1;
    for (const ox of [-48, -26, 0, 26, 48]) {
      const ax = G.cx + ox * f * gOr, sx = ax - q.x, sy = aimY - q.y, L2 = sx * sx + sy * sy || 1;
      let cl = 1e9;
      for (const od of O) { const u = kisitla(((od.x - q.x) * sx + (od.y - q.y) * sy) / L2, 0, 1); cl = Math.min(cl, Math.hypot(od.x - (q.x + sx * u), od.y - (q.y + sy * u))); }
      cl -= Math.abs(ox) * 0.12 * f;                                   // eşitlikte ortaya yakın (daha güvenli) olanı tercih et
      if (cl > bc) { bc = cl; en = ax; }
    }
    return en + Math.sin(o.tick * 0.013 + o.botTohum) * 30 * f + st.hata;   // insanvari sapma + ara sıra tam ıska
  };

  // Her disk için topa YETİŞEBİLECEĞİ ilk nokta (yalnızca kendi yarı sahamızda); top karşı yarıdaysa kimse topa gitmez
  const bilgi = D.map(d => {
    const dy = V(d.y);
    for (let k = 0; k < iz.length; k++) {
      const q = iz[k];
      if (q.y > yarim) continue;
      if (Math.hypot(q.x - d.x, q.y - dy) <= hiz * (k + 10) + minM * 0.5) return { k: k + 1, q };
    }
    return { k: Infinity, q: null };
  });
  let atak = -1, best = Infinity;
  bilgi.forEach((b, i) => { if (b.k < best) { best = b.k; atak = i; } });
  if (D.length === 1 && best > 30) atak = -1;
  // TAKIM ARKADAŞI İNSAN topa yakınsa (veya benden önce yetişecekse) bot topa ATLAMAZ: geri çekilir, destek/kaleci olur
  if (atak >= 0 && insanlar && insanlar.length) {
    const ik = Math.min(...insanlar.map(h => Math.max(0, Math.hypot(h.x - bx, V(h.y) - by) - minM) / hiz));
    if (ik <= best + 18) atak = -1;
  }
  // top henüz bizim yarıda değilse en yakın disk "hazır" bekler (hemen saldırmaz); tek disk varsa o kaleci olur
  let bekleyen = -1;
  if (atak < 0 && D.length > 1) { let bd = 1e9; D.forEach((d, i) => { const m = Math.hypot(d.x - bx, V(d.y) - by); if (m < bd) { bd = m; bekleyen = i; } }); }
  let kaleci = -1, kY = -1;
  D.forEach((d, i) => { if (i === atak || i === bekleyen) return; const y = V(d.y); if (kaleci < 0 || y < kY) { kaleci = i; kY = y; } });
  if (kaleci < 0 && atak < 0 && bekleyen < 0) kaleci = 0;
  // KALE TEHDİDİ: top yörüngesi (duvar sekmeleriyle) kale ağzından içeri giriyorsa tüm savunma o noktaya kapanır
  const tehditP = iz.find(p => p.y <= G.ust + t.r + 12 * f && p.x > G.kSol - t.r && p.x < G.kSag + t.r) || null;
  const blok = (yon, h) => { const ky = G.ust + 44 * f; return [kisitla(tehditP.x + yon * (r * 2 + 4), G.sol + r, G.sag - r), ky, h]; };
  const giris = iz.find(p => p.y <= yarim), hx = giris ? giris.x : bx;
  const hazirX = kisitla(G.cx + (hx - G.cx) * 0.6, G.sol + r, G.sag - r), hazirY = G.mid - 105 * f;

  let destekSay = 0;
  D.forEach((d, i) => {
    const dyv = V(d.y);
    if (i === atak) {
      const q = bilgi[i].q, kk = bilgi[i].k;
      if (geri && duvarYakin(bx, by)) {                                           // geri çekil: topun yanından çık, sonra başka açıyla gel
        const cx0 = G.cx - bx, cy0 = (G.mid - 40 * f) - by, m0 = Math.hypot(cx0, cy0) || 1;
        botGit(o, d, alt, bx + cx0 / m0 * minM * 3.2, by + cy0 / m0 * minM * 3.2, hiz); return;
      }
      let ax = nisan(q), ay = aimY;
      const yanD = q.x - G.sol < t.r + 44 * f || G.sag - q.x < t.r + 44 * f;      // top yan duvara yakın
      const arkaD = q.y - G.ust < t.r + 40 * f;                                    // top kendi kale çizgimize / arka duvara yakın
      if (yanD || arkaD) {                                                         // duvara bastırmak yok: topu duvardan kurtaracak yöne vur
        const ic = q.x < G.cx ? 1 : -1;                                             // sahanın ortasına doğru yön
        const vy2 = st.varyant === 1 ? 0.45 : 1;                                    // varyant 1: daha çok içeri doğru vur
        if (yanD && arkaD) { ax = G.cx; ay = q.y + 90 * f; }                        // köşe: sahanın içine doğru
        else if (arkaD) { ax = q.x + ic * 140 * f; ay = q.y + 55 * f; }             // arka duvar: yana + hafif ileri
        else { ax = q.x + ic * (28 + (st.varyant === 1 ? 70 : 0)) * f; ay = q.y + 200 * f * vy2; }   // yan duvar: duvar boyunca ileri, hafif içe
      }
      let ux = ax - q.x, uy = ay - q.y; const um = Math.hypot(ux, uy) || 1; ux /= um; uy /= um;
      const rx = d.x - q.x, ry = dyv - q.y;
      const boyunca = rx * ux + ry * uy, dik = -rx * uy + ry * ux, yakin = Math.hypot(rx, ry);
      const hizali = boyunca < -minM * 0.4 && Math.abs(dik) < minM * 0.8 + 12;   // topun arkasında, vuruş çizgisinin üzerindeyiz
      st.bek = hizali ? st.bek + 1 : 0;
      // VURUŞ ZAMANLAMASI: gelen top yaklaşınca (<=8 tick) ya da duran top için kısa bir bekleyişten sonra vur; hemen atılma yok
      let vur = hizali && yakin < minM + 90 * f && (hizTop > 2 ? kk <= 6 : st.bek >= 26);
      // Vuruş en fazla 8 adım sürer, sonra 30 adım geri çekilip yeniden hizalanır: top duvara sıkıştırılmaz
      if (vur) {
        if (!st.vBas) { st.vBas = o.tick; st.hata = Math.random() < 0.65 ? (Math.random() - 0.5) * 2 * 90 * f : 0; st.akilli = Math.random() < BOT_AKILLI_NISAN; }
        const gec = o.tick - st.vBas;
        if (gec > 8) { if (gec < 38) vur = false; else st.vBas = o.tick; }
      } else if (st.vBas && o.tick - st.vBas > 60) st.vBas = 0;
      if (vur) botGit(o, d, alt, q.x + ux * minM * 0.6, q.y + uy * minM * 0.6, hiz * BOT_VURUS);
      else if (boyunca < -minM * 0.4) botGit(o, d, alt, q.x - ux * (minM + 10), q.y - uy * (minM + 10), hiz);   // arkaya geç ve bekle
      else {                                                                      // topun önündeyiz: yandan dolan, kendi kaleye vurma
        const yan = dik >= 0 ? 1 : -1;
        botGit(o, d, alt, q.x - ux * (minM + 16) - uy * yan * (minM + 18), q.y - uy * (minM + 16) + ux * yan * (minM + 18), hiz);
      }
    } else if (i === bekleyen) {
      if (tehditP) { const b = blok(1, hiz * BOT_SAVUNMA); botGit(o, d, alt, b[0], b[1], b[2]); }   // tehlike: kaleyi kapat
      else { const p = uzak(hazirX, hazirY); botGit(o, d, alt, p[0], p[1], hiz); }                  // hazır bekleme noktası
    } else if (i === kaleci) {
      const ky = G.ust + 44 * f;
      let kx = G.cx + (bx - G.cx) * 0.45 + st.kh, h = hiz;
      const gelen = iz.find(p => p.y <= ky + 20 * f);                            // top kaleye geliyorsa yörüngeyi kes
      if (tehditP) { kx = tehditP.x + st.kh * 0.6; h = hiz * BOT_SAVUNMA; }
      else if (gelen && (alt ? -g.vy : g.vy) < -0.8) { kx = gelen.x; h = hiz * 1.05; }
      kx = kisitla(kx, G.kSol + 8 * f, G.kSag - 8 * f);
      const kp = (tehditP || hizTop > 3) ? [kx, ky] : uzak(kx, ky);               // kaleci, tehlikede topun yolundan ASLA kaçmaz
      botGit(o, d, alt, kp[0], kp[1], h);
    } else {
      const yan = (destekSay++ % 2 ? 1 : -1);
      if (tehditP) { const b = blok(-yan, hiz * BOT_SAVUNMA); botGit(o, d, alt, b[0], b[1], b[2]); return; }
      const dy0 = G.mid - 78 * f, dx0 = G.cx + (bx - G.cx) * 0.7 + yan * 42 * f;
      const sp = uzak(kisitla(dx0, G.sol + r, G.sag - r), dy0); botGit(o, d, alt, sp[0], sp[1], hiz);
    }
  });
}
const BOT_SEVIYE = { hiz: 0.9, gec: 6, hata: 45, kos: true, guclu: true };
function botAdim(o) {
  const S = durum(o), takim = renk => S.D.filter(d => d.renk === renk);
  if (o.tick % 3 !== 0) return;                                   // karar ~20 Hz (insana yakın tepki)
  NF.bot(S, o.botRenk, takim(o.botRenk), BOT_SEVIYE);
  if (o.insan < o.T) {   // insan takımında boş kalan yerler
    const ir = o.botRenk === 'mavi' ? 'kirmizi' : 'mavi', tk = takim(ir), eski = tk.slice(0, o.insan).map(d => Object.assign({}, d.gir));
    NF.bot(S, ir, tk, BOT_SEVIYE);
    eski.forEach((g, i) => { tk[i].gir = g; });
  }
}

// 8 SANİYE KURALI: top bir takımın yarı sahasında 8 sn'den fazla kalırsa rakibe +1 gol (istemci 5. saniyede o takımı uyarır).
function yarimKontrol(o) {
  if (o.gol.aktif) return;
  const t = o.top, G = o.G;
  const s = t.y > G.mid + 1 ? 'mavi' : t.y < G.mid - 1 ? 'kirmizi' : '';   // mavi alt yarı, kırmızı üst yarı; orta çizgi tarafsız
  if (s !== o.ySide) { o.ySide = s; o.yTick = 0; }
  else if (s && ++o.yTick >= YARIM_CEZA) golBaslat(o, s === 'mavi' ? 'kirmizi' : 'mavi', true);
}

function durum(o) {   // oda -> fizik durumu
  return { G: o.G, top: o.top, D: o.liste.map(x => { x[0].renk = x[1]; return NF.hazirla(x[0]); }), dm: o.dm, santra: o.santra };
}
function izle(o) { for (const [d] of o.liste) { d.hedefX = d.x; d.hedefY = d.y; } }
function adim(o) {
  const t = o.top, G = o.G;
  if (o.sayac > 0) { o.sayac--; o.santraT = o.tick; const S = durum(o); S.donuk = true; NF.adim(S); izle(o); return; }

  if (o.gol.aktif) {
    o.gol.z--;
    t.x += t.vx; t.y += t.vy; t.vx *= 0.85; t.vy *= 0.85; NF.file(t, o.G);
    { const S = durum(o); S.donuk = true; S.santra = ''; NF.adim(S); izle(o);   // gol anında diskler hareket edebilir (top ağda)
      for (const [d] of o.liste) if (d.gir && d.gir.ham !== undefined) { d.gir.b = d.gir.ham; d.gir.tut = 0; } }
    if (o.gol.z <= 0) {
      if (o.bitenKim) {
        if (o.v2) macBitirV2(o, o.bitenKim, 'bitti');
        else macBitir(o, rolOf(o, o.bitenKim), 'bitti');
      } else santraSifirla(o);
    }
    return;
  }

  if (o.mt > 0) o.mt--;
  if (o.mt === 0 && !o.altin) {                         // süre doldu
    if (o.skorM !== o.skorK) {
      const kz = o.skorM > o.skorK ? 'mavi' : 'kirmizi';
      if (o.v2) macBitirV2(o, kz, 'bitti'); else macBitir(o, rolOf(o, kz), 'bitti');
      return;
    }
    o.altin = true; o.mt = ALTIN_SURE;                  // eşitlik: altın gol
    yayin(o, { k: 'alt' });
  }
  if (o.bot) botAdim(o);
  const sn = NF.adim(durum(o));
  for (const [d] of o.liste) { if (d.gir && (d.gir.b & 3)) d.gt = 6; else if (d.gt > 0) d.gt--; }   // şut tuşu görünümü (kısa dokunuş da görünsün)
    for (const [d] of o.liste) if (d.gir && d.gir.ham !== undefined) { d.gir.b = d.gir.ham; d.gir.tut = 0; }
  izle(o);
  if (sn.temas) NF.golKaydi(o.dok || (o.dok = []), sn.temas, o.tick);
  if (sn.dokunan) { o.sonVuran = sn.dokunan; if (o.santra) o.santra = ''; }
  if (sn.vur) olay(o, 1);
  if (sn.direk) olay(o, 2);
  if (sn.gol) golBaslat(o, sn.gol);
  if (o.santra && o.tick - o.santraT > SANTRA_SURE) o.santra = '';
}

// Anlık görüntü. 1v1: k:'s'   Takım: k:'s2'  (m ve r dizileri 2*T sayı: [x0,y0,x1,y1,...])
// q: santra hakkı (0 yok, 1 mavi, 2 kırmızı) • ys: topun bulunduğu yarı (0 orta, 1 mavi, 2 kırmızı) • yt: o yarıda kaç adımdır
// ---- TAM MAÇ KAYDI: ~12 Hz, tamsayı konumlar, kare başına [saniye, skorM, skorK, top x,y, diskler...] ----
function kayitKare(o) {
  if (o.sayac > 0 || o.tick % 5 !== 0) return;
  if (!o.rec) o.rec = { f: [], g: [] };
  if (o.rec.f.length > 2600) return;                     // ~3.6 dk üstü kaydedilmez (güvenlik)
  const f = [Math.round(o.tick * STEP / 100) / 10, o.skorM, o.skorK, Math.round(o.top.x), Math.round(o.top.y)];
  for (const d of o.dk.mavi) f.push(Math.round(d.x), Math.round(d.y));
  for (const d of o.dk.kirmizi) f.push(Math.round(d.x), Math.round(d.y));
  o.rec.f.push(f);
}
function kayitPaketle(o) {
  try {
    if (!o.rec || o.rec.f.length < 5) return null;
    const dl = [], prev = [];
    o.rec.f.forEach((f, i) => { dl.push(i === 0 ? f : f.map((v, j) => j < 3 ? v : v - (o.rec.f[i - 1][j] || 0))); });
    const rec = { v: 1, T: o.T, hz: 12, f: dl,
      g: o.rec.g, oy: o.roller.map(r => { const q = o.oy[r]; return q ? { rol: r, renk: q.renk, slot: q.slot, ko: q.ko || '' } : null; }).filter(Boolean) };
    return zlib.gzipSync(Buffer.from(JSON.stringify(rec))).toString('base64');
  } catch (e) { console.error('[KAYIT]', e.message); return null; }
}
function goruntu(o) {
  o.tick++;
  kayitKare(o);
  const t = o.top;
  const g = o.gol.aktif ? (o.gol.kim === 'mavi' ? 1 : 2) : 0, v = o.sonVuran === 'kirmizi' ? 1 : 0;
  const durumDegisti = g !== o.sSonG || v !== o.sSonV;
  const r = q => Math.round(q * 10) / 10;
  const b = [r(t.x), r(t.y), r(t.vx), r(t.vy), Math.round(t.aci * 100) / 100];
  const m = [], rk = [];
  for (const d of o.dk.mavi) m.push(r(d.x), r(d.y));
  for (const d of o.dk.kirmizi) rk.push(r(d.x), r(d.y));
  const e = [];
  for (const d of o.dk.mavi.concat(o.dk.kirmizi)) e.push(r(d.vx), r(d.vy), (d.sbek || 0) + (d.u1 ? 1000 : 0) + (d.sp ? 2000 : 0) + (d.u2 ? 4000 : 0) + (d.gt > 0 ? 8000 : 0) + 1000 * ((d.xa === 3 ? 16 : 0) + 32 * Math.min(63, d.xt | 0) + 2048 * Math.min(63, d.kt | 0) + 131072 * (d.ss | 0) + 536870912 * (d.gw | 0) + 34359738368 * Math.round((d.gs || 0) * 4)), d.bek || 0);
  const now = Date.now();
  const q = o.santra === 'mavi' ? 1 : o.santra === 'kirmizi' ? 2 : 0, ys = o.ySide === 'mavi' ? 1 : o.ySide === 'kirmizi' ? 2 : 0;
  const anahtar = b.join() + '|' + m.join() + '|' + rk.join() + '|' + g + v + '|' + Math.ceil(o.sayac / 60) + '|' + q + ys + '|' + Math.ceil(o.mt / 60) + o.altin;
  if (g === 0 && !durumDegisti && anahtar === o.sSonAnahtar && now - o.sSonZaman < 250) return;   // hiçbir şey kıpırdamıyor: bant genişliği harcama
  o.sSonAnahtar = anahtar; o.sSonZaman = now; o.sSonG = g; o.sSonV = v;
  yayin(o, { k: o.v2 ? 's2' : 's', t: zaman(o), b: b, m: m, r: rk, e: e, g: g, z: o.gol.z, v: v, c: o.sayac, q: q, ys: ys, yt: o.yTick, mt: Math.ceil(o.mt / 60), al: o.altin ? 1 : 0,
    x: o.dk.mavi.concat(o.dk.kirmizi).map(d => (d.k1p | 0) + 32 * (d.k2p | 0) + 1024 * (d.up | 0) + (d.o1 ? 8192 : 0) + (d.o2 ? 16384 : 0) + 32768 * (d.t1 | 0) + 524288 * (d.t2 | 0)) }, true);   // şut/XS tuş sayaçları: istemci tahmini sunucuyla aynı olsun
}

/* ---------------- Maç yaşam döngüsü ---------------- */
const rolOf = (o, renk) => (o.oy.a && o.oy.a.renk === renk) ? 'a' : 'b';
const digerRol = r => r === 'a' ? 'b' : 'a';
const renkOf = (o, rol) => o.oy[rol] ? o.oy[rol].renk : (o.bot && rol === 'b' ? o.botRenk : null);   // 1v1 bot: 'b' = bot

function odaKapat(o, gecikme) {
  o.bitti2 = true;
  bitenler.set(o.id, Date.now());
  setTimeout(() => {
    for (const r of o.roller) { const oy = o.oy[r]; if (oy && oy.ws) { oy.ws.oy = null; try { oy.ws.close(); } catch (_) {} } }
    odalar.delete(o.id);
  }, gecikme || 0);
}
function macBitir(o, kazRol, neden) {          // 1v1
  if (o.bitti2) return;
  const kazRenk = renkOf(o, kazRol);
  yayin(o, { k: 'son', w: kazRenk, m: o.skorM, r: o.skorK, n: neden });
  const golOf = rol => renkOf(o, rol) === 'mavi' ? o.skorM : o.skorK;
  sonucBildir({ mid: o.id, kazanan: kazRol, gol: { a: golOf('a'), b: golOf('b') }, neden: neden, sure: Date.now() - o.t0, rec: kayitPaketle(o) });
  odaKapat(o, 2500);
}
function macBitirV2(o, kazRenk, neden) {       // 2v2 / 3v3: kazanan takım rengi
  if (o.bitti2) return;
  yayin(o, { k: 'son', w: kazRenk, m: o.skorM, r: o.skorK, n: neden });
  sonucBildir({ mid: o.id, mod: 'v' + o.T, kazanan: kazRenk, gol: { mavi: o.skorM, kirmizi: o.skorK }, neden: neden, sure: Date.now() - o.t0, rec: kayitPaketle(o) });
  odaKapat(o, 2500);
}
function macIptal(o) {
  if (o.bitti2) return;
  yayin(o, { k: 'iptal' });
  odaKapat(o, 500);
}
function oyuncuAyrildi(o, rol) {
  if (o.bitti2) return;
  if (!o.basladi || Date.now() - o.t0 < MIN_MAC_MS) return macIptal(o);
  if (o.v2 && o.bot) {
    const oy = o.oy[rol]; if (oy) oy.ayrildi = true;
    if (o.roller.every(r => o.oy[r] && o.oy[r].ayrildi)) macIptal(o);   // bütün insanlar gitti
    return;
  }
  if (o.v2) {
    const oy = o.oy[rol]; if (oy) oy.ayrildi = true;
    const takimGitti = renk => o.roller.filter(r => o.oy[r] && o.oy[r].renk === renk).every(r => o.oy[r].ayrildi);
    const mg = takimGitti('mavi'), kg = takimGitti('kirmizi');
    if (mg && kg) return macIptal(o);
    if (mg) return macBitirV2(o, 'kirmizi', 'ayrildi');
    if (kg) return macBitirV2(o, 'mavi', 'ayrildi');
    return;                                   // takımdan biri gitti, diğerleri devam ediyor
  }
  macBitir(o, digerRol(rol), 'ayrildi');
}

/* ---------------- Sonucu Hugging Face'e bildir (imzalı, tekrar denemeli) ---------------- */
function sonucBildir(sonuc) {
  if (String(sonuc.mid).startsWith('yt-')) return;   // yük testi maçı: bildirilmez
  if (!HF_URL || !SECRET || typeof fetch !== 'function') { console.warn('[SONUC] HF_URL/MAC_SECRET yok, bildirilemedi:', sonuc.mid); return; }
  const govde = JSON.stringify(sonuc);
  const imza = crypto.createHmac('sha256', SECRET).update(govde).digest('hex');
  const bekleme = [1000, 3000, 8000, 20000, 45000, 90000, 180000, 300000];
  let deneme = 0;
  const dene = async () => {
    const ctl = new AbortController(), zt = setTimeout(() => ctl.abort(), 20000);
    try {
      const r = await fetch(HF_URL + '/internal/mac-sonuc', { method: 'POST', headers: { 'content-type': 'application/json', 'x-sig': imza }, body: govde, signal: ctl.signal });
      if (r.ok) { console.log('[SONUC] iletildi', sonuc.mid); return; }
      if (r.status >= 400 && r.status < 500 && r.status !== 429 && r.status !== 408) { console.error('[SONUC] reddedildi', r.status, sonuc.mid); return; }
      throw new Error('http ' + r.status);
    } catch (e) {
      if (deneme >= bekleme.length) { console.error('[SONUC] VAZGEÇİLDİ', sonuc.mid, e.message); return; }
      setTimeout(dene, bekleme[deneme++]);
    } finally { clearTimeout(zt); }
  };
  dene();
}

// 2x HIZ: her adımda fizik iki kez işler; maç süresi ve 8 sn kuralı iki kez saymaz
function ikinciAdim(o) {
  if (o.dm !== 'hiz' || o.bitti2 || o.sayac > 0 || o.gol.aktif) return;
  const mt = o.mt, yt = o.yTick, ys = o.ySide;
  adim(o);
  if (o.mt < mt) o.mt = mt;
  if (!o.gol.aktif && o.ySide === ys) o.yTick = yt;
}

/* ---------------- Yük ölçümü ve test maçları ---------------- */
const olc = { adim: 0, is: 0, t: Date.now(), hz: 60, yuk: 0 };   // hz: saniyede işlenen fizik adımı (sağlıklıyken 60), yuk: fiziğe giden zaman %
setInterval(() => {
  const simdi = Date.now(), sn = (simdi - olc.t) / 1000 || 1;
  olc.hz = dongu ? Math.round(olc.adim / sn) : 60; olc.yuk = Math.round(olc.is / (sn * 10));
  olc.adim = 0; olc.is = 0; olc.t = simdi;
}, 2000);
function testSurdur(o) {   // test maçı gol / 8 sn kuralı / süre yüzünden bitmez, top hareket eder (gerçek maç kadar iş yapsın)
  o.skorM = 0; o.skorK = 0; o.mt = MAC_SURE; o.yTick = 0;
  if (o.tick % 90 === 0) { o.top.vx = Math.random() * 12 - 6; o.top.vy = Math.random() * 12 - 6; }
}

/* ---------------- Ana döngü: tüm odalar sabit 60 Hz ---------------- */
let dongu = null, sonHr = 0n, birikim = 0;
function donguBaslat() {
  if (dongu) return;
  sonHr = process.hrtime.bigint(); birikim = 0;
  dongu = setInterval(() => {
    const now = process.hrtime.bigint();
    birikim += Number(now - sonHr) / 1e6; sonHr = now;
    if (birikim > 250) birikim = 250;
    let n = 0; const olcBas = process.hrtime.bigint();
    while (birikim >= STEP && n < 8) {
      birikim -= STEP; n++;
      for (const o of odalar.values()) if (o.basladi && !o.bitti2) {
        try { if (o.test) testSurdur(o); adim(o); ikinciAdim(o); if (!o.bitti2) goruntu(o); }
        catch (e) { console.error('ODA HATASI', e && e.stack || e); o.bitti2 = true; try { macIptal(o); } catch (_) {} }
      }
    }
    olc.adim += n; olc.is += Number(process.hrtime.bigint() - olcBas) / 1e6;
    if (!odalar.size) { clearInterval(dongu); dongu = null; }
  }, 4);
}

/* ---------------- Bakım (1 sn) ---------------- */
setInterval(() => {
  const now = Date.now();
  for (const o of [...odalar.values()]) {
    if (o.bitti2) continue;
    if (!o.basladi) {
      if (now - o.olusma > ODA_BEKLEME_MS) macIptal(o);
      continue;
    }
    const gidenler = [];
    for (const r of o.roller) {
      const oy = o.oy[r];
      if (!oy || oy.ayrildi) continue;
      if (oy.bagli && now - oy.gor > SUSKUNLUK_MS) { try { oy.ws.terminate(); } catch (_) {} }
      if (!oy.bagli && oy.kopus && now - oy.kopus > KOPMA_TOLERANS) gidenler.push(r);
    }
    if (o.v2) { for (const r of gidenler) { if (o.bitti2) break; oyuncuAyrildi(o, r); } continue; }
    if (gidenler.length === 2) macIptal(o);
    else if (gidenler.length === 1) oyuncuAyrildi(o, gidenler[0]);
  }
  for (const [id, t] of bitenler) if (now - t > 4 * 3600e3) bitenler.delete(id);
}, 1000);

/* ---------------- HTTP ---------------- */
const CORS = { 'Access-Control-Allow-Origin': '*', 'Access-Control-Allow-Methods': 'GET,OPTIONS' };
const server = http.createServer((req, res) => {
  if (req.method === 'OPTIONS') { res.writeHead(204, CORS); return res.end(); }
  const yol = req.url.split('?')[0];
  if (yol === '/health' || yol === '/') {
    res.writeHead(200, Object.assign({ 'Content-Type': 'application/json', 'Cache-Control': 'no-store' }, CORS));
    return res.end(JSON.stringify({ ok: 1, v: '4.0', odalar: odalar.size, test: [...odalar.values()].filter(o => o.test).length, hz: olc.hz, yuk: olc.yuk, ram: Math.round(process.memoryUsage().rss / 1048576) }));
  }
  res.writeHead(404, CORS); res.end();
});
server.on('connection', s => { try { s.setNoDelay(true); } catch (_) {} });   // Nagle kapalı: düşük ping

/* ---------------- WebSocket ---------------- */
const wss = new WebSocketServer({ server, maxPayload: 2048, perMessageDeflate: false });
const EMOJI_ID = /^[a-z0-9_]{1,24}$/;

function odayaAl(ws, p) {
  const T = (p.m === 2 || p.m === 3 || p.m === 4) ? p.m : 1, bot = p.bot === 1;
  if (bitenler.has(p.mid)) return gonder(ws, { k: 'iptal' }), ws.close();
  let o = odalar.get(p.mid);
  if (!o) { o = yeniOda(p.mid, T, bot, p.r === 'mavi' ? 'kirmizi' : 'mavi', bot ? (p.n | 0) : T); o.dm = p.dm; o.test = p.mid.startsWith('yt-'); if (bot && o.dm === 'kafa') for (const d of o.dk[o.botRenk]) d.r = o.G.dr * KAFA_CARPAN; if (o.dm === 'buz') o.top.surtunme = BUZ_SURTUNME; odalar.set(p.mid, o); donguBaslat(); }
  if (o.bitti2 || o.T !== T || o.bot !== bot) return gonder(ws, { k: 'iptal' }), ws.close();
  let oy = o.oy[p.p];
  if (T === 1) {
    const diger = o.oy[digerRol(p.p)];
    if (diger && diger.renk === p.r) return ws.close();            // aynı renk iki oyuncu: olmamalı
  }
  if (!oy) oy = o.oy[p.p] = { rol: p.p, renk: p.r, slot: T > 1 ? p.s : 0, ws: null, bagli: false, gor: 0, kopus: 0, gSeq: 0, emojiT: 0, ayrildi: false, ko: p.ko };
  else if (oy.renk !== p.r) return ws.close();
  if (!o.basladi) {                                                  // KARAKTER İSTATİSTİKLERİ: maç başlamadan diskin büyüklük / hız / şut değerleri uygulanır
    const d = diskOf(o, oy);
    d.C = statC(p.ko); d.r = o.G.dr * d.C.boy * (o.dm === 'kafa' ? KAFA_CARPAN : 1);
  }
  if (p.ko) oy.ko = p.ko;
  if (oy.ws && oy.ws !== ws) { oy.ws.oy = null; try { oy.ws.close(); } catch (_) {} }
  oy.ws = ws; oy.bagli = true; oy.gor = Date.now(); oy.kopus = 0;
  ws.oy = oy; ws.oda = o;
  gonder(ws, { k: 'ok' });
  o.sSonAnahtar = '';
  if (o.basladi) gonder(ws, { k: 'go' });
  else if (o.roller.every(r => o.oy[r] && o.oy[r].bagli)) {          // herkes hazır: maç başlıyor
    o.basladi = true; o.t0 = Date.now();
    yayin(o, { k: 'go' });
  }
}

wss.on('connection', ws => {
  ws.canli = true; ws.oy = null; ws.oda = null; ws.msjSay = 0; ws.msjT = Date.now();
  const zt = setTimeout(() => { if (!ws.oy) ws.terminate(); }, 15000);
  ws.on('pong', () => { ws.canli = true; });
  ws.on('message', raw => {
    ws.canli = true;
    const now = Date.now();
    if (now - ws.msjT > 1000) { ws.msjT = now; ws.msjSay = 0; }
    if (++ws.msjSay > 200) return;
    let m; try { m = JSON.parse(raw); } catch (_) { return; }
    if (!m || typeof m !== 'object') return;
    if (m.k === 'hi') {
      if (ws.oy) return;
      const p = biletCoz(m.tk);
      if (!p) { gonder(ws, { k: 'iptal' }); return ws.close(); }
      return odayaAl(ws, p);
    }
    const oy = ws.oy, o = ws.oda;
    if (!oy || !o || o.bitti2) return;
    oy.gor = now;
    switch (m.k) {
      case 'pi': if (typeof m.t === 'number') gonder(ws, { k: 'po', t: m.t }); break;
      case 'i': {   // joystick (x,y: dünya yönü, -1..1) + tuşlar (b: 1 şut, 2 güçlü, 4 koşu)
        let x = +m.x, y = +m.y;
        if (!isFinite(x) || !isFinite(y) || !o.basladi) return;
        if (typeof m.n === 'number') { if (m.n <= oy.gSeq && oy.gSeq - m.n < 50) return; oy.gSeq = m.n; }
        const u = Math.hypot(x, y); if (u > 1) { x /= u; y /= u; }
        const d = diskOf(o, oy), b = (m.b | 0) & 7, tut = ((d.gir && d.gir.tut) | 0) | b;
        d.gir = { x: x, y: y, b: tut, ham: b, tut: tut };   // basıp bırakma aynı anda gelse de bir adım "basılı" sayılır
        break;
      }
      case 'e': {                                                // emoji: diğer herkese ilet (takım modunda kimin gönderdiği de gider)
        if (typeof m.id !== 'string' || !EMOJI_ID.test(m.id) || now - oy.emojiT < 500) return;
        oy.emojiT = now;
        for (const r of o.roller) {
          if (r === oy.rol) continue;
          const dg = o.oy[r];
          if (dg) gonder(dg.ws, o.v2 ? { k: 'e', id: m.id, c: oy.renk, s: oy.slot } : { k: 'e', id: m.id });
        }
        break;
      }
      case 'bye': ws.oy = null; oy.ws = null; oy.bagli = false; oyuncuAyrildi(o, oy.rol); break;
    }
  });
  ws.on('close', () => {
    clearTimeout(zt);
    const oy = ws.oy;
    if (oy && oy.ws === ws) { oy.ws = null; oy.bagli = false; oy.kopus = Date.now(); if (ws.oda) diskOf(ws.oda, oy).gir = { x: 0, y: 0, b: 0 }; }
  });
  ws.on('error', () => {});
});
setInterval(() => {
  for (const ws of wss.clients) { if (!ws.canli) { try { ws.terminate(); } catch (_) {} continue; } ws.canli = false; try { ws.ping(); } catch (_) {} }
}, 20000);

process.on('uncaughtException', e => console.error('uncaughtException', e && e.stack || e));
process.on('unhandledRejection', e => console.error('unhandledRejection', e));
wss.on('error', () => {});
['SIGTERM', 'SIGINT'].forEach(s => process.on(s, () => process.exit(0)));
server.listen(PORT, () => console.log('NOXBALL maç sunucusu v3.0 :' + PORT));