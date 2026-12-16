# Simplification and Tightening Notes (`paper.tex` / `paper.pdf`)

This document summarizes the mathematical tightenings, proof simplifications, and typesetting refinements applied in producing the publication-ready manuscript [paper.tex](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-15/paper.tex) and compiled PDF [paper.pdf](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-15/paper.pdf) from [SOLUTION.md](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-15/SOLUTION.md) and [REVISION_NOTES.md](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-15/REVISION_NOTES.md).

---

## 1. Summary of Mathematical Tightenings

| Component | Previous (`SOLUTION.md`) | Tightened (`paper.tex`) | Improvement & Mechanism |
|---|---|---|---|
| **Lemma 1** ($\Gamma + 1$ bound) | $\ln(\Gamma + 1) \le \varepsilon + k\ln(en) + 1$ (via $\Gamma + 1 \le 2\Gamma$) | $\Gamma + 1 < e^{\varepsilon}(en)^k$, so $\ln(\Gamma + 1) < \varepsilon + k\ln(en)$ for all $n \ge 2, k \ge 1, \varepsilon \ge 0$ | Eliminates the additive $+1$ everywhere (and saves a factor of $2$ in Theorem 3) via a 2-line Taylor series bound: $e^k > \frac{k^{k-1}}{(k-1)!} + \frac{k^k}{k!} = 2\frac{k^k}{k!}$ implies $\binom{nk}{k} < \frac{1}{2}(en)^k$, and $\Gamma \ge 2$ gives $\Gamma + 1 \le \frac{3}{2}\Gamma < \frac{3}{4}e^\varepsilon(en)^k$. |
| **Lemmas 3(2) & 4(2)** (Biased Level-1 & Assouad $\chi^2$) | Restricted to $\gamma \in (0, \frac{1}{4}]$ with upper bound $57\gamma^2$ | Holds for **all** $\gamma \in (0, \frac{1}{2})$ with the exact sharp factor $\frac{32\gamma^2}{(1 - 4\gamma^2)^2}$ | Removes premature numerical rounding ($\frac{512}{9} \to 57$) from the core lemmas, allowing optimal $\gamma$-tuning in Theorem 1. |
| **Theorem 1(1)** (Population MSE) | $\min\!\big(\frac{1}{16},\; \frac{d}{480\, n(\varepsilon + k\ln(en) + 1)}\big)$ | $\min\!\big(\frac{1}{40},\; \frac{d}{100\, n(\varepsilon + k\ln(en))}\big)$ | **$4.8\times$ sharper MSE constant** (from $480 \to 100$) via three compounding tightenings: (i) exact symmetric Hellinger-to-$\chi^2$ inequality $H^2(p, q) \le \frac{1}{16}(\chi^2(p\|q) + \chi^2(q\|p))$ from $(u^2+v^2)(u+v)^2 - 8u^2v^2 = (u-v)^2(u^2+4uv+v^2) \ge 0$ (removes the factor-of-$2$ loss of $D_{\mathrm{KL}} \le \chi^2$ near $p=q$); (ii) optimal bias tuning maximizing $2\gamma^2(\frac{3}{4} - B\gamma)$ at $B\gamma = \frac{1}{2}$ instead of $\frac{1}{4}$ (another $2\times$ gain); (iii) setting $\gamma_0 = \frac{1}{2\sqrt{5}}$ so $1 - 4\gamma_0^2 = \frac{4}{5}$. |
| **Theorem 1(2)** (Empirical MSE) | $\min\!\big(\frac{1}{64},\; \frac{d}{1920\, n(\varepsilon + k\ln(en) + 1)}\big)$ for $n \ge 64$, $d \ge 1920(\varepsilon + k\ln(en)+1)$ | Universal $L^2$-Minkowski bound $(\mathbb{E}[\|\hat{\mu}-\bar{x}\|_2^2])^{1/2} \ge \sqrt{P(n,d,L)} - n^{-1/2}$; explicitly $\min\!\big(\frac{1}{160},\; \frac{d}{400\, n(\varepsilon + k\ln(en))}\big)$ for $n \ge 160$, $d \ge 400(\varepsilon + k\ln(en))$ | **$4.8\times$ sharper explicit constant** ($1920 \to 400$) and **$4.8\times$ smaller dimension threshold** ($400 L$ vs. $1920(L+1)$); the universal Minkowski form further loses **zero** asymptotic factor as $d/L \to \infty$ (up to $19.2\times$ tighter MSE than the earlier $1920$ bound). |
| **Theorem 2** (Attribute Selection) | $n\alpha^2(\varepsilon + k\ln(en) + 1) \ge \frac{D}{64}$; empirical threshold $\alpha \ge 4\sqrt{\frac{\ln(6D)}{n}}$ | $n\alpha^2(\varepsilon + k\ln(en)) \ge \frac{25}{1024} D > \frac{D}{41}$; empirical threshold $\alpha \ge \sqrt{\frac{8\ln(6D)}{n}}$ | **$1.56\times$ sharper constant** (keeping $(\frac{5}{32})^2 = \frac{25}{1024}$ instead of rounding $\frac{5}{16} > \frac{1}{4}$), drops $+1$ from $\varepsilon + k\ln(en)$, and tightens the empirical Hoeffding threshold by $\sqrt{2}$ (matching the exact union bound $D e^{-n\alpha^2/8} \le \frac{1}{6}$). |
| **Theorem 3** (Realizable Parity Learning) | $n \ge 2^{(d-2)/(k+1)} e^{-1 - \varepsilon/(k+1)}$ | $n > 2^{(d-1)/(k+1)} e^{-(k+\varepsilon)/(k+1)}$ | Eliminates the factor-of-$2$ loss from $\Gamma + 1 \le 2\Gamma$ using $\Gamma + 1 < e^\varepsilon(en)^k$ directly, and keeps the exact exponent $-(k+\varepsilon)/(k+1)$. |
| **Theorem 4** (Domination & Non-Robustness Barriers) | Proved in prose with implicit $\binom{nk}{k} \ge n^k$ | Explicit one-line proof of $\binom{nk}{k} = \prod_{j=0}^{k-1}\frac{nk-j}{k-j} \ge n^k$; crisp proof of Theorem 4(2) using $c_\varepsilon = \frac{1}{2}\tanh(\varepsilon/2)$ and explicit inclusion of the $r = m$ boundary term | Shorter, cleaner, and completely self-contained. |

---

## 2. Structural and Presentation Refinements

- **Publication-ready STOC/ICML-Theory style:** Stripped all internal scratchpad headings, verdict banners, self-adversarial audit meta-talk, and referee-response commentary, integrating the technical substance (e.g., the Vector-IKOS split-and-mix tightness remark and the symmetric vs. asymmetric dummy-noise contrast) as concise mathematical remarks (`Remark 1`, `Remark 2`, `Remark 3`).
- **Canonical numbering:** Configured independent theorem/lemma/corollary counters so the manuscript displays **Lemmas 1–4**, **Theorems 1–4**, and **Corollaries 1–4** cleanly.
- **Full accurate attribution preserved:** Retained complete, accurate citations and attribution throughout the Abstract, Section 1 (including Table 1), Sections 3–6, and `\begin{thebibliography}` for Asi et al. (ICML 2024), Chen–Ghazi–Kumar–Manurangsi (ITCS 2021), Bitansky–Erabelli–Garg–Ishai (STOC 2026), Wei–Singh–Agrawal–Zikas (ePrint 2026/1239), Beimel–Haitner–Nissim–Stemmer (2020), Acharya–Canonne–Sun–Tyagi (2020), Balcer–Cheu–Joseph–Mao (SODA 2021), Cheu–Ullman (STOC 2021), and Ishai–Kushilevitz–Ostrovsky–Sahai (FOCS 2006), while explicitly leaving Regime B open.
- **Updated Quantitative Scaling Table (Table 2):** Recomputed all finite-sample separation ratios using the tightened constants ($d/(400\,nL)$ and the universal Minkowski bound, plus $D/(41\,nL)$), reporting all rows honestly including the pre-asymptotic $n = 10^6$ rows ($0.3\times$–$0.4\times$), which cross $1\times$ well before $n = 10^9$ ($4.5\times$–$8.9\times$) and reach $94.3\times$–$188.6\times$ at $n = 10^{12}$.

---

## 3. Compilation Verification

- **Command:** `/opt/homebrew/bin/tectonic paper.tex` (Tectonic 0.16.9)
- **Exit code:** `0`
- **Warnings / Errors:** `0` (zero undefined references, zero undefined citations, zero overfull/underfull `\hbox` warnings, zero `hyperref` PDF string warnings)
- **Compiled page count:** **15 pages** (US Letter, 11pt, 1-inch margins, balanced final page with 2,981 characters; verified via PDFKit and automated scan confirming zero `??` or `[?]` markers).
