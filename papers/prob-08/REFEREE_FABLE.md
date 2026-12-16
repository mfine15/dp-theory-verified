# Referee Report — Open Problem #8 (ADA sample & computational complexity)

**Files reviewed:** `SOLUTION.md` (282 lines), `verify.py` (390 lines; executed, exit 0, 1.4 s).
**Primary sources checked (full text, arXiv PDFs):** Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, arXiv:2611.08699 (Nov 2026) [GLLM+26]; Lyu–Talwar, arXiv:2412.14396 (STOC'25) [LT24]; Hardt–Ullman, arXiv:1408.1655 [HU14]; Steinke–Ullman, arXiv:1410.1228 [SU15]; Nissim–Smith–Steinke–Stemmer–Ullman, arXiv:1806.06100 (NeurIPS'18) [NSS+18]; Blanc, arXiv:2302.08661.

## Verdict: **MAJOR REVISION**

The technical core of Theorem 1 Part B (Lemmas 1–2 and the World 1 → 1′ → 0 hybrid) is correct and is a clean, self-contained SU15-style argument. But the paper's headline claims are over-stated in three ways that a STOC/FOCS/COLT committee would not accept as written: (i) the proved lower bound is not better than Lyu–Talwar's Theorem 12 in its $\log k$ dependence (the $\sqrt{\log(nk)}$ loss cancels the advertised gain), so the "exact exponents matched in Regime III / gap closed" framing is wrong; (ii) the sample-and-population bound in Theorem 2B(1) is not proved at the paper's own failure probability $\beta=1/10$ (and the statement is already in NSS+18, Thm 2.3); (iii) the literature map omits LT24 Thm 12 and NSS+18 Thm 2.3, which is exactly the prior work the new results must be compared against. Several smaller bookkeeping errors are listed below. Nothing I found is *false* after re-parametrisation; it is the claimed novelty and precision that need to be rewritten.

---

## 1. Theorem-by-theorem soundness

| Result | Status | Notes |
|---|---|---|
| Thm 1, Part A (Fano) | **Holds** (constant off) | GV with pairwise inner product $\le m/4$ needs rate $1-H(3/8)\approx0.046$, not $1/16=0.0625$; use $K\le 2^{m/22}$ (or random $\pm1$ vectors + Chernoff, $K\le e^{m/64}$). Fano chain $I(J;S)\le\max_j D(\mathcal P_j^n\|\mathcal P_0^n)\le 36n\alpha^2$ is correct. |
| Thm 1, Lemma 1 (Smooth-Tent) | **Holds** | Score identity $\mathbb E[\sum_i S_i]=\frac2W\mathbb E[\mathrm{sign}(p-\tfrac12)(\tilde a-\tfrac12)]$ checked by hand (integration by parts with tent weight; boundary terms vanish) and numerically (Test 1). Deterministic bound $64W/3$ correct. Applies conditionally on any side information independent of $p$, which is how it is used. |
| Thm 1, Lemma 2(1) ($\chi^2$) | **Holds** | Exact identity verified analytically and by enumeration (Test 3). Pinsker + tensorisation correct. |
| Thm 1, Lemma 2(2) (false accusation) | **Holds** | Tilting/change of measure, truncation at $L_{\max}$, Hoeffding tail, $\ell_\infty$-net with mesh $W/4k'$, Bernstein with $\mathrm{Var}\le L_{\max}\delta_0$, union over $(172k')^{k'}$ net points – all steps re-derived; the Bernstein exponent is actually $3M\delta_0/8L_{\max}$, the paper's $M\delta_0/3L_{\max}$ is weaker, so fine. The requirement $\ln M\ge C_2k'W^2+C_3\ln(Nk')$ is right. |
| Thm 1, Step 3 (hybrid & accounting) | **Holds modulo bookkeeping gaps** | See §2, items B1–B4. Hybrid logic (TV$\le0.004$ between $W_1,W_{1'}$; TV$\le0.025$ between $W_{1'},W_0$; signal $0.2Bk'$ vs budget $n(\tau+64W/3)$) is sound. |
| Thm 1, final statement | **Over-claimed** | The proved bound is $\Omega\big(\tfrac{\min(\log k,|\mathcal X|)}{\alpha^2}+\tfrac{\min\{\sqrt k/\alpha,\ \sqrt d\,B/\alpha^2,\ |\mathcal X|/\alpha^2\}}{\sqrt{\log(nk)}}\big)$. Since $B\le\log k\le\log(nk)$, the Regime III term is **at most $\sqrt{d\log k}/\alpha^2$** – the same $\sqrt{\log k}$ dependence as LT24 Thm 12. The claim "YES ($d^{1/2}\alpha^{-2}\log k$)" in the regime table and "matching … on all exponents" in the abstract are not supported. The upper bound side is correctly cited from GLLM+26 (Thm 1.2, Thm 1.5 / Thm 5.2) – that paper exists and proves $\tilde O(\sqrt k/\alpha+1/\alpha^2)$ and $O\big((\tfrac1{\alpha^2}+\min(\tfrac{\sqrt k}{\alpha},\tfrac{\sqrt{\ln|U|}}{\alpha^2}))\log^5\tfrac{2k}{\alpha\xi}\big)$. |
| Thm 2A(1) (PMW, PMW+ECL $\in\mathsf{BPP}^{\mathsf{NP}}$) | **Holds** (constants need tightening) | Level-set bucketing + Stockmeyer approximate counting is correct; $\hat q_t(P_t)$ depends only on public history so it is post-processing (privacy unaffected). With the stated $(1\pm\alpha/8)$ ratio precision the error is $\approx0.31\alpha$, not $\le\alpha/4$; with $0.31\alpha$ the GLLM Fig. 3 potential drop $\alpha(\tfrac{7\alpha}{16}-e)-\tfrac{\alpha^2}8$ is exactly $0$. Fix: request precision $\alpha/32$ (poly cost). |
| Thm 2A(2) (barrier $\Rightarrow\mathsf{NP}\not\subseteq\mathsf{BPP}$) | **Holds** | Correct, but modest/folklore-level: PMW's only super-poly step is approximate counting. Must add the caveat that the barrier only bites when $d\lesssim n^2$ (equivalently $k\gg d/\alpha^2$), because for $d\ge n^2$ the SU15 bound is already unconditional and PMW's $n\ge\sqrt d$ is vacuous. |
| Thm 2A(3) (non-uniform) | **Holds**, one false parenthetical | "$\mathsf{NP}\not\subseteq\mathsf{P/poly}$ … hence $\mathsf{PH}$ does not collapse" is the wrong direction (Karp–Lipton gives $\mathsf{NP}\subseteq\mathsf{P/poly}\Rightarrow\mathsf{PH}=\Sigma_2$, not the converse). Delete. |
| Thm 2B(1) natural, **pure pop** $\tilde\Omega(\sqrt k/\alpha)$ | **Holds** | Direct from Lemma 1 + Azuma for unseen users (no needles needed). Straightforward $\alpha$-refinement of HU14 §3.2. |
| Thm 2B(1) natural, **sample+pop** $\tilde\Omega(\sqrt k/\alpha^2)$ | **Gap** (statement true, proof incomplete) | The argument bounds $\mathbb E[q_k(S)-q_k(\mathcal P)]\ge G:=\Omega(\sqrt k/(n\alpha\sqrt{\log}))$ and then uses "$|q_k(S)-q_k(\mathcal P)|\le2\alpha$". With failure probability $\beta$, the gap is in $[-1,1]$, so one only gets $G\le 2\alpha+\beta$, i.e. $n=\Omega(\sqrt k/(\alpha(\alpha+\beta)))$. At the paper's $\beta=1/10$ this is $\Omega(\sqrt k/\alpha)$, **not** $\sqrt k/\alpha^2$. The $\alpha^{-2}$ form needs $\beta=O(\alpha)$ (exactly LT24's "attack succeeds w.p. $\Omega(\alpha)$"), or a different final query. NSS+18 Thm 2.3 already proves $\Omega(\sqrt k/(\varepsilon^2\sqrt{\log(1/\varepsilon)}))$ for natural algorithms at failure probability $1/100$ over a universe of size $8n/\varepsilon$, so the *statement* is true and known. |
| Thm 2B(2) black-box $T$-evaluation | **Holds** | Union bound over $kT$ oracle calls with posterior of $y^*_i$ uniform on unqueried slots is correct; conditioned on no hit the mechanism is natural up to independent randomness (TV $\le0.01$). Inherits the $\beta$ caveat for the sample+pop half. Note the separation is "$T$ evaluations vs. $2\cdot10^5\,nkT$ evaluations (full enumeration)", i.e. the hard instance is tailored to $T$ – correct but not deep. |

## 2. Exact bugs / missing hypotheses

**B1 (Step 3, inconsistent thresholds).** The main case assumes $\ln|\mathcal X|>2C_3\ln(nk)$, but $k'=\lfloor(0.1\ln|\mathcal X|-C_3\ln(Nk))/(C_2W^2)\rfloor$ is **negative** for $\ln|\mathcal X|\le10C_3\ln(Nk)$. Replace the case split by $\ln|\mathcal X|\gtrless 20C_3\ln(nk)$ and redo the small-universe case accordingly.

**B2 (Small-universe case drops the factor $B$).** The edge case argues "$\sqrt d/\alpha^2=O(\sqrt{\log k}/\alpha^2)\le\log k/\alpha^2$, so Part A suffices", but the theorem's term is $\sqrt d\,B_{\rm eff}/\alpha^2$ with $B_{\rm eff}$ up to $\log k$. In that corner Part A delivers only $\log k/\alpha^2$, i.e. the stated bound is off by up to $\sqrt{\log k}$ (similarly $\sqrt{\log(1/\alpha)}$ in the $k<1/\alpha$ sub-case). Fine for $\tilde\Omega$, not for the explicit $\Omega(\cdot)$ as stated. Either weaken the statement to $\tilde\Omega$ or run Part B with adjusted constants.

**B3 ($|U_{S,b}|/N_0\le0.002$).** $|U_{S,b}|\sim\mathrm{Bin}(n,1/B)$; only in expectation is it $n/B$. The bound needs a Chernoff step with a union over $B$ buckets (this is presumably why $\ln(2B)$ appears in $N_0$); then $|U_{S,b}|/N_0\le0.003$ w.h.p. One sentence, but currently missing.

**B4 (Hoeffding across queries).** The $0.5\alpha$ population-noise bound must be a union over all $k'2^B\le k$ realised queries of a Hoeffding bound on an average of $N$ independent bits (not per-bucket bounds, which would cost $\sqrt{B}$). The text is ambiguous; state it explicitly.

**B5 (Part A constant).** GV rate: $1/16\to\le 1-H(3/8)\approx 0.0456$ (see table).

**B6 (Thm 2A precision).** $(1\pm\alpha/8)$ ratio precision gives error $\approx0.313\alpha$, not $\le\alpha/4$; with it, Lemma 5.1 of GLLM+26 gives zero potential decrease. Tighten to $\alpha/32$.

**B7 (Thm 2A(3)).** Remove "hence PH does not collapse".

**B8 (Thm 2B(1), sample+pop).** Missing hypothesis $\beta=O(\alpha)$, or replace the expectation argument (see table). As stated at $\beta=1/10$ the proof gives only $\sqrt k/\alpha$.

**B9 (`verify.py`).** Test 4's "LB" omits the $1/\sqrt{\log(nk)}$ factor that Theorem 1 actually has; with the theorem's own formula the UB/LB ratios in those four cases are 4.8–76, not 1.0–1.9, so "matching exponents" is not what the script checks. Test 2's quoted thresholds ($k\asymp n^2\alpha^4=0.01$, $k\asymp n^2\alpha^2=4$) are off by 3–4 orders of magnitude from the observed transitions (30–120, 480–1600); the test does not confirm either scaling law (single $n,\alpha$). Test 5 adds Laplace noise of scale $\alpha/16$ with $n=3000$ over 216 releases — per-release $\varepsilon\approx0.044$, composed $\varepsilon\approx3.4$ — so it does not exercise the DP transfer; it only sanity-checks the MW potential under multiplicative noise. None of Lemma 2(2), the hybrid, or Step 3's parameter choices are tested. The script is a sanity suite, not a verification of the theorems.

## 3. Novelty assessment vs. literature

| Claim in SOLUTION.md | Already in the literature? | Genuinely new here |
|---|---|---|
| Pure-pop UB $\tilde O(\min\{|\mathcal X|/\alpha^2,\ \sqrt k/\alpha+1/\alpha^2,\ \sqrt d/\alpha^2\})$ | **Yes** – GLLM+26 Thm 1.2, 1.5/5.2 (verified in the PDF). The "Rényi-duality debiasing lemma" in §2.3 is a re-derivation of GLLM+26 Lemma 3.1 (reference weights). | Nothing. |
| Sample+pop LB $\tilde\Omega(\sqrt d\log k/\alpha^3)$ | **Yes** – LT24 Thm 1/11. | Nothing (correctly attributed). |
| Pure-pop LB, Regime III | **Essentially yes** – LT24 Thm 12: $\Omega\big(\sqrt{\log N\log M}/(\alpha^2\log(1/\alpha))\big)$ for distribution-only accuracy; $O(\log N)$ rounds. The present bound $\sqrt d\,\log k/(\alpha^2\sqrt{\log(nk)})\le\sqrt{d\log k}/\alpha^2$ removes LT's $\log(1/\alpha)$ but is worse when $n\gg k$. The $\log k$-vs-$\sqrt{\log k}$ gap (LT's "intriguing open question") remains open. The "Before" column ("OTP-fingerprinting required $d=\Omega(k)$") misdescribes the state of the art by omitting LT24 Thm 12. | A new, self-contained proof technique (hidden-needle tables + tilted-measure Bernstein + $\ell_\infty$-net) that avoids LT's geometric/Stokes machinery and gives $\sqrt{d\log k}/\alpha^2$ without a $\log(1/\alpha)$ loss; the explicit multi-bucket trick turning $2^B$ queries per round into a factor $B$. Nice, publishable as a technical note *if* framed honestly. |
| Pure-pop LB, Regime II ($\sqrt k/\alpha$) | **Yes** – SU15; LT24 Thm 13. | Nothing. |
| Regime I / IV ($\log k/\alpha^2$, $|\mathcal X|/\alpha^2$) | **Folklore** (Fano; empirical histogram). | Nothing. |
| Thm 2A: PMW $\in\mathsf{BPP}^{\mathsf{NP}}$, unconditional hardness $\Rightarrow\mathsf{NP}\not\subseteq\mathsf{BPP}$ | Folklore-level observation (approximate counting is the only hard step of PMW/SmallDB; Stockmeyer'83 / JVV'86). I did not find it stated as a theorem in the ADA literature, but it is the standard reason the HU14/SU15/Ullman'13 hardness results are proved under crypto assumptions. | Low–moderate: a correct, explicit statement of a known barrier. |
| Thm 2B(1) natural mechanisms | HU14 §3.2 (constant $\alpha$, pure pop); **NSS+18 Thm 2.3** (sample+pop, $\Omega(\sqrt k/(\varepsilon^2\sqrt{\log 1/\varepsilon}))$, constant failure prob., universe $8n/\varepsilon$). Not cited. | Only the explicit $\sqrt k/\alpha$ pure-pop dependence for natural mechanisms; the sample+pop part is subsumed by NSS+18 and its proof here is incomplete (B8). |
| Thm 2B(2) black-box $T$-evaluation separation | Not found verbatim; closely related to HU14's natural-oracle argument. | Modest: correct, unconditional, but the hard instance has universe $\Theta(nkT)$, so it says "$T$ evaluations $\ll$ universe size fail", which is close to tautological. |

## 4. Required changes for resubmission

1. Restate Theorem 1 as $\tilde\Omega$ and state explicitly that in Regime III the bound is $\sqrt{d\log k}/\alpha^2\cdot(\log k/\log(nk))^{1/2}$, i.e. matches LT24 Thm 12 up to $\log(1/\alpha)$; remove "exact exponents matched" for the $\log k$ exponent; add LT24 Thm 12 and NSS+18 Thm 2.3 to the literature map and the "Before" column.
2. Fix B1–B5 in Step 3; add the Chernoff and union-bound sentences.
3. Fix B6–B7 in Theorem 2A; add the $d\lesssim n^2$ caveat in 2A(2).
4. Theorem 2B(1) sample+pop: add hypothesis $\beta=O(\alpha)$ or give a constant-$\beta$ proof (e.g. the NSS+18 "accuse almost all of $S$, universe $8n/\alpha$" final query); cite NSS+18.
5. Rewrite §6 so `verify.py` is described as a sanity suite; fix Test 4 to use the theorem's own formula and drop the "matching exponents" assertion; fix Test 2's scaling commentary.
6. Attribute the §2.3 debiasing lemma to GLLM+26.
