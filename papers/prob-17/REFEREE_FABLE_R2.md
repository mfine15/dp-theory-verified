# Referee Report, Round 2 — Open Problem #17 (`SOLUTION.md`, `verify.py`, `REVISION_NOTES.md`)

**Referee:** Fable (hostile crypto / theoretical-DP referee, CRYPTO/STOC/FOCS standard)
**Date:** 2026-12-15
**Files checked (MD5):** `SOLUTION.md` `3c6471d1f23f02e135a0ba96134f7c3f`; `verify.py` `2d62d5062b171f6b35320b98084d0152`
**Run:** `python3 verify.py` — all 6 suites pass, exit code 0, 18.0 s wall on this machine.

---

## Verdict: **ACCEPT** (as a tightening note: $O_\varepsilon(n^{1/6}) \to O_\varepsilon(n^{1/4})$ plus a paradigm barrier; Open Problem #17 remains open)

Every Round-1 item has been addressed correctly. No mathematical error remains in Theorems 1, 2, 3A, 3B. The remaining remarks below are cosmetic (labels, one parenthetical, run-time figures) and do not require another referee round.

---

## 1. Withdrawn preprint `arXiv:2304.07239` — **cleanly removed**

`grep -rniE "2304\.07239|Arora|Li.?Tan|black-box sep|withdrawn"` over `SOLUTION.md` and `verify.py` hits only three lines (Exec. Summary item 3, Before/After row "Does KA suffice…", §3(1)), each of which now says that *no* black-box separation from KA is known and that the KA-vs-OT question on $[n^{1/4}, o_\varepsilon(\sqrt n))$ is open per [HMSTY25, §1.2]. No residual consequence ("KA alone cannot reach…", "strong evidence all $o_\varepsilon(\sqrt n)$ protocols imply OT") survives anywhere. Title, verdict line ("OPEN — Improved Bound…"), and table rows are honestly relabeled; "tight" is everywhere qualified "up to constants for $\varepsilon = O(1)$". ✔

## 2. Theorems 1 and 2 — **unchanged and airtight**

Re-read in full against the Round-1 line-by-line audit; the text is identical in substance.

- Thm 1: Parseval/Popoviciu ⇒ $\mathbb E_i[\Delta^2]\le 1/n$ for each fixed $(z,w)$; Step 2 ⇒ $\mathbb E[D]\ge 2\gamma$; Hoeffding with $s=\lceil 32\ln(24n^2)/u^2\rceil$ gives $\Pr[\neg E_{t,u}]\le 1/(4n^2)$; Step 4 grid count $\lceil 4\Delta M\rceil\le 4\Delta M+1$ and Step 5 count $\ge (b-a)M-1$ with all indices inside $\{0,\dots,M-1\}$ (needs $b\le1$, $a\ge 0$, and $u>a\ge\gamma$ so Step 3 runs); $1/M+1/(4n^2)=1/(2n^2)$ for $M=4n^2$. Constants $4/\sqrt n+1/(2n^2)$ exact. ✔
- Thm 2: interface with Eqs. (9)–(11)/Alg. 6.4 unchanged; $I_J\perp(Z,W,R)$ ✔; collision union bound $\Pr[\neg B]\le (k-1)/(2n)$ ✔; arithmetic with $c=1/20000$, $n\ge10^6$: lower $\ge(10e^\varepsilon-4.01)/\sqrt n\ge 5.99e^\varepsilon/\sqrt n$ (uses $\varepsilon\ge0$), upper $\le 4.01e^\varepsilon/\sqrt n+1/(3000\sqrt n)<4.02e^\varepsilon/\sqrt n$ (uses $1/3000<0.01$) ✔; $\ell$-bound and $O(k^2\log n)=O(n\log n)$ oracle calls ✔.

## 3. Theorem 3A — **identity fixed, proof correct**

With $R_I=1$: $\langle W_R,Y_R\rangle=|R|+S$ and $\langle W_R,Y^{(I)}_R\rangle=(|R|-1)+\sum_{j\in R\setminus I}\eta_jY_j-1-\eta_IY_I=|R|-2+S-2\eta_IY_I$ ✔. $S':=S-2\eta_IY_I=\sum_{j\in R\setminus I}\eta_jY_j-\eta_IY_I\stackrel d= S$ given $(R,Y)$ by symmetry and independence of $\eta_I$ ✔. Advantage $=\tfrac12\,\mathbb E\Pr[-1\le S<1\mid |R|]$; LCLT with $\mathrm{Var}(S)=8|R|/\varepsilon^2$, $|R|\approx n/2$ gives density $\varepsilon/(4\sqrt{\pi|R|})$, hence $(1+o(1))\varepsilon/(2\sqrt{2\pi n})$, constant $0.1995>0.1$ ✔. "Fixed $\varepsilon$, $n$ large enough" now stated ✔. Test 6 (160k trials each $n$) returns $\gamma\sqrt n/\varepsilon\in[0.189,0.218]$ ✔.

## 4. Theorem 3B — **all repairs sound**

- **$R$-independence hypothesis.** Now "independent of $((X,U),(Y,V))$". Step 1 needs $\eta\perp(R,\widehat Y_{-R})$: $\widehat Y_{-R}$ is a function of $(Y,z,R,X_R,\text{coins})$, none of which involves $\eta$ ✔. Step 2 needs $X_{-R}\perp(Y,R,X_R,e,\text{coins})$ and that $z$ depends on $X_{-R}$ only via $W$ ✔. Both now follow from the stated hypothesis; satisfied by Protocol 6.1. ✔
- **Unified $\ell$ threshold.** $\delta_{\rm acc}=\min(0.001,\eta/4)$, $\ell'=\ell/\ln(1/\delta_{\rm acc})$; hypothesis $\ell\ge 4\ln(\max(1000,4/\eta))/\varepsilon$ ⇒ $\ell'\ge4/\varepsilon$ ⇒ $z$ is $(\varepsilon/2,0)$-DP in $Y$ and in $X$; $\Pr[|e|>\ell]=e^{-\ell/\ell'}=\delta_{\rm acc}$ ✔. Composition with $U_1$ ⇒ $(\varepsilon,0)$ ✔.
- **Chebyshev constants.** Alice: $\mathrm{Var}=32m/\varepsilon^2$, $\tau=K\sqrt m/\varepsilon$, $K=\sqrt{128/\eta}$ ⇒ $32/K^2=\eta/4$ ✔; $p\ge\beta(1-\eta/4)-\eta/4\ge\beta-\eta/2$ ✔. Bob: hypergeometric mean $d_HW/m$, variance $4d_H\,p(1-p)\frac{m-d_H}{m-1}\le d_H$ ✔; $(999\ell)^2\ge 16\tau(m)/\eta\Leftarrow \ell\ge C_\eta n^{1/4}/\sqrt\varepsilon$ with $C_\eta=\frac1{999}\sqrt{16K/\eta}=\frac{2^{15/4}}{999}\eta^{-3/4}$ (verified numerically, $\eta=0.3$: both forms $=0.033224$) ✔; $q\ge 1-\beta-\eta/2$ ✔; $\beta$ cancels ✔.
- **$m\in\{0,1\}$.** Strict $\beta=\Pr[d_H>\tau(m)]$ puts $m=0$ in the complement; Alice $m=0$: $T_A=0\not<0$ ✔; Bob $m=0$: $O_A=\widehat{\mathsf B}=0$ ✔; $m=1$ or $d_H=0$: $\sum_S P_i=(d_H/m)W$ deterministic, variance $0$ ✔. No division by zero remains ($\frac{m-d_H}{m-1}$ only used for $m\ge2$).
- **Discrete-Laplace PPT remark.** $\mathrm{Var}(\mathrm{DLap}(e^{-1/b}))=2p/(1-p)^2=1/(2\sinh^2(1/(2b)))<2b^2$ ✔ (checked $b\in\{0.5,1,4\}$); integer-valued queries keep pure DP; symmetric truncation lowers variance, so the Chebyshev steps transfer ✔.
- **Interpretation/scope.** Conclusion now reads "fails every constant target $(\alpha,p,q)$ with $p+q<1$", with the "channel yields OT trivially via $(Y,U_1)$" caveat stated in the Executive Summary and in a Remark directly under the theorem ✔. $\varepsilon$-dependence caveat stated ✔.
- Independent check at the theorem's own constants ($\eta=0.2$, $\varepsilon=1$, $n=16000$, $\ell=27.6$, 1500 runs, $d_H\in\{0,\tau\pm5,2\tau,m\}$): $\min(p+q)=1.00\ge 0.8$. Consistent (and the bound is loose, as expected).

## 5. `verify.py` Test 4 (literal $\mathsf G^F_{\gamma,n}$) — **faithful to the algorithm**

- $F(r,z_r,w)=\mathbf 1[(z_r)_{r\cap S}=w_{r\cap S}]\cdot\mathrm{Maj}(r_{0..98})$ reads only $(r,z_r,w)$ ✔ ($S$ is part of $w$). Theoretical advantage $0.6\cdot\tfrac12\cdot\tfrac12=0.15$; measured $0.1520$ ✔.
- $z_I$ is masked before the call; $r^{(b)}\leftarrow\{r_i=1\}$ via `getrandbits(n) | bit_i`, $r^*\leftarrow\{r_i=0\}$ via `& ~bit_i` (exact uniform) ✔; fresh $r$ per query ✔; $M=4n^2$, $s=\lceil 32\ln(24n^2)/u^2\rceil$, decision rule and mutual exclusivity exactly as Steps 1–4 ✔; $\mu^*$ evaluated on $z^{1}$ with $r_i=0$, so independent of $z_i$ ✔.
- Results $\Pr[\text{hit}]=0.504\ge0.040$, $\Pr[\text{err}]=0/250\le0.080$ match SOLUTION §5 ✔.
- Limitation (not a defect): on this instance $\Delta(t)\ne0$ only for the 99 majority coordinates ($\approx4\%$ of $t$), so the $4\Delta$ term in Step 4 is only lightly exercised; the harness is labeled a consistency check, which is accurate.

All other numbers quoted in SOLUTION §5 (Test 3: $0.11264/0.00048/192.13\times$; Test 5: `emp_var 21.456`, `exact 21.877`, $\tau=1011.9$, $\min(p+q)=0.9982$; Test 6 range) match the run.

---

## Remaining nits (no re-review needed)

1. **Discrete-Laplace accuracy for non-integer $\ell$.** $\Pr[|\mathrm{DLap}(p)|>\ell]=2p^{\lceil\ell\rceil}/(1+p)$, which can exceed $e^{-\ell/\ell'}$ by a factor up to $2/(1+p)$ when $\ell$ is just below an integer (e.g. $\ell'=0.9$, $\ell=5.99$: $0.00196$ vs $0.00128$). Add "take $\ell\in\mathbb N$ w.l.o.g." (already assumed $\ell\ge1$), after which $2p^{\ell+1}/(1+p)\le e^{-\ell/\ell'}$ holds. One phrase.
2. **Run-time figures.** SOLUTION §5 and REVISION_NOTES say "~11 s"; measured 18 s here (and 2.8 s was the Round-1 script). Say "tens of seconds" or drop the number.
3. **`verify.py` 5a comment** says "(including m=1 edge case)" but only $(m,d,w)=(200,25,14)$ is sampled. Either add an $m=1$ check or fix the comment.
4. **Test 6 quoted range** "0.19–0.22" vs. actual minimum $0.1890$. Write "0.189–0.218".
5. **§3(3), second bullet** ("Bob could resample from the posterior… allowing $k=\Theta(n)$") is a heuristic, not a proven statement; prefix with "heuristically".
6. **Thm 3B Alice bound** uses two-sided Chebyshev for a one-sided event; Cantelli would halve the constant. Purely cosmetic.

---

## Summary for the editor

Round-1 required changes are all implemented exactly as requested: the withdrawn-paper claims are gone with no residue; the $-2\eta_IY_I$ identity, the $R\perp((X,U),(Y,V))$ hypothesis, the unified $\ell\ge\max(4\ln(\max(1000,4/\eta))/\varepsilon,\,C_\eta n^{1/4}/\sqrt\varepsilon)$ threshold, the $m\in\{0,1\}$ cases, and the discrete-Laplace remark are each correct; labeling is honest. Theorems 1–2 (the $n^{1/6}\to n^{1/4}$ improvement) stand unchanged and verified. The new end-to-end Test 4 runs the literal algorithm and is consistent with Theorem 1. **ACCEPT.**
