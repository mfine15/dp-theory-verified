# Referee Report, Round 2 — Open Problem #1 (Poly-time DP release of 3-way marginals; weighted degree-4 / degree-4r SoS; semi-random odd k-XOR refutation)

**Referee:** Fable (STOC/FOCS referee, Round 2)
**Files reviewed in full:** `REFEREE_FABLE.md` (R1 report), `REVISION_NOTES.md`, `SOLUTION.md` (revised), `verify.py` (revised; executed via `uv run --with numpy --with scipy python3 verify.py` — all 5 suites pass, exit code 0, 3.3 s).
**Independent checks run by the referee** (script not part of the submission; see §4): exact covariance enumeration for overlapping $r$-tuples at $k=5$; exact degree-4 SoS values via an interior-point SDP (cvxpy/SCS) on $d=7$ multi-hypergraph 3-XOR instances (soundness vs. brute force, bounded differences, Rademacher-vs-Gaussian comparison); constant arithmetic for the repaired truncation threshold.

---

## Verdict: **ACCEPT** (camera-ready corrections only; no further review round needed)

All seven Round-1 bugs are fixed correctly and no new mathematical error was introduced. The two newly expanded proofs — Corollary 1 / Theorem 3 Part 2 (semi-random 3-XOR and odd $k$-XOR strong refutation at $m=\tilde O_k(d^{k/2}/\varepsilon^2)$, simple and multi-hypergraph) and the full proof of Theorem 3 for odd $k=2r+1$ — were audited line by line from scratch with the explicit goal of breaking them. I could not. There is **no hidden $1/\varepsilon$ loss**: $\varepsilon$ enters only through $\mathbb{E}Z/(2m)\le\varepsilon/2$, and the underlying bound $\mathbb{E}Z = \tilde O(\sqrt m\, d^{3/4})$ (Lemma 1) / $\tilde O_k(\sqrt m\, d^{k/4})$ (Lemma 2) holds for **every** $m$ with no side condition on $m$ relative to $d$ (the proof treats $m>d^{5/2}$, where $D>d$, explicitly). The residual items (§3) are a wrong intermediate inference in a constant (the conclusion is still true), a weak Monte-Carlo assertion in `verify.py` Test 5b that is described in §7 as a verification of an exact identity, and two wording clarifications.

---

## 1. Round-1 items — status

| R1 item | Fix in revision | Referee check | Status |
|---|---|---|---|
| **Bug 1** truncation tail: $R_0=\sqrt{20D\ln 2d}+20\ln 2d$ only gave $(2d)^{-4}$ | $R_0:=\sqrt{40D\ln(2d)}+20\ln(2d)$ with two-case proof (§3 Part C item 2; §5 with $\ln(2d^r)$) | Case 1 ($D\ge R_0/3$): $\tfrac{R_0^2/2}{D+R_0/3}\ge R_0^2/(4D)\ge 10\ln 2d$ ✓. Case 2 ($D<R_0/3$): $>\tfrac34 R_0\ge 15\ln 2d$ ✓. Tail $\le (2d)e^{-10\ln 2d}=(2d)^{-9}$ ✓. Test 1d re-checks on a grid. | **Fixed** (see N1 for a cosmetic slip in the follow-on constant) |
| **Bug 2** "$\|B^{(a)}\|\le D^2\le d^2$" false for $m>d^{5/2}$ | $\|B^{(a)}_{R_p,C_q}\|\le\|A^{(a)}\|^2\le\min(D,d)^2\le d^2$ via row/column $\ell_1$ norms | $\|A\|\le\sqrt{\|A\|_1\|A\|_\infty}\le\min(D,d)$ ✓ (row $b$ has $\le\Delta_{12}(a,b)\le D$ and $\le|S_3|\le d$ nonzeros). Truncation remainder $2d^3(2d)^{-9}\le d^{-6}$ ✓. Test 2 asserts this on complete hypergraphs ($D=d^{3/2}$). | **Fixed** |
| **Bug 3** missing $\log d$ in third term of Thm 2; $\delta=\Theta(1)$ bookkeeping | Third term now $\log^{3/2}d\sqrt{\log((\log d)/\beta)}\,L_\delta$; $L_\delta:=\sqrt{\log(1/\delta)\log((\log d)/\delta)}$ | Re-derived all four inequalities: (i) $\sqrt{2ST\ln(2/\delta)}\cdot 8T/(\alpha n)\le\varepsilon/4$ ⇒ $n\gtrsim T^{3/2}\sqrt{S\log(1/\delta)}/(\varepsilon\alpha)$ gives exactly terms 1 and 3 ✓; (ii) $\sigma_0=\tfrac{8\sqrt{2T\ln(4/\delta)}\sqrt{2\ln(5T/\delta)}}{\varepsilon n}=O(\sqrt{\log d}\,L_\delta/(\varepsilon n))$ ✓; accuracy ⇒ term 2 ✓; (iii) $\varepsilon_{\rm base}<0.04$ uses $T\ge 13$, $\ln(4/\delta)>\ln 16$ ✓; (iv) $e^{\varepsilon_{\rm draw}}-1\le 2\varepsilon_{\rm draw}$ from $\varepsilon_{\rm draw}<1/8$ ✓. Test 1e checks numerically incl. $\delta=0.1$, $\beta=e^{-200}$. | **Fixed** |
| **Bug 4** unused peels $P_{23},V_1$ | Removed; only $P_{12},P_{13},V_2,V_3$ remain; remark added linking to Thm 3 | Parts B–C use exactly $\Delta_{12},\Delta_{13}\le D$ and $\deg_2,\deg_3\le L$ ✓; Test 2 runs with only these peels. | **Fixed** |
| **Bug 5** Theorem 3 was a sketch | §5 rewritten as full proof: lower degrees, Lemma 2, overlapping tuples, dimension $2d^{2r}$, $k^3e^k$, $I_N$ feasibility, DP boosting | Full audit in §2.2 below. | **Fixed** |
| **Bug 6** Test 3c over-claimed | Relabeled "smoke test"; §7 no longer cites it as accuracy evidence | Output: "SMOKE TEST … error 0.678 (< 1.0)". The `< 1.0` assertion is still essentially vacuous, but it is now honestly labeled. | **Fixed** |
| **Bug 7** $+O(\sqrt m)$; $\|X_{ab}\|$; $D\log d$ term; bucket count | Removed $+O(\sqrt m)$ via $\sqrt{2m\ln K}$; exact $\|X_{ab}\|=\max(\Delta-1,0)$; $\tfrac D3\ln(2d)$ retained; $P,Q\le\lceil 5\log_2 d\rceil$ via $\Lambda_0\ge d^{-2}$ | $X_{ab}\simeq J_\kappa-I_\kappa$: eigenvalues $\kappa-1$, $-1$; norm $\max(\kappa-1,0)$ ✓ (incl. $\kappa\in\{0,1,2\}$). $V_1\le s_jd^2\le d^3$, $\Lambda_0=m_j^2/(s_jd^2)\ge s_j/d^2\ge d^{-2}$ ⇒ ratio $\le d^5$ ✓. | **Fixed** |
| **Req. 3** semi-random XOR corollary + AGK/GKM/HKM comparison | Corollary 1, Theorem 3 Part 2, §3 Step 3 comparison paragraph | Audited in §2.1. | **Done** |
| **Req. 4** soften §6.2 / §6.3 | §6.2 now "mechanism-specific limitation, not a problem lower bound"; §6.3 "Informal barrier … Remark" | Wording acceptable. | **Done** |

---

## 2. From-scratch audit of the two expanded proofs

### 2.1 Corollary 1 and Theorem 3 Part 2 (semi-random 3-XOR / odd $k$-XOR, $1/\varepsilon^2$)

**Soundness.** Any $y\in\{\pm1\}^d$ yields the rank-1 moment matrix, so $\mathrm{val}=\tfrac12+\tfrac1{2m}\max_y\sum_r\xi_r\prod_{i\in e_r}y_i\le\mathrm{alg}$ ✓. $I_N$ strictly feasible ⇒ SDP solvable to additive $\varepsilon/2$ in $\mathrm{poly}(d,\log 1/\varepsilon)$ ✓. (Cosmetic: the *certified* value is then $\le\tfrac12+\tfrac32\varepsilon$, see N3.)

**Simple hypergraph.** Random 3-colouring: $\Pr[\text{one vertex per part}]=2/9$; the decoupling identity $\sum_U\xi_UY_U=\tfrac92\mathbb{E}_S\sum_{e\in E(S)}\xi_eY_e$ holds pointwise in $(\xi,Y)$, so $\sup_Y$ moves inside ✓. Signs restricted to $E(S)$ are i.i.d. Rademacher and each edge has a unique orientation in $S_1\times S_2\times S_3$ ✓, so Lemma 1 applies conditionally on $S$. $\mathbb{E}_S\sqrt{|E(S)|}\le\sqrt{2m/9}$ gives $\tfrac92\sqrt{2/9}=\tfrac3{\sqrt2}$ ✓. Hence $\mathbb{E}Z\le\tfrac3{\sqrt2}B_0\sqrt m\,d^{3/4}\log^{5/2}d$ and $\mathbb{E}Z/(2m)\le\varepsilon/2\iff m\ge\tfrac92B_0^2\,d^{3/2}\log^5d/\varepsilon^2$ ✓ — exactly the stated form.

**Multi-hypergraph (Rademacher→Gaussian reduction).** $\xi_r=\xi_r\sqrt{\pi/2}\,\mathbb{E}|g_r|$; $\sup_Y\mathbb{E}_{|g|}[\cdot]\le\mathbb{E}_{|g|}\sup_Y[\cdot]$ (sup of an average ≤ average of sups) ✓; $\xi_r|g_r|\overset{d}=g_r$ ✓; $\sum_{r:e_r=U}g_r\sim\mathcal N(0,k_U)=\sqrt m\,\mathcal N(0,W_U)$ with $W_U=k_U/m$ a probability distribution on $\mathcal Q_3$ ✓. Theorem 1 then gives $\mathbb{E}Z\le\sqrt{\pi/2}\,C_1\sqrt m\,d^{3/4}\log^3d$ ⇒ $m\ge\tfrac\pi2C_1^2d^{3/2}\log^6d/\varepsilon^2$ ✓. The extra $\log d$ relative to the simple case comes from the $\sqrt R$ weight-bucket Cauchy–Schwarz in Theorem 1 — correctly reflected ($\log^6$ vs $\log^5$). *Numerically (referee, $d=7$, multiplicities up to 13, exact SDP, 12 MC draws each):* $\mathbb{E}_\xi Z\approx24.8\le\sqrt{\pi/2}\,\mathbb{E}_gZ_g\approx30.9$ ✓.

**McDiarmid.** Flipping $\xi_r$ changes $\sum_r\xi_rY_{e_r}$ by $2|Y_{e_r}|\le2$ for every $Y$, so $Z$ has bounded differences $c_r=2$; $\Pr[Z\ge\mathbb{E}Z+t]\le e^{-2t^2/(4m)}$, $t=\sqrt{2m\ln(1/\delta_{\rm fail})}$ ✓; dividing by $2m$ gives the additive $\sqrt{\ln(1/\delta_{\rm fail})/(2m)}\le\varepsilon/2$ iff $m\ge2\ln(1/\delta_{\rm fail})/\varepsilon^2$ ✓. *Numerically:* on the $d=7$ instances the exact SoS value moved by exactly $2.0000$ under a single sign flip in a weight-13 clause — the bound is tight and never exceeded. $|Y_U|\le1$ for $|U|=3$ in degree-4 SoS via $|M_{\{a,b\},\{c\}}|\le\sqrt{M_{\{a,b\},\{a,b\}}M_{\{c\},\{c\}}}=1$ ✓.

**Odd $k$ (Theorem 3 Part 2).** Decoupling factor for simple hypergraphs $\tfrac{k^k}{k!}\sqrt{\tfrac{k!}{k^k}}=\sqrt{k^k/k!}\le e^{k/2}$ ✓, giving $m\gtrsim e^kk^5d^{k/2}\log^5d/\varepsilon^2$ ✓; multi-hypergraph via Part 1 gives $k^6e^{2k}d^{k/2}\log^6d/\varepsilon^2$ ✓. Runtime $d^{O(k)}\mathrm{poly}\log(1/\varepsilon)$ from $N=O(d^{2r})$ ✓.

**Where could a $1/\varepsilon$ hide?** Only in Lemma 1/Lemma 2. I re-audited Lemma 1 Part C once more specifically for this: (a) the variance buckets $R_p,C_q$ are defined by the deterministic profiles $V_1,V_2$ (depend on $E_j$ only) — no data-dependent selection; (b) $\sigma_{p,q}^2\le\max(2^p,2^q)\Lambda_0$ by exact factorisation (cross pairing impossible since $c_1\ne c_2$); (c) single-summand bound $\|B^{(a)}_{R_p,C_q}\|\le\|A^{(a)}\|^2\le R_0^2=O(D\log^2d)$ w.p. $1-(2d)^{-9}$; truncation preserves independence, zero mean (as $\mathbb{E}B^{(a)}=0$ because $b\ne b'$) and PSD-dominated variance; remainder $\le d^{-6}$; (d) cancellation: $\sum_{p,q}\tfrac{8d^2}{2^{(p+q)/2}}\max(2^{p/2},2^{q/2})=8d^2\sum 2^{-\min(p,q)/2}=O(d^2\log d)$, and the Bernstein norm term totals $s_jd^2\cdot D\log^3d\le d^3\cdot\tfrac m{d^{3/2}}\log^3d=md^{3/2}\log^3d$ — the heavy-pair peel threshold $D=m/d^{3/2}$ is exactly what makes the Grothendieck union bound ($|P_{12}|<m/D=d^{3/2}$) and the Bernstein norm term balance. Nothing depends on $m$ being small or large. **No hidden loss.** The R1 comparison to AGK'22 Lemma 5.13 (deterministic row-$\ell_1$ norm bound, forcing $\alpha\propto\varepsilon^{-4}$) remains the correct identification of the one-line difference.

### 2.2 Theorem 3 (odd $k=2r+1$, degree-$4r$ SoS) — full proof

| Step | Check | Status |
|---|---|---|
| Moment basis / degrees | $N=\sum_{s\le2r}\binom ds=O(d^{2r})$; $y_ay_b$ has degree $r+1\le2r$ and $y_c$ degree $r\le2r$ for $r\ge1$, so $Y_{\{a\}\cup b\cup c}=M_{\{a\}\cup b,\,c}$ and $|Y|\le1$ | ✓ |
| Step 1, $s=1$ | $\sqrt d$ | ✓ |
| Step 1, even $s=2t\le2r$ | $2t$-partite decoupling ($\Pr=(2t)!/(2t)^{2t}\ge e^{-2t}$); $B=S_1\times\dots\times S_t$, $C=S_{t+1}\times\dots\times S_{2t}$, $|B|,|C|\le d^t$; $t\le2r$ so $M_{b,c}$ exists with unit diagonal; Grothendieck + Gaussian max over $2^{2d^t}$ signs, variance $\le1$ ⇒ $O(e^{2t}d^{t/2})$ | ✓ |
| Step 1, odd $3\le s<k$ | Restriction of a degree-$4r$ pseudoexpectation to degree $\le4t$ is a degree-$4t$ pseudoexpectation (principal submatrix PSD; symmetric-difference structure inherited), so $\sup_{\mathcal K^{(k)}_{4r}}\le\sup_{\mathcal K^{(s)}_{4t}}$; apply Lemma 2 at $k'=s$ (not circular — Lemma 2 is proved for every odd $k$). Sum $\sum_{s\le k}s^3e^sd^{s/4}=O(k^3e^kd^{k/4})$ (geometric, ratio $\ge e\,2^{1/4}$) | ✓ |
| Lemma 2 trivial case | $m\le d^{r+1/2}\Rightarrow m\le\sqrt m\,d^{k/4}$ | ✓ |
| Part A heavy pairs | $|P_{AB}|<m/D=d^{r+1/2}$; union bound $\ln(2^{d^{r+1/2}+d^r})\le2d^{r+1/2}\ln2$ ⇒ $K_G\sqrt{4\ln2}\sqrt m\,d^{k/4}$ | ✓ |
| Part A heavy vertices | $|V_B|<m/L=\sqrt d$; per $b$: pairing $\{y_ay_b\}_{a\in A}$ ($\deg r+1$) with $\{y_c\}$ ($\deg r$), size $d+d^r\le2d^r$ ⇒ $O(\sqrt{|E_b|d^r})$; Cauchy–Schwarz ⇒ $d^{r/2}\sqrt{\sqrt d\,m}=\sqrt m\,d^{(2r+1)/4}$ | ✓ |
| Part B bucketing | $\deg(a)\le|B||C|\le d^{2r}$ ⇒ $J=\lceil2r\log_2d\rceil+1$; (1) holds verbatim; $p_a$ degree $2r$, $p_a^2$ degree $4r$, $y_ap_a$ degree $2r+1\le4r$ | ✓ |
| **Overlapping tuples $b\ne b'$** | $y_by_{b'}\equiv y_{b\oplus b'}$ mod $\{y_i^2=1\}$ with $2\le|b\oplus b'|\le2r$ even; $(y_by_{b'})^2\equiv1$; the Schur-complement form is $\tfrac12(y_R,z_C)^\top Q(y_R,z_C)$ with $Q\succeq0$, i.e. a sum of squares of degree-$2r$ polynomials ⇒ degree-$4r$ SoS; $\tilde{\mathbb E}\|y_{R_p}\|^2=|R_p|$ uses the ideal constraint at degree $4r$ | ✓ |
| Term 2 with overlapping $c\ne c'$ | Quadratic form $\|M^{(C)}\|I-M^{(C)}\succeq0$ in the degree-$r$ monomial vector $y_C$ is an SoS regardless of coordinate overlaps; $\|y_C\|^2=|C|$; $\{X_{ab}\}$ independent because $(a,b)\ne(a',b')$ as tuples ⇒ distinct $k$-sets under disjoint parts; $\sigma_C^2\le DL=m^2/d^{r+1}$; $Q_2\le d^{r+1}\|M^{(C)}\|$; Bernstein dim $|C|\le d^r$ ⇒ $O(md^{(r+1)/2}\sqrt{r\log d}+md^{1/2}r\log d)\ll md^{r+1/2}$ | ✓ |
| **Diagonal covariance with overlaps** | For $(c_1,c_2)\in C_q$, $c_1\ne c_2$ as $r$-tuples ⇒ no $k$-set $\{a\}\cup b\cup c_1$ equals any $\{a\}\cup b'\cup c_2$ (parts disjoint) ⇒ expectation factors to $\mathbf 1[b_1=b_3]\mathbf 1[b_2=b_4]$; diagonal entry $\le V_1(b_1,b_2)\le2^p\Lambda_0$. **Referee's exact enumeration** ($s=3$, $|B|=|C|=9$, 36 of 72 pairs overlapping, parity-of-multiplicity test over all $(c_1,c_2)$): max off-diagonal $=0$ exactly; diag $\le\Delta(b)\Delta(b')$; control with $c_1=c_2$ allowed gives off-diagonal 7 (so the check has power) | ✓ |
| Markov buckets | $\Lambda_0=m_j^2/(s_jd^{2r})\ge d^{-2r}$; $V_1\le s_jd^{2r}\le d^{2r+1}$ ⇒ ratio $\le d^{4r+1}$ ⇒ $P,Q\le\lceil(4r+1)\log_2d\rceil$; $|R_p|\le\tfrac{4m_j^2/s_j}{2^{p-1}\Lambda_0}=8d^{2r}/2^p$, $|R_0|\le d^{2r}$ | ✓ |
| Truncation at $k$ | $A^{(a)}\in\{0,\pm1\}^{|B|\times|C|}$, variance $\le D$ (row/col degrees), dimension $2d^r$; $R_0=\sqrt{40D\ln(2d^r)}+20\ln(2d^r)$, same two cases ⇒ tail $(2d^r)^{-9}$; $\|B^{(a)}\|\le\|A\|_F^2\le d^{2r}$; remainder $2d^{2r+1}(2d^r)^{-9}\le2^{-8}d^{1-7r}\le d^{-6}$ ✓; $2R_0^2=O(r^2D\log^2d)$ | ✓ |
| **Bernstein dimension $2d^{2r}$** | $|R_p|+|C_q|\le2|\mathcal I_B|\le2d^{2r}$; $\ln(2d^{2r})\le2r\ln(2d)$ ⇒ $\sqrt{\sigma^2\cdot r\log d}$ and norm term $r^2D\log^2d\cdot r\log d=r^3D\log^3d$ | ✓ |
| Cancellation at $k$ | $s_j\sum_{p,q}\tfrac{8d^{2r}}{2^{(p+q)/2}}[\max(2^{p/2},2^{q/2})\tfrac{m_j}{\sqrt{s_j}d^r}\sqrt{r\log d}+r^3D\log^3d]=O(\sqrt{s_j}d^rm_jr^{3/2}\log^{3/2}d+s_jd^{2r}r^3D\log^3d)$; with $s_j\le d$, $D=m/d^{r+1/2}$: both $\le O(r^3md^{r+1/2}\log^3d)=O(r^3md^{k/2}\log^3d)$ | ✓ |
| Lemma 2 constant | per bucket $r^{3/2}\sqrt m\,d^{k/4}\log^{3/2}d$; $J=O(r\log d)$ buckets ⇒ $r^{5/2}$ | ✓ |
| **$k^3e^k$ scaling (Part 1)** | $k$-partite decoupling $k^k/k!\le e^k$; tail $W_e\le d^{-2k}$ contributes $\le\binom dk d^{-k}\le1$; $R=\lceil2k\log_2d\rceil$ buckets ⇒ Cauchy–Schwarz $\sqrt R=O(\sqrt{k\log d})$; integral Gaussian→Rademacher step unchanged ($C_g<2$); product $e^k\cdot k^{5/2}\cdot\sqrt k\cdot\log^{5/2+1/2}d=k^3e^kd^{k/4}\log^3d$ | ✓ |
| **Strict feasibility of $I_N$** | $M_{I,J}=\mathbf 1[I=J]=\mathbf 1[I\oplus J=\emptyset]$ is a function of $I\oplus J$; $M_{\emptyset,\emptyset}=1$; $\lambda_{\min}=1$; corresponds to $Y=0$ (uniform distribution on $\{\pm1\}^d$). Test 5b checks `mono[()] == diagonal` for $k=5$, $d=5$ | ✓ |
| **DP boosting (Part 3)** | $m_{\mathcal Q}\le d^k$, $T=\lceil11\ln m_{\mathcal Q}\rceil=O(k\log d)$; width $\omega=C_0k^3e^kd^{k/4}\log^3d$; $S=\Theta(\omega^2/\alpha^2+\ln(4T/\beta))$; term 1: $\sqrt S\,T^{3/2}\sqrt{\log1/\delta}/(\varepsilon\alpha)=k^{9/2}e^kd^{k/4}\log^{9/2}d\sqrt{\log1/\delta}/(\varepsilon\alpha^2)$ ✓; term 2: $\sigma_0\omega\lesssim\alpha^2$ with $\sigma_0=O(\sqrt{k\log d}\,L_{\delta,k}/(\varepsilon n))$ ⇒ $k^{7/2}e^kd^{k/4}\log^{7/2}d\,L_{\delta,k}$ ✓; term 3: $k^{3/2}\log^{3/2}d\sqrt{\log(k\log d/\beta)}$ ✓; Borell–TIS Lipschitz constant 1 needs $|Y_U|\le1$ for all $|U|\le k$ — holds since any $U$ with $|U|\le2r+1$ splits into two parts of size $\le2r$ ✓; $S\lesssim d^{k/4}n$ so runtime $d^{O(k)}\mathrm{poly}(n,\log1/\beta)$ ✓; parity→marginal $(1-2^{-k})\alpha$ ✓ | ✓ |

**Conclusion on Theorem 3:** the proof is complete and correct; the $k$-dependence $k^3e^k$ (width) / $k^{5/2}$ (Lemma 2) / $k^{9/2},k^{7/2},k^{3/2}$ (sample complexity) is tracked consistently through every step.

### 2.3 Theorem 1 / Lemma 1 / Theorem 2 (re-checked for regressions)

No regressions. Specifically re-verified after the edits: the Part A union bound now reads $K_G\sqrt{2m\ln(2^{d^{3/2}+d})}\le K_G\sqrt{4\ln2}\sqrt m\,d^{3/4}$ ✓; Term 2 keeps $\tfrac D3\ln(2d)$ ✓; the bucket-count sharpening is correct ✓; Theorem 2's constants ($T\ge13$, $\varepsilon_{\rm base}<0.04$, $\ln(2/\delta)>2$, $\ln(4/\delta)>2.77$ for $\delta<1/4$) ✓; data-structure size $O(d^3\log d)$ ✓.

---

## 3. Remaining items (all camera-ready; none affects correctness)

- **N1 (constant inference, §3 Part C item 2, line ≈200; repeated in §5, line ≈339).** The text says "$R_0<27\sqrt D\ln(2d)$, so $2R_0^2\le1400D\ln^2(2d)$". But $2\cdot27^2=1458>1400$, so the stated implication is invalid. The conclusion is nevertheless true: $R_0\le(\sqrt{40}+20)\sqrt D\ln(2d)$ and $2(\sqrt{40}+20)^2=1385.96<1400$. Replace "27" by "$(\sqrt{40}+20)$" (or write $\le1460$). `verify.py` Test 1d asserts the true inequality numerically, which is why it passes.
- **N2 (`verify.py` Test 5b; §7 item 5 wording).** The "strictly diagonal covariance with overlapping tuples" check is a 3000-sample Monte Carlo (`n_mc = 3000`; the comment says 4000) with pass condition `max_off_diag < 2.5` and `max_diag_err < 2.5`. The printed `max off-diag = 0.533 (target 0)` is sampling noise (per-entry SE ≈ 0.1, max over ~5000 entries), and the test would also pass if a genuine off-diagonal entry of size 1–2 existed. The comment "Exact analytical expectation check via Monte Carlo" is self-contradictory, and §7 states this was "verified". Replace with the exact computation: for each $((b_1,b_2),(b_3,b_4))$ and each $(c_1,c_2)\in\mathcal I_C$ with all four edges present, count whether every index in the multiset $\{(b_1,c_1),(b_2,c_2),(b_3,c_1),(b_4,c_2)\}$ has even multiplicity — the referee ran exactly this and obtained max off-diagonal $=0$ exactly (and $7$ in the control where $c_1=c_2$ is allowed).
- **N3 (Corollary 1 wording).** The SDP returns a certificate $\hat v\in[\mathrm{alg},\mathrm{alg}+\varepsilon/2]$, so the *certified* bound is $\tfrac12+\tfrac32\varepsilon$ w.h.p., whereas the statement bounds $\mathrm{alg}$ itself by $\tfrac12+\varepsilon$. Either say "certifies $\mathrm{val}\le\tfrac12+\tfrac32\varepsilon$" or solve to accuracy $\varepsilon/2$ and target $\tfrac12+\varepsilon/2$ for $\mathrm{alg}$ (changes only $C_{\rm simp},C_{\rm multi}$).
- **N4 (§7 Test 2 description).** The "empirical degree-4 SoS certificate" is the proof's upper bound $\sqrt{Q_1+Q_2+Q_3+Q_4}$ evaluated on the *residual* hypergraph $E'$ only; peeled edges (bounded by Grothendieck in the proof) are not included, so the `0.0000` rows mean "everything peeled", not "SoS value 0". One clause of clarification suffices.
- **N5 (optional).** Theorem 3 Part 3 omits the data-structure size/evaluation time ($O(k\,d^k\log d)$ / $O(2^k\log d)$); trivial to add for parallelism with Theorem 2.
- **N6 (disclosure).** The literature attributions (AGK'22 Lemma 5.13 as the lossy step; HKM'23 Remark 4.2 posing $1/\varepsilon^2$ for odd arity) were checked by the Round-1 referee against the sources; this round did not re-fetch them.

---

## 4. Referee's independent numerical checks (summary)

Script: `r2_checks.py` (referee scratch; run with `uv run --with numpy --with scipy --with cvxpy python3 -I r2_checks.py`).

| Check | Result |
|---|---|
| $2(\sqrt{40}+20)^2$ vs. $1400$; $2\cdot27^2$ | $1385.96\le1400$ ✓; $1458>1400$ (N1) |
| Exact covariance $\sum_{(c_1,c_2)}\mathbb E[\xi\xi\xi\xi]$ for $k=5$, $|B|=|C|=9$, 36/72 overlapping $b\ne b'$ | max off-diagonal **0 (exact)**; diagonal $\le\Delta(b)\Delta(b')$ ✓ |
| Same with $c_1=c_2$ allowed (control) | max off-diagonal 7 — checker has power ✓ |
| Exact degree-4 SoS (SCS, $\epsilon=10^{-6}$), $d=7$, multi-hypergraph $m=103$ with multiplicities up to 13: soundness vs brute force over $2^7$ assignments | 0/6 violations ✓ |
| Bounded differences under one sign flip | exactly $2.0000$ ✓ (tight, never exceeded) |
| $Z/(\sqrt m\,d^{3/4})$ | $0.34$–$0.76$ ✓ |
| $\mathbb E_\xi Z$ vs $\sqrt{\pi/2}\,\mathbb E_gZ_g$ (12 MC draws each) | $24.8\le30.9$ ✓ |
| `verify.py` (authors') | all 5 suites pass, exit 0 |

---

## 5. Summary for the PC

The revision fully addresses every Round-1 item. The central new claim — polynomial-time strong refutation of semi-random 3-XOR (and odd $k$-XOR) at $m=\tilde O_k(d^{k/2}/\varepsilon^2)$ via constant-degree SoS — rests on Lemma 1/Lemma 2, whose single non-standard ingredient (truncated Matrix Bernstein with the Kronecker single-summand bound $\|B^{(a)}\|\le\|A^{(a)}\|^2$) I have now audited twice and stress-tested numerically; the reduction from arbitrary multi-hypergraphs to Theorem 1 and the McDiarmid concentration are standard and correctly executed, with no hidden dependence on $\varepsilon$. The odd-$k$ proof correctly handles overlapping $r$-tuples (both in the SoS block bound and in the exact factorisation of the covariance), uses the right Bernstein dimension $2d^{2r}$, and tracks $k^3e^k$ consistently. Recommend **acceptance** after the camera-ready corrections N1–N4.
