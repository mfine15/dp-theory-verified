# Referee Report on `paper.tex` (bucket-free proof) — STOC/FOCS PC

**Manuscript:** *Polynomial-Time Differentially Private Release of 3-Way and Odd k-Way Marginals with Sublinear Sample Complexity* (`prob-01/paper.tex`, 745 lines, compiled to `paper.pdf`).
**Companion notes read:** `SIMPLIFICATION_NOTES.md`.
**Scope of this review:** the brand-new bucket-free Lemma 3.1 and everything downstream of it (Theorems 1.1, 1.3, 1.4, Corollary 1.2, Section 4). Prior reports (`REFEREE_FABLE*.md`, `REFEREE_ASTRA.md`) audited the older three-layer-bucketed `SOLUTION.md`; nothing here relies on them.

## Verdict: **MINOR REVISION** (no second review round needed)

I tried to break every new step and could not. **All of the main inequalities are correct**, every explicit constant ($3, 12, 28, 29, 42, 35, 140, 16, 60, 64, 62, 1600, 0.1503, 0.0997, 0.6$) is verified both by hand and numerically, and the structural claims of Part C (strict diagonality of the matrix variance, $\|\widetilde B^{(a)}\|\le\|A^{(a)}\|^2/(\alpha_a\Lambda_0)$, $\operatorname{tr}W_i\le 2d$) are confirmed by Monte Carlo. The claimed improvements (shaving $\log^4 d$ from semi-random 3-XOR to $m=O((d^{3/2}\log^2 d+\ln(1/\delta_{\rm fail}))/\varepsilon^2)$ and $\log^2 d$ from the width to $64\,d^{3/4}\ln(2d)$) are **genuinely established by the proofs as written**, modulo the small items below.

The revision items are: one literally false intermediate sentence (harmless to the final constant), one notational sloppiness that a strict reader will trip on, two imprecise statements in Corollary 1.2 / the runtime paragraph, and a request to double-check the attribution of prior $\varepsilon$-exponents. None require new mathematics.

---

## 1. Step-by-step audit of Lemma 3.1 (the core)

Notation as in the paper: $k=2r+1$, $D=d^{-k/2}$, $L=d^{-1/2}$, $\Lambda_0=d^{1-2r}$, $\ell:=\ln(2d^r)>1.79$.

### 1.1 Setup and indexing — ✔ correct
- Disjointness of $S_1,\dots,S_k$ makes $(a,b,c)\mapsto\{a\}\cup b\cup c$ injective; $Y_{\{a\}\cup b\cup c}=M_{\{a\}\cup b,\;c}$ because the symmetric difference of the disjoint index sets is their union. Degrees $r+1\le 2r$ and $r\le 2r$ are inside the degree-$2r$ moment basis for all $r\ge1$. ✔
- Nonempty $A,B,C$ forces $d\ge k\ge3$, so $\ell\ge\ln 6>1.79$. ✔ (This is used in $R_1^2<29D\ell$ and in absorbing $\sqrt\ell$ into $\ell^2$.)

### 1.2 Part A: direct weighted Gaussian peeling — ✔ correct
- $|P_{AB}|<1/D=d^{r+1/2}$ by Markov on $\sum\Delta_{AB}\le1$. ✔
- Grothendieck on the PSD unit-diagonal principal submatrix indexed by $\{y_ay_b:(a,b)\in P_{AB}\}\cup\{y_c\}$; for each sign pair the sum is centered Gaussian with variance $\le1$; Gaussian-max over $2^{|P_{AB}|+|C|}\le2^{2d^{r+1/2}}$ patterns gives $K_G\sqrt{2\ln 2\cdot 2d^{r+1/2}}=2K_G\sqrt{\ln2}\,d^{k/4}=2.969\,d^{k/4}<3d^{k/4}$. ✔ (The exponent identity $(r+\tfrac12)/2=k/4$ is exactly why $D=d^{-k/2}$ is the right threshold.)
- $E_{P_{AC}}$: matrix indexed by $P_{AC}\times B$ with entries $\widetilde G_{abc}\mathbf 1[(a,b)\notin P_{AB}]$; same bound. ✔
- Vertex peeling: $|V_B|<d^{1/2}$; per $b$, Grothendieck on $\{y_ay_b\}_{a\in A}\cup\{y_c\}_{c\in C}$ (size $\le d+d^r\le 2d^r$), variance $w_b$; $\sum_b\sqrt{w_b}\le\sqrt{|V_B|\sum w_b}\le d^{1/4}$; total $2K_G\sqrt{\ln 2}\,d^{r/2+1/4}$ and $r/2+1/4=k/4$. ✔
- Regularity (3.1): every bound is inherited correctly because $E'\subseteq E_{\rm mid}\subseteq E$ and $W'\le W$. In particular $\Delta'_{AC}\le D$ holds on $E_{\rm mid}$ since $E_{P_{AC}}$ removed *all* remaining triples with $(a,c)\in P_{AC}$. ✔
- Part A total $<12d^{k/4}$. ✔

### 1.3 Part B: weighted SoS Cauchy–Schwarz with $\alpha_a=d_a+1/d$ — ✔ correct
- $\sum_a\alpha_a\le\sum d_a+|A|/d\le2$; $\alpha_a\ge d_a$; $\alpha_a\ge1/d$. ✔
- $\sum_a(t\sqrt{\alpha_a}y_a-\alpha_a^{-1/2}p_a)^2$ has degree $4r$ (since $\deg p_a=2r$), so it is a valid degree-$4r$ SoS; $\widetilde{\mathbb E}[y_a^2]=1$; discriminant gives $\widetilde{\mathbb E}[F]^2\le(\sum\alpha_a)(\sum\alpha_a^{-1}\widetilde{\mathbb E}[p_a^2])$. ✔
- $Q_1$: $\mathbb E Q_1=2\sum_a d_a/\alpha_a\le 2|A|\le2d$. ✔
- $Q_2$: $y_b^2\equiv1$ reduction is legal at degree $4r$. $\|uu^\top-\operatorname{diag}(uu^\top)\|\le\|u\|^2$ (difference of two matrices in $[0,\|u\|^2 I]$). ✔ Independence of $\widetilde X_{ab}$ across distinct $(a,b)$: disjoint $k$-subsets. ✔
- Borell–TIS: $g\mapsto\|\operatorname{diag}(\sqrt{W'})g\|_2$ is $\max_c\sqrt{W'_{abc}}\le\sqrt D$-Lipschitz, $\mathbb E\|u\|\le\sqrt D$; tail $(2d^r)^{-10}$. ✔ Numerically $R_1^2/D=(1+\sqrt{20\ell})^2<29\ell$ for all $\ell\ge\ln 6$ (checked $\ell\in\{1.79,2,3,5,10,50\}$). ✔
- (a) $\|\overline X_{ab}\|\le 2R_1^2/\alpha_a\le58\,d^{1/2-r}\ell$. ✔
- (b) Entry computation of $(uu^\top-\operatorname{diag})^2$: off-diagonal $(c,c')$ is $u_cu_{c'}\sum_{c''\ne c,c'}u_{c''}^2$ (mean 0, odd in $u_c$); diagonal is $u_c^2\sum_{c''\ne c}u_{c''}^2$ with mean $W'_{abc}\sum_{c''\neq c}W'_{abc''}\le DW'_{abc}$. **Verified by Monte Carlo** (max off-diag $4\cdot10^{-4}$, diag error $4\cdot10^{-4}$ at $2\cdot10^5$ samples). Summing with $\alpha_a^{-2}\le d^2$ and $\sum_{a,b}W'_{abc}\le L$ gives $d^2DL=d^{1-r}$. ✔ PSD domination $\mathbb E\overline X^2\preceq\mathbb E[\widetilde X^2\mathbf 1_{\mathcal F}]\preceq\mathbb E\widetilde X^2$. ✔
- (c) $\mathbb E\|u\|^4=(\sum W')^2+2\sum W'^2\le3(\sum W')^2$ (verified numerically). Remainder $2|A||B|d\cdot\sqrt3D(2d^r)^{-5}=2^{-4}\sqrt3\,d^{3/2-5r}$. ✔
- Bernstein (Tropp 6.1.1, dimension $2|C|\le2d^r$) and $\times2d^r$: exponents $(r+1)/2\le k/2$, $1/2<k/2$, $3/2-4r\le-5/2$; coefficient $2\sqrt2+116/3+2^{-3}\sqrt3=41.71<42$. ✔

### 1.4 Part C: $Q_4$ via diagonal preconditioning and Kronecker truncation — ✔ correct (this is the step I attacked hardest)

**(C.1) SoS preconditioned bound.** The block matrix is a $\operatorname{diag}(W_1^{1/2},W_2^{1/2})$-congruence of $\begin{pmatrix}\lambda I&-\widetilde N\\-\widetilde N^\top&\lambda I\end{pmatrix}\succeq0$ with $\lambda=\|\widetilde N\|$, and $W_1^{1/2}\widetilde NW_2^{1/2}=N_{\rm off}$. ✔ The induced form in $(m_{\mathcal I_B}(y),m_{\mathcal I_C}(y))$ is a sum of squares of polynomials of degree $\le|b\oplus b'|\le2r$, hence a degree-$4r$ SoS; $m_{b,b'}^2\equiv1$ and $y_by_{b'}y_cy_{c'}\equiv m_{b,b'}m_{c,c'}$ are legal reductions at degree $\le4r$. Repeated monomials ($m_{b,b'}=m_{b',b}$) are harmless. Hence $Q_4\le\|\widetilde N\|(\operatorname{tr}W_1+\operatorname{tr}W_2)\le4d\|\widetilde N\|$. ✔ Trace: $\sum_{\mathcal I_B}V_1\le\sum_a d_a^2/\alpha_a^2\le|A|\le d$ and $|\mathcal I_B|\Lambda_0\le d^{2r}d^{1-2r}=d$. ✔ (MC: $\operatorname{tr}W_1\approx1.1$–$1.6$ vs. bound $18$–$24$.)

**(C.2) Exact diagonal variance.** The entry $((b_1,b_2),(b_3,b_4))$ of $\sum_a\mathbb E[\widetilde B^{(a)}\widetilde B^{(a)\top}]$ involves $\mathbb E[\widetilde G'_{ab_1c_1}\widetilde G'_{ab_3c_1}\widetilde G'_{ab_2c_2}\widetilde G'_{ab_4c_2}]$ with $c_1\ne c_2$. The two pairs live on disjoint sets of $k$-subsets (they differ in some $S_i$, $i\ge r+2$), so the expectation factorizes into $\mathbf 1[b_1=b_3]\mathbf 1[b_2=b_4]W'_{ab_1c_1}W'_{ab_2c_2}$ — strictly diagonal. ✔ **MC confirms** (off-diagonal mass at MC-noise level; exactly $0$ in the sparse-weight run). Diagonal: $\frac{1}{V_1+\Lambda_0}\sum_a\alpha_a^{-2}\sum_{c_1\ne c_2}\frac{W'W'}{V_2+\Lambda_0}\le\frac{V_1}{(V_1+\Lambda_0)\Lambda_0}\le\Lambda_0^{-1}=d^{2r-1}$. ✔ (MC: max diag $1.6$–$2.4$ vs. bound $9$–$12$.)

**(C.3) Kronecker truncation — does $W_1^{-1/2}(A^{(a)}\otimes A^{(a)})W_2^{-1/2}$ blow up? No.**
- $B^{(a)}=P_{\mathcal I_B}(A^{(a)}\otimes A^{(a)})P_{\mathcal I_C}$ is exactly right: $(A\otimes A)_{(b,b'),(c,c')}=A_{bc}A_{b'c'}$. $\|B^{(a)}\|\le\|A\otimes A\|=\|A\|^2$. ✔
- The preconditioners only enter through $\|W_i^{-1/2}\|\le\Lambda_0^{-1/2}$, so $\|\widetilde B^{(a)}\|\le\|A^{(a)}\|^2/(\alpha_a\Lambda_0)$. **MC confirms** the ratio $\|\widetilde B^{(a)}\|\big/\big(\|A^{(a)}\|^2/(\alpha_a\Lambda_0)\big)\le0.73<1$ across all slices and trials. ✔
- Matrix Gaussian series: $\sum_{b,c}H_{bc}H_{bc}^\top=\operatorname{diag}(\Delta'_{AB}(a,\cdot))$, norm $\le D$ by (3.1); same for the transpose. Tropp's rectangular bound (Thm 4.6.1 / 4.1.1 via dilation) with $(d_1+d_2)\le2d^r$ and $R_0^2/(2D)=12\ell$ gives $(2d^r)^{-11}$. ✔ No linear Bernstein term — this is the real source of the saved $\log$.
- Worst case for the uniform cap is $\alpha_a=1/d$: $L=2R_0^2d/\Lambda_0=48\,d^{2r}\cdot d^{-r-1/2}\ell=48\,d^{r-1/2}\ell$. Compare $\sqrt v=d^{r-1/2}$: so $L\approx48\ell\sqrt v$, the standard balanced regime, **no blow-up**. ✔
- (a) independence across $a$ (deterministic $W_1,W_2,\alpha_a$), mean zero ($b\ne b'$, $c\ne c'$ kills $\mathbb E B^{(a)}$), bound $48d^{r-1/2}\ell$. ✔ (b) PSD domination as in Part B. ✔ (c) $\mathbb E\|A\|_F^4\le3d_a^2\le3\alpha_a^2$ cancels $\alpha_a^{-1}$; remainder $2d\sqrt3\,d^{2r-1}(2d^r)^{-11/2}=2^{-9/2}\sqrt3\,d^{-7r/2}$. ✔
- Bernstein with $\ln(2d^{2r})<2\ell$: $2d^{r-1/2}\sqrt\ell+32d^{r-1/2}\ell^2+\text{tiny}$; coefficient $\le32.91<35$ at $\ell=\ln6$ (decreasing in $\ell$). ✔ $\mathbb EQ_4\le140\,d^{k/2}\ell^2$. ✔

### 1.5 Combination (Jensen) — ✔ correct, one notational fix needed
$\sup_{\widetilde{\mathbb E}}\widetilde{\mathbb E}[F]^2\le \bar Q(G):=Q_1+2|C|\|M^{(C)}\|+2|B|\|M^{(B)}\|+4d\|\widetilde N\|$ pointwise in $G$, and $\mathbb E\sqrt{\bar Q}\le\sqrt{\mathbb E\bar Q}\le\sqrt{226}\,d^{k/4}\ell=15.03\,d^{k/4}\ell<16d^{k/4}\ell$. Plus Part A: $16+12=28$. ✔
**Issue (see §4, item 2):** $Q_1,\dots,Q_4$ are *defined* as functions of $\widetilde{\mathbb E}$, yet the text writes $\mathbb E[Q_2]$, $\mathbb E[Q_4]$ as if they were $\widetilde{\mathbb E}$-free random variables. The argument is sound only because each bound is uniform in $\widetilde{\mathbb E}$; this should be made explicit.

### 1.6 Sanity against known barriers
For uniform $W$ on $\binom{[d]}3$ the lemma gives $O(d^{3/4}\log d)$, matching the known degree-4 SoS value $\tilde\Theta(d^{3/4})$ of a Gaussian 3-tensor and *not* beating the constant-degree lower bound (§5 of the paper). Degenerate hypergraphs (all clauses on one triple; a star $\{1,b,c\}$) are correctly absorbed by Part A. Nothing is "too good to be true".

---

## 2. Theorem 1.1 / 1.4(1): decoupling and Jensen $e^k\to e^{k/2}$ — ✔ correct, one false sentence
- Level 1: $\sum_a\sqrt{W_a}\le\sqrt d$. ✔ Level 2: Grothendieck on the $d\times d$ unit-diagonal block, $<3\sqrt d$. ✔
- Even $s=2t$: $\Pr[U\text{ one-per-part}]=(2t)!/(2t)^{2t}=p_{2t}$ exactly for every $U$, so $\sum_UG_UY_U=p^{-1}\mathbb E_S[\sum_{U\in B\times C}G_UY_U]$ and $\sup_Y$ moves inside by convexity. ✔ Jensen $\mathbb E_S\sqrt{W_{2t}(S)}\le\sqrt{p_{2t}}$ and $e^{2t}>(2t)^{2t}/(2t)!$ — the $e^{s/2}$ sharpening is valid. ✔
- Odd $s=2t+1$: restriction monotonicity $\mathcal K^{(k)}_{4r}|_{\mathcal Q_{\le s}}\subseteq\mathcal K^{(s)}_{4t}$ ✔ ($s\le 4t$ iff $t\ge1/2$); rescaling $\widetilde G_U/\sqrt{W_s(S)}$ gives variances summing to exactly $1$ ✔; Lemma 3.1 with $r\to t$; Jensen gives $28/\sqrt{p_s}<28e^{s/2}$. ✔
- $k=3$: $28/\sqrt{2/9}=59.40<60$; $4\sqrt d\le 2.43\,d^{3/4}\ln(2d)$ for all $d\ge2$ (max of the ratio is $2.43<4$), so $64$ holds. ✔
- General $k$: $q=e^{1/2}2^{1/4}=1.9607>1.96$, $28/(1-1/1.96)=57.17<62$, and $62e^{k/2}d^{k/4}\ln(2d^r)\le31ke^{k/2}d^{k/4}\ln(2d)$ via $\ln(2d^r)\le r\ln(2d)<\tfrac k2\ln(2d)$. ✔
- **❌ False intermediate sentence:** "*every level $s\in[k]$ is bounded by $28\,q^s\ln(2d^r)$*". For $s=1$ this reads $\sqrt d\le28e^{1/2}d^{1/4}\ln(2d^r)$, i.e. $d^{1/4}\le46.2\ln(2d^r)$, which **fails for $d\ge10^{13}$ ($r=1$) and $d\ge10^{14}$ ($r=2$)**. The final constant $62$ is nonetheless safe: bounding levels $1,2$ by $4\sqrt d\le4q^k\ln(2d^r)$ and summing $s\ge3$ geometrically gives $\le61.2\,q^k\ln(2d^r)$; numerically the ratio to $62q^k\ln(2d^r)$ is $\le0.69$ for $k\in\{3,5,7\}$ over $d\in[10,10^{79}]$. **Must be fixed in the text** (one sentence).

## 3. Corollary 1.2 / Theorem 1.4(2) — ✔ correct, two statement-level imprecisions
- Rademacher→Gaussian via $\xi_j|g_j|\overset d=g_j$ and $\mathbb E|g|=\sqrt{2/\pi}$: standard and correctly executed; grouping multiplicities $\sum_{j:e_j=U}g_j\overset d=\sqrt m\,\widetilde G_U$ with $W_U=c_U/m$ is exactly what makes the multi-hypergraph case free. ✔
- McDiarmid with bounded differences $2$: $t=\sqrt{2m\ln(1/\delta_{\rm fail})}$. ✔ Resulting $C_{\rm XOR}\approx 60^2\pi/2\approx5.7\cdot10^3$ for $k=3$. ✔
- **Imprecision A:** the SDP solver returns a value within $\varepsilon/2$ *above* $\alg$; the corollary then certifies $\le\tfrac12+\tfrac32\varepsilon$, not $\le\tfrac12+\varepsilon$. Rescale $\varepsilon\to2\varepsilon/3$ or state the output as "$\le\tfrac12+\varepsilon+\varepsilon/2$".
- **Imprecision B:** runtime "$\operatorname{poly}(d,\log(1/\varepsilon))$" ignores reading $m$ clauses; say $O(m)+\operatorname{poly}(d,\log 1/\varepsilon)$, or take the input as multiplicities $(c_U)_{U\in\mathcal Q_k}$.

## 4. Section 4 (DP) — ✔ correct
- **zCDP composition.** Query draw: $\ell_U^{(s)}$ is $(4/\alpha)$-Lipschitz in $\mu_U$, shift $2/n$, so score sensitivity $8T/(\alpha n)$; exponential mechanism with $\eta=\tfrac12$ gives $\varepsilon_{\rm draw}=8T/(\alpha n)$, hence $\tfrac12\varepsilon_{\rm draw}^2$-zCDP. Gaussian release: rescaled $\ell_2$-sensitivity $\sqrt{\sum_U\widehat W_U(2/n)^2}/\sigma_0=2/(\sigma_0n)$ (uses $\sum\widehat W_U=1$), so $2/(\sigma_0^2n^2)$-zCDP. $\rho_{\rm tot}=\tfrac{32ST^3}{\alpha^2n^2}+\tfrac{\varepsilon^2}{32\ln(1/\delta)}$ ✔; under (4.1) $\rho_{\rm tot}\le\varepsilon^2/(16\ln(1/\delta))$ ✔; conversion $\le\varepsilon^2/(16\ln 2)+\varepsilon/2=0.590\varepsilon<0.6\varepsilon$ at $\varepsilon=1,\delta=\tfrac12$ ✔. Conditioning on $\widehat W^{(t)}$ (part of the transcript) is legitimate for adaptive composition since each $\rho_j$ is a uniform bound. ✔ The removal of $\sqrt{\log((k\log d)/\delta)}$ relative to advanced composition is real.
- **Accuracy step 1.** Approximate-minimizer rearrangement, $\widetilde G_U\sim\mathcal N(0,\sigma_0^2\widehat W_U)$, split into $\pm\overline G$ (avoids assuming sign symmetry on even coordinates — good), $1$-Lipschitz in $g$, Borell–TIS with $\beta/(4T)$ each; $1/32-1/100>1/50$ gives the $1600$. ✔ Pointwise $\ell_U\le\mathbf 1[|z|>\alpha/2]\le4z^2/\alpha^2$ gives empirical loss $\le1/8$. ✔
- **Accuracy step 2.** Symmetrization ($2$) × Ledoux–Talagrand contraction with absolute values ($2L$, $L=4/\alpha$) × Gaussian comparison ($\sqrt{\pi/2}$) $=\tfrac{16}{\alpha}\sqrt{\pi/2}$ ✔; $\sup|\cdot|\le\sup\langle g,\cdot\rangle+\sup\langle-g,\cdot\rangle$ via $0\in\mathcal K$ ✔; grouping gives $\tfrac1{\sqrt S}\sum\overline G_UY_U$ ✔; $32\sqrt{\pi/2}=40.1$, absorbing $\tfrac{1}{2\sqrt S}$ into $41$ needs $W_k/\alpha\ge0.56$, trivially true ✔; $41/656=1/16$ and $656^2=430{,}336<C_S$ ✔; McDiarmid with increments $1/S$ ✔.
- **Potential argument.** $\Phi^{(t+1)}=\Phi^{(t)}\sum_UW^{(t)}_Ue^{\eta\ell_U}$, $e^{\eta z}\le1+(e^\eta-1)z$ on $[0,1]$, $\ln(1+(e^{1/2}-1)/4)=0.150298<0.1503$ ✔; median argument correct for both parities of $T$; $0.25-0.1503=0.0997$, $11\cdot0.0997=1.097>1$ ✔.
- **Sample complexity assembly** matches Theorems 1.3 and 1.4(3) exactly; the $o(d)$ threshold $\alpha=\omega(d^{-1/8}\log^{5/4}d\,\varepsilon^{-1/2}\log^{1/4}(1/\delta))$ is the correct inversion. ✔
- Nit: "$S=O(d^{k/4}n+\log(1/\beta))$" drops a $\log^2 d$ (and $k^2e^k$) factor — $S=O(W_k^2/\alpha^2)=O(k^2e^kd^{k/4}n\log^2 d)$. Harmless for the $d^{O(k)}\operatorname{poly}(n)$ runtime claim, but should be stated correctly.

---

## 5. Required changes (all small; no new mathematics)

1. **§3, proof of Thm 1.4(1):** replace "every level $s\in[k]$ is bounded by $28q^s\ln(2d^r)$" (false for $s=1$, $d\gtrsim10^{13}$) by: levels $s=1,2$ contribute $\le4\sqrt d\le4q^k\ln(2d^r)$; levels $s\ge3$ are $\le28q^s\ln(2d^r)$; sum $\le(4+57.2)q^k\ln(2d^r)<62\,q^k\ln(2d^r)$.
2. **Lemma 3.1, Part B/C:** introduce $\widetilde{\mathbb E}$-free majorants, e.g. $\bar Q_1:=Q_1$, $\bar Q_2:=2|C|\|M^{(C)}\|_{\rm op}$, $\bar Q_3:=2|B|\|M^{(B)}\|_{\rm op}$, $\bar Q_4:=4d\|\widetilde N\|_{\rm op}$, state $\sup_{\widetilde{\mathbb E}}\widetilde{\mathbb E}[F]^2\le\sum_i\bar Q_i$ pointwise in $\widetilde G$, and take $\mathbb E\sqrt{\sum\bar Q_i}$. As written, "$\mathbb E[Q_2]$" is undefined because $Q_2$ depends on $\widetilde{\mathbb E}$.
3. **Corollary 1.2:** fix the $\varepsilon/2$ SDP slack (certified value is $\le\tfrac12+\tfrac32\varepsilon$ as stated) and add $O(m)$ input time or define the input as multiplicities.
4. **§4 runtime paragraph:** correct $S=O(d^{k/4}n+\log(1/\beta))$ to include the $\log^2 d$ (and $k$-dependent) factors.
5. **Attribution check (not verifiable by this referee from the manuscript alone):** the abstract/intro/overview attribute $1/\varepsilon^5$ to [AGK22, GKM22] and $1/\varepsilon^4$ to [HKM23], point to [AGK22, Lemma 5.13] for the row-$\ell_1$ bottleneck, and claim to "resolve the constant-degree case of an open question of [HKM23, Remark 4.2]". Remark 3.3 already hedges the last point appropriately; please verify the exact exponents and lemma numbers against the published versions and soften "resolving" to "answering the constant-degree/polynomial-time case of" if Remark 4.2 of HKM23 is primarily about the Kikuchi trade-off.

## 6. Optional suggestions
- Part C(2) actually yields the sharper $\min\{V_1/\Lambda_0^2,\,1/\Lambda_0\}$; not needed, but worth a footnote since it explains why $\Lambda_0=d^{1-2r}$ is the balance point ($\operatorname{tr}W_i\lesssim d$ vs. $v\lesssim\Lambda_0^{-1}$).
- Citation of [BS16, Prop. 3.3] for "pure DP ⇒ $\tfrac12\varepsilon^2$-zCDP": the statement is Proposition 1.4 in BS16 (3.3 is the underlying Rényi bound); either is acceptable.
- The constant $C_S=5\cdot10^5$ and $C_{\rm XOR}\approx5.7\cdot10^3$ are enormous; a remark that no attempt was made to optimize constants would pre-empt reviewer comments.

---

## 7. Referee's numerical checks (reproducible)
Script: `stress.py` in the session scratchpad (NumPy; run with `uv run --with numpy python -I stress.py`). Outputs:

| Check | Result |
|---|---|
| $2K_G\sqrt{\ln2}$ | $2.9689<3$ ✔ |
| $R_1^2/D<29\ell$ for $\ell\in\{\ln6,2,3,5,10,50\}$ | all ✔ (e.g. $48.8<52.0$ at $\ell=\ln6$) |
| $Q_2$ coefficient $2\sqrt2+116/3+2^{-3}\sqrt3$ | $41.71<42$ ✔ |
| $Q_4$ coefficient $(2\sqrt\ell+32\ell^2)/\ell^2+\sqrt3\,2^{-9/2}$ | $32.91$ at $\ell=\ln6$, decreasing; $<35$ ✔ |
| $\sqrt{226}$ | $15.03<16$ ✔ |
| $28/\sqrt{2/9}$ | $59.40<60$ ✔ |
| $\max_d 4\sqrt d/(d^{3/4}\ln 2d)$ | $2.43\le4$ ✔ (so $64$ holds) |
| $q=e^{1/2}2^{1/4}$; $28/(1-1/1.96)$ | $1.9607$; $57.17<62$ ✔ |
| "$\sqrt d\le28q\ln(2d^r)$" ($s=1$ level) | **fails at $d=10^{13}$ ($r=1$), $10^{14}$ ($r=2$)** ❌ |
| $(4\sqrt d+\sum_{s\ge3}28q^s\ell)/(62q^k\ell)$, $k\in\{3,5,7\}$, $d\le10^{79}$ | $\le0.69$ ✔ (final constant safe) |
| $\ln(1+(e^{1/2}-1)/4)$; $11\cdot0.0997$ | $0.15030$; $1.097>1$ ✔ |
| zCDP→DP at $\varepsilon=1,\delta=\tfrac12$ | $0.590<0.6$ ✔ |
| $32\sqrt{\pi/2}$; $656^2$ vs $C_S$ | $40.1$; $430{,}336<5\cdot10^5$ ✔ |
| MC ($r=1$, $d\in\{9,12\}$, regular random weights): $\|\widetilde B^{(a)}\|\le\|A^{(a)}\|^2/(\alpha_a\Lambda_0)$ | max ratio $0.73$ ✔ |
| MC: $\sum_a\mathbb E[\widetilde B\widetilde B^\top]$ off-diagonal | noise-level ($0$ exactly in sparse run) ✔ |
| MC: max diagonal of $\sum_a\mathbb E[\widetilde B\widetilde B^\top]$ vs $1/\Lambda_0$ | $2.4\le12$ ✔ |
| MC: $\operatorname{tr}W_1,\operatorname{tr}W_2$ vs $2d$ | $\le1.6\le24$ ✔ |
| MC: $\mathbb E\|\widetilde N\|$ vs $35\sqrt d\ln^2(2d)$ | $2.8\ll1225$ ✔ (bound very loose at small $d$, as expected) |
| $\mathbb E[(\sum W_cg_c^2)^2]\le3(\sum W_c)^2$ | $1.27\le3$ ✔ |
| Mean of $(uu^\top-\operatorname{diag})^2$: off-diag $0$, diag $W_c\sum_{c''\ne c}W_{c''}$ | errors $\le4\cdot10^{-4}$ ✔ |

**Summary for the PC.** The bucket-free Lemma 3.1 is correct and genuinely sharper than the bucketed predecessor: the weighted peeling, the $\alpha_a=d_a+1/d$ Cauchy–Schwarz, the exact diagonal preconditioners $W_1,W_2$ (whose inverse square roots enter only through $\Lambda_0^{-1/2}$ and do not blow up), the Gaussian-series Kronecker truncation, the $e^{k/2}$ Jensen decoupling, and the zCDP accounting all survive adversarial scrutiny and numerical stress-testing. Recommend acceptance after the five small textual fixes in §5.
