# Referee report: Problem #34, Distribution-Shifted Public-Private DP

**Audited files.** `SOLUTION.md` (md5 `0193c6aa…`) and `verify.py` (md5 `3aa2788a…`). Neither was modified.
**Date.** 2026-12-16. Literature checked through arXiv `2612.*`.
**Scripts.** `/tmp/p34/adv/` (temporary; the key derivations are reproduced below).

## Verdict: **MAJOR REVISION**

The main ideas survive, but the manuscript cannot be accepted as "solved tightly".

- One displayed lower bound is **false**, and I give both the arithmetic error and a learner that beats it.
- One named example class, intervals, **violates the hypothesis** of the theorem it illustrates.
- The cryptographic proof has a **real hole in its PCPP tape**, which is repairable.
- The "no prior work" claim is **contradicted by published results** that already contain parts of Theorems 3.2 and 4.2.

What I believe is correct, after the repairs listed below:

| Result | Status |
|---|---|
| Lemma 3.1, Theorem 3.2 (upper bounds for $M$, $\chi^2$, TV with $\eta<\alpha$) | **Correct.** Largely known (P0-4) |
| Theorem 3.3 (complemented learner, $\eta<2\alpha$) | **Correct as stated.** The intervals example is wrong, and $n_{\rm priv}$ is not optimal |
| Theorem 3.4 (breakdown for $\eta>2\alpha$) | **Conclusion correct.** One false step, one missing step, and the table overclaims |
| Theorem 3.5(1),(2) ($Md/\alpha$; $d/\alpha+\kappa d/\alpha^2$) | **Correct for the specific class $\mathcal C_{d,N}$.** Amplification step missing. Not a bound for every class |
| Theorem 3.5(3), $n_{\rm pub}$ | Correct for $N=\infty$. Finite-$N$ threshold unproved |
| Theorem 3.5(3), $n_{\rm priv}$ | **FALSE** |
| Theorem 3.5(4) | Correct (standard) |
| Lemma 4.1, Theorem 4.2 | **Correct** up to constant slips. The density-ratio case is already in the PMW$^{\rm Pub}$ paper |
| Lemma 4.3, Lemma 4.4(1),(2) | **Correct.** I re-derived every constant |
| Theorem 4.5(1)–(3), i.i.d. public data | **Proof broken as written** by the one-bit flag. Repairable; I believe the theorem |
| Theorem 4.5(1), worst-case $D_{\rm pub}$ | Not proved as stated |
| Theorem 4.5(4) | Same flag hole, and the constant $C_{\rm PCP}$ is wrong |

---

## P0: must fix before any further claim of correctness

### P0-1. The $n_{\rm priv}$ lower bound in Theorem 3.5(3) is false

Claim: $n_{\rm priv}=\Omega\big(\frac{d\eta}{(2\alpha-\eta)^2}+\frac{d}{\varepsilon(2\alpha-\eta)}\big)$ for unlabeled public data.

**(a) The arithmetic is wrong.** The proof says error $\le\alpha=\frac\eta2+\frac{\eta\gamma}2$ "requires guessing $\sigma_j$ correctly on at least $3/4$ of the coordinates". If a fraction $f$ is guessed correctly, the error is
$$\eta\Big(f(\tfrac12-\gamma)+(1-f)(\tfrac12+\gamma)\Big)=\eta\Big(\tfrac12-\gamma(2f-1)\Big).$$
This is at most $\eta(\frac12+\frac\gamma2)$ if and only if $f\ge\mathbf{1/4}$, not $3/4$. The sign was flipped: $\alpha$ is *above* $\eta/2$, so a coin flip on each copy already succeeds.

On the paper's own "hard" instance, **a learner using zero private samples wins**. Simulated success of random guessing:

| $(\eta,\alpha)$ | $d=20$ | $d=200$ | $d=2000$ |
|---|---|---|---|
| $(0.10,\,0.06)$ | 0.997 | 1.000 | 1.000 |
| $(0.10,\,0.0505)$ | 0.981 | 1.000 | 1.000 |
| $(0.19,\,0.10)$ | 0.993 | 1.000 | 1.000 |

**(b) The statement itself is false, not just its proof.** Write $\Delta_2=2\alpha-\eta$. This two-stage pure-DP learner beats the bound:

1. *Choose $\sigma$.* Run the exponential mechanism over $\sigma\in\mathcal C|_U$ with score equal to minus the number of private errors **strictly outside** $\mathrm{DIS}(V_\sigma)$. The true $\sigma^*$ has score exactly $0$. This is therefore a zero-competitor (realizable) selection, and multiplicative Chernoff gives outside-error $\le\Delta_2/8$ with $n=\tilde O\big(\frac{d}{\Delta_2\min(1,\varepsilon)}\big)$.
2. *Choose one global bit $b$.* For every $\sigma$ simultaneously, $P_{\rm priv}(\mathrm{DIS}(V_\sigma))\le\tau+\eta$, so some $b$ has error at most $(\tau+\eta)/2$ there. Using fresh samples, this is one scalar comparison at scale $\Delta_2$ inside mass at most $\eta+\tau$. It costs $O\big(\frac{\eta}{\Delta_2^2}+\frac1{\Delta_2\min(1,\varepsilon)}\big)\log\frac1\beta$, **with no factor $d$**.

In total
$$n_{\rm priv}=\tilde O\Big(\frac{d}{\Delta_2\min(1,\varepsilon)}+\frac{\eta}{\Delta_2^2}\Big).$$
At $\varepsilon=1$ its ratio to the claimed lower bound is $\tilde O(\Delta_2/\eta+1/d)\to0$.

I ran this learner (exact exponential-mechanism sampling, $\alpha=0.1$, $\varepsilon=1$). It succeeded in 20/20 trials at each setting:

| $d$ | $\eta/\Delta_2$ | $n_{\rm priv}$ / claimed bound (constant set to 1) |
|---|---|---|
| 50 | 10 | 5.3 |
| 200 | 40 | 1.7 |
| 400 | 160 | 0.52 |

The ratio falls as predicted. The contradiction itself comes from the asymptotics, since the $\Omega$ constant is unspecified.

**Consequences.** The summary-table entry $\tilde\Theta\big(\frac{d\eta}{(2\alpha-\eta)^2}+\cdots\big)$ is wrong. The abstract's "exact matching upper and lower bounds in all shift parameters" is wrong. The $n_{\rm priv}$ in Theorem 3.3 is suboptimal.

**Suggested replacement.** Upper bound: the two-stage learner above. Lower bound: keep $\eta Q_0^{\rm bal}$ on $B_0$, which forces about $\eta/2$ error, and put mass $\Theta(\Delta_2)$ on a $d$-point shattered set. The remaining budget is $\Theta(\Delta_2)$, so $n_{\rm priv}=\Omega\big(\frac{d}{\Delta_2\min(1,\varepsilon)}\big)$. This matches up to logs and the additive $d$-free term $\eta/\Delta_2^2$, whose necessity is open as far as I can tell.

### P0-2. The PCPP soundness step in Theorem 4.5 fails: the flag is one unprotected bit

Block $i$'s input tape is $(b^{(i)},u_i,e^{(i)})$, where $u_i,e^{(i)}$ have length $L_m$ but **$b^{(i)}$ is a single bit**. The circuit accepts *any* $(u,e)$ when $b^{(i)}=0$.

Take any garbage tape $(1,u,e)$ with no signature behind it. It is at Hamming distance **1** from the accepted tape $(0,u,e)$, which is relative distance $1/(2L_m+1)\to0$. Proximity soundness guarantees rejection only for tapes *far* from the language. It therefore says nothing here: an honest proof for $(0,u,e)$ with the flag flipped can pass.

So the "crucial design property" is false as written, namely that any block passing to within $\Delta_{\rm PCP}$ has an extractable *signed* witness. The proof uses it in all four parts through the event $G_i$. Testing the marginal $\Pr[b^{(i)}=1]$ does not help, because that tests the flag's value and not whether the proof refers to it.

This breaks the proof, not (I believe) the theorem. **Repair:**

- Put $b^{L_m}$ (or any constant-distance encoding of $b$) on the tape.
- Add the $L_m$ equality marginals between the copies and the shared $b$.
- Choose the proximity parameter below a constant fraction of each of the three segments.
- Recompute $K_1$, $C_2$, $\alpha_0$ and $C_{\rm PCP}$. In Part (1) the dummy branch can simply be deleted.

The manuscript should also state the PCPP as a *proof of knowledge*, with $\sigma_i$ encoded inside the proof, and cite a precise theorem. Ullman–Vadhan's "Levin reductions" give extraction. Extraction combined with proximity needs its own sentence.

### P0-3. Intervals do **not** satisfy the disagreement-net property

The abstract, the §3.3 title and Remark 3.6 all list intervals as a "bounded-disagreement" class. Take $\sigma\equiv0$. Then $V_\sigma$ contains every interval that avoids $U$, so $\mathrm{DIS}(V_\sigma)\supseteq\mathbb R\setminus U$. For atomless $P_{\rm pub}$ this has mass **1 for every $n_{\rm pub}$**. Simulation gives 1.0 at $n_{\rm pub}=10,10^3,10^5$. This is the textbook example of an unbounded disagreement coefficient.

The *conclusion* for intervals is true, but it needs a different hypothesis. Replace "disagreement-net" by **public bracketing**: from $U$ one can build a finite list of pairs $\ell\le u$ such that every $c\in\mathcal C$ has some $\ell\le c\le u$ with $P_{\rm pub}(u\setminus\ell)\le\tau$. The same identity gives $\mathrm{err}(\ell)+\mathrm{err}(u)=P_{\rm priv}(u\setminus\ell)\le\tau+\eta$, and the exponential mechanism runs over the list. Intervals then work by snapping endpoints to adjacent public points; axis-aligned boxes work the same way.

**This also settles part of the "residual gap".** Adams and Nobel (Bernoulli 18(4), 2012; `arXiv:1010.4515`, Cor. 1) prove that every separable VC class has finite bracketing numbers under *every* probability measure. So when $P_{\rm pub}$ is known ("$n_{\rm pub}=\infty$", the convention of Theorem 3.4), **every separable VC class is semi-privately learnable for all $\eta<2\alpha$**, with $n_{\rm priv}$ finite, depending on $P_{\rm pub}$ and uniform over $P_{\rm priv}$. What remains open is a bound on $n_{\rm pub}$ and $n_{\rm priv}$ uniform over $P_{\rm pub}$, because VC dimension alone does not bound bracketing numbers. The manuscript should state the open question that way.

### P0-4. The novelty claim is contradicted by prior work

§1 states: "*No prior work characterizes the distribution-free combinatorial PAC complexity in terms of* $(\mathrm{VC},d_L,\eta,\kappa,M)$", and that nothing about shifted semi-private PAC or this threshold was known. I read the following primary sources. None of the first four rows is cited for PAC learning, and the fifth is cited only as "practical".

| Prior result | What it already contains |
|---|---|
| Hopkins, Kane, Lovett, Mahajan, *Realizable Learning is All You Need*, `arXiv:2111.04746`, §6.4, Thm 6.22 and **Cor. 6.23** | Defines **semi-private learning under covariate shift**. For class-dependent TV shift $\le\alpha/2$ it gives $n_{\rm pub}=O((d+\log\frac1\delta)/\alpha)$ up to logs and $n_{\rm priv}=\tilde O(d\max\{\alpha^{-2},(\alpha\varepsilon)^{-1}\})$. This is Theorem 3.2(3) at $\eta\le\alpha/2$, under a *weaker* shift assumption |
| Blanchard, Shetty, Rakhlin, `arXiv:2602.20585` (Feb 2026), **Thms 11–12** | Private learnability with VC-dependent sample complexity holds **iff** the marginal family is generalized smooth, $\mu(A)\le\rho(\mu_0(A))$. Bound: $\frac{d\log(1/\alpha)+\log(1/\beta)}{\alpha^2}+\frac{d\log(1/\rho^{-1}(\alpha))}{\varepsilon\alpha}$ up to constants (log argument written in the natural orientation). Taking $\rho(x)=Mx$ and $\rho(x)=x+\sqrt{\kappa x}$ gives the private bounds of Theorem 3.2(1),(2). It also explains qualitatively why $M,\chi^2$ have no breakdown and TV does |
| Block, Bun, Desai, Shetty, Wu, `arXiv:2402.09483` | Semi-private PAC for VC classes with density ratio $\le1/\sigma$ between private and public marginals, and a remark on relaxing to $f$-divergences |
| Hopkins, Impagliazzo, Ye, `arXiv:2510.20200` (v2 Apr 2026), Thm 1.11 and §5 | The zero-shift lower bound $n_{\rm pub}=\Omega(d/\alpha)$ for a VC-$d$, $d_L=\infty$ class, by product thresholds, even with labeled public data |
| Liu, Vietri, Steinke, Ullman, Wu, `arXiv:2102.08598`, **Prop. 4.3** | Importance reweighting on the public support under shift: $m\ge\frac{32}{\alpha^2}\big(e^{D_2}+\frac{3\alpha}8e^{D_\infty}\big)\log\frac{4|Q|+4}\beta$. Since $e^{D_2}=1+\chi^2\le e^{D_\infty}=M$, **this is the $O(M\log d/\alpha^2)$ bound of Lemma 4.1(1)** |
| Dharangutte, Sanyal, `arXiv:2610.41980` (Oct 2026) | Direct-sum lower bounds $\Omega(\mathrm{ICP}/(\alpha\varepsilon))$ for improper DP learners, including $\Omega(d\log^*N)$ for products of thresholds. This is the private-side mechanism of Theorem 3.5(1),(2) |
| Pinto, Hu, Yang, Sanyal (PILLAR), `arXiv:2306.03962`, Thm 2 | $\eta$-TV-tolerant semi-private learning of large-margin halfspaces |
| Bassily, Mohri, Suresh, `arXiv:2208.06135`; Bassily, Cortes, Mao, Mohri, `arXiv:2306.08838` | Private domain adaptation from a public source |

**What I could not find in prior work**, and what the paper should be rebuilt around:

- the $\eta=2\alpha$ phase transition and the complemented learner;
- the *lower* bounds with the $M$ and $\kappa/\alpha^2$ dependence;
- truncation removing the $D_\infty$ term for $\chi^2$ shift;
- the entire cryptographic public-sample threshold (Theorem 4.5).

Three targeted searches for prior or concurrent work on Theorem 4.5 found nothing. That is evidence, not proof, of novelty.

---

## P1: serious errors or overclaims

**P1-1. The Part 1 table is not a characterization in $(d,d_L)$.** The entries $\tilde\Theta(Md/\alpha)$, $\tilde\Theta(d/\alpha+\kappa d/\alpha^2)$ and $\tilde\Theta(d/(2\alpha-\eta))$ are stated for general $\mathcal C$, but Theorem 3.5 proves them only for $\mathcal C_{d,N}$. They fail in general.
*Counterexample:* $\mathcal C=\mathrm{Thr}(\mathbb R)\sqcup\{0,1\}^{[d-1]}$ on disjoint domains has VC dimension $d$ and $d_L=\infty$. Use public data only to cover the threshold part, and enumerate all $2^{d-1}$ labelings of the cube. Then $\ln|\widehat{\mathcal H}|=O(d+\log n_{\rm pub})$ and $n_{\rm pub}=\tilde O(M/\alpha)$, **with no $d$**.
This also appears to answer, in the negative, the question left open in `arXiv:2510.20200`: whether every class with VC dimension $d$ and $d_L=\infty$ needs $\Omega(d/\alpha)$ public samples. State the bounds as worst-case over classes; the general-class lower bound provable this way is $\Omega(M/\alpha)$.

**P1-2. Remark 3.6 (agnostic, labeled, $n_{\rm pub}=\infty$) is false for improper learners.** It claims $n_{\rm priv}=\Omega(d/\alpha^2+d/(\alpha\varepsilon))$ is still needed under pure covariate shift, because the Bayes-optimal rule on $P_{\rm pub}$ can be bad on $P_{\rm priv}$. The Bayes rule $\mathbf 1[P(Y{=}1|x)>\frac12]$ is *pointwise* optimal, hence optimal under every $P_{\rm priv}\ll P_{\rm pub}$. With $P_{\rm pub}(X,Y)$ known, $n_{\rm priv}=0$ suffices. The remark confuses the Bayes rule with the best rule *in class*. Restrict it to proper learners and prove it, or delete it.

**P1-3. Theorem 3.4's partition step is false for arbitrary $x_0$.** "Fix any point $x_0$ … at least one of $\mathcal C_0,\mathcal C_1$ has Littlestone dimension $\ge d_L-1$ (and similarly VC)". Take $\mathcal C=\{(h,\mathrm{maj}(h)):h\in\{0,1\}^n\}$ with $x_0$ the majority coordinate. Exhaustive computation:

| $n$ | VC, Ldim of $\mathcal C$ | VC, Ldim of each side |
|---|---|---|
| 3 | 3, 3 | 1, 1 |
| 5 | 5, 5 | 2, 2 |

*Fix:* take $x_0$ to be the root of a depth-$d_L$ shattered tree for the $\log^*$ term, and separately a point of a shattered set for the VC term. For $d_L=\infty$ any $x_0$ works, because $\mathrm{Ldim}(A\cup B)\le\mathrm{Ldim}(A)+\mathrm{Ldim}(B)+1$. The same applies to $x_1$.

**P1-4. Missing amplification in every use of the ALMM bound.** ALMM Theorem 1 is for $(\frac1{16},\frac1{16})$-accurate learners with $\varepsilon=0.1$ and $\delta=O(1/(m^2\log m))$. It contains no weak-learning statement, contrary to §1 and the end of the proof of Theorem 3.4. The manuscript needs:
- private boosting for error $\frac12-\gamma$, *plus* confidence amplification. With $\beta=1/3$ the reduced learner succeeds only with probability about $1/2$;
- in Theorem 3.5(1),(2), a minimax step and amplification. The reduction yields error $\le\frac38$ with probability only about $\frac29$ on a *random* coordinate under a prior;
- a source for $\delta=o(1/n)$. ALMM does not cover it. Theorem 4 of `arXiv:2610.41980` ($\delta\le c/m$) does;
- in 3.5(3), error $\ge\frac12-\frac{\Delta_2}{8\eta}$ on $B_0$ for finite $N$. The edge tends to 0, so "$n_{\rm priv}=o(\log^*N/(\eta\varepsilon))$ suffices" is unproved. It is fine for $N=\infty$.

All of these look fixable.

**P1-5. The table overclaims in the window $2\alpha<\eta<4\alpha$.** The quantitative bound $\Omega((d+\log^*d_L)/(\alpha\varepsilon))$ is proved only for $\eta\ge4\alpha$. For $\eta\downarrow2\alpha$ the proof gives only impossibility when $d_L=\infty$, and the VC term degrades with the edge $\gamma$.

**P1-6. The agnostic $\tilde\Theta$ row for $\eta<2\alpha$ has no proof.** Theorem 3.3 is stated only for the realizable case, and 3.5(3) has no agnostic bound. I believe the row is true. Upper bound: $\min_b\mathrm{err}(h^{(b)})\le\mathrm{OPT}+\frac{\eta+\tau}2$. Lower bound: $B_0$ plus $d$ coins of bias $\Theta(\Delta_2)$. Write both out.

**P1-7. The "standard $\log^*(d_L)$ vs. $d_L$ gap" is out of date.** Stemmer and Tsfadia, *Refuting the Log-Star Conjecture for Private Learning* (`arXiv:2611.39890`, v2 of 13 Dec 2026), exhibit classes with VC $\le2$ and Littlestone dimension $\le L$ that need $\Omega(L\log L)$ samples. Moran–Yan is therefore tight up to constants in the worst case, and no $\mathrm{poly}(\mathrm{VC},\log d_L)$ bound exists. The discussion of $\eta>2\alpha$ must reflect this.

**P1-8. Part 2 under TV shift is not "solved tightly".**
- The range $\alpha\le\eta<C_{\rm PCP}\alpha$ is open in the text but not flagged in the verdict line. For $\alpha/2<\eta<\alpha$ the $(\alpha-\eta)^{-2}$ rate has no matching lower bound.
- The upper limit $\eta<\alpha$ is **not** the limit of polynomial time. Run PMW$^{\rm Pub}$ on the support $D_{\rm pub}\cup\{\text{uniform random rows}\}$. Write $P_{\rm priv}=(1-\eta)P_0+\eta Q$ and take $w^*$ to be $(1-\eta)P_0$ (density ratio $\le1$ to $P_{\rm pub}$) plus $\eta\cdot\mathrm{Unif}$. Each 2-way query errs by at most $\eta\cdot\max|Q(q)-\frac14|\le\frac34\eta$, and the KL budget is $O(1)$. Hence polynomial time succeeds for **all $\eta<\frac43\alpha$** with $n_{\rm pub}=O(\log d/(\alpha-\frac34\eta)^2)$ and polynomial $n_{\rm priv}$.
- Noise-free sanity run at $\alpha=0.12$: for $\eta=0.13$ and $0.15$, outputting $D_{\rm pub}$ errs by 0.133 and 0.151, while the modified PMW reaches 0.110 and 0.117.

**P1-9. `verify.py` does not test what §6 says it tests.** It exits 0 in about 2 s with all 7 suites passing, but:
- *Item 7* claims end-to-end Part 1 simulations, including $\mathcal S_\infty$ and $\mathcal S_{\chi^2}$ learning. The code draws **no private sample and runs no mechanism**. It evaluates two closed-form errors at one threshold, and the "breakdown" is the hard-coded value $0.5\,\eta>\alpha$.
- *Item 6* claims $M=5$ and a $\chi^2$ run. The code uses $M=4$ and has **no $\chi^2$ run, no exponential mechanism, no Laplace noise and no $\varepsilon$**.
- *Item 4*: the concrete-matrix assertion sits behind `if max_off <= 0.25`. The actual values are 0.83, 0.67 and 0.65, so it **never executes**.
- Nothing tests Lemma 4.4(1), the Theorem 3.5(3) arithmetic (P0-1), the PCPP tape, or the intervals claim. Every P0 error is invisible to the suite.

---

## P2: smaller corrections

1. **Equality checks cost $2\alpha$, not $\alpha$.** $\mathbf 1[u=v]$ is a sum of two 2-way marginals. The bounds $4\alpha$ and $4\alpha/\delta_m$ become $8\alpha$ and $8\alpha/\delta_m$. Update $K_1$, $C_2$, $\alpha_0$.
2. **Theorem 4.5(4) constant.** The statement uses $C_{\rm PCP}=1+1/\Delta_{\rm PCP}$, but the proof gets only $-o(\alpha)$ there and then "redefines" it as $2+1/\Delta_{\rm PCP}$. Fix the statement, and add the losses from the flag repair and the header test. Alternatively, define $B_{\rm priv}$ through the *extracted* $\tilde m$, which avoids the header.
3. **Worst-case $D_{\rm pub}\subset\mathrm{supp}(P)$** allows two rows with the *same* $m$ and complementary payloads. Both signatures on every $(m,i,\cdot)$ are then public, codeword balls are no longer disjoint, and the splicing argument fails. Require distinct identifiers. Also restrict to $\alpha\ge1/\mathrm{poly}(d)$: "all $\alpha\in(0,\alpha_0]$" breaks both the running time and the $o(\alpha)$ DP term.
4. **Small $n_{\rm priv}$.** "The reduction pads $n_{\rm priv}$ or evaluates against $P$" is not an argument when accuracy is measured against $D_{\rm priv}$ and $n_{\rm priv}\ll\log d/\alpha^2$. Assume $n_{\rm priv}\ge C\log d/\alpha^2$, or state the theorem for population accuracy.
5. **Algorithm 2 KL budget.** The default $K_0=\ln(32(1+\kappa)/\alpha)$ is below the $\ln(64(1+\kappa)/\alpha)$ that Lemma 4.1(2) supplies, so $T$ can be too small.
6. **Lemma 4.1, last line.** $\frac{\alpha/8}{1-\alpha/16}\le\frac\alpha8$ is false (0.0645 vs 0.0625 at $\alpha=\frac12$). Tighten the Bernstein deviation.
7. **Theorem 4.2.** Population error is $\alpha+\alpha/8$ as derived, not $\le\alpha$. Rescale.
8. **Lemma 4.4(1) endpoint.** Lemma 4.3 needs $2\tau<\frac3{32}$ strictly, but $\tau=\frac3{64}$ is allowed. The union bound also needs a strict/non-strict swap.
9. **Abstract of Part 2.** "Exact" hides a constant $\propto\gamma$ that vanishes as $\alpha\to d^{-1/2}$. Write $\Theta_\gamma$.
10. **Alon–Bassily–Moran is misquoted.** Its approximate-DP lower bound is $\Omega(1/\alpha)$, not $\tilde\Omega(d/\alpha)$, and its upper bound is stated in the agnostic setting. The boundary table's "recovers ABM exactly" should be corrected, and the $d/\alpha$ lower bound credited to `arXiv:2510.20200`.
11. **Adjacency.** Moran–Yan is stated for add/remove adjacency and §2.2 uses replacement. Add a line on conversion.

---

## Line-by-line checks that passed

- **Lemma 3.1.** The $\varepsilon$-net on $\mathcal C\triangle\mathcal C$, all three transfers, and the Sauer/log-absorption step are correct.
- **Theorem 3.2.** The Bernstein monotonicity in $t$ and the $\alpha L/\Delta^2$ realizable rate are correct.
- **Theorem 3.3.** The identity $\mathrm{err}(h^{(0)})+\mathrm{err}(h^{(1)})=P_{\rm priv}(\mathrm{DIS})$ and the $\frac38\Delta_2$ margin are correct.
- **Theorem 3.4.** The embedding, the Chernoff bound on $K$, the privacy of $\mathcal B$, and the $4\alpha/\eta$ dilution are correct.
- **Theorem 3.5(1),(2).** Both shift constructions are admissible. I re-derived $\chi^2=\frac{(8\alpha-p)^2}{p(1-p)}<\kappa$ for $\kappa>0$, with equality to 0 at $\kappa=0$.
- **Lemma 4.1(2).** The truncation bias and the Bernstein cancellation $B\cdot\frac\alpha{32}=1+\kappa$ are correct.
- **PMW potential argument.** The per-step drop of $\frac{9\alpha^2}{256}$ and the advanced-composition constants are correct.
- **Lemma 4.3.** Both cases and the constants $\frac{64}3$, $\frac{448}3<150$ and $\frac59$ are correct. Adversarial enumeration over $n\le12$ (about 300 weight vectors per $n$, 6 thresholds) gave a minimum ratio of exact probability to bound of 2.67.
- **Lemma 4.4(1).** The net size, independence across disjoint pairs, and exponent are correct. LP-optimal reweighting for $k\in\{16,32,64\}$, $n\le80$ beats uniform weights only by constants in the relevant regime.
- **Lemma 4.4(2).** The Hadamard-power rank argument and the constant $16e$ are correct.
- **GJS gadget.** 7/10, 6/10 and the ceiling were verified on all 16 assignments.
- **Theorem 4.5 outside P0-2.** Disjoint codeword balls, the DP exclusion of private identifiers, no-splicing via $(m,i,v_i)$, the $8\alpha$ correlation bound, and the $p=1/M$ and $p=1/(1+\kappa)$ dilutions are correct.

## Citation audit

**arXiv identifiers.** All 16 cited identifiers resolve to the stated titles and authors, including the two late-2026 ones I was most suspicious of.

- `2610.23160` (Moran–Yan) exists, and its Theorem 1 matches the quoted bound.
- `2510.00076` (Lyu) is in STOC 2026, and the $d^5$ and $d^{9.5}\log T$ figures are both in the paper.
- `2507.17895` (Setlur–Thaker–Ullman) is AISTATS 2026, PMLR 300.
- Ullman–Vadhan was confirmed as ECCC TR10-017 and J. Cryptology 33 (2020), 2078–2112.

**Mis-descriptions.** ABM (P2-10), ALMM "weak learning" (P1-4), and PMW$^{\rm Pub}$ as merely "practical" (P0-4).
**Missing.** Every paper in the P0-4 table except `2102.08598`, plus `2611.39890` and Adams–Nobel.

---

## Prioritized fix list

| # | Action | Effort |
|---|---|---|
| **P0-1** | Delete the false $n_{\rm priv}$ bound. Insert the two-stage learner and the $B_0$ + shattered-set lower bound. Correct the table and abstract | Moderate |
| **P0-2** | Repetition-encode the flag on the PCPP tape, add its equality marginals, recompute constants, cite a PCPP-of-knowledge theorem | Moderate |
| **P0-3** | Replace disagreement nets by public bracketing. Restate the open question using Adams–Nobel | Small |
| **P0-4** | Rewrite §1 and the gap claim. Credit Cor. 6.23, Thms 11–12, Prop. 4.3 and the direct-sum papers | Small |
| P1-1 | State bounds as worst-case over classes and include the disjoint-union counterexample | Small |
| P1-2 | Remove or restrict the agnostic labeled remark | Small |
| P1-3, P1-4 | Correct the partition step. Add boosting, amplification and minimax lemmas with correct $\delta$ | Moderate |
| P1-5, P1-6, P1-7 | Fix the $2\alpha$–$4\alpha$ row, prove the agnostic row, update the $\log^*$ discussion | Small |
| P1-8 | Downgrade the TV claim in Part 2, add the $\frac43\alpha$ improvement, flag the open window | Small |
| P1-9 | Make `verify.py` run the actual mechanisms, or make §6 describe what it does | Moderate |
| P2 | Constants and statement hygiene | Small |

**Path to acceptance.** If P0-1 to P0-4 and P1-1 to P1-4 are fixed, I would support acceptance on the strength of the $2\alpha$ transition, the $M$/$\chi^2$ public-sample lower bounds, and the cryptographic threshold. The word "exact" should be used only where a matching bound is proved.
