# Round-2 Referee Report: Problem #34, Distribution-Shifted Public-Private DP

**Audited files (SHA-256, unchanged before and after this audit).**
- `SOLUTION.md` `8ee840f2…3b81726`
- `verify.py` `285f0e9a…93f8343e`
- `REFEREE_FABLE.md` `2f9494af…c40` (Round-1 report, read only)
- `REVISION_NOTES.md` `d326250b…ae7` (authors' response, read only)

**Date.** 2026-12-16. **Scripts.** Session scratchpad (`adv/checks.py`, `adv/twostage_dcopy.py`); every number quoted below is reproduced in the text.

## Verdict: **MINOR REVISION**

All four Round-1 P0 findings are genuinely resolved, with no regression in the surrounding proofs. Eight of nine P1 items and all eleven P2 items are resolved. The repaired cryptographic proof (Theorem 4.5) is now correct in every step I could check; the two-stage public-bracketing learner (Theorem 3.3) and its matching $B_0$ + shattered-set lower bound (Theorem 3.5(3)) are correct and I reproduced the learner end-to-end on a real $d$-copy threshold instance.

One **new P1** item blocks acceptance as written: the sample-size accounting in the new Lemma 3.4a (private boosting-by-filtering) ignores that filtering overhead compounds across the $O(\log(1/\gamma))$ recursion levels. The displayed $\gamma^{-C_{\mathrm b}}$ with $C_{\mathrm b}\le 5$ is not proved by the argument given. Everything that uses Lemma 3.4a at constant edge survives (up to polylog factors), and every $d_L=\infty$ impossibility statement survives unchanged, so the blast radius is one table entry and one remark. Seven P2 items (one of them a bibliographic error on a load-bearing citation) are listed below.

| Result | Round 1 | Round 2 |
|---|---|---|
| Lemma 3.1, Theorem 3.2 | Correct | Correct; properly attributed |
| Theorem 3.3 (two-stage bracketing learner, $\eta<2\alpha$) | $n_{\rm priv}$ suboptimal; intervals example wrong | **Correct.** Realizable and agnostic parts re-derived; reproduced numerically |
| Lemma 3.4a (amplification + boosting, zero privacy loss) | — (new) | Privacy argument correct modulo abort handling (P2-N2); **sample accounting wrong for small $\gamma$ (P1-N1)** |
| Theorem 3.4 (breakdown $\eta>2\alpha$) | One false step, one missing step | Partition step fixed; impossibility and $\eta\ge4\alpha$ bound correct; $2\alpha<\eta<4\alpha$ quantitative bound **unproved** (inherits P1-N1) |
| Theorem 3.5(1),(2) | Amplification missing | Correct: Sion step and reduction constants re-derived |
| Theorem 3.5(3) $n_{\rm pub}$ | Finite-$N$ unproved | Correct for $N=\infty$; finite-$N$ remark inherits P1-N1 |
| Theorem 3.5(3) $n_{\rm priv}$ | **FALSE** | **Correct** ($\Omega(d/(\Delta_2\min(1,\varepsilon)))$, realizable and agnostic); $\delta$-hypothesis slightly too weak (P2-N5) |
| Lemma 4.1, Theorem 4.2 | Constant slips | Correct; new TV part (3) correct |
| Lemmas 4.3, 4.4 | Correct | Correct; P2-8 endpoint fix verified |
| Theorem 4.5(1)–(3) | Proof broken by 1-bit flag | **Correct** with the repetition-encoded tape; constants $K_1,C_2,\alpha_0$ re-derived |
| Theorem 4.5(4) | Flag hole + wrong constant | **Correct**; $C_{\rm PCP}=11+1/\Delta_{\rm PCP}$ leaves margin $\tfrac32\alpha$ |
| PCPP-of-knowledge primitive | Imprecise | Still a composite citation (P2-N3) |

---

## 1. Round-1 findings, point by point

### P0 (4/4 resolved)

**P0-1 (false $n_{\rm priv}$ lower bound) — RESOLVED.** The false bound and its proof are gone (L293, L341–348). The replacement two-stage $(\varepsilon,0)$-DP learner (L178–202) is correct: I re-derived the Stage-1 zero-competitor Chernoff step ($\Pr[\widehat{p}<p/2]\le e^{-np/8}$), the exponential-mechanism utility at $\gamma_1/2$, the exact identity $\mathrm{err}(\hat\ell)+\mathrm{err}(\hat u)=2p_{\hat k}+P_{\rm priv}(G)$, the bound $\min\le\alpha-\Delta_2/4$, and the Stage-2 Bernstein + EM budget $\Delta_2/16+\Delta_2/16+\Delta_2/8=\Delta_2/4$. Privacy via parallel composition on a deterministic split is correct. The new lower bound (L341–348) is correct: $E[\mathrm{err}_{\rm shat}]\le\frac78\cdot\frac5{32}+\frac18=\frac{67}{256}$, the statistical step gives $n\ge\frac{61}{512}\frac d{\Delta_2}$ (I get $0.11914$, matching), and the group-privacy step gives $p_j(k)\ge0.98/(1+e^{1/4})=0.429>0.42$ and $0.8\cdot0.42=0.336>0.2617$. Table, abstract, and Remark 3.6(2) now state the open additive $\eta/\Delta_2^2$ term honestly. I also ran the learner myself on real $d$-copy thresholds (public brackets built from drawn $U$, adversarial TV mass planted inside the public gap containing $t_j^*$, exact exponential mechanism, exact population error): 15/15 successes at $(d,\eta/\alpha)\in\{(20,1.5),(20,1.8),(50,1.9)\}$ with $n_{\rm priv}$ one to two orders of magnitude below the old $d\eta/\Delta_2^2$ scale (e.g. $n_{\rm priv}=1.4\times10^5$ vs $9.5\times10^6$ at $d=50,\Delta_2=0.01$).

**P0-2 (one-bit flag) — RESOLVED.** The tape is now $(b^{(i)},u_i,e^{(i)})\in\{0,1\}^{3L_m}$ with $b^{(i)}\in\{0^{L_m},1^{L_m}\}$, $\rho_0=\delta_m/12$ (L515–529). Proximity radius $\rho_0\cdot3L_m=\frac{\delta_m}4L_m<\frac18L_m$ since $\delta_m<\frac12$. Dummy exclusion: $\mathrm{dist}(\tilde b,1^{L_m})<\frac14L_m+\frac18L_m=\frac38L_m<L_m$ forces $\tilde b=1^{L_m}$ because the circuit accepts only $0^{L_m}$ or $1^{L_m}$. This is applied in Part (1) (L561), inherited by Parts (2)–(3) (L586), and in Part (4) via the $L_m$ equality checks $\mathbf 1[b^{(1)}_t\ne b^{(1)}_1]$, each a sum of two 2-way marginals (L594–595, Markov at $L_m/4$ gives $8\alpha$). Payload recovery ($\frac38L_m<L_m$) and unique decoding ($\frac{\delta_m}4+\frac{\delta_m}4=\frac{\delta_m}2$) are correct. Constants: $K_1=4+\frac1{\Delta_{\rm PCP}}+8+\frac8{\delta_m}$, $C_2=6K_1+8$, $\alpha_0=\min(\frac1{4K_1},\frac1{25C_2})$ all re-derived; $C_2\alpha_0\le\frac1{25}<\frac3{64}$ and $W\ge1-2K_1\alpha\ge\frac12$ hold. The PCPP is now stated as a proof of knowledge (L509–511); see P2-N3 on the citation.

**P0-3 (intervals violate disagreement-net) — RESOLVED.** Disagreement nets are replaced by the uniform public $\tau$-bracketing property (L164–167), and the manuscript itself explains why intervals fail the old hypothesis (L162). The four constructions (L170–173) are correct: for intervals every bracket gap is a union of $\le2$ empty public gaps, so $\tau/2$ per gap gives width $\tau$; boxes use $2d$ slabs at $\tau/(2d)$ with $|\mathcal B_U|\le(n_{\rm pub}+2)^{2d}$; $d$-copy thresholds use per-copy width $\tau/d$. Adams–Nobel is invoked correctly for the known-$P_{\rm pub}$ statement and the open question is restated as distribution-free (L368). The citation's title is wrong (P2-N4).

**P0-4 (novelty claim) — RESOLVED.** The "no prior work" and "solved tightly/exact" language is gone. HKLM Cor. 6.23, BSR Thms 11–12, BBDSW, Liu et al. Prop. 4.3, the direct-sum paper, PILLAR, Bassily et al., Adams–Nobel and Stemmer–Tsfadia are all cited at the right places (§1, Theorem 3.2 preamble, §4.1, §5). The "What Is New" list (L48–52) matches what Round 1 could not find in prior work. Two citation-hygiene problems remain (P2-N4, P2-N6).

### P1 (8/9 resolved)

**P1-1 — RESOLVED.** Table header and Theorem 3.5 title say worst-case over classes; the disjoint-union counterexample is in Remark 3.6 and is correct. (The sentence claiming it "answers negatively the question noted in 2510.20200" should be checked against that paper's wording; see P2-N6.)

**P1-2 — RESOLVED.** Remark 3.6 now separates improper (Bayes rule, $n_{\rm priv}=0$) from proper learners. The proper lower bound (pairs $\{z_j,w_j\}$, $P_{\rm priv}(z_j)=\frac{1+4\alpha\sigma_j}{2d}$, density ratio $\le2$, $P_{\rm pub}$ instance-independent) is correct: a proper $h$ must pick one label per pair, the wrong choice costs $4\alpha/d$, and distinguishing the bias needs $\Omega(1/\alpha^2+1/(\alpha\varepsilon))$ visits per pair.

**P1-3 — RESOLVED.** $x_0$ is the root of a depth-$d_L$ shattered tree (so both children have $\mathrm{Ldim}\ge d_L-1$) and, separately, a point of a shattered set (both sides shatter $S\setminus\{x_0\}$). The subadditivity $\mathrm{Ldim}(A\cup B)\le\mathrm{Ldim}(A)+\mathrm{Ldim}(B)+1$ used for $d_L=\infty$ is a standard fact (run SOA$_A$ until $\mathrm{Ldim}(A)+1$ mistakes, then SOA$_B$). The same construction is applied to $x_1$ in the $\eta\ge4\alpha$ regime.

**P1-4 — PARTIALLY RESOLVED.** Confidence amplification (L229) is correct and $(\varepsilon,\delta)$-DP by parallel composition. The Sion minimax step (L321–323) is correct: for finite $N$ the DP mechanisms form a compact convex polytope and the payoff is bilinear. The $\delta$ source is now Dharangutte–Sanyal (verify the theorem number, P2-N6). The finite-$N$ caveat in 3.5(3) is now a remark. **But** the boosting sample-size claim is not proved as written: **P1-N1** below. Consequently the $2\alpha<\eta<4\alpha$ row and the finite-$N$ remark in 3.5(3), both of which depend on the $\gamma$-dependence of Lemma 3.4a, are not established.

**P1-5 — RESOLVED in form.** The table and Theorem 3.4(2) now split $2\alpha<\eta<4\alpha$ from $\eta\ge4\alpha$, and the $\eta\ge4\alpha$ bound is correct ($\gamma_0=\frac14$, $m_0=\lceil8\alpha n_{\rm priv}+8\ln(4/\beta)\rceil$). The displayed $\mathrm{poly}(\gamma)\log^*(d_L)$ term for the window inherits P1-N1.

**P1-6 — RESOLVED.** Agnostic upper bound: $\mathrm{err}(\ell^*)+\mathrm{err}(u^*)\le2\,\mathrm{OPT}+\eta+\tau$ gives margin $\frac38\Delta_2$ (L209–210). Agnostic lower bound (L350–357): $\gamma_{\rm ag}=\frac{2\Delta_2}{1-\eta}$, $\mathrm{OPT}=(1-\eta)(\frac12-\gamma_{\rm ag})$, excess accounting gives the same $\frac5{32}$; Pinsker: I get $\mathrm{KL}(\mathrm{Bern}(\frac12\pm\gamma))\le 9.7\gamma^2$ for $\gamma\le\frac13$, so the stated $\gamma\sqrt{8K}$ is valid. The private step says "exact same calculation"; conditioning on the coupling's Hamming distance $D_j$ requires the pointwise group-privacy bound averaged over the coupling, which yields $\ge0.348$ rather than $0.42$—still $>\frac{67}{256}$, so the conclusion stands. One sentence would make this precise.

**P1-7 — RESOLVED.** Stemmer–Tsfadia is cited at every place the old "$\log^*$ vs $d_L$ gap" appeared. See P2-N6 on the proper/improper qualifier.

**P1-8 — RESOLVED.** Open windows $[\frac43\alpha,C_{\rm PCP}\alpha)$ and the rate for $\eta\in(\alpha/2,\frac43\alpha)$ are flagged in the verdict and §4.1. Lemma 4.1(3) is correct: the TV decomposition $(1-\eta')P_0=\min(P_{\rm priv},P_{\rm pub})$, $|q(\mathrm{Unif})-q(Q)|\le\frac34$ for 2-way and $\le\frac12$ for 1-way marginals, Hoeffding at $\Delta_{\rm TV}/48$ for both halves, normalization error $\frac{\Delta/12}{47/48}<\Delta/8$, KL $\le\ln4$. Theorem 4.2(3) is consistent **provided** Lemma 4.1(3) is invoked at $\Delta'_{\rm TV}=\frac89\Delta_{\rm TV}$: at $\Delta_{\rm TV}$ the lemma gives $\alpha-\frac78\Delta$, which exceeds the required $\alpha_{\rm emp}-\frac78\Delta'=\alpha-\frac89\Delta$ (I checked: $0.15125>0.15111$ at the suite's parameters). The proof text says "rescaled by $\Delta'$" so this is a presentation nit (P2-N7).

**P1-9 — LARGELY RESOLVED.** `verify.py` now runs the real exponential mechanism and Laplace noise in Tests 6 and 7, Test 4's concrete assertions execute (`executed_checks == 2`), Lemma 4.4(1) is exercised, and negative controls exist for P0-1, P0-2, P0-3, P1-3, P2-6. Residual mis-descriptions remain (P2-N8).

### P2 (11/11 resolved)

1. Equality checks cost $2\alpha$: L78, L554–557, L594; $K_1,C_2,\alpha_0$ updated. ✓
2. $C_{\rm PCP}=11+1/\Delta_{\rm PCP}$ stated and proved consistently; $B_{\rm priv}$ defined via extracted $\tilde m^{(1)}$. ✓ ($\eta-(\frac{19}2+\frac1{\Delta})\alpha\ge\frac32\alpha$.)
3. Distinct public identifiers and $\alpha\ge1/\mathrm{poly}(d)$ for worst-case $D_{\rm pub}$ (L538, L583). ✓
4. Population vs empirical accuracy stated; padding argument deleted (L535, L545). ✓
5. $K_0=\ln(96(1+\kappa)/\alpha)$ matches Lemma 4.1(2) (L395, L410, L429). ✓ (see P2-N7 for the $\alpha'$ instance)
6. $B=48(1+\kappa)/\alpha$, $t=\alpha/48$, $B\cdot\frac\alpha{48}=1+\kappa$, $\frac{\alpha/12}{47/48}=\frac4{47}\alpha<\frac\alpha8$. ✓
7. $\alpha'=\frac89\alpha$ gives $\alpha'+\alpha'/8=\alpha$ exactly. ✓
8. $\tau\in[k^{-1/2+\gamma},\frac3{64})$, $\frac23\tau$-net, $\frac53\tau<2\tau$, $2\tau<\frac3{32}$, $|\mathcal N|<(12/\tau)^n$ (needs $\tau<0.71$). ✓
9. $\Theta_\gamma$ throughout. ✓
10. ABM credited for agnostic UB and $\Omega(1/\alpha)$ LB; $\Omega(d/\alpha)$ credited to 2510.20200. ✓
11. Add/remove $\to$ replacement conversion $(2\varepsilon,(1+e^\varepsilon)\delta)$ is correct. ✓

---

## 2. New findings

### P1-N1. Lemma 3.4a's sample-size bound does not follow from its proof (filtering overhead compounds)

L238 states $M_{\rm tot}=O(3^L\cdot B_3\cdot m')$, i.e. one filtering factor $B_3=O(\gamma^{-1}\log M_{\rm tot})$ for the whole tree. But a leaf at depth $L$ receives its samples through $L$ nested filters: each sample of a depth-$\ell$ node's distribution is manufactured from a slot of $B_2$ or $B_3$ samples of its parent's distribution, which are themselves filtered from the grandparent, and so on. With the manuscript's own slot sizes the raw-sample count is
$$M_{\rm tot}\;\ge\;m'\cdot\prod_{\ell<L}\Theta\!\Big(\frac{\log M_{\rm tot}}{x_\ell}\Big),\qquad x_\ell=\min\{\tfrac14,(\tfrac{11}8)^\ell\tfrac\gamma2\},$$
even after crediting the per-level disagreement probability $\approx x_\ell$ rather than $\gamma$. Since $L=\Theta(\log(1/\gamma))$, this is $(1/\gamma)^{\Theta(\log(1/\gamma))}$, quasi-polynomial, not $\gamma^{-C_{\rm b}}$ with $C_{\rm b}\le5$. Numerically (level-aware product, $\log M_{\rm tot}$ factors dropped): the exponent of $1/\gamma$ is $14.3$ at $\gamma=10^{-2}$, $17.5$ at $10^{-3}$, $20.9$ at $10^{-4}$, and keeps growing. The manuscript's formula gives $1.3\times10^{11}$ at $\gamma=0.01$; the compounded count is $\ge1.6\times10^{52}$.

I am not claiming that a $\mathrm{poly}(1/\gamma)$ private boosting-by-filtering lemma is false; I am claiming the text does not prove one. Schapire's original analysis and Freund's boost-by-majority-by-filtering are the natural sources, and either would need to be checked against the disjoint-slot privacy argument (which is specific to this manuscript).

*Consequences.* (i) The displayed bound $\Omega(\gamma^{C_{\rm b}}\log^*(d_L)/(\eta\varepsilon\log(1/\gamma)))$ for $2\alpha<\eta<4\alpha$ (Theorem 3.4(2), table row L95) is unproved. (ii) The finite-$N$ remark after Theorem 3.5(3) (L295) is unproved as stated. (iii) At constant $\gamma$ ($\eta\ge4\alpha$; Theorem 3.5(1),(2); Claim A for $N=\infty$) $L=O(1)$ and the overhead is $(\log M_{\rm tot})^{O(1)}$, so every such use is correct up to polylog factors; the manuscript's "$M_{\rm tot}=O(m+1/\varepsilon)$" should read $\tilde O$. (iv) Every impossibility statement for $d_L=\infty$ needs only finite $M_{\rm tot}$ and is unaffected. The $\gamma d/(\eta\min(1,\varepsilon))$ VC term in the window does not go through Lemma 3.4a and stands.

*Fix.* Either (a) supply the compounding analysis and the resulting $C_{\rm b}$, or cite a specific theorem with $\mathrm{poly}(1/\gamma)$ sample complexity and prove it composes with the disjoint-slot construction; or (b) weaken Lemma 3.4a to "finite $M_{\rm tot}=m\cdot f(\gamma,\log M_{\rm tot})$ with $f$ explicit", replace the window entry by "impossible if $d_L=\infty$; $\Omega(\gamma d/(\eta\min(1,\varepsilon)))$ if $d_L<\infty$", and drop the $\mathrm{poly}(\Delta_2/\eta)$ finite-$N$ remark. Option (b) costs nothing of substance.

### P2-N2. Lemma 3.4a: "aborting if none" breaks the one-record argument

If a slot contains no sample with the required predicate, the text aborts. An abort is a different output distribution, and a single changed raw sample can flip a slot between abort and non-abort, so the mechanism is not $(\varepsilon,\delta)$-DP as described. Standard fix: on an empty slot feed a fixed default example to the child (so the child's input always has the right size and differs in at most one position), and charge the slot-empty probability to the utility union bound, which L238 already does.

### P2-N3. The PCPP-of-knowledge primitive is still a composite citation

L509–511 assert a single statement (completeness; proximity-soundness **with polynomial-time extraction** of $(x',w')$, $\mathrm{dist}_H(x,x')<\rho_0L_{\rm in}$, $C(x';w')=1$) and attribute it jointly to BGHSV SICOMP 2006 Thm 3.3, Dinur 2007, and Ullman–Vadhan §3. None of these is that statement; Round 1 asked for one precise theorem or a lemma. Write a lemma deriving the assertion from one source (a decodable PCPP, or UV's decodable PCP), or avoid proximity entirely: with UV's PCP of knowledge the tape bits $(b,u,e)$ are themselves formula variables, so decoding a $(1-\gamma_0)$-satisfying row returns a witness for the **actual** tape, and no proximity, repetition, or triangle inequality is needed. Either route is fine; the present text is an assertion.

### P2-N4. Adams–Nobel is cited under the wrong title

`arXiv:1010.4515` (Bernoulli 18(4), 2012) is **"Uniform approximation of Vapnik–Chervonenkis classes"**, confirmed against the arXiv listing. "Uniform convergence of Vapnik–Chervonenkis classes under ergodic sampling" is their Ann. Probab. 38 (2010) paper. Since this citation now carries the headline "every separable VC class" statement (L5, L39, L174, L368), fix it everywhere and quote the corollary (finite bracketing numbers for separable VC classes under every $P$) with its separability definition.

### P2-N5. Theorem 3.5(3) private step needs $\delta\lesssim\varepsilon$

L347 uses $k_0e^{1/4}\delta\le0.02$ with $k_0=\lfloor1/(4\varepsilon)\rfloor$, i.e. $\delta\le0.062\,\varepsilon$. Part (3)'s hypothesis $\delta\le c_0\,\mathrm{poly}(\Delta_2/\eta)/n_{\rm priv}$ does not imply this when $\varepsilon\ll1/n_{\rm priv}$. Parts (1)–(2) already include $\min(\cdot,\varepsilon)$; add it to Part (3) (and to the agnostic step L356).

### P2-N6. Citation precision on three recent papers

- `arXiv:2510.20200` is titled "Approximate Replicability in Learning"; the manuscript gives authors but no title, and the searchable text attributes the $\Omega(d/\alpha)$ public-sample bound to thresholds via a data-reduction lemma plus Alon–Bassily–Moran's $\Omega(1/\alpha)$. Add the title, verify the author list and "Thm 1.11", and verify that the "question" answered in Remark 3.6 is actually posed there.
- `arXiv:2611.39890` (Stemmer–Tsfadia) exists; the available text states the $\Omega(m\log m)$ bound for **properly** learning the VC-2 class $H_L$. Check whether the theorem is proper-only; if so, "Moran–Yan is tight up to logs in the worst case" (L5, L31, L255, L617) must carry that qualifier.
- `arXiv:2610.41980` is "New Lower Bounds for Private PAC Learning"; I could not confirm a "Theorem 4" with $\delta\le c/m$, $\varepsilon\in(0,1]$. Since the entire $\delta=o(1/n_{\rm priv})$ hypothesis of Part 1 rests on it, pin the theorem number and the exact $\delta$ condition, and add the title.

### P2-N7. Rescaled parameters in Theorem 4.2

State explicitly that in (2) Algorithm 2's $K_0$ and Lemma 4.1(1)–(2) are evaluated at $\alpha'$ (at $\alpha$ the KL budget $\ln(96(1+\kappa)/\alpha)$ is below Lemma 4.1(2)'s $\ln(108(1+\kappa)/\alpha)$ at $\alpha'$, the same slip as Round-1 P2-5), and in (3) that Lemma 4.1(3) is invoked at $\Delta'_{\rm TV}$ (see P1-8 above). `verify.py` already does both.

### P2-N8. `verify.py` / §6 residual mis-descriptions

- §6 item 7 says the two-stage learner is run on "$d$-copy thresholds (verifying scaling…)". Test 7c (L825–850) draws no public data, builds no class, and samples no shifted instance: it draws $K=500$ synthetic Binomial scores (true bracket $0$, distractors $p=0.02$) and two Bernoulli counts, then asserts $10{,}000<0.15\cdot76{,}000$, an inequality between numbers chosen by the test author. It is a correct simulation of the abstract mechanism, not an end-to-end test; describe it as such (the intervals test 7b **is** end-to-end and is good).
- Test 6c runs at $T=499{,}066$, $\varepsilon_0=7.2\times10^{-5}$, $n_{\rm priv}\approx5.6\times10^8$, Laplace scale $2.5\times10^{-5}$ against a margin $1.1\times10^{-3}$. The mechanism is real but the noise is negligible by construction; say so, or add a run at moderate $n_{\rm priv}$ that shows the halting/population guarantee under visible noise.
- The P1-1 "check" (L893–896) asserts $(d-1)\ln2<d$; Test 8's "negative control" asserts $1/513<0.01$. Both are tautologies; label them as sanity arithmetic.
- Nothing tests the Lemma 3.4a sample accounting (P1-N1), which is the one new quantitative claim that is wrong.

---

## 3. Adversarial checks that passed (what I tried to break)

**Theorem 4.5.** (a) Each of the four per-block events is a Markov bound on a quantity whose $D_{\rm priv}$ value is deterministic; no adversarial $\widehat D$ can put more than $4\alpha$ mass on flags with $\ge L_m/4$ zeros without violating a 1-way marginal. (b) $A_r$ disjointness requires distinct public identifiers: i.i.d. gives this w.p. $1-\mathrm{negl}$, worst-case now assumes it. (c) The dummy row's header $0^{L_m}=E(0^\lambda)$ is a codeword; this is harmless because mass on $G_{i,j}$ carries a verified signature on $(\tilde m,i,\tilde v_i)$ and $0^\lambda$ is never queried. (d) In Part (4), $y^*\in E_{\rm ext}\setminus B_{\rm priv}$ with $\tilde m=0^\lambda$ would itself be a fresh forgery. (e) $B_{\rm priv}$ uses $\delta=o(\alpha/n_{\rm priv})$, consistent with the statement. (f) $|E_{\widehat D}[v_iv_j]|\le6\alpha$ under empirical accuracy since four marginals each move by $\alpha+\alpha/2$. (g) The $\chi^2$ dilution $\chi^2=(1-p)/p$ and density-ratio dilution are exact. (h) Lemma 4.4(1) is applied at $\tau=C_2\alpha<3/64$ and $k\ge d^{1-\gamma}$; the application is consistent.

**Theorem 3.3.** Checked that the covering property holds for closed, open and half-open intervals (the bracket is chosen by $c\cap U$), that atoms in $P_{\rm pub}$ are handled by deduplication, and that boxes with an empty coordinate projection fall into a single slab.

**Theorem 3.5.** Admissibility of both TV constructions ($\eta+4\Delta_2=8\alpha-3\eta<\frac12$; $\mathrm{TV}=\eta$ exactly), the Claim A contrapositive ($p_{\rm succ}\ge\frac1{16}-\frac1{32}$), $\frac78\cdot\frac7{12}-\frac14-\frac18=\frac{13}{96}>\frac18$, and the Markov constants in Parts (1)–(2).

**Lemma 4.1 / Theorem 4.2.** $9\Delta^2/256$ per-step KL drop; $T$; advanced-composition total $\le\varepsilon/(2\sqrt2)+\varepsilon^2/(16\ln(2/\delta))<\varepsilon$; the three error chains.

**Lemma 3.4a (what is right).** $g(\tfrac12-x)=\tfrac12-x(\tfrac32-2x^2)\le\tfrac12-\tfrac{11}8x$ on $(0,\tfrac14]$; $g^{(3)}(\tfrac14)=0.0124<\tfrac1{16}$; $3^L=O(\gamma^{-3.45})$; the amplification block; parallel composition on disjoint blocks; the Schapire error identity.

---

## 4. `verify.py`

Runs in 0.9 s, exit 0, 8/8 suites. Tests 6a–6b (PMW$^{\rm Pub}$ under $M=5$ and heavy-tailed $\chi^2$, with the exact-$w^*$ KL-drop check), 7a (Algorithm 1), 7b (intervals, end-to-end two-stage learner), 7d (exhaustive VC of the majority class) are genuine. Tests 1–5 and 8 are arithmetic/algebraic and correct. The Round-1 complaints about Items 4, 6, 7 are fixed; the residual overclaims are listed in P2-N8.

---

## 5. Prioritized fix list

| # | Action | Effort |
|---|---|---|
| **P1-N1** | Fix or weaken Lemma 3.4a's sample bound; correct Theorem 3.4(2) window row, Theorem 3.5(3) finite-$N$ remark, and "$O(m+1/\varepsilon)$" $\to\tilde O$ | Small–moderate |
| P2-N2 | Default sample on empty slot | Trivial |
| P2-N3 | One precise PCPP/PCP-of-knowledge lemma (or drop proximity) | Small |
| P2-N4 | Adams–Nobel title | Trivial |
| P2-N5 | $\delta\lesssim\varepsilon$ in Theorem 3.5(3) | Trivial |
| P2-N6 | Titles/theorem numbers/qualifiers for 2510.20200, 2611.39890, 2610.41980 | Small |
| P2-N7 | $\alpha'$/$\Delta'$ bookkeeping in Theorem 4.2 | Trivial |
| P2-N8 | §6 wording; optional noisy PMW run | Small |

**Path to acceptance.** With P1-N1 handled by option (b) and the P2 items applied, I would support acceptance. The $\eta=2\alpha$ transition, the public-bracketing learner, the $B_0$ + shattered-set lower bound, the $M$ and $\chi^2$ public-sample lower bounds, and the repetition-encoded cryptographic threshold are, as far as I can determine, correct and new.
