# HG-09 revision notes

The references below follow §4 of [the referee report](./REFEREE_NEON.md) and use the original line numbers in [the solution](./SOLUTION.md). The theorem statements and privacy constants are unchanged.

1. **Scale budget (196).** Step 4 now uses $x\ge W+6$ and $H\ge L$ to bound $e^{-H}\le e^{-W-6}e^{x+\varepsilon-L}$. The displayed calculation includes both the multiplicative and additive contributions to $|\Delta Z_1|$ and proves the coefficient $.009$.
2. **Initial scale (127).** Defined $s_0=s_b|_{b=0}=s_*+Pdr(1+F)$ before introducing the broad density.
3. **Sampling (238–240).** Defined the disjoint proposals, branch probabilities $Q_m/Q$, conditional densities $q_m/Q_m$ and weight $\widehat Z=Qp_m/q_m$. The expectation identity covers every measurable output set. The uniform inside-ball draw now specifies the independent radius $R=U^{1/d}$ and direction, followed by the uniform height.
4. **Decoder (253–263).** Proved $A_1\le1$ and noted $\log(K/A_d)\ge0$. Included $4/\sqrt r$ in the definition of $G_A$ and distinguished the effect of the $A^{-1}$ cap alone from the two cases for $r$.
5. **Remaining clarifications and checks.**
   - At the exact-release activation crossing (232), $x'\ge x-\varepsilon>1$ permits $c_{D'}$ as a reference center even when $f'=0$.
   - Theorem 1 now explains how retaining $\lfloor 2H/\varepsilon\rfloor$ users gives $O(e^{-H})$ consensus error for $2H<T<2H+31$. The exact threshold remains open.
   - Expanded [the verifier](./verify.py) to check center sensitivity in dimensions 2, 3 and 5, the disjoint sampler's accepted mass on each half-line and residual weights, and both privacy directions by continuous one-dimensional quadrature across activation, decay and atom extinction. These finite numerical checks supplement the proof.

Ran `python3 -B verify.py` synchronously from this directory. All checks passed with exit status 0.
