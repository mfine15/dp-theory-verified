# Referee report: Open Problem #19 (node-DP clique counting and cut/spectral release)

## Verdict: MAJOR REVISION

The "PROVED (Full)" label should be withdrawn. Most of the mathematics is right, and I found no privacy bug in any mechanism. Three problems block acceptance:

1. **The headline of Theorem 1.3 is not new.** The `log n -> log log n` improvement for selecting the truncation threshold of exactly this LP family was published by Raskhodnikova-Smith (2015/16), who name triangle counting. The TODS 2024 sequel to R2T also claims a double-log ratio and says it is optimal. Two lines of known tools give a *stronger* bound than Theorem 1.3(2), with no factor `k` (Section 3).
2. **Theorem 1.3(3), the lower bound, is false as stated.** It has counterexamples at both ends of the `eps` range. It is correct in the standard regime after the hypotheses are fixed.
3. **Theorem 1.1's upper bound on `R_AD` is not proved.** The argument controls the error at `G` only, while `R_AD` also requires accuracy at an arbitrary `G'`. The statement is true, and a short repair is given below. The `O(n^{k-1})` runtime claim is wrong.

There are also smaller false constants, and the "tight" claims for high `eps` compare bounds from different privacy models.

## 1. Soundness table

| Claim | Status | Comment |
|---|---|---|
| 1.1 sensitivity formulas, add/remove and substitution | **Holds** | Adding a node creates at most `f_{k-1}(G)` cliques, attained by a full join. Substitution smoothness follows from `f_i(G) <= f_i(G') + f_{i-1}(G')` plus Pascal's rule; this line should be added. |
| 1.1 pure `eps`-node-DP of Cauchy(3) noise | **Holds** | Exponent `4*beta + 3*alpha = eps`. The scale is positive even on the empty graph because `f_0 = 1`. |
| 1.1 error at `G` is `O_k(sum_j f_{k-j}(G)/eps^j)`, no degree cap | **Holds** | |
| 1.1 lower bound | **Holds** | Both adjacency models checked, including the random-`W` argument. |
| 1.1 `R_AD` upper bound | **Gap, repairable** | See B1. |
| 1.1 runtime `O(n^{k-1})` | **False / unsupported** | See B2. |
| Lemma 1.2(1)-(3) | **Holds** | Includes the sensitivity bounds 2 and 3 for `h_j`. |
| 1.3(1) privacy | **Holds** | |
| 1.3(2) accuracy | **Holds** | All constants checked. Small failure-probability slip when `n` is private (B7). |
| 1.3(3) lower bound | **False as stated** | See B3. Holds for constant `eps` and large `n`. |
| 1.3(4) degree/arboricity sandwich | **Holds** | Standard. |
| 2.1(1)-(2) cut lower bounds | **Holds** under substitution | Add/remove needs a correction (B4). Only `s <= n/12` is proved. |
| 2.1(3) spectral lower bound for `eps <= ln(n/160)` | **Holds** under substitution, `n >= 240` | With `s = 20`: `eta + e^-5 <= 0.0317 < 1/24`, so `beta_spec >= (1-alpha)D/48`. |
| 2.1(4) constant-graph upper bound | Cuts **hold**; spectral constant **false** | See B5. The `Theta` survives. |
| 2.2(1) Gaussian + cone projection | **Holds** (sketch) | Private only on the promise class `G_{n,D}`. |
| 2.2(2) Hadamard-Talagrand lower bound, pure DP | **Holds** (sketch) | Wrong theorem cited for the lower tail (B7). |
| 2.2(3) Frieze-Kannan net | **Holds** (sketch) | |
| "Tight" claims at high `eps` | **Not established** | See B6. |

### The check flagged as critical: sensitivity of `h_j`

It is correct. `Q_k(., tau)` is the packing LP with a cap of `tau` per node. For `G = G_0 + v`,
`Q(G,2tau) - Q(G_0,2tau)` lies in `[0, 2tau]` and `Q(G,tau) - Q(G_0,tau)` lies in `[0, tau]`. So `Q(.,2tau) - Q(.,tau)` moves by an amount in `[-tau, 2tau]`, and never by more than `2tau`. Dividing by `tau` gives `[-1, 2]`. For substitution, the two graphs share `G_0`, so the difference is at most 3. A separate randomized search (1,500 base graphs, `k = 3`) reached at most 1.67 in both models.

## 2. Bugs, counterexamples and missing hypotheses

**B1. `R_AD` upper bound (Theorem 1.1, Step 2).** `R_AD` takes a supremum over all `G'`, with error measured at both `G` and `G'`. Step 2 bounds only the error at `G`. The smooth-sensitivity mechanism cannot certify the bound: for `G` empty and `G' = K_n`, its error at `G'` is at least `(6/eps) * C(n,k-1)`, far above the claimed value at `G`.
*Repair.* Let `d = d(G,G')`. On input `H`, output `f(G')` with probability `sigma(eps*(min(d(G,H),d) - d/2))`, and `f(G)` otherwise, where `sigma` is the logistic function. The logit is `eps`-Lipschitz, so this is `eps`-DP on all graphs. The error at both points is
`|f(G)-f(G')| / (1+e^{eps d/2}) <= sum_j C(d,j) e^{-eps d/2} f_{k-j}(G) <= sum_j (2/eps)^j f_{k-j}(G)`.
The text should also say that the single mechanism matches `R_AD(G)` *at each `G`*, not that it attains `R_AD`.

**B2. Runtime.** The mechanism must evaluate `f_k(G)` itself, not only `f_0,...,f_{k-1}`. For `k = 2` the claim is `O(n)` time to count edges, which is impossible because the input must be read. For `k = 3` it would mean `O(n^2)` triangle counting, which is not known. State `O(n^k)`, or the fast-matrix-multiplication bound.

**B3. Lower bound, Theorem 1.3(3).** The stated hypotheses are `delta <= 1/(16 (log_4 n)^2)` and `eps >= 4 lnlog n / n`, with no upper limit on `eps`.
- *Counterexample, small `eps`.* Take `delta = 1/(16 (log_4 n)^2)` and `eps = n^{-1/2}`. Run the authors' own SVT-R2T with privacy parameter `eps' = delta/2`. It is pure `eps'`-DP, hence `(0, e^{eps'}-1)`-DP, hence `(eps, delta)`-DP. By Theorem 1.3(2) it is `(O(k), O(lnlog n / delta))`-down-competitive, so `C*t = O(k log^2 n * lnlog n)`. The theorem claims `C*t = Omega(sqrt(n) * lnlog n / k)`. These contradict each other for large `n`.
- *Location of the error.* The proof asserts `s*e^{eps s} <= M^2`. Since `s` is about `ln(M/4)/eps`, this fails once `eps` is below roughly `ln M / M`.
- *Counterexample, large `eps`.* For `eps >= k ln n`, randomized response over the at most `n^k` possible values returns `f_k(G)` exactly with probability at least 1/2. Then `C = 0`, yet the theorem claims a positive bound. The construction needs `s >= k`, that is `eps <= ln(M/4)/k`.
- *Range of `M`.* At `eps = 4 lnlog n / n`, `s = Theta(n)`, so `M = Theta(log(n/s))` is `O(1)`, not `Theta(log n)`. The definitions of `s` and `M` are also circular.
- *Repair.* Assume `n^{-1+c} <= eps <= c' lnlog n / k` and `delta <= c'' eps / (log n * lnlog n)`. With these the packing proof is correct. For smaller `eps`, use disjoint copies of `K_q` on `s` vertices with geometric `q`, which keeps `Theta(log s)` scales.

**B4. Adjacency model in Theorem 2.1.** The proof says flipping `z_u` is one step under both models. Under the paper's own add/remove definition, `u` is present in both graphs, so the distance is 2 (delete `u`, then reinsert it). Replace `(eps, delta)` by `(2eps, (1+e^eps)delta)`. The add/remove spectral threshold proved this way is about `(1/2) ln n`, not `ln(n/160)`. The asymptotic `Theta(ln n)` survives. In addition, add/remove is not well defined on a fixed vertex set `[n]`, so the model needs to be specified.

**B5. Spectral constant in Theorem 2.1(4).** The claim `beta_spec <= (1-alpha)D` fails for both proposed graphs. Take `G` to be disjoint copies of `K_{D,D}`, where `lambda_max(L_G) = 2D`. I computed the required `beta_spec / ((1-alpha)D)`:

| `(n, D)` | claimed `p_0 = (1-alpha)D/(2(n-1))` | empty graph | `p_0 = (1-alpha)D/n` |
|---|---|---|---|
| (24, 12) | 1.478 | 2.0 | 1.0 |
| (40, 5) | 1.487 | 2.0 | 1.0 |
| (100, 50) | 1.495 | 2.0 | 1.0 |

*Repair.* Use `p_0 = (1-alpha)D/n`, which gives exactly `(1-alpha)D` and keeps `beta(s) <= (1-alpha)sD`.

**B6. Overclaimed tightness.**
- At high `eps` the upper bound `n^2/sqrt(eps)` is for `(eps, delta)`-DP and the matching lower bound is for pure DP. Neither model has matching bounds. Pure DP has `eps^{-1/3}` against `eps^{-1/2}`. For approximate DP the only lower bound proved is Theorem 2.1's, which decays like `e^{-eps}`. Section 5 does not list this approximate-DP gap.
- "Tight" in row (2a) covers `s <= n/2`, but the lower bound is proved only for `s <= n/12`. For `s < 20` it needs `delta <= s/n`, not `delta <= 1/4`.
- `R_down(G)` is defined in Section 1 and never bounded. What is proved is uniform `(C,t)`-competitiveness with a worst-case lower bound. That is not a per-instance characterization, so "exact instance-optimal" is not justified for Part (1b).
- Row (2b) says `ln(n/40)`, while the theorem says `ln(n/160)`.

**B7. Minor.**
- With private `n`, the event `n_hat < n` adds failure probability `gamma/8`, which the budget omits.
- The lower tail for convex Lipschitz functions is Talagrand's convex-distance result (Boucheron-Lugosi-Massart, Chapter 7), not Theorem 6.10, which gives the upper tail.
- Theorem 2.1(1) is vacuous for small `n`: `e^{-n/72} <= 1/(4(1+e^eps))` needs `n` of at least about 150.
- On the cycle, `R_AD = Theta(n/eps^2 + 1/eps^3)`. This exceeds the error of always answering 0, so this benchmark says little on sparse graphs. The authors partly acknowledge this.

## 3. Theorem 1.3(2) follows, in stronger form, from known tools

Let `tau_i = 2^i` for `i = 0..L`, `K = L+1`, `q_i = -Q_k(G, tau_i)`, `r = (2/eps') ln(K/gamma)` and `t = 2r`. Run the generalized exponential mechanism (GEM) of Raskhodnikova-Smith with
`s_i = max_j [(q_i + t tau_i) - (q_j + t tau_j)] / (tau_i + tau_j)`.
Each `s_i` has sensitivity at most 1, and `min_i s_i = 0`. So with probability at least `1-gamma` the selected index satisfies `s_i <= r`. Rearranging, for every `j`,
`bias(tau_i) + r tau_i <= bias(tau_j) + 3r tau_j`, where `bias(tau) = f_k(G) - Q_k(G, tau)`.
Rounding an arbitrary `tau` up to a power of 2 and applying Lemma 1.2(3) gives
`bias(tau_i) + r tau_i <= Delta_frac(G, 6r) + 3r`.
The final Laplace noise is `O(r tau_i)`. With the authors' own down-shift and small-`f_k` case, the total error is
**`O(1) * Delta^-_k(G, O(log(k log n / gamma)/eps))` with an absolute constant**, against `6.5k + e/(e-1)` in the submission.

I checked the deterministic inequality on 80 random graphs and four values of `r`: 0 violations in 1,081 index checks.

So the useful new ingredient in Part (1b) is Lemma 1.2(3), the identity between the bias/threshold trade-off and fractional down-sensitivity. SVT on the slopes is a valid alternative to GEM, but a weaker one.

## 4. Novelty against the literature

"Read" means I checked the paper's text. "Abstract only" means I saw search excerpts and could not open the paper.

| Work | Overlap | Basis |
|---|---|---|
| Kasiviswanathan-Nissim-Raskhodnikova-Smith 2013 | Source of the LP extensions for subgraph counts. `Q_k` and Lemma 1.2(1) are in this line. | Via R2T and RS16 |
| **Raskhodnikova-Smith, arXiv 1504.07912 / FOCS 2016** | **Anticipates the headline of 1.3.** Theorem 1.4 is GEM. The introduction applies it to selecting the parameter of earlier LP extensions, cites the number of triangles as an example, and states an overhead of "at most O(log log n)" against `O(log n)` for Chen-Zhou. | Read |
| Kalemaj-Raskhodnikova-Smith-Tsourakakis, PODS 2023 | Theorem 3.5 packages GEM for any monotone family of Lipschitz underestimates; `Q_k` is one. Theorem A.2 gives error of about `(DS_f + 1)/eps` times a log-log factor for every monotone `f` under node-DP. | Read |
| Dong-Fang-Yi-Tao-Machanavajjhala, SIGMOD 2022 (R2T) | Baseline used in the submission. | Read |
| **Same authors, TODS 49(4), 2024** | **Newer than the baseline cited.** OPT² is reported to reach error `O(loglog(DS) * DS)` with no bound on global sensitivity, and the double-log ratio is described as known to be optimal. Clique counting is a special case of the queries covered. | Abstract only |
| Fang-Dong-Yi, CCS 2022 (Shifted Inverse) | Down-neighborhood optimality for every monotone function, with radius `O(log D / eps)`. | Read |
| Linder-Raskhodnikova-Smith-Steiner, arXiv 2503.19268 | Locality upper and lower bounds for general functions; should be discussed next to 1.3(3). | Skimmed |
| Dong-Yi, PODS 2022 (conjunctive queries) | Neighborhood optimality through smooth sensitivity; discusses node-DP and shows constant-radius optimality is impossible there. Closest relative of Theorem 1.1. | Read in part |
| Eliáš-Kapralov-Kulkarni-Lee 2020; arXiv 2611.19538; arXiv 2607.18846 | Cut and spectral release under *edge*-DP. No overlap with the node-DP bounds. | First: abstract only. Others: searched for node-DP terms |
| Borgs-Chayes-Smith(-Zadik) 2015, 2018; Chen et al. 2024 | Node-private graphon and block-model estimation. Different, unlabeled benchmark. | Abstract only |
| arXiv 2611.33672 (Nov 2026) | Node-stable projections. No cut or spectral bounds found. | Searched |

I did not find prior work by Blocki et al. or Day-Li-Lyu that states these results, but I did not read those papers.

**Assessment by part**
- **Theorem 1.1:** I found no prior statement of this closed form. The tools are standard. A modest but clean contribution after B1 and B2.
- **Theorem 1.3(2):** not new in its main claim, and weaker than what known tools give.
- **Theorem 1.3(3):** the log-log lower bound is reported as known for the optimality ratio. The `(C,t)` trade-off for cliques may be new in form; a comparison is needed.
- **Theorem 2.1:** appears new. The selector argument is short and neat, and the validity up to `eps ~ ln n` is its most interesting feature. It is a negative result.
- **Theorem 2.2:** appears new as a combination of standard tools, but not tight in either privacy model.

## 5. `verify.py`

- It needs `numpy` and `scipy`; the system Python lacks them. In a clean environment all assertions pass (exit code 0, about 41 s).
- It supports the sensitivity, duality and cut-identity claims on small graphs. It does not test the points that fail here: the `R_AD` supremum over `G'`, any part of Theorem 1.3(3), the runtime, the spectral constant in 2.1(4), or the add/remove distance in Section 4. The smoothness test covers vertex deletion only, not substitution, although the write-up says both.
- **Selective reporting.** The script prints four large-scale rows. `SOLUTION.md` reports the three favorable ones and omits `n = 1200`, where SVT-R2T is worse than R2T (3605.2 against 1613.6, "0.4x better").
- In the small-graph benchmark, both methods have error essentially equal to the true count, so it shows nothing about utility.
- The comparison uses "naive" R2T only. GEM and OPT² are the relevant baselines.

## 6. Required changes

1. Reposition Part (1b) around Lemma 1.2(3). Credit RS16, the PODS 2023 paper and TODS 2024, and replace SVT-R2T by GEM or justify keeping it.
2. Correct the hypotheses of Theorem 1.3(3) as in B3.
3. Add the two-point argument for `R_AD` and fix the runtime (B1, B2).
4. Fix the add/remove distance, the spectral constant and the `ln(n/40)` mismatch (B4-B6).
5. Remove "PROVED (Full)", "exact", and the cross-model "tight" claims. List the approximate-DP high-`eps` gap.
6. Report all benchmark rows and add GEM as a baseline.
