# Referee Report — Open Problem #1 (Poly-time DP release of 3-way marginals, ℓ∞ error, n = o(d))

**Referee:** Fable (acting as STOC/FOCS/SODA referee)
**Files reviewed:** `SOLUTION.md`, `verify.py` (run: `uv run --with numpy --with scipy python3 verify.py` — all 4 suites pass, 2.5 s; plain `python3` fails only because numpy is not installed system-wide).
**Independent code:** I wrote my own stress test of the Part B/C certificate (asymmetric `a×b×c` blocks incl. `1×√d×d`, `√d×√d×d`, `√d×d×d`, `d^{1/4}×d^{3/4}×d`, `√d`-cube, `d^{3/4}`-cube + random background, 2d random "books" `{a}×{b,b'}×[d]`, union of two slices, √d Latin-square layers (m = d^{5/2}, all pair-degrees ≤ √d), complete). For d ∈ {16, 24, 32}: every degree-bucket inequality (1) and Markov inequality (3) held; `cert/(√m·d^{3/4}) ∈ [1.00, 2.16]` with **no growth in d**.

---

## Verdict: **MINOR REVISION**

The two main theorems (Theorem 1: weighted degree-4 SoS Gaussian width `O(d^{3/4} log³ d)` for *arbitrary* `W`; Theorem 2: poly-time `(ε,δ)`-DP ℓ∞ release with `n = Õ(d^{3/4} log(1/δ)/(εα²))`) are, after a line-by-line audit, **correct**. They answer Vadhan's Open Problem 7.9 (*"Is there a polynomial-time differentially private algorithm for estimating all 3-way marginals with vanishing error α = o(1) on a dataset with n = o(d) rows?"*, The Complexity of Differential Privacy, §7.3) in the affirmative. Theorem 3 is a sketch whose steps I checked and believe, but it must be written out. The remaining issues are constant/log bookkeeping, two harmless-but-wrong intermediate numbers, and a missing (important!) statement of what Lemma 1 implies for semi-random CSP refutation.

---

## Theorem-by-theorem soundness table

| Statement | Status | Notes |
|---|---|---|
| Thm 1, Step 1: degree-1 and degree-2 parts | **holds** | `|Y_a| ≤ 1`, Grothendieck + union bound over `2^{2d}` signs; `O(√d)`. |
| Thm 1, Step 1: tripartite decoupling (factor 9/2) | **holds** | `Pr[one per part] = 2/9`; sup moved inside `E_S` is Jensen-direction-correct. |
| Thm 1, Step 1: dyadic weight bucketing + tail `W ≤ d^{-5}` | **holds** | Tail: `Σ√W_e ≤ d³·d^{-5/2} = √d`. `R = ⌈5 log₂ d⌉` buckets, `Σ_r √w_r ≤ √R`. |
| Thm 1, Step 1: integral Gaussian→Rademacher reduction | **holds for arbitrary W** | `sgn(G̃_e) ⊥ |G̃_e|`; `E_{r,t}` depends only on magnitudes, so Lemma 1 (a statement for *every* hypergraph) applies conditionally; `E√|E_{r,t}| ≤ √(m_r Pr[|g|≥t])`; `C_g = ∫₀^∞ √Pr[|g|≥t] dt = 1.3038` (verified by quadrature). No assumption on the shape of `W` is used anywhere — skewed/planted `W` is handled because Lemma 1 is worst-case over hypergraphs. |
| Lemma 1, trivial case `m ≤ d^{3/2}` | **holds** | `m ≤ √m·d^{3/4}`. |
| Lemma 1, Part A: heavy-pair peeling (`|P_12| < d^{3/2}`) via Grothendieck on `{y_a y_b}∪{y_c}` | **holds** | The `(|P_12|+|S_3|)`-dim principal submatrix of the degree-4 moment matrix is PSD with unit diagonal (`Ẽ[y_a²y_b²] = 1`), so `Y_{abc} = ⟨U_{ab},V_c⟩`; Grothendieck gives `K_G·max_{signs}`; union bound over `2^{d^{3/2}+d}` ⇒ `O(√(m d^{3/2})) = O(√m d^{3/4})`. **No `d^{1/4}` is lost** — the whole point is that there are only `d^{3/2}` heavy pairs. |
| Lemma 1, Part A: heavy-vertex peeling (`|V_r| < √d`) | **holds** | Per vertex `O(√(deg·d))`, Cauchy–Schwarz over `< √d` vertices ⇒ `O(√d·d^{1/4}·√m)`. |
| Lemma 1, Part B: degree bucketing, eq. (1) | **holds** | `m_j ≥ s_j 2^{j-1}` ⇒ `Σ_a deg(a)² ≤ s_j 4^j ≤ 4m_j²/s_j`. Numerically confirmed on all families. |
| Lemma 1, Part B: pseudo-Cauchy–Schwarz | **holds at degree 4** | `(Σ_a Ẽ[y_a p_a])² ≤ (Σ Ẽ y_a²)(Σ Ẽ p_a²)` with `deg p_a = 2`, so `p_a²` has degree 4 — exactly within `K_{SoS,4}`. |
| Lemma 1, Terms 1–3 | **hold** | `Q_1 = s_j m_j ≤ dm`. `Q_2`: `X_{ab}` independent (tripartite ⇒ disjoint sign sets), `‖X_{ab}‖ ≤ D+1`, `E X_{ab}²` diagonal with entries `Δ_{12}(a,b)−1`, so `σ² ≤ D·L = m²/d²` (uses the `V_3` peel); Bernstein ⇒ `E‖M^{(3)}‖ = O((m/d)√log d + D log d)`, `Q_2 = O(dm√log d)`. Term 3 symmetric (uses the `V_2` peel). |
| Lemma 1, Part C: diagonal matrix variance, `σ²_{p,q} ≤ max(2^p,2^q)Λ_0` | **holds** | With `c₁≠c₂`, `E[ξ_{ab₁c₁}ξ_{ab₂c₂}ξ_{ab₃c₁}ξ_{ab₄c₂}]` factors and vanishes unless `(b₁,b₂)=(b₃,b₄)` (the cross pairing `b₁=b₄,b₂=b₃` involves four distinct triples). Row/column buckets are determined by `E_j`, not by `ξ` — **no data-dependent selection**. |
| Lemma 1, Part C: Markov bucket sizes (3) | **holds** | `|R_p| ≤ (4m_j²/s_j)/(2^{p-1}Λ_0) = 8d²/2^p`; `|R_0| ≤ d²`. Confirmed numerically (max ratio ≈ 0.12). |
| Lemma 1, Part C: degree-4 SoS block bound (4) | **holds** | Block matrix `[[λ‖N‖I, −N],[−Nᵀ, λ⁻¹‖N‖I]] ⪰ 0` (Schur), so the quadratic form in the degree-2 monomials is a degree-4 SoS; mod `y_i²=1`, `‖y_{R_p}‖² = |R_p|`, `‖z_{C_q}‖² = |C_q|`; with `λ = √(|C_q|/|R_p|)` the two terms are each `½‖N‖√(|R_p||C_q|)`. |
| Lemma 1, Part C: truncated Matrix Bernstein | **holds** (constants off, see Bug 1–2) | `B^{(a)}_{R_p,C_q} = P_R (A^{(a)}⊗A^{(a)}) P_C` ⇒ `‖B^{(a)}‖ ≤ ‖A^{(a)}‖²`; `A^{(a)}` has row/col degree `≤ D` so `‖A^{(a)}‖ ≲ √(D log d)` whp. Truncated/centred summands stay independent, mean-zero, `‖·‖ ≤ 2R_0²`, variance `⪯ Σ E[BBᵀ]` (since `B̃B̃ᵀ = BBᵀ·1_event ⪯ BBᵀ`). **This truncation is the key new ingredient relative to AGK'21 (see Novelty).** |
| Lemma 1, Part C: "exact cancellation" | **holds** | `(8d²/2^{(p+q)/2})·max(2^{p/2},2^{q/2}) = 8d²·2^{−min(p,q)/2}`; double sum `O(log d)`; second term sums to `O(s_j d² D log³ d) = O(s_j m d^{1/2} log³ d) ≤ m d^{3/2} log³ d`. First term `O(√s_j d m_j log^{3/2} d) ≤ m d^{3/2} log^{3/2} d`. |
| Lemma 1 conclusion `O(√m d^{3/4} log^{5/2} d)`; Theorem 1 `O(d^{3/4} log³ d)` | **holds** | Jensen `E√Z ≤ √EZ`, `J = O(log d)` buckets, then `√R` from weight buckets. |
| Thm 2: ℓ₂-sensitivity of weighted release | **holds, and is exactly as clean as claimed** | Noise-normalised sensitivity `√(Σ_U Ŵ_U (2/n)²)/σ_0 = 2/(σ_0 n)` because `Σ_U Ŵ_U = 1` (in `{±1}` encoding; `1/n` in `{0,1}`). Equivalent to Gaussian mechanism on `f_U = √Ŵ_U μ_U` with ℓ₂-sensitivity `2/n`. |
| Thm 2: privacy of query sampling + advanced composition over `S·T` draws and `T` Gaussian releases | **holds** | Score sensitivity `8(t−1)/(αn)`; each draw is `8T/(αn)`-DP (pure); `√(2ST ln(2/δ))·8T/(αn) ≤ ε/4` under the stated `n` (this is where `d^{3/4} log^{9/2} d √log(1/δ)` comes from). Gaussian part gives the `d^{3/4} log^{7/2} d log(1/δ)` term. |
| Thm 2: accuracy — optimality inequality, two-sided sup, Borell–TIS | **holds** | `‖T̂−μ‖²_Ŵ ≤ 2σ_0(sup⟨Ḡ,Y⟩ + sup⟨−Ḡ,Y⟩) + α²/10⁴`, `Ḡ_U ~ N(0,Ŵ_U)` exactly; functional is 1-Lipschitz. The authors are right that sign symmetry must not be assumed (even-degree coordinates). |
| Thm 2: uniform generalisation `Ŵ^{(t)} → W^{(t)}` | **holds** | Symmetrisation, centred Ledoux–Talagrand contraction (`4/α`-Lipschitz, per-coordinate contractions allowed), Rademacher→Gaussian `√(π/2)`, and `(1/S)Σ_{i:U_i=U} g_i ~ N(0,Ŵ_U/S)` reduces to Theorem 1 at `Ŵ`; McDiarmid with bounded differences `1/S`. `S = Θ̃(d^{3/2}/α²)` is what the Gaussian width forces. Conditioning on rounds `< t` makes the `U_i` genuinely i.i.d. — no adaptivity leak. |
| Thm 2: boosting potential, `T = ⌈11 ln m_Q⌉` | **holds** | `ln(1+(e^{1/2}−1)/4) = 0.1503 < 1/4`; median ⇒ `s_{U*} ≥ T/2`; contradiction for `T > 10.03 ln m_Q`. Verified numerically. |
| Thm 2: runtime | **holds** | SDP dim `N = 1+d+C(d,2)`, `O(d⁴)` variables, `I_N` is strictly feasible (`I⊕J=∅ ⇔ I=J`), bounded entries ⇒ ellipsoid/IPM to additive `α²/10⁴` in `poly(d, log 1/α)`. |
| Thm 3 (odd `k = 2r+1`, degree `4r` SoS) | **sketch — plausible, must be completed** | I checked: heavy `(a,B)`/`(a,C)` pairs `< d^{r+1/2}` ⇒ Grothendieck `O(√m d^{k/4})` (monomials `y_a y_B` have degree `r+1 ≤ 2r` ✓); `√d` heavy `B`/`C` vertices ⇒ `O(√(d^{1/2} m d^r))` ✓; `Λ_0 = m_j²/(s_j d^{2r})`, both Part-C terms `≤ m d^{k/2}` polylog ✓; Bernstein dimension `2d^{2r}` gives `O(k log d)` logs; lower-degree parts `|U| < k` (not discussed) follow by induction/flattening. The polylog should be stated as `log^{O(1)} d` with `k`-dependent constants, not `log³ d`. |
| §6.1 barrier (`d^{3/4}` for constant-degree SoS, uniform `W`) | **holds (as a citation)** | Degree-`O(1)` SoS value of a random Gaussian `d×d×d` tensor is `Θ̃(d^{9/4})`; divided by `d^{3/2}` gives `Θ̃(d^{3/4})`. |
| §6.2 (`1/α²` tightness of Perturb-and-Project at `T = I_d`) | **holds (as a heuristic/numerical remark)** | Shows the *localised* width doesn't shrink; it is a statement about this mechanism, not a lower bound for the problem. Phrase accordingly. |
| §6.3 cryptographic-barrier paragraph | **informal / overclaimed** | "Impossible for `k = O(log d)` because `k`-conjunctions are learnable" is a heuristic, not a theorem; soften to a conjecture/remark. |

---

## Exact bugs / imprecisions found (none affect the main results)

1. **Truncation tail probability (Part C, item 2).** With `R_0 = √(20 D ln(2d)) + 20 ln(2d)`, rectangular Matrix Bernstein (`σ² ≤ D`, `L = 1`) gives `Pr[‖A^{(a)}‖ > R_0] ≤ (2d)^{−4}`, **not** `(2d)^{−9}` (case `D ≥ t/3`: exponent `t²/(4D) ≥ 5 ln(2d)`, times the dimension factor `2d`). Harmless: truncation error becomes `O(d³·d^{−4}) = O(1/d)`. Fix constants (e.g. `√(40 D ln(2d)) + 40 ln(2d)`) or just state the weaker bound.
2. **"`‖B^{(a)}‖ ≤ D² ≤ d²`"** is false when `m > d^{5/2}` (then `D = m/d^{3/2} > d`); the correct deterministic bound is `D² ≤ d³`. Still negligible after multiplying by the tail probability. Fix the text.
3. **Third term of the `n` lower bound in Theorem 2** misses a factor `log d`: the sampling composition contributes `√(ST)·8T/(αn)` with `S ⊇ ln(4T/β)`, i.e. `T^{3/2}√(ln(T/β))`, whereas the statement has `√(log d · log(log d/β))`. Only matters for `β < exp(−d^{3/2} polylog d)`; fix by `log^{3/2} d` in that term (or absorb into `C_2` with a stated range for `β`).
4. **Unused peels.** `P_23` (heavy `(b,c)` pairs) and `V_1` (heavy `a`) are peeled but never used downstream (only `Δ_12, Δ_13 ≤ D` and `deg_2, deg_3 ≤ L` are needed). Not wrong, but remove or justify; it also clarifies what Theorem 3 needs (only `(a,B)`, `(a,C)` pairs and `B`, `C` vertices — which is in fact what the sketch does).
5. **Theorem 3 is a sketch** presented as a theorem. Write out: (i) handling of `|U| < k` (even `|U|`: flatten + Grothendieck, `O(d^{|U|/4})`; odd `|U| < k`: recursive instance of the odd argument at degree `4(|U|−1)/2 ≤ 4r`); (ii) the Bernstein dimension `log(2d^{2r})` and resulting `k`-dependence of the polylog; (iii) `e^k` decoupling loss and `2k log d` weight buckets; (iv) strict feasibility of `I_N` for the degree-`4r` SDP.
6. **`verify.py` Test 3c** ("boosted SoS beats naive Gaussian", ℓ∞ errors 1.71 vs 2.43 at `d=5, n=40`) is a smoke test only (both errors exceed the trivial bound 1); it should not be cited as evidence of accuracy. Tests 1, 2, 4 are meaningful and pass; my independent re-implementation of Test 2 on additional adversarial families also passes.
7. **Minor:** the `+O(√m)` in the heavy-pair union bound is unnecessary; `‖X_{ab}‖ ≤ D` should read `≤ D+1`; `Q_2` bound should keep the `D log d` Bernstein term (it is dominated, but write it).

---

## Why Lemma 1 is believable despite being "too good" — and why the authors must say so

Lemma 1, read as a CSP statement, says: **for every simple 3-uniform (tripartite) hypergraph with `m` edges and uniformly random signs, degree-4 SoS certifies `|Σ_e ξ_e y_a y_b y_c| ≤ Õ(√m d^{3/4})`, i.e. strongly refutes semi-random 3-XOR with `m = Õ(n^{3/2}/ε²)` constraints in polynomial time.** The best published dependence I can find is `1/ε⁵` (Abascal–Guruswami–Kothari SODA'22, Thm 4.2; Guruswami–Kothari–Manohar STOC'22, Thm 5.1) and `1/ε⁴` (Hsieh–Kothari–Mohanty SODA'23, Thm 4.1), and HKM'23 Remark 4.2 explicitly calls obtaining `1/ε²` for odd arity "an interesting open problem". I found no 2024–2026 paper resolving it. So Lemma 1, if correct, settles the `ε`-dependence at the polynomial-time end of that trade-off (constant SoS degree; it does not address the full Kikuchi-level trade-off).

I therefore compared the proofs line by line. AGK'22 §5.4 already has the *same* skeleton: butterfly degree `γ(v,v') ≡ V_1/deg`, dyadic buckets `S_j` with `|S_j| ≤ 4m/(αβ^{j−1})`, both-sided block restriction `M_{j,k}`, `‖M_{j,k}‖_{∞→1} ≤ √(|S_j||S_k|)‖M_{j,k}‖`, rectangular Matrix Bernstein with variance `2αβ^{max(j,k)}` (Lemma 5.14 — identical cancellation). **Their loss comes solely from the single-summand norm bound** (Lemma 5.13: `‖B_i‖ ≤ d√(αβ^j)` via row ℓ₁-norms, forcing `α ∝ d² = ε^{−4}`). The submission replaces this with `‖B^{(a)}‖ ≤ ‖A^{(a)}‖² ≲ D log d` w.h.p. plus a standard truncation, which brings the Bernstein `L log` term down to `Õ(D)` — exactly the amount needed. I verified each step of that truncation (independence, centring, `B̃B̃ᵀ ⪯ BBᵀ`, negligible remainder). I could not break it, and it is the kind of improvement that is easy to miss when the goal is "polylog(n)/poly(ε)" rather than a sharp `ε`. **Required revision:** state this consequence explicitly as a corollary (with the simple-hypergraph/tripartite caveats and the reduction from multi-hypergraphs via the weighted Gaussian form of Theorem 1), cite AGK/GKM/HKM, and explain the one-line difference. This both strengthens the paper and lets the refutation community check it.

---

## Novelty assessment

| Prior work | What it gives for k = 3 | Gap closed here |
|---|---|---|
| Dwork–Nikolov–Talwar (SoCG'14 / DCG'15), arXiv:1308.1385 | Any query distribution; width `d^{⌈k/2⌉/2}` ⇒ ℓ∞ via DRV10 boosting with `n = Õ(d/α²)` — **not** `o(d)` for `k = 3`. (`k = 2`: `Õ(√d/α²)`.) | Width `d^{3/4}` for arbitrary `W` (Theorem 1). |
| Thaler–Ullman–Vadhan (ICALP'12) | Time/sample `d^{O(√k)}`; irrelevant for fixed `k = 3`. | — |
| Cohen-Addad, d'Orsi, Epasto, Mirrokni, Zhong (ICML'24), arXiv:2406.04868 | Degree-`(4k−4)` SoS Perturb-and-Project, **uniform-average squared error** `Õ(d^{k/4})`; odd-`k` width bound (Thm A.5 / Fact B.16) is for tensors with **i.i.d.** Gaussian entries only. | Arbitrary `W` ⇒ boostable ⇒ ℓ∞. This is the semi-random-vs-random jump and is the real content. |
| Nikolov–Talwar–Zhang (STOC'13) | Geometric framework; projection mechanism. | Used as framework only. |
| AGK'22 / GKM'22 / HKM'23 (semi-random XOR refutation) | Same combinatorial skeleton, `1/ε⁵`–`1/ε⁴`. | Lemma 1 gives `1/ε²` at constant degree (see above). |
| Vadhan, *The Complexity of Differential Privacy*, Open Problem 7.9 | Explicitly asks for poly-time, `α = o(1)`, `n = o(d)`, 3-way marginals. | **Answered affirmatively** by Theorem 2 (e.g. `α = d^{−1/10}`, `n = Õ(d^{0.95})`). Open Problem 7.8 (`k = ω(1)`) remains open, correctly stated as such. |

The literature table in §1 is accurate (I checked DNT Thm 1.2's `√n·d^{⌈k/2⌉/4}` worst-case error ⇒ `n = Õ(d/α²)` for `k = 3`, and CDEMZ's "average query-wise squared error"/"prior work only even `k`" framing). Claimed improvement over DNT for odd `k` by `d^{1/4}` is correct. I found no 2024–2026 paper giving ℓ∞ or arbitrary-distribution guarantees for 3-way marginals in polynomial time with `n = o(d)`.

---

## Requested changes (all minor)

1. Fix Bugs 1–3 (constants/logs); remove or justify the unused peels (Bug 4).
2. Promote Theorem 3 from sketch to proof, or relabel it "Theorem 3 (sketch)" and move the full proof to an appendix; state `k`-dependence of polylogs.
3. Add the semi-random 3-XOR / `k`-XOR refutation corollary with the AGK/GKM/HKM comparison and the one-paragraph explanation of the truncation step.
4. Soften §6.3 to a remark; present §6.2 as "tightness for this mechanism", not a lower bound.
5. Drop or relabel `verify.py` Test 3c as a smoke test.

With these changes I would recommend acceptance.

---

### Sources consulted
- Dwork–Nikolov–Talwar, *Efficient Algorithms for Privately Releasing Marginals via Convex Relaxations*: https://arxiv.org/abs/1308.1385
- Cohen-Addad, d'Orsi, Epasto, Mirrokni, Zhong, *Perturb-and-Project* (ICML 2024): https://arxiv.org/abs/2406.04868 , https://proceedings.mlr.press/v235/cohen-addad24a.html
- Vadhan, *The Complexity of Differential Privacy* (Open Problems 7.8–7.9): https://systems.cs.columbia.edu/private-systems-class/papers/Vadhan2016TheComplexity.pdf
- Abascal–Guruswami–Kothari, *Strongly refuting all semi-random Boolean CSPs* (SODA 2022): https://arxiv.org/abs/2009.08032
- Guruswami–Kothari–Manohar, *Algorithms and Certificates for Boolean CSP Refutation: Smoothed is no harder than Random* (STOC 2022): https://arxiv.org/abs/2109.04415
- Hsieh–Kothari–Mohanty, *A simple and sharper proof of the hypergraph Moore bound* (SODA 2023), Remark 4.2: https://arxiv.org/abs/2207.10850
- Recent semi-random CSP work checked for a resolution of the `1/ε²` question (none found): https://arxiv.org/abs/2608.18048 , https://arxiv.org/abs/2609.38367 , https://arxiv.org/abs/2508.18185
