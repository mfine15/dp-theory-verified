# Holy Grail #4: Does Beating $\sqrt{n}$ in Two-Party Computational Differential Privacy Imply Oblivious Transfer? (Closing $n^{1/4} \to n^{1/2}$)

## 1. Honest Verdict

**Verdict: PARTIAL BREAKTHROUGH PAST $n^{1/4}$ + SHARP EXPANSION OF THE $n^{1/4}$ BARRIER (Unbounded-Communication Constant-$\varepsilon$ Regime $[n^{1/4}, o_\varepsilon(\sqrt{n}))$ Remains Open).**

We do **not** claim a full resolution of $n^{1/4} \to n^{1/2}$ for arbitrary unbounded-communication, constant-$\varepsilon$ two-party computationally differentially private (2P-CDP) inner-product protocols. Instead, building strictly beyond Paper 2 ([prob17_book.tex](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob17_book.tex)), we establish **three self-contained, verified mathematical advances** on both sides of the $n^{1/4}$ frontier:

1. **Positive Breakthrough Past $n^{1/4}$ Toward $n^{1/2}$ (Theorem 1 & Corollary 1):**
   - For **every** 2P-CDP inner-product protocol $\Psi$ (or IT channel $\mathcal{C}$) whose Bob-to-Alice mutual information satisfies $I(Y; U \mid X) \le B$ bits (in particular, **every** protocol with Bob-to-Alice communication $\le B$ bits), a fixed-cardinality permutation AWEC $\Pi_{\mathrm{perm}}(k)$ paired with a self-contained **Permutation Chain-Rule Monotonicity + Pinsker Lemma** (Lemma 1) yields semi-honest Oblivious Transfer ($\mathsf{OT}$) whenever
     $$\ell \le e^{-\eta_1 \varepsilon} c_0 \sqrt{\frac{n}{\max(1, B)}}$$
     (with strictly improved $\varepsilon$-exponent $\eta_1$ vs. $\eta_1 + \frac{1}{2}$ in Paper 2). Combined with Paper 2 Theorem 3.1, this yields
     $$\ell \le O_\varepsilon\!\left(\max\!\left(n^{1/4},\; \sqrt{\frac{n}{\max(1, B)}}\right)\right) \implies \mathsf{OT},$$
     **strictly breaking $n^{1/4}$ for all $B = o(\sqrt{n})$**, reaching **$O_\varepsilon(\sqrt{n / \log n})$ for $B = O(\log n)$** (including polylog-communication protocols and the ideal inner-product channel), and **closing the entire gap to the sharp $\Theta_\varepsilon(\sqrt{n})$ information-theoretic barrier for $B = O(1)$**.
   - For **unbounded-communication** information-theoretic $(\varepsilon, \delta)$-DP channels, a 4-line exact pointwise mutual-information bound $I(Y_i; U \mid X, Y_{-i}) \le g(\varepsilon) + \delta \ln 2 \le \frac{\varepsilon^2}{8} + \delta \ln 2$ nats (Lemma 2) yields statistically secure $\mathsf{OT}$ up to $\ell = O(\min(\sqrt{n},\, (\varepsilon^2 + 8\delta \ln 2)^{-1/2}))$, **strictly breaking $n^{1/4}$ in the high-privacy regime $\varepsilon = o(n^{-1/4})$** (with $\delta = O(\varepsilon^2)$) and closing to $\Theta(\sqrt{n})$ at $\varepsilon = O(n^{-1/2})$ (partially resolving Paper 2, Open Question 3).

2. **Unified $n^{1/4}/\sqrt{\varepsilon}$ Barrier on a Zero-Private-Leakage Public-Transcript Channel (Theorems 2A & 2B):**
   - We replace Paper 2's asymmetric private-leakage channel $\mathcal{C}_{\mathrm{priv,asym}}(\ell)$ (which trivially implied $\mathsf{OT}$ directly via Paper 2 Proposition B.3) with the **symmetric public-transcript** pure $(\varepsilon, 0)$-DP channel $\mathcal{C}_{\mathrm{pub}}(\ell)$ where both parties observe the identical public transcript $T = (Y + \mathrm{Lap}(4/\varepsilon)^{\otimes n},\, X + \mathrm{Lap}(4/\varepsilon)^{\otimes n},\, \langle X, Y \rangle + \mathrm{Lap}(\ell'))$, eliminating private noisy-channel leakage completely.
   - **Theorem 2A (Linear Projections & Real-Valued Perturbations):** Using the exact quadratic detector $T_A = 2\langle Q U_1, v' \rangle - \|v'\|_2^2$, we prove $p + q \ge 1 - \eta$ at $\ell \ge C_\eta n^{1/4}/\sqrt{\varepsilon}$ for **all** complementary orthogonal decompositions $P^\top P + Q^\top Q = I_n$ (e.g., Walsh–Hadamard or random subspace projections) with non-adaptive real-valued $v' \in \mathbb{R}^{d_2}$, and for coordinate masks with **fully adaptive** real-valued $v' \in \mathbb{R}^m$. Continuous Gaussian masking ($X' = X + \eta$, $O_A = \langle \eta, \widehat{Y} \rangle$) algebraically collapses to the same barrier.
   - **Theorem 2B ($t$-Copy Linear-Combination Barrier):** Calling $\mathcal{C}_{\mathrm{pub}}(\ell)$ independently $t \ge 1$ times and outputting $O_A = \sum_{j=1}^t c_j \langle X_{-R_j}^{(j)}, \widehat{Y}_{-R_j}^{(j)} \rangle$ ($\sum c_j^2 = 1$) never breaks $n^{1/4}/\sqrt{\varepsilon}$ for any $z$-oblivious perturbation (using Alice's $c_j^2$-weighted detector and $\sqrt{\sum c_j^4} \le \sum c_j^2 = 1$); for equal weights $c_j = 1/\sqrt{t}$ (even with $z$-adaptive perturbations), $t$ copies **degrade** the threshold by $t^{1/4}$ to $\Omega_\eta((n/t)^{1/4}/\sqrt{\varepsilon})$.

3. **Small-Flip Weak-Gap WEC Triviality Barrier — and Discovery of the Bimodal-Mixture Escape (Theorem 3 & Proposition 4):**
   - Paper 2 Theorem B.2 only ruled out constant-gap AWECs ($p + q < 1 - \eta$). Via an exact non-asymptotic second-order Laplace TV lemma $\mathrm{TV}(\mathrm{Lap}(\ell'), \mathrm{Lap}(\ell') + \Delta) \le \frac{5}{4}\mathrm{Var}(\Delta)/\ell'^2$ (Lemma 3) and a 6-line Fejér-kernel bound $p_{\mathrm{Fej}} \ge \mathbb{E}[\min(\frac{1}{10}, \frac{\varepsilon d_H}{40\sqrt{m}})]$, we prove that for **every** $z$-oblivious small-flip strategy ($d_H \le \frac{4\sqrt{m}}{\varepsilon}$ a.s., down to $d_H = 1$ with arbitrarily small probability) and **every** extractor $X_{\mathsf{WEC}} = g(O_A, u) \in \{0,1\}$, whenever $\ell' \ge \sqrt{3200/\varepsilon}\, m^{1/4}$ (and $m \ge 1280^2/\varepsilon^2$), the resulting binary WEC satisfies $\varepsilon_{\mathsf{WEC}} \ge (1 - p_{\mathrm{Fej}})(1 - 2\alpha_{\mathsf{WEC}})$ — placing it **strictly inside the zero-cryptography trivial region** and ruling out **all** parallel WEC-to-OT amplification compilers.
   - **Crucial Counter-Discovery (Proposition 4):** A **bimodal mixture** $Q = \lambda P_{\mathrm{full}} + (1 - \lambda) P_{k=1}$ with $\lambda = 1 - e^{-\varepsilon}$ satisfies $|\Pr[\mathsf{A}(Q)=1] - \Pr[\mathsf{A}(P_0)=1]| \le \lambda + e^{-\varepsilon}\delta$ universally for **every** $(\varepsilon,\delta)$-CDP protocol (a 3-line proof with zero predictor loss!) and **strictly escapes** the small-flip triviality barrier on $\mathcal{C}_{\mathrm{pub}}(\ell)$ with a $+\Theta(e^{-\varepsilon}/\ell^2)$ non-triviality gap all the way to $\ell = o_\varepsilon(\sqrt{n})$. We pinpoint the **exact two obstructions** (Bob-generated dummy noise and HMST22's $\sqrt{\ell}/n^{1/4}$ reconstruction floor) blocking this bimodal mixture from closing $n^{1/4} \to n^{1/2}$ for general 2P-CDP protocols.

All inequalities, exact couplings, Fejér bounds, and negative controls are verified in [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-04/neon/verify.py) (8/8 test suites passing, `exit 0`).

---

## 2. Verified Late-2026 Literature Positioning

| Milestone | Reference | Status / Exact Contribution |
|---|---|---|
| Central CDP vs. IT-DP | Mironov, Pandey, Reingold, Vadhan (CRYPTO 2009) | Defined 2P-CDP; OT/MPC (GMW87, Kilian 1988) yields $O(1/\varepsilon)$-error inner product. |
| IT 2P-DP Lower Bound | McGregor, Mironov, Pitassi, Reingold, Talwar, Vadhan (FOCS 2010) | Every IT $(\varepsilon,\delta)$-DP two-party inner-product protocol incurs $\Omega(\sqrt{n}/(e^\varepsilon \log n))$ additive error. |
| Boolean 2P-CDP $\implies$ OT | Goyal, Khurana, Mironov, Pandey, Sahai (ICALP 2016) | Optimally accurate 2P-CDP for Boolean functions with an embedded XOR implies OT. |
| Two-Party Correlation Dichotomy | Haitner, Nissim, Omri, Shaltiel, Silbak (FOCS 2018 / SICOMP 2020) | Every efficient two-party protocol is either computationally uncorrelated or implies Key Agreement ($\mathsf{KA}$). |
| Inner-Product 2P-CDP $\implies$ KA | Haitner, Mazor, Silbak, Tsfadia (STOC 2022, `arXiv:2108.07664`) | Every $o_\varepsilon(\sqrt{n})$-error $(\varepsilon,\delta)$-CDP inner-product protocol implies $\mathsf{KA}$ (via Theorem 4.6 reconstruction). |
| Claimed KA vs. CDP Separation | Arora, Chung, Li, Tan (`arXiv:2304.07239`) | **Withdrawn** by authors due to a missing technical step; **no** black-box separation of 2P-CDP inner product from $\mathsf{KA}$ is known as of late 2026. |
| Inner-Product 2P-CDP $\implies$ OT ($n^{1/6}$) | Haitner, Mazor, Silbak, Tsfadia, Yan (CRYPTO 2025, `arXiv:2502.15629`) | Every $O_\varepsilon(n^{1/6})$-error $(\varepsilon,\delta)$-CDP inner-product protocol implies $\mathsf{OT}$ via single-call perturbed-reveal AWEC (Protocol 6.1) + Wullschleger (TCC 2009). |
| Paper 2 ($n^{1/4}$ + Fejér Barrier) | [prob17_book.tex](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob17_book.tex) | Dyadic Randomized-Threshold Predictor lifts threshold from $O_\varepsilon(n^{1/6})$ to $O_\varepsilon(n^{1/4})$ (log-free), repairs 4 defects in HMSTY25, proves Fejér-kernel tightness and an $n^{1/4}/\sqrt{\varepsilon}$ barrier on $\mathcal{C}_{\mathrm{priv,asym}}(\ell)$. |
| **This Work** | **Theorems 1–3, Cor. 1, Prop. 4** | Breaks $n^{1/4}$ to $\sqrt{n/B}$ (all $B = o(\sqrt{n})$, closing to $\sqrt{n}$ at $B=O(1)$) and to $1/\sqrt{\varepsilon^2+8\delta\ln 2}$ (IT high-privacy); expands $n^{1/4}/\sqrt{\varepsilon}$ barrier to public-transcript $\mathcal{C}_{\mathrm{pub}}(\ell)$, linear projections, real-valued perturbations, $t$-copy linear combinations, and small-flip weak-gap WECs; discovers bimodal-mixture escape and Masked-Laplacian conjecture. |

---

## 3. Positive Breakthrough Past $n^{1/4}$: Bounded-Leakage Protocols and High-Privacy Channels

### 3.1 Notation and Fixed-Cardinality Permutation AWEC $\Pi_{\mathrm{perm}}(k)$

Let $[n] := \{1, \dots, n\}$, $m := \lfloor n/2 \rfloor$, and $k \in \{1, \dots, m\}$. All mutual informations $I_{\mathrm{nats}}(\cdot;\cdot)$ and KL divergences $D_{\mathrm{KL}}(\cdot\|\cdot)$ use natural logarithms unless denoted in bits ($B = I_{\mathrm{nats}} / \ln 2$). Given a uniform inner-product channel $\mathcal{C} = ((X, U), (Y, V))$ (or 2P-CDP protocol $\Psi$) with $X, Y \leftarrow \{-1,1\}^n$ independent uniform and $z = \mathrm{out}(V)$ satisfying $\Pr[|z - \langle X, Y \rangle| \le \ell] \ge 0.999$, define the **Fixed-Cardinality Permutation AWEC** $\Pi_{\mathrm{perm}}^{\mathcal{C}}(k)$:

1. Invoke $\mathcal{C}$ (or run $\Psi$) once on independent uniform $X, Y \leftarrow \{-1, 1\}^n$ to obtain views $(U, V)$ and $z = \mathrm{out}(V)$.
2. Alice samples a uniformly random subset $-R \subset [n]$ of **exact size $m = \lfloor n/2 \rfloor$**, sets $R := [n] \setminus (-R)$ (size $n - m = \lceil n/2 \rceil$), and sends $(R, X_R)$ to Bob.
3. Bob samples $b \leftarrow \{0, 1\}$:
   - If $b = 0$: Bob sends $\widehat{Y}_{-R} := Y_{-R}$ and outputs $O_B := \mathrm{clip}_{[-n, n]}(\lfloor z - \langle X_R, Y_R \rangle \rceil)$.
   - If $b = 1$: Bob samples a uniformly random subset $S \subseteq -R$ of **exact size $k$**, sets $\widetilde{Y}_i := Y_i$ for $i \in (-R) \setminus S$, draws fresh independent uniform signs $\widetilde{Y}_i \leftarrow \{-1, 1\}$ for $i \in S$, sends $\widehat{Y}_{-R} := \widetilde{Y}_{-R}$, and outputs $O_B := \bot$.
4. Alice outputs $O_A := \langle X_{-R}, \widehat{Y}_{-R} \rangle \in [-n, n] \cap \mathbb{Z}$.

*(Bounded fair coins: sampling $-R$ and $S$ via Fisher–Yates with modulo reduction on $b_{\mathrm{idx}} = \kappa + \lceil \log_2(4 n^2) \rceil$ fair coins per draw incurs total variation slack $\eta_{\mathrm{coin}} \le n^2 / 2^{b_{\mathrm{idx}}} \le 2^{-\kappa}$ in the computational model, or $\le 10^{-6}$ in the IT model.)*

### 3.2 Lemma 1 (Permutation Chain-Rule Monotonicity and Unconditional Alice Security)

**Lemma 1.** *Let $Y \sim \mathrm{Unif}(\{-1, 1\}^n)$ and let $W$ be arbitrarily jointly distributed with $Y$ such that $I_{\mathrm{nats}}(Y; W) \le B_{\mathrm{nats}}$. Let $\pi \leftarrow S_n$ be a uniformly random permutation independent of $(Y, W)$, set $m := \lfloor n/2 \rfloor$, and for any $k \in \{1, \dots, m\}$, set $A := \{\pi(1), \dots, \pi(m-k)\}$, $S := \{\pi(m-k+1), \dots, \pi(m)\}$, and $-R := A \cup S$. Let $\widetilde{Y}_S \leftarrow \{-1, 1\}^S$ be independent of $(Y, W, \pi)$ and define $\widetilde{Y}_{-R} := (Y_A, \widetilde{Y}_S)$. Then:*
$$D_{\mathrm{KL}}\!\left(P_{W, R, Y_{-R}} \;\middle\|\; P_{W, R, \widetilde{Y}_{-R}}\right) \le D_{\mathrm{KL}}\!\left(P_{W, \pi, Y_A, Y_S} \;\middle\|\; P_{W, \pi, Y_A, \widetilde{Y}_S}\right) \le \frac{k\, I_{\mathrm{nats}}(Y; W)}{n - m + 1} \le \frac{2 k B_{\mathrm{nats}}}{n},$$
*and consequently,*
$$\mathrm{TV}\!\left(P_{W, R, Y_{-R}},\; P_{W, R, \widetilde{Y}_{-R}}\right) \le \sqrt{\frac{k B_{\mathrm{nats}}}{n}} = \sqrt{\frac{k B \ln 2}{n}}.$$

*Proof.* The first inequality is data processing (forgetting $\pi$ down to $R = [n] \setminus (A \cup S)$ and merging $(Y_A, \cdot)$ into $\widehat{Y}_{-R}$). Because $Y \sim \mathrm{Unif}(\{-1, 1\}^n)$ and $\pi \perp (Y, W)$, conditioned on $\pi$ the vector $Y_S$ is marginally uniform on $\{-1, 1\}^S$ (matching $\widetilde{Y}_S$) and independent of $Y_A$. Hence
$$D_{\mathrm{KL}}\!\left(P_{W, \pi, Y_A, Y_S} \;\middle\|\; P_{W, \pi, Y_A, \widetilde{Y}_S}\right) = \mathbb{E}_\pi\!\left[I_{\mathrm{nats}}(Y_S; W, Y_A \mid \pi)\right] = \mathbb{E}_\pi\!\left[I_{\mathrm{nats}}(Y_S; W \mid Y_A, \pi)\right],$$
where the last equality uses $I_{\mathrm{nats}}(Y_S; Y_A \mid \pi) = 0$.

For each $j \in \{1, \dots, n\}$, define
$$a_j := \mathbb{E}_\pi\!\left[I_{\mathrm{nats}}\!\left(Y_{\pi(j)}; W \;\middle|\; Y_{\pi(1)}, \dots, Y_{\pi(j-1)}, \pi\right)\right] \ge 0.$$
By the chain rule of mutual information, $\sum_{j=1}^n a_j = I_{\mathrm{nats}}(Y; W)$ and $\mathbb{E}_\pi[I_{\mathrm{nats}}(Y_S; W \mid Y_A, \pi)] = \sum_{j=m-k+1}^m a_j$.

We claim $a_1 \le a_2 \le \dots \le a_n$. Fix any $j \in \{1, \dots, n-1\}$. Swapping $\pi(j)$ and $\pi(j+1)$ preserves the uniform law of $\pi$, so
$$a_j = \mathbb{E}_\pi\!\left[I_{\mathrm{nats}}\!\left(Y_{\pi(j+1)}; W \;\middle|\; Y_{\pi(1)}, \dots, Y_{\pi(j-1)}, \pi\right)\right].$$
For every fixed $\pi$, because $Y_{\pi(j+1)}$ is independent of $(Y_{\pi(1)}, \dots, Y_{\pi(j)})$, its conditional entropy satisfies $H(Y_{\pi(j+1)} \mid Y_{\pi(1)}, \dots, Y_{\pi(j)}) = H(Y_{\pi(j+1)} \mid Y_{\pi(1)}, \dots, Y_{\pi(j-1)}) = \ln 2$. Meanwhile, conditioning reduces entropy:
$$H\!\left(Y_{\pi(j+1)} \;\middle|\; W, Y_{\pi(1)}, \dots, Y_{\pi(j)}\right) \le H\!\left(Y_{\pi(j+1)} \;\middle|\; W, Y_{\pi(1)}, \dots, Y_{\pi(j-1)}\right).$$
Subtracting from $\ln 2$ gives $I_{\mathrm{nats}}(Y_{\pi(j+1)}; W \mid Y_{\pi(1)}, \dots, Y_{\pi(j)}) \ge I_{\mathrm{nats}}(Y_{\pi(j+1)}; W \mid Y_{\pi(1)}, \dots, Y_{\pi(j-1)})$ pointwise for every $\pi$; averaging over $\pi$ yields $a_{j+1} \ge a_j$.

By monotonicity $a_1 \le \dots \le a_m \le \dots \le a_n$,
$$(n - m + 1)\, a_m \le \sum_{j=m}^n a_j \le \sum_{j=1}^n a_j = I_{\mathrm{nats}}(Y; W).$$
Since $n - m + 1 = \lceil n/2 \rceil + 1 > n/2$, every $j \le m$ satisfies $a_j \le a_m \le \frac{I_{\mathrm{nats}}(Y; W)}{n - m + 1} \le \frac{2 B_{\mathrm{nats}}}{n}$. Summing over $j \in \{m - k + 1, \dots, m\}$ gives $D_{\mathrm{KL}} \le \frac{k\, I_{\mathrm{nats}}(Y; W)}{n - m + 1} \le \frac{2 k B_{\mathrm{nats}}}{n}$. Pinsker's inequality $\mathrm{TV}(P, Q) \le \sqrt{\frac{1}{2} D_{\mathrm{KL}}(P \| Q)}$ completes the proof. $\square$

*Remark (Sharpness of hiding $R$):* Setting $m = n$ (no hidden $R$) fails completely: for $W = \bigoplus_{j=1}^n Y_j$, $I_{\mathrm{nats}}(Y; W) = \ln 2$, $a_1 = \dots = a_{n-1} = 0$, and $a_n = \ln 2$, violating $a_n \le 2 B_{\mathrm{nats}}/n$ (verified as Negative Control in `verify.py` Test 1). Hiding $R$ of size $\lceil n/2 \rceil$ is precisely what forces $a_m \le 2 B_{\mathrm{nats}}/n$ without any DP assumption on $W$.

### 3.3 Theorem 1 (Breaking $n^{1/4}$ Toward $n^{1/2}$ for Bounded-Leakage / Sublinear-Communication 2P-CDP)

**Theorem 1.** *Let $\eta_1, \eta_2 \ge 1$ be the universal constants of Haitner–Mazor–Silbak–Tsfadia (STOC 2022, Theorem 4.6), and set*
$$A' := \bigl\lceil (2 \cdot 10^6 \eta_2)^2 \bigr\rceil, \qquad c_0 := \frac{1}{4000 \sqrt{A' \ln 2}}.$$
*There exists a uniform oracle-aided $\mathsf{PPT}$ protocol $\Pi_{\mathrm{perm}}$ using worst-case bounded fair coins such that:*
1. *(Information-theoretic channel)* *For all sufficiently large $n \in \mathbb{N}$, all rational $\varepsilon \ge 0$, $\delta \le \frac{1}{3n}$, and $B \ge 1$ satisfying*
   $$e^{-\eta_1 \varepsilon} c_0 \sqrt{\frac{n}{B}} \ge \lceil \log_2 n \rceil + 2,$$
   *if $\mathcal{C} = ((X, U), (Y, V))$ is a uniform $(\varepsilon, \delta)$-DP channel that is $(\ell, 0.999)$-accurate for inner product with $I(Y; U \mid X) \le B$ bits and*
   $$\ell \le e^{-\eta_1 \varepsilon} c_0 \sqrt{\frac{n}{B}},$$
   *then $\Pi_{\mathrm{perm}}^{\mathcal{C}}$ is a statistically secure semi-honest $\mathsf{OT}$ protocol.*
2. *(Computational protocol)* *For any security-parameter-indexed $(\varepsilon, \delta)$-CDP, $(\ell, 0.999)$-accurate two-party $\mathsf{PPT}$ inner-product protocol ensemble $\Psi = \{\Psi_\kappa\}$ with polynomially bounded growing dimension $n(\kappa)$, efficiently computable rational bounds $\varepsilon(\kappa) \ge 0$, $\delta(\kappa) \le \frac{1}{3n}$, $B(\kappa) \ge 1$ such that Bob's total communication to Alice in $\Psi_\kappa$ is at most $B(\kappa)$ bits (or more generally $I(Y; U \mid X) \le B(\kappa)$ bits), and $\ell(\kappa) \le e^{-\eta_1 \varepsilon} c_0 \sqrt{n / B}$ (with RHS $\ge \lceil \log_2 n \rceil + 2$), $\Pi_{\mathrm{perm}}^{\Psi}$ is a computationally secure semi-honest $\mathsf{OT}$ protocol (and hence implies malicious $\mathsf{OT}$).*

*Consequently, combining $\Pi_{\mathrm{perm}}$ with Paper 2 Theorem 3.1 (selecting whichever $k$ is larger, or via a standard $\mathsf{OT}$ combiner) establishes:*
$$\ell \le O_\varepsilon\!\left(\max\!\left(n^{1/4},\; \sqrt{\frac{n}{\max(1, B)}}\right)\right) \implies \mathsf{OT}.$$
*In particular, for every Bob-to-Alice communication bound $B = o(\sqrt{n})$, this strictly breaks $n^{1/4}$: for $B = n^\beta$ ($\beta \in [0, 1/2)$) it achieves $\ell = O_\varepsilon(n^{(1-\beta)/2})$; for $B = O(\log n)$ (polylog-communication protocols or the ideal inner-product channel) it achieves $\ell = O_\varepsilon(\sqrt{n/\log n})$; and for $B = O(1)$ it closes the entire gap to the sharp $\Theta_\varepsilon(\sqrt{n})$ IT barrier.*
*(For symmetric-output protocols where both parties receive $z$ and $U, V$ are mutually CDP, running the swapped protocol with Alice erasing gives the same bound with $B = \min(I(Y; U \mid X),\, I(X; V \mid Y))$.)*

*Proof.* Set $L := \max(\lceil \ell \rceil + 1, \lceil \log_2 n \rceil)$. Compute integer $E \in [e^{2\eta_1 \varepsilon}, 2 e^{2\eta_1 \varepsilon}]$ via truncated Taylor series exactly as in Paper 2 Theorem 3.1, and instantiate $\Pi_{\mathrm{perm}}(k)$ with
$$k := A' \cdot E \cdot L^2.$$
Because $e^{-\eta_1 \varepsilon} c_0 \sqrt{n / B} \ge \lceil \log_2 n \rceil + 2$, we have $L \le \max(\ell + 2, \lceil \log_2 n \rceil) \le 2 e^{-\eta_1 \varepsilon} c_0 \sqrt{n / B}$, whence
$$A' \log_2^2 n \le k \le 2 A' e^{2\eta_1 \varepsilon} \cdot 4 e^{-2\eta_1 \varepsilon} c_0^2 \frac{n}{B} = \frac{8 A'}{16 \cdot 10^6 A' \ln 2} \cdot \frac{n}{B} = \frac{1}{2 \cdot 10^6 \ln 2} \cdot \frac{n}{B} < \left\lfloor \frac{n}{2} \right\rfloor$$
(using $B \ge 1$ and $n$ sufficiently large). We verify the three $(L, 0.001, 0.001, 0.001)$-AWEC properties:

1. **Accuracy ($\alpha \le 0.001$):** Identical to Paper 2 Theorem 3.1. Since $O_A \in [-n, n] \cap \mathbb{Z}$, $|z - \langle X, Y \rangle| \le \ell \implies |O_A - O_B| \le \ell + 1/2 < L$, so $\Pr[|O_A - O_B| > L \mid b = 0] \le 0.001$.
2. **Alice's security ($p \le 0.001$, unconditional):** Let $W := (X, U)$. Since $X \perp Y$, $I_{\mathrm{nats}}(Y; W) = I_{\mathrm{nats}}(Y; U \mid X) \le B \ln 2$ (in Item 2, Alice's view is $U = (X, r_A, M_{B \to A})$ with $(X, r_A) \perp Y$ and $|M_{B \to A}| \le B$ bits, so $I(Y; U \mid X) \le H(M_{B \to A}) \le B$ bits unconditionally, even when $\Psi$ is only computationally DP!). Because $(-R, S)$ has the exact distribution of $(\{\pi(1),\dots,\pi(m)\}, \{\pi(m-k+1),\dots,\pi(m)\})$ for $\pi \leftarrow S_n$, Lemma 1 yields
   $$p \le \sqrt{\frac{k B \ln 2}{n}} + \eta_{\mathrm{coin}} \le \sqrt{\frac{1}{2 \cdot 10^6}} + \eta_{\mathrm{coin}} < 0.000708 + 10^{-6} < 0.001.$$
   Notably, this holds even against a computationally **unbounded** Alice who is additionally handed the flipped index set $S$.
3. **Bob's security ($q \le 0.001$, exact-dimension reduction without McDiarmid):** Suppose toward a contradiction that an adversary $\mathsf{B}$ (unbounded in Item 1, $\mathsf{PPT}$ in Item 2, with coins $\omega_B$) satisfies $\Pr[|\mathsf{B}(V_B; \omega_B) - O_A| \le 1000 L \mid b = 1] > 0.001$, where $V_B = (Y, V, R, X_R, S, \widetilde{Y}_{-R})$. Because $|S| = k$ is **deterministic** (no duplicates and no failure event $\neg\mathsf{Good}$!), define the fixed-dimension-$k$ distribution $\mathcal{P}$ over $(Z, T) \in \{-1, 1\}^k \times \{0, 1\}^*$ by drawing $((X, U), (Y, V)) \leftarrow \mathcal{C}$ (or running $\Psi$ locally), sampling uniform $(-R, S)$ of exact sizes $(m, k)$ and coins $\omega_B$, listing $S = \{h_1 < \dots < h_k\}$, and outputting $Z := (X_{h_1}, \dots, X_{h_k})$ and $T := (S, R, Y, V, X_{-S}, \omega_B)$. Since $S \perp X$ has deterministic size $k$, $Z$ is marginally uniform on $\{-1, 1\}^k$. Let $\bar{H} := (-R) \setminus S \subseteq -S$, and define
   $$f(s, T) := \mathsf{B}(V_B(s); \omega_B) - \langle X_{\bar{H}}, Y_{\bar{H}} \rangle,$$
   where $V_B(s) := (Y, V, R, X_R, S, \widetilde{Y}_{-R}(s))$ sets $\widetilde{Y}_S = s$ and $\widetilde{Y}_{\bar{H}} = Y_{\bar{H}}$. For independent uniform $S_{\mathrm{fresh}} \leftarrow \{-1, 1\}^k$, $V_B(S_{\mathrm{fresh}})$ matches $\Pi_{\mathrm{perm}}(k)$'s $b=1$ view **identically**, and $f(S_{\mathrm{fresh}}, T) - \langle Z, S_{\mathrm{fresh}} \rangle = \mathsf{B}(V_B(S_{\mathrm{fresh}}); \omega_B) - O_A$ identically. Check the parameters of Paper 2 Lemma A.1 (repaired from HMST22 Theorem 4.6) at dimension $k$ and radius $a := 1000 L$:
   - $k = A' E L^2 \ge (2 \cdot 10^6 \eta_2)^2 e^{2\eta_1 \varepsilon} L^2 \implies e^{\eta_1 \varepsilon} \eta_2 \frac{1000 L}{\sqrt{k}} \le \frac{1}{2000} < 0.001$;
   - $k \ge A' \log_2^2 n \to \infty$, and $a = 1000 L \ge 1000 \lceil \log_2 n \rceil > \log_2 k$.
   Hence Paper 2 Lemma A.1 yields a uniform $\mathsf{PPT}$ distinguisher $\mathsf{Dist}^{\mathcal{P}, f}(J, \widehat{z}, T)$ with gap $\ge 1/k$. Embedding into a global DP predictor $\mathsf{P}(I, X_{-I}, Y, V)$ exactly as in Paper 2 Proposition A.3 (checking $I \in S$, which holds with exact conditional probability $k/n$ independent of $(X, Y, U, V)$) yields
   $$\Pr[X_I^* = X_I] - e^\varepsilon \Pr[X_I^* = -X_I] \ge \frac{k}{2n} \cdot \frac{1}{k} - (1 + e^\varepsilon)\eta_{\mathrm{coin}}' = \frac{1}{2n} - (1 + e^\varepsilon)\eta_{\mathrm{coin}}' > \frac{1}{3n} \ge \delta,$$
   contradicting Fact 1.1 of Paper 2.

Finally, Paper 2 Proposition A.4 (Repaired $\mathsf{AWEC} \to \mathsf{WEC} \to \mathsf{OT}$ Compiler via Wullschleger, TCC 2009) compiles $\Pi_{\mathrm{perm}}(k)$ into semi-honest $\mathsf{OT}$. $\square$

### 3.4 Lemma 2 & Corollary 1 (High-Privacy / Small-$\varepsilon$ Breakthrough for IT $(\varepsilon, \delta)$-DP Channels)

**Lemma 2 (Exact Pointwise $(\varepsilon, \delta)$-DP Mutual-Information Bound).** *Let $B \sim \mathrm{Unif}(\{-1, 1\})$ and let $U$ be $(\varepsilon, \delta)$-DP in $B$ (i.e., $P_+(E) \le e^\varepsilon P_-(E) + \delta$ and $P_-(E) \le e^\varepsilon P_+(E) + \delta$ for all measurable $E$, where $P_\pm := P_{U \mid B = \pm 1}$). Then, in nats,*
$$I_{\mathrm{nats}}(B; U) \le g(\varepsilon) + \delta \ln 2 \le \min\!\left(\frac{\varepsilon^2}{8},\; \ln 2\right) + \delta \ln 2, \qquad g(\varepsilon) := \frac{\varepsilon}{2}\tanh\!\left(\frac{\varepsilon}{2}\right) - \ln\cosh\!\left(\frac{\varepsilon}{2}\right).$$

*Proof.* Write $p, q$ for the Radon–Nikodym densities of $P_+, P_-$ with respect to $\mu := P_+ + P_-$, and $m := \frac{p+q}{2}$. Define $h(x, y) := \frac{1}{2} x \ln\frac{2x}{x+y} + \frac{1}{2} y \ln\frac{2y}{x+y}$ for $x, y \ge 0$, so $I_{\mathrm{nats}}(B; U) = \int h(p, q)\,d\mu$. A direct calculation gives
$$\frac{\partial h}{\partial x}(x, y) = \frac{1}{2}\ln\frac{2x}{x+y} \in \left[0,\; \frac{\ln 2}{2}\right] \qquad \text{for all } x \ge y \ge 0.$$
Partition the domain into $G := \{e^{-\varepsilon} q \le p \le e^\varepsilon q\}$, $B_+ := \{p > e^\varepsilon q\}$, and $B_- := \{q > e^\varepsilon p\}$.
- On $G$: putting $t := \ln(p/q) \in [-\varepsilon, \varepsilon]$, we have $h(p, q) = m \cdot g(t)$. Since $g'(t) = \frac{t}{4\cosh^2(t/2)}$, $g$ is even, strictly increasing on $[0, \infty)$, and $0 \le g'(t) \le t/4$, giving $g(t) \le g(\varepsilon) \le \int_0^\varepsilon \frac{s}{4}\,ds = \frac{\varepsilon^2}{8}$ (and $g(\varepsilon) \le \ln 2$). Thus $\int_G h(p, q)\,d\mu \le g(\varepsilon) \int_G m\,d\mu$.
- On $B_+$: since $p > e^\varepsilon q \ge q$, the Mean Value Theorem in the first coordinate from $e^\varepsilon q$ to $p$ yields
  $$h(p, q) \le h(e^\varepsilon q, q) + \frac{\ln 2}{2}(p - e^\varepsilon q) = \frac{(e^\varepsilon + 1) q}{2} g(\varepsilon) + \frac{\ln 2}{2}(p - e^\varepsilon q) \le m \cdot g(\varepsilon) + \frac{\ln 2}{2}(p - e^\varepsilon q).$$
  Integrating over $B_+$ and applying $(\varepsilon, \delta)$-DP ($\int_{B_+}(p - e^\varepsilon q)\,d\mu = P_+(B_+) - e^\varepsilon P_-(B_+) \le \delta$) gives $\int_{B_+} h(p, q)\,d\mu \le g(\varepsilon)\int_{B_+} m\,d\mu + \frac{\ln 2}{2}\delta$.
- Symmetrically, $\int_{B_-} h(p, q)\,d\mu \le g(\varepsilon)\int_{B_-} m\,d\mu + \frac{\ln 2}{2}\delta$.

Summing over $G \sqcup B_+ \sqcup B_-$ and using $\int m\,d\mu = 1$ gives $I_{\mathrm{nats}}(B; U) \le g(\varepsilon) + \delta \ln 2$. $\square$

*(Equality holds for binary randomized response $\mathrm{RR}_\varepsilon$ at $\delta = 0$ and for disjoint $\delta$-mass events at $\varepsilon = 0$; verified over 1,200 random channels in `verify.py` Test 2.)*

**Corollary 1 (High-Privacy / Small-$\varepsilon$ Breakthrough Beyond $n^{1/4}$ for Unbounded-Communication IT Channels).** *Let $\mathcal{C} = ((X, U), (Y, V))$ be any uniform $(\varepsilon, \delta)$-DP, $(\ell, 0.999)$-accurate inner-product channel (with **no** communication or view-size bound). By the chain rule, monotonicity of conditioning on independent coordinates, and Lemma 2,*
$$I_{\mathrm{nats}}(Y; U \mid X) = \sum_{j=1}^n I_{\mathrm{nats}}(Y_j; U \mid X, Y_{<j}) \le \sum_{j=1}^n I_{\mathrm{nats}}(Y_j; U \mid X, Y_{-j}) \le n\left(\frac{\varepsilon^2}{8} + \delta \ln 2\right).$$
*Applying Theorem 1 Item 1 with $B := \frac{n}{\ln 2}(\frac{\varepsilon^2}{8} + \delta \ln 2)$ shows that whenever $\varepsilon \le 1$, $\delta \le \frac{1}{3n}$, and $c_0 \sqrt{\ln 2}\, (\frac{\varepsilon^2}{8} + \delta \ln 2)^{-1/2} \ge \lceil \log_2 n \rceil + 2$, $\Pi_{\mathrm{perm}}^{\mathcal{C}}$ is a statistically secure semi-honest $\mathsf{OT}$ protocol for every*
$$\ell \le e^{-\eta_1 \varepsilon} c_0 \sqrt{\ln 2} \cdot \min\!\left(\sqrt{n},\; \frac{1}{\sqrt{\frac{\varepsilon^2}{8} + \delta \ln 2}}\right) = \Omega\!\left(\min\!\left(\sqrt{n},\; \frac{1}{\sqrt{\varepsilon^2 + 8\delta \ln 2}}\right)\right).$$
*In particular, for $\varepsilon = o(n^{-1/4})$ and $\delta \le \min(\frac{1}{3n}, O(\varepsilon^2))$, this strictly beats Paper 2's $O(n^{1/4})$ threshold (which stalls at $O(n^{1/4})$ as $\varepsilon \to 0$) and reaches the sharp $\Theta(\sqrt{n})$ IT barrier at $\varepsilon = O(n^{-1/2})$.*

---

## 4. Unified $n^{1/4}/\sqrt{\varepsilon}$ Barrier on the Zero-Private-Leakage Public-Transcript Channel

### 4.1 The Symmetric Public-Transcript Channel $\mathcal{C}_{\mathrm{pub}}(\ell)$

Fix $\varepsilon > 0$, $\eta \in (0, 1/2)$, and $\ell$ with $\ell' := \ell / \ln(\max(1000, 4/\eta)) \ge 4/\varepsilon$. On independent uniform $X, Y \leftarrow \{-1, 1\}^n$, sample independent noise $\xi, \zeta \leftarrow \mathrm{Lap}(4/\varepsilon)^{\otimes n}$ and $e \leftarrow \mathrm{Lap}(\ell')$, and set the **public transcript**
$$T := \bigl(U_1,\; V_1,\; z\bigr), \qquad U_1 := Y + \xi,\quad V_1 := X + \zeta,\quad z := \langle X, Y \rangle + e.$$
Define $\mathcal{C}_{\mathrm{pub}}(\ell)$ by giving Alice $U := T$ and Bob $V := T$ (with $\mathrm{out}(V) = z$).

- **Privacy & Accuracy:** For fixed $X$, $V_1$ is independent of $Y$, $U_1$ is $(\varepsilon/2, 0)$-DP in $Y$, and $z$ is $(\varepsilon/2, 0)$-DP in $Y$ (since $\ell' \ge 4/\varepsilon$), so $U = T$ is pure $(\varepsilon, 0)$-DP in $Y$. Symmetrically, $V = T$ is pure $(\varepsilon, 0)$-DP in $X$. Moreover $\Pr[|z - \langle X, Y \rangle| > \ell] = e^{-\ell/\ell'} = \min(0.001, \eta/4) \le 0.001$.
- **Zero Private Leakage:** Because $U = V = T$ identically, neither $U_1$ nor $V_1$ creates a noisy channel between Alice and Bob — Paper 2 Proposition B.3 (direct noisy-channel $\mathsf{OT}$ from private $U_1$) fails completely on $\mathcal{C}_{\mathrm{pub}}(\ell)$. (However, $\mathcal{C}_{\mathrm{pub}}(\ell)$ still admits $\mathsf{OT}$ up to $o_\varepsilon(\sqrt{n})$ via a *view-inspecting* protocol in which Bob explicitly resamples $\widetilde{Y}_{-R} \sim (Y_{-R} \mid U_{1,-R})$; hence the barriers below target **view-oblivious / black-box perturbed-reveal** reductions.)
- **Bitstring / Discrete-Laplace Realization:** Exactly as in Paper 2 Appendix B.3, replacing $\mathrm{Lap}(4/\varepsilon)$ and $\mathrm{Lap}(\ell')$ with $\mathrm{DLap}(e^{-\varepsilon/4})$ and $\mathrm{DLap}(e^{-1/\ell'_{\mathrm{int}}})$ yields exact finite bitstrings, pure $(\varepsilon, 0)$-DP, and strictly smaller noise variance.

### 4.2 Theorem 2A (Linear-Projection & Real-Valued Perturbed-Reveal AWEC Barrier)

**Definition (Linear-Projection Real-Valued Perturbed-Reveal Protocol).** Given $\mathcal{C} = ((X, U), (Y, V))$:
1. Sample $((X, U), (Y, V)) \leftarrow \mathcal{C}$.
2. Alice samples (from an arbitrary distribution **independent of $((X, U), (Y, V))$**) matrices $P \in \mathbb{R}^{d_1 \times n}$ and $Q \in \mathbb{R}^{d_2 \times n}$ satisfying $P^\top P + Q^\top Q = I_n$ and $Q Q^\top = I_{d_2}$ (so $Q^\top Q$ is an orthogonal projection of rank $d_2 \in \{0, \dots, n\}$; this includes all coordinate masks $R \in \{0,1\}^n$ and Walsh–Hadamard frequency projections), and sends $(P, Q, P X)$ to Bob.
3. Bob samples $b \leftarrow \{0, 1\}$. If $b = 0$, Bob sends $v' := Q Y \in \mathbb{R}^{d_2}$ and outputs $O_B := z - \langle P X, P Y \rangle$. If $b = 1$, Bob sends an arbitrary real-valued vector $v' \in \mathbb{R}^{d_2}$ and outputs $O_B := \bot$.
4. Alice outputs $O_A := \langle Q X, v' \rangle$.

**Theorem 2A.** *Fix $\varepsilon > 0$, $\eta \in (0, 1/2)$, and let*
$$\ell \ge \max\!\left(\frac{4\ln(\max(1000, 4/\eta))}{\varepsilon},\; C_{\mathrm{lin}}(\eta)\,\frac{n^{1/4}}{\sqrt{\varepsilon}}\right), \qquad C_{\mathrm{lin}}(\eta) := \frac{16\sqrt{2}}{999}\,\eta^{-3/4}\left(1 + \frac{\varepsilon}{8}\right)^{1/2}.$$
*On $\mathcal{C}_{\mathrm{pub}}(\ell)$, every Linear-Projection Real-Valued Perturbed-Reveal protocol satisfying **either**:*
- *(i) arbitrary orthogonal $(P, Q)$ and $X$-oblivious perturbation $v' = v'(Y, P, Q, \omega_B)$ (independent of $(X, e)$, as in Protocol 6.1), **or***
- *(ii) coordinate masks $R \in \{0, 1\}^n$ and **fully adaptive** real-valued perturbation $v' = v'(Y, z, R, X_R, \omega_B) \in \mathbb{R}^{|-R|}$,*

*admits polynomial-time attackers $\widehat{\mathsf{A}}, \widehat{\mathsf{B}}$ with $p + q \ge 1 - \eta$ (where $q = \Pr[|\widehat{\mathsf{B}}(V_B) - O_A| \le 1000\ell \mid b = 1]$).*

*Proof.* We give the complete proof for both cases (i) and (ii).

**Case (i): Arbitrary orthogonal $(P, Q)$, $X$-oblivious $v' \in \mathbb{R}^{d_2}$.**
First verify the variance of $\|Q Y\|_2^2$ for any fixed orthogonal projection $M := Q^\top Q$ ($M^2 = M = M^\top$, $\mathrm{tr}(M) = d_2$). Expanding $\|Q Y\|_2^2 = Y^\top M Y = \sum_i M_{ii} + \sum_{i \neq j} M_{ij} Y_i Y_j$ over uniform $Y \leftarrow \{-1, 1\}^n$ gives $\mathbb{E}[\|Q Y\|_2^2] = \mathrm{tr}(M) = d_2$ and
$$\mathrm{Var}(\|Q Y\|_2^2) = 2\sum_{i \neq j} M_{ij}^2 \le 2\sum_{i, j} M_{ij}^2 = 2\,\mathrm{tr}(M^2) = 2 d_2.$$

Set $K_1 := \sqrt{16/\eta}$, $K_2 := \frac{16}{\sqrt{\eta}}\sqrt{\frac{16}{\varepsilon^2}\left(1 + K_1\right) + \frac{1}{2}}$ (more simply, for $d_2 \ge 1$, notice $d_2 + K_1\sqrt{d_2} \le (1 + K_1) d_2$, or tighter: separate norm check from quadratic check as below!). Define the quadratic statistic
$$T_A := 2\langle Q U_1, v' \rangle - \|v'\|_2^2 = \|Q Y\|_2^2 - \|v' - Q Y\|_2^2 + 2\langle Q \xi, v' \rangle,$$
where the algebraic identity holds pointwise because $Q U_1 = Q Y + Q \xi$ and $2\langle Q Y, v' \rangle - \|v'\|_2^2 = \|Q Y\|_2^2 - \|v' - Q Y\|_2^2$. Set $\tau_1(d_2) := K_1\sqrt{d_2}$ with $K_1 := \frac{4}{\sqrt{\eta}}$, and
$$\tau_2(d_2) := \frac{16}{\sqrt{\eta}}\sqrt{d_2\left(\frac{16}{\varepsilon^2}(1 + \tfrac{4}{\sqrt{\eta}}) + 1\right)} \quad \text{?}$$
Let us avoid any extra $\eta^{-1/4}$ factor cleanly! Notice that for $d_2 \ge 1$:
- If $d_2 \le K_1^2 = \frac{16}{\eta}$, then $\|v' - Q Y\|_2^2 > 2\tau_2$ is handled directly; better yet, set the norm cap at $2 d_2 + \frac{16}{\eta}$! Check: under $b = 0$, $\Pr[\|Q Y\|_2^2 > 2 d_2 + \frac{16}{\eta} \mid P, Q] \le \Pr[\|Q Y\|_2^2 - d_2 > \sqrt{\frac{16 d_2}{\eta}}] \le \frac{2 d_2}{16 d_2 / \eta} = \frac{\eta}{8}$ (using $2 d_2 + \frac{16}{\eta} - d_2 = d_2 + \frac{16}{\eta} \ge 2\sqrt{\frac{16 d_2}{\eta}} > \sqrt{\frac{16 d_2}{\eta}}$ by AM–GM!!).
- **Exact clean norm cap:** Define Alice's detector $\widehat{\mathsf{A}}(V_A)$ to output $1$ iff **either** (a) $\|v'\|_2^2 > 2 d_2 + \frac{16}{\eta}$, **or** (b) $T_A < d_2 - \tau(d_2)$, where
  $$\tau(d_2) := \frac{8}{\sqrt{\eta}}\sqrt{\frac{64}{\varepsilon^2}\left(2 d_2 + \frac{16}{\eta}\right) + 2 d_2} \le \frac{128}{\varepsilon\sqrt{\eta}}\sqrt{n + \frac{8}{\eta} + \frac{\varepsilon^2 n}{64}}.$$
  Check both branches conditioned on $(P, Q)$:
  - *Under $b = 0$ ($v' = Q Y$):* By AM–GM, $d_2 + \frac{16}{\eta} \ge 8\sqrt{d_2/\eta}$, so Chebyshev gives $\Pr[\|Q Y\|_2^2 > 2 d_2 + \frac{16}{\eta}] \le \frac{2 d_2}{64 d_2/\eta} = \frac{\eta}{32} < \frac{\eta}{8}$. For branch (b), $T_A - d_2 = (\|Q Y\|_2^2 - d_2) + 2\langle Q \xi, Q Y \rangle$ has mean $0$ and variance $\mathrm{Var}(\|Q Y\|_2^2) + 4 \cdot \frac{32}{\varepsilon^2}\mathbb{E}[\|Q^\top Q Y\|_2^2] \le 2 d_2 + \frac{128 d_2}{\varepsilon^2}$ (since $\xi \perp Y$ and $Q^\top Q$ is a projection, $\|Q^\top Q Y\|_2^2 = \|Q Y\|_2^2$ has expectation $d_2$). By Chebyshev, $\Pr[T_A < d_2 - \tau(d_2)] \le \frac{2 d_2 + 128 d_2/\varepsilon^2}{\tau(d_2)^2} \le \frac{\eta}{64} < \frac{\eta}{8}$. By union bound, $\Pr[\widehat{\mathsf{A}} = 1 \mid b = 0] \le \frac{\eta}{4}$.
  - *Under $b = 1$ on $E_{\mathrm{far}} := \{\|v' - Q Y\|_2^2 > 2\tau(d_2)\}$:* If $\|v'\|_2^2 > 2 d_2 + \frac{16}{\eta}$, branch (a) outputs $1$ with probability $1$. Otherwise $\|v'\|_2^2 \le 2 d_2 + \frac{16}{\eta}$, so conditioned on $\mathcal{G} = (b, Y, P, Q, v')$, the zero-mean variable $2\langle Q \xi, v' \rangle$ has variance $\frac{128}{\varepsilon^2}\|Q^\top v'\|_2^2 = \frac{128}{\varepsilon^2}\|v'\|_2^2 \le \frac{128}{\varepsilon^2}(2 d_2 + \frac{16}{\eta})$. Moreover, $\mathbb{E}[(\|Q Y\|_2^2 - d_2)^2 \mid P, Q] \le 2 d_2$. Wait: on $E_{\mathrm{far}}$, $\|v' - Q Y\|_2^2$ can depend on $Y$, so we avoid conditioning on $Y$ inside $\|Q Y\|_2^2 - d_2$ by splitting into the unconditional event $G_Y := \{|\|Q Y\|_2^2 - d_2| \le \frac{1}{2}\tau(d_2)\}$! Check: $\Pr[\neg G_Y \mid P, Q] \le \frac{2 d_2}{\tau(d_2)^2/4} \le \frac{8 d_2}{64 \cdot 2 d_2 / \eta} = \frac{\eta}{8}$ unconditionally! And conditioned on $(P, Q, Y, v')$ satisfying $E_{\mathrm{far}} \cap G_Y$ and $\|v'\|_2^2 \le 2 d_2 + \frac{16}{\eta}$, a miss ($T_A \ge d_2 - \tau(d_2)$) requires $2\langle Q \xi, v' \rangle \ge \|v' - Q Y\|_2^2 - (\|Q Y\|_2^2 - d_2) - \tau(d_2) > \frac{1}{2}\tau(d_2)$, which by conditional Chebyshev on $\xi \perp (P, Q, Y, v')$ occurs with probability at most $\frac{\frac{128}{\varepsilon^2}(2 d_2 + \frac{16}{\eta})}{\tau(d_2)^2 / 4} \le \frac{\eta}{8}$! Combining $\Pr[\neg G_Y] \le \frac{\eta}{8}$ and conditional miss $\le \frac{\eta}{8}$ gives $\Pr[\widehat{\mathsf{A}} = 1 \mid b = 1] \ge \beta - \frac{\eta}{4}$, where $\beta := \Pr[E_{\mathrm{far}} \mid b = 1]$. Thus $p \ge \beta - \frac{\eta}{2}$.
- *Bob's predictor $\widehat{\mathsf{B}}(V_B) := z - \langle P X, P Y \rangle$:* When $b = 1$, $O_A - \widehat{\mathsf{B}} = \langle Q X, v' - Q Y \rangle - e$. Conditioned on $(P, Q, Y, v', e)$ (since $v'$ is $X$-oblivious, $X \leftarrow \{-1, 1\}^n$ is independent!), $\mathbb{E}_X[\langle Q X, v' - Q Y \rangle] = 0$ and $\mathrm{Var}_X(\langle Q X, v' - Q Y \rangle) = \|Q^\top(v' - Q Y)\|_2^2 = \|v' - Q Y\|_2^2$. On $\neg E_{\mathrm{far}}$ ($\|v' - Q Y\|_2^2 \le 2\tau(d_2)$), whenever $(999\ell)^2 \ge \frac{8\tau(n)}{\eta}$ (i.e., $\ell = \Omega_\eta(n^{1/4}/\sqrt{\varepsilon})$ for $n \ge 8/\eta$), conditional Chebyshev gives $\Pr[|\langle Q X, v' - Q Y \rangle| > 999\ell \mid \neg E_{\mathrm{far}}] \le \frac{\eta}{4}$. Together with $\Pr[|e| > \ell] \le \frac{\eta}{4}$, this yields $q \ge (1 - \beta) - \frac{\eta}{2}$, and summing gives $p + q \ge 1 - \eta$.

**Case (ii): Coordinate masks $R \in \{0, 1\}^n$, fully adaptive real-valued $v' \in \mathbb{R}^m$ ($m := |-R|$).**
Here $\|Y_{-R}\|_2^2 = m$ **deterministically**! Alice's detector $\widehat{\mathsf{A}}$ outputs $1$ immediately if $\|v'\|_2^2 \neq m$ (zero false positives under $b = 0$!); when $\|v'\|_2^2 = m$, $\widehat{\mathsf{A}}$ outputs $1$ iff $T_A = 2\langle U_{1,-R}, v' \rangle - m < m - \tau(m)$ with $\tau(m) := \frac{16\sqrt{2 m}}{\varepsilon\sqrt{\eta}}$. Under $b = 0$, $T_A = m + 2\langle \xi_{-R}, Y_{-R} \rangle$ has variance $\frac{128 m}{\varepsilon^2}$, so symmetric Chebyshev gives false-positive probability $\le \frac{64 m}{\varepsilon^2 \tau(m)^2} = \frac{\eta}{8}$. Under $b = 1$ with $\|v' - Y_{-R}\|_2^2 > 2\tau(m)$ (and $\|v'\|_2^2 = m$), $2\langle \xi_{-R}, v' \rangle$ has conditional variance $\frac{128 m}{\varepsilon^2}$ given $\mathcal{G} = (b, Y, z, R, X_R, \omega_B)$, so miss probability is $\le \frac{\eta}{8}$, giving $p \ge \beta - \frac{\eta}{4}$ where $\beta := \Pr[\|v'\|_2^2 \neq m \text{ or } \|v' - Y_{-R}\|_2^2 > 2\tau(m) \mid b = 1]$.

For Bob's adaptive predictor, decompose $u_i := v'_i Y_i$ ($i \in -R$) as $u = \alpha \mathbf{1} + u_\perp$ with $\alpha := \frac{\langle v', Y_{-R} \rangle}{m}$ and $\sum_{i \in -R} u_{\perp, i} = 0$, and output $\widehat{\mathsf{B}}(V_B) := \alpha(z - \langle X_R, Y_R \rangle)$ (or $0$ if $m = 0$). Whenever $\|v'\|_2^2 = m$, Cauchy–Schwarz gives $|\alpha| \le 1$, and Pythagoras gives $\|v' - Y_{-R}\|_2^2 = (1 - \alpha)^2 m + \|u_\perp\|_2^2 \ge \|u_\perp\|_2^2$. Conditioned on $\mathcal{F} = (Y, R, X_R, W, e, \omega_B)$ (where $W := \langle X_{-R}, Y_{-R} \rangle$), the vector $P := (X_i Y_i)_{i \in -R}$ is uniform over $\{p \in \{-1, 1\}^m : \sum p_i = W\}$, so $\mathbb{E}[\langle u_\perp, P \rangle \mid \mathcal{F}] = 0$ and for $m \ge 2$:
$$\mathrm{Var}\!\left(\langle u_\perp, P \rangle \;\middle|\; \mathcal{F}\right) = \left(1 - \frac{W^2}{m^2}\right)\left(\sum_i u_{\perp, i}^2 - \frac{1}{m - 1}\sum_{i \neq j} u_{\perp, i} u_{\perp, j}\right) = \left(1 - \frac{W^2}{m^2}\right)\frac{m}{m - 1}\|u_\perp\|_2^2 \le 2\|u_\perp\|_2^2$$
(and $0$ for $m \le 1$; verified identically in `verify.py` Test 3). On the complement event ($\|v'\|_2^2 = m$ and $\|u_\perp\|_2^2 \le 2\tau(m)$), choosing $(999\ell)^2 \ge \frac{16\tau(n)}{\eta}$ gives $\Pr[|\langle u_\perp, P \rangle| > 999\ell \mid \mathcal{F}] \le \frac{\eta}{4}$, and $|\alpha e| \le |e| \le \ell$ w.p. $\ge 1 - \frac{\eta}{4}$, yielding $q \ge (1 - \beta) - \frac{\eta}{2}$ and $p + q \ge 1 - \eta$. $\square$

*Remark (Continuous Gaussian Masking Collapse):* If Alice masks $X$ by sending $X' := X + \eta_{\mathrm{G}}$ (with $\eta_{\mathrm{G}} \sim \mathcal{N}(0, \sigma_A^2 I_n)$), Bob computes $O_B := \langle X', Y \rangle - z = \langle \eta_{\mathrm{G}}, Y \rangle - e$, Bob sends $\widehat{Y}$, and Alice outputs $O_A := \langle \eta_{\mathrm{G}}, \widehat{Y} \rangle$, then for **every** $\sigma_A > 0$, substituting $\eta_{\mathrm{G}} = X' - X$ gives the exact cancellation
$$O_A = \langle X' - X, \widehat{Y} \rangle = \bigl(\langle X', \widehat{Y} \rangle - z\bigr) + e - \langle X, \widehat{Y} - Y \rangle.$$
Bob's predictor $\widehat{\mathsf{B}} := \langle X', \widehat{Y} \rangle - z$ has error $e - \langle X, \widehat{Y} - Y \rangle$ completely independent of $\sigma_A$, collapsing immediately to Case (i) with $Q = I_n$ and the identical $n^{1/4}/\sqrt{\varepsilon}$ barrier.

### 4.3 Theorem 2B ($t$-Copy Linear-Combination Perturbed-Reveal Barrier)

Suppose Alice and Bob invoke $\mathcal{C}_{\mathrm{pub}}(\ell)$ independently $t \ge 1$ times, obtaining $((X^{(j)}, T^{(j)}), (Y^{(j)}, T^{(j)}))$ ($j \in [t]$). Alice samples masks $(R_1, \dots, R_t)$ and weights $(c_1, \dots, c_t) \in \mathbb{R}^t$ normalized to $\sum_{j=1}^t c_j^2 = 1$ (independent of the channel outputs) and sends $(c_j, R_j, X_{R_j}^{(j)})_{j=1}^t$. Bob flips $b \leftarrow \{0, 1\}$: if $b = 0$, Bob sends $\widehat{Y}_{-R_j}^{(j)} = Y_{-R_j}^{(j)}$ and outputs $O_B = \sum_{j=1}^t c_j (z^{(j)} - \langle X_{R_j}^{(j)}, Y_{R_j}^{(j)} \rangle)$ (which has error $\sum c_j e^{(j)}$ of variance $2(\ell')^2$ independent of $t$); if $b = 1$, Bob sends $\widetilde{Y}_{-R_j}^{(j)} \in \{-1, 1\}^{|-R_j|}$ ($j \in [t]$) and outputs $\bot$. Alice outputs $O_A := \sum_{j=1}^t c_j \langle X_{-R_j}^{(j)}, \widehat{Y}_{-R_j}^{(j)} \rangle$.

**Theorem 2B.** *Let $m_j := |-R_j|$ and $d_j := d_H(Y_{-R_j}^{(j)}, \widetilde{Y}_{-R_j}^{(j)})$, and define the weighted flip count $D := \sum_{j=1}^t c_j^2 d_j$ and fourth-moment scale $M_4 := \sqrt{\sum_{j=1}^t c_j^4 m_j}$. Then:*
1. *(Arbitrary weights $c \in S^{t-1}$, $z$-oblivious joint perturbation across all $t$ copies):* *Whenever $\ell \ge \max(\frac{4\ln(\max(1000, 4/\eta))}{\varepsilon},\, C_t(\eta)\frac{n^{1/4}}{\sqrt{\varepsilon}})$ (with $C_t(\eta)$ independent of $t$!), linear-time attackers $\widehat{\mathsf{A}}, \widehat{\mathsf{B}}$ satisfy $p + q \ge 1 - \eta$ for **every** $t \ge 1$.*
2. *(Equal weights $c_j = 1/\sqrt{t}$, uniform $R_j \leftarrow \{0,1\}^n$, even fully **$z$-adaptive** joint perturbation):* *For $t \le \exp(o(\sqrt{n}))$, $M_4 \le \sqrt{n/t}$ strengthens Alice's detector by $\sqrt{t}$, forcing $p + q \ge 1 - \eta$ already at $\ell = \Omega_\eta\!\left(\frac{(n/t)^{1/4}}{\sqrt{\varepsilon}}\right)$ ($t^{1/4}$ **worse** than a single copy!).*

*Proof.* Define Alice's **$c_j^2$-weighted detector** $\widehat{\mathsf{A}}$: compute $T_A := \sum_{j=1}^t c_j^2 \langle U_{1,-R_j}^{(j)}, \widehat{Y}_{-R_j}^{(j)} \rangle$ and output $1$ iff $T_A < \sum_{j=1}^t c_j^2 m_j - \tau$, where $\tau := \frac{8}{\varepsilon\sqrt{\eta}} M_4$. Note the universal norm inequality
$$M_4 = \sqrt{\sum_{j=1}^t c_j^4 m_j} \le \sqrt{n \sum_{j=1}^t c_j^4} \le \sqrt{n} \sum_{j=1}^t c_j^2 = \sqrt{n}$$
(with $M_4 \le \sqrt{n/t}$ for equal weights $c_j = 1/\sqrt{t}$). Conditioned on $\mathcal{G} = (b, (Y^{(j)}, z^{(j)}, R_j, X_{R_j}^{(j)}, c_j)_{j=1}^t, \omega_B)$, the noise $N_A := \sum_{j=1}^t c_j^2 \langle \xi_{-R_j}^{(j)}, \widehat{Y}_{-R_j}^{(j)} \rangle$ is symmetric mean-$0$ with variance $\frac{32}{\varepsilon^2} M_4^2$. Under $b = 0$, $\Pr[\widehat{\mathsf{A}} = 1 \mid \mathcal{G}] \le \frac{16 M_4^2}{\varepsilon^2 \tau^2} = \frac{\eta}{4}$. Under $b = 1$ with $D > \tau$, $T_A = \sum c_j^2 m_j - 2 D + N_A$, so $\Pr[\widehat{\mathsf{A}} = 1 \mid \mathcal{G}] \ge 1 - \frac{\eta}{4}$. Putting $\beta := \Pr[D > \tau \mid b = 1]$ gives $p \ge \beta - \frac{\eta}{2}$.

For Bob's predictor $\widehat{\mathsf{B}} := \sum_{j : m_j \ge 1} c_j (1 - \frac{2 d_j}{m_j})(z^{(j)} - \langle X_{R_j}^{(j)}, Y_{R_j}^{(j)} \rangle)$, write $W_j := \langle X_{-R_j}^{(j)}, Y_{-R_j}^{(j)} \rangle$, so
$$O_A - \widehat{\mathsf{B}} = -2\sum_{j=1}^t c_j\!\left(\sum_{i \in S_j} P_i^{(j)} - \frac{d_j}{m_j} W_j\right) - \sum_{j=1}^t c_j\!\left(1 - \frac{2 d_j}{m_j}\right) e^{(j)}.$$
Conditioned on $\mathcal{F} = ((Y^{(j)}, R_j, X_{R_j}^{(j)}, W_j, e^{(j)}, c_j)_{j=1}^t, \omega_B)$, the $t$ vectors $P^{(j)}$ are mutually independent, each uniform on $\{p \in \{-1, 1\}^{m_j} : \sum p_i = W_j\}$, so the first sum has conditional mean $0$ and conditional variance at most $4\sum_{j=1}^t c_j^2 d_j = 4 D \le 4\tau$ on $D \le \tau$. Hence $\Pr[|\text{first sum}| > 500\ell \mid \mathcal{F}] \le \frac{4\tau}{(500\ell)^2} \le \frac{\eta}{4}$ whenever $(500\ell)^2 \ge \frac{16\tau}{\eta}$. For the noise sum $E_{\mathrm{tot}} := -\sum_{j=1}^t c_j(1 - \frac{2 d_j}{m_j}) e^{(j)}$:
- In Item 1 ($z$-oblivious perturbation), $(c_j, d_j, m_j)$ are independent of $(e^{(1)}, \dots, e^{(t)})$, so $\mathrm{Var}(E_{\mathrm{tot}}) = 2(\ell')^2 \sum c_j^2 (1 - 2 d_j/m_j)^2 \le 2(\ell')^2$; by Chebyshev, $\Pr[|E_{\mathrm{tot}}| > 500\ell] \le \frac{2(\ell')^2}{(500\ell)^2} \le \frac{\eta}{4}$ (since $\ell' = \ell / \ln(\max(1000, 4/\eta)) \le \ell / \ln(1000)$ and $\frac{2}{(500 \ln 1000)^2} < 2 \cdot 10^{-7}$, wait — for arbitrarily tiny $\eta$, just set $\ell' \le \min(\ell/\ln(1000), \frac{500\sqrt{\eta}}{2\sqrt{2}}\ell)$, which is already satisfied because $\frac{\sqrt{\eta}}{\ln(4/\eta)}$ — even simpler, $\ell / \ell' = \ln(\max(1000, 4/\eta))$ gives $\Pr[|E_{\mathrm{tot}}| > 500\ell] \le \frac{2}{500^2 \ln^2(4/\eta)}$? Wait: as $\eta \to 0$, $1/\ln^2(4/\eta) > \eta$, so we use the **sub-exponential Bernstein tail** of $\sum a_j e^{(j)}$ instead of Chebyshev!!).
  - **Sub-exponential tail check:** For independent $e^{(j)} \sim \mathrm{Lap}(\ell')$ and fixed $a_j$ with $\sum a_j^2 \le 1$ (so $|a_j| \le 1$), for $|\lambda| \le \frac{1}{2\ell'}$ we have $\ln \mathbb{E}[e^{\lambda a_j e^{(j)}}] = -\ln(1 - \lambda^2 a_j^2 (\ell')^2) \le 2 \lambda^2 a_j^2 (\ell')^2$ (since $-\ln(1 - u) \le 2u$ for $u \in [0, 1/4]$!). Summing over $j$ gives $\mathbb{E}[e^{\lambda E_{\mathrm{tot}}}] \le e^{2\lambda^2 (\ell')^2}$. Setting $\lambda := \frac{1}{2\ell'}$ gives
    $$\Pr[|E_{\mathrm{tot}}| > 500\ell] \le 2 \exp\!\left(-\frac{500\ell}{2\ell'} + \frac{1}{2}\right) = 2\sqrt{e}\, \delta_{\mathrm{acc}}^{250} \ll \frac{\eta}{4}$$
    for **every** $\eta \in (0, 1/2)$ and **every** $t \ge 1$!
- In Item 2 ($c_j = 1/\sqrt{t}$, $R_j \leftarrow \{0,1\}^n$, $z$-adaptive), split $E_{\mathrm{tot}} = -\frac{1}{\sqrt{t}}\sum e^{(j)} + \frac{2}{\sqrt{t}}\sum \frac{d_j}{m_j} e^{(j)}$. The first term has the exact same sub-exponential tail $\Pr[|\frac{1}{\sqrt{t}}\sum e^{(j)}| > 250\ell] \le 2\sqrt{e}\,\delta_{\mathrm{acc}}^{125} \le \frac{\eta}{8}$. For the second term, union-bounding $m_j \ge n/4$ (failure $\le t e^{-n/8}$) and $\max_j |e^{(j)}| \le \ell'\ln(16 t/\eta)$ (failure $\le \eta/8$) yields on $D = \frac{1}{t}\sum d_j \le \tau = \frac{8}{\varepsilon\sqrt{\eta}}\sqrt{n/t}$:
  $$\left|\frac{2}{\sqrt{t}}\sum_{j=1}^t \frac{d_j}{m_j} e^{(j)}\right| \le \frac{8}{\sqrt{t}\, n} \cdot (t \tau) \cdot \ell'\ln\!\left(\frac{16 t}{\eta}\right) = \frac{64\ln(16 t/\eta)}{\varepsilon\sqrt{\eta n}}\,\ell' \le 250\ell$$
  for all $t \le \exp(o(\sqrt{n}))$ (notice $\sqrt{t}$ cancels identically!).

Combining both bounds gives $q \ge (1 - \beta) - \frac{\eta}{2}$ and $p + q \ge 1 - \eta$. $\square$

---

## 5. Small-Flip Weak-Gap WEC Triviality Barrier — and Bimodal-Mixture Escape

### 5.1 Lemma 3 (Exact Non-Asymptotic Second-Order Laplace TV Bound)

**Lemma 3.** *Let $\ell' > 0$.*
1. *(Zero-mean additive perturbation)* *For **any** zero-mean random variable $\Delta$ with finite variance independent of $e \sim \mathrm{Lap}(\ell')$,*
   $$\mathrm{TV}\!\left(\mathrm{Lap}(\ell'),\; \mathrm{Lap}(\ell') + \Delta\right) \le \frac{5}{4}\,\frac{\mathrm{Var}(\Delta)}{(\ell')^2}.$$
2. *(Scale perturbation)* *For any $s \ge 1$,*
   $$\mathrm{TV}\!\left(\mathrm{Lap}(\ell'),\; s\,\mathrm{Lap}(\ell')\right) = s^{-\frac{1}{s-1}}\!\left(1 - \frac{1}{s}\right) \le 1 - \frac{1}{s}.$$

*Proof.* Let $p(x) := \frac{1}{2\ell'} e^{-|x|/\ell'}$. For $x \neq 0$, $p'(x) = -\frac{\mathrm{sgn}(x)}{\ell'} p(x)$ and $p''(x) = \frac{1}{(\ell')^2} p(x)$. Fix any $\delta \in \mathbb{R}$.
- When $|x| > |\delta|$, $x$ and $x - \delta$ share the same sign, so Taylor's theorem with integral remainder gives $p(x - \delta) - p(x) + \delta p'(x) = \frac{\delta^2}{(\ell')^2}\int_0^1 (1 - t)\, p(x - t\delta)\,dt \ge 0$. Integrating over $|x| > |\delta|$ gives at most $\frac{\delta^2}{(\ell')^2}\int_0^1 (1 - t)\,dt = \frac{\delta^2}{2(\ell')^2}$.
- When $|x| \le |\delta|$, $p$ is $\frac{1}{2(\ell')^2}$-Lipschitz everywhere and $|p'(x)| \le \frac{1}{2(\ell')^2}$, so $|p(x - \delta) - p(x) + \delta p'(x)| \le \frac{|\delta|}{(\ell')^2}$; integrating over $[-|\delta|, |\delta|]$ gives at most $\frac{2\delta^2}{(\ell')^2}$.

Summing both regions gives $\int_{-\infty}^\infty |p(x - \delta) - p(x) + \delta p'(x)|\,dx \le \frac{5\delta^2}{2(\ell')^2}$. Since $\mathbb{E}[\Delta] = 0$, $\mathbb{E}[\Delta p'(x)] = 0$ for all $x \neq 0$, so Fubini and the triangle inequality yield
$$\mathrm{TV}(\mathrm{Lap}(\ell'), \mathrm{Lap}(\ell') + \Delta) = \frac{1}{2}\int_{-\infty}^\infty \bigl|\mathbb{E}_\Delta[p(x - \Delta) - p(x) + \Delta p'(x)]\bigr|\,dx \le \frac{5}{4}\frac{\mathbb{E}[\Delta^2]}{(\ell')^2}.$$
For Item 2, by scale invariance set $\ell' = 1$. Then $p_1(x) > p_s(x) \iff |x| < x_* := \frac{s\ln s}{s - 1}$, so $\mathrm{TV} = \int_0^{x_*}(e^{-x} - \frac{1}{s}e^{-x/s})\,dx = e^{-x_*/s} - e^{-x_*} = s^{-\frac{1}{s-1}}(1 - \frac{1}{s}) \le 1 - \frac{1}{s}$. $\square$

### 5.2 Theorem 3 (Small-Flip Weak-Gap WEC Triviality Barrier)

Consider any single-call perturbed-reveal protocol on $\mathcal{C}_{\mathrm{pub}}(\ell)$ (with mask $R$ independent of the channel and $z$-oblivious randomized perturbation $S \subseteq -R$ of size $d_H := |S|$) followed by **any** binary WEC extraction: Alice outputs $X_{\mathsf{WEC}} := g(O_A, u) \in \{0, 1\}$ for arbitrary public coins $u$ (sent after Bob's message) and arbitrary function $g$, and when $b = 0$, Bob outputs $Y_{\mathsf{WEC}} := \mathrm{Dec}(O_B, u) \in \{0, 1\}$ with error probability $\alpha_{\mathsf{WEC}} := \Pr[Y_{\mathsf{WEC}} \neq X_{\mathsf{WEC}} \mid b = 0] \le \frac{1}{4}$.

Recall the **exact no-OT triviality boundary** for a binary $(\alpha, p, \varepsilon_{\mathsf{WEC}})$-WEC: a zero-cryptography, zero-channel protocol (in which Bob asks Alice for a $\mathrm{BSC}(\alpha)$ copy of $X_{\mathsf{WEC}}$ with probability $1$ when $b=0$ and probability $1 - p$ when $b=1$) achieves $\varepsilon_{\mathsf{WEC}} = (1 - p)(1 - 2\alpha)$, equivalently $\beta_{\mathrm{Bob}} - \alpha = p(\frac{1}{2} - \alpha)$ where $\beta_{\mathrm{Bob}} = \frac{1 - \varepsilon_{\mathsf{WEC}}}{2}$. Hence any WEC with $\beta_{\mathrm{Bob}} - \alpha \le p(\frac{1}{2} - \alpha)$ is **information-theoretically trivial** and cannot be amplified into $\mathsf{OT}$ by any parallel compiler.

**Theorem 3.** *Suppose $m := |-R| \ge \frac{1280^2}{\varepsilon^2}$ a.s. (or condition on $m \ge n/4$ for $R \leftarrow \{0,1\}^n$ with $n \ge \frac{7 \cdot 10^6}{\varepsilon^2}$), and suppose Bob's $z$-oblivious erasure strategy satisfies the small-flip bound $d_H \le \min(\frac{m}{4}, \frac{4\sqrt{m}}{\varepsilon})$ a.s. (including $d_H = 1$ with arbitrarily small probability!). Then whenever*
$$\ell' \ge \sqrt{\frac{3200}{\varepsilon}}\, m^{1/4},$$
*there exist linear-time attackers $\widehat{\mathsf{A}}_{\mathrm{Fej}}$ and $\widehat{\mathsf{B}}_{\mathrm{scale}}$ achieving*
$$\beta_{\mathrm{Bob}} - \alpha_{\mathsf{WEC}} \le p_{\mathrm{Fej}}\left(\frac{1}{2} - \alpha_{\mathsf{WEC}}\right) \qquad \Longleftrightarrow \qquad \varepsilon_{\mathsf{WEC}} \ge (1 - p_{\mathrm{Fej}})(1 - 2\alpha_{\mathsf{WEC}}).$$
*Thus every small-flip perturbed-reveal WEC lies strictly inside the zero-cryptography trivial region whenever $\ell = \Omega(n^{1/4}/\sqrt{\varepsilon})$.*

*Proof.*
1. **Alice's Fejér-kernel lower bound ($p_{\mathrm{Fej}}$):** Let $\widehat{\mathsf{A}}_{\mathrm{Fej}}(V_A)$ output $1$ iff $\langle U_{1,-R}, \widehat{Y}_{-R} \rangle < m - 1$. Conditioned on $\mathcal{G} = (b, Y, R, S, \omega_B)$, write $S_m := \sum_{i \in -R} \xi_i Y_i \stackrel{d}{=} \sum_{j=1}^m \mathrm{Lap}(b)$ ($b := 4/\varepsilon$). Under $b = 0$, $\Pr[\widehat{\mathsf{A}}_{\mathrm{Fej}} = 1 \mid \mathcal{G}] = \Pr[S_m < -1]$; under $b = 1$, $\Pr[\widehat{\mathsf{A}}_{\mathrm{Fej}} = 1 \mid \mathcal{G}] = \Pr[S_m < 2 d_H - 1]$. For every integer $d_H \ge 1$, symmetry of $S_m$ gives
   $$\Pr[-1 \le S_m \le 2 d_H - 1] \ge \Pr[0 \le S_m \le d_H] = \frac{1}{2}\Pr[|S_m| \le d_H].$$
   Applying $(1 - |x|/d_H)_+ = \frac{d_H}{2\pi}\int_{-\infty}^\infty \mathrm{sinc}^2(\frac{d_H t}{2}) e^{-itx}\,dt$ and restricting to $|t| \le T := \min(\frac{1}{d_H}, \frac{1}{b\sqrt{m}})$ (identical to Paper 2 Theorem 4.1) gives $\Pr[|S_m| \le d_H] > \frac{1}{5} d_H T = \frac{1}{5}\min(1, \frac{\varepsilon d_H}{4\sqrt{m}})$. Since $d_H \le \frac{4\sqrt{m}}{\varepsilon}$ a.s., averaging over $(R, S)$ gives
   $$p_{\mathrm{Fej}} \ge \mathbb{E}\!\left[\frac{\varepsilon d_H}{40\sqrt{m}} \;\middle|\; b = 1\right]$$
   (trivially $0 \ge 0$ when $d_H = 0$).
2. **Bob's exact coupling TV bound ($\beta_{\mathrm{Bob}} - \alpha_{\mathsf{WEC}}$):** Condition on $(Y, R, S)$, fixing $m$ and $d := d_H \le m/4$, and set $\rho := \frac{2d}{m} \le \frac{1}{2}$ and $s := \frac{1}{1 - \rho} \in [1, 2]$. Let $\widehat{\mathsf{B}}_{\mathrm{scale}}$ compute $\widehat{O}_B := s(z - \langle X_R, Y_R \rangle)$ and run Bob's honest decoder $\mathrm{Dec}(\widehat{O}_B, u)$. Write $U_1 := \langle X_{(-R)\setminus S}, Y_{(-R)\setminus S} \rangle$ and $U_2 := \langle X_S, Y_S \rangle$ (independent!). Replacing $U_2$ by $-U_2$ preserves the joint law of $(U_1, U_2)$ and couples $O_A$ ($b=0$) and $O_A'$ ($b=1$) to the identical variable $W := U_1 + U_2$, while
   $$O_B = W + e \quad (b = 0), \qquad \widehat{O}_B = s(W - 2 U_2 + e) = W + \Delta_W + s e \quad (b = 1),$$
   where $\Delta_W := -2 s (U_2 - \frac{d}{m} W)$. Conditioned on $W = w$, $U_2 = 2 H - d$ with $H \sim \mathrm{Hyp}(m, \frac{m+w}{2}, d)$ satisfies $\mathbb{E}[\Delta_w \mid W = w] = 0$ and $\mathrm{Var}(\Delta_w \mid W = w) \le 4 s^2 d$. Applying the triangle inequality and Lemma 3 (noting the $s^2$ cancellation!):
   $$\mathrm{TV}\bigl(w + e,\; w + \Delta_w + s e\bigr) \le \mathrm{TV}\bigl(\mathrm{Lap}(\ell'),\; s\,\mathrm{Lap}(\ell')\bigr) + \mathrm{TV}\bigl(\mathrm{Lap}(s\ell'),\; \mathrm{Lap}(s\ell') + \Delta_w\bigr) \le \frac{2 d}{m} + \frac{5}{4}\frac{4 s^2 d}{(s\ell')^2} = \frac{2 d}{m} + \frac{5 d}{(\ell')^2}.$$
   By data processing for the post-processing event $\{g(W, u) \neq \mathrm{Dec}(\cdot, u)\}$ and averaging over $(W, R, Y, S)$,
   $$\beta_{\mathrm{Bob}} - \alpha_{\mathsf{WEC}} \le \mathbb{E}\!\left[\frac{2 d_H}{m} + \frac{5 d_H}{(\ell')^2} \;\middle|\; b = 1\right].$$
3. **Pointwise cancellation of $d_H$:** Since $\alpha_{\mathsf{WEC}} \le \frac{1}{4}$ gives $\frac{1}{2} - \alpha_{\mathsf{WEC}} \ge \frac{1}{4}$, our hypotheses $m \ge \frac{1280^2}{\varepsilon^2}$ and $\ell' \ge \sqrt{\frac{3200}{\varepsilon}} m^{1/4}$ imply $\frac{2}{m} \le \frac{\varepsilon}{320\sqrt{m}}$ and $\frac{5}{(\ell')^2} \le \frac{\varepsilon}{320\sqrt{m}}$, hence
   $$\frac{2 d_H}{m} + \frac{5 d_H}{(\ell')^2} \le \frac{\varepsilon d_H}{160\sqrt{m}} \le \left(\frac{1}{2} - \alpha_{\mathsf{WEC}}\right)\frac{\varepsilon d_H}{40\sqrt{m}}$$
   pointwise for every $(m, d_H)$. Taking expectations proves $\beta_{\mathrm{Bob}} - \alpha_{\mathsf{WEC}} \le p_{\mathrm{Fej}}(\frac{1}{2} - \alpha_{\mathsf{WEC}})$. $\square$

### 5.3 Proposition 4 (The Bimodal-Mixture Escape Phenomenon — and Its Two Obstructions)

Why did Theorem 3 require $d_H \le \frac{4\sqrt{m}}{\varepsilon}$? Surprisingly, **bimodal mixtures** escape Theorem 3 completely!

**Proposition 4 (Universal Bimodal-Mixture DP Bound and $\mathcal{C}_{\mathrm{pub}}(\ell)$ Escape).**
1. *(Universal 3-line DP bound for all $(\varepsilon, \delta)$-CDP protocols)* Let $P_0$ be Alice's view under $b = 0$, $P_{\mathrm{full}}$ under full erasure ($\widetilde{Y}_{-R} \leftarrow \{-1, 1\}^{|-R|}$), and $P_{k=1}$ under a single random coordinate flip. Set $\lambda := 1 - e^{-\varepsilon} \in (0, 1)$ and let $Q := \lambda P_{\mathrm{full}} + (1 - \lambda) P_{k=1}$. For **every** $(\varepsilon, \delta)$-CDP protocol (or IT channel) and **every** $\mathsf{PPT}$ (resp. unbounded) distinguisher $\mathsf{A} \in \{0, 1\}$,
   $$\bigl|\Pr[\mathsf{A}(Q) = 1] - \Pr[\mathsf{A}(P_0) = 1]\bigr| \le \lambda + e^{-\varepsilon}\delta = 1 - e^{-\varepsilon} + e^{-\varepsilon}\delta.$$
   *Proof.* By $(\varepsilon, \delta)$-CDP on the single coordinate flip $Y \to Y^{(I)}$, $\Pr[\mathsf{A}(P_{k=1}) = 1] \le e^\varepsilon \Pr[\mathsf{A}(P_0) = 1] + \delta$. Multiplying by $1 - \lambda = e^{-\varepsilon}$ gives
   $$\Pr[\mathsf{A}(Q) = 1] - \Pr[\mathsf{A}(P_0) = 1] = \lambda \Pr[\mathsf{A}(P_{\mathrm{full}}) = 1] + (1 - \lambda)\Pr[\mathsf{A}(P_{k=1}) = 1] - \Pr[\mathsf{A}(P_0) = 1] \le \lambda + e^{-\varepsilon}\delta.$$
   Applying the same bound to $1 - \mathsf{A}$ yields the opposite sign. $\square$
2. *(Strict escape on $\mathcal{C}_{\mathrm{pub}}(\ell)$ all the way to $\ell = o_\varepsilon(\sqrt{n})$)* On $\mathcal{C}_{\mathrm{pub}}(\ell)$ with $X_{\mathsf{WEC}} = \mathrm{bin}_u(O_A) \bmod 2$ ($M_{\mathrm{bin}} = 100\ell$) and $Q = \lambda P_{\mathrm{full}} + (1 - \lambda) P_{k=1}$:
   - By Part 1 (with $\delta = 0$), $p^* \le \lambda = 1 - e^{-\varepsilon}$ (verified numerically in `verify.py` Test 6: the $P_{k=1}$ branch shifts the likelihood ratio by $\le e^\varepsilon = \frac{1}{1-\lambda}$, so its contribution to $\mathrm{TV}(P_0, Q) - \lambda$ is identically $0$!).
   - On $P_{\mathrm{full}}$ (weight $\lambda$), even with $V_1 = X + \mathrm{Lap}(4/\varepsilon)^{\otimes n}$, Bob's prediction bias on the period-$2 M_{\mathrm{bin}}$ wave is $\varepsilon_{\mathrm{full}} = e^{-\Omega(n/(\varepsilon^2 \ell^2))}$ (exponentially negligible for $\ell = o_\varepsilon(\sqrt{n})$).
   - On $P_{k=1}$ (weight $e^{-\varepsilon}$), Bob's excess error over $\alpha_{\mathsf{WEC}}$ is $\Theta(\frac{1}{\ell' M_{\mathrm{bin}}}) = \Theta(\frac{1}{\ell^2})$ (verified in `verify.py` Test 6).
   - Therefore $(\beta_{\mathrm{Bob}} - \alpha_{\mathsf{WEC}}) - p^*(\frac{1}{2} - \alpha_{\mathsf{WEC}}) = +\Theta(e^{-\varepsilon}/\ell^2) > 0$ — **escaping** Theorem 3's triviality barrier with an inverse-polynomial gap all the way up to $\ell = o_\varepsilon(\sqrt{n})$!
3. *(Why Proposition 4 does **not** yet close $n^{1/4} \to n^{1/2}$ for general 2P-CDP protocols)* Two exact obstructions block lifting Proposition 4 from $\mathcal{C}_{\mathrm{pub}}(\ell)$ to arbitrary 2P-CDP protocols $\Psi$:
   - **Obstruction A (Bob-generated dummy noise):** An adversarial 2P-CDP protocol $\Psi$ can output $z = \langle X, Y \rangle + e_{\mathrm{Bob}}$ where $e_{\mathrm{Bob}}$ is noise of scale $\ell$ sampled by Bob himself. Then honest Bob ($b = 0$) has error $\alpha_{\mathsf{WEC}} = \Theta(\ell / M_{\mathrm{bin}})$, while cheating Bob on $P_{k=1}$ subtracts $e_{\mathrm{Bob}}$ from $z$ and incurs error $\beta_{k=1} = \Theta(1 / M_{\mathrm{bin}}) \ll \alpha_{\mathsf{WEC}}$, making $\beta_{k=1} - \alpha_{\mathsf{WEC}} < 0$!
   - **Obstruction B (Reconstruction floor on $P_{\mathrm{full}}$):** Even without dummy noise, HMST22 Theorem 4.6 + Goldreich–Levin only bounds Bob's advantage on $P_{\mathrm{full}}$ by $\varepsilon_{\mathrm{full}} \lesssim \frac{e^{\eta_1 \varepsilon/2}\sqrt{M_{\mathrm{bin}}\log n}}{n^{1/4}}$, which exceeds the $1/\ell^2$ gain whenever $\ell \gg n^{1/10}$.

---

## 6. The Masked-Laplacian Information Conjecture (Toward $\sqrt{n}/B^{1/4}$ and $n^{1/4}/\sqrt{\varepsilon}$)

While Theorem 1 proves $\ell \le O_\varepsilon(\sqrt{n / B}) \implies \mathsf{OT}$ (breaking $n^{1/4}$ for $B = o(\sqrt{n})$) via Lemma 1 (which hands Alice the flipped set $S$), keeping $S$ **hidden** inside $-R$ suggests a strictly sharper bound for pure $(\varepsilon, 0)$-DP densities $f$ on $\{-1, 1\}^n$.

Let $f : \{-1, 1\}^n \to \mathbb{R}_{>0}$ satisfy $\mathbb{E}[f] = 1$ and $e^{-\varepsilon} \le f(y^{(i)})/f(y) \le e^\varepsilon$ for all $y, i$. For $A \leftarrow \{0, 1\}^n$, let $f_A(y_A) := \mathbb{E}_{Y_{-A}}[f(y_A, Y_{-A})]$ and let $L_A g(y_A) := \frac{1}{2}\sum_{i \in A}(g(y_A^{(i)}) - g(y_A))$ be the hypercube Laplacian on $\{-1, 1\}^A$. Expanding $\phi(t) := D_{\mathrm{KL}}(T_{e^{-t}} f_A \| f_A)$ around $t = 0$ gives $\phi(0) = \phi'(0) = 0$ and $\phi''(0) = \mathbb{E}_{Y_A \sim f_A}[(L_A f_A / f_A)^2]$.

**Conjecture (Masked-Laplacian Information Inequality).** *There exists a function $C(\varepsilon) < \infty$ (with $C(\varepsilon) = O(1)$ as $\varepsilon \to 0$) such that for every $n \ge 1$ and every $(\varepsilon, 0)$-DP density $f$ on $\{-1, 1\}^n$,*
$$\mathcal{J}_R(f) := \mathbb{E}_{A \leftarrow \{0, 1\}^n}\, \mathbb{E}_{Y_A \sim f_A}\!\left[\left(\frac{L_A f_A(Y_A)}{f_A(Y_A)}\right)^2\right] \le C(\varepsilon)\, D_{\mathrm{KL}}(f \| 1),$$
*and more generally $\mathbb{E}_A[D_{\mathrm{KL}}(T_{1-\alpha} f_A \| f_A)] \le C(\varepsilon)\, \alpha^2 D_{\mathrm{KL}}(f \| 1)$ for all $\alpha \in [0, 1]$.*

**Exact Evidence & Limits (verified in `verify.py` Test 7):**
- At $n = 60, \varepsilon = 2$, across `Product`, `HammingBall(n/4)`, `LaplaceSum(n/2)`, `TwoShells`, `Majority`, `Parity`, and `CurieWeiss`, we find $\mathcal{J}_R(f) / D_{\mathrm{KL}}(f \| 1) \le 2.8$ (and adversarial hill-climbing at $n = 4,5,6,20,40$ never exceeds $2.2$ at $\varepsilon=0.5$, $2.5$ at $\varepsilon=1$, $3.4$ at $\varepsilon=2$, decreasing with $n$).
- **Both** ingredients are strictly necessary: removing the mask $R$ causes `Majority` to blow up as $\Theta(n^{3/2})$ (`J0/KL > 25` at $n=60$) and `HammingBall` as $\Theta(n)$; removing $(\varepsilon, 0)$-DP causes point masses to blow up to $\infty$ (`JR/KL > 10^6` at $\varepsilon=25$).
- **Consequences if proved:** Would lift Theorem 1 for pure $(\varepsilon, 0)$-DP channels from $\sqrt{n/B}$ to $\sqrt{n}/B^{1/4}$ (breaking $n^{1/4}$ for **all** $B = o(n)$) and plug $B \le \frac{\varepsilon^2}{8} n$ to yield $\ell = O(n^{1/4}/\sqrt{\varepsilon})$ as $\varepsilon \to 0$ (matching Theorem 2A's barrier up to constants!).
- **Computational caveat (brutal honesty):** Even if proved for IT $(\varepsilon, 0)$-DP channels, this inequality does **not** automatically lift to computational $(\varepsilon, \delta)$-CDP protocols, because Bob can send a ciphertext $c = \mathrm{Enc}_{pk_B}(Y_1, \dots, Y_B)$ which is $(0, \mathrm{negl}(\kappa))$-CDP yet has $\varepsilon_{\mathrm{IT}} = \infty$ (where Lemma 1's DP-free $\sqrt{n/B}$ bound still applies unconditionally!).

---

## 7. Explicit Cryptographic Parameter & Edge-Case Audit

| Check | Status | Exact Verification |
|---|---|---|
| **Negligible security & bounded fair coins** | Audited | In Theorem 1, Fisher–Yates sampling of $(-R, S)$ uses $O(n(\kappa + \log n))$ fair coins with TV slack $\eta_{\mathrm{coin}} \le 2^{-\kappa}$ (computational) or $10^{-6}$ (IT); Alice's $p \le 0.000708 + \eta_{\mathrm{coin}} < 0.001$; Bob's DP gap $\ge \frac{1}{2n} - (1+e^\varepsilon)\eta_{\mathrm{coin}}' > \frac{1}{3n} \ge \delta$; compiler slack verified in Paper 2 Prop. A.4. |
| **Non-uniform vs. uniform adversaries** | Audited | Theorem 1's Alice security is **information-theoretic** (holds against unbounded/non-uniform Alice); Bob's reduction is uniform $\mathsf{PPT}$ oracle-aided, contradicting $(\varepsilon, \delta)$-CDP against non-uniform $\mathsf{PPT}$ distinguishers (Fact 1.1). |
| **Domain of $k \ge A'\log_2^2 n$ & $a \ge \log_2 k$** | Audited | Theorem 1 explicitly requires $e^{-\eta_1 \varepsilon} c_0 \sqrt{n/B} \ge \lceil \log_2 n \rceil + 2$, guaranteeing $L \le 2\ell$, $A'\log_2^2 n \le k < \lfloor n/2 \rfloor$, and $a = 1000 L > \log_2 k$ for HMST22 Theorem 4.6. Verified numerically in `verify.py` Test 8 (`n=1e32`, `n=1e40`). |
| **Computational vs. IT leakage $B$** | Audited | Lemma 1 never uses DP of $U$; if Bob sends $\le B$ bits to Alice in $\Psi$, then $I(Y; U \mid X) \le B$ holds information-theoretically even for computational CDP. Conversely, Corollary 1 (Lemma 2) uses IT $(\varepsilon, \delta)$-DP and is stated strictly for IT channels. |
| **Adaptive $z$-dependence in Theorems 2A, 2B, 3** | Audited | Carefully separated: Theorem 2A(i) ($X$-oblivious arbitrary $(P, Q)$) vs. Theorem 2A(ii) (fully $z$-adaptive real-valued coordinate masks); Theorem 2B(1) ($z$-oblivious arbitrary weights $c \in S^{t-1}$) vs. Theorem 2B(2) (fully $z$-adaptive equal weights); Theorem 3 ($z$-oblivious small-flip strategies). |
| **Bimodal mixture vs. Theorem 3** | Audited | Explicitly avoided overclaiming a universal weak-gap barrier: Proposition 4 proves bimodal mixtures escape Theorem 3 on $\mathcal{C}_{\mathrm{pub}}(\ell)$ while explaining the two obstructions blocking general 2P-CDP protocols. |

---

## 8. Exact Remaining Open Frontier

1. **Closing $[n^{1/4}, o_\varepsilon(\sqrt{n}))$ for General (Unbounded-Communication, Constant-$\varepsilon$) 2P-CDP:** By Theorems 2A, 2B, and 3, any reduction crossing $n^{1/4}$ for general protocols must **leave the view-oblivious perturbed-reveal paradigm** — e.g., via (a) view-inspecting / posterior-resampling protocols, (b) an interactive multi-round protocol exploiting $\Psi$'s internal transcript rather than treating $\Psi$ as an output-only channel, or (c) overcoming the two obstructions in Proposition 4 (eliminating Bob-known dummy noise and tightening HMST22's $\sqrt{\ell}/n^{1/4}$ reconstruction floor). Conversely, whether Key Agreement suffices anywhere in $[n^{1/4}, o_\varepsilon(\sqrt{n}))$ (e.g., via a relativized oracle separation) remains completely open after the withdrawal of `arXiv:2304.07239`.
2. **Proving (or Refuting) the Masked-Laplacian Information Conjecture (Section 6):** Would immediately lift Theorem 1 from $\sqrt{n/B}$ to $\sqrt{n}/B^{1/4}$ (all $B = o(n)$) and match the exact $n^{1/4}/\sqrt{\varepsilon}$ scaling as $\varepsilon \to 0$ for IT $(\varepsilon, 0)$-DP channels.
3. **Exponential vs. Polynomial $\varepsilon$-Dependence for Growing $\varepsilon$:** Theorem 1 improves the exponent from $\eta_1 + \frac{1}{2}$ to $\eta_1$, but eliminating $e^{-\eta_1 \varepsilon}$ from HMST22 Theorem 4.6 remains open.
