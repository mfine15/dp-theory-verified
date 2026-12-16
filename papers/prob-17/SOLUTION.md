# Open Problem #17: Improved Threshold ($O_\varepsilon(n^{1/6}) \to O_\varepsilon(n^{1/4})$) and Perturbed-Reveal Barrier for Two-Party CDP

**Verdict:** `OPEN — Improved Bound ($O_\varepsilon(n^{1/6}) \to O_\varepsilon(n^{1/4})$); Open Gap Narrowed to $[n^{1/4}, o_\varepsilon(\sqrt{n}))$`

---

## Executive Summary

This note tightens the cryptographic lower bound for two-party computationally differentially private (CDP) inner-product protocols over $\{-1, 1\}^n \times \{-1, 1\}^n$ and proves a matching barrier for the current reduction paradigm. **Open Problem #17 itself remains open** on $[n^{1/4}, o_\varepsilon(\sqrt{n}))$ (narrowed in exponent width from $1/3$ to $1/4$).

1. **Tighter $\mathsf{OT}$ Implication ($O_\varepsilon(n^{1/6}) \to O_\varepsilon(n^{1/4})$, log-free, uniform PPT):**
   We prove that **any** $(\varepsilon, \delta)$-CDP two-party protocol estimating $\langle x, y \rangle$ up to additive error $\ell \le e^{-c_1' \varepsilon} c_2' \cdot n^{1/4}$ (with $\varepsilon \le \log^{0.9} n$, $\delta \le \frac{1}{3n}$, confidence $0.999$) implies **Oblivious Transfer ($\mathsf{OT}$)**. This improves the exponent in Haitner–Mazor–Silbak–Tsfadia–Yan (CRYPTO 2025, Part IV, LNCS pp. 174–206; arXiv:2502.15629 v2, hereafter **[HMSTY25]**) by $n^{1/12}$ with **no $\mathrm{polylog}\,n$ loss**, **no added non-uniformity**, and **no change** to their AWEC protocol (Protocol 6.1) or Wullschleger amplification pipeline.
   - *Key technical step:* We identify the exact bottleneck of [HMSTY25]'s reduction—their single-coordinate prediction lemma (Lemma 6.3) used a fixed threshold $\gamma/4$ combined with a Markov tail bound $O(1/(\gamma^2 n))$ (Lemma C.4), losing a cube root ($k^3 \ll n \implies \ell \ll n^{1/6}$). Replacing the fixed threshold with a **4-line uniform PPT Randomized-Threshold Predictor** ($U \leftarrow \mathrm{Uniform}\{0, \frac{1}{M}, \dots, \frac{M-1}{M}\}$) coupled with an exact **Boolean-cube Parseval bound** ($\mathbb{E}_i[\Delta_i^2] \le \frac{1}{n} \implies \mathbb{E}_i[\Delta_i] \le \frac{1}{\sqrt{n}}$) makes the false-guess probability **$O(1/\sqrt{n})$, completely independent of $\gamma$**, raising the allowable erasure flips from $k \ll (e^{-\varepsilon} n)^{1/3}$ to $k \ll e^{-\varepsilon} \sqrt{n}$ and thus $\ell \ll \sqrt{k} = O_\varepsilon(n^{1/4})$.
2. **Tightness of Theorem 1 & $n^{1/4}$ Barrier for the Protocol 6.1 Paradigm:**
   - **Theorem 3A** proves that Theorem 1's single-bit prediction threshold $\gamma = \Theta(e^\varepsilon/\sqrt{n})$ is **tight up to constants for $\varepsilon = O(1)$** (via the pure $(\varepsilon, 0)$-DP mechanism $W = Y + \mathrm{Lap}(2/\varepsilon)^{\otimes n}$, achieving $\gamma = \Theta(\varepsilon/\sqrt{n})$; the $e^\varepsilon$ vs. $\varepsilon$ dependence is not matched as $\varepsilon$ grows).
   - **Theorem 3B** constructs a pure $(\varepsilon, 0)$-DP, $(\ell, 0.999)$-accurate inner-product channel $C_{\mathrm{priv,asym}}(\ell)$ on which **every** single-call perturbed-reveal AWEC protocol (Protocol 6.1 and any adaptive generalization where Alice samples $R$ independently of the channel outputs, Bob sends an adaptive $\widehat{Y}_{-R} \in \{-1, 1\}^{|{-R}|}$, and Alice outputs $\langle X_{-R}, \widehat{Y}_{-R} \rangle$) satisfies $p + q \ge 1 - \eta$ once $\ell = \Omega_\eta(n^{1/4}/\sqrt{\varepsilon})$, and therefore fails every fixed constant AWEC target $(\alpha, p, q)$ with $p + q < 1$ (including [HMSTY25]'s $(0.001, 0.001, 0.001)$).
   - *Important scope caveat:* The barrier channel $C_{\mathrm{priv,asym}}(\ell)$ itself **trivially yields $\mathsf{OT}$ by other means** (since Alice's private noisy copy $U_1 = Y + \mathrm{Lap}(4/\varepsilon)^{\otimes n}$ already forms a noisy channel from Bob to Alice). Thus Theorem 3B is a barrier specifically for the **single-call perturbed-reveal AWEC (Protocol 6.1) proof strategy**—showing that this reduction paradigm is exhausted at $n^{1/4}$ (matching Theorem 2 up to constants for $\varepsilon = O(1)$)—and is **not** a complexity-theoretic barrier against closing $[n^{1/4}, o_\varepsilon(\sqrt{n}))$.
3. **Honest Status of the Remaining Gap $[n^{1/4}, o_\varepsilon(\sqrt{n}))$:**
   The regime between our improved $\mathsf{OT}$ threshold $O_\varepsilon(n^{1/4})$ and the information-theoretic / Key Agreement ($\mathsf{KA}$) threshold $o_\varepsilon(\sqrt{n})$ (Haitner et al., STOC 2022; McGregor et al., FOCS 2010) remains **completely open**. No black-box separation of two-party CDP inner product from $\mathsf{KA}$ is currently known; in particular, whether $\mathsf{KA}$ (or an intermediate primitive between $\mathsf{KA}$ and $\mathsf{OT}$) suffices anywhere inside $[n^{1/4}, o_\varepsilon(\sqrt{n}))$, or whether all $o_\varepsilon(\sqrt{n})$-error protocols imply $\mathsf{OT}$, remains open (as noted in [HMSTY25, §1.2]). Theorem 3B shows that crossing $n^{1/4}$ toward $\mathsf{OT}$ requires a new protocol outside the single-call perturbed-reveal AWEC framework.

---

## Before vs. After Comparison

| Regime / Aspect | Before (State of the Art) | After (This Work) |
|---|---|---|
| **Information-theoretic DP lower bound** | $\alpha = \Omega\bigl(\frac{\sqrt{n}}{e^\varepsilon \log n}\bigr)$ (McGregor et al., FOCS '10) | Unchanged |
| **Implies Key Agreement ($\mathsf{KA}$)** | $\alpha = o_\varepsilon(\sqrt{n})$ (Haitner et al., STOC '22) | Unchanged |
| **Does $\mathsf{KA}$ suffice in $[n^{1/4}, o_\varepsilon(\sqrt{n}))$?** | Open (per [HMSTY25, §1.2]) | **Still open** (no black-box separation from $\mathsf{KA}$ is known) |
| **Single-bit prediction lemma (Lemma 6.3)** | Error $O\bigl(\frac{1}{\gamma^2 n}\bigr)$, Hit $\Omega(\gamma) - O\bigl(\frac{1}{\gamma^2 n}\bigr)$ $\implies \gamma \gg (e^\varepsilon/n)^{1/3}$ | **Theorem 1:** Error $\le \frac{4}{\sqrt{n}} + \frac{1}{2n^2}$, Hit $\ge \gamma - \frac{4}{\sqrt{n}} - \frac{1}{2n^2}$ $\implies \gamma \gg e^\varepsilon/\sqrt{n}$ (**tight up to constants for $\varepsilon = O(1)$**) |
| **Max hidden erasure flips $k$ in AWEC** | $k \le c\,(e^{-\varepsilon} n)^{1/3}$ | **$k \le c\,e^{-\varepsilon} \sqrt{n}$** (tight for Protocol 6.1 up to constants for $\varepsilon = O(1)$) |
| **Implies Oblivious Transfer ($\mathsf{OT}$)** | $\alpha \le e^{-c_1 \varepsilon} c_2 \cdot n^{1/6}$ ([HMSTY25], CRYPTO '25) | **Theorem 2:** **$\alpha \le e^{-c_1' \varepsilon} c_2' \cdot n^{1/4}$** (log-free, uniform PPT, $+n^{1/12}$ gain) |
| **Barrier for Protocol 6.1 paradigm** | None | **Theorem 3B:** $p + q \ge 1 - \eta$ at $\ell = \Omega_\eta(n^{1/4}/\sqrt{\varepsilon})$ for all single-call perturbed-reveal protocols on one $(\varepsilon, 0)$-DP channel $C_{\mathrm{priv,asym}}(\ell)$ *(note: $C_{\mathrm{priv,asym}}$ itself yields $\mathsf{OT}$ directly)* |
| **Remaining open OT gap** | $[n^{1/6},\, o_\varepsilon(\sqrt{n}))$ (exponent width $1/3$) | **$[n^{1/4},\, o_\varepsilon(\sqrt{n}))$** (exponent width $1/4$; **problem remains open**) |

---

## 1. Exact Diagnosis of Haitner et al. (STOC 2022 & CRYPTO 2025)

### 1.1 Why Haitner et al. (STOC 2022) Reached $o_\varepsilon(\sqrt{n})$ for Key Agreement
In [HMST22] (arXiv:2108.07664), Alice and Bob sample $X, Y \leftarrow \{-1, 1\}^n$, run the $(\varepsilon, \delta)$-CDP protocol $\Pi(X, Y)$ to get $z \approx \langle X, Y \rangle \pm \ell$, then Alice sends $(R, X_R)$ for $R \leftarrow \{0, 1\}^n$ and Bob replies with $Y_{-R}$. Alice outputs $O_A = \langle X_{-R}, Y_{-R} \rangle$ and Bob outputs $O_B = z - \langle X_R, Y_R \rangle$, so $|O_A - O_B| = |z - \langle X, Y \rangle| \le \ell$. Security is only needed against an **external eavesdropper** who sees $(R, X_R, Y_{-R}, \mathrm{Transcript}(\Pi))$. Using a condenser theorem for strong Santha–Vazirani sources, [HMST22] showed that Eve cannot predict $\langle X_{-R}, Y_{-R} \rangle$ to within $o_\varepsilon(\sqrt{n})$, yielding Key Agreement for **all** $\ell = o_\varepsilon(\sqrt{n})$.

However, Appendix A of [HMSTY25] (CRYPTO 2025, Part IV, LNCS pp. 174–206; arXiv:2502.15629 v2) proved that this protocol **cannot** yield even weak $\mathsf{OT}$: for the valid DP channel $z = \langle X, Y \rangle + e_A + e_B$ (with Alice seeing $e_A$ and Bob seeing $e_B$), the parties' *internal* views in the [HMST22] protocol are trivially simulatable without $\Pi$ (reveal $(R, X_R)$ and $Y_{-R}$ first, then exchange $\langle X_{-R}, Y_{-R} \rangle + e_A$ and $\langle X_R, Y_R \rangle + e_B$).

### 1.2 How Haitner et al. (CRYPTO 2025) Constructed $\mathsf{OT}$ — and Why It Stopped at $n^{1/6}$
To defeat trivial simulation, [HMSTY25] construct an $(\ell, \alpha, p, q)$-**Approximate Weak Erasure Channel (AWEC)** (Protocol 6.1):
1. Run $\Pi(X, Y)$ on random $X, Y \leftarrow \{-1, 1\}^n$ to obtain views $U, V$ with $\mathrm{out}(V) = z \approx \langle X, Y \rangle \pm \ell$.
2. Alice samples $R \leftarrow \{0, 1\}^n$ and sends $(R, X_R)$ to Bob.
3. Bob samples $b \leftarrow \{0, 1\}$:
   - If $b = 0$ (*no erasure*): send $\widehat{Y}_{-R} = Y_{-R}$ and output $O_B = z - \langle X_R, Y_R \rangle$.
   - If $b = 1$ (*erasure*): sample $k$ indices $I_1, \dots, I_k \leftarrow [n]$, re-randomize $Y$ at $\{I_1, \dots, I_k\}$ to obtain $\widetilde{Y}$, send $\widehat{Y}_{-R} = \widetilde{Y}_{-R}$, and output $O_B = \bot$.
4. Alice outputs $O_A = \langle X_{-R}, \widehat{Y}_{-R} \rangle$.

AWEC with $(\alpha, p, q) = (0.001, 0.001, 0.001)$ compiles via Goldreich–Levin rounding (Lemma 4.14 and Appendix B of [HMSTY25]) into a Weak Erasure Channel (WEC) satisfying Wullschleger's [Wul09] condition $44(\alpha' + p') < 1 - q'$, which amplifies to semi-honest $\mathsf{OT}$ (and malicious $\mathsf{OT}$ via [IL89, GMW87]) **independently of $\ell$**.

The bound on $\ell$ arises purely from two competing constraints on $k$:
- **Constraint A (*Erasures do Erase*, Bob's security — Section 6.2):** On the $\approx k/2$ re-randomized coordinates in $-R$, the perturbation $\langle X_{\mathcal{H}}, \widetilde{Y}_{\mathcal{H}} \rangle$ has standard deviation $\Theta(\sqrt{k})$. By [HMST22]'s reconstruction theorem (Fact 6.7), Bob cannot approximate $O_A$ within $1000\ell$ whenever:
  $$k = \lfloor e^{\lambda_1 \varepsilon} \lambda_2 \cdot \ell^2 \rfloor \quad \Longleftrightarrow \quad \ell = O_\varepsilon(\sqrt{k}).$$
  *(Note: [HMSTY25] writes $\lfloor \cdot \rfloor$ in Protocol 6.1 and $\lceil \cdot \rceil$ in §6.1; we use $\lfloor \cdot \rfloor$ with $\ell \ge 1$ w.l.o.g. so $k \ge 1$.)*
- **Constraint B (*Erasures are Hidden*, Alice's security — Section 6.1):** If Alice distinguishes $Y_{-R}$ from $\widetilde{Y}_{-R}$ with advantage $> 1/1000$, a hybrid argument over the $k$ re-randomized positions yields a single-coordinate distinguishing advantage $\gamma = \frac{1}{2000k}$ between $(R, Z_R, W)$ and $(R, Z_R^{(I)}, W)$. To contradict $(\varepsilon, \delta)$-CDP, [HMSTY25] prove Lemma 6.3, converting this into a predictor $\mathsf{G}_\gamma^F(I, Z_{-I}, W) \in \{-1, 1, \bot\}$ via the estimates:
  $$\mu^b = \mathbb{E}_{R \mid R_I = 1}[F(R, Z_R^b, W)] \quad (b \in \{-1, 1\}), \qquad \mu^* = \mathbb{E}_{R \mid R_I = 0}[F(R, Z_R, W)].$$
  **The exact bottleneck in [HMSTY25]:** They tested $|\tilde{\mu}^b - \tilde{\mu}^*|$ against a **single fixed threshold** $\gamma/4$. By Markov on Lemma C.4 ($\Pr_i[|\mu^{z_i} - \mu^*| \ge \alpha] \le \frac{2}{n\alpha^2}$), setting $\alpha = \gamma/16$ yielded false-guess probability $O\bigl(\frac{1}{\gamma^2 n}\bigr) = O\bigl(\frac{k^2}{n}\bigr)$, while their hit lower bound was $\Omega(\gamma) = \Omega(1/k)$. Comparing $\Omega(1/k) > e^\varepsilon \cdot O(k^2/n)$ forced:
  $$k^3 \ll e^{-\varepsilon} n \implies k \ll (e^{-\varepsilon} n)^{1/3} \implies \ell \ll \sqrt{k} = O_\varepsilon(n^{1/6}).$$

Notice *why* that fixed-threshold analysis is strictly suboptimal: a worst-case distinguisher $F$ can either spread small signal $D(t) = |\mu_t^{z_i} - \mu_t^{-z_i}| \approx 2\gamma$ over all $t$ (in which case $\Pr[D \ge \gamma] = 1$, not $\gamma$), or concentrate large signal $D(t) = 1$ on a $2\gamma$-fraction of $t$ (in which case a threshold $u \approx 1/2$ incurs error $O(1/n)$, not $O(1/(\gamma^2 n))$). Sampling the threshold **uniformly at random** converts the tail bound into a first-moment bound, eliminating both the Markov blowup and any $\log n$ bucketing overhead.

---

## 2. Main Results and Full Proofs

### Theorem 1 (Randomized-Threshold Single-Coordinate Predictor — Strengthening of Lemma 6.3 in [HMSTY25])

> **Theorem 1.** For every $\gamma \in (0, 1/2]$ and $n \in \mathbb{N}$, there exists a uniform randomized oracle-aided algorithm $\mathsf{G} = \mathsf{G}_{\gamma, n} : [n] \times \{-1, 1\}^{n-1} \times \{0, 1\}^* \to \{-1, 1, \bot\}$ running in time $\mathrm{poly}(n, 1/\gamma)$ (making at most $O(\gamma^{-2} \log n)$ oracle calls to $F$) such that the following holds.
>
> Let $(Z, W) \in \{-1, 1\}^n \times \{0, 1\}^*$ be arbitrarily jointly distributed random variables, let $R \leftarrow \{0, 1\}^n$ and $I \leftarrow [n]$ be sampled uniformly and independently of $(Z, W)$ and of each other, and let $F : \{0, 1\}^n \times \{-1, 1\}^{\le n} \times \{0, 1\}^* \to \{0, 1\}$ be any (possibly randomized) function satisfying
> $$\left|\mathbb{E}\bigl[F(R, Z_R, W) - F(R, Z_R^{(I)}, W)\bigr]\right| \ge \gamma,$$
> where $Z^{(i)} = (Z_1, \dots, Z_{i-1}, -Z_i, Z_{i+1}, \dots, Z_n)$. Then:
> 1. $\displaystyle \Pr\bigl[\mathsf{G}^F(I, Z_{-I}, W) = -Z_I\bigr] \le \frac{4}{\sqrt{n}} + \frac{1}{2 n^2}$,
> 2. $\displaystyle \Pr\bigl[\mathsf{G}^F(I, Z_{-I}, W) = Z_I\bigr] \ge \gamma - \frac{4}{\sqrt{n}} - \frac{1}{2 n^2}$.

#### Proof of Theorem 1

**Algorithm $\mathsf{G}_{\gamma, n}^F(i, z_{-i}, w)$:**
Set grid size $M := 4 n^2$.
1. Sample $j \leftarrow \{0, 1, \dots, M - 1\}$ uniformly at random and let $u := j / M \in [0, 1)$.
2. If $u < \gamma$, output $\bot$ and halt.
3. Otherwise ($u \in [\gamma, 1)$), set $s := \left\lceil \frac{32 \ln(24 n^2)}{u^2} \right\rceil$.
   - For each $b \in \{-1, 1\}$, let $z^b := (z_1, \dots, z_{i-1}, b, z_{i+1}, \dots, z_n)$, sample $r_1^{(b)}, \dots, r_s^{(b)} \leftarrow \{r \in \{0, 1\}^n : r_i = 1\}$ independently, and compute
     $$\tilde{\mu}^b := \frac{1}{s} \sum_{\ell=1}^{s} F\bigl(r_\ell^{(b)}, z^b_{r_\ell^{(b)}}, w\bigr)$$
     using fresh internal coins of $F$ on each oracle call.
   - Sample $r_1^*, \dots, r_s^* \leftarrow \{r \in \{0, 1\}^n : r_i = 0\}$ independently and compute
     $$\tilde{\mu}^* := \frac{1}{s} \sum_{\ell=1}^{s} F\bigl(r_\ell^*, z^1_{r_\ell^*}, w\bigr)$$
     using fresh internal coins of $F$ on each call. (Since $r^*_{\ell, i} = 0$, $z^1_{r_\ell^*} = z^{-1}_{r_\ell^*} = z_{r_\ell^*}$ does not depend on $z_i$.)
4. If there exists $b \in \{-1, 1\}$ such that $|\tilde{\mu}^b - \tilde{\mu}^*| < u/2$ and $|\tilde{\mu}^{-b} - \tilde{\mu}^*| > u/2$, output $b$. Otherwise output $\bot$.

Note that the two conditions for $b = 1$ and $b = -1$ are mutually exclusive, $\mathsf{G}$ never reads $z_i$, and since $u \ge \gamma$ whenever Step 3 executes, $s \le \lceil 32 \gamma^{-2} \ln(24 n^2) \rceil = O(\gamma^{-2} \log n)$, so $\mathsf{G}$ runs in uniform $\mathrm{poly}(n, 1/\gamma)$ time.

**Step 1: Exact Parseval bound on $\mathbb{E}[\Delta]$.**
For any triplet $t = (i, z, w) \in [n] \times \{-1, 1\}^n \times \{0, 1\}^*$, define the true expectations:
$$\mu_t^b := \mathbb{E}_{R \mid R_i = 1,\, F}[F(R, z_R^b, w)] \;\;(b \in \{-1, 1\}), \qquad \mu_t^* := \mathbb{E}_{R \mid R_i = 0,\, F}[F(R, z_R, w)],$$
and define the signal gap $D(t) := |\mu_t^{z_i} - \mu_t^{-z_i}| \in [0, 1]$ and the conditioning drift $\Delta(t) := |\mu_t^{z_i} - \mu_t^*| \in [0, 1]$.

Fix any $(z, w) \in \mathrm{Supp}(Z, W)$ and define $g_{z,w} : \{0, 1\}^n \to [0, 1]$ by $g_{z,w}(r) := \mathbb{E}_F[F(r, z_r, w)]$. Under the orthonormal Fourier basis $\chi_S(r) = \prod_{j \in S} (2r_j - 1)$ on $\{0, 1\}^n$, the degree-1 Fourier coefficient at coordinate $i \in [n]$ is
$$\widehat{g}_{z,w}(\{i\}) = \mathbb{E}_R\bigl[g_{z,w}(R)(2R_i - 1)\bigr] = \frac{1}{2}\mathbb{E}[g_{z,w}(R) \mid R_i = 1] - \frac{1}{2}\mathbb{E}[g_{z,w}(R) \mid R_i = 0] = \frac{1}{2}(\mu_{i,z,w}^{z_i} - \mu_{i,z,w}^*).$$
By Parseval's identity and Popoviciu's variance bound for $[0, 1]$-valued random variables,
$$\sum_{i=1}^n \widehat{g}_{z,w}(\{i\})^2 \le \sum_{S \neq \emptyset} \widehat{g}_{z,w}(S)^2 = \mathrm{Var}_R\bigl(g_{z,w}(R)\bigr) \le \frac{1}{4}.$$
Hence, for every fixed $(z, w)$,
$$\mathbb{E}_{i \leftarrow [n]}\bigl[\Delta(i, z, w)^2\bigr] = \frac{4}{n}\sum_{i=1}^n \widehat{g}_{z,w}(\{i\})^2 \le \frac{1}{n}.$$
Averaging over $(Z, W)$ (using independence of $I$ from $(Z, W)$) and applying Cauchy–Schwarz yields
$$\mathbb{E}_{t \leftarrow (I, Z, W)}[\Delta(t)] \le \sqrt{\mathbb{E}_{t \leftarrow (I, Z, W)}[\Delta(t)^2]} \le \frac{1}{\sqrt{n}}. \tag{1}$$

**Step 2: Exact first-moment lower bound on $\mathbb{E}[D]$.**
Conditioning on $R_I \in \{0, 1\}$ (which is uniform and independent of $(I, Z, W)$), we observe that $Z_R = Z_R^{(I)}$ identically when $R_I = 0$, so
$$\gamma \le \left|\mathbb{E}\bigl[F(R, Z_R, W) - F(R, Z_R^{(I)}, W)\bigr]\right| = \frac{1}{2}\left|\mathbb{E}_{I,Z,W}\bigl[\mu_{I,Z,W}^{Z_I} - \mu_{I,Z,W}^{-Z_I}\bigr]\right| \le \frac{1}{2}\mathbb{E}_{t \leftarrow (I, Z, W)}[D(t)],$$
and therefore
$$\mathbb{E}_{t \leftarrow (I, Z, W)}[D(t)] \ge 2\gamma. \tag{2}$$

**Step 3: Concentration of empirical estimates.**
Fix any $t = (i, z, w)$ and any $u \in [\gamma, 1)$. Let $E_{t, u}$ be the event that $|\tilde{\mu}^x - \mu_t^x| < u/8$ simultaneously for all $x \in \{-1, 1, *\}$. Since each $\tilde{\mu}^x$ is the average of $s$ i.i.d. $\{0, 1\}$-valued random variables with mean $\mu_t^x$, Hoeffding's inequality and a union bound give
$$\Pr[\neg E_{t, u}] \le 3 \cdot 2\exp\bigl(-2 s (u/8)^2\bigr) = 6\exp(-s u^2 / 32) \le 6\exp\bigl(-\ln(24 n^2)\bigr) = \frac{1}{4 n^2}. \tag{3}$$

**Step 4: False-guess upper bound (Item 1).**
Fix $t = (i, z, w)$. If $u < \gamma$, $\mathsf{G}$ outputs $\bot \neq -z_i$. If $u \in [\gamma, 1)$ and $E_{t, u}$ holds, outputting $-z_i$ requires $|\tilde{\mu}^{z_i} - \tilde{\mu}^*| > u/2$, which by the triangle inequality implies
$$\Delta(t) = |\mu_t^{z_i} - \mu_t^*| \ge |\tilde{\mu}^{z_i} - \tilde{\mu}^*| - |\tilde{\mu}^{z_i} - \mu_t^{z_i}| - |\tilde{\mu}^* - \mu_t^*| > \frac{u}{2} - \frac{u}{8} - \frac{u}{8} = \frac{u}{4},$$
i.e., $u < 4\Delta(t)$. Since $U$ is uniform on $\{0, \frac{1}{M}, \dots, \frac{M-1}{M}\}$, the number of grid points $j \in \{0, \dots, M-1\}$ with $j/M < 4\Delta(t)$ is at most $\lceil 4\Delta(t) M \rceil \le 4\Delta(t) M + 1$. Combining with (3) and $M = 4n^2$,
$$\Pr\bigl[\mathsf{G}^F(i, z_{-i}, w) = -z_i\bigr] \le \frac{4\Delta(t) M + 1}{M} + \frac{1}{4 n^2} = 4\Delta(t) + \frac{1}{2 n^2}.$$
Taking expectation over $t = (I, Z, W)$ and applying (1) gives Item 1:
$$\Pr\bigl[\mathsf{G}^F(I, Z_{-I}, W) = -Z_I\bigr] \le 4\,\mathbb{E}_t[\Delta(t)] + \frac{1}{2 n^2} \le \frac{4}{\sqrt{n}} + \frac{1}{2 n^2}.$$

**Step 5: Correct-guess lower bound (Item 2).**
Fix $t = (i, z, w)$ and set $a := \max(\gamma, 4\Delta(t))$ and $b := D(t) \in [0, 1]$. For any $u \in (a, b)$ (which automatically satisfies $u \in [\gamma, 1)$), conditioned on $E_{t, u}$:
- $|\tilde{\mu}^{z_i} - \tilde{\mu}^*| \le \Delta(t) + |\tilde{\mu}^{z_i} - \mu_t^{z_i}| + |\tilde{\mu}^* - \mu_t^*| < \frac{u}{4} + \frac{u}{8} + \frac{u}{8} = \frac{u}{2}$,
- $|\tilde{\mu}^{-z_i} - \tilde{\mu}^*| \ge D(t) - \Delta(t) - |\tilde{\mu}^{-z_i} - \mu_t^{-z_i}| - |\tilde{\mu}^* - \mu_t^*| > u - \frac{u}{4} - \frac{u}{8} - \frac{u}{8} = \frac{u}{2}$.

Thus $\mathsf{G}$ outputs $z_i$ whenever $U \in (a, b)$ and $E_{t, U}$ holds. Because $b \le 1$, every integer $j$ satisfying $aM < j < bM$ lies in $\{0, \dots, M - 1\}$, and there are at least $\max(0, (b - a)M - 1) \ge (b - a)M - 1$ such integers. Using $a = \max(\gamma, 4\Delta(t)) \le \gamma + 4\Delta(t)$ and a union bound against (3):
$$\Pr\bigl[\mathsf{G}^F(i, z_{-i}, w) = z_i\bigr] \ge \Pr_U[U \in (a, b)] - \frac{1}{4 n^2} \ge (b - a) - \frac{1}{M} - \frac{1}{4 n^2} \ge D(t) - \gamma - 4\Delta(t) - \frac{1}{2 n^2}.$$
Taking expectation over $t = (I, Z, W)$ and substituting (1) and (2) gives Item 2:
$$\Pr\bigl[\mathsf{G}^F(I, Z_{-I}, W) = Z_I\bigr] \ge \mathbb{E}_t[D(t)] - \gamma - 4\,\mathbb{E}_t[\Delta(t)] - \frac{1}{2 n^2} \ge \gamma - \frac{4}{\sqrt{n}} - \frac{1}{2 n^2}. \quad \blacksquare$$

---

### Theorem 2 ($O_\varepsilon(n^{1/4})$-Error CDP Inner Product Implies Oblivious Transfer)

> **Theorem 2 (Strengthening of Theorems 5.1, 5.3, and Corollary 5.4 in [HMSTY25]).**
> There exist universal constants $c_1', c_2' > 0$ and an oracle-aided PPT protocol $\Pi$ such that for all sufficiently large $n \in \mathbb{N}$ and parameters $\varepsilon \le \log^{0.9} n$, $\delta \le \frac{1}{3n}$, and
> $$\ell \le e^{-c_1' \varepsilon} c_2' \cdot n^{1/4}:$$
> 1. *(Information-theoretic channel)* If $C = ((X, U), (Y, V))$ is a uniform $(\varepsilon, \delta)$-DP channel that is $(\ell, 0.999)$-accurate for inner product, then $\Pi^C$ is a statistically secure semi-honest $\mathsf{OT}$ protocol.
> 2. *(Computational protocol)* If $\Psi$ is a two-party $(\varepsilon, \delta)$-CDP protocol that is $(\ell, 0.999)$-accurate for inner product on $\{-1, 1\}^n \times \{-1, 1\}^n$, then $\Pi^\Psi$ is a computationally secure semi-honest $\mathsf{OT}$ protocol (and hence, via [IL89, GMW87], implies maliciously secure $\mathsf{OT}$).

#### Proof of Theorem 2

Without loss of generality assume $\ell \ge 1$ (any $(\ell_0, 0.999)$-accurate protocol with $\ell_0 < 1$ is $(1, 0.999)$-accurate). We execute the exact same AWEC protocol $\Gamma^C$ (Protocol 6.1 of [HMSTY25]) with erasure parameter $k = \lfloor e^{\lambda_1 \varepsilon} \lambda_2 \cdot \ell^2 \rfloor \ge 1$ (where $\lambda_1, \lambda_2 \ge 1$ are fixed by Fact 6.7 / Eq. (20) of [HMSTY25]), followed by the identical AWEC$\to$WEC$\to\mathsf{OT}$ compiler (Lemma 4.14, Appendix B, and Wullschleger's Theorems 4.18/4.19 in [HMSTY25]), which applies for every $\ell > 0$.

- **Accuracy (Claim 6.2 of [HMSTY25]):** Unchanged; $\Pr[|O_A - O_B| > \ell \mid O_B \neq \bot] < 0.001$.
- **Bob's Security (Property 2 of Lemma 5.2 — Section 6.2 of [HMSTY25]):** Unchanged. For $k = \lfloor e^{\lambda_1 \varepsilon} \lambda_2 \ell^2 \rfloor = o(n)$, Hoeffding guarantees $\Pr[H \neq \emptyset] \ge 1 - \frac{1}{10000}$ and Fact 6.7 yields a PPT predictor $\tilde{\mathsf{B}}^{\mathsf{B}, C}$ achieving
  $$\mathbb{E}_{i \leftarrow [n]}\bigl[\Pr[X_i^* = X_i]\bigr] > e^\varepsilon \cdot \mathbb{E}_{i \leftarrow [n]}\bigl[\Pr[X_i^* = -X_i]\bigr] + \delta$$
  whenever $\delta \le \frac{1}{3n}$ (the $m = \lceil k/4 \rceil$ factor cancels cleanly in Section 6.2).
- **Alice's Security (Property 1 of Lemma 5.2 — Improved via Theorem 1):**
  Suppose an algorithm $\mathsf{A}$ distinguishes $Y_{-R}$ from $\widetilde{Y}_{-R}$ with advantage $> \frac{1}{1000}$. By the hybrid argument of [HMSTY25] (Eqs. (9)–(11)), letting $J \leftarrow [k]$, $Z = \widetilde{Y}^{J-1}$, $I = I_J$, $W = (X, U)$, and $F(r, z_r, w) := \mathsf{A}(w, \mathbf{1} - r, z_r) \in \{0, 1\}$, we have $I$ uniform in $[n]$ and independent of $(Z, W, R)$, and
  $$\left|\mathbb{E}\bigl[F(R, Z_R, W) - F(R, Z_R^{(I)}, W)\bigr]\right| > \gamma := \frac{1}{2000 k} \in (0, 1/2].$$
  Define $\tilde{\mathsf{A}}^{\mathsf{A}}(i, y_{-i}, x, u)$ identically to Algorithm 6.4 of [HMSTY25], except that Step 3 invokes our Theorem 1 algorithm $\mathsf{G}_{\gamma, n}^F(i, z_{-i}, (x, u))$. Let $Y_i^* = \tilde{\mathsf{A}}^{\mathsf{A}}(i, Y_{-i}, X, U)$, and let $B$ be the no-collision event $I_J \notin \{I_1, \dots, I_{J-1}\}$. Clearly $\Pr[\neg B] \le \mathbb{E}_{j \leftarrow [k]}[(j-1)/n] = \frac{k-1}{2n} < \frac{k}{2n}$, and whenever $B$ holds we have $Z_I = Y_I$. By exact union bounds (a rigor tightening over Eq. (14) of [HMSTY25], which wrote $\Pr[Y_I^* = Y_I] \ge 0.9\,\Pr[Y_I^* = Z_I]$ without explicitly justifying independence of $\{Y_I^* = Z_I\}$ and $B$):
  $$\mathbb{E}_{i \leftarrow [n]}\bigl[\Pr[Y_i^* = Y_i]\bigr] \ge \Pr[Y_I^* = Z_I \land B] \ge \Pr[\mathsf{G}^F(I, Z_{-I}, W) = Z_I] - \Pr[\neg B] > \gamma - \frac{4}{\sqrt{n}} - \frac{1}{2n^2} - \frac{k}{2n},$$
  $$\mathbb{E}_{i \leftarrow [n]}\bigl[\Pr[Y_i^* = -Y_i]\bigr] \le \Pr[Y_I^* = -Z_I \land B] + \Pr[\neg B] \le \frac{4}{\sqrt{n}} + \frac{1}{2n^2} + \frac{k}{2n}.$$
  Now choose $k \le c \cdot e^{-\varepsilon} \sqrt{n}$ with $c := \frac{1}{20000}$. For $n \ge 10^6$, we have $\gamma = \frac{1}{2000 k} \ge \frac{10 e^\varepsilon}{\sqrt{n}}$, $\frac{k}{2n} \le \frac{1}{40000 \sqrt{n}}$, and $\delta \le \frac{1}{3n} \le \frac{1}{3000 \sqrt{n}}$. Therefore:
  $$\mathbb{E}_i\bigl[\Pr[Y_i^* = Y_i]\bigr] > \frac{10 e^\varepsilon - 4.01}{\sqrt{n}} \ge \frac{5.99 e^\varepsilon}{\sqrt{n}},$$
  while
  $$e^\varepsilon \cdot \mathbb{E}_i\bigl[\Pr[Y_i^* = -Y_i]\bigr] + \delta \le e^\varepsilon \cdot \frac{4.01}{\sqrt{n}} + \frac{1}{3000 \sqrt{n}} < \frac{4.02 e^\varepsilon}{\sqrt{n}} < \mathbb{E}_i\bigl[\Pr[Y_i^* = Y_i]\bigr].$$
  This contradicts Proposition 4.4 (IT-DP) and Proposition 4.5 (CDP) of [HMSTY25]. Finally, substituting $k = \lfloor e^{\lambda_1 \varepsilon} \lambda_2 \ell^2 \rfloor \le \frac{1}{20000} e^{-\varepsilon} \sqrt{n}$ yields
  $$\ell \le e^{-(\lambda_1 + 1)\varepsilon / 2} \sqrt{\frac{1}{20000 \lambda_2}} \cdot n^{1/4} = e^{-c_1' \varepsilon} c_2' \cdot n^{1/4}. \quad \blacksquare$$

*(Remark on $\varepsilon$ range: Since $\tilde{\mathsf{A}}$ runs in time $\mathrm{poly}(n, k) = \mathrm{poly}(n)$—making $O(k^2 \log n) = O(n \log n)$ oracle calls—and $e^{c_1'\varepsilon} = n^{o(1)}$ for $\varepsilon \le \log^{0.9} n$, the reduction is uniform PPT and non-vacuous throughout the full [HMSTY25] regime; indeed, even $\varepsilon \le c_0 \log n$ for $c_0 < \frac{1}{4 c_1'}$ remains poly-time with polynomial error $\ell = n^{\Omega(1)}$.)*

---

### Theorem 3 (Tightness of Theorem 1 for $\varepsilon = O(1)$ & $n^{1/4}$ Barrier for Perturbed-Reveal AWEC)

We next show that **neither** Theorem 1 (up to constants for $\varepsilon = O(1)$) **nor** the single-call perturbed-reveal AWEC protocol family (Protocol 6.1 and adaptive generalizations) can push beyond $n^{1/4}$.

> **Theorem 3A (Tightness of Theorem 1 for $\varepsilon = O(1)$).**
> For any fixed $\varepsilon > 0$ and all sufficiently large $n$ (depending on $\varepsilon$), there exists a pure $(\varepsilon, 0)$-DP mechanism $W = \mathsf{M}(Y)$ on $Y \leftarrow \{-1, 1\}^n$ and a poly-time distinguisher $F$ achieving
> $$\left|\mathbb{E}\bigl[F(R, Y_R, W) - F(R, Y_R^{(I)}, W)\bigr]\right| \ge \frac{\varepsilon}{10 \sqrt{n}}.$$
> Hence no predictor in Theorem 1 can violate $(\varepsilon, 0)$-DP when $\gamma \le \frac{\varepsilon}{10 \sqrt{n}}$, matching Theorem 1's threshold $\gamma = \Theta(e^\varepsilon/\sqrt{n})$ up to a constant factor for $\varepsilon = O(1)$ (the $e^\varepsilon$ vs. $\varepsilon$ dependence is not matched as $\varepsilon$ grows).

> **Theorem 3B ($n^{1/4}$ Barrier for Single-Call Perturbed-Reveal AWEC Protocols).**
> Fix any $\varepsilon > 0$, $\eta \in (0, 1/2)$, and
> $$\ell \ge \max\left(\frac{4 \ln(\max(1000, 4/\eta))}{\varepsilon},\; C_\eta \frac{n^{1/4}}{\sqrt{\varepsilon}}\right), \qquad C_\eta := \frac{2^{15/4}}{999}\,\eta^{-3/4}.$$
> There exists a uniform **pure $(\varepsilon, 0)$-DP**, $(\ell, 0.999)$-accurate inner-product channel $C_{\mathrm{priv,asym}}(\ell)$ (whose standard discrete-Laplace finite-precision version is realizable by a PPT $(\varepsilon, \mathrm{negl}(\kappa))$-CDP protocol assuming $\mathsf{OT}$) such that for **every** single-call perturbed-reveal protocol $\Gamma^{C_{\mathrm{priv,asym}}}$ of the form:
> 1. Sample $((X, U), (Y, V)) \leftarrow C_{\mathrm{priv,asym}}(\ell)$.
> 2. Alice samples $R \in \{0, 1\}^n$ from any distribution **independent of the channel outputs $((X, U), (Y, V))$** (in particular, independent of $(X, Y, \eta, e)$, computed from fresh local coins only—as in Protocol 6.1) and sends $(R, X_R)$ to Bob.
> 3. Bob samples $b \leftarrow \{0, 1\}$; if $b = 0$ he sends $\widehat{Y}_{-R} = Y_{-R}$, and if $b = 1$ he sends an arbitrary (possibly randomized, adaptively chosen) $\widehat{Y}_{-R} = \widetilde{Y}_{-R} \in \{-1, 1\}^{|{-R}|}$ computed from $(Y, V, R, X_R)$ and fresh coins.
> 4. Alice outputs $O_A = \langle X_{-R}, \widehat{Y}_{-R} \rangle$.
>
> There exist poly-time attackers $\widehat{\mathsf{A}}$ and $\widehat{\mathsf{B}}$ whose AWEC erasure-distinguishing advantage $p$ and erasure-prediction probability $q = \Pr[|\widehat{\mathsf{B}}(V_B) - O_A| \le 1000\ell \mid b = 1]$ satisfy
> $$p + q \ge 1 - \eta.$$
> In particular, for **every** fixed constant AWEC target $(\alpha, p, q)$ with $p + q < 1$—including [HMSTY25]'s $(0.001, 0.001, 0.001)$ and any target satisfying Wullschleger's sufficient amplification condition—every protocol in this class fails on $C_{\mathrm{priv,asym}}(\ell)$ once $\ell \ge C\,n^{1/4}/\sqrt{\varepsilon}$ (with $C$ depending on $1 - (p + q)$).

**Remark on Scope of Theorem 3B:**
1. *Barrier for Protocol 6.1, not for Open Problem #17:* The channel $C_{\mathrm{priv,asym}}(\ell)$ gives Alice a private noisy copy $U_1 = Y + \mathrm{Lap}(4/\varepsilon)^{\otimes n}$, so $(Y, U_1)$ already forms a noisy channel that trivially yields $\mathsf{OT}$ without invoking Protocol 6.1 at all. Theorem 3B therefore shows that the *single-call perturbed-reveal AWEC proof strategy* is stuck at $n^{1/4}$, rather than proving an $n^{1/4}$ complexity barrier for Open Problem #17 itself.
2. *$\varepsilon$-dependence:* Theorem 3B's threshold $n^{1/4}/\sqrt{\varepsilon}$ matches Theorem 2's $e^{-c_1'\varepsilon} n^{1/4}$ up to constants for $\varepsilon = O(1)$, while leaving an exponential gap in $\varepsilon$ for super-constant $\varepsilon$.

#### Proof of Theorem 3A & 3B

**Proof of 3A:** Define $W = Y + \eta$ where $\eta \leftarrow \mathrm{Lap}(2/\varepsilon)^{\otimes n}$. Because changing one coordinate $Y_i \to -Y_i$ changes $\|Y\|_1$ by $2$, the Laplace mechanism guarantees $W$ is **pure $(\varepsilon, 0)$-DP**. Define $F(R, Z_R, W) := \mathbf{1}[\langle W_R, Z_R \rangle \ge |R| - 1]$. Conditioned on $R_I = 1$, we have $Y_I^{(I)} = -Y_I$ and therefore
$$\langle W_R, Y_R \rangle = |R| + S, \qquad \langle W_R, Y_R^{(I)} \rangle = |R| - 2 + S - 2\eta_I Y_I,$$
where $S := \sum_{j : R_j = 1} \eta_j Y_j$. Setting $S' := S - 2\eta_I Y_I = \sum_{j \in R \setminus \{I\}} \eta_j Y_j - \eta_I Y_I$, symmetry and independence of $\eta_I \sim \mathrm{Lap}(2/\varepsilon)$ imply that $S' \stackrel{d}{=} S$ conditioned on $(R, Y)$ (both are sums of $|R|$ i.i.d. $\mathrm{Lap}(2/\varepsilon)$ variables, with mean $0$ and variance $2|R|(2/\varepsilon)^2 = 8|R|/\varepsilon^2$). Hence
$$\mathbb{E}\bigl[F(R, Y_R, W) - F(R, Y_R^{(I)}, W) \;\big|\; R_I = 1, |R|\bigr] = \Pr[S \ge -1 \mid |R|] - \Pr[S' \ge 1 \mid |R|] = \Pr[-1 \le S < 1 \mid |R|].$$
Multiplying by $\Pr[R_I = 1] = \frac{1}{2}$ and averaging over $|R| = 1 + \mathrm{Bin}(n - 1, 1/2)$, the Local Central Limit Theorem yields distinguishing advantage
$$\frac{1}{2}\mathbb{E}\bigl[\Pr[-1 \le S < 1 \mid |R|, R_I = 1]\bigr] = (1 + o(1))\frac{\varepsilon}{2\sqrt{2\pi n}} > \frac{\varepsilon}{10\sqrt{n}}$$
for all sufficiently large $n$ (since $\frac{1}{2\sqrt{2\pi}} \approx 0.1995 > 0.1$). $\blacksquare$

**Proof of 3B:** Set $\delta_{\mathrm{acc}} := \min(0.001, \eta/4)$ and $\ell' := \ell / \ln(1/\delta_{\mathrm{acc}}) = \ell / \ln(\max(1000, 4/\eta))$. Define the channel $C_{\mathrm{priv,asym}}(\ell)$ on independent $X, Y \leftarrow \{-1, 1\}^n$ by sampling independent $\eta \leftarrow \mathrm{Lap}(4/\varepsilon)^{\otimes n}$ and $e \leftarrow \mathrm{Lap}(\ell')$, and setting:
- Alice's view: $U = (U_1, z)$ where $U_1 := Y + \eta$ and $z := \langle X, Y \rangle + e$.
- Bob's view: $V = z = \langle X, Y \rangle + e$.

*Validity & PPT realizability:* By hypothesis, $\ell \ge \frac{4\ln(\max(1000, 4/\eta))}{\varepsilon}$, so $\ell' \ge 4/\varepsilon$. As a function of $Y$ (for any fixed $X$), $U_1$ is $(\varepsilon/2, 0)$-DP ($\ell_1$-sensitivity $2$, scale $4/\varepsilon$) and $z$ is $(\varepsilon/2, 0)$-DP (sensitivity $2$, scale $\ell' \ge 4/\varepsilon$), so by basic composition $U = (U_1, z)$ is pure $(\varepsilon, 0)$-DP. As a function of $X$ (for any fixed $Y$), $V = z$ is pure $(\varepsilon/2, 0)$-DP. Moreover,
$$\Pr[|z - \langle X, Y \rangle| > \ell] = e^{-\ell/\ell'} = \delta_{\mathrm{acc}} = \min(0.001, \eta/4) \le 0.001,$$
so $C_{\mathrm{priv,asym}}(\ell)$ is $(\ell, 0.999)$-accurate and satisfies $\Pr[|e| > \ell] \le \eta/4$ for all $\eta \in (0, 1/2)$. *(For a finite-precision PPT $(\varepsilon, \mathrm{negl}(\kappa))$-CDP realization via semi-honest MPC from $\mathsf{OT}$, replace the continuous $\mathrm{Lap}(b)$ draws with discrete Laplace $\mathrm{DLap}(e^{-1/b})$ truncated at $\mathrm{poly}(\kappa, n, \ell)$: pure $(\varepsilon, 0)$-DP of the ideal functionality is preserved, truncation adds $\mathrm{negl}(\kappa)$ statistical distance, and every $\mathrm{DLap}(e^{-1/b})$ satisfies $\mathrm{Var}(\mathrm{DLap}(e^{-1/b})) = \frac{1}{2\sinh^2(1/(2b))} < 2b^2 = \mathrm{Var}(\mathrm{Lap}(b))$ strictly, so the exact Chebyshev bounds below hold verbatim.)*

Now fix any perturbed-reveal protocol $\Gamma$ in the theorem's class and let $m := |{-R}| \in \{0, \dots, n\}$, $S := \{i \in -R : \widetilde{Y}_i \neq Y_i\}$, and $d_H := |S| \in [0, m]$ (when $b = 1$). Set $\tau(m) := K \sqrt{m} / \varepsilon$ with $K := \sqrt{128 / \eta}$, and define $\beta := \Pr[d_H > \tau(m) \mid b = 1]$ (using strict inequality so that $m = 0 \implies d_H = 0 = \tau(0)$ falls into the complement $d_H \le \tau(m)$).

1. **Alice's erasure detector $\widehat{\mathsf{A}}(V_A)$:** Computes $T_A := \langle U_{1,-R}, \widehat{Y}_{-R} \rangle$ and outputs $1$ iff $T_A < m - \tau(m)$.
   Because $R$ is sampled independently of $((X, U), (Y, V))$ (hence of $(X, Y, \eta, e)$) and Bob's message $\widehat{Y}_{-R}$ is a function solely of $(Y, z, R, X_R)$ and Bob's fresh coins, the Laplace vector $\eta$ is **completely independent** of $(R, \widehat{Y}_{-R})$. Since $\mathrm{Lap}(4/\varepsilon)$ is symmetric, conditioned on $(R, \widehat{Y}_{-R})$, the noise sum $\sum_{i \in -R} \eta_i \widehat{Y}_i$ has mean $0$ and variance $m \cdot 2(4/\varepsilon)^2 = 32 m / \varepsilon^2$.
   - When $b = 0$: if $m = 0$, then $T_A = 0$ and $m - \tau(m) = 0$, so $\Pr[T_A < 0 \mid b = 0, m = 0] = 0 \le \eta/4$. If $m \ge 1$, then $T_A = m + \sum_{i \in -R} \eta_i Y_i$, and by Chebyshev,
     $$\Pr[\widehat{\mathsf{A}}(V_A) = 1 \mid b = 0, R] = \Pr\left[\sum_{i \in -R} \eta_i Y_i < -\tau(m)\right] \le \frac{32 m}{\varepsilon^2 \tau(m)^2} = \frac{32}{K^2} = \frac{\eta}{4}.$$
   - When $b = 1$ and $d_H > \tau(m)$ (which forces $m \ge 1$ and $\tau(m) > 0$): $T_A = (m - 2 d_H) + \sum_{i \in -R} \eta_i \widetilde{Y}_i < m - 2\tau(m) + \sum_{i \in -R} \eta_i \widetilde{Y}_i$, so
     $$\Pr[\widehat{\mathsf{A}}(V_A) = 1 \mid b = 1, d_H > \tau(m), R] \ge 1 - \Pr\left[\sum_{i \in -R} \eta_i \widetilde{Y}_i > \tau(m)\right] \ge 1 - \frac{32}{K^2} = 1 - \frac{\eta}{4}.$$
   Averaging over $R$ and Bob's coins, Alice's distinguishing advantage satisfies
   $$p \ge \beta\left(1 - \frac{\eta}{4}\right) - \frac{\eta}{4} \ge \beta - \frac{\eta}{2}. \tag{4}$$

2. **Bob's adaptive linear predictor $\widehat{\mathsf{B}}(V_B)$ (when $b = 1$):**
   Knowing $z, R, X_R, Y, d_H$, Bob outputs (with convention $0$ if $m = 0$):
   $$\widehat{\mathsf{B}}(V_B) := \left(1 - \frac{2 d_H}{m}\right)\bigl(z - \langle X_R, Y_R \rangle\bigr).$$
   If $m = 0$, then $O_A = \widehat{\mathsf{B}}(V_B) = 0$ identically (zero error). For $m \ge 1$, let $W := \langle X_{-R}, Y_{-R} \rangle$. Then $z - \langle X_R, Y_R \rangle = W + e$, while $O_A = \langle X_{-R}, \widetilde{Y}_{-R} \rangle = W - 2\sum_{i \in S} X_i Y_i$, so
   $$O_A - \widehat{\mathsf{B}}(V_B) = -2\left(\sum_{i \in S} X_i Y_i - \frac{d_H}{m} W\right) - \left(1 - \frac{2 d_H}{m}\right) e.$$
   Because $R$ is independent of $(X, Y, e)$ and $X_{-R}$ is independent of $(Y, R, X_R, e, \text{Bob's coins})$, while $z$ depends on $X_{-R}$ **only** through $W = \langle X_{-R}, Y_{-R} \rangle$, conditioned on $(Y, R, X_R, W, e, \text{Bob's coins})$ (which fixes $S$ and $d_H$), the vector $P := (X_i Y_i)_{i \in -R}$ is **uniformly distributed** over $\{v \in \{-1, 1\}^m : \sum_i v_i = W\}$. Thus $\sum_{i \in S} P_i = 2H - d_H$ where $H \sim \mathrm{Hypergeometric}(m, \frac{m + W}{2}, d_H)$, yielding conditional mean $\mathbb{E}[\sum_{i \in S} P_i \mid W, S] = \frac{d_H}{m} W$ and conditional variance:
   - If $m = 1$ (so $d_H \in \{0, 1\}$) or $d_H = 0$, then $\sum_{i \in S} P_i = \frac{d_H}{m} W$ deterministically, so $\mathrm{Var}(\sum_{i \in S} P_i \mid W, S) = 0 \le d_H$.
   - If $m \ge 2$ and $d_H \ge 1$, then
     $$\mathrm{Var}\left(\sum_{i \in S} P_i \;\middle|\; W, S\right) = 4 d_H \frac{m+W}{2m}\frac{m-W}{2m}\frac{m - d_H}{m - 1} \le d_H,$$
     using $\frac{m+W}{2m}\frac{m-W}{2m} \le \frac{1}{4}$ and $\frac{m - d_H}{m - 1} \le 1$.

   With $C_\eta = \frac{1}{999}\sqrt{\frac{16 K}{\eta}} = \frac{2^{15/4}}{999}\eta^{-3/4}$, whenever $\ell \ge C_\eta n^{1/4}/\sqrt{\varepsilon}$ and $d_H \le \tau(m) \le K \sqrt{n}/\varepsilon$, we have $(999 \ell)^2 \ge \frac{16}{\eta} \tau(m) \ge \frac{16}{\eta} d_H$. By Chebyshev's inequality,
   $$\Pr\left[\left|2\left(\sum_{i \in S} P_i - \frac{d_H}{m} W\right)\right| > 999\ell \;\middle|\; d_H \le \tau(m)\right] \le \frac{4 d_H}{(999\ell)^2} \le \frac{\eta}{4}.$$
   Since $|1 - 2 d_H / m| \le 1$ for all $d_H \in [0, m]$ and $\Pr[|e| > \ell] = \delta_{\mathrm{acc}} \le \eta/4$, a union bound yields
   $$q = \Pr\bigl[|O_A - \widehat{\mathsf{B}}(V_B)| \le 1000\ell \mid b = 1\bigr] \ge (1 - \beta) - \frac{\eta}{4} - \frac{\eta}{4} = 1 - \beta - \frac{\eta}{2}. \tag{5}$$

Summing (4) and (5) cancels $\beta$ identically: $p + q \ge 1 - \eta$. $\blacksquare$

---

## 3. Structural Insight on the Remaining Gap $[n^{1/4}, o_\varepsilon(\sqrt{n}))$

Why does the $n^{1/4}$ barrier appear for Protocol 6.1, and what remains open for Open Problem #17?

1. **The Open Gap $[n^{1/4}, o_\varepsilon(\sqrt{n}))$ ($\mathsf{KA}$ vs. $\mathsf{OT}$):**
   No black-box separation of two-party CDP inner product from Key Agreement is currently known. Consequently, it remains completely open whether $\mathsf{KA}$ (or an intermediate primitive between $\mathsf{KA}$ and $\mathsf{OT}$) suffices to build $(\varepsilon, \delta)$-CDP inner product at some error scale in $[n^{1/4}, o_\varepsilon(\sqrt{n}))$, or whether every $o_\varepsilon(\sqrt{n})$-error protocol implies $\mathsf{OT}$ (matching the open question stated in [HMSTY25, §1.2]).
2. **Informal Information-Theoretic Remark:**
   In the unbounded-computation setting, classical results on correlated randomness (e.g., Kilian; Wolf–Wullschleger; Maji–Prabhakaran–Rosulek) informally show that finite correlated-randomness channels that are not trivially simulatable without cryptography are information-theoretically $\mathsf{OT}$-complete. However, unbounded-computation IT-$\mathsf{OT}$ completeness says nothing about *efficient* black-box reductions or the computational cryptographic complexity of two-party CDP inner product.
3. **Why Protocol 6.1 Stops at $n^{1/4}$ (and What Crossing $n^{1/4}$ Requires):**
   Look closely at our barrier channel $C_{\mathrm{priv,asym}}(\ell)$ in Theorem 3B:
   - Because Alice receives $U_1 = Y + \mathrm{Lap}(4/\varepsilon)^{\otimes n}$ *privately* (hidden from Bob), $(Y, U_1)$ is **itself** a noisy channel from Bob to Alice that directly yields $\mathsf{OT}$ without using $z$ at all.
   - Conversely, if $U_1$ were placed in the **public transcript** $T$ (so $(Y, U_1)$ is publicly shared and yields no $\mathsf{OT}$), then Bob *knows* $U_1$ and—information-theoretically—could resample $\widetilde{Y}_{-R}$ from the posterior $P(Y_{-R} \mid U_{1,-R})$, completely defeating Alice's $\langle U_{1,-R}, \widehat{Y}_{-R} \rangle$ test and allowing $k = \Theta(n)$ (hence $\ell = o_\varepsilon(\sqrt{n})$).
   - **The bottleneck separating $n^{1/4}$ from $o_\varepsilon(\sqrt{n})$ for Protocol 6.1** is therefore structural and computational: for an arbitrary black-box CDP protocol $\Pi$, Bob cannot efficiently sample from the posterior $P(Y \mid T)$ of an arbitrary transcript $T$, and a single-call perturbed-reveal protocol cannot simultaneously handle private noisy leakage $U_1 \notin V_B$ and public transcript leakage $U_1 \in V_B$. Crossing $n^{1/4}$ toward $\mathsf{OT}$ will require either (a) a combiner/dichotomy extracting $\mathsf{OT}$ from private leakage $(Y, U)$ whenever Alice detects $\Theta(n)$-flips *together with* a mechanism handling public leakage, or (b) a multi-call / non-linear $\mathsf{OT}$ construction outside the single-call perturbed-reveal AWEC family.

---

## 4. Self-Adversarial Audit

| Audit Dimension | Verification |
|---|---|
| **Computational vs. Statistical DP** | Theorem 1's $\mathsf{G}_{\gamma, n}^F$ uses $s \le \lceil 32 \gamma^{-2} \ln(24 n^2) \rceil = O(n \log n)$ oracle calls to $F$ and $O(\log n)$ random bits for $U$. Thus $\tilde{\mathsf{A}}^{\mathsf{A}}$ is **uniform PPT** and translates directly to poly-size circuits for Definition 4.1/4.2 CDP (Proposition 4.5 of [HMSTY25]). |
| **Uniform vs. Non-Uniform Adversaries** | Unlike dyadic bucketing (which requires choosing the best scale $t_j^*$ via non-uniform advice or channel sampling), sampling $U \leftarrow \{0, \frac{1}{M}, \dots, \frac{M-1}{M}\}$ is **100% uniform, oblivious, and requires zero oracle calls to $C$**. It adds zero non-uniformity beyond [HMSTY25]'s Proposition 4.5. |
| **Hidden Edge Cases in Theorem 1** | (i) Range check: $D(t) \in [0, 1]$ and $\mathbb{E}[D] \ge 2\gamma$ forces $\gamma \le 1/2$ automatically; in Section 6.1, $\gamma = \frac{1}{2000k} \le \frac{1}{2000}$ (since $k \ge 1$ for w.l.o.g. $\ell \ge 1$). (ii) Discretization: $M = 4n^2$ ensures all grid points strictly in $(aM, bM)$ lie in $\{0, \dots, M-1\}$ (even when $b = 1$) with error $\le \frac{1}{4n^2}$. (iii) Fresh $r_\ell$ and fresh internal $F$-coins give exact i.i.d. Hoeffding bounds in Step 3. |
| **Collision Term in Section 6.1** | Replaces Eq. (14) of [HMSTY25] ($\Pr[Y_I^* = Y_I] \ge 0.9\,\Pr[Y_I^* = Z_I]$, which implicitly used independence of $\{Y_I^* = Z_I\}$ and $B$) with the unconditional union bound $\Pr[Y_I^* = Y_I] \ge \Pr[\mathsf{G} = Z_I] - \frac{k}{2n}$, which is airtight and negligible since $\frac{k}{2n} \ll \frac{1}{\sqrt{n}}$. |
| **Exact $(\varepsilon, \delta)$ & Confidence** | $\varepsilon \le \log^{0.9} n$ (same as [HMSTY25]; even $\varepsilon \le c_0 \log n$ works). $\delta \le \frac{1}{3n}$ is dictated by Section 6.2 (Section 6.1 only needs $\delta \ll e^\varepsilon / \sqrt{n}$). Accuracy confidence $0.999$ is unchanged (required by Wullschleger's $44(\alpha' + p') < 1 - q'$). |
| **Edge Cases in Theorem 3A & 3B** | (i) Theorem 3A uses the exact identity $\langle W_R, Y_R^{(I)} \rangle = |R| - 2 + S - 2\eta_I Y_I$ with $S - 2\eta_I Y_I \stackrel{d}{=} S$ by Laplace symmetry. (ii) Theorem 3B explicitly requires $R$ independent of $((X, U), (Y, V))$, ensuring both $\eta \perp (R, \widehat{Y}_{-R})$ in Step 1 and $X_{-R} \perp (Y, R, X_R, e, \text{coins})$ in Step 2. (iii) Strict $\beta = \Pr[d_H > \tau(m) \mid b=1]$ and explicit $m \in \{0, 1\}$ checks eliminate boundary division-by-zero issues. (iv) $\ell' = \ell / \ln(\max(1000, 4/\eta))$ handles all $\eta \in (0, 1/2)$ uniformly. (v) Discrete Laplace $\mathrm{DLap}(e^{-1/b})$ provides a finite-precision PPT $(\varepsilon, \mathrm{negl}(\kappa))$-CDP realization via $\mathsf{OT}$ with strictly smaller variance than $\mathrm{Lap}(b)$. |

---

## 5. Numerical Consistency Harness (`verify.py`)

The standalone pure-Python consistency harness [verify.py](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-17/verify.py) (not a formal proof check; runs under `python3 -I verify.py` in ~11 s with exit code `0`) executes 6 verification suites plus an informational scaling table:

1. **Test 1 (Parseval & Markov Tightness):** Exhaustively verifies $\mathbb{E}_i[\Delta_i^2] \le 1/n$ and $\mathbb{E}_i[|\Delta_i|] \le 1/\sqrt{n}$ over all $2^{12}$ inputs for Dictator, Majority($m \in \{3,5,9,11\}$), Parity, Random Boolean, and Randomized $[0, 1]$-valued functions; confirms $\mathrm{Majority}(m)$ achieves $\Pr_i[|\Delta_i| \ge t] / (1/(n t^2)) \to 2/\pi \approx 0.6366$.
2. **Test 2 (Analytic Formula Comparison on Synthetic $(D, \Delta)$ Distributions):** At $n = 10^8$, $\gamma = 1.5 \times 10^{-3} \in (4(1 + e^{0.5})/\sqrt{n},\, n^{-1/3})$, compares [HMSTY25]'s Lemma C.4 Markov scale $2/(n(\gamma/16)^2) = 1.0000$ and a stylized fixed-threshold rule against Theorem 1's exact worst-case analytic bounds across 4 synthetic $(D, \Delta)$ regimes; Theorem 1's bounds break DP in all 4 regimes.
3. **Test 3 (Synthetic-Oracle Monte Carlo with Exact $M = 4 n^2$):** At $n = 40000$, $M = 4n^2 = 6.4 \times 10^9$, $\gamma = 0.06$, $\varepsilon = 0.2$ over $25{,}000$ trials with worst-case adversarial $\Delta = 0.10$, empirical $\Pr[\text{hit}] = 0.11264$ (Theorem 1 LB $0.04000$) and $\Pr[\text{err}] = 0.00048$ (Theorem 1 UB $0.02000$), breaking DP by **$192.13\times$**.
4. **Test 4 (End-to-End Execution of Literal Algorithm $\mathsf{G}_{\gamma, n}^F$ on a Concrete $(Z, W, F)$ Instance):** Runs the literal Steps 1–4 algorithm $\mathsf{G}_{\gamma, n}^F(I, Z_{-I}, W)$ (masking out $Z_I$, with exact $M = 4 n^2$ and $s = \lceil 32 \ln(24 n^2)/u^2 \rceil$) on $n = 2500$, $W = (S, Z_S)$ ($|S| = 1500$), and $F(r, z_r, w) = \mathbf{1}[(z_r)_{r \cap S} = w_{r \cap S}] \cdot \mathrm{Maj}(r_{0..98})$ (measured hypothesis advantage $0.1520 \ge \gamma = 0.12$). Over 250 full trials ($2{,}991{,}795$ real bitstring oracle queries), empirical $\Pr[\text{hit}] = 0.5040$ (Theorem 1 bound $\ge 0.0400$) and $\Pr[\text{err}] = 0.0000$ (Theorem 1 bound $\le 0.0800$).
5. **Test 5 (Theorem 3B $n^{1/4}$ Barrier on Pure $(\varepsilon, 0)$-DP $C_{\mathrm{priv,asym}}$):** Verifies the hypergeometric mean/variance identity (`emp_var = 21.456` vs. `exact = 21.877 <= d = 25`) and discrete-Laplace variance bound $\mathrm{Var}(\mathrm{DLap}(e^{-1/b})) < 2b^2$, then sweeps $d_H \in [0, 4000]$ at $n = 16000$, $\varepsilon = 1$, $\ell = 2 n^{1/4} \approx 22.49$ using **one fixed $d_H$-independent threshold** $m - \tau$ ($\tau = 1011.9$) for Alice and a strict $3\ell$ window ($\ll 1000\ell$) for Bob: Alice's $p$ rises from $0.00$ to $0.98$ while Bob's $q$ falls from $1.00$ to $0.55$, with **$\min_{d_H}(p + q) = 0.9982$**.
6. **Test 6 (Theorem 3A Tightness with Corrected Identity):** Directly samples $|R| = 1 + \mathrm{Bin}(n-1, 1/2)$ conditioned on $R_I = 1$ and evaluates $F(R, Y_R, W) = \mathbf{1}[|R| + S_{-I} + \eta_I Y_I \ge |R|-1]$ vs. $F(R, Y_R^{(I)}, W) = \mathbf{1}[|R| - 2 + S_{-I} - \eta_I Y_I \ge |R|-1]$ across $n \in \{400, 1600, 6400, 25600\}$ (160,000 trials each), confirming $\gamma \sqrt{n}/\varepsilon \approx 0.19$–$0.22$ (matching the LCLT constant $\frac{1}{2\sqrt{2\pi}} = 0.1995 > 0.1$).
7. **Informational Scaling Table:** Tabulates the $n^{1/12}$ threshold gain from $n^{1/6}$ to $n^{1/4}$ across $n \in [10^6, 10^{18}]$.
