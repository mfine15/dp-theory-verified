# Differential Privacy Open Problems & Lean 4 Formalizations

Research drafts, manuscripts (`.tex`/`.pdf`), numerical sanity scripts, AI-model referee reports, and Lean 4 formalizations for open problems in differential privacy.

## Read this before citing or sharing

1. **No human peer review yet.** Every referee report and Lean audit in this repository (`REFEREE_*.md`, `REVIEW_*.md`, `SPEC_AUDIT_BATCH1_ASTRA.md`) was produced by AI models (`gpt-6.3-astra`, `gemini-4-neon`, `claude-fable-5-2`), not human reviewers. Treat paper-only proofs as unreviewed preprints until checked by a human expert.
2. **Only `HG05` is formalized in Lean 4 without external mathematical assumptions.** All 19 Lean paper modules pass Lean 4's kernel axiom allowlist (`{propext, Classical.choice, Quot.sound}`, zero `sorry`), but **axiom hygiene does not prove paper equivalence**. Our own statement-only audit ([`lean-dp/SPEC_AUDIT_BATCH1_ASTRA.md`](lean-dp/SPEC_AUDIT_BATCH1_ASTRA.md)) explicitly concludes: **"Do not certify blanket paper equivalence."** Across the 12 modules audited so far, **0** received an unrestricted `PASS`, **5** received `PASS WITH EXPLICIT SCOPE NOTE`, and **7** received `FAIL` (due to external textbook/concentration/VC/DISJ/PABI `Prop` premises or scope gaps). The remaining 7 modules (`Papers 01, 03, 04, 05, 08, 09, 14`) have not yet been audited after witness additions, and their hashes in [`lean-dp/SPEC_LEDGER.md`](lean-dp/SPEC_LEDGER.md) are currently stale pending a ledger refresh in progress.
3. **`lake build` currently checks only the 4 core library files, not the 19 paper modules or `Audit.lean`.** [`lean-dp/DPTheory.lean`](lean-dp/DPTheory.lean) imports only `Defs`, `Composition`, `Mechanisms`, and `Information`. A green `lake build` does not compile any file under `lean-dp/DPTheory/Papers/`. Until unified build wiring and CI are added, each paper module must be checked individually with `lake env lean DPTheory/Papers/<File>.lean`.
4. **`verify.py` scripts are weak evidence.** They test small numerical examples and inequalities, not proof soundness. Several tracks that our own AI referees marked **REFUTED** (`hg-04/neon`, `hg-09/neon`, `moonshot-01/neon`) still pass `verify.py`.
5. **Cross-document staleness.** [`papers/prob-10`](papers/prob-10/) and [`holy-grails/moonshot-01-dynamic-herdisc`](holy-grails/moonshot-01-dynamic-herdisc/) were written before `HG05` and still state that the $T^{1/4}$–$T^{1/3}$ continual turnstile distinct-counting gap is open.
6. **Unrevised drafts remain in `papers/`.** Nine directories under `papers/` (`prob-02, 03, 07, 08, 18, 19, 20, 22, 23`) are unrevised Round-1 `MAJOR REVISION` markdown drafts with no TeX or PDF and are excluded from the 17-paper compendium. Three of them (`prob-19`, `prob-22`, `prob-23`) still carry `PROVED (Full)` headers in `SOLUTION.md` even though their own `REFEREE_FABLE.md` reports find false statements and recommend withdrawing that label.

---

## Status Categories Used Below

- **Formalized (no external premises):** Main theorem formalized in Lean 4 on a concrete mechanism with no unproved mathematical premises beyond routine parameter/domain constraints.
- **Formalized (with external premises / scoped):** Compiles in Lean 4 with clean axioms, but either assumes external `Prop` premises (e.g., concentration, VC, DISJ, PABI, Stein IBP) or covers a narrower domain than the paper (e.g., finite alphabets, component reductions).
- **Proved on paper (AI-checked):** Complete written proof; passed AI-model refereeing with no known fatal error, but no Lean 4 formalization and no human peer review.
- **Partial / Main question open:** Solves a restricted regime, subproblem, or barrier; the headline question remains open.
- **Unresolved Major Revision:** Round-1 AI referee found fatal errors, false statements, or broken novelty claims; not revised.
- **Refuted (archived):** Failed adversarial AI audit; retained in the repository solely with its referee report for transparency.

---

## 1. Holy Grails (`holy-grails/`) and Moonshot #1

Every `astra/` track was cross-checked by `gemini-4-neon`; secondary `neon/` tracks were audited by `gpt-6.3-astra`. **No human peer review has occurred.**

| Track | Problem | Current Status | Lean 4 & SpecAudit Status | Manuscript (`.tex`/`.pdf`) |
|---|---|---|---|---|
| **HG #05** (`hg-05/astra`) | Event-level continual turnstile count-distinct in $\widetilde{O}(T^{1/4}\varepsilon^{-3/4})$ | **Formalized (no external premises)** | **`HG05_TurnstileQuarterPower.lean`** (968 decls). `SPEC_AUDIT_BATCH1_ASTRA`: **PASS WITH EXPLICIT SCOPE NOTE** (discrete PMF mechanism; reconstruction lower bound not in expanded ledger; `T=2` witness only). | [paper.pdf](holy-grails/hg-05/astra/paper.pdf) · [paper.tex](holy-grails/hg-05/astra/paper.tex) (28 pp) |
| **HG #06** (`hg-06/astra`) | Poly-time $\kappa$-free $\widetilde{O}(d/\alpha^2 + d/(\alpha\varepsilon))$ nonlinear GLMs without covariance release | **Formalized (with external premises)** | **`HG06_NonlinearGLM.lean`** (561 decls). **Partly verified:** worst-case privacy proved unconditionally; accuracy assumes `GoodDesignEvent` (probability for random data not formalized) and preconditioning lower bounds rest on assumed inputs. `SPEC_AUDIT_BATCH1_ASTRA`: **FAIL**. | [paper.pdf](holy-grails/hg-06/astra/paper.pdf) · [paper.tex](holy-grails/hg-06/astra/paper.tex) (33 pp) |
| **HG #08** (`hg-08/astra`) | Minimax rates for general convex $\ell_p$ & rectangular Schatten-$p$ DP-SCO/ERM ($2 \le p < \infty$) | **Partial / Proved on paper (AI-checked)** — resolves **Part B** ($2 \le p < \infty$); **Part A is not solved** | `HG08_LpSchattenSCO.lean` failed Round-2 audit (`MAJOR REVISION`, vector upper bounds & matrix risk incomplete); Round-2 fix in progress on remote host, not yet in repo. | [paper.pdf](holy-grails/hg-08/astra/paper.pdf) · [paper.tex](holy-grails/hg-08/astra/paper.tex) (39 pp) |
| **HG #01** (`hg-01/astra`) | $\Theta(\log^* N \cdot \log\log^* N)$ interior points, proper thresholds, VC-1 | **Proved on paper (AI-checked)** | Not formalized in Lean | [paper.pdf](holy-grails/hg-01/astra/paper.pdf) · [paper.tex](holy-grails/hg-01/astra/paper.tex) (32 pp) |
| **HG #07** (`hg-07/astra`) | Unweighted Hall ratio `PRDim`, $\mathrm{CD}^* \le 2$ vs. $3$ cutoff, proper/improper tradeoffs | **Proved on paper (AI-checked)** *(complementary `hg-07/neon` also revised)* | Not formalized in Lean | [paper.pdf](holy-grails/hg-07/astra/paper.pdf) · [paper.tex](holy-grails/hg-07/astra/paper.tex) (30 pp) |
| **HG #10** (`hg-10/astra` + `neon`) | Part I: $\Theta(\sqrt{n}/\log n)$ single- vs. multi-message shuffle separation; Part II: interactive LDP hierarchy | **Proved on paper (AI-checked)** | Not formalized in Lean | [paper.pdf](holy-grails/hg-10/paper.pdf) · [paper.tex](holy-grails/hg-10/paper.tex) (47 pp) |
| **HG #02** (`hg-02/astra`) | Multi-epoch random-reshuffling DP-SGD | **Partial** — worst-case transcript Rényi DP asymptotics through order $\alpha \le 2$ only; full multi-epoch reshuffling conjecture open | Not formalized in Lean | [paper.pdf](holy-grails/hg-02/astra/paper.pdf) · [paper.tex](holy-grails/hg-02/astra/paper.tex) (36 pp) |
| **HG #03** (`hg-03/astra`) | Polynomial-time marginal release (Vadhan 7.9) | **Main question remains open** — restricted SoS/SQ barriers proved; unrestricted poly-time exponent open | Not formalized in Lean | [paper.pdf](holy-grails/hg-03/astra/paper.pdf) · [paper.tex](holy-grails/hg-03/astra/paper.tex) (31 pp) |
| **HG #04** (`hg-04/astra`) | Sub-$\sqrt{n}$ two-party CDP $\Rightarrow$ OT | **Main question remains open** — restricted adaptive-reveal barrier proved; unrestricted implication open | Not formalized in Lean | [paper.pdf](holy-grails/hg-04/astra/paper.pdf) · [paper.tex](holy-grails/hg-04/astra/paper.tex) (33 pp) |
| **HG #09** (`hg-09/astra`) | Heterogeneous user-level DP heavy-user transition | **Partial** — bounded consensus and limiting two-tier model only; full HG-09 open | Not formalized in Lean | [paper.pdf](holy-grails/hg-09/astra/paper.pdf) · [paper.tex](holy-grails/hg-09/astra/paper.tex) (34 pp) |
| **Moonshot #1** (`moonshot-01-dynamic-herdisc/astra`) | Dynamic hereditary discrepancy / causal reconstruction trees | **Partial** — input-domain-dependent fourth-root barrier; still refers to $T^{1/4}$–$T^{1/3}$ turnstile gap as open (closed by HG #05) | Not formalized in Lean | [paper.pdf](holy-grails/moonshot-01-dynamic-herdisc/astra/paper.pdf) · [paper.tex](holy-grails/moonshot-01-dynamic-herdisc/astra/paper.tex) (30 pp) |
| **Refuted `neon/` tracks** | `hg-02/neon`, `hg-03/neon`, `hg-04/neon`, `hg-05/neon`, `hg-06/neon`, `hg-08/neon`, `hg-09/neon`, `moonshot-01/neon` | **Refuted (archived)** — fatal flaws found by `gpt-6.3-astra` (see each `REFEREE_ASTRA.md`). Note `hg-01/neon` was also superseded by `hg-01/astra`. | None | Archived markdown only |

---

## 2. Lean 4 Formalizations (`lean-dp/`)

Core library: [`DPTheory/Defs.lean`](lean-dp/DPTheory/Defs.lean), [`DPTheory/Composition.lean`](lean-dp/DPTheory/Composition.lean), [`DPTheory/Mechanisms.lean`](lean-dp/DPTheory/Mechanisms.lean), [`DPTheory/Information.lean`](lean-dp/DPTheory/Information.lean), plus [`DPTheory/Audit.lean`](lean-dp/DPTheory/Audit.lean).

### Statement-Only SpecAudit Batch 1 ([`lean-dp/SPEC_AUDIT_BATCH1_ASTRA.md`](lean-dp/SPEC_AUDIT_BATCH1_ASTRA.md))

Audited 12 of the 19 paper modules from extracted kernel type signatures alone (no proofs or comments). **Result: 0 unrestricted `PASS`, 5 `PASS WITH EXPLICIT SCOPE NOTE`, 7 `FAIL`.**

| Module | SpecAudit Verdict | Why (per `SPEC_AUDIT_BATCH1_ASTRA.md`) |
|---|---|---|
| [`HG05_TurnstileQuarterPower.lean`](lean-dp/DPTheory/Papers/HG05_TurnstileQuarterPower.lean) | **PASS (scoped)** | Unconditional online privacy + accuracy on concrete discrete PMF mechanism; reconstruction lower bound omitted from expanded ledger; `T=2` witness only. |
| [`Paper02_TwoPartyCDP.lean`](lean-dp/DPTheory/Papers/Paper02_TwoPartyCDP.lean) | **PASS (scoped)** | Unconditional statistical predictor, Fejér example, and integer-channel barrier; PPT OT theorem and continuous unfloored version not certified. |
| [`Paper11_NonConvexSCO.lean`](lean-dp/DPTheory/Papers/Paper11_NonConvexSCO.lean) | **PASS (scoped)** | Unconditional smooth non-convex output rates and pure-DP bounds under stated regularity; lower-bound quantifier order restricts to loss-oblivious procedures; gradient count not typed. |
| [`Paper13_ShuffleDP.lean`](lean-dp/DPTheory/Papers/Paper13_ShuffleDP.lean) | **PASS (scoped)** | Unconditional for finite message and finite public-coin alphabets; does not extend to standard Borel spaces. |
| [`Paper16_Waterfilling.lean`](lean-dp/DPTheory/Papers/Paper16_Waterfilling.lean) | **PASS (scoped)** | Unconditional conditional-CMI frontier, group converse, and rotated harmonic collapse; sparse-PCA projector risk $\le 1/4$ and computational claims not certified. |
| [`Paper06_Halfspaces.lean`](lean-dp/DPTheory/Papers/Paper06_Halfspaces.lean) | **FAIL** | Adaptive privacy unconditional; LP/PAC utility assumes external concentration bounds and `HalfspaceRelativeVCBound`. |
| [`Paper07_StreamingPanDP.lean`](lean-dp/DPTheory/Papers/Paper07_StreamingPanDP.lean) | **FAIL** | Multi-pass lower bound assumes external DISJ blackboard communication lower bound with uniform constant $c_0$. |
| [`Paper10_NonSmoothSCO.lean`](lean-dp/DPTheory/Papers/Paper10_NonSmoothSCO.lean) | **FAIL** | 1D privacy unconditional; source Theorem 3 admits a compiled stability counterexample under domain-only Lipschitzness; risk bounds do not link to concrete sample law / query counts; $d$-dim proxy & ReSQue not formalized. |
| [`Paper12_MultiEpochPABI.lean`](lean-dp/DPTheory/Papers/Paper12_MultiEpochPABI.lean) | **FAIL** | Cyclic/bounded upper bounds assume external `FMTT18Prop21` / `PABIChainBound` and checkpoint premises rather than deriving them from replacement SGD. |
| [`Paper15_SparsePCA.lean`](lean-dp/DPTheory/Papers/Paper15_SparsePCA.lean) | **FAIL** | GSPPM privacy unconditional; accuracy and lower bounds assume external spiked-Gaussian concentration, score, and approximation premises. |
| [`Paper17_SyntheticInference.lean`](lean-dp/DPTheory/Papers/Paper17_SyntheticInference.lean) | **FAIL** | Banded release privacy and Gaussian location minimax lower bound unconditional; composition/Blackwell firewall assume external premises; audit also flagged a false mean-IPM $\Rightarrow W_1$ direction in the source text. |
| [`HG06_NonlinearGLM.lean`](lean-dp/DPTheory/Papers/HG06_NonlinearGLM.lean) | **FAIL** | Wrapper privacy unconditional; accuracy assumes `GoodDesignEvent` (probability for random data unformalized); preconditioning lower bounds assume `SpikedGaussianScoreAssumptions` / `RandomProjectorOverlapTail`. |

### Remaining 7 Modules (Not Yet Statement-Audited; Ledger Hashes Currently Stale)

These 7 modules passed per-file Lean compilation and earlier AI proof audits, then had append-only witness/control sections added; their SHA-256 hashes in [`lean-dp/SPEC_LEDGER.md`](lean-dp/SPEC_LEDGER.md) do not currently match disk until the ledger refresh and Batch-2 statement-only audit finish:
- [`Paper01_TwoTroppSoS.lean`](lean-dp/DPTheory/Papers/Paper01_TwoTroppSoS.lean)
- [`Paper03_CompFDP.lean`](lean-dp/DPTheory/Papers/Paper03_CompFDP.lean)
- [`Paper04_VCPacking.lean`](lean-dp/DPTheory/Papers/Paper04_VCPacking.lean)
- [`Paper05_ProperPureDP.lean`](lean-dp/DPTheory/Papers/Paper05_ProperPureDP.lean)
- [`Paper08_TurnstileCountDistinct.lean`](lean-dp/DPTheory/Papers/Paper08_TurnstileCountDistinct.lean)
- [`Paper09_MatrixFact.lean`](lean-dp/DPTheory/Papers/Paper09_MatrixFact.lean)
- [`Paper14_LDPHierarchy.lean`](lean-dp/DPTheory/Papers/Paper14_LDPHierarchy.lean)

### Compiling Lean Modules Locally

```bash
cd lean-dp
lake build                                                  # builds ONLY the 4 core modules (Defs, Composition, Mechanisms, Information)
lake env lean DPTheory/Audit.lean                           # runs axiom gate on the 4 core modules
lake env lean DPTheory/Papers/HG05_TurnstileQuarterPower.lean  # compiles HG05 + its 968-declaration axiom gate
```

---

## 3. Compendium Papers & Unrevised Drafts (`papers/`)

`papers/compendium/DP_Theory_Book_Compendium.pdf` (508 pages) collects **17** revised papers (AI-refereed only, no human peer review):
- **14** have individual directories with TeX + PDF under `papers/`: `prob-01`, `prob-04`, `prob-05`, `prob-06`, `prob-09`, `prob-10` *(note: still calls the $T^{1/4}$–$T^{1/3}$ turnstile gap open, predating `HG05`)*, `prob-11`, `prob-12`, `prob-13`, `prob-14`, `prob-15`, `prob-16`, `prob-17`, `prob-21`.
- **3** are standalone manuscripts under `papers/compendium/cloud-papers/` (with sources in `papers/compendium/cloud-papers-src/`): `paper1_waterfilling_book.pdf` (Paper 16), `paper2_comp_fdp_book.pdf` (Paper 03), `paper3_synthetic_inference.pdf` (Paper 17).

### Unrevised Round-1 `MAJOR REVISION` Drafts (Excluded from Compendium — No TeX/PDF)

The remaining **9** `papers/prob-*` directories contain only Round-1 markdown drafts (`SOLUTION.md`, `REFEREE_FABLE.md`, `verify.py`) that failed Round-1 AI review and were **not** revised or included in the compendium:

| Directory | Topic | Status | Referee Note (`REFEREE_FABLE.md`) |
|---|---|---|---|
| [`papers/prob-02`](papers/prob-02/) | Linear query release / $\gamma_2$ | **Unresolved Major Revision** | Headline novelty claim false (already in Edmonds–Nikolov–Ullman STOC 2020). |
| [`papers/prob-03`](papers/prob-03/) | Minimal crypto for DP query release | **Unresolved Major Revision** | Lemma 1.2 contains a false step. |
| [`papers/prob-07`](papers/prob-07/) | JDP linear contextual bandits | **Unresolved Major Revision** | Lemma 1 union bound error; not revised. |
| [`papers/prob-08`](papers/prob-08/) | Adaptive Data Analysis (ADA) | **Unresolved Major Revision** | Round-1 Major Revision; not revised. |
| [`papers/prob-18`](papers/prob-18/) | Private APSP distances | **Unresolved Major Revision** | Novelty gap & repairs unapplied. |
| [`papers/prob-19`](papers/prob-19/) | Node-DP subgraph counting | **Unresolved Major Revision** | **`SOLUTION.md` still says `PROVED (Full)`**, which `REFEREE_FABLE.md` explicitly says must be withdrawn due to 3 blocking flaws. |
| [`papers/prob-20`](papers/prob-20/) | Poly-time DP GMM learning | **Unresolved Major Revision** | Blocking Round-1 issues unrevised. |
| [`papers/prob-22`](papers/prob-22/) | Sublinear group privacy | **Unresolved Major Revision** | **`SOLUTION.md` still says `PROVED (Full)`**, while `REFEREE_FABLE.md` identifies three false statements as written. |
| [`papers/prob-23`](papers/prob-23/) | Adaptive / concurrent $f$-DP filters | **Unresolved Major Revision** | **`SOLUTION.md` still says `PROVED (Full)`**, while `REFEREE_FABLE.md` returns `MAJOR REVISION`; unrevised. |

---

## 4. Batch-2 Open Problems (`batch2-open-problems/`, `#24–#35`)

All 12 problems are currently markdown (`SOLUTION.md`, `REFEREE_FABLE.md`, `REFEREE_FABLE_R2.md`, `REVISION_NOTES.md`, `verify.py`); none are formalized in Lean 4, and **all 12 Round-2 AI referee verdicts are `MINOR REVISION` (none `ACCEPT`)**. LaTeX/PDF conversion is starting (`prob-24` in progress).

| Dir | Topic | Scope / Status | Round-2 AI Verdict (`REFEREE_FABLE_R2.md`) |
|---|---|---|---|
| [`prob-24`](batch2-open-problems/prob-24/) | Poly-time heavy-tailed mean estimation ($k$-th moment) | **Partial** — $k > 2$ poly-time algorithm proved; $k = 2$ with unknown anisotropic $\Sigma$ remains open | `MINOR REVISION` (0 P0, 4 P1, 7 P2) |
| [`prob-25`](batch2-open-problems/prob-25/) | Private distribution testing | **Proved on paper (AI-checked, minor rev)** | `MINOR REVISION` (0 P0) |
| [`prob-26`](batch2-open-problems/prob-26/) | Edge-DP densest subgraph, matching, spectral/cut | **Proved on paper (AI-checked, minor rev)** | `MINOR REVISION` (0 P0) |
| [`prob-27`](batch2-open-problems/prob-27/) | Explicit constants for private Euclidean $k$-means/$k$-median | **Proved on paper (AI-checked, minor rev)** | `MINOR REVISION` (0 P0) |
| [`prob-28`](batch2-open-problems/prob-28/) | Non-Euclidean ($\ell_p$ & Schatten-$p$) DP-SCO | **Partial** — pure-DP resolved; approximate-DP gaps left open here (later addressed for $2 \le p < \infty$ in `HG #08`) | `MINOR REVISION` (0 P0) |
| [`prob-29`](batch2-open-problems/prob-29/) | Private online experts & proper online classification | **Proved on paper (AI-checked, minor rev)** | `MINOR REVISION` (0 P0) |
| [`prob-30`](batch2-open-problems/prob-30/) | Adaptive machine unlearning vs. DP in SCO | **Partial** — calls itself *Partially Resolved* | `MINOR REVISION` (0 P0, 8 P1, 11 P2) |
| [`prob-31`](batch2-open-problems/prob-31/) | Exact leading constant in continual counting ($\frac{1}{\pi}\ln T$) | **Needs R3 re-audit** — Round-2 report has **1 P0 (`R2-P0-1`)**: Proposition 2(3) was false when $\ln(\mu T) = o(\ln T)$. `REVISION_NOTES.md` claims a fix, with no Round-3 referee report confirming it. | `MINOR REVISION` (**1 P0**, unverified fix) |
| [`prob-32`](batch2-open-problems/prob-32/) | Pure-DP design-adaptive regression & GLMs | **Partial** — pure-DP proved; linear-in-$d$ approximate-DP GLMs explicitly left open here (addressed in `HG #06`) | `MINOR REVISION` (0 P0) |
| [`prob-33`](batch2-open-problems/prob-33/) | Multi-party CDP ($m \ge 3$) & decentralized/gossip DP | **Proved on paper (AI-checked, minor rev)** | `MINOR REVISION` (0 P0) |
| [`prob-34`](batch2-open-problems/prob-34/) | Distribution-shifted public-assisted DP learning | **Partial** — open questions explicitly flagged in Part 1 | `MINOR REVISION` (0 P0) |
| [`prob-35`](batch2-open-problems/prob-35/) | Profile-optimal heterogeneous user-level DP | **Partial** — calls itself *Conditional / Partial Characterization* | `MINOR REVISION` (0 P0, 3 P1, 11 P2) |

---

## License

Apache 2.0 — see [`LICENSE`](LICENSE).
