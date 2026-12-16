# Paper 02 — Round 3 final sign-off

**ACCEPT.** All outstanding Round 2 items are closed. No regressions found in the diff against the SHA-256-verified Round 2 source.

**Build.** The requested direct `lake env lean DPTheory/Papers/Paper02_TwoPartyCDP.lean` run exited 0 with 0 errors and 0 warnings. The final axiom gate passed on 763 declarations. I did not run leanchecker.

**Oracle accounting (L1421–1505, L1659–1813, L2584–2594).** Each tree step logs the same answer it passes to the continuation. The three batches consume the T, F and baseline tapes in order and feed the integer decision. The traversal gives exactly 3s abstract calls (6n at s = 2n). For s > 0, the old oracle-independent dummy trace cannot satisfy trace soundness for both constant-true and constant-false evaluators even at index zero. Replay reconstructs the output and query sequence from the answers alone for fixed tree inputs. Equal answer lists force identical executions across evaluators and tapes. The finite-tape probability proof uses this same traversal via its batch expansion. The count concerns the abstract query model only.

**Barrier and comments (L6995–6999, L7452–7453, L7750–7752, L7810–7844).** The new witness applies the universal theorem at (4, 1, 1/4, 28), obtaining p + q ≥ 3/4 for every Γ and exhibiting an all-revealed protocol with p = 0 and q = 1. The comments distinguish the numerical premises from the application, the constant reply law from a fixed reply, and average accuracy from its stronger pointwise bound.

Reviewed source SHA-256 `3b5081de59e2df047e3037c2b199a1d08a9511bc7009e6af5c191f4647075039`.
