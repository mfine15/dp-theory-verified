# Camera-ready revisions to §6

Both additions address §6 of the NEON referee report.

- **Gaussian input range.** For centered Gaussian features with $\|\Sigma\|_{\mathrm{op}}\le 2^{2b_0}$, choosing $b=b_0+O(\log(nd/\beta))$ bounds the probability that truncation to $[-2^b,2^b]^d$ changes any sample by $\beta$. This controls the range only. Finite-precision encoding remains a separate step.
- **Taylor cancellation.** The fixed-point evaluation of $\Phi$ now specifies $\Theta(R^2)=\Theta(\log^2(d/\min(\beta,\delta)))$ guard bits to account for cancellation near the endpoints.

All theorem statements and proofs are unchanged.
