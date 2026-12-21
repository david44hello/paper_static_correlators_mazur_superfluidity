# Static Correlators Complete Mazur's (1969) Inequality and Cap Superfluidity

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v1 (preprint)  
**Zenodo DOI (v1):** https://doi.org/10.5281/zenodo.25489973  
**Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25489972  
**Timestamp proofs:** https://github.com/david44hello/paper_static_correlators_mazur_superfluidity/tree/main/timestamps

## Abstract

We establish an exact, basis-independent, non-perturbative Schur-complement upper bound on both the finite-temperature Kubo Drude weight $`D_{\mathrm{Drude}}^{\mathrm{Kubo}}(T)`$ and the finite-volume flux curvature (superfluid stiffness) $`D_s(T)`$ for arbitrary finite-dimensional interacting bosonic, fermionic, or spin Hamiltonians in any spatial dimension $d \ge 1$ and at any temperature $T = \beta^{-1} > 0$ (and its $T \to 0^+$ Gibbs limit):

$$D_s(T) \le D_{\mathrm{Drude}}^{\mathrm{Kubo}}(T) = D_s(T) + \bar{C}_{JJ}(T) \le \frac{1}{V}\langle K_{xx}\rangle_\beta - \mathbf{b}(\beta)^T \mathbf{M}(\beta)^{+} \mathbf{b}(\beta),$$

where $`b_\mu(\beta) = V^{-1}\langle i[J_x, \mathcal{O}_\mu]\rangle_\beta`$ and $`M_{\mu\nu}(\beta) = V^{-1}\langle [\mathcal{O}_\mu, [H, \mathcal{O}_\nu]]\rangle_\beta \succeq 0`$ depend exclusively on static equal-time equilibrium correlators of any finite family of Hermitian test operators $`\{\mathcal{O}_\mu\}`$. By Kubo's identity, the Bogoliubov–Kubo–Mori (BKM) inner product on the entire range of the Liouvillian $`\mathcal{L}_H = i[H,\cdot]`$ collapses identically from an imaginary-time integral to these static equal-time commutators, even without time-reversal symmetry. At fixed finite volume $V$, optimizing over all Hermitian $\mathcal{O}$ achieves exact zero-gap saturation to $`D_{\mathrm{Drude}}^{\mathrm{Kubo}}(T)`$ at every $T>0$ (and $`D_s(0)`$ for non-degenerate ground states), completing Mazur's orthogonal projection onto $`\ker\mathcal{L}_H`$ via its exact dual on $`\operatorname{ran}\mathcal{L}_H`$ and yielding a two-sided static finite-$`T`$ Drude bracket whenever $`D_s(T)\ge 0`$. A transverse wavevector ($`q_y \ne 0`$) sesquilinear extension transfers the bound to the thermodynamic Meissner limit $`D_s^{\mathrm{TD}}(T)`$ under finite-range locality hypotheses. Four physical applications unify and tighten earlier variational approaches: (i) smooth continuum coordinate phases on the $H^1$ form domain recover Leggett–Saslow and finite-$`T`$ two-body pair-backflow bounds with an explicit Schur strictness criterion; (ii) on bipartite Hubbard and Bose–Hubbard lattices, an oriented nearest-neighbor doublon-holon dipole cancels the entire spurious $O(t^2/U)$ Mott background of Hazra–Verma–Randeria to $O(t^4/U^3)$, paired with a no-doublon kinetic ceiling $2\delta t$ and an admissible-temperature 2D BKT ceiling; (iii) odd nested Krylov commutators generate a universal Hankel optical-moment hierarchy converging monotonically under Carleman determinacy; and (iv) Bloch-gauge-invariant Berry-projector generators give a non-perturbative finite-$`T`$ multiband/Chern-band ceiling canceling $100\%$ of non-interacting interband diamagnetic weight. Exact diagonalization, Lanczos, and continuum simulations across 253 numerical calculations (2D Fermi–Hubbard up to $853{,}776$-dimensional $3\times 4$ tori, 2D Bose–Hubbard and extended-BH supersolids, 1D XXZ and $`J_1`$–$`J_2`$ chains, 1D large-$`U`$ Hubbard rings, and 1D interacting continuum bosons) show zero violations, $28.7\times$–$100.3\times$ tightening over bare kinetic bounds in 2D Mott regimes ($>8\times 10^6\times$ at $U=200$ in 1D), static finite-$`T`$ XXZ Drude brackets down to $\pm 0.61\%$, and $69.6\%$–$99.7\%$ closure of the strongly interacting Leggett gap.

## Repository Contents

- `static_correlators_mazur_superfluidity_v1.pdf` — Compiled preprint (23 pages, 4 figures)
- `static_correlators_mazur_superfluidity.tex` — LaTeX source
- `references.bib` — Bibliography (41 references with DOIs)
- `figures/` — Publication vector PDF figures (`fig1`–`fig4`)
- `timestamps/` — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps)

## Build Instructions

```bash
pdflatex -interaction=nonstopmode static_correlators_mazur_superfluidity.tex
bibtex static_correlators_mazur_superfluidity
pdflatex -interaction=nonstopmode static_correlators_mazur_superfluidity.tex
pdflatex -interaction=nonstopmode static_correlators_mazur_superfluidity.tex
```

## Rights

All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (9 files: PDF, TeX source, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-21 13:22:16 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981065** (`2026-12-21 13:24:15 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
