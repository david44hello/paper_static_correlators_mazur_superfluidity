# Static Correlators Complete Mazur's (1969) Inequality and Cap Superfluidity

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/SWCVI.KKWMM  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25567470  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25489972

## Abstract

We establish an exact, basis-independent, non-perturbative Schur-complement upper bound on both the finite-temperature Kubo Drude weight D_Drude(T) and the finite-volume flux curvature (superfluid stiffness) D_s(T) for arbitrary finite-dimensional interacting bosonic, fermionic, or spin Hamiltonians in any spatial dimension d >= 1 and at any temperature T = beta^{-1} > 0 (and its T -> 0+ Gibbs limit): D_s(T) <= D_Drude(T) = D_s(T) + C_bar_JJ(T) <= V^{-1} ⟨K_xx⟩_beta - b(beta)^T M(beta)^+ b(beta), where b_mu(beta) = V^{-1} ⟨i[J_x, O_mu]⟩_beta and M_{mu nu}(beta) = V^{-1} ⟨[O_mu, [H, O_nu]]⟩_beta >= 0 depend exclusively on static equal-time equilibrium correlators of any finite family of Hermitian test operators {O_mu}. By Kubo's identity, the Bogoliubov-Kubo-Mori (BKM) inner product on the entire range of the Liouvillian L_H = i[H, .] collapses identically from an imaginary-time integral to these static equal-time commutators, even without time-reversal symmetry. At fixed finite volume V, optimizing over all Hermitian O achieves exact zero-gap saturation to D_Drude(T) at every T > 0 (and D_s(0) for non-degenerate ground states), completing Mazur's orthogonal projection onto ker(L_H) via its exact dual on ran(L_H) and yielding a two-sided static finite-T Drude bracket whenever D_s(T) >= 0. A transverse wavevector (q_y != 0) sesquilinear extension transfers the bound to the thermodynamic Meissner limit D_s^TD(T) under finite-range locality hypotheses. Four physical applications unify and tighten earlier variational approaches: (i) smooth continuum coordinate phases on the H^1 form domain recover Leggett-Saslow and finite-T two-body pair-backflow bounds with an explicit Schur strictness criterion; (ii) on bipartite Hubbard and Bose-Hubbard lattices, an oriented nearest-neighbor doublon-holon dipole cancels the entire spurious O(t^2/U) Mott background of Hazra-Verma-Randeria to O(t^4/U^3), paired with a no-doublon kinetic ceiling 2 delta t and an admissible-temperature 2D BKT ceiling; (iii) odd nested Krylov commutators generate a universal Hankel optical-moment hierarchy converging monotonically under Carleman determinacy; and (iv) Bloch-gauge-invariant Berry-projector generators give a non-perturbative finite-T multiband/Chern-band ceiling canceling 100% of non-interacting interband diamagnetic weight. Exact diagonalization, Lanczos, and continuum simulations across 253 numerical calculations (2D Fermi-Hubbard up to 853,776-dimensional 3x4 tori, 2D Bose-Hubbard and extended-BH supersolids, 1D XXZ and J1-J2 chains, 1D large-U Hubbard rings, and 1D interacting continuum bosons) show zero violations, 28.7x-100.3x tightening over bare kinetic bounds in 2D Mott regimes (>8x10^6x at U=200 in 1D), static finite-T XXZ Drude brackets down to +/-0.61%, and 69.6%-99.7% closure of the strongly interacting Leggett gap.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_static_correlators_mazur_superfluidity/tree/main/lean . All main results (Lemma 1, Theorems 1 to 7 and Proposition 1) are proved. Apart from one case of Theorem 3, no step of the proofs and no cited theorem is assumed, and only Lean's three standard axioms are used. This case is the summable decay of the commutators in item 2: it is proved for interactions of finite range, and it is a hypothesis for exponentially decaying ones. The assumptions of the statements stay assumptions, for example the Nelson–Kosterlitz jump in item 2 of Proposition 1. The statements, 37 theorems, are checked with lake comparator using nanoda 0.4.32. In Theorem 4 Lean bounds the upper curvature of the free energy, which is V^(-1) F''(0) wherever this derivative exists. Its existence is not proved in Lean, and contact interactions are not covered. For T → 0⁺ Lean bounds the upper limit of the superfluid fraction; that the limit itself exists is not proved. Not formalized: the numerical results of Section 4 and the remarks. The guide in the repository has the full list.

Theorem numbers as in version 2 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000210&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_static_correlators_mazur_superfluidity/

## Contents

- `paper/static_correlators_mazur_superfluidity_v2.pdf`: the paper (v2, 23 pages).
- `paper/static_correlators_mazur_superfluidity_v2.tex`: its LaTeX source.
- `paper/figures/fig1_fermi_hubbard_mott_bkt.pdf, paper/figures/fig2_drude_brackets_xxz_hubbard.pdf, paper/figures/fig3_beyond_leggett_bose_continuum.pdf, paper/figures/fig4_krylov_convergence_2d_supersolid.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_static_correlators_mazur_superfluidity/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_static_correlators_mazur_superfluidity/blob/main/timestamps/v1/SHA256SUMS.txt) (9 files: PDF, TeX source, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-21 13:22:16 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981065** (`2026-12-21 13:24:15 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_static_correlators_mazur_superfluidity/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_static_correlators_mazur_superfluidity/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 05:54:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981402** (`2026-12-24 06:27:04 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
