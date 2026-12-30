# Mazur's (1969) Floor Has an Exact Ceiling, and It Caps Superfluidity

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/SWCVI.KKWMM  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25772504  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25489972  
**Hexagon Math:** https://hexagonmath.org/2612.07023

## Abstract

Mazur's inequality (1969) bounds from below the part of a current that never decays, by the conserved quantities of the system. From above, the general bound known before is the sum rule for the conductivity; for electrons on a lattice it is the average kinetic energy, which stays high even in insulators. We prove an exact counterpart of Mazur's inequality from above. In every quantum system with finitely many states, and at every temperature, equal-time correlations of a few test operators give a ceiling on the superfluid stiffness and on the Drude weight, which measures conduction without loss. Additional operators can only lower the ceiling, and at fixed volume the best choice attains the Drude weight exactly. In the ground state of the half-filled Hubbard model with hopping t and strong repulsion U, on a finite square or cubic lattice with even sides of length four or more, one sum of local operators lowers the ceiling from order t^2/U to order t^4/U^3. In the continuum we recover Leggett's bound (1970) on supersolids and extend its version for pairs of particles to every temperature.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_static_correlators_mazur_superfluidity/tree/main/lean . All main results (Lemma 1, Theorems 1 to 7 and Proposition 1) are proved. No step of the paper's proofs and no cited theorem is assumed, and all proofs use only Lean's three standard axioms. What the statements of the paper assume stays an assumption, for example the summable bound and the limits of large volume in Theorem 3, the Nelson–Kosterlitz jump in item 2 of Proposition 1, and the moment growth in Theorem 6. The 37 compared theorems match their stated Lean declarations in RegistryChallenge.lean under lake comparator using nanoda 0.4.32. In Theorem 4 Lean bounds the upper curvature of the free energy (which equals V^(-1) F''(0) wherever this derivative exists) and the upper limit of the superfluid fraction as T → 0⁺; the existence of F''(0) and of lim_{T → 0⁺} f_s(T) is not proved in Lean, and contact interactions and singular repulsive cores (end of Appendix B) are not covered. Also not formalized: the Drude weight in infinite volume (Remark 1 and Appendix A), the sentence on exponentially decaying interactions after Theorem 3, the sentence on Lieb (1989) and Perron–Frobenius after Theorem 5, Example 1, Remarks 2 to 4, Conjecture 6.1, Open Questions 6.2 to 6.4, and all numerical results. The guide in the repository has the full list.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000210&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_static_correlators_mazur_superfluidity/

## Contents

- `paper/static_correlators_mazur_superfluidity_v3.pdf`: the paper (v3, 32 pages).
- `paper/static_correlators_mazur_superfluidity_v3.tex`: its LaTeX source.
- `paper/figures/fig_front_drude.pdf, paper/figures/fig_front_hubbard.pdf, paper/figures/fig_thermal.pdf, paper/figures/fig_rings.pdf, paper/figures/fig_moments.pdf, paper/figures/fig_bosons.pdf, paper/figures/fig_continuum.pdf`: the figures.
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
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_static_correlators_mazur_superfluidity/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_static_correlators_mazur_superfluidity/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 23:44:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982224** (`2026-12-30 00:04:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
