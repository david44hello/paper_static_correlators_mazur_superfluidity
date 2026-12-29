<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000210](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000210&version=1).**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the 37 compared theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_static_correlators_mazur_superfluidity/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Mazur's (1969) Floor Has an Exact Ceiling, and It Caps Superfluidity

Theorem numbers as in version 3 of the paper.

This folder proves Lemma 1, Theorems 1 to 7 and Proposition 1 of the paper.

- **Lemma 1, Theorem 1, Theorem 2** (Kubo's identity, the ceiling, duality in finite volume): proved for every finite-dimensional system.
- **Theorem 3** (transverse response and infinite volume): proved. The summable bound on the commutators and the existence of the limits are hypotheses of item 2, as in the paper; Lean also proves the summable bound for interactions of finite range with one common range and one common bound on the norms.
- **Theorem 4** (phases of one and two particles in the continuum): proved, with the stiffness as the upper curvature of the free energy and the upper limit as $T \to 0^+$.
- **Theorem 5** (Mott insulators): proved for fermions and bosons. **Proposition 1** (holes, and the transition temperature): proved.
- **Theorem 6** (moments of the conductivity) and **Theorem 7** (several bands): proved.

No step of the paper's proofs and no cited theorem is assumed. What the statements of the paper assume, Lean assumes too, for example the summable bound and the limits of large volume in Theorem 3, the jump relation of Nelson and Kosterlitz in Proposition 1, and the growth of the moments in Theorem 6. All proofs use only Lean's three standard axioms.

**Scope exceptions and unformalized parts:** In Theorem 4, Lean bounds the upper curvature of the free energy (which equals $V^{-1}F''(0)$ wherever $F''(0)$ exists) and $\limsup_{T \to 0^+} f_s(T)$, without proving that $F''(0)$ or $\lim_{T \to 0^+} f_s(T)$ exists; contact interactions and the extension to singular repulsive cores (end of Appendix B) are not covered. Also not formalized: the Drude weight in infinite volume (Remark 1 and Appendix A), the sentence on exponentially decaying interactions after Theorem 3, the sentence on Lieb (1989) and Perron–Frobenius after Theorem 5, Example 1 (Section 1.1), Remarks 2 to 4 (Appendix C), Conjecture 6.1 and Open Questions 6.2 to 6.4 (Section 6), the optical conductivity as a measured response (Lean defines its regular part by the spectral sum), and all numerical results (Section 4 and Appendix D). See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the full list.

The one file with open proofs is `RegistryChallenge.lean`. It states the 37 compared theorems for an independent check with `lake comparator`. The scope of each formalized statement is in `CLAIM_MAP.tsv`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and checks the axiom reports of the declarations in `CLAIM_MAP.tsv`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
