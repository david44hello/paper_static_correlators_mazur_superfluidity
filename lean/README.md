<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000210](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000210&version=1).**

The formalized main theorems are proved, given a short step of this paper's own proof (input and scope exceptions listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_static_correlators_mazur_superfluidity/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Static Correlators Complete Mazur's (1969) Inequality and Cap Superfluidity

This folder proves Lemma 1, Theorems 1 to 7 and Proposition 1 of the paper.

- **Lemma 1, Theorem 1, Theorem 2** (static collapse, the bound, duality in finite volume): proved for every finite-dimensional system.
- **Theorem 3** (transverse wavevectors and the limit of large volume): proved. The existence of the limits is a hypothesis, as in the paper.
- **Theorem 4** (bosons and fermions in the continuum): proved, with the stiffness as the upper curvature of the free energy.
- **Theorem 5** (Hubbard models): proved for fermions and bosons. **Proposition 1**: proved.
- **Theorem 6** (optical moments) and **Theorem 7** (bands): proved.

No theorem has a step of the paper's proofs or a theorem that the paper cites as a hypothesis, with one exception: in Theorem 3, item 2, the summable decay of the commutators is proved for interactions of finite range (one radius and one bound on the norms for all lattices), and for exponentially decaying interactions it is a hypothesis. What the statements of the paper assume, Lean assumes too, for example the jump relation of Nelson and Kosterlitz in Proposition 1, the locality and the limits of large volume in Theorem 3, and the growth of the moments in Theorem 6. All proofs use only Lean's three standard axioms. The numerical results and the remarks of the paper are not formalized, and [WHAT_TO_READ.md](WHAT_TO_READ.md) names a few other parts.

The one file with open proofs is `RegistryChallenge.lean`. It states the 37 compared theorems for an independent check with `lake comparator`. The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md). Start with [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
