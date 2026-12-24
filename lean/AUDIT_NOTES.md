# Notes on scope

## Inputs

No theorem has a step of the paper's proofs or a theorem that the paper cites as a hypothesis, with one exception: in Theorem 3, item 2, the summable decay of the commutators is proved for interactions of finite range (one radius and one bound on the norms for all lattices), and for exponentially decaying interactions it is a hypothesis. The project declares no axioms. Results that the paper cites, such as Mazur's inequality, the inequality of Peierls and Bogoliubov, the discrete spectrum for form-bounded potentials, the ceilings of Saslow and Leggett and the determinacy of the moment problem, are proved here in the form that the theorems need.

These hypotheses are assumptions of the paper itself:

- the existence of the limits of large volume in `theorem_3_limit`,
- the locality in `theorem_3_limit`, as a summable bound on expectation values of commutators (`HasSummableBound`). For interactions of finite range `theorem_3_finite_range` proves it,
- a symmetric finite limiting measure without mass at zero, and the growth of its moments, in `theorem_6_limit`,
- the jump relation of Nelson and Kosterlitz at the transition temperature in `proposition_1_transition`. It is a published result, and Lean does not derive it for a physical model,
- the simple ground state in Theorem 5 (inside `MottCancels`) and in `theorem_2_simple_ground_state`,
- the relative form bound of the potential in Theorem 4 (`Continuum.IsAdmissible`).

## Conventions

- `IsTwist H` asks for Hermitian matrices `H θ` whose entries are twice continuously differentiable at `θ = 0`. Every analytic family is of this kind.
- `stiffness V β H` is defined with Lean's derivative, which is `0` for a function without a derivative. For an `IsTwist` family the free energy is twice differentiable at zero, and `stiffness_eq` computes the derivative.
- `stiffnessZero` and `drudeZero` are defined with `limUnder`. `theorem_1_zero` proves that both limits exist.
- `pinv M` is the inverse on the range of a Hermitian matrix and zero on its kernel, defined with the functional calculus. `eq_pinv_iff` in the library shows that it is the only matrix with the four properties of Penrose.
- `groundEnergy H` is the infimum of the real spectrum. For a Hermitian matrix with at least one row it is the lowest eigenvalue.
- `opticalMeasure` has the point masses `V⁻¹ (p i - p j) / (E j - E i) |J i j|²` at the frequencies `E j - E i ≠ 0`. Lean defines the regular part of the optical conductivity in this way. For Gibbs states and the ground-state mixture these weights are not negative.
- In `krylovTest`, `momentVec` and `hankel` the index `k : Fin m` counts from zero and stands for `k + 1`.

## Reading Theorem 3

`theorem_3_limit` is about any sequence of finite periodic lattices with the same dimension and the same labels of test operators. `H`, `K`, `j` and `o` are independent data of a `LatticeSystem`. In the paper `K` and the sum of the `j(r)` come from the twist. The theorem does not need this relation. `HasSummableBound` asks for one summable function of the displacement that bounds the expectation values of the commutators `[j(r), o(r')]` and `[o(r), [H, o(r')]]` on all lattices. `theorem_3_finite_range` proves it for interactions of finite range. There `𝒜 m X` is the algebra of the observables of a region `X`, which must commute for disjoint regions. The two properties of `𝒜` are hypotheses. Lean does not construct these algebras for a model of fermions. The wavenumbers `q t m` tend to `t` and are allowed on the lattice `m` for large `m`. That the limits of `b(q)` and `M(q)` are continuous at `q = 0` is proved, not assumed.

## Reading Theorem 4

- Positions are measured in units of the side lengths, so they are points of the unit torus. Derivatives are divided by the side lengths.
- `HasPartial p u v` says that the difference quotients of `u` in the coordinate `p` converge to `v` in the mean square. `sobolev` is the space of wave functions for which all these limits exist.
- `ε` is a homomorphism from the permutations to the signs. It is `1` for bosons and the sign of the permutation for fermions. There are no other cases.
- `FormEigenBasis θ κ` is an orthonormal basis of the wave functions with the right exchange symmetry, made of eigenvectors of the form. The index type `κ` is arbitrary, and the partition function does not depend on the choice.
- `linPhase` and `formPhase` are the commutator expressions `V⁻¹ ⟨i [J, Φ]⟩` and `V⁻¹ ⟨[Φ, [H, Ψ]]⟩`, written with the forms. `theorem_4_correlators` computes them.
- `density` counts all particles, so in equilibrium its total mass is `N`. `leggett` uses the density of the marginal in the direction `x` with respect to the normalized measure on the circle.

## Reading Theorem 5 and Proposition 1

- `Sector Λ N` is the set of occupations of the sites `Λ` with `N` fermions of both spin directions together. The number of particles of one spin direction is not fixed.
- `BosonSector Λ N` allows up to `N` bosons at a site, which is no restriction at particle number `N`.
- `hopHam` has the phase `exp (-i θ)` on forward hops in the direction `x`. The paper uses this sign in Section 3.2 and the opposite one in Section 2.1. This replaces `θ` by `-θ` and changes no result.
- On a periodic lattice with two sites in a direction, both bonds between the sites are counted, as in the sum over all sites in the paper.
- In `proposition_1_no_doublon` the number of holes is an average, so superpositions of different numbers of holes are allowed.
- `admissible c B` contains `0`, so it is never empty. That it is bounded above is part of `proposition_1_transition`.

## What the theorems do not say

The bounds of Theorems 1, 2, 4 and 7 and of item 1 of Theorem 6 are for finite volume. A bound that is attained in finite volume need not be attained after the limit of large volume. In Theorem 5 the constants depend on the volume. Theorem 3 bounds the stiffness in the limit of large volume first and small wavevector second. It says nothing about the Drude weight in the opposite order of limits.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
