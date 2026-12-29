# What to read

This guide explains what the Lean files prove about *Mazur's (1969) Floor Has an Exact Ceiling, and It Caps Superfluidity* (version 3) and where to look.

## The short version

1. The theorems are in the folder `MazurDual`, one or a few files for each theorem of the paper.
2. None of them assumes a step of the paper's proofs or a theorem that the paper cites. What the statements of the paper assume, Lean assumes too, for example the summable bound and the limits of large volume in Theorem 3, the jump relation of Nelson and Kosterlitz in Proposition 1, and the growth of the moments in Theorem 6. Everything is proved from Mathlib with Lean's three standard axioms.
3. To trust the result you need to read `RegistryChallenge.lean`. This one file has every definition and the 37 compared statements, and it imports only Mathlib. Lean checks the rest. The definitions in the library are the same, in `Defs.lean`.

## The definitions

| Part | Content | Paper |
| --- | --- | --- |
| Gibbs states, free energy, stiffness | A twisted Hamiltonian is a family $H(\theta)$ of Hermitian matrices, twice continuously differentiable near $\theta = 0$. The current $J$ and the diamagnetic operator $K$ are its derivatives. The stiffness is $V^{-1}$ times the second derivative of the free energy | 2.1 |
| Spectral sums | An eigenbasis as a structure, the spectral weight at nonzero frequency, the plateau, the Drude weight, and the limits at temperature zero. The stiffness at temperature zero is an extended real number, because it can be $-\infty$ | 2.1, Appendix A |
| Static correlators | The inner product of Bogoliubov, Kubo and Mori as an integral, the correlators $b$ and $M$, the pseudoinverse, the bounds `schurBound`, `trialBound`, `mazurBound` | 2.2, 2.3 |
| Krylov commutators and optical moments | The regular optical measure of a finite system, even moments, Hankel matrices | 3.3 |
| Transverse wavevectors | Fourier sums over a periodic lattice, sequences of lattice systems | 2.4 |
| Lattice models | Fermion operators by the Jordan–Wigner construction, bosons with a fixed number of particles, the twisted Hubbard Hamiltonians, the dipole of doublons and holons, the predicate `MottCancels`, bands | 3.2, 3.4 |
| Particles in the continuum | Square-integrable wave functions on a torus, the Sobolev space $H^1$, the exchange symmetry, the Hamiltonian as a quadratic form, thermal averages, phases, densities, the bounds of Saslow and Leggett | 3.1 |

Some conventions. The volume `V` is a positive real number, and the general theorems do not connect it with the dimension of the Hilbert space. `EigenBasis H` is any orthonormal eigenbasis, so the statements hold for all of them. A family of test operators is indexed by a finite type. Quotients by zero are zero in Lean, which is the convention $0^2 \cdot 0^+ = 0$ of the paper.

## The theorems

"Compared" means that the statement is also in `RegistryChallenge.lean`.

| Paper | Lean | Compared |
| --- | --- | --- |
| Section 2.1, stiffness as a sum over levels, Drude identity | `stiffness_eq`, `drude_eq_stiffness_add_plateau` | yes |
| Section 2.1, the plateau as a long-time average | `EigenBasis.tendsto_average_currentCorrelation` | no |
| Section 2.1, Appendix A, the plateau and the Drude weight for $T \to 0$ | `EigenBasis.tendsto_plateau_div` | no |
| Appendix A, degenerate ground states, the example $\operatorname{diag}(0, \theta^2)$ | `degenerate_ground_state`, `TwoBranch.two_branches` | no |
| Section 2.2, the inner product as a sum over levels | `EigenBasis.bkm_eq` | no |
| Lemma 1 | `lemma_1`, `lemma_1_zero` | yes |
| Theorem 1 | `theorem_1`, `theorem_1_zero`, `theorem_1_mono` | yes |
| Theorem 1, an example in which the bound is attained | `TwoLevel.attained` | no |
| Theorem 2, item 1 | `theorem_2_saturation`, `theorem_2_simple_ground_state` | yes |
| Theorem 2, item 2 | `theorem_2_bracket`, `theorem_2_closing`, `stiffness_nonneg_of_isLocalMin` | yes |
| Theorem 3, items 1–2, and finite-range summable bound after Theorem 3 | `theorem_3_finite`, `theorem_3_limit`, `theorem_3_finite_range` | yes |
| Theorem 4, spectrum, correlators, the bound | `Continuum.theorem_4_spectrum`, `Continuum.theorem_4_correlators`, `Continuum.theorem_4`, `Continuum.theorem_4_zero` | yes |
| Theorem 4, item 1 | `Continuum.theorem_4_ceilings` | yes |
| Theorem 4, item 2 | `Continuum.theorem_4_two_body_gain`, `Continuum.theorem_4_translation` | yes |
| Theorem 4, item 2, the correlators as integrals over two-body and three-body densities | `Continuum.theorem_4_two_body_correlators` | no |
| Theorem 5 | `theorem_5_commutation`, `theorem_5_bosons_periodic`, `theorem_5_bosons_open`, `theorem_5_fermions_periodic`, `theorem_5_fermions_open` | yes |
| Proposition 1 | `proposition_1_single`, `proposition_1_no_doublon`, `proposition_1_transition` | yes |
| Theorem 6 | `theorem_6_moments`, `theorem_6_bound`, `theorem_6_saturation`, `theorem_6_zero`, `theorem_6_limit` | yes |
| Theorem 6, item 2, for a conductivity $\sigma$ | `theorem_6_conductivity` | no |
| Theorem 7 | `theorem_7_bound`, `theorem_7_intraband` | yes |

The statements that are not compared are proved in the library in the same way. They are left out because the registry file is limited to 1,000 lines. All names are in the namespace `MazurDual`. `CLAIM_MAP.tsv` has one line for each formalized claim, with its Lean name and its scope.

## Theorem 4

The Hamiltonian is given by its quadratic form on the wave functions in $H^1$ with the exchange symmetry of bosons or fermions. An "eigenbasis" is an orthonormal basis of eigenvectors in the sense of forms. That such a basis exists for every twist, and that the partition function converges, is proved (`theorem_4_spectrum`).

- **The stiffness is the upper curvature** $V^{-1}\limsup_{\theta \to 0} (F(\theta) + F(-\theta) - 2F(0))/\theta^2$ of the free energy. This is $V^{-1}F''(0)$ wherever the second derivative exists, and `theorem_4` has the bound for this case, too. That $F$ is twice differentiable is not proved in Lean.
- **At temperature zero** `theorem_4_zero` bounds the upper limit of the superfluid fraction for $T \to 0$. That this limit exists is not proved. The Drude weight and the phase bounds do converge.
- **The potential** is a real measurable function of all positions, symmetric in the particles, with a relative form bound $a < 1$. Every bounded measurable symmetric function is of this kind, with $a = 0$. Contact interactions (delta functions, used in numerical examples) and singular repulsive cores (end of Appendix B) are not covered.
- **The current** has finite spectral weight. This is a conclusion of the theorem, so the Drude weight is a convergent sum.
- **Saslow's bound** is the infimum over all smooth periodic functions of one position. **Leggett's bound** is the harmonic mean of the line density, divided by $N$, and it is zero if the reciprocal of the density is not integrable.
- **The two-body gain** is stated for an arbitrary finite-dimensional space of phases and one more phase. One-body phases with one two-body phase are the case of the paper.

## Theorem 5

`MottCancels` says what "cancels up to $O(t^4/U^3)$" means at fixed volume. There are constants $C$, $c$, $r$ that depend only on the lattice and the filling, such that for $0 < t \le rU$ and every simple ground state:

- the kinetic term, $b$ and $M$ differ from the leading term by at most $C t^4/U^3$,
- the leading term is at least $c\,t^2/U$, so there is something to cancel,
- the bound on the stiffness at temperature zero is at most $C t^4/U^3$ in modulus.

The assumption "simple" is about the ground state at the given $t$ and $U$, in the sector with fixed particle number. It is not a condition on the second-order effective Hamiltonian. The assumption holds, for example, for $t > 0$ on two sites with open boundary conditions and two fermions, where the lowest energy is $(U - \sqrt{U^2 + 16t^2})/2$ and all other energies are at least zero (not proved in Lean). It fails for an odd number of fermions with spin 1/2. The sentence after Theorem 5 noting that the ground state is non-degenerate by Lieb (1989) for fermions and Perron–Frobenius for bosons is not formalized in Lean.

On periodic lattices every side is even, and the side in the direction $x$ has at least three sites, so at least four. The theorems are about lattices that are periodic in all directions or open in all directions, not about mixed boundary conditions.

## How the proofs are organized

| Paper | Files |
| --- | --- |
| Section 2.1, Appendix A | `ExpDeriv`, `Basis`, `FreeEnergy`, `ZeroTemp`, `LongTime`, `DegenerateGround` |
| Lemma 1, Theorem 1 | `Collapse`, `Pinv`, `Schur`, `Theorem1`, `Example` |
| Theorem 2 | `Theorem2`, `GroundCurvature` |
| Theorem 3 | `Theorem3Form`, `Theorem3Fourier`, `Theorem3Range`, `Theorem3` |
| Theorem 4 | `ContinuumCalculus`, `ContinuumForm`, `ContinuumFourier`, `ContinuumFourierForm`, `ContinuumFourierBasis`, `ContinuumSpectrum`, `ContinuumMean`, `ContinuumDensityPhase`, `ContinuumDensityLinear`, `HarmonicMean`, `QuadraticReduction`, `ContinuumCore`, `ContinuumCurvature`, `ContinuumDrude`, `ContinuumZero`, `ContinuumSymmetry`, `ContinuumBridge`, `Theorem4Items`, `Theorem4` |
| Theorem 5 | `Mott`, `GroundVector`, `HopTwist`, `HopModel`, `Theorem5`, `Fock`, `FermionRotation`, `FermionVariational`, `FermionSector`, `Theorem5Fermions` |
| Proposition 1 | `Proposition1`, `FermionCeiling` |
| Theorem 6 | `Theorem6Hankel`, `Theorem6Finite`, `Theorem6Density`, `Theorem6` |
| Theorem 7 | `Bands`, `Theorem7` |

## The proofs in outline

1. **The curvature of the free energy.** The exponential of a matrix is differentiated twice in an eigenbasis. This gives the sum over pairs of levels, with a separate term for equal energies.
2. **The bound.** The inner product of Bogoliubov, Kubo and Mori is positive semidefinite. With commutators $i[H, O]$ the energy denominators cancel, and what remains is the expansion of a square. The operator with matrix elements $i J_{nm}/(E_m - E_n)$ makes the square vanish.
3. **Temperature zero.** At fixed volume $\langle K\rangle$, $b$ and $M$ converge, because the Gibbs states converge to the equal mixture of all ground states. For a simple ground state the ground energy is differentiated twice with the implicit function theorem.
4. **Large volume.** The summable bound on the commutators makes $b(q)$ and $M(q)$ continuous at $q = 0$, uniformly in the lattice. Then the bound for every fixed coefficient vector passes to the limit. For interactions of finite range, with one radius and one bound on the norms for all lattices, the summable bound is proved.
5. **Continuum.** Plane waves show that the embedding of $H^1$ into $L^2$ is compact, which gives the eigenbasis and the trace. A phase $\Phi$ multiplies wave functions, and its commutator with the Hamiltonian is a first-order operator, computed in the sense of forms. The bound by the Drude weight uses finitely many eigenstates as trial states at a small twist and Jensen's inequality.
6. **Strong coupling.** Occupations without excitations, with one and with two excitations are separated by energies of order $U$. The bipartite lattice gives every hop a parity, and this removes the terms of odd order. The lower bound on the leading term follows for bosons from a direct computation. For fermions a suitable rotation of the spins on every other layer would lower the energy if the leading term were too small.
7. **Moments.** Polynomials are dense in $L^2$ of a measure whose moments grow at most like $C(2k)!\,\omega_0^{2k}$, because its Fourier transform is determined near zero. This replaces the theory of the moment problem.
8. **Bands.** The commutator of the interband generator with the band Hamiltonian is computed with the projectors on the bands. Derivatives of $P^2 = P$ do the rest, and no choice of Bloch vectors is needed.

## Scope notes for version 3 and unformalized parts

- **Theorem 1 at $T = 0$.** The stiffness $D_s(0)$ can be $-\infty$, for example for $H(\theta) = \theta\sigma_z$. Lean proves that the limit exists as an extended real number.
- **Theorem 2, item 2.** `theorem_2_closing` proves both outer equalities (`mazurBound = plateau` and `schurBound = drude`) and that $D_s(T) = 0$ implies they coincide; together with `drude_eq_stiffness_add_plateau` (`drude = stiffness + plateau`), this gives the equivalence stated in version 3.
- **Theorem 3.** For fermions the local operators must have even parity, so that operators of disjoint regions commute. In version 3, the uniform summable bound $g$ on expectation values of commutators is a direct hypothesis of Theorem 3, item 2, matching `theorem_3_limit` (`LatticeSystem.HasSummableBound`). For interactions of finite range with one common range and one common bound on the norms, `theorem_3_finite_range` proves that such a $g$ exists. The remark after Theorem 3 about exponentially decaying interactions is not formalized.
- **Theorem 4.** The stiffness is the upper curvature, and at $T \to 0^+$ Lean bounds $\limsup f_s$, as described above.
- **Theorem 5.** The particle number is fixed, all sides of a periodic lattice are even with $L_x \ge 4$ (or $L_x \ge 2$ for open boundaries), and $t > 0$. The kinetic term, $b$ and $M$ agree with the leading term up to $O(t^4/U^3)$, not exactly.
- **Proposition 1, item 1.** It is stated for at least two sites in the direction $x$ and $t \ge 0$. With one site a particle would hop onto its own site.
- **Theorem 7.** The number operator of a band is $c_k^\dagger P_n(k) c_k$. For a degenerate band this is the total occupation. The model is about fermions, and the thermal averages of `theorem_7_bound` are over the whole Fock space. A chemical potential can be part of the interaction. A fixed particle number is covered by the general Theorem 1, and by the identity `theorem_7_intraband`.
- **More general in Lean:** Theorem 7 holds for all finite sets of wavevectors and for bands that are twice continuously differentiable. Its identity holds in every state that commutes with the Hamiltonian.
- **Not formalized:**
  - the Drude weight in infinite volume (Remark 1 and Appendix A);
  - the extension of Theorem 4 to singular repulsive cores (end of Appendix B), contact interactions, and the statements that $F''(0)$ and $\lim_{T \to 0^+} f_s(T)$ exist in Theorem 4;
  - the sentence on exponentially decaying interactions after Theorem 3 (Section 2.4);
  - the sentence on non-degeneracy via Lieb (1989) and Perron–Frobenius after Theorem 5 (Section 3.2);
  - Example 1 (Section 1.1);
  - Remarks 2 to 4 (Appendix C);
  - Conjecture 6.1 and Open Questions 6.2 to 6.4 (Section 6);
  - the optical conductivity as a measured response (Lean defines its regular part by the spectral sum);
  - all numerical results (Section 4 and Appendix D).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
