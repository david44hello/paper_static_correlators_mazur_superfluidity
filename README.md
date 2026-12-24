# Static Correlators Complete Mazur's (1969) Inequality and Cap Superfluidity

Lean 4 formalization of the theorems of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25489972](https://doi.org/10.5281/zenodo.25489972)).

The superfluid stiffness $`D_s`$ is $`V^{-1}`$ times the curvature of the free energy under a twist of the boundary condition, and the Drude weight $`D_{\mathrm{Drude}}`$ is the weight of ballistic transport in linear response. The paper bounds both from above by expectation values of commutators at equal times. For Hermitian test operators $`O_\mu`$ let $`b_\mu = V^{-1}\langle i[J, O_\mu]\rangle`$ and $`M_{\mu\nu} = V^{-1}\langle [O_\mu, [H, O_\nu]]\rangle`$, with the current $`J`$ and the diamagnetic operator $`K`$. Then

```math
D_s \;\le\; D_{\mathrm{Drude}} \;\le\; V^{-1}\langle K\rangle - b^T M^+ b .
```

All statements are proved from Mathlib. No theorem has a step of the paper's proofs or a theorem that the paper cites as a hypothesis, with one exception: in Theorem 3, item 2, the summable decay of the commutators is proved for interactions of finite range (one radius and one bound on the norms for all lattices), and for exponentially decaying interactions it is a hypothesis. What the statements of the paper assume, Lean assumes too, for example the jump relation of Nelson and Kosterlitz in Proposition 1, the locality and the limits of large volume in Theorem 3, and the growth of the moments in Theorem 6. All proofs use only Lean's three standard axioms.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and 37 theorems. It imports Mathlib only. The library in `lean/MazurDual/` proves the theorems, and `lean/RegistrySolution.lean` collects them.

1. **Identities in finite volume.** The curvature of the free energy as a sum over pairs of levels, and the Drude weight as the sum of the stiffness and the plateau of the current correlations.
2. **Static collapse and the bound** (Lemma 1 and Theorem 1). The inner product of Bogoliubov, Kubo and Mori with a commutator $`i[H, O]`$ is an expectation value at equal times. This gives the bound above for every finite-dimensional system whose Hamiltonian is Hermitian and of class $`C^2`$ in the twist, every finite family of Hermitian test operators and every temperature $`T \ge 0`$. At $`T = 0`$ the stiffness, the Drude weight, $`b`$, $`M`$ and $`\langle K\rangle`$ are the limits $`T \to 0^+`$, and the bound is formed with these limits. The stiffness can be $`-\infty`$.
3. **Duality** (Theorem 2). The least bound over all Hermitian test operators is the Drude weight, and one operator attains it at all temperatures. For $`D_s \ge 0`$ this gives a two-sided bracket together with Mazur's lower bound. For a simple ground state both quantities at $`T = 0`$ are $`V^{-1}`$ times the curvature of the ground energy.
4. **Transverse wavevectors** (Theorem 3). The bound at every wavevector in finite volume, and, for local observables and when the limits exist, its limit for large volume first and small wavevector second.
5. **Particles in the continuum** (Theorem 4). Bosons or fermions on a torus in a measurable symmetric potential with a relative form bound below one. The spectrum is discrete and the partition function converges. The superfluid fraction is at most the Drude fraction, and this is at most $`N^{-1}\langle\sum_j|\nabla_j\Phi + e_x|^2\rangle`$ for every smooth periodic symmetric phase $`\Phi`$. Here the stiffness is $`V^{-1}`$ times the upper curvature of the free energy, which is its second derivative wherever that exists. The bounds of Saslow and Leggett follow, and the exact gain by one more phase.
6. **Mott insulators** (Theorem 5 and Proposition 1). For the Fermi-Hubbard model at half filling and the Bose-Hubbard model at positive integer filling, on hypercubic lattices, open with at least two sites along the twist, or periodic with even sides and at least four sites along the twist, for $`t > 0`$ and $`U > 0`$ with small $`t/U`$ and a simple ground state, one test operator removes the term of order $`t^2/U`$ from the bound and leaves $`O(t^4/U^3)`$ at fixed volume. On a periodic lattice with at least two sites along the twist and $`t \ge 0`$, without doubly occupied sites and with the density $`\delta`$ of holes, the kinetic term is at most $`2\delta t`$. A jump relation turns an upper bound on the stiffness into one on the transition temperature.
7. **Optical moments** (Theorem 6). The bounds with $`m`$ Krylov operators, that is, with the moments $`\mu_2`$ to $`\mu_{4m}`$ of the regular conductivity, do not increase with $`m`$. They reach the Drude weight after finitely many steps in finite volume, and converge for a symmetric limiting measure without mass at zero if its moments grow at most like $`C (2k)!\,\omega_0^{2k}`$.
8. **Bands** (Theorem 7). For bands and projectors of class $`C^2`$ the interband generator, built from the projectors on the bands, gives a bound for every Hermitian interaction. Without interaction its trial value in every state that commutes with the Hamiltonian is $`V^{-1}`$ times the sum of the band curvatures times the occupations.

The reading guide in the [`lean` folder](lean/README.md) explains the definitions, the proofs and the differences from the paper. The numerical results of the paper are not part of the formalization.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
