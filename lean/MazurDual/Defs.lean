/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

/-!
# The definitions of the compared theorems

The first part is about operators on a finite-dimensional Hilbert space. They are complex matrices
with rows and columns in a finite type `n`, and the volume `V` is a positive real number. The second
part has fermions, bosons, Hubbard models and bands. The third part is about `N` particles of mass
`m` on a torus with the side lengths `L a`. Their positions are measured in units of the side
lengths, so they are points of the unit torus with the normalized measure. The Hamiltonian is given
by its quadratic form on the Sobolev space `H¹` of symmetric or antisymmetric wave functions,
because the potential may be singular.

Outside the range for which a definition is meant, Lean still gives a value: a quotient by zero and
the logarithm of zero are `0`, and a function without a derivative has derivative `0`. The theorems
state the hypotheses under which every definition has its meaning.

The definitions and their order are those of `RegistryChallenge.lean`.
-/

@[expose] public section

namespace MazurDual

noncomputable section

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ## Gibbs states, free energy and superfluid stiffness -/

/-- The partition function `Tr exp (-β H)`. -/
def partition (β : ℝ) (H : Matrix n n ℂ) : ℝ :=
  (trace (NormedSpace.exp (-(β : ℂ) • H))).re

/-- The Gibbs state `exp (-β H) / Tr exp (-β H)`. -/
def gibbs (β : ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  (partition β H : ℂ)⁻¹ • NormedSpace.exp (-(β : ℂ) • H)

/-- The expectation value `⟨A⟩ = Tr (ρ A)` in the state `ρ`. -/
def expect (ρ A : Matrix n n ℂ) : ℂ := trace (ρ * A)

/-- The Helmholtz free energy `-β⁻¹ ln Tr exp (-β H)`. -/
def freeEnergy (β : ℝ) (H : Matrix n n ℂ) : ℝ := -β⁻¹ * Real.log (partition β H)

/-- A twisted Hamiltonian: every `H θ` is Hermitian, and `H` is twice continuously differentiable
near the twist `θ = 0`. Every analytic family is of this kind. -/
def IsTwist (H : ℝ → Matrix n n ℂ) : Prop :=
  (∀ θ, (H θ).IsHermitian) ∧ ∀ i j, ContDiffAt ℝ 2 (fun θ => H θ i j) 0

/-- The current `J = ∂H/∂θ` at `θ = 0`. -/
def current (H : ℝ → Matrix n n ℂ) : Matrix n n ℂ := of fun i j => deriv (fun θ => H θ i j) 0

/-- The diamagnetic operator `K = ∂²H/∂θ²` at `θ = 0`. -/
def diamagnetic (H : ℝ → Matrix n n ℂ) : Matrix n n ℂ :=
  of fun i j => deriv (deriv fun θ => H θ i j) 0

/-- The superfluid stiffness, the curvature `V⁻¹ ∂²F/∂θ²` of the free energy at `θ = 0`. -/
def stiffness (V β : ℝ) (H : ℝ → Matrix n n ℂ) : ℝ :=
  V⁻¹ * deriv (deriv fun θ => freeEnergy β (H θ)) 0

/-! ## Spectral sums over an eigenbasis -/

/-- An orthonormal eigenbasis of `H`: the columns of the unitary matrix `vec` are eigenvectors with
the eigenvalues `energy`. -/
structure EigenBasis (H : Matrix n n ℂ) where
  energy : n → ℝ
  vec : Matrix n n ℂ
  vec_mem : vec ∈ unitaryGroup n ℂ
  mul_vec : H * vec = vec * diagonal fun i => (energy i : ℂ)

namespace EigenBasis

variable {H : Matrix n n ℂ} (e : EigenBasis H)

/-- The matrix elements `⟨i| A |j⟩` in the eigenbasis. -/
def elem (A : Matrix n n ℂ) : Matrix n n ℂ := e.vecᴴ * A * e.vec

/-- The Boltzmann probabilities `exp (-β E i) / ∑ j, exp (-β E j)`. -/
def prob (β : ℝ) (i : n) : ℝ :=
  Real.exp (-β * e.energy i) / ∑ j, Real.exp (-β * e.energy j)

/-- The probabilities at temperature zero: equal for all ground states, `0` for all others. -/
def groundProb (i : n) : ℝ :=
  if ∀ j, e.energy i ≤ e.energy j then
    ((Finset.univ.filter fun i => ∀ j, e.energy i ≤ e.energy j).card : ℝ)⁻¹ else 0

/-- The equal-weight mixture of all ground states, `P₀ / d₀`. -/
def groundState : Matrix n n ℂ :=
  e.vec * diagonal (fun i => (e.groundProb i : ℂ)) * e.vecᴴ

/-- The spectral weight of `J` at nonzero frequency in the mixture with probabilities `p`,
`V⁻¹ ∑ (p i - p j) / (E j - E i) |J i j|²` over all pairs with `E i ≠ E j`. -/
def regularWeight (V : ℝ) (p : n → ℝ) (J : Matrix n n ℂ) : ℝ :=
  V⁻¹ * ∑ i, ∑ j, if e.energy i = e.energy j then 0 else
    (p i - p j) / (e.energy j - e.energy i) * ‖e.elem J i j‖ ^ 2

/-- The plateau of the current correlations, `(β / V) (∑ p i |J i j|² - ⟨J⟩²)` with the sum over all
pairs with `E i = E j`. -/
def plateau (V β : ℝ) (J : Matrix n n ℂ) : ℝ :=
  β / V * ((∑ i, ∑ j, if e.energy i = e.energy j then e.prob β i * ‖e.elem J i j‖ ^ 2 else 0)
    - (expect (gibbs β H) J).re ^ 2)

/-- The Kubo Drude weight `V⁻¹ ⟨K⟩` minus the spectral weight at nonzero frequency. -/
def drude (V β : ℝ) (J K : Matrix n n ℂ) : ℝ :=
  V⁻¹ * (expect (gibbs β H) K).re - e.regularWeight V (e.prob β) J

/-- The optimal test operator, with matrix elements `i J i j / (E j - E i)` between different
energies and `0` between equal ones. -/
def optimalTest (J : Matrix n n ℂ) : Matrix n n ℂ :=
  e.vec * (of fun i j => if e.energy i = e.energy j then 0 else
    Complex.I * e.elem J i j / ((e.energy j : ℂ) - e.energy i)) * e.vecᴴ

/-- The Drude weight at temperature zero, the limit `β → ∞` at fixed volume. -/
def drudeZero (V : ℝ) (J K : Matrix n n ℂ) : ℝ :=
  Filter.limUnder Filter.atTop fun β => e.drude V β J K

end EigenBasis

/-- The stiffness at temperature zero, the limit `β → ∞` at fixed volume. It can be `-∞`. -/
def stiffnessZero (V : ℝ) (H : ℝ → Matrix n n ℂ) : EReal :=
  Filter.limUnder Filter.atTop fun β => (stiffness V β H : EReal)

/-! ## The inner product of Bogoliubov, Kubo and Mori -/

/-- `⟨A, B⟩ = V⁻¹ ∫₀^β ⟨exp (τ H) A† exp (-τ H) B⟩ dτ`. -/
def bkm (V β : ℝ) (H A B : Matrix n n ℂ) : ℂ :=
  (V : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..β, expect (gibbs β H)
    (NormedSpace.exp ((τ : ℂ) • H) * Aᴴ * NormedSpace.exp (-(τ : ℂ) • H) * B)

/-! ## Static correlators and the Schur complement bound -/

/-- The static correlator `b(O) = V⁻¹ ⟨i [J, O]⟩` in the state `ρ`. -/
def staticLin (V : ℝ) (ρ J O : Matrix n n ℂ) : ℝ := V⁻¹ * (expect ρ (Complex.I • ⁅J, O⁆)).re

/-- The static correlator `M(O, O') = V⁻¹ ⟨[O, [H, O']]⟩` in the state `ρ`. -/
def staticForm (V : ℝ) (ρ H O O' : Matrix n n ℂ) : ℝ := V⁻¹ * (expect ρ ⁅O, ⁅H, O'⁆⁆).re

/-- The vector `b μ = b(O μ)` of a family of test operators. -/
def staticVec (V : ℝ) (ρ J : Matrix n n ℂ) (O : κ → Matrix n n ℂ) (μ : κ) : ℝ :=
  staticLin V ρ J (O μ)

/-- The matrix `M μ ν = M(O μ, O ν)` of a family of test operators. -/
def staticGram (V : ℝ) (ρ H : Matrix n n ℂ) (O : κ → Matrix n n ℂ) : Matrix κ κ ℝ :=
  of fun μ ν => staticForm V ρ H (O μ) (O ν)

/-- The deviation `A - ⟨A⟩ 1` from the mean value in the Gibbs state. -/
def centered (β : ℝ) (H A : Matrix n n ℂ) : Matrix n n ℂ := A - expect (gibbs β H) A • 1

/-- The overlaps `q a = (β / V) ⟨δQ a δJ⟩` of the current with a family of charges. -/
def chargeVec (V β : ℝ) (H J : Matrix n n ℂ) (Q : κ → Matrix n n ℂ) (a : κ) : ℝ :=
  β / V * (expect (gibbs β H) (centered β H (Q a) * centered β H J)).re

/-- The covariance matrix `C a b = (β / V) ⟨δQ a δQ b⟩` of a family of charges. -/
def chargeGram (V β : ℝ) (H : Matrix n n ℂ) (Q : κ → Matrix n n ℂ) : Matrix κ κ ℝ :=
  of fun a b => β / V * (expect (gibbs β H) (centered β H (Q a) * centered β H (Q b))).re

/-- The test operator `∑ c μ O μ`. -/
def combination (c : κ → ℝ) (O : κ → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ μ, (c μ : ℂ) • O μ

/-- The Moore--Penrose pseudoinverse of a Hermitian matrix: every eigenvalue `x ≠ 0` becomes `x⁻¹`,
and the eigenvalue `0` stays `0`. -/
def pinv {𝕜 : Type*} [RCLike 𝕜] (M : Matrix κ κ 𝕜) : Matrix κ κ 𝕜 := cfc (fun x : ℝ => x⁻¹) M

/-- The quadratic trial bound `V⁻¹ ⟨K⟩ - 2 cᵀ b + cᵀ M c`. -/
def trialBound (V : ℝ) (ρ H J K : Matrix n n ℂ) (O : κ → Matrix n n ℂ) (c : κ → ℝ) : ℝ :=
  V⁻¹ * (expect ρ K).re - 2 * (c ⬝ᵥ staticVec V ρ J O) + c ⬝ᵥ staticGram V ρ H O *ᵥ c

/-- Mazur's bound `qᵀ C⁺ q` of a family of charges `Q`. -/
def mazurBound (V β : ℝ) (H J : Matrix n n ℂ) (Q : κ → Matrix n n ℂ) : ℝ :=
  chargeVec V β H J Q ⬝ᵥ pinv (chargeGram V β H Q) *ᵥ chargeVec V β H J Q

/-- The Schur complement bound `V⁻¹ ⟨K⟩ - bᵀ M⁺ b`. -/
def schurBound (V : ℝ) (ρ H J K : Matrix n n ℂ) (O : κ → Matrix n n ℂ) : ℝ :=
  V⁻¹ * (expect ρ K).re
    - staticVec V ρ J O ⬝ᵥ pinv (staticGram V ρ H O) *ᵥ staticVec V ρ J O

/-- The trial bound `V⁻¹ ⟨K⟩ - 2 b(O) + M(O, O)` of one test operator with coefficient one. -/
def trialOne (V : ℝ) (ρ H J K O : Matrix n n ℂ) : ℝ :=
  V⁻¹ * (expect ρ K).re - 2 * staticLin V ρ J O + staticForm V ρ H O O

/-- The bound `V⁻¹ ⟨K⟩ - b(O)² / M(O, O)` of one test operator, where `0² / 0 = 0`. -/
def boundOne (V : ℝ) (ρ H J K O : Matrix n n ℂ) : ℝ :=
  V⁻¹ * (expect ρ K).re - staticLin V ρ J O ^ 2 * (staticForm V ρ H O O)⁻¹

/-- The lowest eigenvalue of a Hermitian matrix. -/
def groundEnergy (H : Matrix n n ℂ) : ℝ := sInf (spectrum ℝ H)

/-! ## Krylov commutators and optical moments -/

/-- The iterated commutator `[H, [H, … [H, J]]]` with `k` factors `H`. -/
def iterLie (H J : Matrix n n ℂ) (k : ℕ) : Matrix n n ℂ := (fun X => ⁅H, X⁆)^[k] J

/-- The Krylov test operators `O₁, …, O_m`, where `O_k` is `i` times the iterated commutator with
`2 k - 1` factors `H`. The index `k : Fin m` stands for `k + 1`. -/
def krylovTest (H J : Matrix n n ℂ) (m : ℕ) (k : Fin m) : Matrix n n ℂ :=
  Complex.I • iterLie H J (2 * k + 1)

/-- The regular optical measure in finite volume, for a mixture of the levels with probabilities
`p` that do not increase with the energy: point masses `V⁻¹ (p i - p j) / (E j - E i) |J i j|²` at
the transition frequencies `E j - E i ≠ 0`. It is `Re σ(|ω|) dω / π` for the regular part `σ` of the optical conductivity. -/
def EigenBasis.opticalMeasure {H : Matrix n n ℂ} (e : EigenBasis H) (V : ℝ) (p : n → ℝ)
    (J : Matrix n n ℂ) : MeasureTheory.Measure ℝ :=
  ∑ i, ∑ j, if e.energy i = e.energy j then 0 else
    ENNReal.ofReal (V⁻¹ * ((p i - p j) / (e.energy j - e.energy i) *
      ‖e.elem J i j‖ ^ 2)) • MeasureTheory.Measure.dirac (e.energy j - e.energy i)

/-- The even moment `μ_{2k} = ∫ ω^{2k} dρ`. -/
def evenMoment (ρ : MeasureTheory.Measure ℝ) (k : ℕ) : ℝ := ∫ ω, ω ^ (2 * k) ∂ρ

/-- The vector `(μ₂, μ₄, …, μ_{2m})`. -/
def momentVec (ρ : MeasureTheory.Measure ℝ) (m : ℕ) (k : Fin m) : ℝ := evenMoment ρ (k + 1)

/-- The Hankel matrix `(μ_{2k+2l})` for `k, l = 1, …, m`. -/
def hankel (ρ : MeasureTheory.Measure ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  of fun k l => evenMoment ρ (k + 1 + (l + 1))

/-- The part `μᵀ H⁺ μ` of the total weight that `m` Krylov operators account for. -/
def hankelBound (ρ : MeasureTheory.Measure ℝ) (m : ℕ) : ℝ :=
  momentVec ρ m ⬝ᵥ pinv (hankel ρ m) *ᵥ momentVec ρ m

/-! ## Transverse wavevectors on a periodic lattice -/

/-- The sites of a periodic lattice with `L a` sites in direction `a`. -/
abbrev Torus {d : ℕ} (L : Fin d → ℕ) : Type := ∀ a, ZMod (L a)

section Fourier

variable {d : ℕ} {L : Fin d → ℕ} [∀ a, NeZero (L a)]

/-- The Fourier sum `A(q) = ∑ exp (-i q·r) a(r)` over all sites. -/
def fourierOp (q : Fin d → ℝ)
    (a : Torus L → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ r, Complex.exp (-Complex.I * ((∑ k, q k * ((r k).val : ℝ) : ℝ) : ℂ)) • a r

/-- The vector `b μ(q) = V⁻¹ ⟨i [J(q), O μ(-q)]⟩`. -/
def transverseVec (V : ℝ) (ρ : Matrix n n ℂ)
    (j : Torus L → Matrix n n ℂ) (o : κ → Torus L → Matrix n n ℂ) (q : Fin d → ℝ) (μ : κ) : ℂ :=
  (V : ℂ)⁻¹ * expect ρ (Complex.I • ⁅fourierOp q j, fourierOp (-q) (o μ)⁆)

/-- The matrix `M μ ν(q) = V⁻¹ ⟨[O μ(-q), [H, O ν(q)]]⟩`. -/
def transverseGram (V : ℝ) (ρ H : Matrix n n ℂ)
    (o : κ → Torus L → Matrix n n ℂ) (q : Fin d → ℝ) : Matrix κ κ ℂ :=
  of fun μ ν => (V : ℂ)⁻¹ * expect ρ ⁅fourierOp (-q) (o μ), ⁅H, fourierOp q (o ν)⁆⁆

/-- The connected static current correlator `Λ(q, 0) = ⟨δJ(q), δJ(q)⟩` in the inner product of
Bogoliubov, Kubo and Mori. -/
def transverseKernel (V β : ℝ) (H : Matrix n n ℂ)
    (j : Torus L → Matrix n n ℂ) (q : Fin d → ℝ) : ℂ :=
  bkm V β H (centered β H (fourierOp q j)) (centered β H (fourierOp q j))

end Fourier

/-- A quantum system on a finite periodic lattice with `L a` sites in the direction `a`: the index
set `n` of the Hilbert space, the Hamiltonian `H`, the diamagnetic operator `K`, the local currents
`j` and the local test operators `o` at each site, all Hermitian. -/
structure LatticeSystem (d : ℕ) (κ : Type) where
  L : Fin d → ℕ
  [neZero : ∀ a, NeZero (L a)]
  n : Type
  [fintype : Fintype n] [decidableEq : DecidableEq n] [nonempty : Nonempty n]
  H : Matrix n n ℂ
  K : Matrix n n ℂ
  j : Torus L → Matrix n n ℂ
  o : κ → Torus L → Matrix n n ℂ
  isHermitian_H : H.IsHermitian
  isHermitian_K : K.IsHermitian
  isHermitian_j : ∀ r, (j r).IsHermitian
  isHermitian_o : ∀ μ r, (o μ r).IsHermitian

namespace LatticeSystem

attribute [instance] neZero fintype decidableEq nonempty

variable {d : ℕ} {κ : Type} (S : LatticeSystem d κ)

/-- The volume, the number of sites. -/
def volume : ℝ := Fintype.card (Torus S.L)

/-- The displacement from `r'` to `r`, in each direction the number of least absolute value. -/
def displacement (r r' : Torus S.L) (a : Fin d) : ℤ := (r a - r' a).valMinAbs

/-- The sites whose displacement from `r` is at most `R` in absolute value in every direction. -/
def ball (r : Torus S.L) (R : ℕ) : Set (Torus S.L) :=
  {r' | ∀ a, |S.displacement r' r a| ≤ R}

end LatticeSystem

/-- The expectation values of the commutators `[j(r), o(r')]` and `[o(r), [H, o(r')]]` are bounded
by a summable function `g` of the displacement, the same one for a whole sequence of lattices. -/
def LatticeSystem.HasSummableBound {d : ℕ} {κ : Type} (S : ℕ → LatticeSystem d κ) (β : ℝ)
    (g : (Fin d → ℤ) → ℝ) : Prop :=
  Summable g ∧
    (∀ m μ r r', ‖expect (gibbs β (S m).H) ⁅(S m).j r, (S m).o μ r'⁆‖ ≤
      g ((S m).displacement r r')) ∧
    ∀ m μ ν r r', ‖expect (gibbs β (S m).H) ⁅(S m).o μ r, ⁅(S m).H, (S m).o ν r'⁆⁆‖ ≤
      g ((S m).displacement r r')

/-! ## Temperatures that a jump relation allows -/

/-- The temperatures `T > 0` with `T ≤ c limsup B(T')` for `T' → T` from below, together with
`0`. -/
def admissible (c : ℝ) (B : ℝ → ℝ) : Set ℝ :=
  {0} ∪ {T | 0 < T ∧ (T : EReal) ≤
    (c : EReal) * Filter.limsup (fun T' => (B T' : EReal)) (nhdsWithin T (Set.Iio T))}

end

noncomputable section

open Matrix

/-! ## Fermions -/

section Fermions

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- An occupation of the modes `ι`: every mode holds `0` or `1` fermions. -/
abbrev Config (ι : Type*) := ι → Fin 2

/-- An operator on the Fock space of the modes `ι`, written as a matrix in the occupation basis. -/
abbrev Op (ι : Type*) := Matrix (Config ι) (Config ι) ℂ

/-- The tensor product of one `2 × 2` matrix for each mode. -/
def tensor (a : ι → Matrix (Fin 2) (Fin 2) ℂ) : Op ι := fun s t => ∏ i, a i (s i) (t i)

/-- The sign `(-1)^n` of a mode with `n` fermions. -/
def signZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The `2 × 2` matrix that maps `|1⟩` to `|0⟩`. -/
def lower : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- The annihilation operator of mode `i`: the sign `(-1)^{n_j}` on all modes `j < i`, the lowering
matrix on mode `i`, and the identity on all modes `j > i`. -/
def annihilate (i : ι) : Op ι :=
  tensor fun j => if j < i then signZ else if j = i then lower else 1

/-- The creation operator of mode `i`. -/
def create (i : ι) : Op ι := (annihilate i)ᴴ

/-- The one-body operator `∑ A p q c_p† c_q`. -/
def quadratic (A : Matrix ι ι ℂ) : Op ι := ∑ p, ∑ q, A p q • (create p * annihilate q)

end Fermions

/-! ## Hopping models with a twist -/

section Hopping

variable {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ}

/-- The Hamiltonian `-t ∑ a, (exp (-i θ_a) T a + exp (i θ_a) (T a)†) + W` with the twist `θ_a = θ`
in the direction `a = x` and `θ_a = 0` in all others. Here `T a` moves one particle forward in the
direction `a`, and `W` is a function of the occupation numbers. -/
def hopHam (T : Fin d → Matrix n n ℂ) (x : Fin d) (t : ℝ) (W : n → ℝ) (θ : ℝ) : Matrix n n ℂ :=
  (∑ a, -(t : ℂ) • (Complex.exp (-Complex.I * (if a = x then θ else 0 : ℝ)) • T a +
    Complex.exp (Complex.I * (if a = x then θ else 0 : ℝ)) • (T a)ᴴ))
    + diagonal fun s => (W s : ℂ)

end Hopping

/-! ## The Hubbard model for fermions with spin 1/2 -/

section Hubbard

variable {Λ : Type*} [Fintype Λ] [LinearOrder Λ]

/-- The forward hop `∑ σ, c†_{jσ} c_{iσ}` along the directed bond `b = (i, j)`. -/
def hop (b : Λ × Λ) : Op (Λ ×ₗ Fin 2) :=
  ∑ σ : Fin 2, create (toLex (b.2, σ)) * annihilate (toLex (b.1, σ))

/-- The number of fermions at site `i`. -/
def siteNumber (s : Config (Λ ×ₗ Fin 2)) (i : Λ) : ℕ :=
  (s (toLex (i, 0)) : ℕ) + (s (toLex (i, 1)) : ℕ)

/-- The indicator `d_i` of two fermions at site `i`. -/
def doublon (s : Config (Λ ×ₗ Fin 2)) (i : Λ) : ℝ := if siteNumber s i = 2 then 1 else 0

/-- The indicator `h_i` of no fermion at site `i`. -/
def holon (s : Config (Λ ×ₗ Fin 2)) (i : Λ) : ℝ := if siteNumber s i = 0 then 1 else 0

/-- The occupations with `N` fermions. -/
abbrev Sector (Λ : Type*) [Fintype Λ] (N : ℕ) : Type _ :=
  {s : Config (Λ ×ₗ Fin 2) // ∑ i, siteNumber s i = N}

/-- The oriented dipole `∑ (h_i d_j - d_i h_j)` over directed bonds `(i, j)`. -/
def dipole (h d : Λ → ℝ) (B : Finset (Λ × Λ)) : ℝ := ∑ b ∈ B, (h b.1 * d b.2 - d b.1 * h b.2)

/-- The forward hops along the directed bonds `B` on the occupations with `N` fermions. -/
def fermionHop (N : ℕ) (B : Finset (Λ × Λ)) : Matrix (Sector Λ N) (Sector Λ N) ℂ :=
  (∑ b ∈ B, hop b).submatrix Subtype.val Subtype.val

end Hubbard

/-! ## Bosons, and bonds of hypercubic lattices -/

section Bosons

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {d : ℕ}

/-- The occupations of the sites `Λ` with `N` bosons. -/
abbrev BosonSector (Λ : Type*) [Fintype Λ] (N : ℕ) : Type _ :=
  {s : Λ → Fin (N + 1) // ∑ i, (s i : ℕ) = N}

/-- The forward hops `∑ b†_j b_i` along the directed bonds `(i, j)` of `B`: the matrix element from
`s` to `s'` is `√(s i) √(s j + 1)` if `s'` arises from `s` by moving one boson from `i` to `j`. The
bonds are meant to join different sites. -/
def bosonHop (N : ℕ) (B : Finset (Λ × Λ)) : Matrix (BosonSector Λ N) (BosonSector Λ N) ℂ :=
  of fun s' s => ∑ b ∈ B,
    if (s'.1 b.1 : ℕ) + 1 = s.1 b.1 ∧ (s'.1 b.2 : ℕ) = s.1 b.2 + 1 ∧
      ∀ k, k ≠ b.1 → k ≠ b.2 → s'.1 k = s.1 k
    then ((√(s.1 b.1 : ℕ) * √((s.1 b.2 : ℕ) + 1) : ℝ) : ℂ) else 0

/-- The directed bonds `(i, i + e_a)` of a periodic hypercubic lattice. The sites `Λ` are numbered
by the points of the torus. -/
def periodicBonds {L : Fin d → ℕ} [∀ a, NeZero (L a)] (φ : Λ ≃ Torus L) (a : Fin d) :
    Finset (Λ × Λ) :=
  Finset.univ.image fun i => (i, φ.symm (φ i + Pi.single a 1))

/-- The directed bonds `(i, i + e_a)` of a hypercubic box with open boundary conditions. -/
def openBonds {L : Fin d → ℕ} (φ : Λ ≃ ∀ a, Fin (L a)) (a : Fin d) : Finset (Λ × Λ) :=
  Finset.univ.filter fun b => (φ b.2 a : ℕ) = φ b.1 a + 1 ∧ ∀ c, c ≠ a → φ b.2 c = φ b.1 c

end Bosons

/-! ## The Hubbard Hamiltonians and the Mott cancellation -/

section Mott

variable {d : ℕ}

/-- The twisted Fermi--Hubbard Hamiltonian for `N` fermions with hopping `t` along the directed
bonds `B a`, on-site repulsion `U` and the twist `θ` in the direction `x`. -/
def fermiHubbard {Λ : Type*} [Fintype Λ] [LinearOrder Λ] (N : ℕ) (B : Fin d → Finset (Λ × Λ))
    (x : Fin d) (t U θ : ℝ) : Matrix (Sector Λ N) (Sector Λ N) ℂ :=
  hopHam (fun a => fermionHop N (B a)) x t (fun s => U * ∑ i, doublon s.1 i) θ

/-- The oriented doublon-holon dipole `∑ (h_i d_j - d_i h_j)` along the directed bonds `B`. -/
def fermionDipole {Λ : Type*} [Fintype Λ] [LinearOrder Λ] (N : ℕ) (B : Finset (Λ × Λ)) :
    Matrix (Sector Λ N) (Sector Λ N) ℂ :=
  diagonal fun s => (dipole (holon s.1) (doublon s.1) B : ℂ)

/-- The twisted Bose--Hubbard Hamiltonian for `N` bosons. -/
def boseHubbard {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (N : ℕ) (B : Fin d → Finset (Λ × Λ))
    (x : Fin d) (t U θ : ℝ) : Matrix (BosonSector Λ N) (BosonSector Λ N) ℂ :=
  hopHam (fun a => bosonHop N (B a)) x t
    (fun s => U / 2 * ∑ i, ((s.1 i : ℕ) : ℝ) * (((s.1 i : ℕ) : ℝ) - 1)) θ

/-- The dipole for bosons at the filling `n₀`: `h_i` is the indicator of `n₀ - 1` and `d_i` that of
`n₀ + 1` bosons at site `i`. -/
def bosonDipole {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (n₀ N : ℕ) (B : Finset (Λ × Λ)) :
    Matrix (BosonSector Λ N) (BosonSector Λ N) ℂ :=
  diagonal fun s => (dipole (fun i => if (s.1 i : ℕ) + 1 = n₀ then 1 else 0)
    (fun i => if (s.1 i : ℕ) = n₀ + 1 then 1 else 0) B : ℂ)

/-- The leading term `(2 / (V U)) ‖P₁ K Ψ‖²`, where `P₁` projects on the occupations with one
excitation, `D s = 1`. -/
def leadingTerm {n : Type*} [Fintype n] (V U : ℝ) (K : Matrix n n ℂ) (D : n → ℝ) (Ψ : n → ℂ) : ℝ :=
  2 / (V * U) * ∑ s, if D s = 1 then ‖(K *ᵥ Ψ) s‖ ^ 2 else 0

/-- **The Mott cancellation** for a family of twisted Hamiltonians `H t U θ`, a test operator `O`
and the number `D` of excitations of an occupation. There are constants such that for small `t / U`
and a simple ground state: let `Ψ₀` be the part of the ground state without excitations, normalized.
The ground state is within `O(t / U)` of `Ψ₀`. The kinetic term `V⁻¹ ⟨K⟩` and the correlators `b`
and `M` agree with the leading term `(2 / (V U)) ⟨Ψ₀, K P₁ K Ψ₀⟩` up to `O(t⁴ / U³)`. The leading
term is at least a fixed positive multiple of `t² / U`. The bound `V⁻¹ ⟨K⟩ - b² / M` on the
stiffness at temperature zero is `O(t⁴ / U³)`. -/
def MottCancels {n : Type*} [Fintype n] [DecidableEq n] (V : ℝ) (H : ℝ → ℝ → ℝ → Matrix n n ℂ)
    (O : Matrix n n ℂ) (D : n → ℝ) : Prop :=
  ∃ C c r : ℝ, 0 < C ∧ 0 < c ∧ 0 < r ∧ ∀ t U : ℝ, 0 < t → 0 < U → t ≤ r * U →
    ∀ (e : EigenBasis (H t U 0)) (a : n), (∀ i, i ≠ a → e.energy a < e.energy i) →
      ∃ Ψ₀ : n → ℂ, (∃ ν : ℝ, 0 < ν ∧ ∀ s, Ψ₀ s = if D s = 0 then ν * e.vec s a else 0) ∧
        ∑ s, ‖Ψ₀ s‖ ^ 2 = 1 ∧ ∑ s, ‖e.vec s a - Ψ₀ s‖ ^ 2 ≤ C * (t / U) ^ 2 ∧
        c * (t ^ 2 / U) ≤ leadingTerm V U (diamagnetic (H t U)) D Ψ₀ ∧
        (∀ y ∈ ({V⁻¹ * (expect e.groundState (diamagnetic (H t U))).re,
            staticLin V e.groundState (current (H t U)) O,
            staticForm V e.groundState (H t U 0) O O} : Set ℝ),
          |y - leadingTerm V U (diamagnetic (H t U)) D Ψ₀| ≤ C * (t ^ 4 / U ^ 3)) ∧
        stiffnessZero V (H t U) ≤
          (boundOne V e.groundState (H t U 0) (current (H t U)) (diamagnetic (H t U)) O : EReal) ∧
        |boundOne V e.groundState (H t U 0) (current (H t U)) (diamagnetic (H t U)) O| ≤
          C * (t ^ 4 / U ^ 3)

end Mott

/-! ## Bands -/

section Bands

variable {𝕂 𝕆 𝔹 : Type*} [Fintype 𝕂] [LinearOrder 𝕂] [Fintype 𝕆] [LinearOrder 𝕆] [Fintype 𝔹]
  {d : ℕ}

/-- The one-body operator `∑ k, c_k† A(k) c_k` for wavevectors `k` in `𝕂` and orbitals in `𝕆`. -/
def bandOp (A : 𝕂 → Matrix 𝕆 𝕆 ℂ) : Op (𝕂 ×ₗ 𝕆) :=
  quadratic (of fun p q => if (ofLex p).1 = (ofLex q).1 then
    A (ofLex p).1 (ofLex p).2 (ofLex q).2 else 0)

/-- The partial derivative of a matrix function of the wavevector in the direction `x`. -/
def partialK (x : Fin d) (f : (Fin d → ℝ) → Matrix 𝕆 𝕆 ℂ) (k : Fin d → ℝ) : Matrix 𝕆 𝕆 ℂ :=
  of fun α β => deriv (fun s : ℝ => f (k + Pi.single x s) α β) 0

/-- A smooth complete spectral decomposition: the bands `ε n` are real functions and the `P n(k)`
are orthogonal projectors that add up to one, all twice continuously differentiable. -/
def IsBandDecomposition (ε : 𝔹 → (Fin d → ℝ) → ℝ) (P : 𝔹 → (Fin d → ℝ) → Matrix 𝕆 𝕆 ℂ) : Prop :=
  (∀ n, ContDiff ℝ 2 (ε n)) ∧ (∀ n α β, ContDiff ℝ 2 fun k => P n k α β) ∧
  (∀ n k, (P n k).IsHermitian) ∧ (∀ n k, P n k * P n k = P n k) ∧
  (∀ n m k, n ≠ m → P n k * P m k = 0) ∧ ∀ k, ∑ n, P n k = 1

/-- The Bloch Hamiltonian `h(k) = ∑ n, ε n(k) P n(k)`. -/
def bloch (ε : 𝔹 → (Fin d → ℝ) → ℝ) (P : 𝔹 → (Fin d → ℝ) → Matrix 𝕆 𝕆 ℂ) (k : Fin d → ℝ) :
    Matrix 𝕆 𝕆 ℂ := ∑ n, (ε n k : ℂ) • P n k

/-- The interband generator `i ∑ n, P n(k) ∂P n(k)` with the derivative in the direction `x`. It
depends on the projectors only, not on a choice of Bloch eigenvectors. -/
def berry (x : Fin d) (P : 𝔹 → (Fin d → ℝ) → Matrix 𝕆 𝕆 ℂ) (k : Fin d → ℝ) : Matrix 𝕆 𝕆 ℂ :=
  Complex.I • ∑ n, P n k * partialK x (P n) k

/-- The twisted band Hamiltonian `∑ k, c_k† h(k - θ e_x) c_k + W`, where `W` is an arbitrary
interaction, and the wavevectors are the points `q i`. -/
def bandHam (x : Fin d) (q : 𝕂 → Fin d → ℝ) (ε : 𝔹 → (Fin d → ℝ) → ℝ)
    (P : 𝔹 → (Fin d → ℝ) → Matrix 𝕆 𝕆 ℂ) (W : Op (𝕂 ×ₗ 𝕆)) (θ : ℝ) : Op (𝕂 ×ₗ 𝕆) :=
  bandOp (fun i => bloch ε P (q i - Pi.single x θ)) + W

end Bands

end

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff

/-! ## Wave functions and derivatives -/

/-- The positions of the particles `ι` on a `d`-dimensional torus, in units of the side lengths. -/
abbrev Positions (ι : Type) (d : ℕ) : Type := UnitAddTorus (ι × Fin d)

/-- Square-integrable wave functions. -/
abbrev WaveFn (ι : Type) [Fintype ι] (d : ℕ) : Type :=
  Lp ℂ 2 (volume : Measure (Positions ι d))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The positions with the coordinate `p` moved by `s`. -/
def move (p : ι × Fin d) (s : ℝ) (r : Positions ι d) : Positions ι d :=
  r + Pi.single p (s : UnitAddCircle)

/-- The wave function `r ↦ u (r + s e_p)`. -/
def translate (p : ι × Fin d) (s : ℝ) : WaveFn ι d →ₗᵢ[ℂ] WaveFn ι d :=
  Lp.compMeasurePreservingₗᵢ ℂ (move p s) (measurePreserving_add_right volume _)

/-- `v` is the partial derivative of `u` in the coordinate `p`: the difference quotients converge to
`v` in the mean square. -/
def HasPartial (p : ι × Fin d) (u v : WaveFn ι d) : Prop :=
  Tendsto (fun s : ℝ => (s : ℂ)⁻¹ • (translate p s u - u)) (𝓝[≠] 0) (𝓝 v)

/-- The partial derivative in the coordinate `p`, meant for wave functions in `H¹`. -/
def partialDeriv (p : ι × Fin d) (u : WaveFn ι d) : WaveFn ι d :=
  limUnder (𝓝[≠] (0 : ℝ)) fun s : ℝ => (s : ℂ)⁻¹ • (translate p s u - u)

/-- The Sobolev space `H¹`: all partial derivatives exist in the mean square. -/
def sobolev (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) : Submodule ℂ (WaveFn ι d) where
  carrier := {u | ∀ p, ∃ v, HasPartial p u v}
  zero_mem' := fun p => ⟨0, by simp [HasPartial]⟩
  add_mem' := fun {u u'} hu hu' p => by
    obtain ⟨⟨v, hv⟩, v', hv'⟩ := And.intro (hu p) (hu' p)
    exact ⟨v + v', (hv.add hv').congr fun s => by rw [map_add, ← smul_add, add_sub_add_comm]⟩
  smul_mem' := fun c u hu p => by
    obtain ⟨v, hv⟩ := hu p
    exact ⟨c • v, (hv.const_smul c).congr fun s => by rw [map_smul, ← smul_sub, smul_comm]⟩

omit [DecidableEq ι] in
theorem measurePreserving_exchange (σ : Equiv.Perm ι) :
    MeasurePreserving (fun (r : Positions ι d) (p : ι × Fin d) => r (σ p.1, p.2)) := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : ι × Fin d => UnitAddCircle)
    (Equiv.prodCongr σ (Equiv.refl (Fin d)))).symm
  convert! h using 1

/-- The wave function with the particles exchanged by `σ`. -/
def exchange (σ : Equiv.Perm ι) : WaveFn ι d →ₗᵢ[ℂ] WaveFn ι d :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun (r : Positions ι d) (p : ι × Fin d) => r (σ p.1, p.2))
    (measurePreserving_exchange σ)

/-- The wave functions of particles with the exchange sign `ε`: `ε = 1` for bosons, and
`ε = Equiv.Perm.sign` for fermions. -/
def sector (ι : Type) [Fintype ι] (d : ℕ) (ε : Equiv.Perm ι →* ℤˣ) : Submodule ℂ (WaveFn ι d) where
  carrier := {u | ∀ σ, exchange σ u = ((ε σ : ℤ) : ℂ) • u}
  zero_mem' := by simp
  add_mem' := fun {u v} hu hv σ => by rw [map_add, hu σ, hv σ, smul_add]
  smul_mem' := fun c u hu σ => by rw [map_smul, hu σ, smul_comm]

/-! ## The Hamiltonian as a quadratic form -/

/-- The data of a continuum system: the side lengths `L` of the torus, the mass `m`, the direction
`x` of the twist, the exchange sign `ε` of the particles, and the total potential energy `W` of the
external forces and of all interactions as a function of all positions. -/
structure Continuum (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) where
  L : Fin d → ℝ
  m : ℝ
  x : Fin d
  ε : Equiv.Perm ι →* ℤˣ
  W : Positions ι d → ℝ

namespace Continuum

variable (S : Continuum ι d)

/-- The volume of the torus. -/
def volume : ℝ := ∏ a, S.L a

/-- The momentum `(-i ∂_p - θ δ)` in the coordinate `p`, shifted by `θ` in the direction `x`. -/
def momentum (θ : ℝ) (p : ι × Fin d) (u : WaveFn ι d) : WaveFn ι d :=
  (-Complex.I / S.L p.2) • partialDeriv p u - ((if p.2 = S.x then θ else 0 : ℝ) : ℂ) • u

/-- The form of the kinetic energy `∑ (p_j - θ e_x)² / 2m`. -/
def kinetic (θ : ℝ) (u v : WaveFn ι d) : ℂ :=
  ((2 * S.m : ℝ) : ℂ)⁻¹ * ∑ p, ⟪S.momentum θ p u, S.momentum θ p v⟫_ℂ

/-- The form of the potential energy. -/
def potential (u v : WaveFn ι d) : ℂ :=
  ∫ r, (S.W r : ℂ) * (starRingEnd ℂ (u r) * v r)

/-- The form of the Hamiltonian `H(θ)`. -/
def energyForm (θ : ℝ) (u v : WaveFn ι d) : ℂ := S.kinetic θ u v + S.potential u v

/-- The form domain: the wave functions in `H¹` with the exchange sign of the particles. -/
def domain : Submodule ℂ (WaveFn ι d) := sobolev ι d ⊓ sector ι d S.ε

/-- The conditions on the system: positive lengths and mass, and a real potential, symmetric in the
particles, that is relatively form-bounded with respect to the kinetic energy with a bound
`a < 1`. -/
structure IsAdmissible : Prop where
  L_pos : ∀ a, 0 < S.L a
  m_pos : 0 < S.m
  measurable : Measurable S.W
  symmetric : ∀ (σ : Equiv.Perm ι) (r : Positions ι d), S.W (fun p => r (σ p.1, p.2)) = S.W r
  form_bound : ∃ a b : ℝ, 0 ≤ a ∧ a < 1 ∧ 0 ≤ b ∧ ∀ u ∈ S.domain,
    Integrable (fun r => S.W r * ‖u r‖ ^ 2) ∧
      |∫ r, S.W r * ‖u r‖ ^ 2| ≤ a * (S.kinetic 0 u u).re + b * ‖u‖ ^ 2

/-- An orthonormal basis `state` of the wave functions with the exchange sign of the particles, made
of eigenvectors of `H(θ)` with the eigenvalues `energy`. They lie in the form domain, and the
eigenvalue equation holds in the sense of forms. -/
structure FormEigenBasis (θ : ℝ) (κ : Type) where
  energy : κ → ℝ
  state : HilbertBasis κ ℂ (sector ι d S.ε)
  mem_domain : ∀ n, (state n : WaveFn ι d) ∈ S.domain
  eigen : ∀ n, ∀ v ∈ S.domain,
    S.energyForm θ (state n) v = (energy n : ℂ) * ⟪(state n : WaveFn ι d), v⟫_ℂ

/-! ## Thermal averages, stiffness and Drude weight -/

/-- The current operator `J = -(1/m) ∑ p_{j,x}`. -/
def currentOp (u : WaveFn ι d) : WaveFn ι d :=
  (-(S.m : ℂ)⁻¹) • ∑ j : ι, S.momentum 0 (j, S.x) u

namespace FormEigenBasis

variable {S} {θ : ℝ} {κ : Type} (e : S.FormEigenBasis θ κ)

/-- The partition function `∑ exp (-β E n)`. -/
def partition (β : ℝ) : ℝ := ∑' n, Real.exp (-β * e.energy n)

/-- The free energy `-β⁻¹ ln Z`. -/
def freeEnergy (β : ℝ) : ℝ := -β⁻¹ * Real.log (e.partition β)

/-- The Boltzmann probabilities. -/
def prob (β : ℝ) (n : κ) : ℝ := Real.exp (-β * e.energy n) / e.partition β

/-- The probabilities at temperature zero: equal for all ground states, `0` for all others. -/
def groundProb (n : κ) : ℝ :=
  open Classical in
  if ∀ k, e.energy n ≤ e.energy k then (Nat.card {k // ∀ l, e.energy k ≤ e.energy l} : ℝ)⁻¹ else 0

/-- The average of a function of the positions in the mixture with the probabilities `p`. -/
def mean (p : κ → ℝ) (g : Positions ι d → ℝ) : ℝ :=
  ∑' n, p n * ∫ r, g r * ‖(e.state n : WaveFn ι d) r‖ ^ 2

/-- The matrix elements `⟨n| J |k⟩` of the current. -/
def currentElem (n k : κ) : ℂ := ⟪(e.state n : WaveFn ι d), S.currentOp (e.state k)⟫_ℂ

/-- One term of the spectral weight of the current at nonzero frequency. -/
def regularTerm (p : κ → ℝ) (q : κ × κ) : ℝ :=
  if e.energy q.1 = e.energy q.2 then 0 else
    (p q.1 - p q.2) / (e.energy q.2 - e.energy q.1) * ‖e.currentElem q.1 q.2‖ ^ 2

/-- The Kubo Drude weight `V⁻¹ (⟨K⟩ - ∑ (p n - p k) / (E k - E n) |J n k|²)` with `⟨K⟩ = N / m`. -/
def drude (p : κ → ℝ) : ℝ :=
  S.volume⁻¹ * (Fintype.card ι / S.m - ∑' q, e.regularTerm p q)

end FormEigenBasis

/-- The superfluid stiffness as the upper curvature of the free energy,
`V⁻¹ limsup (F(θ) + F(-θ) - 2 F(0)) / θ²` for `θ → 0`. It is `V⁻¹ F''(0)` wherever the second
derivative exists. -/
def upperStiffness (F : ℝ → ℝ) : EReal :=
  limsup (fun θ : ℝ => ((S.volume⁻¹ * ((F θ + F (-θ) - 2 * F 0) / θ ^ 2) : ℝ) : EReal)) (𝓝[≠] 0)

/-! ## Phases -/

/-- A smooth real periodic phase that is symmetric in the particles. -/
structure IsPhase (Φ : Positions ι d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ fun y : ι × Fin d → ℝ => Φ fun p => (y p : UnitAddCircle)
  symmetric : ∀ (σ : Equiv.Perm ι) (r : Positions ι d), Φ (fun p => r (σ p.1, p.2)) = Φ r

/-- The derivative `∂_p Φ` in the coordinate `p`, in units of length. -/
def gradPhase (Φ : Positions ι d → ℝ) (p : ι × Fin d) (r : Positions ι d) : ℝ :=
  (S.L p.2)⁻¹ * deriv (fun s : ℝ => Φ (move p s r)) 0

/-- The local value `∑ |∇_j Φ + e_x|²` of the phase bound. -/
def phaseDensity (Φ : Positions ι d → ℝ) (r : Positions ι d) : ℝ :=
  ∑ p, (S.gradPhase Φ p r + if p.2 = S.x then 1 else 0) ^ 2

/-- The wave function multiplied by a real function that keeps it square-integrable. -/
def multiply (Φ : Positions ι d → ℝ) (u : WaveFn ι d) : WaveFn ι d :=
  open Classical in
  if h : MemLp (fun r => (Φ r : ℂ) * u r) 2 (MeasureTheory.volume : Measure (Positions ι d)) then
    h.toLp else 0

/-- The correlator `b(Φ) = V⁻¹ ⟨i [J, Φ]⟩` in the sense of forms. -/
def linPhase {κ : Type} (e : S.FormEigenBasis 0 κ) (p : κ → ℝ) (Φ : Positions ι d → ℝ) : ℝ :=
  S.volume⁻¹ * ∑' n, p n * (Complex.I *
    (⟪S.currentOp (e.state n), multiply Φ (e.state n)⟫_ℂ -
      ⟪multiply Φ (e.state n), S.currentOp (e.state n)⟫_ℂ)).re

/-- The correlator `M(Φ, Ψ) = V⁻¹ ⟨[Φ, [H, Ψ]]⟩` in the sense of forms. -/
def formPhase {κ : Type} (e : S.FormEigenBasis 0 κ) (p : κ → ℝ) (Φ Ψ : Positions ι d → ℝ) : ℝ :=
  S.volume⁻¹ * ∑' n, p n *
    (S.energyForm 0 (multiply Φ (e.state n)) (multiply Ψ (e.state n)) +
      S.energyForm 0 (multiply Ψ (e.state n)) (multiply Φ (e.state n)) -
      S.energyForm 0 (multiply Ψ (multiply Φ (e.state n))) (e.state n) -
      S.energyForm 0 (e.state n) (multiply Ψ (multiply Φ (e.state n)))).re

/-- The factor `m V / N` between a stiffness and a superfluid fraction. -/
def fraction : ℝ := S.m * S.volume / Fintype.card ι

/-- The phase bound `N⁻¹ ⟨∑ |∇_j Φ + e_x|²⟩` on the superfluid fraction. -/
def phaseBound {κ : Type} (e : S.FormEigenBasis 0 κ) (p : κ → ℝ) (Φ : Positions ι d → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * e.mean p (S.phaseDensity Φ)

/-! ## Densities, one-body and two-body phases -/

/-- The joint distribution of all positions in the mixture with the probabilities `p`. -/
def positionLaw {κ : Type} (e : S.FormEigenBasis 0 κ) (p : κ → ℝ) : Measure (Positions ι d) :=
  Measure.sum fun n => ENNReal.ofReal (p n) •
    (MeasureTheory.volume : Measure (Positions ι d)).withDensity fun r =>
      ENNReal.ofReal (‖(e.state n : WaveFn ι d) r‖ ^ 2)

/-- The position of the particle `j`. -/
def position (j : ι) (r : Positions ι d) : UnitAddTorus (Fin d) := fun a => r (j, a)

/-- The one-body density. In thermal equilibrium its total mass is the number of particles. -/
def density {κ : Type} (e : S.FormEigenBasis 0 κ) (p : κ → ℝ) : Measure (UnitAddTorus (Fin d)) :=
  ∑ j, (S.positionLaw e p).map (position j)

/-- A smooth periodic function of one position. -/
def IsOneBody (φ : UnitAddTorus (Fin d) → ℝ) : Prop :=
  ContDiff ℝ ∞ fun y : Fin d → ℝ => φ fun a => (y a : UnitAddCircle)

/-- The derivative of a function of one position in the direction `a`, in units of length. -/
def gradOne (φ : UnitAddTorus (Fin d) → ℝ) (a : Fin d) (r : UnitAddTorus (Fin d)) : ℝ :=
  (S.L a)⁻¹ * deriv (fun s : ℝ => φ (r + Pi.single a (s : UnitAddCircle))) 0

/-- The phase `∑ φ(r_j)`. -/
def oneBodyPhase (φ : UnitAddTorus (Fin d) → ℝ) (r : Positions ι d) : ℝ := ∑ j, φ (position j r)

/-- Saslow's bound on the superfluid fraction for the one-body density `ρ`, the infimum of the energy
`N⁻¹ ∫ |∇φ + e_x|² ρ` over all smooth periodic functions of one position. -/
def saslow (ρ : Measure (UnitAddTorus (Fin d))) : ℝ :=
  ⨅ φ : {φ : UnitAddTorus (Fin d) → ℝ // IsOneBody φ}, (Fintype.card ι : ℝ)⁻¹ *
    ∫ r, ∑ a, (S.gradOne φ.1 a r + if a = S.x then 1 else 0) ^ 2 ∂ρ

/-- Leggett's bound on the superfluid fraction for the one-body density `ρ`: the harmonic mean of
the density `ρ̄(x)`, averaged over all other directions, divided by `N`. It is zero if `∫ 1 / ρ̄`
diverges. -/
def leggett (ρ : Measure (UnitAddTorus (Fin d))) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ((∫⁻ y, ((ρ.map fun r => r S.x).rnDeriv
    (MeasureTheory.volume : Measure UnitAddCircle) y)⁻¹)⁻¹).toReal

/-! ## Mixtures and symmetry -/

/-- The mixtures of thermal equilibrium at the temperatures `T ≥ 0`: the Gibbs state at `T > 0`, and
the equal mixture of all ground states at `T = 0`. -/
def FormEigenBasis.IsEquilibrium {S : Continuum ι d} {κ : Type} (e : S.FormEigenBasis 0 κ)
    (p : κ → ℝ) : Prop :=
  (∃ β, 0 < β ∧ p = e.prob β) ∨ p = e.groundProb

/-- The potential does not change if all particles move together in the direction `x`. -/
def IsTranslationInvariant : Prop :=
  ∀ (s : ℝ) (r : Positions ι d),
    S.W (fun q => r q + if q.2 = S.x then (s : UnitAddCircle) else 0) = S.W r

end Continuum

end

end MazurDual
