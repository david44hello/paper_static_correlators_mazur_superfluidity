/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

/-!
# Static upper bounds on superfluidity: the statements

This file states Lemma 1, Theorems 1 to 7 and Proposition 1 with every definition they need. It
imports only Mathlib. The proofs are in the library `MazurDual`.

Operators of lattice systems are complex matrices with rows and columns in a finite type `n`. Each statement about an
energy, a stiffness or a Drude weight is for at least one state, `V > 0`, and `β > 0` or the limit `β → ∞`. A
Hamiltonian `H θ` with a twist is Hermitian and of class `C²` near `θ = 0` (`IsTwist`), the systems of Theorem 4 are
admissible (`IsAdmissible`), and the bands of Theorem 7 are of class `C²` (`IsBandDecomposition`). The limits at
temperature zero exist by `theorem_1_zero`. Outside the range for which a definition is meant, Lean still gives a value.
A quotient by zero, the logarithm of zero, a derivative, sum or integral that does not exist, the supremum of a set of
reals that is empty or has no upper bound, and the infimum of one that is empty or has no lower bound are `0`, and a
limit `limUnder` that does not exist is arbitrary. -/

@[expose] public section

namespace MazurDual
noncomputable section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] {κ : Type*} [Fintype κ] [DecidableEq κ]
/-! ## Gibbs states, free energy and superfluid stiffness -/
/-- The partition function `Tr exp (-β H)`. -/
def partition (β : ℝ) (H : Matrix n n ℂ) : ℝ := (trace (NormedSpace.exp (-(β : ℂ) • H))).re
/-- The Gibbs state `exp (-β H) / Tr exp (-β H)`. -/
def gibbs (β : ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  (partition β H : ℂ)⁻¹ • NormedSpace.exp (-(β : ℂ) • H)
/-- The expectation value `⟨A⟩ = Tr (ρ A)` in the state `ρ`. -/
def expect (ρ A : Matrix n n ℂ) : ℂ := trace (ρ * A)
/-- The Helmholtz free energy `-β⁻¹ ln Tr exp (-β H)`. -/
def freeEnergy (β : ℝ) (H : Matrix n n ℂ) : ℝ := -β⁻¹ * Real.log (partition β H)
/-- A twisted Hamiltonian: every `H θ` is Hermitian, and `H` is of class `C²` near `θ = 0`. -/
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
/-- An orthonormal eigenbasis: the columns of the unitary `vec` are eigenvectors of `H`. -/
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
def prob (β : ℝ) (i : n) : ℝ := Real.exp (-β * e.energy i) / ∑ j, Real.exp (-β * e.energy j)
/-- The probabilities at temperature zero: equal for all ground states, `0` for all others. -/
def groundProb (i : n) : ℝ := if ∀ j, e.energy i ≤ e.energy j then
    ((Finset.univ.filter fun i => ∀ j, e.energy i ≤ e.energy j).card : ℝ)⁻¹ else 0
/-- The equal-weight mixture of all ground states, `P₀ / d₀`. -/
def groundState : Matrix n n ℂ := e.vec * diagonal (fun i => (e.groundProb i : ℂ)) * e.vecᴴ
/-- The spectral weight `V⁻¹ ∑ (p i - p j) / (E j - E i) |J i j|²` over `E i ≠ E j`. -/
def regularWeight (V : ℝ) (p : n → ℝ) (J : Matrix n n ℂ) : ℝ :=
  V⁻¹ * ∑ i, ∑ j, if e.energy i = e.energy j then 0 else
    (p i - p j) / (e.energy j - e.energy i) * ‖e.elem J i j‖ ^ 2
/-- The plateau `(β / V) (∑ p i |J i j|² - ⟨J⟩²)` of the current correlations, `E i = E j`. -/
def plateau (V β : ℝ) (J : Matrix n n ℂ) : ℝ :=
  β / V * ((∑ i, ∑ j, if e.energy i = e.energy j then e.prob β i * ‖e.elem J i j‖ ^ 2 else 0)
    - (expect (gibbs β H) J).re ^ 2)
/-- The Kubo Drude weight `V⁻¹ ⟨K⟩` minus the spectral weight at nonzero frequency. -/
def drude (V β : ℝ) (J K : Matrix n n ℂ) : ℝ :=
  V⁻¹ * (expect (gibbs β H) K).re - e.regularWeight V (e.prob β) J
/-- The optimal test operator: `i J i j / (E j - E i)` if `E i ≠ E j`, and `0` if `E i = E j`. -/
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
def bkm (V β : ℝ) (H A B : Matrix n n ℂ) : ℂ := (V : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..β, expect (gibbs β H)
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
def combination (c : κ → ℝ) (O : κ → Matrix n n ℂ) : Matrix n n ℂ := ∑ μ, (c μ : ℂ) • O μ
/-- The Moore--Penrose pseudoinverse of a Hermitian matrix: eigenvalues `x ≠ 0` become `x⁻¹`. -/
def pinv {𝕜 : Type*} [RCLike 𝕜] (M : Matrix κ κ 𝕜) : Matrix κ κ 𝕜 := cfc (fun x : ℝ => x⁻¹) M
/-- The quadratic trial bound `V⁻¹ ⟨K⟩ - 2 cᵀ b + cᵀ M c`. -/
def trialBound (V : ℝ) (ρ H J K : Matrix n n ℂ) (O : κ → Matrix n n ℂ) (c : κ → ℝ) : ℝ :=
  V⁻¹ * (expect ρ K).re - 2 * (c ⬝ᵥ staticVec V ρ J O) + c ⬝ᵥ staticGram V ρ H O *ᵥ c
/-- Mazur's bound `qᵀ C⁺ q` of a family of charges `Q`. -/
def mazurBound (V β : ℝ) (H J : Matrix n n ℂ) (Q : κ → Matrix n n ℂ) : ℝ :=
  chargeVec V β H J Q ⬝ᵥ pinv (chargeGram V β H Q) *ᵥ chargeVec V β H J Q
/-- The Schur complement bound `V⁻¹ ⟨K⟩ - bᵀ M⁺ b`. -/
def schurBound (V : ℝ) (ρ H J K : Matrix n n ℂ) (O : κ → Matrix n n ℂ) : ℝ := V⁻¹ * (expect ρ K).re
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
/-- `O_k`: `i` times the commutator with `2 k - 1` factors `H`. `k : Fin m` stands for `k + 1`. -/
def krylovTest (H J : Matrix n n ℂ) (m : ℕ) (k : Fin m) : Matrix n n ℂ :=
  Complex.I • iterLie H J (2 * k + 1)
/-- The regular optical measure for probabilities `p` that do not increase with the energy: point
masses at `E j - E i ≠ 0`. It is `Re σ(|ω|) dω / π` for the regular part `σ` of the conductivity. -/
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
def fourierOp (q : Fin d → ℝ) (a : Torus L → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ r, Complex.exp (-Complex.I * ((∑ k, q k * ((r k).val : ℝ) : ℝ) : ℂ)) • a r
/-- The vector `b μ(q) = V⁻¹ ⟨i [J(q), O μ(-q)]⟩`. -/
def transverseVec (V : ℝ) (ρ : Matrix n n ℂ)
    (j : Torus L → Matrix n n ℂ) (o : κ → Torus L → Matrix n n ℂ) (q : Fin d → ℝ) (μ : κ) : ℂ :=
  (V : ℂ)⁻¹ * expect ρ (Complex.I • ⁅fourierOp q j, fourierOp (-q) (o μ)⁆)
/-- The matrix `M μ ν(q) = V⁻¹ ⟨[O μ(-q), [H, O ν(q)]]⟩`. -/
def transverseGram (V : ℝ) (ρ H : Matrix n n ℂ)
    (o : κ → Torus L → Matrix n n ℂ) (q : Fin d → ℝ) : Matrix κ κ ℂ :=
  of fun μ ν => (V : ℂ)⁻¹ * expect ρ ⁅fourierOp (-q) (o μ), ⁅H, fourierOp q (o ν)⁆⁆
/-- The connected static current correlator `Λ(q, 0) = ⟨δJ(q), δJ(q)⟩`. -/
def transverseKernel (V β : ℝ) (H : Matrix n n ℂ)
    (j : Torus L → Matrix n n ℂ) (q : Fin d → ℝ) : ℂ :=
  bkm V β H (centered β H (fourierOp q j)) (centered β H (fourierOp q j))
end Fourier
/-- A quantum system on a periodic lattice with `L a` sites in the direction `a`: Hamiltonian `H`,
diamagnetic operator `K`, local currents `j` and local test operators `o`, all Hermitian. -/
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
def ball (r : Torus S.L) (R : ℕ) : Set (Torus S.L) := {r' | ∀ a, |S.displacement r' r a| ≤ R}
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
/-- `0` and the temperatures `T > 0` with `T ≤ c limsup B(T')` for `T' → T` from below. -/
def admissible (c : ℝ) (B : ℝ → ℝ) : Set ℝ := {0} ∪ {T | 0 < T ∧ (T : EReal) ≤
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
/-- The annihilation operator of mode `i`, with the sign `(-1)^{n_j}` for every mode `j < i`. -/
def annihilate (i : ι) : Op ι := tensor fun j => if j < i then signZ else if j = i then lower else 1
/-- The creation operator of mode `i`. -/
def create (i : ι) : Op ι := (annihilate i)ᴴ
/-- The one-body operator `∑ A p q c_p† c_q`. -/
def quadratic (A : Matrix ι ι ℂ) : Op ι := ∑ p, ∑ q, A p q • (create p * annihilate q)
end Fermions
/-! ## Hopping models with a twist -/
section Hopping
variable {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ}
/-- `-t ∑ a, (exp (-i θ_a) T a + exp (i θ_a) (T a)†) + W` with `θ_x = θ` and `θ_a = 0` for `a ≠ x`.
Here `T a` moves one particle forward in the direction `a`, and `W` depends on the occupations. -/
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
/-- The forward hops `∑ b†_j b_i` along the bonds `(i, j)` of `B`. The matrix element that moves one
boson from `i` to `j` is `√(s i) √(s j + 1)`. -/
def bosonHop (N : ℕ) (B : Finset (Λ × Λ)) : Matrix (BosonSector Λ N) (BosonSector Λ N) ℂ :=
  of fun s' s => ∑ b ∈ B,
    if (s'.1 b.1 : ℕ) + 1 = s.1 b.1 ∧ (s'.1 b.2 : ℕ) = s.1 b.2 + 1 ∧
      ∀ k, k ≠ b.1 → k ≠ b.2 → s'.1 k = s.1 k
    then ((√(s.1 b.1 : ℕ) * √((s.1 b.2 : ℕ) + 1) : ℝ) : ℂ) else 0
/-- The directed bonds `(i, i + e_a)` of a periodic hypercubic lattice with the sites `Λ`. -/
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
/-- The twisted Fermi--Hubbard Hamiltonian for `N` fermions with hopping along the bonds `B a`. -/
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
/-- The dipole for bosons: `h_i` and `d_i` indicate `n₀ - 1` and `n₀ + 1` bosons at site `i`. -/
def bosonDipole {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (n₀ N : ℕ) (B : Finset (Λ × Λ)) :
    Matrix (BosonSector Λ N) (BosonSector Λ N) ℂ :=
  diagonal fun s => (dipole (fun i => if (s.1 i : ℕ) + 1 = n₀ then 1 else 0)
    (fun i => if (s.1 i : ℕ) = n₀ + 1 then 1 else 0) B : ℂ)
/-- `(2 / (V U)) ‖P₁ K Ψ‖²`, where `P₁` projects on one excitation, that is, `D s = 1`. -/
def leadingTerm {n : Type*} [Fintype n] (V U : ℝ) (K : Matrix n n ℂ) (D : n → ℝ) (Ψ : n → ℂ) : ℝ :=
  2 / (V * U) * ∑ s, if D s = 1 then ‖(K *ᵥ Ψ) s‖ ^ 2 else 0
/-- **The Mott cancellation** for Hamiltonians `H t U θ`, a test operator `O` and the number `D` of excitations. For `t
> 0` and `U > 0` with small `t / U` and a simple ground state, let `Ψ₀` be the normalized part of the ground state
without excitations. The ground state is within `O(t / U)` of `Ψ₀`. The kinetic term, `b` and `M` agree up to `O(t⁴ /
U³)` with the leading term, which is at least a multiple of `t² / U`. The bound `V⁻¹ ⟨K⟩ - b² / M` on the stiffness is
`O(t⁴ / U³)`. -/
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
/-- Real bands `ε n` and orthogonal projectors `P n(k)` that add up to one, all of class `C²`. -/
def IsBandDecomposition (ε : 𝔹 → (Fin d → ℝ) → ℝ) (P : 𝔹 → (Fin d → ℝ) → Matrix 𝕆 𝕆 ℂ) : Prop :=
  (∀ n, ContDiff ℝ 2 (ε n)) ∧ (∀ n α β, ContDiff ℝ 2 fun k => P n k α β) ∧
  (∀ n k, (P n k).IsHermitian) ∧ (∀ n k, P n k * P n k = P n k) ∧
  (∀ n m k, n ≠ m → P n k * P m k = 0) ∧ ∀ k, ∑ n, P n k = 1
/-- The Bloch Hamiltonian `h(k) = ∑ n, ε n(k) P n(k)`. -/
def bloch (ε : 𝔹 → (Fin d → ℝ) → ℝ) (P : 𝔹 → (Fin d → ℝ) → Matrix 𝕆 𝕆 ℂ) (k : Fin d → ℝ) :
    Matrix 𝕆 𝕆 ℂ := ∑ n, (ε n k : ℂ) • P n k
/-- The interband generator `i ∑ n, P n(k) ∂P n(k)` with the derivative in the direction `x`. -/
def berry (x : Fin d) (P : 𝔹 → (Fin d → ℝ) → Matrix 𝕆 𝕆 ℂ) (k : Fin d → ℝ) : Matrix 𝕆 𝕆 ℂ :=
  Complex.I • ∑ n, P n k * partialK x (P n) k
/-- The Hamiltonian `∑ k, c_k† h(k - θ e_x) c_k + W` for wavevectors `q i` and any interaction. -/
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
abbrev WaveFn (ι : Type) [Fintype ι] (d : ℕ) : Type := Lp ℂ 2 (volume : Measure (Positions ι d))
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
/-- The positions with the coordinate `p` moved by `s`. -/
def move (p : ι × Fin d) (s : ℝ) (r : Positions ι d) : Positions ι d :=
  r + Pi.single p (s : UnitAddCircle)
/-- The wave function `r ↦ u (r + s e_p)`. -/
def translate (p : ι × Fin d) (s : ℝ) : WaveFn ι d →ₗᵢ[ℂ] WaveFn ι d :=
  Lp.compMeasurePreservingₗᵢ ℂ (move p s) (measurePreserving_add_right volume _)
/-- `v` is the partial derivative of `u` in the coordinate `p`, as a limit in the mean square. -/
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
/-- Wave functions with the exchange sign `ε`, `1` for bosons and `Equiv.Perm.sign` for fermions. -/
def sector (ι : Type) [Fintype ι] (d : ℕ) (ε : Equiv.Perm ι →* ℤˣ) : Submodule ℂ (WaveFn ι d) where
  carrier := {u | ∀ σ, exchange σ u = ((ε σ : ℤ) : ℂ) • u}
  zero_mem' := by simp
  add_mem' := fun {u v} hu hv σ => by rw [map_add, hu σ, hv σ, smul_add]
  smul_mem' := fun c u hu σ => by rw [map_smul, hu σ, smul_comm]
/-! ## The Hamiltonian as a quadratic form -/
/-- A continuum system: side lengths `L`, mass `m`, direction `x` of the twist, exchange sign `ε`,
and the potential energy `W` of external forces and interactions. -/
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
def potential (u v : WaveFn ι d) : ℂ := ∫ r, (S.W r : ℂ) * (starRingEnd ℂ (u r) * v r)
/-- The form of the Hamiltonian `H(θ)`. -/
def energyForm (θ : ℝ) (u v : WaveFn ι d) : ℂ := S.kinetic θ u v + S.potential u v
/-- The form domain: the wave functions in `H¹` with the exchange sign of the particles. -/
def domain : Submodule ℂ (WaveFn ι d) := sobolev ι d ⊓ sector ι d S.ε
/-- Positive lengths and mass, and a real, measurable, symmetric potential with a relative form bound `a < 1`. -/
structure IsAdmissible : Prop where
  L_pos : ∀ a, 0 < S.L a
  m_pos : 0 < S.m
  measurable : Measurable S.W
  symmetric : ∀ (σ : Equiv.Perm ι) (r : Positions ι d), S.W (fun p => r (σ p.1, p.2)) = S.W r
  form_bound : ∃ a b : ℝ, 0 ≤ a ∧ a < 1 ∧ 0 ≤ b ∧ ∀ u ∈ S.domain,
    Integrable (fun r => S.W r * ‖u r‖ ^ 2) ∧
      |∫ r, S.W r * ‖u r‖ ^ 2| ≤ a * (S.kinetic 0 u u).re + b * ‖u‖ ^ 2
/-- An orthonormal basis of wave functions with the right exchange sign that lie in the form domain
and are eigenvectors of `H(θ)` with the eigenvalues `energy`, in the sense of forms. -/
structure FormEigenBasis (θ : ℝ) (κ : Type) where
  energy : κ → ℝ
  state : HilbertBasis κ ℂ (sector ι d S.ε)
  mem_domain : ∀ n, (state n : WaveFn ι d) ∈ S.domain
  eigen : ∀ n, ∀ v ∈ S.domain,
    S.energyForm θ (state n) v = (energy n : ℂ) * ⟪(state n : WaveFn ι d), v⟫_ℂ
/-! ## Thermal averages, stiffness and Drude weight -/
/-- The current operator `J = -(1/m) ∑ p_{j,x}`. -/
def currentOp (u : WaveFn ι d) : WaveFn ι d := (-(S.m : ℂ)⁻¹) • ∑ j : ι, S.momentum 0 (j, S.x) u
namespace FormEigenBasis
variable {S} {θ : ℝ} {κ : Type} (e : S.FormEigenBasis θ κ)
/-- The partition function `∑ exp (-β E n)`. -/
def partition (β : ℝ) : ℝ := ∑' n, Real.exp (-β * e.energy n)
/-- The free energy `-β⁻¹ ln Z`. -/
def freeEnergy (β : ℝ) : ℝ := -β⁻¹ * Real.log (e.partition β)
/-- The Boltzmann probabilities. -/
def prob (β : ℝ) (n : κ) : ℝ := Real.exp (-β * e.energy n) / e.partition β
/-- The probabilities at temperature zero: equal for all ground states, `0` for all others. -/
def groundProb (n : κ) : ℝ := open Classical in
  if ∀ k, e.energy n ≤ e.energy k then (Nat.card {k // ∀ l, e.energy k ≤ e.energy l} : ℝ)⁻¹ else 0
/-- The average of a function of the positions in the mixture with the probabilities `p`. -/
def mean (p : κ → ℝ) (g : Positions ι d → ℝ) : ℝ :=
  ∑' n, p n * ∫ r, g r * ‖(e.state n : WaveFn ι d) r‖ ^ 2
/-- The matrix elements `⟨n| J |k⟩` of the current. -/
def currentElem (n k : κ) : ℂ := ⟪(e.state n : WaveFn ι d), S.currentOp (e.state k)⟫_ℂ
/-- One term of the spectral weight of the current at nonzero frequency. -/
def regularTerm (p : κ → ℝ) (q : κ × κ) : ℝ := if e.energy q.1 = e.energy q.2 then 0 else
    (p q.1 - p q.2) / (e.energy q.2 - e.energy q.1) * ‖e.currentElem q.1 q.2‖ ^ 2
/-- The Kubo Drude weight `V⁻¹ (⟨K⟩ - ∑ (p n - p k) / (E k - E n) |J n k|²)` with `⟨K⟩ = N / m`. -/
def drude (p : κ → ℝ) : ℝ := S.volume⁻¹ * (Fintype.card ι / S.m - ∑' q, e.regularTerm p q)
end FormEigenBasis
/-- The stiffness as the upper curvature of the free energy. It is `V⁻¹ F''(0)` if this exists. -/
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
def multiply (Φ : Positions ι d → ℝ) (u : WaveFn ι d) : WaveFn ι d := open Classical in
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
/-- The one-body density. In equilibrium its total mass is the number of particles. -/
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
/-- Saslow's bound: the infimum of `N⁻¹ ∫ |∇φ + e_x|² ρ` over all smooth periodic functions `φ`. -/
def saslow (ρ : Measure (UnitAddTorus (Fin d))) : ℝ :=
  ⨅ φ : {φ : UnitAddTorus (Fin d) → ℝ // IsOneBody φ}, (Fintype.card ι : ℝ)⁻¹ *
    ∫ r, ∑ a, (S.gradOne φ.1 a r + if a = S.x then 1 else 0) ^ 2 ∂ρ
/-- Leggett's bound: the harmonic mean of the line density `ρ̄` over `N`, `0` if `∫ 1 / ρ̄ = ∞`. -/
def leggett (ρ : Measure (UnitAddTorus (Fin d))) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ((∫⁻ y, ((ρ.map fun r => r S.x).rnDeriv
    (MeasureTheory.volume : Measure UnitAddCircle) y)⁻¹)⁻¹).toReal
/-! ## Mixtures and symmetry -/
/-- Thermal equilibrium: the Gibbs state at `T > 0`, the mixture of all ground states at `T = 0`. -/
def FormEigenBasis.IsEquilibrium {S : Continuum ι d} {κ : Type} (e : S.FormEigenBasis 0 κ)
    (p : κ → ℝ) : Prop :=
  (∃ β, 0 < β ∧ p = e.prob β) ∨ p = e.groundProb
/-- The potential does not change if all particles move together in the direction `x`. -/
def IsTranslationInvariant : Prop := ∀ (s : ℝ) (r : Positions ι d),
    S.W (fun q => r q + if q.2 = S.x then (s : UnitAddCircle) else 0) = S.W r
end Continuum
end
section
open Matrix Filter Topology MeasureTheory
open scoped ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]
/-! ## Exact identities in finite volume -/
/-- **The superfluid stiffness as a sum over levels**, for a twist of class `C²`, `β > 0` and a volume `V > 0`. -/
theorem stiffness_eq {H : ℝ → Matrix n n ℂ} [Nonempty n] (hH : IsTwist H) (e : EigenBasis (H 0))
    {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) :
    stiffness V β H = V⁻¹ * ((expect (gibbs β (H 0)) (diamagnetic H)).re
      - (∑ i, ∑ j, if e.energy i = e.energy j then 0 else
          (e.prob β i - e.prob β j) / (e.energy j - e.energy i) * ‖e.elem (current H) i j‖ ^ 2)
      - β * (∑ i, ∑ j, if e.energy i = e.energy j then
          e.prob β i * ‖e.elem (current H) i j‖ ^ 2 else 0)
      + β * (expect (gibbs β (H 0)) (current H)).re ^ 2) := by sorry
/-- **The Drude weight is the stiffness plus the plateau** of the current correlations, for a twist of class `C²`. -/
theorem drude_eq_stiffness_add_plateau {H : ℝ → Matrix n n ℂ} [Nonempty n] (hH : IsTwist H)
    (e : EigenBasis (H 0)) {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) :
    e.drude V β (current H) (diamagnetic H) = stiffness V β H + e.plateau V β (current H)
    := by sorry
/-! ## Lemma 1: the static collapse -/
/-- **Lemma 1, the static collapse.** For Hermitian operators, the inner product with `i [H, O μ]`
is an equal-time expectation value: `b μ` for the current, with or without its mean value, and
`M μ ν` for `i [H, O ν]`. The matrix `M` is positive semidefinite, and `b` is in its range. -/
theorem lemma_1 [Nonempty n] {κ : Type*} [Fintype κ] [DecidableEq κ] {H J : Matrix n n ℂ}
    (hH : H.IsHermitian) (hJ : J.IsHermitian)
    {O : κ → Matrix n n ℂ} (hO : ∀ μ, (O μ).IsHermitian) {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) :
    (∀ μ, bkm V β H (Complex.I • ⁅H, O μ⁆) (J - expect (gibbs β H) J • 1) =
        bkm V β H (Complex.I • ⁅H, O μ⁆) J ∧
      bkm V β H (Complex.I • ⁅H, O μ⁆) J = (V : ℂ)⁻¹ * expect (gibbs β H) (Complex.I • ⁅J, O μ⁆) ∧
      (V : ℂ)⁻¹ * expect (gibbs β H) (Complex.I • ⁅J, O μ⁆) = staticVec V (gibbs β H) J O μ) ∧
    (∀ μ ν, bkm V β H (Complex.I • ⁅H, O μ⁆) (Complex.I • ⁅H, O ν⁆) =
        (V : ℂ)⁻¹ * expect (gibbs β H) ⁅O μ, ⁅H, O ν⁆⁆ ∧
      (V : ℂ)⁻¹ * expect (gibbs β H) ⁅O μ, ⁅H, O ν⁆⁆ =
        (2 * V : ℂ)⁻¹ * expect (gibbs β H) (⁅O μ, ⁅H, O ν⁆⁆ + ⁅O ν, ⁅H, O μ⁆⁆) ∧
      (V : ℂ)⁻¹ * expect (gibbs β H) ⁅O μ, ⁅H, O ν⁆⁆ = staticGram V (gibbs β H) H O μ ν) ∧
    (staticGram V (gibbs β H) H O).IsSymm ∧ (staticGram V (gibbs β H) H O).PosSemidef ∧
    staticVec V (gibbs β H) J O ∈ Set.range (staticGram V (gibbs β H) H O).mulVec := by sorry
/-- **Lemma 1 at temperature zero.** At fixed volume and for Hermitian test operators `b` and `M` converge to the
correlators of the mixture of all ground states. For these `M` is positive semidefinite and `b` lies in its range. -/
theorem lemma_1_zero [Nonempty n] {κ : Type*} [Fintype κ] [DecidableEq κ] {H J : Matrix n n ℂ}
    (e : EigenBasis H) {O : κ → Matrix n n ℂ}
    (hO : ∀ μ, (O μ).IsHermitian) {V : ℝ} (hV : 0 < V) :
    Tendsto (fun β => gibbs β H) atTop (𝓝 e.groundState) ∧
    Tendsto (fun β => staticVec V (gibbs β H) J O) atTop (𝓝 (staticVec V e.groundState J O)) ∧
    Tendsto (fun β => staticGram V (gibbs β H) H O) atTop (𝓝 (staticGram V e.groundState H O)) ∧
    (staticGram V e.groundState H O).PosSemidef ∧
    staticVec V e.groundState J O ∈ Set.range (staticGram V e.groundState H O).mulVec := by sorry
/-! ## Theorem 1: the static Schur complement bound -/
/-- **Theorem 1, the static Schur complement bound** for a twist of class `C²`, Hermitian test operators and `T > 0`:
`D_s ≤ D_Drude ≤ V⁻¹ ⟨K⟩ - bᵀ M⁺ b`, and the last term is the least of all trial bounds. -/
theorem theorem_1 [Nonempty n] {κ : Type*} [Fintype κ] [DecidableEq κ] {H : ℝ → Matrix n n ℂ}
    (hH : IsTwist H) (e : EigenBasis (H 0))
    {O : κ → Matrix n n ℂ} (hO : ∀ μ, (O μ).IsHermitian) {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) :
    stiffness V β H ≤ e.drude V β (current H) (diamagnetic H) ∧
    e.drude V β (current H) (diamagnetic H) ≤
      schurBound V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H) O ∧
    IsLeast (Set.range (trialBound V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H) O))
      (schurBound V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H) O) := by sorry
/-- **Theorem 1 at temperature zero.** For a twist of class `C²` both limits `β → ∞` exist, the one of the stiffness
possibly as `-∞`, and for Hermitian test operators the bound holds with the correlators of the ground-state mixture. -/
theorem theorem_1_zero [Nonempty n] {κ : Type*} [Fintype κ] [DecidableEq κ] {H : ℝ → Matrix n n ℂ}
    (hH : IsTwist H) (e : EigenBasis (H 0))
    {O : κ → Matrix n n ℂ} (hO : ∀ μ, (O μ).IsHermitian) {V : ℝ} (hV : 0 < V) :
    Tendsto (fun β => (stiffness V β H : EReal)) atTop (𝓝 (stiffnessZero V H)) ∧
    Tendsto (fun β => e.drude V β (current H) (diamagnetic H)) atTop
      (𝓝 (e.drudeZero V (current H) (diamagnetic H))) ∧
    stiffnessZero V H ≤ (e.drudeZero V (current H) (diamagnetic H) : EReal) ∧
    e.drudeZero V (current H) (diamagnetic H) ≤
      schurBound V e.groundState (H 0) (current H) (diamagnetic H) O ∧
    IsLeast (Set.range (trialBound V e.groundState (H 0) (current H) (diamagnetic H) O))
      (schurBound V e.groundState (H 0) (current H) (diamagnetic H) O) := by sorry
/-- **Theorem 1, monotonicity.** More Hermitian test operators give a bound at least as good. -/
theorem theorem_1_mono [Nonempty n] {κ : Type*} [Fintype κ] [DecidableEq κ] {κ' : Type*}
    [Fintype κ'] [DecidableEq κ'] {H J K : Matrix n n ℂ}
    (e : EigenBasis H) {O : κ → Matrix n n ℂ} {O' : κ' → Matrix n n ℂ}
    (hO' : ∀ μ, (O' μ).IsHermitian) (hsub : Set.range O ⊆ Set.range O') {V : ℝ} (hV : 0 < V) :
    (∀ β, 0 < β → schurBound V (gibbs β H) H J K O' ≤ schurBound V (gibbs β H) H J K O) ∧
    schurBound V e.groundState H J K O' ≤ schurBound V e.groundState H J K O := by sorry
/-! ## Theorem 2: duality in finite volume and the two-sided bracket -/
/-- **Theorem 2, item 1.** For a twist of class `C²` the least trial bound over all Hermitian test operators is the
Drude weight, at every temperature `T ≥ 0`. One Hermitian test operator attains it at all temperatures. -/
theorem theorem_2_saturation [Nonempty n] {H : ℝ → Matrix n n ℂ} (hH : IsTwist H)
    (e : EigenBasis (H 0)) {V : ℝ} (hV : 0 < V) :
    (e.optimalTest (current H)).IsHermitian ∧
    (∀ β, 0 < β →
      IsLeast (trialOne V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H) '' {O | O.IsHermitian})
        (e.drude V β (current H) (diamagnetic H)) ∧
      trialOne V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H) (e.optimalTest (current H)) =
        e.drude V β (current H) (diamagnetic H)) ∧
    IsLeast (trialOne V e.groundState (H 0) (current H) (diamagnetic H) '' {O | O.IsHermitian})
      (e.drudeZero V (current H) (diamagnetic H)) ∧
    trialOne V e.groundState (H 0) (current H) (diamagnetic H) (e.optimalTest (current H)) =
      e.drudeZero V (current H) (diamagnetic H) := by sorry
/-- **Theorem 2, item 1, simple ground state.** For a twist of class `C²` with a simple ground state at `θ = 0` the
stiffness and the Drude weight at temperature zero are `V⁻¹` times the curvature of its energy. -/
theorem theorem_2_simple_ground_state [Nonempty n] {H : ℝ → Matrix n n ℂ} (hH : IsTwist H)
    (e : EigenBasis (H 0)) {a : n} (ha : ∀ i, i ≠ a → e.energy a < e.energy i) {V : ℝ}
    (hV : 0 < V) :
    stiffnessZero V H = ((V⁻¹ * deriv (deriv fun θ => groundEnergy (H θ)) 0 : ℝ) : EReal) ∧
    e.drudeZero V (current H) (diamagnetic H) = V⁻¹ * deriv (deriv fun θ => groundEnergy (H θ)) 0
    := by sorry
/-- **Theorem 2, item 2, the two-sided bracket**, for a twist of class `C²`. For conserved Hermitian charges Mazur's
projection bounds the plateau from below, and for Hermitian test operators the Schur complement bounds the Drude weight
from above. For a nonnegative stiffness the plateau is at most the Drude weight. -/
theorem theorem_2_bracket {κ : Type*} [Fintype κ] [DecidableEq κ] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty n] {H : ℝ → Matrix n n ℂ} (hH : IsTwist H)
    (e : EigenBasis (H 0)) {Q : ι → Matrix n n ℂ} (hQ : ∀ a, (Q a).IsHermitian)
    (hc : ∀ a, ⁅H 0, Q a⁆ = 0) {O : κ → Matrix n n ℂ} (hO : ∀ μ, (O μ).IsHermitian) {V β : ℝ}
    (hV : 0 < V) (hβ : 0 < β) :
    mazurBound V β (H 0) (current H) Q ≤ e.plateau V β (current H) ∧
    e.drude V β (current H) (diamagnetic H) = stiffness V β H + e.plateau V β (current H) ∧
    e.drude V β (current H) (diamagnetic H) ≤
      schurBound V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H) O ∧
    (0 ≤ stiffness V β H → e.plateau V β (current H) ≤ e.drude V β (current H) (diamagnetic H))
    := by sorry
/-- **Theorem 2, item 2.** The stiffness of a `C²` twist is nonnegative at a local minimum of the free energy. -/
theorem stiffness_nonneg_of_isLocalMin [Nonempty n] {H : ℝ → Matrix n n ℂ} (hH : IsTwist H)
    {V β : ℝ} (hV : 0 < V) (hβ : 0 < β)
    (hmin : IsLocalMin (fun θ => freeEnergy β (H θ)) 0) : 0 ≤ stiffness V β H := by sorry
/-- **Theorem 2, item 2, closing the bracket**, for a twist of class `C²`. If the charges span all conserved Hermitian
operators, and the Hermitian test operators span all `i [H, X]` with Hermitian `X`, the two bounds equal the plateau
and the Drude weight. So for vanishing stiffness both sides of the bracket are equal. -/
theorem theorem_2_closing {κ : Type*} [Fintype κ] [DecidableEq κ] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty n] {H : ℝ → Matrix n n ℂ} (hH : IsTwist H)
    (e : EigenBasis (H 0)) {Q : ι → Matrix n n ℂ} (hQ : ∀ a, (Q a).IsHermitian)
    (hc : ∀ a, ⁅H 0, Q a⁆ = 0) {O : κ → Matrix n n ℂ} (hO : ∀ μ, (O μ).IsHermitian)
    (hspanQ : ∀ X : Matrix n n ℂ, X.IsHermitian → ⁅H 0, X⁆ = 0 → ∃ c : ι → ℝ, combination c Q = X)
    (hspanO : ∀ X : Matrix n n ℂ, X.IsHermitian →
      ∃ c : κ → ℝ, combination c O = Complex.I • ⁅H 0, X⁆)
    {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) :
    mazurBound V β (H 0) (current H) Q = e.plateau V β (current H) ∧
    schurBound V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H) O =
      e.drude V β (current H) (diamagnetic H) ∧
    (stiffness V β H = 0 → mazurBound V β (H 0) (current H) Q =
      schurBound V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H) O) := by sorry
/-! ## Theorem 3: transverse wavevectors and the thermodynamic limit -/
/-- **Theorem 3, item 1.** In finite volume, for Hermitian local test operators and every wavevector `q`, `M(q)` is
positive semidefinite, `b(q)` is in its range, and the Schur complement and all trial vectors give bounds. -/
theorem theorem_3_finite [Nonempty n] {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ} {L : Fin d → ℕ}
    [∀ a, NeZero (L a)] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (K : Matrix n n ℂ) {j : Torus L → Matrix n n ℂ}
    (hj : ∀ r, (j r).IsHermitian) {o : κ → Torus L → Matrix n n ℂ}
    (ho : ∀ μ r, (o μ r).IsHermitian) {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) (q : Fin d → ℝ)
    {b : κ → ℂ} (hb : b = transverseVec V (gibbs β H) j o q)
    {M : Matrix κ κ ℂ} (hM : M = transverseGram V (gibbs β H) H o q) :
    (transverseKernel V β H j q).im = 0 ∧ M.PosSemidef ∧ b ∈ Set.range M.mulVec ∧
    V⁻¹ * (expect (gibbs β H) K).re - (transverseKernel V β H j q).re ≤
      V⁻¹ * (expect (gibbs β H) K).re - (star b ⬝ᵥ pinv M *ᵥ b).re ∧
    ∀ c : κ → ℂ, V⁻¹ * (expect (gibbs β H) K).re - (star b ⬝ᵥ pinv M *ᵥ b).re ≤
      V⁻¹ * (expect (gibbs β H) K).re - 2 * (star c ⬝ᵥ b).re + (star c ⬝ᵥ M *ᵥ c).re := by sorry
/-- **Theorem 3, item 2.** For a sequence of finite periodic lattices and `β > 0` let the kinetic term converge, and
along allowed wavenumbers `q t m` that tend to `t` let `b(q)`, `M(q)` and `Λ(q)` converge, for all `t ≠ 0` in a set `P`
that accumulates at `0`, `b` and `M` also at `q = 0`. If `⟨K⟩ / V - Λ(q)` tends to `D` for `q → 0`, after the limit of
large volume, the bound holds with the limits at `0`. The summable bound expresses the locality. -/
theorem theorem_3_limit {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ} (y : Fin d)
    (S : ℕ → LatticeSystem d κ) {β : ℝ} (hβ : 0 < β)
    {g : (Fin d → ℤ) → ℝ} (hS : LatticeSystem.HasSummableBound S β g)
    {P : Set ℝ} (hP : (𝓝[P \ {0}] (0 : ℝ)).NeBot)
    {q : ℝ → ℕ → ℝ} (hq : ∀ t ∈ P, Tendsto (q t) atTop (𝓝 t)) (hq0 : ∀ m, q 0 m = 0)
    (hallowed : ∀ t ∈ P, ∀ᶠ m in atTop, ∃ z : ℤ, q t m * (S m).L y = 2 * Real.pi * z)
    {k : ℝ} {b : ℝ → κ → ℂ} {M : ℝ → Matrix κ κ ℂ} {Λ : ℝ → ℝ} {D : ℝ}
    (hk : Tendsto (fun m => (S m).volume⁻¹ * (expect (gibbs β (S m).H) (S m).K).re) atTop (𝓝 k))
    (hb : ∀ t ∈ insert 0 P, Tendsto (fun m => transverseVec (S m).volume (gibbs β (S m).H)
      (S m).j (S m).o (Pi.single y (q t m))) atTop (𝓝 (b t)))
    (hM : ∀ t ∈ insert 0 P, Tendsto (fun m => transverseGram (S m).volume (gibbs β (S m).H)
      (S m).H (S m).o (Pi.single y (q t m))) atTop (𝓝 (M t)))
    (hΛ : ∀ t ∈ P \ {0}, Tendsto (fun m => (transverseKernel (S m).volume β (S m).H (S m).j
      (Pi.single y (q t m))).re) atTop (𝓝 (Λ t)))
    (hD : Tendsto (fun t => k - Λ t) (𝓝[P \ {0}] 0) (𝓝 D)) :
    ∃ (b₀ : κ → ℝ) (M₀ : Matrix κ κ ℝ), (∀ μ, b 0 μ = b₀ μ) ∧ (∀ μ ν, M 0 μ ν = M₀ μ ν) ∧
      M₀.PosSemidef ∧ b₀ ∈ Set.range M₀.mulVec ∧ D ≤ k - b₀ ⬝ᵥ pinv M₀ *ᵥ b₀ := by sorry
open scoped Matrix.Norms.L2Operator in
/-- **Finite range gives the summable bound**, for `β > 0`. Observables of a region form an algebra `𝒜 X` that grows
with the region, and those of disjoint regions commute. For fermions take the even ones. Let `H = ∑ h(r)`. All `h(r)`,
`j(r)` and `o(r)` have norm at most `B` and belong to balls of radius `R`. -/
theorem theorem_3_finite_range {κ : Type} {d : ℕ} (S : ℕ → LatticeSystem d κ) {β : ℝ}
    (hβ : 0 < β) (R : ℕ) (B : ℝ)
    (𝒜 : ∀ m, Set (Torus (S m).L) → Subalgebra ℂ (Matrix (S m).n (S m).n ℂ))
    (hmono : ∀ m X Y, X ⊆ Y → 𝒜 m X ≤ 𝒜 m Y)
    (hcomm : ∀ m X Y, Disjoint X Y → ∀ A ∈ 𝒜 m X, ∀ A' ∈ 𝒜 m Y, Commute A A')
    (h : ∀ m, Torus (S m).L → Matrix (S m).n (S m).n ℂ) (hH : ∀ m, (S m).H = ∑ r, h m r)
    (hh : ∀ m r, h m r ∈ 𝒜 m ((S m).ball r R) ∧ ‖h m r‖ ≤ B)
    (hj : ∀ m r, (S m).j r ∈ 𝒜 m ((S m).ball r R) ∧ ‖(S m).j r‖ ≤ B)
    (ho : ∀ m μ r, (S m).o μ r ∈ 𝒜 m ((S m).ball r R) ∧ ‖(S m).o μ r‖ ≤ B) :
    ∃ g, LatticeSystem.HasSummableBound S β g := by sorry
end
section
namespace Continuum
open MeasureTheory Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {S : Continuum ι d}
/-! ## Theorem 4: particles in the continuum -/
/-- **Theorem 4, spectrum and trace.** For an admissible system and every twist there is a complete orthonormal system
of eigenvectors, and the partition function converges, is positive and is the same for all of them. -/
theorem theorem_4_spectrum (hS : S.IsAdmissible) (θ : ℝ) :
    (∃ κ : Type, Nonempty (S.FormEigenBasis θ κ)) ∧
    ∀ (κ : Type) (e : S.FormEigenBasis θ κ) (β : ℝ), 0 < β →
      (Summable fun n => Real.exp (-β * e.energy n)) ∧ 0 < e.partition β ∧
      ∀ (κ' : Type) (e' : S.FormEigenBasis θ κ'), e'.partition β = e.partition β := by sorry
/-- **Theorem 4, the correlators of a phase.** In an admissible system a phase commutes with the potential, and at every
`T ≥ 0` `b(Φ) = -(1 / (m V)) ⟨∑ ∂_{j,x} Φ⟩` and `M(Φ, Φ) = (1 / (m V)) ⟨∑ |∇_j Φ|²⟩`. -/
theorem theorem_4_correlators (hS : S.IsAdmissible) {κ : Type} (e : S.FormEigenBasis 0 κ)
    {p : κ → ℝ} (hp : e.IsEquilibrium p) {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) :
    (∀ u ∈ S.domain, ∀ v ∈ S.domain, S.potential (multiply Φ u) v = S.potential u (multiply Φ v)) ∧
    S.linPhase e p Φ = -(S.m * S.volume)⁻¹ * e.mean p (fun r => ∑ j : ι, S.gradPhase Φ (j, S.x) r) ∧
    S.formPhase e p Φ Φ = (S.m * S.volume)⁻¹ * e.mean p (fun r => ∑ q, S.gradPhase Φ q r ^ 2)
    := by sorry
/-- **Theorem 4, the phase bound.** For `N ≥ 1` bosons or fermions in an admissible system at positive temperature the
spectral weight of the current converges, and `f_s ≤ f_Drude ≤ N⁻¹ ⟨∑ |∇_j Φ + e_x|²⟩` for every phase `Φ`. Here `f_s =
(m V / N) D_s` with the upper curvature `D_s` of the free energy `F`. The bound holds for `D_s = V⁻¹ F''(0)` whenever
`F` is twice differentiable at zero. -/
theorem theorem_4 [Nonempty ι] (hS : S.IsAdmissible) {κ : ℝ → Type}
    (e : ∀ θ, S.FormEigenBasis θ (κ θ)) {β : ℝ} (hβ : 0 < β) :
    Summable ((e 0).regularTerm ((e 0).prob β)) ∧
    (S.fraction : EReal) * S.upperStiffness (fun θ => (e θ).freeEnergy β) ≤
      ((S.fraction * (e 0).drude ((e 0).prob β) : ℝ) : EReal) ∧
    (∀ (F' : ℝ → ℝ) (F₂ : ℝ),
      (∀ᶠ θ in 𝓝 (0 : ℝ), HasDerivAt (fun θ => (e θ).freeEnergy β) (F' θ) θ) →
      HasDerivAt F' F₂ 0 →
      S.fraction * (S.volume⁻¹ * F₂) ≤ S.fraction * (e 0).drude ((e 0).prob β)) ∧
    ∀ Φ : Positions ι d → ℝ, IsPhase Φ →
      S.fraction * (e 0).drude ((e 0).prob β) ≤ S.phaseBound (e 0) ((e 0).prob β) Φ := by sorry
/-- **Theorem 4 at temperature zero.** For `N ≥ 1`, an admissible system and `T → 0` the Drude weight and the phase
bounds converge to their values in the mixture of all ground states. The bounds hold for these and for `limsup f_s`. -/
theorem theorem_4_zero [Nonempty ι] (hS : S.IsAdmissible) {κ : ℝ → Type}
    (e : ∀ θ, S.FormEigenBasis θ (κ θ)) :
    Summable ((e 0).regularTerm (e 0).groundProb) ∧
    Tendsto (fun β => (e 0).drude ((e 0).prob β)) atTop (𝓝 ((e 0).drude (e 0).groundProb)) ∧
    limsup (fun β => (S.fraction : EReal) * S.upperStiffness fun θ => (e θ).freeEnergy β) atTop ≤
      ((S.fraction * (e 0).drude (e 0).groundProb : ℝ) : EReal) ∧
    ∀ Φ : Positions ι d → ℝ, IsPhase Φ →
      S.fraction * (e 0).drude (e 0).groundProb ≤ S.phaseBound (e 0) (e 0).groundProb Φ ∧
      Tendsto (fun β => S.phaseBound (e 0) ((e 0).prob β) Φ) atTop
        (𝓝 (S.phaseBound (e 0) (e 0).groundProb Φ)) := by sorry
/-- **Theorem 4, item 1.** For `N ≥ 1`, an admissible system and every `T ≥ 0` the infimum of the phase bound over all
one-body phases is Saslow's bound for the one-body density, and `f_Drude ≤ f_Saslow ≤ f_Leggett`. -/
theorem theorem_4_ceilings [Nonempty ι] (hS : S.IsAdmissible) {κ : Type}
    (e : S.FormEigenBasis 0 κ) {p : κ → ℝ} (hp : e.IsEquilibrium p) :
    IsGLB {f | ∃ φ : UnitAddTorus (Fin d) → ℝ, IsOneBody φ ∧
      f = S.phaseBound e p (oneBodyPhase φ)} (S.saslow (ι := ι) (S.density e p)) ∧
    S.fraction * e.drude p ≤ S.saslow (ι := ι) (S.density e p) ∧
    S.saslow (ι := ι) (S.density e p) ≤ S.leggett (ι := ι) (S.density e p) := by sorry
/-- **Theorem 4, item 2, the gain by one more phase** `Φ₂`, for example a two-body phase, over a finite-dimensional
space `𝒱` of phases. In thermal equilibrium of an admissible system with `N ≥ 1` an optimal `Φ₁` in `𝒱` and an
`M`-orthogonal projection `P` of `Φ₂` exist. The least phase bound decreases by `(m V / N) r² / s` with `r = b(Φ₂) -
M(Φ₂, Φ₁)`, `s = M(Φ₂ - P, Φ₂ - P)`, `0² / 0 = 0`. It is strict exactly if `r ≠ 0`, and then `s > 0`. -/
theorem theorem_4_two_body_gain [Nonempty ι] (hS : S.IsAdmissible) {κ : Type}
    (e : S.FormEigenBasis 0 κ) {p : κ → ℝ} (hp : e.IsEquilibrium p)
    (𝒱 : Submodule ℝ (Positions ι d → ℝ)) [FiniteDimensional ℝ 𝒱] (h𝒱 : ∀ Φ ∈ 𝒱, IsPhase Φ)
    {Φ₂ : Positions ι d → ℝ} (hΦ₂ : IsPhase Φ₂) :
    (∃ Φ₁ ∈ 𝒱, ∀ Ψ ∈ 𝒱, S.formPhase e p Φ₁ Ψ = S.linPhase e p Ψ) ∧
    (∃ P ∈ 𝒱, ∀ Ψ ∈ 𝒱, S.formPhase e p (Φ₂ - P) Ψ = 0) ∧
    ∀ Φ₁ ∈ 𝒱, (∀ Ψ ∈ 𝒱, S.formPhase e p Φ₁ Ψ = S.linPhase e p Ψ) →
    ∀ P ∈ 𝒱, (∀ Ψ ∈ 𝒱, S.formPhase e p (Φ₂ - P) Ψ = 0) →
      IsLeast (S.phaseBound e p '' 𝒱) (S.phaseBound e p Φ₁) ∧
      IsLeast (S.phaseBound e p '' (𝒱 ⊔ Submodule.span ℝ {Φ₂} : Submodule ℝ (Positions ι d → ℝ)))
        (S.phaseBound e p Φ₁ - S.fraction * ((S.linPhase e p Φ₂ - S.formPhase e p Φ₂ Φ₁) ^ 2 *
          (S.formPhase e p (Φ₂ - P) (Φ₂ - P))⁻¹)) ∧
      (S.linPhase e p Φ₂ - S.formPhase e p Φ₂ Φ₁ ≠ 0 → 0 < S.formPhase e p (Φ₂ - P) (Φ₂ - P)) ∧
      (0 < S.fraction * ((S.linPhase e p Φ₂ - S.formPhase e p Φ₂ Φ₁) ^ 2 *
          (S.formPhase e p (Φ₂ - P) (Φ₂ - P))⁻¹) ↔
        S.linPhase e p Φ₂ - S.formPhase e p Φ₂ Φ₁ ≠ 0) := by sorry
/-- **Theorem 4, item 2, translation invariance.** In thermal equilibrium of an admissible system with `N ≥ 1` whose
potential does not change when all particles move together along `x`, `b(Φ) = 0`, and no phase bound is below one. -/
theorem theorem_4_translation [Nonempty ι] (hS : S.IsAdmissible) (hinv : S.IsTranslationInvariant)
    {κ : Type} (e : S.FormEigenBasis 0 κ) {p : κ → ℝ} (hp : e.IsEquilibrium p)
    {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) :
    S.linPhase e p Φ = 0 ∧ 1 ≤ S.phaseBound e p Φ := by sorry
end Continuum
end
section
open Matrix
variable {Λ : Type*} [Fintype Λ]
/-! ## Theorem 5: the Mott cancellation -/
/-- **Theorem 5, item 1.** Functions `W` and `O` of the occupation numbers commute. So the operators
`i [J, O]` and `[O, [H, O']]` do not depend on the interactions and the disorder in `W`. -/
theorem theorem_5_commutation {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ}
    (T : Fin d → Matrix n n ℂ) (x : Fin d) (t : ℝ) (W o o' : n → ℝ) :
    ⁅diagonal fun s => (W s : ℂ), diagonal fun s => (o s : ℂ)⁆ = 0 ∧
    Complex.I • ⁅current (hopHam T x t W), diagonal fun s => (o s : ℂ)⁆ =
      Complex.I • ⁅current (hopHam T x t 0), diagonal fun s => (o s : ℂ)⁆ ∧
    ⁅diagonal fun s => (o s : ℂ), ⁅hopHam T x t W 0, diagonal fun s => (o' s : ℂ)⁆⁆ =
      ⁅diagonal fun s => (o s : ℂ), ⁅hopHam T x t 0 0, diagonal fun s => (o' s : ℂ)⁆⁆ := by sorry
/-- **Theorem 5, item 2, bosons** at integer filling `n₀ ≥ 1`, periodic lattice, even `L a`, `L x ≥ 3`. -/
theorem theorem_5_bosons_periodic [DecidableEq Λ] {d : ℕ} {L : Fin d → ℕ} [∀ a, NeZero (L a)]
    (hL : ∀ a, Even (L a))
    {x : Fin d} (hx : 3 ≤ L x) (φ : Λ ≃ Torus L) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    MottCancels (Fintype.card Λ : ℝ) (boseHubbard (n₀ * Fintype.card Λ) (periodicBonds φ) x)
      (bosonDipole n₀ (n₀ * Fintype.card Λ) (periodicBonds φ x))
      fun s => (∑ i, (((s.1 i : ℕ) : ℝ) - n₀) ^ 2) / 2 := by sorry
/-- **Theorem 5, item 2, bosons** at integer filling `n₀ ≥ 1`, open boundary conditions, `L x ≥ 2`. -/
theorem theorem_5_bosons_open [DecidableEq Λ] {d : ℕ} {L : Fin d → ℕ} (hL : ∀ a, 1 ≤ L a)
    {x : Fin d} (hx : 2 ≤ L x)
    (φ : Λ ≃ ∀ a, Fin (L a)) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    MottCancels (Fintype.card Λ : ℝ) (boseHubbard (n₀ * Fintype.card Λ) (openBonds φ) x)
      (bosonDipole n₀ (n₀ * Fintype.card Λ) (openBonds φ x))
      fun s => (∑ i, (((s.1 i : ℕ) : ℝ) - n₀) ^ 2) / 2 := by sorry
/-- **Theorem 5, item 2, fermions** at half filling, periodic lattice, even `L a`, `L x ≥ 3`. -/
theorem theorem_5_fermions_periodic [LinearOrder Λ] {d : ℕ} {L : Fin d → ℕ} [∀ a, NeZero (L a)]
    (hL : ∀ a, Even (L a))
    {x : Fin d} (hx : 3 ≤ L x) (φ : Λ ≃ Torus L) :
    MottCancels (Fintype.card Λ : ℝ) (fermiHubbard (Fintype.card Λ) (periodicBonds φ) x)
      (fermionDipole (Fintype.card Λ) (periodicBonds φ x)) fun s => ∑ i, doublon s.1 i := by sorry
/-- **Theorem 5, item 2, fermions** at half filling, open boundary conditions, `L x ≥ 2`. -/
theorem theorem_5_fermions_open [LinearOrder Λ] {d : ℕ} {L : Fin d → ℕ} (hL : ∀ a, 1 ≤ L a)
    {x : Fin d} (hx : 2 ≤ L x)
    (φ : Λ ≃ ∀ a, Fin (L a)) :
    MottCancels (Fintype.card Λ : ℝ) (fermiHubbard (Fintype.card Λ) (openBonds φ) x)
      (fermionDipole (Fintype.card Λ) (openBonds φ x)) fun s => ∑ i, doublon s.1 i := by sorry
/-! ## Proposition 1: kinetic ceiling and transition temperature -/
/-- **Proposition 1, item 1, the no-doublon kinetic ceiling.** On a periodic lattice with `L x ≥ 2` and for `t ≥ 0`, a
normalized state without doublons and with `δ V` holes on average has `V⁻¹ ⟨K⟩` at most `2 δ t`. -/
theorem proposition_1_no_doublon [LinearOrder Λ] {d : ℕ} {L : Fin d → ℕ} [∀ a, NeZero (L a)]
    {x : Fin d} (hx : 2 ≤ L x)
    (φ : Λ ≃ Torus L) {t : ℝ} (ht : 0 ≤ t) (W : Config (Λ ×ₗ Fin 2) → ℝ)
    {Ψ : Config (Λ ×ₗ Fin 2) → ℂ} (hΨ : ∑ s, ‖Ψ s‖ ^ 2 = 1)
    (hdoublon : ∀ s i, siteNumber s i = 2 → Ψ s = 0) {δ : ℝ}
    (hδ : ∑ s, ‖Ψ s‖ ^ 2 * ∑ i, holon s i = δ * Fintype.card Λ) :
    (Fintype.card Λ : ℝ)⁻¹ * (star Ψ ⬝ᵥ diamagnetic
      (hopHam (fun a => ∑ b ∈ periodicBonds φ a, hop b) x t W) *ᵥ Ψ).re ≤ 2 * δ * t := by sorry
end
section
open Matrix Filter Topology MeasureTheory
open scoped ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- **Proposition 1, item 1, the ceiling with one Hermitian operator** `V⁻¹ ⟨K⟩ - b² / M`, where `0² / 0 = 0`, for a
twist of class `C²` at every temperature `T ≥ 0`. If `M` vanishes, then so does `b`. -/
theorem proposition_1_single [Nonempty n]
    {H : ℝ → Matrix n n ℂ} (hH : IsTwist H) (e : EigenBasis (H 0)) {O : Matrix n n ℂ}
    (hO : O.IsHermitian) {V : ℝ} (hV : 0 < V) :
    (∀ β, 0 < β → stiffness V β H ≤ e.drude V β (current H) (diamagnetic H) ∧
      e.drude V β (current H) (diamagnetic H) ≤
        boundOne V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H) O ∧
      (staticForm V (gibbs β (H 0)) (H 0) O O = 0 →
        staticLin V (gibbs β (H 0)) (current H) O = 0)) ∧
    (staticForm V e.groundState (H 0) O O = 0 → staticLin V e.groundState (current H) O = 0) ∧
    stiffnessZero V H ≤ (e.drudeZero V (current H) (diamagnetic H) : EReal) ∧
    e.drudeZero V (current H) (diamagnetic H) ≤
      boundOne V e.groundState (H 0) (current H) (diamagnetic H) O := by sorry
/-- **Proposition 1, item 2.** Let `c > 0`, and let `B` be bounded above and at least the stiffness
`D`. If `T₀ > 0` obeys the jump relation `T₀ = c D(T₀⁻)`, then `T₀ ≤ c limsup B(T')` for `T' → T₀`
from below, and `T₀` is at most the finite supremum of the admissible temperatures. If `B` is
continuous, `T > c B(T)` for `T > T₁ ≥ 0`, then `T₀ ≤ T₁`, the supremum if `T₁ = c B(T₁)`. -/
theorem proposition_1_transition {D B : ℝ → ℝ} {c T₀ b : ℝ} (hc : 0 < c) (hT₀ : 0 < T₀)
    (hDB : ∀ T, 0 < T → D T ≤ B T) (hB : ∀ T, 0 < T → B T ≤ b) {D₀ : ℝ}
    (hD₀ : Tendsto D (𝓝[<] T₀) (𝓝 D₀)) (hjump : T₀ = c * D₀) :
    (T₀ : EReal) ≤ (c : EReal) * limsup (fun T' => (B T' : EReal)) (𝓝[<] T₀) ∧
    BddAbove (admissible c B) ∧ T₀ ≤ sSup (admissible c B) ∧
    ∀ T₁ : ℝ, 0 ≤ T₁ → ContinuousOn B (Set.Ioi 0) → (∀ T, T₁ < T → c * B T < T) →
      T₀ ≤ T₁ ∧ (T₁ = c * B T₁ → sSup (admissible c B) = T₁) := by sorry
/-! ## Theorem 6: the hierarchy of optical moments -/
/-- **Theorem 6, the moments.** For the Hermitian Krylov operators `b` is `-(μ₂, μ₄, …)`, and `M` is
the Hankel matrix of the even moments of the regular optical measure `ρ`. They are equal-time
correlators and twice the integrals over `ω > 0`. The total mass is the regular spectral weight. -/
theorem theorem_6_moments [Nonempty n] {H J : Matrix n n ℂ} (e : EigenBasis H) (hJ : J.IsHermitian)
    {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) {ρ : Measure ℝ} (hρ : ρ = e.opticalMeasure V (e.prob β) J)
    (m : ℕ) : evenMoment ρ 0 = e.regularWeight V (e.prob β) J ∧
    (∀ k, evenMoment ρ k = 2 * ∫ ω in Set.Ioi 0, ω ^ (2 * k) ∂ρ) ∧
    (∀ k, evenMoment ρ (k + 1) = V⁻¹ * (expect (gibbs β H) ⁅J, iterLie H J (2 * k + 1)⁆).re ∧
      0 ≤ evenMoment ρ (k + 1)) ∧
    (∀ k, (krylovTest H J m k).IsHermitian) ∧
    (∀ k, staticVec V (gibbs β H) J (krylovTest H J m) k = -momentVec ρ m k) ∧
    staticGram V (gibbs β H) H (krylovTest H J m) = hankel ρ m ∧ (hankel ρ m).PosSemidef := by sorry
/-- **Theorem 6, the bound** with `m ≥ 1` Krylov operators for a `C²` twist, and one with `μ₂`, `μ₄`, `0² / 0 = 0`. -/
theorem theorem_6_bound [Nonempty n] {H : ℝ → Matrix n n ℂ} (hH : IsTwist H) (e : EigenBasis (H 0))
    {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) {ρ : Measure ℝ}
    (hρ : ρ = e.opticalMeasure V (e.prob β) (current H)) {m : ℕ} (hm : 0 < m) :
    stiffness V β H ≤ e.drude V β (current H) (diamagnetic H) ∧
    e.drude V β (current H) (diamagnetic H) ≤
      V⁻¹ * (expect (gibbs β (H 0)) (diamagnetic H)).re - hankelBound ρ m ∧
    V⁻¹ * (expect (gibbs β (H 0)) (diamagnetic H)).re - hankelBound ρ m ≤
      V⁻¹ * (expect (gibbs β (H 0)) (diamagnetic H)).re - evenMoment ρ 1 ^ 2 * (evenMoment ρ 2)⁻¹
    := by sorry
/-- **Theorem 6, item 1.** The bounds do not increase with the number `m` of Krylov operators, and
reach the Drude weight if `m` is at least the number of distinct nonzero transition frequencies. -/
theorem theorem_6_saturation [Nonempty n] {H J : Matrix n n ℂ} (e : EigenBasis H)
    (hJ : J.IsHermitian) (K : Matrix n n ℂ) {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) {ρ : Measure ℝ}
    (hρ : ρ = e.opticalMeasure V (e.prob β) J) :
    Antitone (fun m => V⁻¹ * (expect (gibbs β H) K).re - hankelBound ρ m) ∧
    ∀ m, ((Finset.univ.filter fun x : n × n => e.energy x.1 ≠ e.energy x.2).image
        fun x => |e.energy x.1 - e.energy x.2|).card ≤ m →
      V⁻¹ * (expect (gibbs β H) K).re - hankelBound ρ m = e.drude V β J K := by sorry
/-- **Theorem 6 at temperature zero.** The same for a `C²` twist and the mixture of all ground states: static
correlators as moments, the bounds (the one with `μ₂` and `μ₄` is compared for `m ≥ 1`), their monotonicity, and the
Drude weight after finitely many steps. -/
theorem theorem_6_zero [Nonempty n] {H : ℝ → Matrix n n ℂ} (hH : IsTwist H) (e : EigenBasis (H 0))
    {V : ℝ} (hV : 0 < V) {ρ : Measure ℝ} (hρ : ρ = e.opticalMeasure V e.groundProb (current H))
    {κ₀ : ℝ} (hκ : κ₀ = V⁻¹ * (expect e.groundState (diamagnetic H)).re) :
    (∀ k, evenMoment ρ (k + 1) =
      V⁻¹ * (expect e.groundState ⁅current H, iterLie (H 0) (current H) (2 * k + 1)⁆).re) ∧
    (∀ m k, staticVec V e.groundState (current H) (krylovTest (H 0) (current H) m) k =
      -momentVec ρ m k) ∧
    (∀ m, staticGram V e.groundState (H 0) (krylovTest (H 0) (current H) m) = hankel ρ m) ∧
    stiffnessZero V H ≤ (e.drudeZero V (current H) (diamagnetic H) : EReal) ∧
    (∀ m, e.drudeZero V (current H) (diamagnetic H) ≤ κ₀ - hankelBound ρ m) ∧
    (∀ m, 0 < m → κ₀ - hankelBound ρ m ≤ κ₀ - evenMoment ρ 1 ^ 2 * (evenMoment ρ 2)⁻¹) ∧
    Antitone (fun m => κ₀ - hankelBound ρ m) ∧
    ∀ m, ((Finset.univ.filter fun x : n × n => e.energy x.1 ≠ e.energy x.2).image
        fun x => |e.energy x.1 - e.energy x.2|).card ≤ m →
      κ₀ - hankelBound ρ m = e.drudeZero V (current H) (diamagnetic H) := by sorry
/-- **Theorem 6, item 2.** Let `ρ` be a finite symmetric measure without mass at zero, with finite even moments `μ₂ₖ ≤ C
(2k)! ω₀^(2k)`, `ω₀ > 0`. If `ρ ≠ 0`, Carleman's condition holds. The bounds tend to `κ₀ - μ₀`. -/
theorem theorem_6_limit (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hsymm : ρ.map (fun ω => -ω) = ρ)
    (hzero : ρ {0} = 0) {C ω₀ : ℝ} (hω : 0 < ω₀)
    (hint : ∀ k : ℕ, Integrable (fun ω : ℝ => ω ^ (2 * k)) ρ)
    (hgrow : ∀ k : ℕ, evenMoment ρ k ≤ C * (2 * k).factorial * ω₀ ^ (2 * k)) (κ₀ : ℝ) :
    (ρ ≠ 0 → ¬ Summable fun k : ℕ => evenMoment ρ (k + 1) ^ (-(1 / (2 * (k + 1 : ℝ))))) ∧
    Antitone (fun m => κ₀ - hankelBound ρ m) ∧
    Tendsto (fun m => κ₀ - hankelBound ρ m) atTop (𝓝 (κ₀ - evenMoment ρ 0)) := by sorry
end
section
open Matrix
variable {𝕂 𝕆 𝔹 : Type*} [Fintype 𝕂] [LinearOrder 𝕂] [Fintype 𝕆] [LinearOrder 𝕆] [Fintype 𝔹]
  {d : ℕ} {ε : 𝔹 → (Fin d → ℝ) → ℝ} {P : 𝔹 → (Fin d → ℝ) → Matrix 𝕆 𝕆 ℂ}
/-! ## Theorem 7: bands -/
/-- **Theorem 7, the bound with interactions.** For bands and projectors of class `C²` and any Hermitian interaction `W`
the interband generator `B` is a Hermitian test operator. With any further ones it bounds the Drude weight at every `T ≥
0`, and the bound is at least as good as the trial value of `B` alone. -/
theorem theorem_7_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hdec : IsBandDecomposition ε P) (x : Fin d) (q : 𝕂 → Fin d → ℝ) {W : Op (𝕂 ×ₗ 𝕆)}
    (hW : W.IsHermitian) {H : ℝ → Op (𝕂 ×ₗ 𝕆)} (hH : H = bandHam x q ε P W) (e : EigenBasis (H 0))
    {B : Op (𝕂 ×ₗ 𝕆)} (hB : B = bandOp fun i => berry x P (q i)) {O : κ → Op (𝕂 ×ₗ 𝕆)}
    (hO : ∀ μ, (O μ).IsHermitian) {V : ℝ} (hV : 0 < V) :
    B.IsHermitian ∧
    (∀ β, 0 < β → stiffness V β H ≤ e.drude V β (current H) (diamagnetic H) ∧
      e.drude V β (current H) (diamagnetic H) ≤ schurBound V (gibbs β (H 0)) (H 0) (current H)
        (diamagnetic H) (fun μ : Option κ => μ.elim B O) ∧
      schurBound V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H)
          (fun μ : Option κ => μ.elim B O) ≤
        trialOne V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H) B) ∧
    stiffnessZero V H ≤ (e.drudeZero V (current H) (diamagnetic H) : EReal) ∧
    e.drudeZero V (current H) (diamagnetic H) ≤ schurBound V e.groundState (H 0) (current H)
      (diamagnetic H) (fun μ : Option κ => μ.elim B O) ∧
    schurBound V e.groundState (H 0) (current H) (diamagnetic H) (fun μ : Option κ => μ.elim B O) ≤
      trialOne V e.groundState (H 0) (current H) (diamagnetic H) B := by sorry
/-- **Theorem 7, the exact intraband identity**, for bands and projectors of class `C²`. Without interaction the trial
value of the interband generator is `V⁻¹` times the sum of the band curvatures times the occupations, in every state
that commutes with the Hamiltonian, such as Gibbs states and the ground-state mixture. The occupation of band `n` is
`c_k† P n(k) c_k`. For flat bands the Drude weight is at most zero. -/
theorem theorem_7_intraband (hdec : IsBandDecomposition ε P) (x : Fin d) (q : 𝕂 → Fin d → ℝ)
    {H : ℝ → Op (𝕂 ×ₗ 𝕆)} (hH : H = bandHam x q ε P 0) (e : EigenBasis (H 0)) {V : ℝ} (hV : 0 < V) :
    (∀ ρ, Commute ρ (H 0) →
      trialOne V ρ (H 0) (current H) (diamagnetic H) (bandOp fun i => berry x P (q i)) =
        V⁻¹ * ∑ i, ∑ n, deriv (deriv fun s : ℝ => ε n (q i + Pi.single x s)) 0 *
          (expect ρ (bandOp (Pi.single i (P n (q i))))).re) ∧
    Commute e.groundState (H 0) ∧ (∀ β, Commute (gibbs β (H 0)) (H 0)) ∧
    ((∀ i n, deriv (deriv fun s : ℝ => ε n (q i + Pi.single x s)) 0 = 0) →
      (∀ β, 0 < β → e.drude V β (current H) (diamagnetic H) ≤ 0) ∧
      e.drudeZero V (current H) (diamagnetic H) ≤ 0) := by sorry
end
end MazurDual
