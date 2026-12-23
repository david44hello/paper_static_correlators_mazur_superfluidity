/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Theorem2

/-!
# The inner product of Bogoliubov, Kubo and Mori for operators that are not Hermitian

The inner product is a positive semidefinite sesquilinear form. The static collapse holds for
`i [H, A]` with an arbitrary matrix `A`; the adjoint of `A` then appears in the commutator.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace MazurDual

variable {n : Type*} [Fintype n] [DecidableEq n] {κ : Type*} [Fintype κ]

/-! ## Minimum of a complex quadratic form -/

/-- The quadratic form of a complex vector is never below its value at `M⁺ b`. -/
theorem pinv_form_min_complex [DecidableEq κ] {M : Matrix κ κ ℂ} (hM : M.PosSemidef) {b : κ → ℂ}
    (hb : M *ᵥ pinv M *ᵥ b = b) (c : κ → ℂ) :
    -(star b ⬝ᵥ pinv M *ᵥ b).re ≤ -(2 * (star c ⬝ᵥ b).re) + (star c ⬝ᵥ M *ᵥ c).re := by
  have h := (Complex.le_def.1 (hM.dotProduct_mulVec_nonneg (c - pinv M *ᵥ b))).1
  have h1 : star (pinv M *ᵥ b) ⬝ᵥ b = star b ⬝ᵥ pinv M *ᵥ b := by
    rw [star_mulVec, (pinv_isHermitian M).eq, ← dotProduct_mulVec]
  rw [← h1]
  obtain ⟨x, hx⟩ : ∃ x, x = pinv M *ᵥ b := ⟨_, rfl⟩
  rw [← hx] at hb h ⊢
  have h2 : star x ⬝ᵥ M *ᵥ c = star (star c ⬝ᵥ b) := by
    rw [dotProduct_mulVec, ← hM.isHermitian.eq, ← star_mulVec, hb, star_dotProduct]
  rw [mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hb, h2] at h
  simp only [Complex.sub_re, Complex.zero_re, RCLike.star_def, Complex.conj_re] at h
  linarith

namespace EigenBasis

variable {H : Matrix n n ℂ} (e : EigenBasis H)

/-! ## The sesquilinear form -/

theorem kernel_nonneg {β : ℝ} (hβ : 0 < β) (i j : n) : 0 ≤ e.kernel β i j := by
  by_cases h : e.energy i = e.energy j
  · simp only [kernel, h, ↓reduceIte]
    exact mul_nonneg hβ.le (e.prob_pos β i).le
  · simp only [kernel, h, ↓reduceIte]
    have h1 : e.energy j - e.energy i ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    rw [← mul_div_mul_right _ _ h1]
    exact div_nonneg ((e.passive_prob hβ).weight_nonneg i j) (mul_self_nonneg _)

include e in
theorem bkm_star (V β : ℝ) (A B : Matrix n n ℂ) : star (bkm V β H A B) = bkm V β H B A := by
  simp only [e.bkm_eq, star_mul', star_sum, RCLike.star_def, map_inv₀, Complex.conj_ofReal,
    Complex.conj_conj]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

include e in
theorem bkm_sub_right (V β : ℝ) (A B C : Matrix n n ℂ) :
    bkm V β H A (B - C) = bkm V β H A B - bkm V β H A C := by
  simp only [e.bkm_eq, elem_sub, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

include e in
theorem bkm_sum_smul_right (V β : ℝ) (A : Matrix n n ℂ) (c : κ → ℂ) (Y : κ → Matrix n n ℂ) :
    bkm V β H A (∑ μ, c μ • Y μ) = ∑ μ, c μ * bkm V β H A (Y μ) := by
  simp only [e.bkm_eq, elem_sum, elem_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset κ))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset κ))]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun μ _ => ?_
  ring

include e in
/-- The form is real and nonnegative on the diagonal. -/
theorem bkm_self {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) (A : Matrix n n ℂ) :
    0 ≤ bkm V β H A A := by
  rw [e.bkm_eq]
  refine mul_nonneg ?_ (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg ?_ (star_mul_self_nonneg _))
  · rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.2 (inv_nonneg.2 hV.le)
  · exact Complex.zero_le_real.2 (e.kernel_nonneg hβ i j)

include e in
theorem bkm_sub_left (V β : ℝ) (A B C : Matrix n n ℂ) :
    bkm V β H (A - B) C = bkm V β H A C - bkm V β H B C := by
  rw [← e.bkm_star, e.bkm_sub_right, star_sub, e.bkm_star, e.bkm_star]

include e in
theorem bkm_sum_smul_left (V β : ℝ) (c : κ → ℂ) (Y : κ → Matrix n n ℂ) (B : Matrix n n ℂ) :
    bkm V β H (∑ μ, c μ • Y μ) B = star c ⬝ᵥ fun μ => bkm V β H (Y μ) B := by
  rw [← e.bkm_star, e.bkm_sum_smul_right, star_sum, dotProduct]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [star_mul', e.bkm_star, Pi.star_apply]

include e in
/-- The quadratic form of a linear combination. -/
theorem bkm_combination (V β : ℝ) (c : κ → ℂ) (Y : κ → Matrix n n ℂ) :
    bkm V β H (∑ μ, c μ • Y μ) (∑ μ, c μ • Y μ) =
      star c ⬝ᵥ (of fun μ ν => bkm V β H (Y μ) (Y ν)) *ᵥ c := by
  rw [e.bkm_sum_smul_left]
  congr 1
  funext μ
  rw [e.bkm_sum_smul_right, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun ν _ => mul_comm _ _

include e in
/-- The square of the distance from a linear combination. -/
theorem bkm_sub_combination (V β : ℝ) (X : Matrix n n ℂ) (c : κ → ℂ) (Y : κ → Matrix n n ℂ) :
    (bkm V β H (X - ∑ μ, c μ • Y μ) (X - ∑ μ, c μ • Y μ)).re =
      (bkm V β H X X).re - 2 * (star c ⬝ᵥ fun μ => bkm V β H (Y μ) X).re +
        (star c ⬝ᵥ (of fun μ ν => bkm V β H (Y μ) (Y ν)) *ᵥ c).re := by
  have h : (bkm V β H X (∑ μ, c μ • Y μ)).re = (bkm V β H (∑ μ, c μ • Y μ) X).re := by
    rw [← e.bkm_star, RCLike.star_def, Complex.conj_re]
  rw [e.bkm_sub_right, e.bkm_sub_left, e.bkm_sub_left, e.bkm_combination, Complex.sub_re,
    Complex.sub_re, Complex.sub_re, h, e.bkm_sum_smul_left]
  ring

include e in
/-- The matrix of inner products is positive semidefinite. -/
theorem bkm_posSemidef {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) (Y : κ → Matrix n n ℂ) :
    (of fun μ ν => bkm V β H (Y μ) (Y ν)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c => ?_
  · ext μ ν
    exact e.bkm_star V β (Y ν) (Y μ)
  · rw [← e.bkm_combination]
    exact e.bkm_self hV hβ _

include e in
/-- **The Schur complement bound** for the inner products of an operator `X` with a family `Y`. -/
theorem bkm_schur [DecidableEq κ] {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) (X : Matrix n n ℂ)
    (Y : κ → Matrix n n ℂ) (a : ℝ) :
    (bkm V β H X X).im = 0 ∧ (of fun μ ν => bkm V β H (Y μ) (Y ν)).PosSemidef ∧
    (fun μ => bkm V β H (Y μ) X) ∈ Set.range (of fun μ ν => bkm V β H (Y μ) (Y ν)).mulVec ∧
    a - (bkm V β H X X).re ≤ a - (star (fun μ => bkm V β H (Y μ) X) ⬝ᵥ
      pinv (of fun μ ν => bkm V β H (Y μ) (Y ν)) *ᵥ fun μ => bkm V β H (Y μ) X).re ∧
    ∀ c : κ → ℂ, a - (star (fun μ => bkm V β H (Y μ) X) ⬝ᵥ
      pinv (of fun μ ν => bkm V β H (Y μ) (Y ν)) *ᵥ fun μ => bkm V β H (Y μ) X).re ≤
      a - 2 * (star c ⬝ᵥ fun μ => bkm V β H (Y μ) X).re +
        (star c ⬝ᵥ (of fun μ ν => bkm V β H (Y μ) (Y ν)) *ᵥ c).re := by
  have hM := e.bkm_posSemidef hV hβ Y
  have h1 := Complex.le_def.1 (e.bkm_self hV hβ X)
  have h2 := pinv_form_le hM.isHermitian (b := fun μ => bkm V β H (Y μ) X)
    (a := (bkm V β H X X).re) fun c => by
      have h3 := (Complex.le_def.1 (e.bkm_self hV hβ (X - ∑ μ, c μ • Y μ))).1
      rw [e.bkm_sub_combination] at h3
      exact h3
  refine ⟨h1.2.symm, hM, ⟨_, h2.1⟩, sub_le_sub_left h2.2 _, fun c => ?_⟩
  have h3 := pinv_form_min_complex hM h2.1 c
  linarith

include e in
/-- **The static collapse** for an arbitrary matrix `A`. -/
theorem bkm_lie_left (V β : ℝ) (A B : Matrix n n ℂ) :
    bkm V β H (Complex.I • ⁅H, A⁆) B =
      (V : ℂ)⁻¹ * expect (gibbs β H) (Complex.I • ⁅B, Aᴴ⁆) := by
  rw [e.bkm_eq, expect_smul, e.expect_lie (e.elem_gibbs β)]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : (e.kernel β j i : ℂ) * ((e.energy i : ℂ) - e.energy j) =
      ((e.prob β j - e.prob β i : ℝ) : ℂ) := by
    rw [← e.kernel_mul]; push_cast; rfl
  rw [elem_smul, Matrix.smul_apply, elem_lie_self, smul_eq_mul, star_mul', star_mul',
    elem_conjTranspose, conjTranspose_apply, RCLike.star_def, Complex.conj_I, map_sub,
    Complex.conj_ofReal, Complex.conj_ofReal]
  calc _ = -Complex.I * ((e.kernel β j i : ℂ) * ((e.energy i : ℂ) - e.energy j)) *
        (e.elem B i j * (starRingEnd ℂ) (e.elem A i j)) := by ring
    _ = _ := by rw [h2]; push_cast; ring

end EigenBasis

end MazurDual
