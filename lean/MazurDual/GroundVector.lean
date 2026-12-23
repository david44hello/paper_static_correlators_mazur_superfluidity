/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Mott

/-!
# The eigenvector of a simple lowest level
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace

namespace MazurDual

namespace EigenBasis

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (e : EigenBasis H)

theorem norm_vec (a : n) : ∑ s, ‖e.vec s a‖ ^ 2 = 1 := by
  have h := congrFun (congrFun e.star_mul_vec a) a
  rw [mul_apply, one_apply_eq] at h
  have h1 : ((∑ s, ‖e.vec s a‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
  exact_mod_cast h1

theorem mulVec_vec (a : n) : (H *ᵥ fun s => e.vec s a) = (e.energy a : ℂ) • fun s => e.vec s a := by
  funext s
  have h := congrFun (congrFun e.mul_vec s) a
  rw [mul_diagonal, mul_apply] at h
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  exact h

variable {a : n}

theorem groundProb_simple (ha : ∀ i, i ≠ a → e.energy a < e.energy i) (i : n) :
    e.groundProb i = if i = a then 1 else 0 := by
  have hmin : ∀ i, (∀ j, e.energy i ≤ e.energy j) ↔ i = a := by
    intro i
    constructor
    · intro h
      by_contra hi
      exact absurd (h a) (not_le.2 (ha i hi))
    · rintro rfl j
      by_cases hj : j = i
      · rw [hj]
      · exact (ha j hj).le
  simp only [groundProb, hmin]
  simp [Finset.filter_eq']

/-- The mean value in a simple ground state. -/
theorem expect_simple (ha : ∀ i, i ≠ a → e.energy a < e.energy i) (A : Matrix n n ℂ) :
    expect e.groundState A = star (fun s => e.vec s a) ⬝ᵥ A *ᵥ fun s => e.vec s a := by
  rw [e.expect_eq e.elem_groundState, Finset.sum_eq_single a]
  · rw [e.groundProb_simple ha, ite_eq_left rfl, Complex.ofReal_one, one_mul, elem,
      Matrix.mul_assoc,
      mul_apply]
    rfl
  · intro i _ hi
    rw [e.groundProb_simple ha, ite_eq_right hi, Complex.ofReal_zero, zero_mul]
  · simp

/-- The lowest eigenvalue bounds every mean value from below. -/
theorem energy_le (ha : ∀ i, i ≠ a → e.energy a < e.energy i) (φ : n → ℂ) :
    e.energy a * ∑ s, ‖φ s‖ ^ 2 ≤ (star φ ⬝ᵥ H *ᵥ φ).re := by
  have h1 : (star φ ⬝ᵥ H *ᵥ φ).re =
      ∑ i, e.energy i * ‖euclid e.vecᴴ (WithLp.toLp 2 φ) i‖ ^ 2 := by
    conv_lhs => rw [e.eq_conj]
    rw [star_dotProduct_euclid, ← re_inner_diagonal, ← conjTranspose_conjTranspose e.vec,
      ← inner_euclid, conjTranspose_conjTranspose]
    rw [euclid, map_mul, map_mul]
    rfl
  have h2 : ∑ s, ‖φ s‖ ^ 2 = ∑ i, ‖euclid e.vecᴴ (WithLp.toLp 2 φ) i‖ ^ 2 := by
    have h3 : euclid e.vec (euclid e.vecᴴ (WithLp.toLp 2 φ)) = WithLp.toLp 2 φ := by
      have : euclid e.vec (euclid e.vecᴴ (WithLp.toLp 2 φ)) =
          euclid (e.vec * e.vecᴴ) (WithLp.toLp 2 φ) := by
        rw [euclid, euclid, euclid, map_mul]
        rfl
      rw [this, e.vec_mul_star, euclid, map_one]
      rfl
    rw [← EuclideanSpace.norm_sq_eq (euclid e.vecᴴ (WithLp.toLp 2 φ)),
      ← re_inner_self (euclid e.vecᴴ (WithLp.toLp 2 φ)), inner_euclid,
      conjTranspose_conjTranspose, h3, re_inner_self, EuclideanSpace.norm_sq_eq]
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases hi : i = a
  · rw [hi]
  · exact (ha i hi).le

end EigenBasis

end MazurDual
