/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Theorem2

/-!
# Operator norm and displacements on a periodic lattice
-/

@[expose] public section

open Matrix

namespace MazurDual

section Norm

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

/-- An entry of a matrix is bounded by the operator norm. -/
theorem norm_entry_le_l2 (A : Matrix n n ℂ) (i j : n) : ‖A i j‖ ≤ ‖A‖ := by
  have h := A.l2_opNorm_mulVec (EuclideanSpace.single j 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ i)
  simp

theorem norm_elem_le {H : Matrix n n ℂ} (e : EigenBasis H) (A : Matrix n n ℂ) :
    ‖e.elem A‖ ≤ ‖A‖ := by
  have h : e.vecᴴ ∈ unitary (Matrix n n ℂ) := Unitary.star_mem e.vec_mem
  rw [EigenBasis.elem, CStarRing.norm_mul_mem_unitary _ e.vec_mem,
    CStarRing.norm_mem_unitary_mul _ h]

/-- An expectation value in the Gibbs state is bounded by the operator norm. -/
theorem norm_expect_gibbs_le [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)
    (A : Matrix n n ℂ) : ‖expect (gibbs β H) A‖ ≤ ‖A‖ := by
  have e := EigenBasis.ofHermitian hH
  rw [e.expect_eq (e.elem_gibbs β)]
  calc _ ≤ ∑ i, e.prob β i * ‖A‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (e.prob_pos β i)]
        exact mul_le_mul_of_nonneg_left ((norm_entry_le_l2 _ i i).trans (norm_elem_le e A))
          (e.prob_pos β i).le
    _ = ‖A‖ := by rw [← Finset.sum_mul, e.sum_prob, one_mul]

theorem norm_lie_le_two_mul (A B : Matrix n n ℂ) : ‖⁅A, B⁆‖ ≤ 2 * (‖A‖ * ‖B‖) := by
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_mul_le A B
  have h2 := norm_mul_le B A
  rw [mul_comm ‖B‖] at h2
  linarith

end Norm

namespace LatticeSystem

variable {d : ℕ} {κ : Type} (S : LatticeSystem d κ)

theorem abs_displacement_comm (r r' : Torus S.L) (a : Fin d) :
    |S.displacement r r' a| = |S.displacement r' r a| := by
  have h := ZMod.natAbs_valMinAbs_neg (r a - r' a)
  rw [neg_sub] at h
  rw [displacement, displacement, Int.abs_eq_natAbs, Int.abs_eq_natAbs, h]

/-- The triangle inequality for displacements. -/
theorem abs_displacement_le (r r' s : Torus S.L) (a : Fin d) :
    |S.displacement r r' a| ≤ |S.displacement r s a| + |S.displacement s r' a| := by
  have h := ZMod.natAbs_valMinAbs_add_le (r a - s a) (s a - r' a)
  rw [sub_add_sub_cancel] at h
  refine le_trans ?_ (abs_add_le _ _)
  rw [displacement, displacement, displacement, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast h

/-- There are at most `(2 m + 1) ^ d` sites with displacement at most `m` from a given site. -/
theorem card_near_le (r : Torus S.L) (m : ℕ) :
    (Finset.univ.filter fun s => ∀ a, |S.displacement r s a| ≤ (m : ℤ)).card ≤
      (2 * m + 1) ^ d := by
  have hinj : Function.Injective (S.displacement r) := by
    intro x x' h
    funext a
    exact sub_right_injective (ZMod.injective_valMinAbs (congrFun h a))
  have h1 : (Finset.univ.filter fun s => ∀ a, |S.displacement r s a| ≤ (m : ℤ)).card ≤
      (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(m : ℤ)) m).card := by
    refine Finset.card_le_card_of_injOn (S.displacement r) (fun s hs => ?_) hinj.injOn
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    exact fun a => Finset.mem_Icc.2 (abs_le.1 ((Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2 a))
  refine h1.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

end LatticeSystem

end MazurDual
