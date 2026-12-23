/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Pinv

/-!
# Hankel matrices of even moments

For a measure with finite even moments, `μᵀ H⁺ μ` is the total mass minus the least value of
`∫ q(ω²)² dρ` over the polynomials `q` of degree at most `m` with `q(0) = 1`.
-/

@[expose] public section

open Matrix MeasureTheory

namespace MazurDual

variable {ρ : Measure ℝ}

/-- The integral of the square of an even polynomial is a quadratic form in the coefficients. -/
theorem integral_sq_sub (hint : ∀ k : ℕ, Integrable (fun ω : ℝ => ω ^ (2 * k)) ρ) {m : ℕ} (a : ℝ)
    (c : Fin m → ℝ) :
    ∫ ω, (a - ∑ k, c k * ω ^ (2 * ((k : ℕ) + 1))) ^ 2 ∂ρ =
      a ^ 2 * evenMoment ρ 0 - 2 * a * (c ⬝ᵥ momentVec ρ m) + c ⬝ᵥ hankel ρ m *ᵥ c := by
  have h1 : ∀ ω : ℝ, (a - ∑ k, c k * ω ^ (2 * ((k : ℕ) + 1))) ^ 2 =
      a ^ 2 * ω ^ (2 * 0) - ∑ k, 2 * a * c k * ω ^ (2 * ((k : ℕ) + 1)) +
        ∑ k, ∑ l, c k * c l * ω ^ (2 * ((k : ℕ) + 1 + ((l : ℕ) + 1))) := by
    intro ω
    have h2 : ∑ k, ∑ l, c k * c l * ω ^ (2 * ((k : ℕ) + 1 + ((l : ℕ) + 1))) =
        (∑ k, c k * ω ^ (2 * ((k : ℕ) + 1))) * ∑ k, c k * ω ^ (2 * ((k : ℕ) + 1)) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [mul_add 2, pow_add]
      ring
    have h3 : ∑ k, 2 * a * c k * ω ^ (2 * ((k : ℕ) + 1)) =
        2 * a * ∑ k, c k * ω ^ (2 * ((k : ℕ) + 1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h2, h3]
    ring
  have i0 : Integrable (fun ω : ℝ => a ^ 2 * ω ^ (2 * 0)) ρ := (hint 0).const_mul _
  have i1 : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun ω : ℝ => 2 * a * c k * ω ^ (2 * ((k : ℕ) + 1))) ρ :=
    fun k _ => (hint _).const_mul _
  have i2 : ∀ k ∈ (Finset.univ : Finset (Fin m)), ∀ l ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun ω : ℝ => c k * c l * ω ^ (2 * ((k : ℕ) + 1 + ((l : ℕ) + 1)))) ρ :=
    fun k _ l _ => (hint _).const_mul _
  have i3 : Integrable (fun ω : ℝ => a ^ 2 * ω ^ (2 * 0) -
      ∑ k, 2 * a * c k * ω ^ (2 * ((k : ℕ) + 1))) ρ := i0.sub (integrable_finsetSum _ i1)
  simp only [h1]
  rw [integral_add i3 (integrable_finsetSum _ fun k hk => integrable_finsetSum _ (i2 k hk)),
    integral_sub i0 (integrable_finsetSum _ i1), integral_finsetSum _ i1,
    integral_finsetSum _ fun k hk => integrable_finsetSum _ (i2 k hk), integral_const_mul]
  congr 1
  · congr 1
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, momentVec, evenMoment, mul_assoc]
  · rw [dotProduct]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_finsetSum _ (i2 k hk), mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, hankel, of_apply, evenMoment]
    ring

theorem hankel_isHermitian (ρ : Measure ℝ) (m : ℕ) : (hankel ρ m).IsHermitian := by
  ext k l
  rw [conjTranspose_apply, star_trivial, hankel, of_apply, of_apply, add_comm]

/-- Hankel matrices of even moments are positive semidefinite. -/
theorem hankel_posSemidef (hint : ∀ k : ℕ, Integrable (fun ω : ℝ => ω ^ (2 * k)) ρ) (m : ℕ) :
    (hankel ρ m).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hankel_isHermitian ρ m) fun c => ?_
  have h := integral_sq_sub hint 0 c
  rw [star_trivial]
  have h1 : c ⬝ᵥ hankel ρ m *ᵥ c =
      ∫ ω, (0 - ∑ k, c k * ω ^ (2 * ((k : ℕ) + 1))) ^ 2 ∂ρ := by
    rw [h]
    ring
  rw [h1]
  exact integral_nonneg fun ω => sq_nonneg _

/-- The moment vector lies in the range of the Hankel matrix, and `μᵀ H⁺ μ` is at most the total
mass. -/
theorem hankel_range (hint : ∀ k : ℕ, Integrable (fun ω : ℝ => ω ^ (2 * k)) ρ) (m : ℕ) :
    hankel ρ m *ᵥ pinv (hankel ρ m) *ᵥ momentVec ρ m = momentVec ρ m ∧
      hankelBound ρ m ≤ evenMoment ρ 0 := by
  have h := pinv_form_le (𝕜 := ℝ) (hankel_isHermitian ρ m) (b := momentVec ρ m)
    (a := evenMoment ρ 0) fun c => by
      have h1 := integral_sq_sub hint 1 c
      have h2 : 0 ≤ ∫ ω, (1 - ∑ k, c k * ω ^ (2 * ((k : ℕ) + 1))) ^ 2 ∂ρ :=
        integral_nonneg fun ω => sq_nonneg _
      rw [h1] at h2
      simpa only [star_trivial, RCLike.re_to_real, one_pow, one_mul, mul_one] using h2
  refine ⟨h.1, ?_⟩
  rw [hankelBound]
  simpa only [star_trivial, RCLike.re_to_real] using h.2

theorem le_hankelBound (hint : ∀ k : ℕ, Integrable (fun ω : ℝ => ω ^ (2 * k)) ρ) {m : ℕ}
    (c : Fin m → ℝ) :
    2 * (c ⬝ᵥ momentVec ρ m) - c ⬝ᵥ hankel ρ m *ᵥ c ≤ hankelBound ρ m := by
  have h := pinv_form_min (hankel_posSemidef hint m) (hankel_range hint m).1 c
  rw [hankelBound]
  linarith

/-- Every even polynomial with value `1` at zero gives a lower bound on `μᵀ H⁺ μ`. -/
theorem sub_integral_le_hankelBound
    (hint : ∀ k : ℕ, Integrable (fun ω : ℝ => ω ^ (2 * k)) ρ) {m : ℕ} {P : Polynomial ℝ}
    (h0 : P.eval 0 = 1) (hm : P.natDegree ≤ m) :
    evenMoment ρ 0 - ∫ ω, P.eval (ω ^ 2) ^ 2 ∂ρ ≤ hankelBound ρ m := by
  have h1 : ∀ ω : ℝ, P.eval (ω ^ 2) =
      1 - ∑ k : Fin m, -P.coeff (k + 1) * ω ^ (2 * ((k : ℕ) + 1)) := by
    intro ω
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hm), Finset.sum_range_succ',
      Polynomial.coeff_zero_eq_eval_zero, h0,
      Fin.sum_univ_eq_sum_range (fun k => -P.coeff (k + 1) * ω ^ (2 * (k + 1))) m]
    simp only [neg_mul, Finset.sum_neg_distrib, pow_zero, mul_one, sub_neg_eq_add, pow_mul]
    rw [add_comm]
  simp only [h1]
  rw [integral_sq_sub hint 1 fun k : Fin m => -P.coeff (k + 1)]
  have h2 := le_hankelBound hint fun k : Fin m => -P.coeff (k + 1)
  linarith

/-- The optimal polynomial for `μᵀ H⁺ μ`. -/
theorem exists_hankelBound_eq (hint : ∀ k : ℕ, Integrable (fun ω : ℝ => ω ^ (2 * k)) ρ) (m : ℕ) :
    ∃ P : Polynomial ℝ, P.eval 0 = 1 ∧ P.natDegree ≤ m ∧
      hankelBound ρ m = evenMoment ρ 0 - ∫ ω, P.eval (ω ^ 2) ^ 2 ∂ρ := by
  obtain ⟨c, hc⟩ : ∃ c, c = pinv (hankel ρ m) *ᵥ momentVec ρ m := ⟨_, rfl⟩
  refine ⟨1 - ∑ k, Polynomial.C (c k) * Polynomial.X ^ ((k : ℕ) + 1), ?_, ?_, ?_⟩
  · simp [Polynomial.eval_finsetSum]
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans k.2
  · have h1 : ∀ ω : ℝ, (1 - ∑ k, Polynomial.C (c k) * Polynomial.X ^ ((k : ℕ) + 1) :
        Polynomial ℝ).eval (ω ^ 2) = 1 - ∑ k, c k * ω ^ (2 * ((k : ℕ) + 1)) := by
      intro ω
      simp [Polynomial.eval_finsetSum, pow_mul]
    simp only [h1]
    rw [integral_sq_sub hint 1 c]
    have h2 := (hankel_range hint m).1
    rw [← hc] at h2
    rw [h2, hankelBound, ← hc, dotProduct_comm (momentVec ρ m)]
    ring

/-- More moments account for more of the total mass. -/
theorem monotone_hankelBound (hint : ∀ k : ℕ, Integrable (fun ω : ℝ => ω ^ (2 * k)) ρ) :
    Monotone (hankelBound ρ) := by
  intro m m' hm
  obtain ⟨P, h0, hP, h⟩ := exists_hankelBound_eq hint m
  rw [h]
  exact sub_integral_le_hankelBound hint h0 (hP.trans hm)

end MazurDual
