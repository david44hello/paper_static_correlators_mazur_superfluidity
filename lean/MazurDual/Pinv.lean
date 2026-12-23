/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Defs

/-!
# The Moore--Penrose pseudoinverse and quadratic forms
-/

@[expose] public section

open Matrix

namespace MazurDual

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {𝕜 : Type*} [RCLike 𝕜] {M : Matrix κ κ 𝕜}

theorem continuousOn_spectrum (M : Matrix κ κ 𝕜) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ M) := M.finite_real_spectrum.continuousOn f

theorem pinv_isHermitian (M : Matrix κ κ 𝕜) : (pinv M).IsHermitian :=
  cfc_predicate (fun x : ℝ => x⁻¹) M

theorem pinv_mul_comm (M : Matrix κ κ 𝕜) (hM : M.IsHermitian) : M * pinv M = pinv M * M := by
  have hid : cfc (fun x : ℝ => x) M = M := cfc_id' ℝ M hM
  have h1 := cfc_mul (fun x : ℝ => x) (fun x : ℝ => x⁻¹) M (continuousOn_spectrum M _)
    (continuousOn_spectrum M _)
  have h2 := cfc_mul (fun x : ℝ => x⁻¹) (fun x : ℝ => x) M (continuousOn_spectrum M _)
    (continuousOn_spectrum M _)
  rw [hid] at h1 h2
  rw [pinv, ← h1, ← h2]
  simp only [mul_comm]

theorem mul_pinv_mul (hM : M.IsHermitian) : M * pinv M * M = M := by
  have hid : cfc (fun x : ℝ => x) M = M := cfc_id' ℝ M hM
  have h1 := cfc_mul (fun x : ℝ => x) (fun x : ℝ => x⁻¹) M (continuousOn_spectrum M _)
    (continuousOn_spectrum M _)
  have h2 := cfc_mul (fun x : ℝ => x * x⁻¹) (fun x : ℝ => x) M (continuousOn_spectrum M _)
    (continuousOn_spectrum M _)
  rw [h1, hid] at h2
  rw [pinv, ← h2]
  refine Eq.trans ?_ hid
  congr 1
  funext x
  exact mul_inv_mul_cancel x

theorem pinv_mul_pinv (hM : M.IsHermitian) : pinv M * M * pinv M = pinv M := by
  have hid : cfc (fun x : ℝ => x) M = M := cfc_id' ℝ M hM
  have h1 := cfc_mul (fun x : ℝ => x⁻¹) (fun x : ℝ => x) M (continuousOn_spectrum M _)
    (continuousOn_spectrum M _)
  have h2 := cfc_mul (fun x : ℝ => x⁻¹ * x) (fun x : ℝ => x⁻¹) M (continuousOn_spectrum M _)
    (continuousOn_spectrum M _)
  rw [h1, hid] at h2
  rw [pinv, ← h2]
  congr 1
  funext x
  simpa using mul_inv_mul_cancel x⁻¹

theorem mul_pinv_isHermitian (hM : M.IsHermitian) : (M * pinv M).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, hM.eq, (pinv_isHermitian M).eq, pinv_mul_comm M hM]

/-- **The four equations of Penrose** determine the pseudoinverse of a Hermitian matrix. -/
theorem eq_pinv_iff (hM : M.IsHermitian) (X : Matrix κ κ 𝕜) :
    X = pinv M ↔ M * X * M = M ∧ X * M * X = X ∧ (M * X).IsHermitian ∧ (X * M).IsHermitian := by
  constructor
  · rintro rfl
    exact ⟨mul_pinv_mul hM, pinv_mul_pinv hM, mul_pinv_isHermitian hM,
      pinv_mul_comm M hM ▸ mul_pinv_isHermitian hM⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hP1 := mul_pinv_mul hM
    have hP2 := pinv_mul_pinv hM
    have hP3 := mul_pinv_isHermitian hM
    have hP4 : (pinv M * M).IsHermitian := pinv_mul_comm M hM ▸ hP3
    have hA : M * X = M * pinv M := by
      calc M * X = (M * X)ᴴ := h3.eq.symm
        _ = ((M * pinv M) * (M * X))ᴴ := by rw [← mul_assoc, hP1]
        _ = (M * X) * (M * pinv M) := by rw [conjTranspose_mul, h3.eq, hP3.eq]
        _ = M * pinv M := by rw [← mul_assoc, h1]
    have hB : X * M = pinv M * M := by
      calc X * M = (X * M)ᴴ := h4.eq.symm
        _ = ((X * M) * (pinv M * M))ᴴ := by rw [mul_assoc, ← mul_assoc M, hP1]
        _ = (pinv M * M) * (X * M) := by rw [conjTranspose_mul, h4.eq, hP4.eq]
        _ = pinv M * M := by rw [mul_assoc, ← mul_assoc M, h1]
    calc X = X * M * X := h2.symm
      _ = pinv M * (M * X) := by rw [hB, mul_assoc]
      _ = pinv M := by rw [hA, ← mul_assoc, hP2]

/-- A vector that is orthogonal to the kernel of a Hermitian matrix lies in its range, and the
pseudoinverse gives a preimage. -/
theorem mulVec_pinv (hM : M.IsHermitian) {b : κ → 𝕜}
    (hb : ∀ c, M *ᵥ c = 0 → star c ⬝ᵥ b = 0) : M *ᵥ pinv M *ᵥ b = b := by
  obtain ⟨r, hr⟩ : ∃ r, r = b - M *ᵥ pinv M *ᵥ b := ⟨_, rfl⟩
  have h1 : M *ᵥ r = 0 := by
    have h : M * M * pinv M = M := by
      rw [mul_assoc, pinv_mul_comm M hM, ← mul_assoc, mul_pinv_mul hM]
    rw [hr, mulVec_sub, mulVec_mulVec, mulVec_mulVec, h, sub_self]
  have h2 : star r ⬝ᵥ r = 0 := by
    have h3 : star r ⬝ᵥ (M *ᵥ pinv M *ᵥ b) = 0 := by
      rw [dotProduct_mulVec, ← hM.eq, ← star_mulVec, hM.eq, h1, star_zero, zero_dotProduct]
    conv_lhs => rw [hr]
    rw [dotProduct_sub, ← hr, hb r h1, h3, sub_zero]
  have h3 : r = 0 := by
    open scoped ComplexOrder in exact dotProduct_star_self_eq_zero.1 h2
  rw [hr, sub_eq_zero] at h3
  exact h3.symm

/-- The quadratic form is never below its value at `M⁺ b`. -/
theorem pinv_form_min {M : Matrix κ κ ℝ} (hM : M.PosSemidef) {b : κ → ℝ}
    (hb : M *ᵥ pinv M *ᵥ b = b) (c : κ → ℝ) :
    -(b ⬝ᵥ pinv M *ᵥ b) ≤ -(2 * (c ⬝ᵥ b)) + c ⬝ᵥ M *ᵥ c := by
  have hs : Mᵀ = M := by
    have := hM.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have h := hM.dotProduct_mulVec_nonneg (c - pinv M *ᵥ b)
  rw [star_trivial] at h
  obtain ⟨x, hx⟩ : ∃ x, x = pinv M *ᵥ b := ⟨_, rfl⟩
  rw [← hx] at hb h ⊢
  have h2 : x ⬝ᵥ M *ᵥ c = c ⬝ᵥ b := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, hb, dotProduct_comm]
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hb, h2, dotProduct_comm x b] at h
  linarith

/-- **Minimum of a quadratic form.** If `a - 2 Re (c* b) + c* M c` is nonnegative for all vectors
`c`, then `b` lies in the range of `M`, and `a` is at least `b* M⁺ b`. -/
theorem pinv_form_le (hM : M.IsHermitian) {b : κ → 𝕜} {a : ℝ}
    (h : ∀ c : κ → 𝕜, 0 ≤ a - 2 * RCLike.re (star c ⬝ᵥ b) + RCLike.re (star c ⬝ᵥ M *ᵥ c)) :
    M *ᵥ pinv M *ᵥ b = b ∧ RCLike.re (star b ⬝ᵥ pinv M *ᵥ b) ≤ a := by
  have hb : M *ᵥ pinv M *ᵥ b = b := by
    refine mulVec_pinv hM fun c hc => ?_
    have h1 : ∀ z : 𝕜, 2 * RCLike.re (star z * (star c ⬝ᵥ b)) ≤ a := by
      intro z
      have h2 := h (z • c)
      rw [mulVec_smul, hc, smul_zero, dotProduct_zero, map_zero, add_zero, star_smul,
        smul_dotProduct, smul_eq_mul] at h2
      linarith
    by_contra hne
    have hn : 0 < ‖star c ⬝ᵥ b‖ ^ 2 := by positivity
    have h3 := h1 (((a + 1) / (2 * ‖star c ⬝ᵥ b‖ ^ 2) : ℝ) • (star c ⬝ᵥ b))
    have h4 : star (((a + 1) / (2 * ‖star c ⬝ᵥ b‖ ^ 2) : ℝ) • (star c ⬝ᵥ b)) * (star c ⬝ᵥ b) =
        (((a + 1) / (2 * ‖star c ⬝ᵥ b‖ ^ 2) * ‖star c ⬝ᵥ b‖ ^ 2 : ℝ) : 𝕜) := by
      rw [star_smul, star_trivial, smul_mul_assoc, RCLike.star_def, RCLike.conj_mul,
        RCLike.real_smul_eq_coe_mul]
      push_cast
      ring
    rw [h4, RCLike.ofReal_re] at h3
    have h5 : (a + 1) / (2 * ‖star c ⬝ᵥ b‖ ^ 2) * ‖star c ⬝ᵥ b‖ ^ 2 = (a + 1) / 2 := by
      field_simp
    rw [h5] at h3
    linarith
  refine ⟨hb, ?_⟩
  have h1 := h (pinv M *ᵥ b)
  have h2 : RCLike.re (star (pinv M *ᵥ b) ⬝ᵥ b) = RCLike.re (star b ⬝ᵥ pinv M *ᵥ b) := by
    rw [star_mulVec, (pinv_isHermitian M).eq, ← dotProduct_mulVec]
  rw [hb, h2] at h1
  linarith

end MazurDual
