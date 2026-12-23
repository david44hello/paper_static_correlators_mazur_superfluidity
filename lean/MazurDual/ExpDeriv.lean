/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Defs

/-!
# The derivative of the matrix exponential

At a matrix `X = U diag(d) U*` the exponential has the derivative that multiplies the entries of the
direction, taken in the eigenbasis, with the divided differences of `exp`. The proof splits the
direction into a part that commutes with `X` and a commutator `X C - C X`. In the first direction
the exponential factorizes, in the second one it moves by conjugation.
-/

@[expose] public section

open Matrix

namespace MazurDual

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The divided difference of the exponential function. -/
noncomputable def expDiv (x y : ℂ) : ℂ :=
  if x = y then Complex.exp x else (Complex.exp x - Complex.exp y) / (x - y)

section Algebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

private theorem hasDerivAt_commute {X B : 𝔸} (h : Commute X B) :
    HasDerivAt (fun s : ℂ => NormedSpace.exp (X + s • B)) (NormedSpace.exp X * B) 0 := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
  have h1 : (fun s : ℂ => NormedSpace.exp (X + s • B)) =
      fun s : ℂ => NormedSpace.exp X * NormedSpace.exp (s • B) := by
    funext s
    exact NormedSpace.exp_add_of_commute (h.smul_right s)
  have h2 := (hasDerivAt_exp_smul_const (𝕂 := ℂ) B (0 : ℂ)).const_mul (NormedSpace.exp X)
  rw [h1]
  simpa using h2

private theorem hasDerivAt_conj (C Y : 𝔸) :
    HasDerivAt (fun s : ℂ => NormedSpace.exp (s • -C) * Y * NormedSpace.exp (s • C))
      (Y * C - C * Y) 0 := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℂ) C (0 : ℂ)
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℂ) (-C) (0 : ℂ)
  have h3 := (h2.mul_const Y).mul h1
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one] at h3
  have h4 : -C * Y + Y * C = Y * C - C * Y := by rw [neg_mul]; abel
  rw [h4] at h3
  exact h3

private theorem exp_conj_curve (X C : 𝔸) (s : ℂ) :
    NormedSpace.exp (NormedSpace.exp (s • -C) * X * NormedSpace.exp (s • C)) =
      NormedSpace.exp (s • -C) * NormedSpace.exp X * NormedSpace.exp (s • C) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
  have h1 : NormedSpace.exp (s • -C) * NormedSpace.exp (s • C) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (by rw [smul_neg]; exact (Commute.refl _).neg_left),
      smul_neg, neg_add_cancel, NormedSpace.exp_zero]
  have h2 : NormedSpace.exp (s • C) * NormedSpace.exp (s • -C) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (by rw [smul_neg]; exact (Commute.refl _).neg_right),
      smul_neg, add_neg_cancel, NormedSpace.exp_zero]
  exact NormedSpace.exp_units_conj ⟨_, _, h1, h2⟩ X

/-- If the derivative of a curve `X` splits into a part `P` that commutes with `X t` and the
commutator `X t C - C X t`, then this is the derivative of `exp X`. -/
theorem hasDerivAt_exp_of_split {X : ℝ → 𝔸} {P C : 𝔸} {t : ℝ} (hP : Commute (X t) P)
    (hX : HasDerivAt X (P + (X t * C - C * X t)) t) :
    HasDerivAt (fun s => NormedSpace.exp (X s)) (NormedSpace.exp (X t) * P +
      (NormedSpace.exp (X t) * C - C * NormedSpace.exp (X t))) t := by
  have hd := (NormedSpace.exp_analytic (𝕂 := ℂ) (X t)).differentiableAt.hasFDerivAt
  have hc1 : HasDerivAt (fun s : ℂ => X t + s • P) P 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const P).const_add (X t)
    rwa [one_smul] at h
  have h1 : fderiv ℂ NormedSpace.exp (X t) P = NormedSpace.exp (X t) * P := by
    have hd' : HasFDerivAt NormedSpace.exp (fderiv ℂ NormedSpace.exp (X t))
        (X t + (0 : ℂ) • P) := by rwa [zero_smul, add_zero]
    exact (hd'.comp_hasDerivAt (0 : ℂ) hc1).unique (hasDerivAt_commute hP)
  have h2 : fderiv ℂ NormedSpace.exp (X t) (X t * C - C * X t) =
      NormedSpace.exp (X t) * C - C * NormedSpace.exp (X t) := by
    have hd' : HasFDerivAt NormedSpace.exp (fderiv ℂ NormedSpace.exp (X t))
        (NormedSpace.exp ((0 : ℂ) • -C) * X t * NormedSpace.exp ((0 : ℂ) • C)) := by
      rwa [zero_smul, zero_smul, NormedSpace.exp_zero, one_mul, mul_one]
    refine (hd'.comp_hasDerivAt (0 : ℂ) (hasDerivAt_conj C (X t))).unique ?_
    refine (hasDerivAt_conj C (NormedSpace.exp (X t))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    exact exp_conj_curve (X t) C s
  have h := (hd.restrictScalars ℝ).comp_hasDerivAt t hX
  rw [ContinuousLinearMap.coe_restrictScalars', map_add, h1, h2] at h
  exact h

end Algebra

set_option backward.isDefEq.respectTransparency false in
/-- A curve of matrices has a derivative if and only if all entries have one. -/
theorem hasDerivAt_matrix {X : ℝ → Matrix n n ℂ} {X' : Matrix n n ℂ} {t : ℝ} :
    HasDerivAt X X' t ↔ ∀ i j, HasDerivAt (fun s => X s i j) (X' i j) t :=
  open scoped Norms.Elementwise in
  ⟨fun h i j => hasDerivAt_pi.1 (hasDerivAt_pi.1 h i) j,
    fun h => hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h i j⟩

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_exp_matrix {X : ℝ → Matrix n n ℂ} {P C : Matrix n n ℂ} {t : ℝ}
    (hP : Commute (X t) P) (hX : HasDerivAt X (P + (X t * C - C * X t)) t) :
    HasDerivAt (fun s => NormedSpace.exp (X s)) (NormedSpace.exp (X t) * P +
      (NormedSpace.exp (X t) * C - C * NormedSpace.exp (X t))) t :=
  open scoped Norms.Operator in hasDerivAt_exp_of_split hP hX

/-- The exponential along a differentiable curve of matrices, at a point where the matrix is
diagonalized: the entries of the derivative in the eigenbasis are multiplied with the divided
differences of `exp`. -/
theorem hasDerivAt_exp_curve {X : ℝ → Matrix n n ℂ} {X' U : Matrix n n ℂ} {d : n → ℂ} {t : ℝ}
    (hX' : HasDerivAt X X' t) (hU : U ∈ unitaryGroup n ℂ) (hX : X t = U * diagonal d * Uᴴ) :
    HasDerivAt (fun s => NormedSpace.exp (X s))
      (U * (of fun i j => expDiv (d i) (d j) * (Uᴴ * X' * U) i j) * Uᴴ) t := by
  have hu1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  have hu2 : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
  have hinv : U⁻¹ = Uᴴ := inv_eq_right_inv hu2
  have hunit : IsUnit U := IsUnit.of_mul_eq_one _ hu2
  have hexp : NormedSpace.exp (X t) = U * diagonal (fun i => Complex.exp (d i)) * Uᴴ := by
    rw [hX, ← hinv, exp_conj _ _ hunit, exp_diagonal]
    congr 3
    funext i
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  have hmul : ∀ P Q : Matrix n n ℂ, U * P * Uᴴ * (U * Q * Uᴴ) = U * (P * Q) * Uᴴ := by
    intro P Q
    calc U * P * Uᴴ * (U * Q * Uᴴ) = U * P * (Uᴴ * U) * Q * Uᴴ := by simp only [mul_assoc]
      _ = _ := by rw [hu1, mul_one]; simp only [mul_assoc]
  obtain ⟨B', hB'⟩ : ∃ B', B' = Uᴴ * X' * U := ⟨_, rfl⟩
  have hB : X' = U * B' * Uᴴ := by
    rw [hB']
    calc X' = (U * Uᴴ) * X' * (U * Uᴴ) := by rw [hu2, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  let P : Matrix n n ℂ := of fun i j => if d i = d j then B' i j else 0
  let C : Matrix n n ℂ := of fun i j => if d i = d j then 0 else B' i j / (d i - d j)
  have hsplit : B' = P + (diagonal d * C - C * diagonal d) := by
    ext i j
    simp only [P, C, Matrix.add_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, of_apply]
    split_ifs with h
    · simp
    · have h' : d i - d j ≠ 0 := sub_ne_zero.2 h
      field_simp
      ring
  have hcomm : Commute (X t) (U * P * Uᴴ) := by
    rw [Commute, SemiconjBy, hX, hmul, hmul]
    congr 2
    ext i j
    simp only [P, diagonal_mul, mul_diagonal, of_apply]
    split_ifs with h
    · rw [h, mul_comm]
    · simp
  have hB2 : X' = U * P * Uᴴ + (X t * (U * C * Uᴴ) - (U * C * Uᴴ) * X t) := by
    rw [hX, hmul, hmul, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.add_mul, ← Matrix.mul_add,
      ← hsplit]
    exact hB
  have h := hasDerivAt_exp_matrix hcomm (hB2 ▸ hX')
  rw [hexp, hmul, hmul, hmul, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.add_mul,
    ← Matrix.mul_add] at h
  convert h using 3
  rw [← hB']
  ext i j
  simp only [P, C, Matrix.add_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, of_apply, expDiv]
  split_ifs with h
  · simp
  · ring

end MazurDual
