/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.LatticeDefs

/-!
# The twist of a hopping model

The Hamiltonian of a hopping model is a smooth function of the twist. Its current is
`i t (T - T†)` and its diamagnetic operator is `t (T + T†)`, where `T` is the forward hop in the
direction of the twist.
-/

@[expose] public section

open Matrix

namespace MazurDual

variable {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ}

omit [Fintype n] in
/-- Only the hops in the direction `x` depend on the twist. -/
theorem hopHam_eq (T : Fin d → Matrix n n ℂ) (x : Fin d) (t : ℝ) (W : n → ℝ) (θ : ℝ) :
    hopHam T x t W θ = -(t : ℂ) • (Complex.exp (-Complex.I * (θ : ℂ)) • T x +
      Complex.exp (Complex.I * (θ : ℂ)) • (T x)ᴴ) +
      (∑ a ∈ Finset.univ.erase x, -(t : ℂ) • (T a + (T a)ᴴ) +
        diagonal fun s => (W s : ℂ)) := by
  rw [hopHam, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), add_assoc]
  congr 1
  · simp
  · congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    simp [Finset.ne_of_mem_erase ha]

omit [Fintype n] in
/-- The Hamiltonian without a twist. -/
theorem hopHam_zero (T : Fin d → Matrix n n ℂ) (x : Fin d) (t : ℝ) (W : n → ℝ) :
    hopHam T x t W 0 = -(t : ℂ) • ∑ a, (T a + (T a)ᴴ) + diagonal fun s => (W s : ℂ) := by
  simp [hopHam, Finset.smul_sum]

private theorem hasDerivAt_phase (c : ℂ) (θ : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (θ : ℂ))) θ := by
  have h := ((hasDerivAt_id θ).ofReal_comp.const_mul c).cexp
  simpa [mul_comm] using h

omit [Fintype n] in
private theorem hasDerivAt_hopHam (T : Fin d → Matrix n n ℂ) (x : Fin d) (t : ℝ) (W : n → ℝ)
    (i j : n) (θ : ℝ) : HasDerivAt (fun θ => hopHam T x t W θ i j)
      (-(t : ℂ) * (-Complex.I * Complex.exp (-Complex.I * (θ : ℂ)) * T x i j +
        Complex.I * Complex.exp (Complex.I * (θ : ℂ)) * (T x)ᴴ i j)) θ := by
  have h := ((((hasDerivAt_phase (-Complex.I) θ).mul_const (T x i j)).add
    ((hasDerivAt_phase Complex.I θ).mul_const ((T x)ᴴ i j))).const_mul (-(t : ℂ))).add_const
      ((∑ a ∈ Finset.univ.erase x, -(t : ℂ) • (T a + (T a)ᴴ) +
        diagonal fun s => (W s : ℂ)) i j)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [hopHam_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply]

omit [Fintype n] in
/-- The current of a hopping model is `i t (T - T†)`. -/
theorem current_hopHam (T : Fin d → Matrix n n ℂ) (x : Fin d) (t : ℝ) (W : n → ℝ) :
    current (hopHam T x t W) = (Complex.I * t) • (T x - (T x)ᴴ) := by
  ext i j
  rw [current, of_apply, (hasDerivAt_hopHam T x t W i j 0).deriv]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul]
  ring

omit [Fintype n] in
/-- The diamagnetic operator of a hopping model is `t (T + T†)`. -/
theorem diamagnetic_hopHam (T : Fin d → Matrix n n ℂ) (x : Fin d) (t : ℝ) (W : n → ℝ) :
    diamagnetic (hopHam T x t W) = (t : ℂ) • (T x + (T x)ᴴ) := by
  ext i j
  have h1 : (deriv fun θ => hopHam T x t W θ i j) = fun θ : ℝ =>
      -(t : ℂ) * (-Complex.I * Complex.exp (-Complex.I * (θ : ℂ)) * T x i j +
        Complex.I * Complex.exp (Complex.I * (θ : ℂ)) * (T x)ᴴ i j) :=
    funext fun θ => (hasDerivAt_hopHam T x t W i j θ).deriv
  have h2 := ((((hasDerivAt_phase (-Complex.I) 0).const_mul (-Complex.I)).mul_const (T x i j)).add
    (((hasDerivAt_phase Complex.I 0).const_mul Complex.I).mul_const ((T x)ᴴ i j))).const_mul
      (-(t : ℂ))
  rw [diamagnetic, of_apply, h1]
  refine h2.deriv.trans ?_
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]
  linear_combination (-(t : ℂ) * (T x i j + (T x)ᴴ i j)) * Complex.I_mul_I

omit [Fintype n] in
/-- A hopping model is a twisted Hamiltonian. -/
theorem isTwist_hopHam (T : Fin d → Matrix n n ℂ) (x : Fin d) (t : ℝ) (W : n → ℝ) :
    IsTwist (hopHam T x t W) := by
  refine ⟨fun θ => ?_, fun i j => ?_⟩
  · have hd : (diagonal fun s => (W s : ℂ)).IsHermitian := by
      rw [IsHermitian, diagonal_conjTranspose]
      congr 1
      funext s
      simp
    refine IsHermitian.add ?_ hd
    rw [IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_conjTranspose, add_comm]
    congr 1
    · simp
    · congr 2 <;> simp [← Complex.exp_conj]
  · have he : ∀ c : ℂ, ContDiff ℝ 2 fun s : ℝ => Complex.exp (c * (s : ℂ)) := fun c =>
      (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
    have h : ContDiff ℝ 2 fun θ : ℝ => -(t : ℂ) * (Complex.exp (-Complex.I * (θ : ℂ)) * T x i j +
        Complex.exp (Complex.I * (θ : ℂ)) * (T x)ᴴ i j) +
        (∑ a ∈ Finset.univ.erase x, -(t : ℂ) • (T a + (T a)ᴴ) +
          diagonal fun s => (W s : ℂ)) i j :=
      (contDiff_const.mul (((he _).mul contDiff_const).add ((he _).mul contDiff_const))).add
        contDiff_const
    refine h.contDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp only [hopHam_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

end MazurDual
