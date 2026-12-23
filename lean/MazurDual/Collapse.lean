/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Basis

/-!
# The static collapse

The imaginary-time integral of the inner product of Bogoliubov, Kubo and Mori is a sum over pairs
of levels. When one argument is `i [H, O]`, the energy denominators cancel, and an equal-time
expectation value remains.
-/

@[expose] public section

open Matrix

namespace MazurDual

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem expect_smul (ρ : Matrix n n ℂ) (c : ℂ) (A : Matrix n n ℂ) :
    expect ρ (c • A) = c * expect ρ A := by
  rw [expect, mul_smul_comm, trace_smul, smul_eq_mul, expect]

theorem expect_add (ρ A B : Matrix n n ℂ) : expect ρ (A + B) = expect ρ A + expect ρ B := by
  rw [expect, mul_add, trace_add, expect, expect]

theorem expect_sub (ρ A B : Matrix n n ℂ) : expect ρ (A - B) = expect ρ A - expect ρ B := by
  rw [expect, mul_sub, trace_sub, expect, expect]

theorem expect_sum {ι : Type*} (s : Finset ι) (ρ : Matrix n n ℂ) (A : ι → Matrix n n ℂ) :
    expect ρ (∑ k ∈ s, A k) = ∑ k ∈ s, expect ρ (A k) := by
  simp only [expect, Finset.mul_sum, trace_sum]

/-- Expectation values of Hermitian operators are real. -/
theorem expect_real {ρ A : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hA : A.IsHermitian) :
    ((expect ρ A).re : ℂ) = expect ρ A := by
  have h : star (expect ρ A) = expect ρ A := by
    rw [expect, ← trace_conjTranspose, conjTranspose_mul, hρ.eq, hA.eq, trace_mul_comm]
  exact Complex.conj_eq_iff_re.1 h

theorem isHermitian_I_smul_lie {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Complex.I • ⁅A, B⁆).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, Ring.lie_def, conjTranspose_sub, conjTranspose_mul,
    conjTranspose_mul, hA.eq, hB.eq, RCLike.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

theorem isHermitian_lie_lie {A B C : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hC : C.IsHermitian) : ⁅A, ⁅B, C⁆⁆.IsHermitian := by
  simp only [IsHermitian, Ring.lie_def, conjTranspose_sub, conjTranspose_mul, hA.eq, hB.eq, hC.eq]
  noncomm_ring

namespace EigenBasis

variable {H : Matrix n n ℂ} (e : EigenBasis H)

theorem isHermitian_of_elem {ρ : Matrix n n ℂ} {p : n → ℝ}
    (hρ : e.elem ρ = diagonal fun i => (p i : ℂ)) : ρ.IsHermitian := by
  rw [← e.conj_elem ρ, hρ, IsHermitian, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, diagonal_conjTranspose, mul_assoc]
  congr 3
  funext i
  simp

/-! ## The integral over imaginary time -/

theorem integral_weight {β : ℝ} (i j : n) :
    ∫ τ in (0 : ℝ)..β, e.prob β i * Real.exp (τ * (e.energy i - e.energy j)) =
      e.kernel β i j := by
  rw [kernel]
  split_ifs with h
  · simp [h]
  · have hd : e.energy i - e.energy j ≠ 0 := sub_ne_zero.2 h
    have hd' : e.energy j - e.energy i ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have h1 : ∀ τ ∈ Set.uIcc 0 β, HasDerivAt
        (fun τ => e.prob β i / (e.energy i - e.energy j) *
          Real.exp (τ * (e.energy i - e.energy j)))
        (e.prob β i * Real.exp (τ * (e.energy i - e.energy j))) τ := by
      intro τ _
      have h2 := (((hasDerivAt_id τ).mul_const (e.energy i - e.energy j)).exp).const_mul
        (e.prob β i / (e.energy i - e.energy j))
      refine h2.congr_deriv ?_
      simp only [id, one_mul]
      rw [mul_comm (Real.exp _), ← mul_assoc, div_mul_cancel₀ _ hd]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1
      (Continuous.intervalIntegrable (by fun_prop) _ _), zero_mul, Real.exp_zero, mul_one]
    have h3 : e.prob β i * Real.exp (β * (e.energy i - e.energy j)) = e.prob β j := by
      rw [prob, prob, div_mul_eq_mul_div, ← Real.exp_add]
      congr 2
      ring
    rw [div_mul_eq_mul_div, h3, ← sub_div, ← neg_sub (e.energy i), div_neg, ← neg_div, neg_sub]

/-- **The inner product of Bogoliubov, Kubo and Mori as a sum over pairs of levels.** -/
theorem bkm_eq (V β : ℝ) (A B : Matrix n n ℂ) : bkm V β H A B =
    (V : ℂ)⁻¹ * ∑ i, ∑ j, (e.kernel β i j : ℂ) * (star (e.elem A j i) * e.elem B j i) := by
  have h1 : ∀ τ : ℝ, expect (gibbs β H)
      (NormedSpace.exp ((τ : ℂ) • H) * Aᴴ * NormedSpace.exp (-(τ : ℂ) • H) * B) =
      ∑ i, ∑ j, ((e.prob β i * Real.exp (τ * (e.energy i - e.energy j)) : ℝ) : ℂ) *
        (star (e.elem A j i) * e.elem B j i) := by
    intro τ
    have h : -(τ : ℂ) • H = ((-τ : ℝ) : ℂ) • H := by push_cast; rfl
    rw [e.expect_eq (e.elem_gibbs β)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [elem_mul, elem_mul, elem_mul, h, elem_exp, elem_exp, elem_conjTranspose, Matrix.mul_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_diagonal, diagonal_mul, conjTranspose_apply, mul_sub, Real.exp_sub, neg_mul,
      Real.exp_neg]
    push_cast
    ring
  rw [bkm]
  congr 1
  simp only [h1]
  have hc : ∀ i j, Continuous fun τ : ℝ =>
      ((e.prob β i * Real.exp (τ * (e.energy i - e.energy j)) : ℝ) : ℂ) *
        (star (e.elem A j i) * e.elem B j i) := by
    intro i j
    exact (Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (continuous_finsetSum _ fun j _ => hc i j).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => (hc i j).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, e.integral_weight]

/-- **The static collapse.** -/
theorem bkm_lie (e : EigenBasis H) (V β : ℝ) {O : Matrix n n ℂ} (hO : O.IsHermitian)
    (B : Matrix n n ℂ) :
    bkm V β H (Complex.I • ⁅H, O⁆) B =
      (V : ℂ)⁻¹ * expect (gibbs β H) (Complex.I • ⁅B, O⁆) := by
  rw [e.bkm_eq, expect_smul, e.expect_lie (e.elem_gibbs β)]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : star (e.elem O i j) = e.elem O j i := (e.elem_isHermitian hO).apply j i
  have h2 : (e.kernel β j i : ℂ) * ((e.energy i : ℂ) - e.energy j) =
      ((e.prob β j - e.prob β i : ℝ) : ℂ) := by
    rw [← e.kernel_mul]; push_cast; rfl
  rw [elem_smul, Matrix.smul_apply, elem_lie_self, smul_eq_mul, star_mul', star_mul', h1,
    RCLike.star_def, Complex.conj_I, map_sub, Complex.conj_ofReal, Complex.conj_ofReal]
  calc _ = -Complex.I * ((e.kernel β j i : ℂ) * ((e.energy i : ℂ) - e.energy j)) *
        (e.elem B i j * e.elem O j i) := by ring
    _ = _ := by rw [h2]; push_cast; ring

end EigenBasis

end MazurDual
