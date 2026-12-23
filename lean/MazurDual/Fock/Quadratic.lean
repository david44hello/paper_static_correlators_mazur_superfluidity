/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Fock.Exponential

/-!
# The commutator of one-body operators
-/

@[expose] public section

open Matrix

namespace MazurDual

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem annihilate_mul_quadratic (A : Matrix ι ι ℂ) (q : ι) :
    annihilate q * quadratic A = quadratic A * annihilate q + ∑ p, A q p • annihilate p := by
  have h := congrArg conjTranspose (quadratic_mul_create Aᴴ q)
  simp only [conjTranspose_mul, conjTranspose_add, conjTranspose_sum, conjTranspose_smul,
    quadratic_conjTranspose, conjTranspose_conjTranspose, create, conjTranspose_apply,
    star_star] at h
  exact h

theorem quadratic_mul_pair (A : Matrix ι ι ℂ) (p q : ι) :
    quadratic A * (create p * annihilate q) - create p * annihilate q * quadratic A =
      ∑ r, A r p • (create r * annihilate q) - ∑ r, A q r • (create p * annihilate r) := by
  rw [← mul_assoc, quadratic_mul_create, mul_assoc (create p), annihilate_mul_quadratic, mul_add,
    add_mul, Matrix.sum_mul, Matrix.mul_sum, mul_assoc]
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  abel

theorem quadratic_sum {κ : Type*} (s : Finset κ) (A : κ → Matrix ι ι ℂ) :
    quadratic (∑ k ∈ s, A k) = ∑ k ∈ s, quadratic (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadratic]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp [quadratic,
      add_smul, Finset.sum_add_distrib]

theorem quadratic_add (A B : Matrix ι ι ℂ) : quadratic (A + B) = quadratic A + quadratic B := by
  simp only [quadratic, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem quadratic_sub (A B : Matrix ι ι ℂ) : quadratic (A - B) = quadratic A - quadratic B := by
  simp only [quadratic, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem quadratic_smul (c : ℂ) (A : Matrix ι ι ℂ) : quadratic (c • A) = c • quadratic A := by
  simp only [quadratic, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- **Second quantization is a homomorphism of commutators.** -/
theorem quadratic_lie (A B : Matrix ι ι ℂ) :
    ⁅quadratic A, quadratic B⁆ = quadratic ⁅A, B⁆ := by
  have h1 : ⁅quadratic A, quadratic B⁆ = ∑ p, ∑ q, B p q •
      (quadratic A * (create p * annihilate q) - create p * annihilate q * quadratic A) := by
    rw [Ring.lie_def]
    conv_lhs => rw [quadratic.eq_def B]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
      Finset.sum_sub_distrib]
  have h2 : ∑ p, ∑ q, B p q • ∑ r, A r p • (create r * annihilate q) = quadratic (A * B) := by
    simp only [quadratic, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by rw [mul_comm]
  have h3 : ∑ p, ∑ q, B p q • ∑ r, A q r • (create p * annihilate r) = quadratic (B * A) := by
    simp only [quadratic, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
  rw [h1, Ring.lie_def, quadratic_sub, ← h2, ← h3]
  simp only [quadratic_mul_pair, smul_sub, Finset.sum_sub_distrib]

end MazurDual
