/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Defs

/-!
# Matrix elements in an eigenbasis
-/

@[expose] public section

open Matrix

namespace MazurDual

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace EigenBasis

variable {H : Matrix n n ℂ} (e : EigenBasis H)

theorem star_mul_vec : e.vecᴴ * e.vec = 1 := mem_unitaryGroup_iff'.1 e.vec_mem

theorem vec_mul_star : e.vec * e.vecᴴ = 1 := mem_unitaryGroup_iff.1 e.vec_mem

theorem inv_vec : e.vec⁻¹ = e.vecᴴ := inv_eq_right_inv e.vec_mul_star

theorem isUnit_vec : IsUnit e.vec := IsUnit.of_mul_eq_one _ e.vec_mul_star

/-- Every Hermitian matrix has an orthonormal eigenbasis. -/
noncomputable def ofHermitian (hH : H.IsHermitian) : EigenBasis H where
  energy := hH.eigenvalues
  vec := hH.eigenvectorUnitary
  vec_mem := hH.eigenvectorUnitary.2
  mul_vec := by
    have h : H = (hH.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i => (hH.eigenvalues i : ℂ)) * (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ :=
      hH.spectral_theorem
    have hu : (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * hH.eigenvectorUnitary = 1 :=
      mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
    generalize (hH.eigenvectorUnitary : Matrix n n ℂ) = U at h hu ⊢
    generalize hH.eigenvalues = d at h ⊢
    rw [h, mul_assoc, hu, mul_one]

theorem eq_conj : H = e.vec * diagonal (fun i => (e.energy i : ℂ)) * e.vecᴴ := by
  rw [← e.mul_vec, mul_assoc, e.vec_mul_star, mul_one]

theorem conj_elem (A : Matrix n n ℂ) : e.vec * e.elem A * e.vecᴴ = A := by
  unfold elem
  calc e.vec * (e.vecᴴ * A * e.vec) * e.vecᴴ = (e.vec * e.vecᴴ) * A * (e.vec * e.vecᴴ) := by
        simp only [mul_assoc]
    _ = A := by rw [e.vec_mul_star, one_mul, mul_one]

theorem elem_conj (A : Matrix n n ℂ) : e.elem (e.vec * A * e.vecᴴ) = A := by
  unfold elem
  calc e.vecᴴ * (e.vec * A * e.vecᴴ) * e.vec = (e.vecᴴ * e.vec) * A * (e.vecᴴ * e.vec) := by
        simp only [mul_assoc]
    _ = A := by rw [e.star_mul_vec, one_mul, mul_one]

theorem elem_mul (A B : Matrix n n ℂ) : e.elem (A * B) = e.elem A * e.elem B := by
  unfold elem
  calc e.vecᴴ * (A * B) * e.vec = e.vecᴴ * A * 1 * B * e.vec := by
        simp only [mul_assoc, one_mul]
    _ = _ := by rw [← e.vec_mul_star]; simp only [mul_assoc]

theorem elem_add (A B : Matrix n n ℂ) : e.elem (A + B) = e.elem A + e.elem B := by
  simp only [elem, mul_add, add_mul]

theorem elem_sub (A B : Matrix n n ℂ) : e.elem (A - B) = e.elem A - e.elem B := by
  simp only [elem, mul_sub, sub_mul]

theorem elem_smul (c : ℂ) (A : Matrix n n ℂ) : e.elem (c • A) = c • e.elem A := by
  simp only [elem, mul_smul_comm, smul_mul_assoc]

theorem elem_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ) :
    e.elem (∑ k ∈ s, A k) = ∑ k ∈ s, e.elem (A k) := by
  simp only [elem, Finset.mul_sum, Finset.sum_mul]

theorem elem_one : e.elem 1 = 1 := by rw [elem, mul_one, e.star_mul_vec]

theorem elem_conjTranspose (A : Matrix n n ℂ) : e.elem Aᴴ = (e.elem A)ᴴ := by
  simp only [elem, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]

theorem elem_self : e.elem H = diagonal fun i => (e.energy i : ℂ) := by
  rw [elem, mul_assoc, e.mul_vec, ← mul_assoc, e.star_mul_vec, one_mul]

theorem trace_elem (A : Matrix n n ℂ) : trace (e.elem A) = trace A := by
  rw [elem, trace_mul_comm, ← mul_assoc, e.vec_mul_star, one_mul]

theorem elem_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) : (e.elem A).IsHermitian := by
  rw [IsHermitian, ← elem_conjTranspose, hA.eq]

theorem elem_lie (A B : Matrix n n ℂ) : e.elem ⁅A, B⁆ = ⁅e.elem A, e.elem B⁆ := by
  simp only [Ring.lie_def, elem_sub, elem_mul]

theorem elem_lie_self (A : Matrix n n ℂ) (i j : n) :
    e.elem ⁅H, A⁆ i j = ((e.energy i : ℂ) - e.energy j) * e.elem A i j := by
  rw [elem_lie, elem_self, Ring.lie_def, Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring

theorem exp_smul (t : ℂ) : NormedSpace.exp (t • H) =
    e.vec * diagonal (fun i => Complex.exp (t * e.energy i)) * e.vecᴴ := by
  have h : t • H = e.vec * diagonal (fun i => t * e.energy i) * e.vec⁻¹ := by
    conv_lhs => rw [e.eq_conj]
    rw [e.inv_vec, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [h, exp_conj _ _ e.isUnit_vec, exp_diagonal, e.inv_vec]
  congr 3
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

theorem elem_exp (t : ℝ) : e.elem (NormedSpace.exp ((t : ℂ) • H)) =
    diagonal fun i => (Real.exp (t * e.energy i) : ℂ) := by
  rw [e.exp_smul, e.elem_conj]
  congr 1
  funext i
  push_cast
  rfl

theorem partition_eq (β : ℝ) : partition β H = ∑ i, Real.exp (-β * e.energy i) := by
  have h : -(β : ℂ) • H = ((-β : ℝ) : ℂ) • H := by push_cast; rfl
  rw [partition, h, ← e.trace_elem, e.elem_exp, trace_diagonal, ← Complex.ofReal_sum,
    Complex.ofReal_re]

include e in
theorem partition_pos [Nonempty n] (β : ℝ) : 0 < partition β H := by
  rw [e.partition_eq]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

theorem elem_gibbs (β : ℝ) : e.elem (gibbs β H) = diagonal fun i => (e.prob β i : ℂ) := by
  have h : -(β : ℂ) • H = ((-β : ℝ) : ℂ) • H := by push_cast; rfl
  rw [gibbs, elem_smul, h, e.elem_exp, e.partition_eq]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, prob]
    push_cast
    ring
  · simp [hij]

theorem prob_pos (β : ℝ) (i : n) : 0 < e.prob β i :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨i, Finset.mem_univ i⟩)

theorem sum_prob [Nonempty n] (β : ℝ) : ∑ i, e.prob β i = 1 := by
  simp only [prob, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty).ne'

/-- The expectation value in a state that is diagonal in the eigenbasis. -/
theorem expect_eq {ρ : Matrix n n ℂ} {p : n → ℝ} (hρ : e.elem ρ = diagonal fun i => (p i : ℂ))
    (A : Matrix n n ℂ) : expect ρ A = ∑ i, (p i : ℂ) * e.elem A i i := by
  rw [expect, ← e.trace_elem, elem_mul, hρ, trace]
  simp [diagonal_mul]


theorem prob_congr {β : ℝ} {i j : n} (h : e.energy i = e.energy j) :
    e.prob β i = e.prob β j := by rw [prob, prob, h]

/-- The weight of a pair of levels in the inner product of Bogoliubov, Kubo and Mori:
`(p i - p j) / (E j - E i)` between different energies and `β p i` between equal ones. -/
noncomputable def kernel (β : ℝ) (i j : n) : ℝ :=
  if e.energy i = e.energy j then β * e.prob β i else
    (e.prob β i - e.prob β j) / (e.energy j - e.energy i)

theorem kernel_mul (β : ℝ) (i j : n) :
    e.kernel β i j * (e.energy j - e.energy i) = e.prob β i - e.prob β j := by
  rw [kernel]
  split_ifs with h
  · rw [h, sub_self, mul_zero, e.prob_congr h, sub_self]
  · exact div_mul_cancel₀ _ (sub_ne_zero.2 (Ne.symm h))

theorem exp_eq (β : ℝ) (i : n) :
    Real.exp (-β * e.energy i) = partition β H * e.prob β i := by
  have h : 0 < ∑ j, Real.exp (-β * e.energy j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨i, Finset.mem_univ i⟩
  rw [e.partition_eq, prob, mul_div_cancel₀ _ h.ne']

/-- The expectation value of a commutator in a state that is diagonal in the eigenbasis. -/
theorem expect_lie {ρ : Matrix n n ℂ} {p : n → ℝ} (hρ : e.elem ρ = diagonal fun i => (p i : ℂ))
    (A B : Matrix n n ℂ) :
    expect ρ ⁅A, B⁆ = ∑ i, ∑ j, ((p i - p j : ℝ) : ℂ) * (e.elem A i j * e.elem B j i) := by
  have h1 : ∑ i, ∑ j, (p i : ℂ) * (e.elem B i j * e.elem A j i) =
      ∑ i, ∑ j, (p j : ℂ) * (e.elem A i j * e.elem B j i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e.expect_eq hρ]
  simp only [Ring.lie_def, elem_sub, elem_mul, Matrix.sub_apply, Matrix.mul_apply, mul_sub,
      Finset.mul_sum,
    Finset.sum_sub_distrib]
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem elem_groundState : e.elem e.groundState = diagonal fun i => (e.groundProb i : ℂ) := by
  rw [groundState, elem_conj]

end EigenBasis

end MazurDual
