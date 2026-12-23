/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.LatticeDefs

/-!
# Fermion operators and their relations
-/

@[expose] public section

open Matrix

namespace MazurDual

section Tensor

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem tensor_mul (a b : V → Matrix (Fin 2) (Fin 2) ℂ) :
    tensor a * tensor b = tensor fun i => a i * b i := by
  ext s t
  simp only [Matrix.mul_apply, tensor]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun x _ => Finset.prod_mul_distrib.symm

omit [DecidableEq V] in
theorem tensor_one : tensor (fun _ : V => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext s t
  simp only [tensor, Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one, funext_iff,
    Finset.mem_univ, true_implies]

omit [DecidableEq V] in
theorem tensor_conjTranspose (a : V → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensor a)ᴴ = tensor fun i => (a i)ᴴ := by
  ext s t
  simp [tensor, Matrix.conjTranspose_apply]

end Tensor

noncomputable section

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The basis state without particles. -/
def vacuum : Config ι → ℂ := Pi.single (fun _ => 0) 1

end

section Relations

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem create_eq (i : ι) : create i
    = tensor fun j => if j < i then signZ else if j = i then lowerᴴ else 1 := by
  unfold create annihilate
  rw [tensor_conjTranspose]
  congr 1
  funext j
  split_ifs
  · ext a b; fin_cases a <;> fin_cases b <;> simp [signZ]
  · rfl
  · simp

theorem signZ_sq : signZ * signZ = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [signZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem signZ_lower : signZ * lower = lower := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [signZ, lower, Matrix.mul_apply, Fin.sum_univ_two]

theorem lower_signZ : lower * signZ = -lower := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [signZ, lower, Matrix.mul_apply, Fin.sum_univ_two]

theorem signZ_raise : signZ * lowerᴴ = -lowerᴴ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [signZ, lower, Matrix.mul_apply, Fin.sum_univ_two]

theorem raise_signZ : lowerᴴ * signZ = lowerᴴ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [signZ, lower, Matrix.mul_apply, Fin.sum_univ_two]

theorem lower_sq : lower * lower = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [lower, Matrix.mul_apply, Fin.sum_univ_two]

theorem lower_raise : lower * lowerᴴ + lowerᴴ * lower = 1 := by
  ext a b
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [conjTranspose_apply]
  fin_cases a <;> fin_cases b <;> simp [lower]

/-- A sign in one factor of a tensor product is a sign of the product. -/
theorem tensor_neg {a b : ι → Matrix (Fin 2) (Fin 2) ℂ} (i : ι) (hi : a i = -b i)
    (h : ∀ j, j ≠ i → a j = b j) : tensor a = -tensor b := by
  ext s t
  rw [Matrix.neg_apply]
  unfold tensor
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => b j (s j) (t j)) (Finset.mem_univ i), hi,
    Matrix.neg_apply, neg_mul]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [h j (Finset.ne_of_mem_erase hj)]

theorem tensor_zero {a : ι → Matrix (Fin 2) (Fin 2) ℂ} (i : ι) (hi : a i = 0) : tensor a = 0 := by
  ext s t
  unfold tensor
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; rfl)]
  rfl

theorem tensor_add {a b c : ι → Matrix (Fin 2) (Fin 2) ℂ} (i : ι) (hi : c i = a i + b i)
    (ha : ∀ j, j ≠ i → a j = c j) (hb : ∀ j, j ≠ i → b j = c j) :
    tensor a + tensor b = tensor c := by
  ext s t
  rw [Matrix.add_apply]
  unfold tensor
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => b j (s j) (t j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => c j (s j) (t j)) (Finset.mem_univ i), hi,
    Matrix.add_apply, add_mul]
  congr 2
  · exact Finset.prod_congr rfl fun j hj => by rw [ha j (Finset.ne_of_mem_erase hj)]
  · exact Finset.prod_congr rfl fun j hj => by rw [hb j (Finset.ne_of_mem_erase hj)]

theorem annihilate_anticomm_lt {i j : ι} (h : i < j) :
    annihilate i * annihilate j = -(annihilate j * annihilate i) := by
  unfold annihilate
  rw [tensor_mul, tensor_mul]
  refine tensor_neg i ?_ fun k hk => ?_
  · simp [h, lower_signZ, signZ_lower]
  · rcases lt_trichotomy k i with h1 | h1 | h1
    · simp [h1, h1.trans h]
    · exact absurd h1 hk
    · simp [h1.not_gt, h1.ne']

/-- The annihilation operators anticommute. -/
theorem annihilate_anticomm (i j : ι) :
    annihilate i * annihilate j + annihilate j * annihilate i = 0 := by
  rcases lt_trichotomy i j with h | h | h
  · rw [annihilate_anticomm_lt h, neg_add_cancel]
  · subst h
    have h1 : annihilate i * annihilate i = 0 := by
      unfold annihilate
      rw [tensor_mul]
      exact tensor_zero i (by simp [lower_sq])
    rw [h1, add_zero]
  · rw [annihilate_anticomm_lt h, add_neg_cancel]

theorem annihilate_create_lt {i j : ι} (h : i < j) :
    annihilate i * create j = -(create j * annihilate i) := by
  rw [create_eq]
  unfold annihilate
  rw [tensor_mul, tensor_mul]
  refine tensor_neg i ?_ fun k hk => ?_
  · simp [h, lower_signZ, signZ_lower]
  · rcases lt_trichotomy k i with h1 | h1 | h1
    · simp [h1, h1.trans h]
    · exact absurd h1 hk
    · simp [h1.not_gt, h1.ne']

/-- The canonical anticommutation relations between annihilation and creation operators. -/
theorem annihilate_create (i j : ι) :
    annihilate i * create j + create j * annihilate i = if i = j then 1 else 0 := by
  rcases lt_trichotomy i j with h | h | h
  · rw [annihilate_create_lt h, neg_add_cancel, ite_eq_right h.ne]
  · subst h
    rw [ite_eq_left rfl, create_eq]
    unfold annihilate
    rw [tensor_mul, tensor_mul, ← tensor_one]
    refine tensor_add i ?_ (fun j hj => ?_) fun j hj => ?_
    · simp [lower_raise]
    · by_cases h1 : j < i <;> simp [h1, hj, signZ_sq]
    · by_cases h1 : j < i <;> simp [h1, hj, signZ_sq]
  · have h1 := congrArg conjTranspose (annihilate_create_lt h)
    rw [conjTranspose_mul, conjTranspose_neg, conjTranspose_mul] at h1
    unfold create at h1 ⊢
    rw [conjTranspose_conjTranspose] at h1
    rw [h1, neg_add_cancel, ite_eq_right h.ne']

end Relations

end MazurDual
