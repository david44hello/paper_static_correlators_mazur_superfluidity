/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Fock.Basic

/-!
# Exponentials of quadratic fermion operators

The exponential of a quadratic operator acts on the creation operators through the exponential of
the one-particle matrix. The trace of a product of such exponentials is a determinant.
-/

@[expose] public section

open Matrix NormedSpace
open scoped Nat Kronecker Polynomial

namespace MazurDual

theorem hasSum_exp_apply {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (a b : n) :
    HasSum (fun k : ℕ => ((k ! : ℂ)⁻¹) * (A ^ k) a b) (NormedSpace.exp A a b) := by
  letI : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  exact Pi.hasSum.1 (Pi.hasSum.1 h a) b

section Intertwining

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem pow_mul_intertwine {X : Matrix m m ℂ} {Y : Matrix n n ℂ} {C : Matrix m n ℂ}
    (h : X * C = C * Y) (k : ℕ) : X ^ k * C = C * Y ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      ← pow_succ]

/-- If `C` intertwines two matrices, then it intertwines their exponentials. -/
theorem exp_mul_intertwine {X : Matrix m m ℂ} {Y : Matrix n n ℂ} {C : Matrix m n ℂ}
    (h : X * C = C * Y) : exp X * C = C * exp Y := by
  ext a b
  have h1 : HasSum (fun k : ℕ => ∑ c, ((k ! : ℂ)⁻¹ * (X ^ k) a c) * C c b)
      (∑ c, exp X a c * C c b) :=
    hasSum_sum fun c _ => (hasSum_exp_apply X a c).mul_right _
  have h2 : HasSum (fun k : ℕ => ∑ c, C a c * ((k ! : ℂ)⁻¹ * (Y ^ k) c b))
      (∑ c, C a c * exp Y c b) :=
    hasSum_sum fun c _ => (hasSum_exp_apply Y c b).mul_left _
  have h3 : (fun k : ℕ => ∑ c, ((k ! : ℂ)⁻¹ * (X ^ k) a c) * C c b)
      = fun k : ℕ => ∑ c, C a c * ((k ! : ℂ)⁻¹ * (Y ^ k) c b) := by
    funext k
    have h4 := congrFun (congrFun (pow_mul_intertwine h k) a) b
    rw [Matrix.mul_apply, Matrix.mul_apply] at h4
    simp only [mul_assoc, mul_left_comm (C a _), ← Finset.mul_sum, h4]
  rw [h3] at h1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact h1.unique h2

theorem kronecker_one_pow (A : Matrix m m ℂ) (k : ℕ) :
    (A ⊗ₖ (1 : Matrix n n ℂ)) ^ k = (A ^ k) ⊗ₖ (1 : Matrix n n ℂ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← mul_kronecker_mul, one_mul, ← pow_succ]

theorem one_kronecker_pow (A : Matrix n n ℂ) (k : ℕ) :
    ((1 : Matrix m m ℂ) ⊗ₖ A) ^ k = (1 : Matrix m m ℂ) ⊗ₖ (A ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← mul_kronecker_mul, one_mul, ← pow_succ]

theorem exp_kronecker_one (A : Matrix m m ℂ) :
    exp (A ⊗ₖ (1 : Matrix n n ℂ)) = exp A ⊗ₖ (1 : Matrix n n ℂ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  have h1 := hasSum_exp_apply (A ⊗ₖ (1 : Matrix n n ℂ)) (a, b) (c, d)
  simp only [kronecker_one_pow, kronecker_apply, ← mul_assoc] at h1
  rw [kronecker_apply]
  exact h1.unique ((hasSum_exp_apply A a c).mul_right _)

theorem exp_one_kronecker (A : Matrix n n ℂ) :
    exp ((1 : Matrix m m ℂ) ⊗ₖ A) = (1 : Matrix m m ℂ) ⊗ₖ exp A := by
  ext ⟨a, b⟩ ⟨c, d⟩
  have h1 := hasSum_exp_apply ((1 : Matrix m m ℂ) ⊗ₖ A) (a, b) (c, d)
  simp only [one_kronecker_pow, kronecker_apply, mul_left_comm _ ((1 : Matrix m m ℂ) a c)] at h1
  rw [kronecker_apply]
  exact h1.unique ((hasSum_exp_apply A b d).mul_left _)

end Intertwining

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Quadratic

/-- The creation operators anticommute. -/
theorem create_anticomm (i j : ι) : create i * create j + create j * create i = 0 := by
  have h := congrArg conjTranspose (annihilate_anticomm j i)
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_zero] at h
  exact h

theorem create_mul_annihilate_mul_create (p r q : ι) :
    create p * annihilate r * create q
      = create q * (create p * annihilate r) + if r = q then create p else 0 := by
  have h1 := eq_sub_of_add_eq (annihilate_create r q)
  have h2 := eq_neg_of_add_eq_zero_left (create_anticomm p q)
  rw [Matrix.mul_assoc, h1, Matrix.mul_sub, ← Matrix.mul_assoc, h2, Matrix.neg_mul, sub_neg_eq_add,
    add_comm, Matrix.mul_assoc]
  congr 1
  split_ifs <;> simp

/-- The commutator of a quadratic operator with a creation operator. -/
theorem quadratic_mul_create (A : Matrix ι ι ℂ) (q : ι) :
    quadratic A * create q = create q * quadratic A + ∑ p, A p q • create p := by
  unfold quadratic
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    create_mul_annihilate_mul_create, smul_add, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  simp

theorem quadratic_conjTranspose (A : Matrix ι ι ℂ) : (quadratic A)ᴴ = quadratic Aᴴ := by
  unfold quadratic create
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_apply]
  exact Finset.sum_comm

theorem quadratic_neg (A : Matrix ι ι ℂ) : quadratic (-A) = -quadratic A := by
  unfold quadratic
  simp only [Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib]

/-- The row of all creation operators, as one rectangular matrix. -/
def createRow (ι : Type*) [Fintype ι] [LinearOrder ι] :
    Matrix (Config ι) (ι × Config ι) ℂ := fun s x => create x.1 s x.2

theorem quadratic_mul_createRow (A : Matrix ι ι ℂ) :
    quadratic A * createRow ι
      = createRow ι * (A ⊗ₖ (1 : Op ι) + (1 : Matrix ι ι ℂ) ⊗ₖ quadratic A) := by
  ext s ⟨q, t⟩
  have h1 : (quadratic A * createRow ι) s (q, t)
      = (quadratic A * create q) s t := rfl
  rw [h1, quadratic_mul_create, Matrix.mul_add, Matrix.add_apply, Matrix.add_apply, add_comm]
  congr 1
  · simp only [Matrix.mul_apply, Fintype.sum_prod_type, createRow, kronecker_apply,
      Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [mul_comm]
  · simp only [Matrix.mul_apply, Fintype.sum_prod_type, createRow, kronecker_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single q (fun p _ hp => by simp [hp]) (by simp)]
    simp

/-- The exponential of a quadratic operator moves past a creation operator through the exponential
of the one-particle matrix. -/
theorem exp_quadratic_create (A : Matrix ι ι ℂ) (q : ι) :
    exp (quadratic A) * create q = ∑ p, (exp A) p q • (create p * exp (quadratic A)) := by
  have hc : Commute (A ⊗ₖ (1 : Op ι)) ((1 : Matrix ι ι ℂ) ⊗ₖ quadratic A) := by
    unfold Commute SemiconjBy
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]
  have h := exp_mul_intertwine (quadratic_mul_createRow A)
  rw [Matrix.exp_add_of_commute _ _ hc, exp_kronecker_one, exp_one_kronecker,
    ← mul_kronecker_mul, one_mul, mul_one] at h
  ext s t
  have h1 := congrFun (congrFun h s) (q, t)
  have h2 : (exp (quadratic A) * createRow ι) s (q, t)
      = (exp (quadratic A) * create q) s t := rfl
  rw [h2] at h1
  rw [h1, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [kronecker_apply]
  exact mul_left_comm _ _ _

theorem annihilate_mulVec_vacuum (i : ι) : annihilate i *ᵥ (vacuum : Config ι → ℂ) = 0 := by
  ext s
  unfold vacuum
  rw [mulVec_single_one, col_apply, Pi.zero_apply]
  unfold annihilate tensor
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [lt_irrefl, ite_false, ite_true]
  generalize s i = x
  fin_cases x <;> simp [lower]

theorem quadratic_mulVec_vacuum (A : Matrix ι ι ℂ) :
    quadratic A *ᵥ (vacuum : Config ι → ℂ) = 0 := by
  unfold quadratic
  simp only [sum_mulVec, smul_mulVec, ← mulVec_mulVec, annihilate_mulVec_vacuum, mulVec_zero,
    smul_zero, Finset.sum_const_zero]

/-- The exponential of a quadratic operator fixes the state without particles. -/
theorem exp_quadratic_mulVec_vacuum (A : Matrix ι ι ℂ) :
    exp (quadratic A) *ᵥ (vacuum : Config ι → ℂ) = vacuum := by
  let C : Matrix (Config ι) Unit ℂ := fun s _ => vacuum s
  have h : quadratic A * C = C * (0 : Matrix Unit Unit ℂ) := by
    rw [Matrix.mul_zero]
    ext s x
    exact congrFun (quadratic_mulVec_vacuum A) s
  have h1 := exp_mul_intertwine h
  rw [NormedSpace.exp_zero, Matrix.mul_one] at h1
  ext s
  exact congrFun (congrFun h1 s) ()

end Quadratic

section Unitary

open scoped Matrix.Norms.L2Operator in
/-- Every unitary matrix is the exponential of a skew-Hermitian matrix. -/
theorem exists_skew_exp {n : Type*} [Fintype n] [DecidableEq n] {u : Matrix n n ℂ}
    (hu : u ∈ unitaryGroup n ℂ) : ∃ X : Matrix n n ℂ, Xᴴ = -X ∧ exp X = u := by
  have hn : IsStarNormal u :=
    ⟨(Unitary.star_mul_self_of_mem hu).trans (Unitary.mul_star_self_of_mem hu).symm⟩
  have hs : ∀ z ∈ spectrum ℂ u, ‖z‖ = 1 := fun z hz => by
    simpa using spectrum.subset_circle_of_unitary (𝕜 := ℂ) hu hz
  have hc : ∀ f : ℂ → ℂ, ContinuousOn f (spectrum ℂ u) := fun f =>
    (Matrix.finite_spectrum u).continuousOn f
  refine ⟨cfc Complex.log u, ?_, ?_⟩
  · change star (cfc Complex.log u) = _
    rw [← cfc_star, ← cfc_neg]
    refine cfc_congr fun z hz => ?_
    apply Complex.ext <;> simp [Complex.log_re, hs z hz]
  · rw [← CFC.complex_exp_eq_normedSpace_exp (cfc_predicate _ u),
      ← cfc_comp Complex.exp Complex.log u hn Complex.continuous_exp.continuousOn (hc _)]
    conv_rhs => rw [← cfc_id ℂ u]
    refine cfc_congr fun z hz => ?_
    have hz0 : z ≠ 0 := fun h => by simpa [h] using hs z hz
    exact Complex.exp_log hz0

/-- Every unitary one-particle matrix is implemented on the Fock space by a unitary operator, the
exponential of a skew-Hermitian quadratic operator. -/
theorem exists_second_quantization {u : Matrix ι ι ℂ} (hu : u ∈ unitaryGroup ι ℂ) :
    ∃ G ∈ unitaryGroup (Config ι) ℂ, (∀ i, Gᴴ * annihilate i * G = ∑ p, u i p • annihilate p) ∧
      ∃ X : Matrix ι ι ℂ, Xᴴ = -X ∧ exp X = u ∧ G = exp (quadratic X) := by
  obtain ⟨X, hX, hXu⟩ := exists_skew_exp hu
  have h1 : (exp (quadratic X))ᴴ = exp (-quadratic X) := by
    rw [← Matrix.exp_conjTranspose, quadratic_conjTranspose, hX, quadratic_neg]
  have h2 : exp (quadratic X) * (exp (quadratic X))ᴴ = 1 := by
    rw [h1, ← Matrix.exp_add_of_commute _ _ (Commute.refl (quadratic X)).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  have hG : exp (quadratic X) ∈ unitaryGroup (Config ι) ℂ := mem_unitaryGroup_iff.2 h2
  have h3 : (exp (quadratic X))ᴴ * exp (quadratic X) = 1 := mem_unitaryGroup_iff'.1 hG
  refine ⟨exp (quadratic X), hG, fun i => ?_, X, hX, hXu, rfl⟩
  have h4 : ∀ q, annihilate q * (exp (quadratic X))ᴴ
      = ∑ p, star (u p q) • ((exp (quadratic X))ᴴ * annihilate p) := fun q => by
    have h5 := congrArg conjTranspose (exp_quadratic_create X q)
    rw [hXu, conjTranspose_mul, conjTranspose_sum] at h5
    simp only [conjTranspose_smul, conjTranspose_mul, create, conjTranspose_conjTranspose] at h5
    exact h5
  have h6 : ∀ q, annihilate q
      = ∑ p, star (u p q) • ((exp (quadratic X))ᴴ * annihilate p * exp (quadratic X)) := fun q => by
    have h7 := congrArg (· * exp (quadratic X)) (h4 q)
    simpa only [Matrix.mul_assoc, h3, Matrix.mul_one, Matrix.sum_mul, Matrix.smul_mul] using h7
  have h8 : ∀ p, ∑ q, u i q * star (u p q) = if i = p then 1 else 0 := fun p => by
    have h9 := congrFun (congrFun (mem_unitaryGroup_iff.1 hu) i) p
    rwa [Matrix.mul_apply, Matrix.one_apply] at h9
  calc (exp (quadratic X))ᴴ * annihilate i * exp (quadratic X)
      = ∑ p, (∑ q, u i q * star (u p q)) •
          ((exp (quadratic X))ᴴ * annihilate p * exp (quadratic X)) := by
        simp only [h8, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
    _ = ∑ q, u i q • annihilate q := by
        simp only [Finset.sum_smul, mul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.smul_sum, ← h6 q]

end Unitary

end MazurDual
