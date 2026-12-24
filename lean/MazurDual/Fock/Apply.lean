/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Fock.Basic

/-!
# The action of fermion operators on occupations

The annihilation operator of a mode maps an occupation of this mode to the same occupation without
it, up to a sign. A hop moves one fermion from one site to another.
-/

@[expose] public section

open Matrix

namespace MazurDual

noncomputable section

section Modes

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The sign of the mode `p` in the occupation `s`: `-1` to the number of fermions below `p`. -/
def modeSign (p : ι) (s : Config ι) : ℂ :=
  ∏ i, if i < p then (if s i = 0 then 1 else -1) else 1

theorem norm_modeSign (p : ι) (s : Config ι) : ‖modeSign p s‖ = 1 := by
  unfold modeSign
  rw [norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  split_ifs <;> simp

/-- The matrix elements of an annihilation operator. -/
theorem annihilate_apply (p : ι) (s t : Config ι) : annihilate p s t =
    if s p = 0 ∧ t = Function.update s p 1 then modeSign p s else 0 := by
  unfold annihilate tensor
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    subst h2
    unfold modeSign
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases lt_trichotomy i p with hi | hi | hi
    · simp only [hi, ite_true, Function.update_of_ne hi.ne]
      generalize s i = y
      fin_cases y <;> simp [signZ]
    · subst hi
      simp [h1, lower]
    · simp only [hi.not_gt, hi.ne', ite_false, Function.update_of_ne hi.ne', one_apply_eq]
  · by_contra h0
    refine h ?_
    have h1 : ∀ i, (if i < p then signZ else if i = p then lower else 1) (s i) (t i) ≠ 0 :=
      fun i => Finset.prod_ne_zero_iff.1 h0 i (Finset.mem_univ i)
    have hp : s p = 0 ∧ t p = 1 := by
      have h2 := h1 p
      simp only [lt_irrefl, ite_false, ite_true] at h2
      revert h2
      generalize s p = y
      generalize t p = z
      fin_cases y <;> fin_cases z <;> simp [lower]
    refine ⟨hp.1, funext fun i => ?_⟩
    by_cases hi : i = p
    · subst hi
      simp [hp.2]
    · rw [Function.update_of_ne hi]
      have h2 := h1 i
      revert h2
      generalize s i = y
      generalize t i = z
      by_cases h3 : i < p
      · simp only [h3, ite_true]
        fin_cases y <;> fin_cases z <;> simp [signZ]
      · simp only [h3, hi, ite_false]
        fin_cases y <;> fin_cases z <;> simp

theorem annihilate_mulVec (p : ι) (φ : Config ι → ℂ) (s : Config ι) : (annihilate p *ᵥ φ) s =
    if s p = 0 then modeSign p s * φ (Function.update s p 1) else 0 := by
  unfold mulVec dotProduct
  by_cases h : s p = 0 <;> simp [annihilate_apply, h]

omit [Fintype ι] in
theorem eq_update_iff (p : ι) (s t : Config ι) :
    (t p = 0 ∧ s = Function.update t p 1) ↔ (s p = 1 ∧ t = Function.update s p 0) := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨by simp, by rw [Function.update_idem, ← h, Function.update_eq_self]⟩
  · rintro ⟨h, rfl⟩
    exact ⟨by simp, by rw [Function.update_idem, ← h, Function.update_eq_self]⟩

/-- The matrix elements of a creation operator. -/
theorem create_apply (p : ι) (s t : Config ι) : create p s t =
    if s p = 1 ∧ t = Function.update s p 0 then star (modeSign p t) else 0 := by
  unfold create
  rw [conjTranspose_apply, annihilate_apply]
  simp only [eq_update_iff p s t]
  split_ifs
  · rfl
  · exact star_zero ℂ

theorem create_mulVec (p : ι) (φ : Config ι → ℂ) (s : Config ι) : (create p *ᵥ φ) s =
    if s p = 1 then star (modeSign p (Function.update s p 0)) * φ (Function.update s p 0)
      else 0 := by
  unfold mulVec dotProduct
  by_cases h : s p = 1 <;> simp [create_apply, h]

theorem fin_two_ne_zero {y : Fin 2} : ¬ y = 0 ↔ y = 1 := by
  fin_cases y <;> simp

theorem fin_two_ne_one {y : Fin 2} : ¬ y = 1 ↔ y = 0 := by
  fin_cases y <;> simp

/-- Change the occupation of the mode `p`. -/
def flipMode (p : ι) : Equiv.Perm (Config ι) :=
  Function.Involutive.toPerm (fun s => Function.update s p (1 - s p)) fun s => by
    simp

omit [Fintype ι] in
theorem flipMode_apply (p : ι) (s : Config ι) :
    flipMode p s = Function.update s p (1 - s p) := rfl

/-- The occupations with an empty mode `p` correspond to those with an occupied mode `p`. -/
theorem sum_update_one (p : ι) (F : Config ι → ℝ) :
    ∑ s, (if s p = 0 then F (Function.update s p 1) else 0) = ∑ s, if s p = 1 then F s else 0 := by
  rw [← Equiv.sum_comp (flipMode p) fun s => if s p = 1 then F s else 0]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [flipMode_apply, Function.update_self]
  by_cases h : s p = 0
  · simp [h]
  · have h1 := fin_two_ne_zero.1 h
    simp [h1]

theorem sum_update_zero (p : ι) (F : Config ι → ℝ) :
    ∑ s, (if s p = 1 then F (Function.update s p 0) else 0) = ∑ s, if s p = 0 then F s else 0 := by
  rw [← Equiv.sum_comp (flipMode p) fun s => if s p = 0 then F s else 0]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [flipMode_apply, Function.update_self]
  by_cases h : s p = 0
  · simp [h]
  · have h1 := fin_two_ne_zero.1 h
    simp [h1]

theorem norm_sq_annihilate_mulVec (p : ι) (φ : Config ι → ℂ) (s : Config ι) :
    ‖(annihilate p *ᵥ φ) s‖ ^ 2 =
      if s p = 0 then ‖φ (Function.update s p 1)‖ ^ 2 else 0 := by
  rw [annihilate_mulVec]
  split_ifs
  · rw [norm_mul, norm_modeSign, one_mul]
  · simp

theorem norm_sq_create_mulVec (p : ι) (φ : Config ι → ℂ) (s : Config ι) :
    ‖(create p *ᵥ φ) s‖ ^ 2 =
      if s p = 1 then ‖φ (Function.update s p 0)‖ ^ 2 else 0 := by
  rw [create_mulVec]
  split_ifs
  · rw [norm_mul, norm_star, norm_modeSign, one_mul]
  · simp

/-- The norm of a state after one fermion went from `p` to `q`. -/
theorem sum_norm_sq_create_annihilate {p q : ι} (h : p ≠ q) (φ : Config ι → ℂ) :
    ∑ s, ‖((create q * annihilate p) *ᵥ φ) s‖ ^ 2 =
      ∑ s, if s p = 1 ∧ s q = 0 then ‖φ s‖ ^ 2 else 0 := by
  simp only [← mulVec_mulVec, norm_sq_create_mulVec]
  rw [sum_update_zero q fun s => ‖(annihilate p *ᵥ φ) s‖ ^ 2]
  simp only [norm_sq_annihilate_mulVec]
  have h1 := sum_update_one p fun s => if s q = 0 then ‖φ s‖ ^ 2 else 0
  simp only [Function.update_of_ne h.symm] at h1
  calc _ = ∑ s : Config ι, (if s p = 0 then
        (if s q = 0 then ‖φ (Function.update s p 1)‖ ^ 2 else 0) else 0) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> rfl
    _ = _ := by
        rw [h1]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [ite_and]

/-- The operator `c_q† c_p` connects two occupations that arise from the same occupation by adding
one fermion to the empty mode `q` or `p`. -/
theorem exists_of_create_annihilate {p q : ι} {s s' : Config ι}
    (h : (create q * annihilate p) s s' ≠ 0) : ∃ u : Config ι, u q = 0 ∧ u p = 0 ∧
      s = Function.update u q 1 ∧ s' = Function.update u p 1 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [create_apply, annihilate_apply] at hu
  have h1 := left_ne_zero_of_mul hu
  have h2 := right_ne_zero_of_mul hu
  have h3 : s q = 1 ∧ u = Function.update s q 0 := by
    by_contra h4
    exact h1 (ite_eq_right h4)
  have h5 : u p = 0 ∧ s' = Function.update u p 1 := by
    by_contra h4
    exact h2 (ite_eq_right h4)
  have h6 := (eq_update_iff q s u).2 h3
  exact ⟨u, h6.1, h5.1, h6.2, h5.2⟩

/-- The occupation number operator of a mode. -/
theorem create_mul_annihilate_self (p : ι) :
    create p * annihilate p = diagonal fun s : Config ι => (((s p : ℕ) : ℝ) : ℂ) := by
  ext s t
  have h : (create p * annihilate p) s t = (create p *ᵥ fun u => annihilate p u t) s := rfl
  rw [h, create_mulVec, annihilate_apply, Function.update_self, Function.update_idem,
    diagonal_apply]
  by_cases h1 : s p = 1
  · have h2 : Function.update s p 1 = s := by rw [← h1, Function.update_eq_self]
    have h3 : (starRingEnd ℂ) (modeSign p (Function.update s p 0)) *
        modeSign p (Function.update s p 0) = 1 := by
      rw [Complex.conj_mul', norm_modeSign]
      simp
    by_cases h4 : s = t
    · subst h4
      simp [h1, h2, h3]
    · simp [h1, h2, h4, Ne.symm h4]
  · have h2 := fin_two_ne_one.1 h1
    simp [h2]

end Modes

section Sites

variable {Λ : Type*} [Fintype Λ] [LinearOrder Λ]

omit [Fintype Λ] [LinearOrder Λ] in
theorem siteNumber_le_two (s : Config (Λ ×ₗ Fin 2)) (i : Λ) : siteNumber s i ≤ 2 := by
  unfold siteNumber
  have h1 := (s (toLex (i, 0))).isLt
  have h2 := (s (toLex (i, 1))).isLt
  omega

omit [Fintype Λ] in
/-- One more fermion at the site `i`. -/
theorem siteNumber_update {u : Config (Λ ×ₗ Fin 2)} {i : Λ} {σ : Fin 2} (h : u (toLex (i, σ)) = 0) :
    siteNumber (Function.update u (toLex (i, σ)) 1) = siteNumber u + Pi.single i 1 := by
  funext j
  unfold siteNumber
  by_cases hj : j = i
  · subst hj
    rw [Pi.add_apply, Pi.single_eq_same]
    fin_cases σ
    · have h0 : u (toLex (j, 0)) = 0 := h
      simp [h0]
      omega
    · have h0 : u (toLex (j, 1)) = 0 := h
      simp [h0]
  · simp [hj]

/-- A hop moves one fermion from the first to the second site of the bond. -/
theorem exists_of_hop {b : Λ × Λ} {s s' : Config (Λ ×ₗ Fin 2)} (h : hop b s s' ≠ 0) :
    ∃ m : Λ → ℕ, siteNumber s = m + Pi.single b.2 1 ∧ siteNumber s' = m + Pi.single b.1 1 := by
  unfold hop at h
  rw [Matrix.sum_apply] at h
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨u, h1, h2, h3, h4⟩ := exists_of_create_annihilate hσ
  exact ⟨siteNumber u, by rw [h3, siteNumber_update h1], by rw [h4, siteNumber_update h2]⟩

/-- The adjoint of a hop is the hop along the reversed bond. -/
theorem hop_conjTranspose (b : Λ × Λ) : (hop b)ᴴ = hop b.swap := by
  unfold hop create
  simp only [conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, Prod.fst_swap,
    Prod.snd_swap]

/-- The number of fermions at a site as an operator. -/
theorem hop_self (i : Λ) :
    hop (i, i) = diagonal fun s : Config (Λ ×ₗ Fin 2) => (siteNumber s i : ℂ) := by
  unfold hop
  simp only [create_mul_annihilate_self, Fin.sum_univ_two, diagonal_add]
  congr 1
  funext s
  unfold siteNumber
  push_cast
  rfl

omit [Fintype Λ] [LinearOrder Λ] in
/-- The sum over both spins of the occupations of a site. -/
theorem sum_spin_occupied (s : Config (Λ ×ₗ Fin 2)) (i : Λ) :
    ∑ σ : Fin 2, (if s (toLex (i, σ)) = 1 then (1 : ℝ) else 0) = siteNumber s i := by
  unfold siteNumber
  rw [Fin.sum_univ_two]
  generalize s (toLex (i, 0)) = y
  generalize s (toLex (i, 1)) = z
  fin_cases y <;> fin_cases z <;> norm_num

omit [Fintype Λ] [LinearOrder Λ] in
theorem sum_spin_empty (s : Config (Λ ×ₗ Fin 2)) (i : Λ) :
    ∑ σ : Fin 2, (if s (toLex (i, σ)) = 0 then (1 : ℝ) else 0) = 2 - siteNumber s i := by
  unfold siteNumber
  rw [Fin.sum_univ_two]
  generalize s (toLex (i, 0)) = y
  generalize s (toLex (i, 1)) = z
  fin_cases y <;> fin_cases z <;> norm_num

end Sites

end

end MazurDual
