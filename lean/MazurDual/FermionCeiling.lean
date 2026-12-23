/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Fock.Apply

/-!
# The kinetic energy of fermions without doubly occupied sites

In a state without doubly occupied sites a hop along a bond needs an empty site at one end. So the
kinetic energy of a bond is at most the mean number of holes at its two ends.
-/

@[expose] public section

open Matrix

namespace MazurDual

section Twist

variable {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ}

private theorem hasDerivAt_exp_twist (c : ℂ) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => Complex.exp (c * θ)) (c * Complex.exp (c * θ)) θ := by
  have h := ((hasDerivAt_id' θ).ofReal_comp.const_mul c).cexp
  rw [Complex.ofReal_one, mul_one, mul_comm] at h
  exact h

omit [Fintype n] in
private theorem hopHam_entry (T : Fin d → Matrix n n ℂ) (x : Fin d) (t : ℝ) (W : n → ℝ) (θ : ℝ)
    (s s' : n) : hopHam T x t W θ s s' =
      ((∑ a ∈ Finset.univ.erase x, -(t : ℂ) * (T a s s' + (T a)ᴴ s s')) +
        diagonal (fun s => (W s : ℂ)) s s') +
      (-(t : ℂ) * T x s s' * Complex.exp (-Complex.I * θ) +
        -(t : ℂ) * (T x)ᴴ s s' * Complex.exp (Complex.I * θ)) := by
  unfold hopHam
  rw [Matrix.add_apply, Matrix.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have h : ∀ a ∈ Finset.univ.erase x,
      (-(t : ℂ) • (Complex.exp (-Complex.I * (if a = x then θ else 0 : ℝ)) • T a +
        Complex.exp (Complex.I * (if a = x then θ else 0 : ℝ)) • (T a)ᴴ)) s s' =
      -(t : ℂ) * (T a s s' + (T a)ᴴ s s') := fun a ha => by
    simp [Finset.ne_of_mem_erase ha]
  rw [Finset.sum_congr rfl h]
  simp only [ite_true, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

omit [Fintype n] in
/-- The second derivative of the twisted Hamiltonian is `t` times the hops along `x` in both
directions. -/
theorem hopHam_second_deriv (T : Fin d → Matrix n n ℂ) (x : Fin d) (t : ℝ) (W : n → ℝ) :
    diamagnetic (hopHam T x t W) = (t : ℂ) • (T x + (T x)ᴴ) := by
  ext s s'
  unfold diamagnetic
  simp only [hopHam_entry, of_apply]
  generalize ((∑ a ∈ Finset.univ.erase x, -(t : ℂ) * (T a s s' + (T a)ᴴ s s')) +
    diagonal (fun s => (W s : ℂ)) s s') = c₀
  obtain ⟨u, hu⟩ : ∃ u, u = -(t : ℂ) * T x s s' := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = -(t : ℂ) * (T x)ᴴ s s' := ⟨_, rfl⟩
  rw [← hu, ← hv]
  have h1 : (deriv fun θ : ℝ => c₀ + (u * Complex.exp (-Complex.I * θ) +
      v * Complex.exp (Complex.I * θ))) = fun θ : ℝ =>
        u * (-Complex.I * Complex.exp (-Complex.I * θ)) +
          v * (Complex.I * Complex.exp (Complex.I * θ)) := by
    funext θ
    exact ((((hasDerivAt_exp_twist (-Complex.I) θ).const_mul u).add
      ((hasDerivAt_exp_twist Complex.I θ).const_mul v)).const_add c₀).deriv
  have h2 : deriv (fun θ : ℝ => u * (-Complex.I * Complex.exp (-Complex.I * θ)) +
      v * (Complex.I * Complex.exp (Complex.I * θ))) 0 =
        u * (-Complex.I * (-Complex.I * Complex.exp (-Complex.I * (0 : ℝ)))) +
          v * (Complex.I * (Complex.I * Complex.exp (Complex.I * (0 : ℝ)))) :=
    ((((hasDerivAt_exp_twist (-Complex.I) 0).const_mul (-Complex.I)).const_mul u).add
      (((hasDerivAt_exp_twist Complex.I 0).const_mul Complex.I).const_mul v)).deriv
  have h3 : ((t : ℂ) • (T x + (T x)ᴴ)) s s' = (t : ℂ) * (T x s s' + (T x)ᴴ s s') := rfl
  rw [h1, h2, h3, hu, hv]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  linear_combination (-(t : ℂ) * T x s s' - (t : ℂ) * (T x)ᴴ s s') * Complex.I_mul_I

omit [DecidableEq n] in
/-- The mean value of an operator plus its adjoint is twice the real part. -/
theorem re_add_conjTranspose (A : Matrix n n ℂ) (Ψ : n → ℂ) :
    (star Ψ ⬝ᵥ (A + Aᴴ) *ᵥ Ψ).re = 2 * (star Ψ ⬝ᵥ A *ᵥ Ψ).re := by
  have h : star Ψ ⬝ᵥ Aᴴ *ᵥ Ψ = star (star Ψ ⬝ᵥ A *ᵥ Ψ) := by
    rw [dotProduct_mulVec, ← star_mulVec, star_dotProduct]
  rw [add_mulVec, dotProduct_add, h, Complex.add_re, Complex.star_def, Complex.conj_re, two_mul]

end Twist

section Bond

variable {Λ : Type*} [Fintype Λ] [LinearOrder Λ]

theorem star_dotProduct_create_annihilate {ι : Type*} [Fintype ι] [LinearOrder ι] (p q : ι)
    (Ψ : Config ι → ℂ) : star Ψ ⬝ᵥ (create q * annihilate p) *ᵥ Ψ =
      ∑ s, star ((annihilate q *ᵥ Ψ) s) * (annihilate p *ᵥ Ψ) s := by
  rw [← mulVec_mulVec, dotProduct_mulVec, create, ← star_mulVec]
  rfl

omit [Fintype Λ] [LinearOrder Λ] in
theorem holon_nonneg (s : Config (Λ ×ₗ Fin 2)) (i : Λ) : 0 ≤ holon s i := by
  unfold holon
  split_ifs <;> norm_num

/-- Remove one fermion at the site `i` so that the sites `i` and `j` are empty: before, the site `j`
was a hole. -/
theorem sum_spin_annihilate_le {i j : Λ} (h : i ≠ j) (Ψ : Config (Λ ×ₗ Fin 2) → ℂ) :
    ∑ σ : Fin 2, ∑ s, (if siteNumber s i = 0 ∧ siteNumber s j = 0 then
      ‖(annihilate (toLex (i, σ)) *ᵥ Ψ) s‖ ^ 2 else 0) ≤ ∑ s, ‖Ψ s‖ ^ 2 * holon s j := by
  have h1 : ∀ σ : Fin 2, ∑ s, (if siteNumber s i = 0 ∧ siteNumber s j = 0 then
      ‖(annihilate (toLex (i, σ)) *ᵥ Ψ) s‖ ^ 2 else 0) =
      ∑ s, if s (toLex (i, σ)) = 1 then
        (if siteNumber s i = 1 ∧ siteNumber s j = 0 then ‖Ψ s‖ ^ 2 else 0) else 0 := by
    intro σ
    rw [← sum_update_one (toLex (i, σ)) fun s =>
      if siteNumber s i = 1 ∧ siteNumber s j = 0 then ‖Ψ s‖ ^ 2 else 0]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [norm_sq_annihilate_mulVec]
    by_cases h2 : s (toLex (i, σ)) = 0
    · have h3 := siteNumber_update h2
      have hi := congrFun h3 i
      have hj := congrFun h3 j
      rw [Pi.add_apply, Pi.single_eq_same] at hi
      rw [Pi.add_apply, Pi.single_eq_of_ne h.symm, add_zero] at hj
      simp only [h2, ite_true, hi, hj, Nat.add_eq_right]
    · simp [h2]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h5 : siteNumber s i = 1 ∧ siteNumber s j = 0
  · simp only [h5, and_self, ite_true]
    have h6 : ∑ σ : Fin 2, (if s (toLex (i, σ)) = 1 then ‖Ψ s‖ ^ 2 else 0) =
        ‖Ψ s‖ ^ 2 * ∑ σ : Fin 2, (if s (toLex (i, σ)) = 1 then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by rw [mul_ite, mul_one, mul_zero]
    rw [h6, sum_spin_occupied, h5.1, holon, ite_eq_left h5.2, Nat.cast_one]
  · simp only [h5, ite_false, ite_self, Finset.sum_const_zero]
    exact mul_nonneg (sq_nonneg _) (holon_nonneg s j)

/-- In a state without doubly occupied sites, an annihilation operator leads only to occupations in
which its site is empty. -/
theorem annihilate_mulVec_eq_zero {Ψ : Config (Λ ×ₗ Fin 2) → ℂ}
    (hdoublon : ∀ s i, siteNumber s i = 2 → Ψ s = 0) (k : Λ) (σ : Fin 2)
    {s : Config (Λ ×ₗ Fin 2)} (hk : siteNumber s k ≠ 0) :
    (annihilate (toLex (k, σ)) *ᵥ Ψ) s = 0 := by
  rw [annihilate_mulVec]
  split_ifs with h2
  · have h3 := siteNumber_le_two (Function.update s (toLex (k, σ)) 1) k
    have h4 := congrFun (siteNumber_update h2) k
    rw [Pi.add_apply, Pi.single_eq_same] at h4
    rw [hdoublon _ k (by omega), mul_zero]
  · rfl

/-- The kinetic energy of one bond is at most the mean number of holes at its two ends. -/
theorem two_re_hop_le {i j : Λ} (h : i ≠ j) {Ψ : Config (Λ ×ₗ Fin 2) → ℂ}
    (hdoublon : ∀ s i, siteNumber s i = 2 → Ψ s = 0) :
    2 * (star Ψ ⬝ᵥ hop (i, j) *ᵥ Ψ).re ≤ ∑ s, ‖Ψ s‖ ^ 2 * (holon s i + holon s j) := by
  have h1 : 2 * (star Ψ ⬝ᵥ hop (i, j) *ᵥ Ψ).re = ∑ σ : Fin 2, ∑ s,
      2 * (star ((annihilate (toLex (j, σ)) *ᵥ Ψ) s) * (annihilate (toLex (i, σ)) *ᵥ Ψ) s).re := by
    unfold hop
    rw [sum_mulVec, dotProduct_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [star_dotProduct_create_annihilate, Complex.re_sum, Finset.mul_sum]
  have h2 : ∀ (σ : Fin 2) (s : Config (Λ ×ₗ Fin 2)),
      2 * (star ((annihilate (toLex (j, σ)) *ᵥ Ψ) s) * (annihilate (toLex (i, σ)) *ᵥ Ψ) s).re ≤
        (if siteNumber s j = 0 ∧ siteNumber s i = 0 then
          ‖(annihilate (toLex (j, σ)) *ᵥ Ψ) s‖ ^ 2 else 0) +
        if siteNumber s i = 0 ∧ siteNumber s j = 0 then
          ‖(annihilate (toLex (i, σ)) *ᵥ Ψ) s‖ ^ 2 else 0 := by
    intro σ s
    by_cases h3 : siteNumber s i = 0
    · by_cases h4 : siteNumber s j = 0
      · simp only [h3, h4, and_self, ite_true]
        generalize (annihilate (toLex (j, σ)) *ᵥ Ψ) s = y
        generalize (annihilate (toLex (i, σ)) *ᵥ Ψ) s = z
        have h5 := Complex.re_le_norm (star y * z)
        rw [norm_mul, norm_star] at h5
        nlinarith [sq_nonneg (‖y‖ - ‖z‖)]
      · rw [annihilate_mulVec_eq_zero hdoublon j σ h4]
        simp [h4]
    · rw [annihilate_mulVec_eq_zero hdoublon i σ h3]
      simp [h3]
  have h6 := sum_spin_annihilate_le h Ψ
  have h7 := sum_spin_annihilate_le h.symm Ψ
  calc 2 * (star Ψ ⬝ᵥ hop (i, j) *ᵥ Ψ).re
      ≤ ∑ σ : Fin 2, ∑ s, ((if siteNumber s j = 0 ∧ siteNumber s i = 0 then
          ‖(annihilate (toLex (j, σ)) *ᵥ Ψ) s‖ ^ 2 else 0) +
        if siteNumber s i = 0 ∧ siteNumber s j = 0 then
          ‖(annihilate (toLex (i, σ)) *ᵥ Ψ) s‖ ^ 2 else 0) := by
        rw [h1]
        exact Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun s _ => h2 σ s
    _ ≤ ∑ s, ‖Ψ s‖ ^ 2 * holon s i + ∑ s, ‖Ψ s‖ ^ 2 * holon s j := by
        simp only [Finset.sum_add_distrib]
        exact add_le_add h7 h6
    _ = _ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => (mul_add _ _ _).symm

end Bond

section Lattice

variable {Λ : Type*} [Fintype Λ] [LinearOrder Λ] {d : ℕ} {L : Fin d → ℕ} [∀ a, NeZero (L a)]

/-- The translation of the periodic lattice by one site in the direction `x`. -/
def shift (φ : Λ ≃ Torus L) (x : Fin d) : Λ ≃ Λ :=
  φ.trans ((Equiv.addRight (Pi.single x 1)).trans φ.symm)

omit [Fintype Λ] [LinearOrder Λ] [∀ a, NeZero (L a)] in
theorem shift_ne {x : Fin d} (hx : 2 ≤ L x) (φ : Λ ≃ Torus L) (i : Λ) : i ≠ shift φ x i := by
  intro h
  have h1 := congrFun (congrArg φ h) x
  have h2 : φ (shift φ x i) = φ i + Pi.single x 1 := by simp [shift]
  rw [h2, Pi.add_apply, Pi.single_eq_same, left_eq_add] at h1
  have : Fact (1 < L x) := ⟨hx⟩
  exact one_ne_zero h1

/-- A sum over the bonds of a periodic lattice is a sum over the sites. -/
theorem sum_periodicBonds {M : Type*} [AddCommMonoid M] (φ : Λ ≃ Torus L) (x : Fin d)
    (f : Λ × Λ → M) : ∑ b ∈ periodicBonds φ x, f b = ∑ i, f (i, shift φ x i) := by
  unfold periodicBonds
  rw [Finset.sum_image fun i _ j _ hij => congrArg Prod.fst hij]
  rfl

/-- The kinetic energy in the direction `x` is at most twice the mean number of holes. -/
theorem two_re_hops_le {x : Fin d} (hx : 2 ≤ L x) (φ : Λ ≃ Torus L)
    {Ψ : Config (Λ ×ₗ Fin 2) → ℂ} (hdoublon : ∀ s i, siteNumber s i = 2 → Ψ s = 0) :
    2 * (star Ψ ⬝ᵥ (∑ b ∈ periodicBonds φ x, hop b) *ᵥ Ψ).re ≤
      2 * ∑ s, ‖Ψ s‖ ^ 2 * ∑ i, holon s i := by
  rw [sum_periodicBonds, sum_mulVec, dotProduct_sum, Complex.re_sum, Finset.mul_sum]
  calc _ ≤ ∑ i, ∑ s, ‖Ψ s‖ ^ 2 * (holon s i + holon s (shift φ x i)) :=
        Finset.sum_le_sum fun i _ => two_re_hop_le (shift_ne hx φ i) hdoublon
    _ = ∑ s, ‖Ψ s‖ ^ 2 * (∑ i, holon s i + ∑ i, holon s (shift φ x i)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Equiv.sum_comp (shift φ x) fun i => holon s i]
        ring

end Lattice

end MazurDual
