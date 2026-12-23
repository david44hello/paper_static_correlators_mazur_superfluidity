/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.HopModel
public import MazurDual.HopTwist

/-!
# Theorem 5: interaction-commuting test operators and the Mott cancellation
-/

@[expose] public section

open Matrix

namespace MazurDual

private theorem lie_diagonal {n : Type*} [Fintype n] [DecidableEq n] (v w : n → ℂ) :
    ⁅diagonal v, diagonal w⁆ = 0 := by
  rw [Ring.lie_def, diagonal_mul_diagonal, diagonal_mul_diagonal, sub_eq_zero]
  congr 1
  funext s
  exact mul_comm _ _

private theorem add_diagonal_lie {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (v w : n → ℂ) : ⁅A + diagonal v, diagonal w⁆ = ⁅A, diagonal w⁆ := by
  have h := lie_diagonal v w
  rw [Ring.lie_def] at h
  rw [Ring.lie_def, Ring.lie_def, add_mul, mul_add, add_sub_add_comm, h, add_zero]

section Bosons

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {d : ℕ}

/-- **Theorem 5, item 1.** Let `W` be any function of the occupation numbers: on-site and long-range
density interactions, disorder. Every test operator `O` that is itself a function of the occupation
numbers commutes with `W`. So the operators `i [J, O]` and `[O, [H, O']]` do not depend on `W`. -/
theorem theorem_5_commutation {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ}
    (T : Fin d → Matrix n n ℂ) (x : Fin d) (t : ℝ) (W o o' : n → ℝ) :
    ⁅diagonal fun s => (W s : ℂ), diagonal fun s => (o s : ℂ)⁆ = 0 ∧
    Complex.I • ⁅current (hopHam T x t W), diagonal fun s => (o s : ℂ)⁆ =
      Complex.I • ⁅current (hopHam T x t 0), diagonal fun s => (o s : ℂ)⁆ ∧
    ⁅diagonal fun s => (o s : ℂ), ⁅hopHam T x t W 0, diagonal fun s => (o' s : ℂ)⁆⁆ =
      ⁅diagonal fun s => (o s : ℂ), ⁅hopHam T x t 0 0, diagonal fun s => (o' s : ℂ)⁆⁆ := by
  refine ⟨lie_diagonal _ _, by rw [current_hopHam, current_hopHam], ?_⟩
  rw [hopHam_zero, hopHam_zero, add_diagonal_lie, add_diagonal_lie]

/-- A quadratic form is bounded by a multiple of the square of the norm. -/
theorem exists_form_bound {n : Type*} [Fintype n] (K : Matrix n n ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ψ : n → ℂ, |(star ψ ⬝ᵥ K *ᵥ ψ).re| ≤ C * ∑ s, ‖ψ s‖ ^ 2 := by
  refine ⟨∑ i, ∑ j, ‖K i j‖ + 1, by positivity, fun ψ => ?_⟩
  have hle : ∀ i, ‖ψ i‖ ^ 2 ≤ ∑ s, ‖ψ s‖ ^ 2 := fun i =>
    Finset.single_le_sum (f := fun s => ‖ψ s‖ ^ 2) (fun s _ => sq_nonneg _) (Finset.mem_univ i)
  have h0 : 0 ≤ ∑ s, ‖ψ s‖ ^ 2 := Finset.sum_nonneg fun s _ => sq_nonneg _
  calc |(star ψ ⬝ᵥ K *ᵥ ψ).re| ≤ ‖star ψ ⬝ᵥ K *ᵥ ψ‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ‖ψ i‖ * ∑ j, ‖K i j‖ * ‖ψ j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, Pi.star_apply, norm_star]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
        exact Finset.sum_le_sum fun j _ => (norm_mul _ _).le
    _ ≤ ∑ i, ∑ j, ‖K i j‖ * ∑ s, ‖ψ s‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have h : ‖ψ i‖ * ‖ψ j‖ ≤ ∑ s, ‖ψ s‖ ^ 2 := by
          nlinarith [hle i, hle j, sq_nonneg (‖ψ i‖ - ‖ψ j‖)]
        nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg (K i j))]
    _ = (∑ i, ∑ j, ‖K i j‖) * ∑ s, ‖ψ s‖ ^ 2 := by simp only [Finset.sum_mul]
    _ ≤ _ := by rw [add_mul, one_mul]; linarith

omit [DecidableEq Λ] in
/-- An occupation that is not uniform has at least half an excitation. -/
theorem half_le_excitations {n₀ : ℕ} {m : Λ → ℕ} (h : excitations n₀ m ≠ 0) :
    1 / 2 ≤ excitations n₀ m := by
  have hc : excitations n₀ m = ((∑ i, ((m i : ℤ) - n₀) ^ 2 : ℤ) : ℝ) / 2 := by
    rw [excitations]
    push_cast
    rfl
  have h0 := excitations_nonneg n₀ m
  rw [hc] at h h0 ⊢
  have h1 : 0 < ∑ i, ((m i : ℤ) - n₀) ^ 2 := by
    have h2 : (0 : ℝ) < ((∑ i, ((m i : ℤ) - n₀) ^ 2 : ℤ) : ℝ) := by
      rcases h0.lt_or_eq with h3 | h3
      · linarith
      · exact absurd h3.symm h
    exact_mod_cast h2
  have h3 : (1 : ℝ) ≤ ((∑ i, ((m i : ℤ) - n₀) ^ 2 : ℤ) : ℝ) := by exact_mod_cast h1
  linarith

/-- For small `t / U` a ground state of a hopping model has at least half of its weight in the only
occupation `g` without excitations. -/
theorem half_le_ground_weight {n : Type*} [Fintype n] [DecidableEq n] (T : Fin d → Matrix n n ℂ)
    (x : Fin d) {D : n → ℝ} {g : n} (hg : D g = 0) (hD : ∀ s, s ≠ g → 1 / 2 ≤ D s)
    {W : ℝ → n → ℝ} (hW : ∀ U, ∃ w₀ : ℝ, ∀ s, W U s = U * D s + w₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ t U E : ℝ, 0 < t → 0 < U → t ≤ r * U → ∀ ψ : n → ℂ,
      ∑ s, ‖ψ s‖ ^ 2 = 1 → hopHam T x t (W U) 0 *ᵥ ψ = (E : ℂ) • ψ →
      (∀ φ : n → ℂ, E * ∑ s, ‖φ s‖ ^ 2 ≤ (star φ ⬝ᵥ hopHam T x t (W U) 0 *ᵥ φ).re) →
      1 / 2 ≤ ‖ψ g‖ ^ 2 := by
  obtain ⟨C, hC, hK⟩ := exists_form_bound (∑ a, (T a + (T a)ᴴ))
  refine ⟨1 / (8 * C), by positivity, fun t U E ht hU htU ψ hψ hE hmin => ?_⟩
  obtain ⟨w₀, hw⟩ := hW U
  have hform : ∀ φ : n → ℂ, (star φ ⬝ᵥ hopHam T x t (W U) 0 *ᵥ φ).re =
      -t * (star φ ⬝ᵥ (∑ a, (T a + (T a)ᴴ)) *ᵥ φ).re +
        (U * ∑ s, D s * ‖φ s‖ ^ 2 + w₀ * ∑ s, ‖φ s‖ ^ 2) := by
    intro φ
    rw [hopHam_zero, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, Complex.add_re,
      smul_eq_mul, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
    congr 1
    rw [dotProduct, Complex.re_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h : star φ s * (diagonal (fun s => (W U s : ℂ)) *ᵥ φ) s =
        ((W U s * ‖φ s‖ ^ 2 : ℝ) : ℂ) := by
      rw [mulVec_diagonal, Pi.star_apply, mul_left_comm, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    rw [h, Complex.ofReal_re, hw]
    ring
  have h1 : (star ψ ⬝ᵥ hopHam T x t (W U) 0 *ᵥ ψ).re = E := by
    have h : star ψ ⬝ᵥ ψ = ((∑ s, ‖ψ s‖ ^ 2 : ℝ) : ℂ) := by
      rw [dotProduct]
      push_cast
      exact Finset.sum_congr rfl fun s _ => by
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    rw [hE, dotProduct_smul, h, hψ]
    simp
  have hsum : ∑ s, ‖(Pi.single g 1 : n → ℂ) s‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single g (fun s _ hs => by simp [Pi.single_eq_of_ne hs])
      (fun h => absurd (Finset.mem_univ g) h)]
    simp
  have hDsum : ∑ s, D s * ‖(Pi.single g 1 : n → ℂ) s‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun s _ => by
      by_cases hs : s = g
      · rw [hs, hg, zero_mul]
      · simp [Pi.single_eq_of_ne hs]
  have h2 := hmin (Pi.single g 1)
  have h3 := (abs_le.1 (hK (Pi.single g 1))).1
  have h4 := (abs_le.1 (hK ψ)).2
  rw [hform, hsum, hDsum] at h2
  rw [hsum] at h3
  rw [hψ] at h4
  rw [hform, hψ] at h1
  have h5 : (1 - ‖ψ g‖ ^ 2) / 2 ≤ ∑ s, D s * ‖ψ s‖ ^ 2 := by
    rw [← hψ, ← Finset.add_sum_erase _ _ (Finset.mem_univ g),
      ← Finset.add_sum_erase _ (fun s => D s * ‖ψ s‖ ^ 2) (Finset.mem_univ g), hg, zero_mul,
      zero_add, add_sub_cancel_left, Finset.sum_div]
    refine Finset.sum_le_sum fun s hs => ?_
    nlinarith [hD s (Finset.ne_of_mem_erase hs), sq_nonneg ‖ψ s‖]
  have h6 : U * ∑ s, D s * ‖ψ s‖ ^ 2 ≤ 2 * C * t := by nlinarith
  have h7 : 8 * C * t ≤ U := by
    have h := mul_le_mul_of_nonneg_left htU (by positivity : 0 ≤ 8 * C)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h
  have h8 : U * ((1 - ‖ψ g‖ ^ 2) / 2) ≤ U * (1 / 4) :=
    (mul_le_mul_of_nonneg_left h5 hU.le).trans (by linarith)
  linarith [le_of_mul_le_mul_left h8 hU]

/-- A nonzero entry of the hop comes from a bond along which one boson moves. -/
theorem bosonHop_ne_zero {N : ℕ} {B : Finset (Λ × Λ)} {s s' : BosonSector Λ N}
    (h : bosonHop N B s s' ≠ 0) : ∃ b ∈ B, ∃ m : Λ → ℕ,
      (fun i => (s.1 i : ℕ)) = m + Pi.single b.2 1 ∧
      (fun i => (s'.1 i : ℕ)) = m + Pi.single b.1 1 := by
  rw [bosonHop, of_apply] at h
  obtain ⟨b, hb, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h1, h2, h3⟩ : (s.1 b.1 : ℕ) + 1 = s'.1 b.1 ∧ (s.1 b.2 : ℕ) = s'.1 b.2 + 1 ∧
      ∀ k, k ≠ b.1 → k ≠ b.2 → s.1 k = s'.1 k := by
    by_contra hc
    exact hne (ite_eq_right hc)
  have h12 : b.1 ≠ b.2 := fun h => by
    rw [← h] at h2
    omega
  refine ⟨b, hb, fun i => if i = b.2 then s'.1 b.2 else s.1 i, ?_, ?_⟩
  · funext i
    rw [Pi.add_apply]
    by_cases hi : i = b.2
    · subst hi
      simpa using h2
    · simp [hi]
  · funext i
    rw [Pi.add_apply]
    by_cases hi : i = b.2
    · subst hi
      simp [h12.symm]
    · by_cases hi' : i = b.1
      · subst hi'
        simp [hi, h1]
      · simp [hi, hi', h3 i hi' hi]

/-- All entries of the hop are nonnegative real numbers, and a hop along a bond of `B` has at least
the size of its own term. -/
theorem le_bosonHop {N : ℕ} {B : Finset (Λ × Λ)} {b : Λ × Λ} (hb : b ∈ B) {s s' : BosonSector Λ N}
    (h : (s.1 b.1 : ℕ) + 1 = s'.1 b.1 ∧ (s.1 b.2 : ℕ) = s'.1 b.2 + 1 ∧
      ∀ k, k ≠ b.1 → k ≠ b.2 → s.1 k = s'.1 k) :
    √(s'.1 b.1 : ℕ) * √((s'.1 b.2 : ℕ) + 1) ≤ (bosonHop N B s s').re := by
  rw [bosonHop, of_apply, Complex.re_sum]
  refine le_trans ?_ (Finset.single_le_sum (fun c _ => ?_) hb)
  · rw [ite_eq_left h, Complex.ofReal_re]
  · split_ifs
    · rw [Complex.ofReal_re]
      positivity
    · simp

theorem bosonHop_re_nonneg {N : ℕ} (B : Finset (Λ × Λ)) (s s' : BosonSector Λ N) :
    0 ≤ (bosonHop N B s s').re := by
  rw [bosonHop, of_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun c _ => ?_
  split_ifs
  · rw [Complex.ofReal_re]
    positivity
  · simp

/-- **Theorem 5, item 2, for bosons** on any bond system with a bond in the direction `x`. -/
theorem mottCancels_bosons {B : Fin d → Finset (Λ × Λ)} {x : Fin d} {color : Λ → ZMod 2}
    (hB : IsBondSystem B x color) (hne : (B x).Nonempty) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    MottCancels (Fintype.card Λ : ℝ) (boseHubbard (n₀ * Fintype.card Λ) B x)
      (bosonDipole n₀ (n₀ * Fintype.card Λ) (B x))
      fun s => (∑ i, (((s.1 i : ℕ) : ℝ) - n₀) ^ 2) / 2 := by
  obtain ⟨b, hb⟩ := hne
  have h12 : b.1 ≠ b.2 := fun h => by
    have hc := hB.color x b hb
    rw [← h] at hc
    exact one_ne_zero (left_eq_add.1 hc)
  have hcard : 1 < Fintype.card Λ := Fintype.one_lt_card_iff.2 ⟨_, _, h12⟩
  have hN : n₀ + 1 ≤ n₀ * Fintype.card Λ := by nlinarith
  -- the uniform occupation and the one after a hop along the bond `b`
  let g : BosonSector Λ (n₀ * Fintype.card Λ) :=
    ⟨fun _ => ⟨n₀, by omega⟩, by simp [mul_comm]⟩
  have hsum : ∑ i, (if i = b.1 then n₀ - 1 else if i = b.2 then n₀ + 1 else n₀) =
      n₀ * Fintype.card Λ := by
    have h2 : b.2 ∈ Finset.univ.erase b.1 := Finset.mem_erase.2 ⟨h12.symm, Finset.mem_univ _⟩
    have hs : ∑ i ∈ (Finset.univ.erase b.1).erase b.2,
        (if i = b.1 then n₀ - 1 else if i = b.2 then n₀ + 1 else n₀) =
        ∑ i ∈ (Finset.univ.erase b.1).erase b.2, n₀ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi2, hi1⟩ := Finset.mem_erase.1 hi
      rw [ite_eq_right (Finset.ne_of_mem_erase hi1), ite_eq_right hi2]
    have hu : ∑ _i : Λ, n₀ = n₀ * Fintype.card Λ := by simp [mul_comm]
    rw [← hu, ← Finset.add_sum_erase _ _ (Finset.mem_univ b.1), ← Finset.add_sum_erase _ _ h2, hs,
      ← Finset.add_sum_erase _ (fun _ => n₀) (Finset.mem_univ b.1),
      ← Finset.add_sum_erase _ (fun _ => n₀) h2, ite_eq_left rfl, ite_eq_right h12.symm,
      ite_eq_left rfl]
    omega
  let s₁ : BosonSector Λ (n₀ * Fintype.card Λ) :=
    ⟨fun i => ⟨if i = b.1 then n₀ - 1 else if i = b.2 then n₀ + 1 else n₀, by
      split_ifs <;> omega⟩, hsum⟩
  have hs₁ : (s₁.1 b.1 : ℕ) + 1 = g.1 b.1 ∧ (s₁.1 b.2 : ℕ) = g.1 b.2 + 1 ∧
      ∀ k, k ≠ b.1 → k ≠ b.2 → s₁.1 k = g.1 k := by
    refine ⟨?_, ?_, fun k h1 h2 => Fin.ext ?_⟩
    · simp only [s₁, g, ite_true]
      omega
    · simp only [s₁, g, ite_eq_right h12.symm, ite_true]
    · simp only [s₁, g, ite_eq_right h1, ite_eq_right h2]
  have huniq : ∀ s : BosonSector Λ (n₀ * Fintype.card Λ),
      excitations n₀ (fun i => (s.1 i : ℕ)) = 0 ↔ s = g := by
    intro s
    rw [excitations_eq_zero]
    refine ⟨fun h => Subtype.ext (funext fun i => Fin.ext (h i)), ?_⟩
    rintro rfl i
    rfl
  have hW : ∀ U : ℝ, ∃ w₀ : ℝ, ∀ s : BosonSector Λ (n₀ * Fintype.card Λ),
      U / 2 * ∑ i, ((s.1 i : ℕ) : ℝ) * (((s.1 i : ℕ) : ℝ) - 1) =
        U * excitations n₀ (fun i => (s.1 i : ℕ)) + w₀ := by
    intro U
    refine ⟨U / 2 * (2 * n₀ * (n₀ * Fintype.card Λ) - n₀ ^ 2 * Fintype.card Λ -
      n₀ * Fintype.card Λ), fun s => ?_⟩
    have hs : ∑ i, ((s.1 i : ℕ) : ℝ) = n₀ * Fintype.card Λ := by exact_mod_cast s.2
    have h1 : ∑ i, ((s.1 i : ℕ) : ℝ) * (((s.1 i : ℕ) : ℝ) - 1) =
        ∑ i, (((s.1 i : ℕ) : ℝ) - n₀) ^ 2 + (2 * n₀ - 1) * ∑ i, ((s.1 i : ℕ) : ℝ) -
          ∑ _i : Λ, (n₀ : ℝ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hs, excitations, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  refine mottCancels_of_occupation (T := fun a => bosonHop (n₀ * Fintype.card Λ) (B a))
    (W := fun U s => U / 2 * ∑ i, ((s.1 i : ℕ) : ℝ) * (((s.1 i : ℕ) : ℝ) - 1)) hB
    (fun s i => (s.1 i : ℕ)) (fun s => s.2) ⟨g, fun _ => rfl⟩
    (fun a s s' h => bosonHop_ne_zero h) hW (fun s => rfl) (by exact_mod_cast hcard.le) ?_
  obtain ⟨r, hr, hweight⟩ := half_le_ground_weight
    (fun a => bosonHop (n₀ * Fintype.card Λ) (B a)) x ((huniq g).2 rfl)
    (fun s hs => half_le_excitations fun h => hs ((huniq s).1 h)) hW
  refine ⟨1 / 2, r, by norm_num, hr, fun t U E ht hU htU ψ hψ hE hmin => ?_⟩
  have h1 := hweight t U E ht hU htU ψ hψ hE hmin
  have hpart : (fun s' : BosonSector Λ (n₀ * Fintype.card Λ) =>
      if excitations n₀ (fun i => (s'.1 i : ℕ)) = 0 then ψ s' else 0) = Pi.single g (ψ g) := by
    funext s
    by_cases hs : s = g
    · rw [ite_eq_left ((huniq s).2 hs), hs, Pi.single_eq_same]
    · rw [ite_eq_right fun h => hs ((huniq s).1 h), Pi.single_eq_of_ne hs]
  have hentry : 1 ≤ ‖(bosonHop (n₀ * Fintype.card Λ) (B x) +
      (bosonHop (n₀ * Fintype.card Λ) (B x))ᴴ) s₁ g‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    have h2 := le_bosonHop hb hs₁
    have h3 := bosonHop_re_nonneg (B x) g s₁
    have h4 : (1 : ℝ) ≤ √((g.1 b.1 : ℕ) : ℝ) * √(((g.1 b.2 : ℕ) : ℝ) + 1) := by
      have h5 : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
      refine one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.2 h5) (Real.one_le_sqrt.2 ?_)
      simp only [g]
      linarith
    rw [Matrix.add_apply, conjTranspose_apply, Complex.add_re, Complex.star_def, Complex.conj_re]
    linarith
  rw [hpart]
  refine le_trans ?_ (Finset.single_le_sum (f := fun s => ‖((bosonHop (n₀ * Fintype.card Λ) (B x) +
    (bosonHop (n₀ * Fintype.card Λ) (B x))ᴴ) *ᵥ Pi.single g (ψ g)) s‖ ^ 2)
    (fun s _ => sq_nonneg _) (Finset.mem_univ s₁))
  have h6 : ((bosonHop (n₀ * Fintype.card Λ) (B x) +
      (bosonHop (n₀ * Fintype.card Λ) (B x))ᴴ) *ᵥ Pi.single g (ψ g)) s₁ =
      (bosonHop (n₀ * Fintype.card Λ) (B x) +
        (bosonHop (n₀ * Fintype.card Λ) (B x))ᴴ) s₁ g * ψ g := by
    rw [mulVec, dotProduct_single]
  simp only [h6, norm_mul, mul_pow]
  nlinarith [one_le_pow₀ hentry (n := 2), sq_nonneg ‖ψ g‖]

/-- **Theorem 5, item 2, for bosons** at the integer filling `n₀ ≥ 1` on a periodic hypercubic
lattice with an even number of sites in every direction and at least three in the direction `x`. -/
theorem theorem_5_bosons_periodic {L : Fin d → ℕ} [∀ a, NeZero (L a)] (hL : ∀ a, Even (L a))
    {x : Fin d} (hx : 3 ≤ L x) (φ : Λ ≃ Torus L) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    MottCancels (Fintype.card Λ : ℝ)
      (boseHubbard (n₀ * Fintype.card Λ) (periodicBonds φ) x)
      (bosonDipole n₀ (n₀ * Fintype.card Λ) (periodicBonds φ x))
      fun s => (∑ i, (((s.1 i : ℕ) : ℝ) - n₀) ^ 2) / 2 := by
  obtain ⟨color, hB⟩ := isBondSystem_periodic hL hx φ
  exact mottCancels_bosons hB ⟨(φ.symm 0, φ.symm (Pi.single x 1)),
    mem_periodicBonds.2 (by simp)⟩ hn₀

/-- **Theorem 5, item 2, for bosons** on a hypercubic box with open boundary conditions and at least
two sites in the direction `x`. -/
theorem theorem_5_bosons_open {L : Fin d → ℕ} (hL : ∀ a, 1 ≤ L a) {x : Fin d} (hx : 2 ≤ L x)
    (φ : Λ ≃ ∀ a, Fin (L a)) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    MottCancels (Fintype.card Λ : ℝ)
      (boseHubbard (n₀ * Fintype.card Λ) (openBonds φ) x)
      (bosonDipole n₀ (n₀ * Fintype.card Λ) (openBonds φ x))
      fun s => (∑ i, (((s.1 i : ℕ) : ℝ) - n₀) ^ 2) / 2 := by
  obtain ⟨color, hB⟩ := isBondSystem_open x φ
  refine mottCancels_bosons hB ⟨(φ.symm fun a => ⟨0, hL a⟩,
    φ.symm fun a => ⟨if a = x then 1 else 0, by
      split_ifs with h
      · rw [h]; exact hx
      · exact hL a⟩), mem_openBonds.2 ⟨?_, fun c hc => ?_⟩⟩ hn₀
  · simp
  · simp [hc]

end Bosons

end MazurDual
