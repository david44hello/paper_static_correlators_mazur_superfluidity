/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

/-!
# One more trial operator in a quadratic bound

`M` is a positive semidefinite symmetric bilinear form on a real vector space of trial functions and
`b` a linear functional with `b v ^ 2 ≤ χ M v v`.
-/

@[expose] public section

namespace MazurDual

private lemma quadratic_gain_scalar (r s : ℝ) (hs : 0 ≤ s)
    (hrzero : s = 0 → r = 0) :
    (∀ c : ℝ, -(r ^ 2 * s⁻¹) ≤ -2 * c * r + c ^ 2 * s) ∧
      (-2 * (r * s⁻¹) * r + (r * s⁻¹) ^ 2 * s = -(r ^ 2 * s⁻¹)) := by
  by_cases hsz : s = 0
  · have hr := hrzero hsz
    simp [hsz, hr]
  · constructor
    · intro c
      have hnonneg : 0 ≤ s * (c - r * s⁻¹) ^ 2 :=
        mul_nonneg hs (sq_nonneg _)
      have heq :
          s * (c - r * s⁻¹) ^ 2 =
            -2 * c * r + c ^ 2 * s + r ^ 2 * s⁻¹ := by
        field_simp [hsz] <;> ring
      rw [heq] at hnonneg
      linarith
    · field_simp [hsz] <;> ring

/-- **The gain by one more trial function.** Let `Φ₁` be optimal in the subspace `𝒱`, let `Φ₂` be a
further trial function, and let `P` be a projection of `Φ₂` on `𝒱` that is orthogonal with respect
to `M`. With `s = M (Φ₂ - P) (Φ₂ - P)` and `r = b Φ₂ - M Φ₂ Φ₁`, the least value of the quadratic
bound `K - 2 b v + M v v` over the sum of `𝒱` and the multiples of `Φ₂` is the least value over `𝒱`
minus `r² / s`, where `0² / 0 = 0`. If `r ≠ 0` then `s > 0`, so the gain is strict exactly if
`r ≠ 0`. -/
theorem quadratic_gain
    {E : Type*} [AddCommGroup E] [Module ℝ E] (M : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hsymm : ∀ v w, M v w = M w v) (hpos : ∀ v, 0 ≤ M v v) (b : E →ₗ[ℝ] ℝ) {χ : ℝ}
    (hb : ∀ v, b v ^ 2 ≤ χ * M v v) (K : ℝ) (𝒱 : Submodule ℝ E) {Φ₁ Φ₂ P : E} (hΦ₁ : Φ₁ ∈ 𝒱)
    (hopt : ∀ v ∈ 𝒱, M Φ₁ v = b v) (hP : P ∈ 𝒱) (hproj : ∀ v ∈ 𝒱, M (Φ₂ - P) v = 0) :
    IsLeast ((fun v => K - 2 * b v + M v v) '' 𝒱) (K - b Φ₁) ∧
    IsLeast
      ((fun v => K - 2 * b v + M v v) ''
        ((𝒱 ⊔ Submodule.span ℝ {Φ₂} : Submodule ℝ E) : Set E))
      (K - b Φ₁ - (b Φ₂ - M Φ₂ Φ₁) ^ 2 * (M (Φ₂ - P) (Φ₂ - P))⁻¹) ∧
    (b Φ₂ - M Φ₂ Φ₁ ≠ 0 → 0 < M (Φ₂ - P) (Φ₂ - P)) ∧
    (0 < (b Φ₂ - M Φ₂ Φ₁) ^ 2 * (M (Φ₂ - P) (Φ₂ - P))⁻¹ ↔ b Φ₂ - M Φ₂ Φ₁ ≠ 0) := by
  let T : E := Φ₂ - P
  let r : ℝ := b Φ₂ - M Φ₂ Φ₁
  let s : ℝ := M T T
  let Q : E → ℝ := fun v => K - 2 * b v + M v v
  let A : ℝ := K - b Φ₁

  have hQ (v : E) (hv : v ∈ 𝒱) :
      Q v = A + M (v - Φ₁) (v - Φ₁) := by
    dsimp [Q, A]
    simp only [map_sub, LinearMap.sub_apply]
    linarith only [hopt v hv, hopt Φ₁ hΦ₁, hsymm v Φ₁]

  have hQ₁ : Q Φ₁ = A := by
    dsimp [Q, A]
    linarith only [hopt Φ₁ hΦ₁]

  have hbase (v : E) (hv : v ∈ 𝒱) : A ≤ Q v := by
    rw [hQ v hv]
    linarith only [hpos (v - Φ₁)]

  have hsmall : IsLeast (Q '' (𝒱 : Set E)) A := by
    constructor
    · exact ⟨Φ₁, hΦ₁, hQ₁⟩
    · rintro y ⟨v, hv, rfl⟩
      exact hbase v hv

  have hproj₁ : M Φ₂ Φ₁ = M P Φ₁ := by
    have h := hproj Φ₁ hΦ₁
    simp only [map_sub, LinearMap.sub_apply] at h
    linarith only [h]

  have hbr : b T = r := by
    dsimp [T, r]
    rw [map_sub]
    linarith only [hproj₁, hopt P hP, hsymm P Φ₁]

  have hTv (v : E) (hv : v ∈ 𝒱) : M T v = 0 :=
    hproj v hv

  have hvT (v : E) (hv : v ∈ 𝒱) : M v T = 0 :=
    (hsymm v T).trans (hTv v hv)

  have hshift (v : E) (hv : v ∈ 𝒱) (c : ℝ) :
      Q (v + c • T) = Q v - 2 * c * r + c ^ 2 * s := by
    dsimp [Q]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hTv v hv, hvT v hv, hbr]
    dsimp [s]
    ring

  have hdecomp (x : E) (hx : x ∈ 𝒱 ⊔ Submodule.span ℝ {Φ₂}) :
      ∃ v ∈ 𝒱, ∃ c : ℝ, x = v + c • T := by
    rcases Submodule.mem_sup.mp hx with ⟨v, hv, w, hw, rfl⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    refine ⟨v + c • P, 𝒱.add_mem hv (𝒱.smul_mem c hP), c, ?_⟩
    dsimp [T]
    rw [smul_sub]
    abel

  have hTmem : T ∈ 𝒱 ⊔ Submodule.span ℝ {Φ₂} := by
    have h₂ : Φ₂ ∈ 𝒱 ⊔ Submodule.span ℝ {Φ₂} := by
      apply
        (show Submodule.span ℝ {Φ₂} ≤ 𝒱 ⊔ Submodule.span ℝ {Φ₂} from le_sup_right)
      exact Submodule.subset_span (by simp)
    have hP' : P ∈ 𝒱 ⊔ Submodule.span ℝ {Φ₂} :=
      (show 𝒱 ≤ 𝒱 ⊔ Submodule.span ℝ {Φ₂} from le_sup_left) hP
    exact (𝒱 ⊔ Submodule.span ℝ {Φ₂}).sub_mem h₂ hP'

  have hmem (v : E) (hv : v ∈ 𝒱) (c : ℝ) :
      v + c • T ∈ 𝒱 ⊔ Submodule.span ℝ {Φ₂} :=
    (𝒱 ⊔ Submodule.span ℝ {Φ₂}).add_mem
      ((show 𝒱 ≤ 𝒱 ⊔ Submodule.span ℝ {Φ₂} from le_sup_left) hv)
      ((𝒱 ⊔ Submodule.span ℝ {Φ₂}).smul_mem c hTmem)

  have hs : 0 ≤ s := hpos T
  have hrs : r ^ 2 ≤ χ * s := by
    simpa only [hbr] using hb T

  have hrzero (hz : s = 0) : r = 0 := by
    have h := hrs
    rw [hz, mul_zero] at h
    nlinarith [sq_nonneg r]

  have hscalar := quadratic_gain_scalar r s hs hrzero

  have hbig :
      IsLeast
        (Q '' ((𝒱 ⊔ Submodule.span ℝ {Φ₂} : Submodule ℝ E) : Set E))
        (A - r ^ 2 * s⁻¹) := by
    constructor
    · refine ⟨Φ₁ + (r * s⁻¹) • T, hmem Φ₁ hΦ₁ (r * s⁻¹), ?_⟩
      rw [hshift Φ₁ hΦ₁, hQ₁]
      linarith only [hscalar.2]
    · rintro y ⟨x, hx, rfl⟩
      obtain ⟨v, hv, c, rfl⟩ := hdecomp x hx
      rw [hshift v hv]
      linarith only [hbase v hv, hscalar.1 c]

  have hspos (hr : r ≠ 0) : 0 < s := by
    by_contra hn
    have hz : s = 0 := le_antisymm (le_of_not_gt hn) hs
    exact hr (hrzero hz)

  have hgain : 0 < r ^ 2 * s⁻¹ ↔ r ≠ 0 := by
    constructor
    · intro hg hr
      rw [hr] at hg
      norm_num at hg
    · intro hr
      have hr2 : 0 < r ^ 2 := by
        by_contra hn
        apply hr
        have hle : r ^ 2 ≤ 0 := le_of_not_gt hn
        nlinarith [sq_nonneg r]
      exact mul_pos hr2 (inv_pos.mpr (hspos hr))

  exact ⟨hsmall, hbig, hspos, hgain⟩

end MazurDual
