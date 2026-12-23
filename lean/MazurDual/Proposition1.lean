/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Theorem1

/-!
# Proposition 1: the single-operator ceiling and the transition temperature
-/

@[expose] public section

open Matrix Filter Topology

namespace MazurDual

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Proposition 1, item 1, the ceiling with one Hermitian operator** `V⁻¹ ⟨K⟩ - b² / M`, where
`0² / 0 = 0`, at every positive temperature and at temperature zero. If `M` vanishes, then so does
`b`. -/
theorem proposition_1_single [Nonempty n]
    {H : ℝ → Matrix n n ℂ} (hH : IsTwist H) (e : EigenBasis (H 0)) {O : Matrix n n ℂ}
    (hO : O.IsHermitian) {V : ℝ} (hV : 0 < V) :
    (∀ β, 0 < β → stiffness V β H ≤ e.drude V β (current H) (diamagnetic H) ∧
      e.drude V β (current H) (diamagnetic H) ≤
        boundOne V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H) O ∧
      (staticForm V (gibbs β (H 0)) (H 0) O O = 0 →
        staticLin V (gibbs β (H 0)) (current H) O = 0)) ∧
    (staticForm V e.groundState (H 0) O O = 0 →
      staticLin V e.groundState (current H) O = 0) ∧
    stiffnessZero V H ≤ (e.drudeZero V (current H) (diamagnetic H) : EReal) ∧
    e.drudeZero V (current H) (diamagnetic H) ≤
      boundOne V e.groundState (H 0) (current H) (diamagnetic H) O := by
  unfold boundOne
  have hfam : ∀ _ : Unit, O.IsHermitian := fun _ => hO
  have hval : ∀ ρ : Matrix n n ℂ, trialBound V ρ (H 0) (current H) (diamagnetic H)
      (fun _ : Unit => O) (fun _ => staticLin V ρ (current H) O * (staticForm V ρ (H 0) O O)⁻¹) =
      V⁻¹ * (expect ρ (diamagnetic H)).re - staticLin V ρ (current H) O ^ 2 *
        (staticForm V ρ (H 0) O O)⁻¹ := by
    intro ρ
    simp only [trialBound, dotProduct, mulVec, Finset.univ_unique, Finset.sum_singleton,
      staticVec, staticGram, of_apply]
    rcases eq_or_ne (staticForm V ρ (H 0) O O) 0 with h | h
    · rw [h]; simp
    · field_simp
      ring
  refine ⟨fun β hβ => ?_, fun h =>
    e.staticLin_eq_zero e.elem_groundState e.passive_groundProb hV hO h _, ?_⟩
  · have h1 := theorem_1 hH e hfam hV hβ
    refine ⟨h1.1, ?_, fun h => e.staticLin_eq_zero (e.elem_gibbs β) (e.passive_prob hβ) hV hO h _⟩
    rw [← hval]
    exact h1.2.1.trans (h1.2.2.2 ⟨_, rfl⟩)
  · have h1 := theorem_1_zero hH e hfam hV
    refine ⟨h1.2.2.1, ?_⟩
    rw [← hval]
    exact h1.2.2.2.1.trans (h1.2.2.2.2.2 ⟨_, rfl⟩)

/-- **Proposition 1, item 2.** Let `B` be an upper bound of the stiffness `D` at all positive
temperatures, itself bounded above. If the transition temperature `T₀ > 0` obeys the jump relation
`T₀ = c D(T₀⁻)` with `c > 0`, then `T₀ ≤ c limsup B(T')` for `T' → T₀` from below, and `T₀` is at
most the supremum of the admissible temperatures, which is finite. If `B` is continuous and
`T > c B(T)` for all `T` above `T₁ ≥ 0`, then `T₀ ≤ T₁`, and the supremum is `T₁` if
`T₁ = c B(T₁)`. -/
theorem proposition_1_transition {D B : ℝ → ℝ} {c T₀ b : ℝ} (hc : 0 < c) (hT₀ : 0 < T₀)
    (hDB : ∀ T, 0 < T → D T ≤ B T) (hB : ∀ T, 0 < T → B T ≤ b) {D₀ : ℝ}
    (hD₀ : Tendsto D (𝓝[<] T₀) (𝓝 D₀)) (hjump : T₀ = c * D₀) :
    (T₀ : EReal) ≤ (c : EReal) * limsup (fun T' => (B T' : EReal)) (𝓝[<] T₀) ∧
    BddAbove (admissible c B) ∧ T₀ ≤ sSup (admissible c B) ∧
    ∀ T₁ : ℝ, 0 ≤ T₁ → ContinuousOn B (Set.Ioi 0) → (∀ T, T₁ < T → c * B T < T) →
      T₀ ≤ T₁ ∧ (T₁ = c * B T₁ → sSup (admissible c B) = T₁) := by
  have hev : ∀ T : ℝ, 0 < T → ∀ᶠ T' in 𝓝[<] T, 0 < T' := fun T hT =>
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)
  have h1 : (T₀ : EReal) ≤ (c : EReal) * limsup (fun T' => (B T' : EReal)) (𝓝[<] T₀) := by
    have h2 : (D₀ : EReal) ≤ limsup (fun T' => (B T' : EReal)) (𝓝[<] T₀) := by
      have h3 : limsup (fun T' => (D T' : EReal)) (𝓝[<] T₀) = (D₀ : EReal) :=
        ((continuous_coe_real_ereal.tendsto _).comp hD₀).limsup_eq
      rw [← h3]
      refine limsup_le_limsup ?_
      filter_upwards [hev T₀ hT₀] with T' hT'
      exact EReal.coe_le_coe_iff.2 (hDB T' hT')
    have h4 : (T₀ : EReal) = (c : EReal) * (D₀ : EReal) := by rw [← EReal.coe_mul, ← hjump]
    rw [h4]
    exact mul_le_mul_of_nonneg_left h2 (EReal.coe_nonneg.2 hc.le)
  have hbdd : ∀ T ∈ admissible c B, T ≤ max 0 (c * b) := by
    rintro T (hT | ⟨hT, hle⟩)
    · rw [Set.mem_singleton_iff.1 hT]
      exact le_max_left _ _
    · refine le_max_of_le_right ?_
      have h2 : limsup (fun T' => (B T' : EReal)) (𝓝[<] T) ≤ (b : EReal) := by
        refine limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [hev T hT] with T' hT'
        exact EReal.coe_le_coe_iff.2 (hB T' hT')
      have h3 := hle.trans (mul_le_mul_of_nonneg_left h2 (EReal.coe_nonneg.2 hc.le))
      rw [← EReal.coe_mul] at h3
      exact EReal.coe_le_coe_iff.1 h3
  refine ⟨h1, ⟨_, hbdd⟩, le_csSup ⟨_, hbdd⟩ (Or.inr ⟨hT₀, h1⟩), fun T₁ hT₁ hcont habove => ?_⟩
  have hlim : ∀ T : ℝ, 0 < T → limsup (fun T' => (B T' : EReal)) (𝓝[<] T) = (B T : EReal) := by
    intro T hT
    have h2 : Tendsto B (𝓝[<] T) (𝓝 (B T)) :=
      (hcont.continuousAt (Ioi_mem_nhds hT)).tendsto.mono_left nhdsWithin_le_nhds
    exact ((continuous_coe_real_ereal.tendsto _).comp h2).limsup_eq
  have hmem : ∀ T : ℝ, 0 < T →
      (T : EReal) ≤ (c : EReal) * limsup (fun T' => (B T' : EReal)) (𝓝[<] T) → T ≤ T₁ := by
    intro T hT h2
    by_contra hlt
    rw [not_le] at hlt
    rw [hlim T hT, ← EReal.coe_mul] at h2
    exact absurd (EReal.coe_le_coe_iff.1 h2) (not_le.2 (habove T hlt))
  refine ⟨hmem T₀ hT₀ h1, fun hcross => IsGreatest.csSup_eq ⟨?_, ?_⟩⟩
  · rcases hT₁.eq_or_lt with h2 | h2
    · exact Or.inl h2.symm
    · refine Or.inr ⟨h2, ?_⟩
      rw [hlim T₁ h2, ← EReal.coe_mul, ← hcross]
  · rintro T (hT | ⟨hT, hle⟩)
    · rw [Set.mem_singleton_iff.1 hT]
      exact hT₁
    · exact hmem T hT hle

end MazurDual
