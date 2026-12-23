/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.ContinuumMean
public import MazurDual.ContinuumDensityLinear
public import MazurDual.HarmonicMean
public import MazurDual.QuadraticReduction

/-!
# Theorem 4, items 1 and 2: one-body and two-body phases
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff

namespace MazurDual

namespace Continuum

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} {S : Continuum ι d} {κ : Type}

/-- A one-body function gives a phase, and its bound depends on the one-body density only. -/
theorem phaseBound_oneBodyPhase (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) {p : κ → ℝ}
    (hp : IsMixture p) {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsOneBody φ) :
    IsPhase (oneBodyPhase (ι := ι) φ) ∧
    S.phaseBound e p (oneBodyPhase φ) = (Fintype.card ι : ℝ)⁻¹ *
      ∫ r, ∑ a, (S.gradOne φ a r + if a = S.x then 1 else 0) ^ 2 ∂S.density e p := by
  have hΦ := isPhase_oneBodyPhase (ι := ι) hφ
  have cφ := fun a => continuous_gradOne S hφ a
  refine ⟨hΦ, ?_⟩
  rw [phaseBound, mean_eq_integral e hp (continuous_phaseDensity S hΦ),
    integral_density e hp (by fun_prop)]
  simp only [phaseDensity, Fintype.sum_prod_type, gradPhase_oneBodyPhase]

omit [Nonempty ι] in
/-- The one-body density is absolutely continuous in the direction `x`. -/
theorem density_map_absolutelyContinuous (e : S.FormEigenBasis 0 κ) (p : κ → ℝ) (a : Fin d) :
    (S.density e p).map (fun r => r a) ≪ (MeasureTheory.volume : Measure _) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [Measure.map_apply (measurable_pi_apply a) hs, density, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Measure.map_apply (continuous_position j).measurable (measurable_pi_apply a hs)]
  refine positionLaw_absolutelyContinuous e p ?_
  exact (Measure.quasiMeasurePreserving_eval
    (fun _ : ι × Fin d => (MeasureTheory.volume : Measure UnitAddCircle)) (j, a)).preimage_null h0

omit [Nonempty ι] in
/-- A function of one coordinate as a one-body function, and its gradient. -/
theorem gradOne_coordinate (hS : S.IsAdmissible) (φ : UnitAddCircle → ℝ) (a : Fin d)
    (r : UnitAddTorus (Fin d)) :
    S.gradOne (fun r => S.L S.x * φ (r S.x)) a r =
      if a = S.x then deriv (fun s : ℝ => φ (r S.x + (s : UnitAddCircle))) 0 else 0 := by
  split_ifs with ha
  · subst ha
    simp only [gradOne, Pi.add_apply, Pi.single_eq_same]
    rw [deriv_const_mul_field, inv_mul_cancel_left₀ (hS.L_pos _).ne']
  · simp only [gradOne, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm ha), add_zero, deriv_const,
      mul_zero]

/-- **Theorem 4, item 1, Saslow's and Leggett's ceilings.** The infimum of the phase bound over all
one-body phases is Saslow's bound for the one-body density, and it is at most Leggett's harmonic
mean of the density. This holds in every mixture of eigenstates, at every temperature `T ≥ 0`. -/
theorem theorem_4_one_body (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) {p : κ → ℝ}
    (hp : IsMixture p) :
    IsGLB {f | ∃ φ : UnitAddTorus (Fin d) → ℝ, IsOneBody φ ∧
      f = S.phaseBound e p (oneBodyPhase φ)} (S.saslow (ι := ι) (S.density e p)) ∧
    S.saslow (ι := ι) (S.density e p) ≤ S.leggett (ι := ι) (S.density e p) := by
  have hbdd : BddBelow (Set.range fun φ : {φ : UnitAddTorus (Fin d) → ℝ // IsOneBody φ} =>
      (Fintype.card ι : ℝ)⁻¹ * ∫ r, ∑ a, (S.gradOne φ.1 a r + if a = S.x then 1 else 0) ^ 2
        ∂S.density e p) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨φ, rfl⟩
    exact mul_nonneg (by positivity)
      (integral_nonneg fun r => Finset.sum_nonneg fun a _ => sq_nonneg _)
  constructor
  · have : Nonempty {φ : UnitAddTorus (Fin d) → ℝ // IsOneBody φ} := ⟨⟨fun _ => 0, contDiff_const⟩⟩
    convert! isGLB_ciInf hbdd using 1
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists, exists_prop]
    refine exists_congr fun φ => and_congr_right fun hφ => ?_
    rw [(phaseBound_oneBodyPhase hS e hp hφ).2, eq_comm]
  · have := isProbabilityMeasure_positionLaw e hp
    have hfin : IsFiniteMeasure (S.density e p) := by
      unfold density
      infer_instance
    have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨φ, hφ, hle⟩ := iInf_le_harmonicMean ((S.density e p).map fun r => r S.x)
      (density_map_absolutelyContinuous e p S.x) (mul_pos hN hε)
    have hφ' : ContDiff ℝ ∞ fun y : ℝ => φ (y : UnitAddCircle) := hφ.of_le le_top
    have h1 : IsOneBody fun r : UnitAddTorus (Fin d) => S.L S.x * φ (r S.x) :=
      contDiff_const.mul (ContDiff.comp (g := fun y : ℝ => φ (y : UnitAddCircle)) hφ'
        (f := fun y : Fin d → ℝ => y S.x) (by fun_prop))
    have hc : Continuous fun r : UnitAddCircle =>
        (deriv (fun s : ℝ => φ (r + (s : UnitAddCircle))) 0 + 1) ^ 2 := by
      have h2 := (continuous_gradOne S h1 S.x).comp
        (f := fun (r : UnitAddCircle) (_ : Fin d) => r) (by fun_prop)
      have h3 : (S.gradOne (fun r => S.L S.x * φ (r S.x)) S.x ∘
          fun (r : UnitAddCircle) (_ : Fin d) => r) =
          fun r => deriv (fun s : ℝ => φ (r + (s : UnitAddCircle))) 0 := by
        funext r
        rw [Function.comp_apply, gradOne_coordinate hS, ite_eq_left rfl]
      rw [h3] at h2
      fun_prop
    refine (ciInf_le hbdd ⟨_, h1⟩).trans ?_
    have h4 : ∫ r, ∑ a, (S.gradOne (fun r => S.L S.x * φ (r S.x)) a r +
        if a = S.x then 1 else 0) ^ 2 ∂S.density e p =
        ∫ r, (deriv (fun s : ℝ => φ (r + (s : UnitAddCircle))) 0 + 1) ^ 2
          ∂(S.density e p).map fun r => r S.x := by
      rw [integral_map (measurable_pi_apply S.x).aemeasurable hc.aestronglyMeasurable]
      refine integral_congr_ae (.of_forall fun r => ?_)
      simp only [gradOne_coordinate hS]
      rw [Finset.sum_eq_single S.x]
      · simp
      · intro a _ ha
        simp [ha]
      · simp
    beta_reduce
    rw [h4, leggett]
    refine (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hN.le)).trans_eq ?_
    rw [mul_add, inv_mul_cancel_left₀ hN.ne']

/-- **Theorem 4, item 2, the correlators of a two-body phase** are integrals over the two-body and
three-body densities. -/
theorem theorem_4_two_body_correlators (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ)
    {p : κ → ℝ} (hp : IsMixture p) {φ : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ}
    (hφ : IsTwoBody φ) :
    IsPhase (twoBodyPhase (ι := ι) φ) ∧
    S.linPhase e p (twoBodyPhase φ) = -(S.m * S.volume)⁻¹ *
      ∫ q, S.gradOne (fun r => φ r q.2) S.x q.1 ∂S.pairDensity e p ∧
    S.formPhase e p (twoBodyPhase φ) (twoBodyPhase φ) = (S.m * S.volume)⁻¹ *
      (∫ q, ∑ a, S.gradOne (fun r => φ r q.2) a q.1 ^ 2 ∂S.pairDensity e p +
        ∫ q, ∑ a, S.gradOne (fun r => φ r q.2.1) a q.1 * S.gradOne (fun r => φ r q.2.2) a q.1
          ∂S.tripleDensity e p) ∧
    ∀ φ₁ : UnitAddTorus (Fin d) → ℝ, IsOneBody φ₁ →
      S.formPhase e p (twoBodyPhase φ) (oneBodyPhase φ₁) = (S.m * S.volume)⁻¹ *
        ∫ q, ∑ a, S.gradOne (fun r => φ r q.2) a q.1 * S.gradOne φ₁ a q.1 ∂S.pairDensity e p := by
  have := isProbabilityMeasure_positionLaw e hp
  have hΦ := isPhase_twoBodyPhase (ι := ι) hφ
  have cφ := fun a => continuous_gradOne_pair S hφ a
  have cpos := fun j : ι => continuous_position (d := d) j
  have cφ₁ : ∀ a, Continuous fun q : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ×
      UnitAddTorus (Fin d) => S.gradOne (fun r => φ r q.2.1) a q.1 := fun a =>
    (cφ a).comp (f := fun q : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ×
      UnitAddTorus (Fin d) => (q.1, q.2.1)) (by fun_prop)
  have cφ₂ : ∀ a, Continuous fun q : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ×
      UnitAddTorus (Fin d) => S.gradOne (fun r => φ r q.2.2) a q.1 := fun a =>
    (cφ a).comp (f := fun q : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ×
      UnitAddTorus (Fin d) => (q.1, q.2.2)) (by fun_prop)
  have c2 : Continuous fun q : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      ∑ a, S.gradOne (fun r => φ r q.2) a q.1 ^ 2 := by fun_prop
  have c3 : Continuous fun q : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ×
      UnitAddTorus (Fin d) => ∑ a, S.gradOne (fun r => φ r q.2.1) a q.1 *
        S.gradOne (fun r => φ r q.2.2) a q.1 := by fun_prop
  refine ⟨hΦ, ?_, ?_, fun φ₁ hφ₁ => ?_⟩
  · rw [linPhase_eq hS e hp hΦ, integral_pairDensity e hp (cφ S.x)]
    simp only [gradPhase_twoBodyPhase hφ]
  · rw [formPhase_eq hS e hp hΦ hΦ, integral_pairDensity e hp c2, integral_tripleDensity e hp c3,
      ← integral_add]
    · congr 1
      refine integral_congr_ae (.of_forall fun r => ?_)
      simp only [gradPhase_twoBodyPhase hφ, Fintype.sum_prod_type]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      simp only [Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ hk]
      simp only [sq]
    · exact integrable_of_continuous (continuous_finsetSum _ fun j _ => continuous_finsetSum _
        fun k _ => c2.comp ((cpos j).prodMk (cpos k)))
    · exact integrable_of_continuous (continuous_finsetSum _ fun j _ => continuous_finsetSum _
        fun k _ => continuous_finsetSum _ fun l _ =>
          c3.comp ((cpos j).prodMk ((cpos k).prodMk (cpos l))))
  · have cφ₁ := fun a => continuous_gradOne S hφ₁ a
    rw [formPhase_eq hS e hp hΦ (isPhase_oneBodyPhase hφ₁), integral_pairDensity e hp
      (by fun_prop)]
    simp only [gradPhase_twoBodyPhase hφ, gradPhase_oneBodyPhase, Fintype.sum_prod_type,
      Finset.sum_mul]
    congr 1
    refine integral_congr_ae (.of_forall fun r => ?_)
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

/-- **Theorem 4, item 2, the gain by one more phase.** Let `𝒱` be a finite-dimensional space of
phases. It contains an optimal phase `Φ₁`, and every phase `Φ₂` has a projection `P` on `𝒱` that is
orthogonal with respect to `M`. With `s = M(Φ₂ - P, Φ₂ - P)` and `r = b(Φ₂) - M(Φ₂, Φ₁)`, the least
phase bound over the sum of `𝒱` and the multiples of `Φ₂` is smaller than the least one over `𝒱` by
`(m V / N) r² / s`, where `0² / 0 = 0`. The gain is strict exactly if `r ≠ 0`, and then `s > 0`. The
last hypothesis is the finite bound on the correlators that the spectral weight of the current
gives. -/
theorem theorem_4_gain (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) {p : κ → ℝ}
    (hp : IsMixture p) (𝒱 : Submodule ℝ (Positions ι d → ℝ)) [FiniteDimensional ℝ 𝒱]
    (h𝒱 : ∀ Φ ∈ 𝒱, IsPhase Φ) {Φ₂ : Positions ι d → ℝ} (hΦ₂ : IsPhase Φ₂) {χ : ℝ}
    (hχ : ∀ Φ, IsPhase Φ → S.linPhase e p Φ ^ 2 ≤ χ * S.formPhase e p Φ Φ) :
    (∃ Φ₁ ∈ 𝒱, ∀ Ψ ∈ 𝒱, S.formPhase e p Φ₁ Ψ = S.linPhase e p Ψ) ∧
    (∃ P ∈ 𝒱, ∀ Ψ ∈ 𝒱, S.formPhase e p (Φ₂ - P) Ψ = 0) ∧
    ∀ Φ₁ ∈ 𝒱, (∀ Ψ ∈ 𝒱, S.formPhase e p Φ₁ Ψ = S.linPhase e p Ψ) →
    ∀ P ∈ 𝒱, (∀ Ψ ∈ 𝒱, S.formPhase e p (Φ₂ - P) Ψ = 0) →
      IsLeast (S.phaseBound e p '' 𝒱) (S.phaseBound e p Φ₁) ∧
      IsLeast (S.phaseBound e p '' (𝒱 ⊔ Submodule.span ℝ {Φ₂} : Submodule ℝ (Positions ι d → ℝ)))
        (S.phaseBound e p Φ₁ - S.fraction * ((S.linPhase e p Φ₂ - S.formPhase e p Φ₂ Φ₁) ^ 2 *
          (S.formPhase e p (Φ₂ - P) (Φ₂ - P))⁻¹)) ∧
      (S.linPhase e p Φ₂ - S.formPhase e p Φ₂ Φ₁ ≠ 0 → 0 < S.formPhase e p (Φ₂ - P) (Φ₂ - P)) ∧
      (0 < S.fraction * ((S.linPhase e p Φ₂ - S.formPhase e p Φ₂ Φ₁) ^ 2 *
          (S.formPhase e p (Φ₂ - P) (Φ₂ - P))⁻¹) ↔
        S.linPhase e p Φ₂ - S.formPhase e p Φ₂ Φ₁ ≠ 0) := by
  let M := formMap hS e hp
  let b := linMap hS e hp
  have hsymm : ∀ v w, M v w = M w v := fun v w => formPhase_symm hS e hp v.2 w.2
  have hpos : ∀ v, 0 ≤ M v v := fun v => formPhase_self_nonneg hS e hp v.2
  have hb : ∀ v, b v ^ 2 ≤ χ * M v v := fun v => hχ v v.2
  have hle : 𝒱 ≤ phases ι d := h𝒱
  let W : Submodule ℝ (phases ι d) := 𝒱.comap (phases ι d).subtype
  have hWfin : FiniteDimensional ℝ W :=
    (Submodule.comapSubtypeEquivOfLe hle).symm.finiteDimensional
  have hWmap : W.map (phases ι d).subtype = 𝒱 := by
    rw [Submodule.map_comap_subtype, inf_eq_right.2 hle]
  have hfrac := fraction_pos hS
  let K : ℝ := S.volume⁻¹ * (Fintype.card ι / S.m)
  have himage : ∀ X : Submodule ℝ (phases ι d),
      S.phaseBound e p '' (X.map (phases ι d).subtype) =
        (S.fraction * ·) '' ((fun v => K - 2 * b v + M v v) '' X) := by
    intro X
    rw [Submodule.map_coe, Set.image_image, Set.image_image]
    exact Set.image_congr fun v _ => phaseBound_eq hS e hp v.2
  have hmono : Monotone (S.fraction * ·) := fun _ _ h => mul_le_mul_of_nonneg_left h hfrac.le
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨v, hv, h⟩ := exists_form_eq M hsymm W b fun v hv => by
      have h := hb v
      rw [hv, mul_zero] at h
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))
    exact ⟨v, hv, fun Ψ hΨ => h ⟨Ψ, hle hΨ⟩ hΨ⟩
  · obtain ⟨v, hv, h⟩ := exists_form_eq M hsymm W (M ⟨Φ₂, hΦ₂⟩) fun v hv =>
      form_eq_zero M hsymm hpos _ hv
    refine ⟨v, hv, fun Ψ hΨ => ?_⟩
    have h1 := h ⟨Ψ, hle hΨ⟩ hΨ
    change M (⟨Φ₂, hΦ₂⟩ - v) ⟨Ψ, hle hΨ⟩ = 0
    rw [map_sub, LinearMap.sub_apply, h1, sub_self]
  · intro Φ₁ hΦ₁ hopt P hP hproj
    obtain ⟨g1, -, g3, g4⟩ := quadratic_gain M hsymm hpos b hb K W (Φ₁ := ⟨Φ₁, hle hΦ₁⟩)
      (Φ₂ := ⟨Φ₂, hΦ₂⟩) (P := ⟨P, hle hP⟩) hΦ₁ (fun v hv => hopt v hv) hP
      (fun v hv => hproj v hv)
    have g2 := isLeast_sup_span M hsymm hpos b hb K W (Φ₁ := ⟨Φ₁, hle hΦ₁⟩)
      (Φ₂ := ⟨Φ₂, hΦ₂⟩) (P := ⟨P, hle hP⟩) hΦ₁ (fun v hv => hopt v hv) hP
      (fun v hv => hproj v hv)
    have hval : S.phaseBound e p Φ₁ = S.fraction * (K - b ⟨Φ₁, hle hΦ₁⟩) := by
      rw [phaseBound_eq hS e hp (h𝒱 Φ₁ hΦ₁), hopt Φ₁ hΦ₁]
      change S.fraction * (K - 2 * b ⟨Φ₁, hle hΦ₁⟩ + b ⟨Φ₁, hle hΦ₁⟩) = _
      ring
    refine ⟨?_, ?_, g3, ?_⟩
    · have h := hmono.map_isLeast g1
      rwa [← himage W, hWmap, ← hval] at h
    · have h := hmono.map_isLeast g2
      have hsup : (W ⊔ Submodule.span ℝ {⟨Φ₂, hΦ₂⟩}).map (phases ι d).subtype =
          𝒱 ⊔ Submodule.span ℝ {Φ₂} := by
        rw [Submodule.map_sup, hWmap, Submodule.map_span, Set.image_singleton]
        rfl
      rw [← himage, hsup] at h
      beta_reduce at h
      rw [mul_sub, ← hval] at h
      exact h
    · rw [mul_pos_iff_of_pos_left hfrac]
      exact g4

end Continuum

end MazurDual
