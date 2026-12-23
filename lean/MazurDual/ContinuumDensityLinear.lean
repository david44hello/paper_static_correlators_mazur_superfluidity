/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.ContinuumMean
public import MazurDual.QuadraticReduction

/-!
# The correlators as linear and bilinear maps

On the vector space of phases `b` is linear and `M` is a positive semidefinite symmetric bilinear
form. In a finite-dimensional subspace the optimal phase exists.
-/

@[expose] public section

open MeasureTheory

namespace MazurDual

/-- A positive semidefinite symmetric form `M` represents, on a finite-dimensional subspace, every
linear functional that vanishes wherever `M v v = 0`. -/
theorem exists_form_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (M : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hsymm : ∀ v w, M v w = M w v) (W : Submodule ℝ E) [FiniteDimensional ℝ W] (b : E →ₗ[ℝ] ℝ)
    (hb : ∀ v, M v v = 0 → b v = 0) : ∃ v ∈ W, ∀ w ∈ W, M v w = b w := by
  let A : W →ₗ[ℝ] Module.Dual ℝ W := M.domRestrict₁₂ W W
  have hA : ∀ v w : W, A v w = M v w := fun _ _ => rfl
  have hmem : b.domRestrict W ∈ LinearMap.range A.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro w hw
    refine hb w ?_
    rw [← hA, LinearMap.mem_ker.1 hw, LinearMap.zero_apply]
  obtain ⟨f, hf⟩ := hmem
  obtain ⟨v, rfl⟩ := (Module.evalEquiv ℝ W).surjective f
  refine ⟨v, v.2, fun w hw => ?_⟩
  have h := LinearMap.congr_fun hf ⟨w, hw⟩
  rw [LinearMap.dualMap_apply, Module.evalEquiv_apply, Module.Dual.eval_apply, hA,
    LinearMap.domRestrict_apply] at h
  rw [hsymm, h]

/-- A positive semidefinite symmetric form vanishes on `v` if `M v v = 0`. -/
theorem form_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (M : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hsymm : ∀ v w, M v w = M w v) (hpos : ∀ v, 0 ≤ M v v) (u : E) {v : E} (hv : M v v = 0) :
    M u v = 0 := by
  by_contra h
  have h1 := hpos (u + (-(M u u + 1) / (2 * M u v)) • v)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hv,
    hsymm v u, mul_zero, add_zero] at h1
  have h2 : -(M u u + 1) / (2 * M u v) * M u v = -(M u u + 1) / 2 := by
    field_simp
  rw [h2] at h1
  linarith

/-- The least value of the quadratic bound over the sum of `𝒱` and the multiples of `Φ₂`. It is
taken at `Φ₁ + (r / s) (Φ₂ - P)`. -/
theorem isLeast_sup_span {E : Type*} [AddCommGroup E] [Module ℝ E] (M : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hsymm : ∀ v w, M v w = M w v) (hpos : ∀ v, 0 ≤ M v v) (b : E →ₗ[ℝ] ℝ) {χ : ℝ}
    (hb : ∀ v, b v ^ 2 ≤ χ * M v v) (K : ℝ) (𝒱 : Submodule ℝ E) {Φ₁ Φ₂ P : E} (hΦ₁ : Φ₁ ∈ 𝒱)
    (hopt : ∀ v ∈ 𝒱, M Φ₁ v = b v) (hP : P ∈ 𝒱) (hproj : ∀ v ∈ 𝒱, M (Φ₂ - P) v = 0) :
    IsLeast ((fun v => K - 2 * b v + M v v) ''
        ((𝒱 ⊔ Submodule.span ℝ {Φ₂} : Submodule ℝ E) : Set E))
      (K - b Φ₁ - (b Φ₂ - M Φ₂ Φ₁) ^ 2 * (M (Φ₂ - P) (Φ₂ - P))⁻¹) := by
  have hs := (quadratic_gain M hsymm hpos b hb K 𝒱 hΦ₁ hopt hP hproj).2.2.1
  have h1 : M Φ₂ Φ₁ = b P := by
    have h := hproj Φ₁ hΦ₁
    rw [map_sub, LinearMap.sub_apply, hsymm P, hopt P hP] at h
    linarith
  have h2 : M (Φ₂ - P) Φ₂ = M (Φ₂ - P) (Φ₂ - P) := by
    rw [map_sub (M (Φ₂ - P)) Φ₂ P, hproj P hP, sub_zero]
  have h3 : (b Φ₂ - M Φ₂ Φ₁) * (M (Φ₂ - P) (Φ₂ - P))⁻¹ * M (Φ₂ - P) (Φ₂ - P) =
      b Φ₂ - M Φ₂ Φ₁ := by
    by_cases hr : b Φ₂ - M Φ₂ Φ₁ = 0
    · rw [hr, zero_mul, zero_mul]
    · rw [mul_assoc, inv_mul_cancel₀ (hs hr).ne', mul_one]
  have hmem : Φ₁ + ((b Φ₂ - M Φ₂ Φ₁) * (M (Φ₂ - P) (Φ₂ - P))⁻¹) • (Φ₂ - P) ∈
      𝒱 ⊔ Submodule.span ℝ {Φ₂} :=
    Submodule.add_mem _ (Submodule.mem_sup_left hΦ₁) (Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self Φ₂))
        (Submodule.mem_sup_left hP)))
  have hopt' : ∀ v ∈ 𝒱 ⊔ Submodule.span ℝ {Φ₂},
      M (Φ₁ + ((b Φ₂ - M Φ₂ Φ₁) * (M (Φ₂ - P) (Φ₂ - P))⁻¹) • (Φ₂ - P)) v = b v := by
    intro v hv
    obtain ⟨w, hw, _, hy, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hopt w hw, hproj w hw, h2, h3, hsymm Φ₁ Φ₂]
    ring
  convert! (quadratic_gain M hsymm hpos b hb K (𝒱 ⊔ Submodule.span ℝ {Φ₂}) hmem hopt'
    (Φ₂ := 0) (P := 0) (Submodule.zero_mem _) (by simp)).1 using 1
  rw [map_add, map_smul, map_sub b, smul_eq_mul, h1]
  ring

namespace Continuum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {S : Continuum ι d} {κ : Type}

theorem linPhase_add (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) {p : κ → ℝ}
    (hp : IsMixture p) {Φ Ψ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (hΨ : IsPhase Ψ) :
    S.linPhase e p (Φ + Ψ) = S.linPhase e p Φ + S.linPhase e p Ψ := by
  have := isProbabilityMeasure_positionLaw e hp
  have cΦ := fun q => continuous_gradPhase S hΦ q
  have cΨ := fun q => continuous_gradPhase S hΨ q
  have i1 : Integrable (fun r => ∑ j : ι, S.gradPhase Φ (j, S.x) r) (S.positionLaw e p) :=
    integrable_of_continuous (by fun_prop)
  have i2 : Integrable (fun r => ∑ j : ι, S.gradPhase Ψ (j, S.x) r) (S.positionLaw e p) :=
    integrable_of_continuous (by fun_prop)
  rw [linPhase_eq hS e hp (hΦ.add hΨ), linPhase_eq hS e hp hΦ, linPhase_eq hS e hp hΨ, ← mul_add,
    ← integral_add i1 i2]
  simp only [gradPhase_add hΦ hΨ, Finset.sum_add_distrib]

theorem linPhase_smul (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) {p : κ → ℝ}
    (hp : IsMixture p) (c : ℝ) {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) :
    S.linPhase e p (c • Φ) = c * S.linPhase e p Φ := by
  rw [linPhase_eq hS e hp (hΦ.smul c), linPhase_eq hS e hp hΦ]
  simp only [gradPhase_smul, ← Finset.mul_sum]
  rw [integral_const_mul]
  ring

theorem formPhase_symm (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) {p : κ → ℝ}
    (hp : IsMixture p) {Φ Ψ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (hΨ : IsPhase Ψ) :
    S.formPhase e p Φ Ψ = S.formPhase e p Ψ Φ := by
  rw [formPhase_eq hS e hp hΦ hΨ, formPhase_eq hS e hp hΨ hΦ]
  simp only [mul_comm (S.gradPhase Φ _ _)]

theorem formPhase_add_left (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) {p : κ → ℝ}
    (hp : IsMixture p) {Φ Φ' Ψ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (hΦ' : IsPhase Φ')
    (hΨ : IsPhase Ψ) :
    S.formPhase e p (Φ + Φ') Ψ = S.formPhase e p Φ Ψ + S.formPhase e p Φ' Ψ := by
  have := isProbabilityMeasure_positionLaw e hp
  have cΦ := fun q => continuous_gradPhase S hΦ q
  have cΦ' := fun q => continuous_gradPhase S hΦ' q
  have cΨ := fun q => continuous_gradPhase S hΨ q
  have i1 : Integrable (fun r => ∑ q, S.gradPhase Φ q r * S.gradPhase Ψ q r)
      (S.positionLaw e p) := integrable_of_continuous (by fun_prop)
  have i2 : Integrable (fun r => ∑ q, S.gradPhase Φ' q r * S.gradPhase Ψ q r)
      (S.positionLaw e p) := integrable_of_continuous (by fun_prop)
  rw [formPhase_eq hS e hp (hΦ.add hΦ') hΨ, formPhase_eq hS e hp hΦ hΨ,
    formPhase_eq hS e hp hΦ' hΨ, ← mul_add, ← integral_add i1 i2]
  simp only [gradPhase_add hΦ hΦ', add_mul, Finset.sum_add_distrib]

theorem formPhase_smul_left (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) {p : κ → ℝ}
    (hp : IsMixture p) (c : ℝ) {Φ Ψ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (hΨ : IsPhase Ψ) :
    S.formPhase e p (c • Φ) Ψ = c * S.formPhase e p Φ Ψ := by
  rw [formPhase_eq hS e hp (hΦ.smul c) hΨ, formPhase_eq hS e hp hΦ hΨ]
  simp only [gradPhase_smul, mul_assoc, ← Finset.mul_sum]
  rw [integral_const_mul]
  ring

theorem formPhase_self_nonneg (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) {p : κ → ℝ}
    (hp : IsMixture p) {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) : 0 ≤ S.formPhase e p Φ Φ := by
  rw [formPhase_eq hS e hp hΦ hΦ]
  exact mul_nonneg (inv_nonneg.2 (mul_pos hS.m_pos (volume_pos hS)).le)
    (integral_nonneg fun r => Finset.sum_nonneg fun q _ => mul_self_nonneg _)

/-- The correlator `b` as a linear functional on the phases. -/
noncomputable def linMap (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) {p : κ → ℝ}
    (hp : IsMixture p) : phases ι d →ₗ[ℝ] ℝ where
  toFun := fun Φ => S.linPhase e p Φ
  map_add' := fun Φ Ψ => linPhase_add hS e hp Φ.2 Ψ.2
  map_smul' := fun c Φ => linPhase_smul hS e hp c Φ.2

/-- The correlator `M` as a bilinear form on the phases. -/
noncomputable def formMap (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) {p : κ → ℝ}
    (hp : IsMixture p) : phases ι d →ₗ[ℝ] phases ι d →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun Φ Ψ => S.formPhase e p Φ Ψ)
    (fun Φ Φ' Ψ => formPhase_add_left hS e hp Φ.2 Φ'.2 Ψ.2)
    (fun c Φ Ψ => formPhase_smul_left hS e hp c Φ.2 Ψ.2)
    (fun Φ Ψ Ψ' => by
      rw [formPhase_symm hS e hp Φ.2 (Ψ + Ψ').2, formPhase_symm hS e hp Φ.2 Ψ.2,
        formPhase_symm hS e hp Φ.2 Ψ'.2]
      exact formPhase_add_left hS e hp Ψ.2 Ψ'.2 Φ.2)
    (fun c Φ Ψ => by
      rw [formPhase_symm hS e hp Φ.2 (c • Ψ).2, formPhase_symm hS e hp Φ.2 Ψ.2]
      exact formPhase_smul_left hS e hp c Ψ.2 Φ.2)

theorem linMap_apply (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) {p : κ → ℝ}
    (hp : IsMixture p) (Φ : phases ι d) : linMap hS e hp Φ = S.linPhase e p Φ := rfl

theorem formMap_apply (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) {p : κ → ℝ}
    (hp : IsMixture p) (Φ Ψ : phases ι d) : formMap hS e hp Φ Ψ = S.formPhase e p Φ Ψ := rfl

/-! ## Integrals over the densities -/

theorem borelSpace_pair (d : ℕ) :
    BorelSpace (UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) := Prod.borelSpace

theorem borelSpace_triple (d : ℕ) :
    BorelSpace (UnitAddTorus (Fin d) × UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) :=
  have := borelSpace_pair d
  Prod.borelSpace

/-- The integral over the one-body density. -/
theorem integral_density (e : S.FormEigenBasis 0 κ) {p : κ → ℝ} (hp : IsMixture p)
    {g : UnitAddTorus (Fin d) → ℝ} (hg : Continuous g) :
    ∫ r, g r ∂S.density e p = ∫ r, ∑ j : ι, g (position j r) ∂S.positionLaw e p := by
  have := isProbabilityMeasure_positionLaw e hp
  have hc : ∀ j : ι, Continuous (position j : Positions ι d → _) := continuous_position
  rw [density, integral_finsetSum_measure fun j _ => ?_, integral_finsetSum _ fun j _ => ?_]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_map (hc j).measurable.aemeasurable hg.aestronglyMeasurable]
  · exact integrable_of_continuous (hg.comp (hc j))
  · exact integrable_of_continuous hg

/-- The integral over the two-body density. -/
theorem integral_pairDensity (e : S.FormEigenBasis 0 κ) {p : κ → ℝ} (hp : IsMixture p)
    {g : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) → ℝ} (hg : Continuous g) :
    ∫ q, g q ∂S.pairDensity e p = ∫ r, ∑ j : ι, ∑ k ∈ Finset.univ.erase j,
      g (position j r, position k r) ∂S.positionLaw e p := by
  have := isProbabilityMeasure_positionLaw e hp
  have := borelSpace_pair d
  have hc : ∀ j k : ι, Continuous fun r : Positions ι d => (position j r, position k r) :=
    fun j k => (continuous_position j).prodMk (continuous_position k)
  have hi : ∀ j k : ι,
      Integrable g ((S.positionLaw e p).map fun r => (position j r, position k r)) :=
    fun _ _ => integrable_of_continuous hg
  have hi' : ∀ j k : ι, Integrable (fun r => g (position j r, position k r))
      (S.positionLaw e p) := fun j k => integrable_of_continuous (hg.comp (hc j k))
  rw [pairDensity, integral_finsetSum_measure fun j _ => integrable_finsetSum_measure.2
    fun k _ => hi j k, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi' j k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum_measure fun k _ => hi j k, integral_finsetSum _ fun k _ => hi' j k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_map (hc j k).measurable.aemeasurable hg.aestronglyMeasurable]

/-- The integral over the three-body density. -/
theorem integral_tripleDensity (e : S.FormEigenBasis 0 κ) {p : κ → ℝ} (hp : IsMixture p)
    {g : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) × UnitAddTorus (Fin d) → ℝ}
    (hg : Continuous g) :
    ∫ q, g q ∂S.tripleDensity e p = ∫ r, ∑ j : ι, ∑ k ∈ Finset.univ.erase j,
      ∑ l ∈ (Finset.univ.erase j).erase k,
        g (position j r, position k r, position l r) ∂S.positionLaw e p := by
  have := isProbabilityMeasure_positionLaw e hp
  have := borelSpace_triple d
  have hc : ∀ j k l : ι,
      Continuous fun r : Positions ι d => (position j r, position k r, position l r) :=
    fun j k l => (continuous_position j).prodMk
      ((continuous_position k).prodMk (continuous_position l))
  have hi : ∀ j k l : ι, Integrable g
      ((S.positionLaw e p).map fun r => (position j r, position k r, position l r)) :=
    fun _ _ _ => integrable_of_continuous hg
  have hi' : ∀ j k l : ι, Integrable (fun r => g (position j r, position k r, position l r))
      (S.positionLaw e p) := fun j k l => integrable_of_continuous (hg.comp (hc j k l))
  rw [tripleDensity, integral_finsetSum_measure fun j _ => integrable_finsetSum_measure.2
    fun k _ => integrable_finsetSum_measure.2 fun l _ => hi j k l,
    integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => integrable_finsetSum _
      fun l _ => hi' j k l]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum_measure fun k _ => integrable_finsetSum_measure.2 fun l _ => hi j k l,
    integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi' j k l]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum_measure fun l _ => hi j k l, integral_finsetSum _ fun l _ => hi' j k l]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_map (hc j k l).measurable.aemeasurable hg.aestronglyMeasurable]

end Continuum

end MazurDual
