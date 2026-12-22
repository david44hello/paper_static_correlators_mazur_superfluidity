/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.ContinuumForm
public import MazurDual.ContinuumSpectrum
public import MazurDual.ContinuumDensityPhase

/-!
# Averages in mixtures of eigenstates
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace MazurDual

namespace Continuum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {S : Continuum ι d} {κ : Type}

theorem isMixture_prob (hS : S.IsAdmissible) [Nonempty κ] (e : S.FormEigenBasis 0 κ) {β : ℝ}
    (hβ : 0 < β) : IsMixture (e.prob β) := by
  have hs := summable_partition hS e hβ
  have hpos : 0 < e.partition β :=
    hs.tsum_pos (fun _ => (Real.exp_pos _).le) (Classical.arbitrary κ) (Real.exp_pos _)
  refine ⟨fun n => div_nonneg (Real.exp_pos _).le hpos.le, ?_⟩
  have h := hs.hasSum.div_const (e.partition β)
  rwa [show ∑' n, Real.exp (-β * e.energy n) = e.partition β from rfl, div_self hpos.ne'] at h

/-- There are finitely many ground states, and at least one. -/
theorem finite_ground (hS : S.IsAdmissible) [Nonempty κ] (e : S.FormEigenBasis 0 κ) :
    {n | ∀ k, e.energy n ≤ e.energy k}.Finite ∧ {n | ∀ k, e.energy n ≤ e.energy k}.Nonempty := by
  have hs := summable_partition hS e one_pos
  obtain ⟨n₀⟩ := ‹Nonempty κ›
  have hfin : {n | e.energy n ≤ e.energy n₀}.Finite := by
    have h := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.exp_pos (-1 * e.energy n₀)))
    refine (Filter.eventually_cofinite.1 h).subset fun n hn => ?_
    simp only [Set.mem_ofPred_eq, not_lt, Real.exp_le_exp] at hn ⊢
    linarith
  refine ⟨hfin.subset fun n hn => hn n₀, ?_⟩
  obtain ⟨n, hn, hmin⟩ := Set.exists_min_image _ e.energy hfin ⟨n₀, le_refl (e.energy n₀)⟩
  refine ⟨n, fun k => ?_⟩
  by_cases hk : e.energy k ≤ e.energy n₀
  · exact hmin k hk
  · exact le_trans hn (not_le.1 hk).le

theorem isMixture_groundProb (hS : S.IsAdmissible) [Nonempty κ] (e : S.FormEigenBasis 0 κ) :
    IsMixture e.groundProb := by
  classical
  obtain ⟨hfin, hne⟩ := finite_ground hS e
  have hval : ∀ n, e.groundProb n =
      if n ∈ hfin.toFinset then (hfin.toFinset.card : ℝ)⁻¹ else 0 := by
    intro n
    have hc : Nat.card {k // ∀ l, e.energy k ≤ e.energy l} = hfin.toFinset.card :=
      Nat.card_eq_card_finite_toFinset hfin
    simp only [FormEigenBasis.groundProb, hc, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · intro n
    rw [hval]
    split_ifs <;> positivity
  · have h : HasSum e.groundProb (∑ n ∈ hfin.toFinset, e.groundProb n) :=
      hasSum_sum_of_ne_finset_zero fun n hn => by rw [hval, ite_eq_right hn]
    have h1 : ∑ n ∈ hfin.toFinset, e.groundProb n = 1 := by
      rw [Finset.sum_congr rfl fun n hn => by rw [hval, ite_eq_left hn], Finset.sum_const,
        nsmul_eq_mul, mul_inv_cancel₀]
      exact Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ((Set.Finite.toFinset_nonempty hfin).2 hne))
    rwa [h1] at h

/-! ## The distribution of the positions -/

theorem integrable_norm_sq (u : WaveFn ι d) : Integrable fun r => ‖u r‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)

theorem integral_norm_sq (u : WaveFn ι d) : ∫ r, ‖u r‖ ^ 2 = ‖u‖ ^ 2 := by
  have h : ⟪u, u⟫_ℂ = ((∫ r, ‖u r‖ ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun r => ?_)
    simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, Complex.ofReal_pow]
  rw [inner_self_eq_norm_sq_to_K] at h
  replace h : ((‖u‖ ^ 2 : ℝ) : ℂ) = ((∫ r, ‖u r‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h]
    push_cast
    rfl
  exact (Complex.ofReal_injective h).symm

theorem norm_state (e : S.FormEigenBasis 0 κ) (n : κ) : ‖(e.state n : WaveFn ι d)‖ = 1 := by
  rw [Submodule.norm_coe]
  exact e.state.orthonormal.1 n

theorem lintegral_state (e : S.FormEigenBasis 0 κ) (n : κ) :
    ∫⁻ r, ENNReal.ofReal (‖(e.state n : WaveFn ι d) r‖ ^ 2) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq _)
    (.of_forall fun r => sq_nonneg _), integral_norm_sq, norm_state]
  simp

theorem isProbabilityMeasure_positionLaw (e : S.FormEigenBasis 0 κ) {p : κ → ℝ}
    (hp : IsMixture p) : IsProbabilityMeasure (S.positionLaw e p) := by
  constructor
  rw [positionLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_state, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hp.nonneg hp.hasSum.summable, hp.hasSum.tsum_eq,
    ENNReal.ofReal_one]

theorem positionLaw_absolutelyContinuous (e : S.FormEigenBasis 0 κ) (p : κ → ℝ) :
    S.positionLaw e p ≪ MeasureTheory.volume :=
  Measure.absolutelyContinuous_sum_left fun _ =>
    (withDensity_absolutelyContinuous _ _).smul_left _

/-- A continuous function on a compact space is integrable for every finite measure. -/
theorem integrable_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {g : X → ℝ}
    (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

theorem mean_eq_integral (e : S.FormEigenBasis 0 κ) {p : κ → ℝ} (hp : IsMixture p)
    {g : Positions ι d → ℝ} (hg : Continuous g) : e.mean p g = ∫ r, g r ∂S.positionLaw e p := by
  have := isProbabilityMeasure_positionLaw e hp
  have hi : Integrable g (S.positionLaw e p) := integrable_of_continuous hg
  rw [positionLaw] at hi ⊢
  rw [integral_sum_measure hi, FormEigenBasis.mean]
  refine tsum_congr fun n => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hp.nonneg n), smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul₀
      (integrable_norm_sq _).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (.of_forall fun r => ENNReal.ofReal_lt_top)]
  congr 1
  refine integral_congr_ae (.of_forall fun r => ?_)
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  ring

/-! ## The correlators -/

/-- The correlator `b(Φ) = -(1 / (m V)) ⟨∑ ∂_{j,x} Φ⟩`. -/
theorem linPhase_eq (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) {p : κ → ℝ}
    (hp : IsMixture p) {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) :
    S.linPhase e p Φ = -(S.m * S.volume)⁻¹ *
      ∫ r, ∑ j : ι, S.gradPhase Φ (j, S.x) r ∂S.positionLaw e p := by
  have cΦ := fun q => continuous_gradPhase S hΦ q
  have hg : Continuous fun r => ∑ j : ι, S.gradPhase Φ (j, S.x) r := by fun_prop
  have h : ∀ n, p n * (Complex.I *
      (⟪S.currentOp (e.state n), multiply Φ (e.state n)⟫_ℂ -
        ⟪multiply Φ (e.state n), S.currentOp (e.state n)⟫_ℂ)).re =
      -S.m⁻¹ * (p n * ∫ r, (∑ j : ι, S.gradPhase Φ (j, S.x) r) *
        ‖(e.state n : WaveFn ι d) r‖ ^ 2) := fun n => by
    rw [commutator_current hΦ hS (e.mem_domain n), Complex.ofReal_re]
    ring
  rw [← mean_eq_integral e hp hg, linPhase, FormEigenBasis.mean, tsum_congr h, tsum_mul_left,
    mul_inv]
  ring

theorem energyForm_add_left (hS : S.IsAdmissible) (θ : ℝ) {u v w : WaveFn ι d}
    (hu : u ∈ S.domain) (hv : v ∈ S.domain) (hw : w ∈ S.domain) :
    S.energyForm θ (v + w) u = S.energyForm θ v u + S.energyForm θ w u := by
  rw [← energyForm_symm θ u (v + w), energyForm_add_right hS θ hu hv hw, map_add,
    energyForm_symm, energyForm_symm]

theorem integrable_continuous_mul_norm_sq {g : Positions ι d → ℝ} (hg : Continuous g)
    (u : WaveFn ι d) : Integrable fun r => g r * ‖u r‖ ^ 2 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact (integrable_norm_sq u).bdd_mul hg.aestronglyMeasurable
    (.of_forall fun r => hC r (Set.mem_univ r))

/-- The double commutator `[Φ, [H, Ψ]] = (1/m) ∑ ∇_j Φ · ∇_j Ψ` in the sense of forms. -/
theorem commutator_energy_mixed {Φ Ψ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (hΨ : IsPhase Ψ)
    (hS : S.IsAdmissible) {u : WaveFn ι d} (hu : u ∈ S.domain) :
    S.energyForm 0 (multiply Φ u) (multiply Ψ u) + S.energyForm 0 (multiply Ψ u) (multiply Φ u) -
        S.energyForm 0 (multiply Ψ (multiply Φ u)) u -
        S.energyForm 0 u (multiply Ψ (multiply Φ u)) =
      ((S.m⁻¹ * ∫ r, (∑ q, S.gradPhase Φ q r * S.gradPhase Ψ q r) * ‖u r‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := commutator_energy hΦ hS hu
  have h2 := commutator_energy hΨ hS hu
  have h3 := commutator_energy (hΦ.add hΨ) hS hu
  have dΦ := multiply_mem_domain hΦ hu
  have dΨ := multiply_mem_domain hΨ hu
  have dΦΦ := multiply_mem_domain hΦ dΦ
  have dΨΦ := multiply_mem_domain hΨ dΦ
  have dΨΨ := multiply_mem_domain hΨ dΨ
  have hsq : multiply (Φ + Ψ) (multiply (Φ + Ψ) u) =
      multiply Φ (multiply Φ u) + (multiply Ψ (multiply Φ u) + (multiply Ψ (multiply Φ u) +
        multiply Ψ (multiply Ψ u))) := by
    rw [multiply_add_phase hΦ hΨ u, multiply_add_phase hΦ hΨ, multiply_add hΦ, multiply_add hΨ,
      multiply_comm_phase hΦ hΨ u]
    abel
  have dA := S.domain.add_mem dΨΦ dΨΨ
  have dB := S.domain.add_mem dΨΦ dA
  rw [hsq, multiply_add_phase hΦ hΨ u, energyForm_add_left hS 0 hu dΦΦ dB,
    energyForm_add_left hS 0 hu dΨΦ dA, energyForm_add_left hS 0 hu dΨΦ dΨΨ,
    energyForm_add_right hS 0 hu dΦΦ dB, energyForm_add_right hS 0 hu dΨΦ dA,
    energyForm_add_right hS 0 hu dΨΦ dΨΨ,
    energyForm_add_right hS 0 (S.domain.add_mem dΦ dΨ) dΦ dΨ,
    energyForm_add_left hS 0 dΦ dΦ dΨ, energyForm_add_left hS 0 dΨ dΦ dΨ] at h3
  have cΦ := fun q => continuous_gradPhase S hΦ q
  have cΨ := fun q => continuous_gradPhase S hΨ q
  have hint : ∫ r, (∑ q, S.gradPhase (Φ + Ψ) q r ^ 2) * ‖u r‖ ^ 2 =
      (∫ r, (∑ q, S.gradPhase Φ q r ^ 2) * ‖u r‖ ^ 2) +
        (∫ r, (∑ q, S.gradPhase Ψ q r ^ 2) * ‖u r‖ ^ 2) +
        2 * ∫ r, (∑ q, S.gradPhase Φ q r * S.gradPhase Ψ q r) * ‖u r‖ ^ 2 := by
    have i1 := integrable_continuous_mul_norm_sq (g := fun r => ∑ q, S.gradPhase Φ q r ^ 2)
      (by fun_prop) u
    have i2 := integrable_continuous_mul_norm_sq (g := fun r => ∑ q, S.gradPhase Ψ q r ^ 2)
      (by fun_prop) u
    have i3 := integrable_continuous_mul_norm_sq
      (g := fun r => ∑ q, S.gradPhase Φ q r * S.gradPhase Ψ q r) (by fun_prop) u
    have i12 : Integrable fun r => (∑ q, S.gradPhase Φ q r ^ 2) * ‖u r‖ ^ 2 +
        (∑ q, S.gradPhase Ψ q r ^ 2) * ‖u r‖ ^ 2 := i1.add i2
    rw [← integral_const_mul, ← integral_add i1 i2, ← integral_add i12 (i3.const_mul 2)]
    refine integral_congr_ae (.of_forall fun r => ?_)
    beta_reduce
    rw [← mul_assoc, ← add_mul, ← add_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [gradPhase_add hΦ hΨ]
    ring
  rw [hint] at h3
  push_cast at h1 h2 h3 ⊢
  linear_combination (h3 - h1 - h2) / 2

/-- The correlator `M(Φ, Ψ) = (1 / (m V)) ⟨∑ ∇_j Φ · ∇_j Ψ⟩`. -/
theorem formPhase_eq (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) {p : κ → ℝ}
    (hp : IsMixture p) {Φ Ψ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (hΨ : IsPhase Ψ) :
    S.formPhase e p Φ Ψ = (S.m * S.volume)⁻¹ *
      ∫ r, ∑ q, S.gradPhase Φ q r * S.gradPhase Ψ q r ∂S.positionLaw e p := by
  have cΦ := fun q => continuous_gradPhase S hΦ q
  have cΨ := fun q => continuous_gradPhase S hΨ q
  have hg : Continuous fun r => ∑ q, S.gradPhase Φ q r * S.gradPhase Ψ q r := by fun_prop
  have h : ∀ n, p n *
      (S.energyForm 0 (multiply Φ (e.state n)) (multiply Ψ (e.state n)) +
        S.energyForm 0 (multiply Ψ (e.state n)) (multiply Φ (e.state n)) -
        S.energyForm 0 (multiply Ψ (multiply Φ (e.state n))) (e.state n) -
        S.energyForm 0 (e.state n) (multiply Ψ (multiply Φ (e.state n)))).re =
      S.m⁻¹ * (p n * ∫ r, (∑ q, S.gradPhase Φ q r * S.gradPhase Ψ q r) *
        ‖(e.state n : WaveFn ι d) r‖ ^ 2) := fun n => by
    rw [commutator_energy_mixed hΦ hΨ hS (e.mem_domain n), Complex.ofReal_re]
    ring
  rw [← mean_eq_integral e hp hg, formPhase, FormEigenBasis.mean, tsum_congr h, tsum_mul_left,
    mul_inv]
  ring

theorem volume_pos (hS : S.IsAdmissible) : 0 < S.volume :=
  Finset.prod_pos fun a _ => hS.L_pos a

theorem fraction_pos (hS : S.IsAdmissible) [Nonempty ι] : 0 < S.fraction :=
  div_pos (mul_pos hS.m_pos (volume_pos hS)) (Nat.cast_pos.2 Fintype.card_pos)

theorem phaseDensity_eq (Φ : Positions ι d → ℝ) (r : Positions ι d) :
    S.phaseDensity Φ r = ∑ q, S.gradPhase Φ q r * S.gradPhase Φ q r +
      2 * ∑ j : ι, S.gradPhase Φ (j, S.x) r + Fintype.card ι := by
  have h1 : ∑ q : ι × Fin d, S.gradPhase Φ q r * (if q.2 = S.x then 1 else 0) =
      ∑ j : ι, S.gradPhase Φ (j, S.x) r := by
    rw [Fintype.sum_prod_type]
    simp
  have h2 : ∑ q : ι × Fin d, (if q.2 = S.x then (1 : ℝ) else 0) = Fintype.card ι := by
    rw [Fintype.sum_prod_type]
    simp
  rw [← h1, ← h2, phaseDensity, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

theorem continuous_phaseDensity (S : Continuum ι d) {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) :
    Continuous (S.phaseDensity Φ) := by
  have cΦ := fun q => continuous_gradPhase S hΦ q
  unfold phaseDensity
  fun_prop

/-- The phase bound in terms of the correlators, `V⁻¹ ⟨K⟩ - 2 b(Φ) + M(Φ, Φ)` times `m V / N`. -/
theorem phaseBound_eq (hS : S.IsAdmissible) [Nonempty ι] (e : S.FormEigenBasis 0 κ) {p : κ → ℝ}
    (hp : IsMixture p) {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) :
    S.phaseBound e p Φ = S.fraction * (S.volume⁻¹ * (Fintype.card ι / S.m) -
      2 * S.linPhase e p Φ + S.formPhase e p Φ Φ) := by
  have := isProbabilityMeasure_positionLaw e hp
  have cΦ := fun q => continuous_gradPhase S hΦ q
  have i1 : Integrable (fun r => ∑ q, S.gradPhase Φ q r * S.gradPhase Φ q r)
      (S.positionLaw e p) := integrable_of_continuous (by fun_prop)
  have i2 : Integrable (fun r => 2 * ∑ j : ι, S.gradPhase Φ (j, S.x) r)
      (S.positionLaw e p) := integrable_of_continuous (by fun_prop)
  have i12 : Integrable (fun r => ∑ q, S.gradPhase Φ q r * S.gradPhase Φ q r +
      2 * ∑ j : ι, S.gradPhase Φ (j, S.x) r) (S.positionLaw e p) := i1.add i2
  have hm := hS.m_pos.ne'
  have hV := (volume_pos hS).ne'
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [phaseBound, mean_eq_integral e hp (continuous_phaseDensity S hΦ), linPhase_eq hS e hp hΦ,
    formPhase_eq hS e hp hΦ hΦ]
  simp only [phaseDensity_eq]
  rw [integral_add i12 (integrable_const _), integral_add i1 i2, integral_const_mul,
    integral_const, probReal_univ, one_smul, fraction]
  field_simp
  ring

end Continuum

end MazurDual
