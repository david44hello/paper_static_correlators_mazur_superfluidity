/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

/-!
# The harmonic mean as the infimum of the energy of a periodic phase in one dimension

A bounded profile `w` with mean one and an energy `∫ w² dν` close to the harmonic mean is
approximated in the mean square by a trigonometric polynomial. The polynomial minus its mean is the
derivative of a smooth periodic function.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace MazurDual

/-- A continuous function on the circle is square integrable for every finite measure. -/
theorem memLp_two_of_continuous (μ : Measure UnitAddCircle) [IsFiniteMeasure μ]
    {q : UnitAddCircle → ℝ} (hq : Continuous q) : MemLp q 2 μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuousOn
  exact MemLp.of_bound hq.aestronglyMeasurable C (.of_forall fun r => hC r (Set.mem_univ r))

/-- A continuous complex function on the circle is integrable. -/
theorem integrable_continuousMap (f : C(UnitAddCircle, ℂ)) :
    Integrable (fun r => f r) (volume : Measure UnitAddCircle) :=
  Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖ (.of_forall f.norm_coe_le_norm)

/-- A trigonometric polynomial minus its mean is the derivative of a smooth periodic function. -/
theorem exists_primitive {f : C(UnitAddCircle, ℂ)}
    (hf : f ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))) :
    ∃ F : UnitAddCircle → ℂ, ContDiff ℝ ⊤ (fun y : ℝ => F (y : UnitAddCircle)) ∧
      ∀ y : ℝ, HasDerivAt (fun s : ℝ => F (s : UnitAddCircle))
        (f (y : UnitAddCircle) - ∫ r, f r) y := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, rfl⟩ := hf
    by_cases hk : k = 0
    · subst hk
      refine ⟨fun _ => 0, contDiff_const, fun y => ?_⟩
      have h : (fourier (T := (1 : ℝ)) 0 (y : UnitAddCircle) -
          ∫ r : UnitAddCircle, fourier (T := (1 : ℝ)) 0 r) = 0 := by
        simp only [fourier_zero]
        simp [measureReal_def]
      rw [h]
      exact hasDerivAt_const y 0
    · have h0 : ∫ r : UnitAddCircle, fourier (T := (1 : ℝ)) k r = 0 :=
        integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index hk one_pos)
      refine ⟨fun r => (2 * Real.pi * Complex.I * k)⁻¹ * fourier (T := (1 : ℝ)) k r, ?_,
        fun y => ?_⟩
      · refine contDiff_const.mul ?_
        simp_rw [fourier_coe_apply]
        exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _).cexp
      · rw [h0, sub_zero]
        convert (hasDerivAt_fourier 1 k y).const_mul (2 * Real.pi * Complex.I * k)⁻¹ using 1
        have h1 : (2 * Real.pi * Complex.I * k : ℂ) ≠ 0 := by
          simp [hk, Real.pi_ne_zero]
        rw [Complex.ofReal_one, div_one, ← mul_assoc, inv_mul_cancel₀ h1, one_mul]
  | zero =>
    refine ⟨fun _ => 0, contDiff_const, fun y => ?_⟩
    simpa using hasDerivAt_const y (0 : ℂ)
  | add f g _ _ hf hg =>
    obtain ⟨F, hF, hF'⟩ := hf
    obtain ⟨G, hG, hG'⟩ := hg
    refine ⟨fun r => F r + G r, hF.add hG, fun y => ?_⟩
    convert (hF' y).add (hG' y) using 1
    simp only [ContinuousMap.add_apply]
    rw [integral_add (integrable_continuousMap f) (integrable_continuousMap g)]
    ring
  | smul c f _ hf =>
    obtain ⟨F, hF, hF'⟩ := hf
    refine ⟨fun r => c * F r, contDiff_const.mul hF, fun y => ?_⟩
    convert (hF' y).const_mul c using 1
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    rw [integral_const_mul]
    ring

/-- Every bounded measurable function `u` is close in the mean square to a continuous function `q`
such that `q` minus its mean is the derivative of a smooth periodic function. -/
theorem exists_phase_approx (μ : Measure UnitAddCircle) [IsFiniteMeasure μ]
    {u : UnitAddCircle → ℝ} (hu : MemLp u 2 μ) {η : ℝ} (hη : 0 < η) :
    ∃ φ q : UnitAddCircle → ℝ, Continuous q ∧
      ContDiff ℝ ⊤ (fun y : ℝ => φ (y : UnitAddCircle)) ∧
      (∀ r, deriv (fun s : ℝ => φ (r + (s : UnitAddCircle))) 0 = q r - ∫ t, q t) ∧
      ∫ r, (q r - u r) ^ 2 ∂μ ≤ η := by
  have hu' : MemLp u (ENNReal.ofReal 2) μ := by simpa using hu
  obtain ⟨g, hg, -⟩ := hu'.exists_boundedContinuous_integral_rpow_sub_le two_pos
    (show 0 < η / 4 by positivity)
  have hg' : ∫ r, (u r - g r) ^ 2 ∂μ ≤ η / 4 := by
    refine le_of_eq_of_le (integral_congr_ae (.of_forall fun r => ?_)) hg
    simp [Real.norm_eq_abs]
  let N : ℝ := μ.real Set.univ
  have hN : 0 ≤ N := measureReal_nonneg
  let κ : ℝ := √(η / (4 * (N + 1)))
  have hκ : 0 < κ := Real.sqrt_pos.2 (by positivity)
  have hκ2 : κ ^ 2 = η / (4 * (N + 1)) := Real.sq_sqrt (by positivity)
  let G : C(UnitAddCircle, ℂ) := ⟨fun r => (g r : ℂ), by fun_prop⟩
  have hG : G ∈ (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]
    trivial
  obtain ⟨f, hf, hfG⟩ := Metric.mem_closure_iff.1 hG κ hκ
  obtain ⟨F, hF, hF'⟩ := exists_primitive hf
  have hq : Continuous fun r => (f r).re := Complex.continuous_re.comp f.continuous
  refine ⟨fun r => (F r).re, fun r => (f r).re, hq, Complex.reCLM.contDiff.comp hF, fun r => ?_,
    ?_⟩
  · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective r
    have h1 : HasDerivAt (fun s : ℝ => F ((y + s : ℝ) : UnitAddCircle))
        (f ((y + 0 : ℝ) : UnitAddCircle) - ∫ r, f r) 0 := (hF' (y + 0)).comp_const_add y 0
    have h2 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).deriv
    rw [add_zero] at h2
    have h3 : (∫ r, f r).re = ∫ r, (f r).re :=
      (Complex.reCLM.integral_comp_comm (integrable_continuousMap f)).symm
    simpa [h3, Function.comp_def] using h2
  · have hqm := memLp_two_of_continuous μ hq
    have hgm := memLp_two_of_continuous μ g.continuous
    have hug : Integrable (fun r => 2 * (u r - g r) ^ 2) μ :=
      (hu.sub hgm).integrable_sq.const_mul 2
    have hpt : ∀ r, ((f r).re - u r) ^ 2 ≤ 2 * κ ^ 2 + 2 * (u r - g r) ^ 2 := by
      intro r
      have h1 : |(f r).re - g r| ≤ κ := by
        have h2 : (f r).re - g r = (f r - G r).re := by simp [G]
        rw [h2]
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [← dist_eq_norm, dist_comm]
        exact (ContinuousMap.dist_apply_le_dist r).trans hfG.le
      have h3 : ((f r).re - g r) ^ 2 ≤ κ ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
      nlinarith [sq_nonneg (((f r).re - g r) + (u r - g r))]
    calc ∫ r, ((f r).re - u r) ^ 2 ∂μ
        ≤ ∫ r, (2 * κ ^ 2 + 2 * (u r - g r) ^ 2) ∂μ :=
          integral_mono (hqm.sub hu).integrable_sq
            ((integrable_const _).add hug) hpt
      _ = N * (2 * κ ^ 2) + 2 * ∫ r, (u r - g r) ^ 2 ∂μ := by
          rw [integral_add (integrable_const _) hug, integral_const, integral_const_mul,
            smul_eq_mul]
      _ ≤ η / 2 + 2 * (η / 4) := by
          refine add_le_add ?_ (by linarith)
          rw [hκ2, show N * (2 * (η / (4 * (N + 1)))) = η / 2 * (N / (N + 1)) by field_simp; ring]
          exact mul_le_of_le_one_right (by positivity)
              ((div_le_one (by positivity)).2 (by linarith))
      _ = η := by ring

/-- For every `ε > 0` there is a bounded profile with mean one whose energy exceeds the harmonic
mean of the density by at most `ε`. -/
theorem exists_profile (ν : Measure UnitAddCircle) [IsFiniteMeasure ν]
    (hν : ν ≪ (volume : Measure UnitAddCircle)) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : UnitAddCircle → ℝ, Measurable w ∧ (∃ C, ∀ r, ‖w r‖ ≤ C) ∧ ∫ r, w r = 1 ∧
      ∫ r, w r ^ 2 ∂ν ≤ ((∫⁻ r, (ν.rnDeriv volume r)⁻¹)⁻¹).toReal + ε := by
  set ρ : UnitAddCircle → ENNReal := ν.rnDeriv volume with hρdef
  have hρm : Measurable ρ := Measure.measurable_rnDeriv ν volume
  have hρ : ∀ᵐ r ∂(volume : Measure UnitAddCircle), ρ r < ⊤ := Measure.rnDeriv_lt_top ν volume
  let J : ℕ → ENNReal := fun n => ∫⁻ r, (ρ r + (n : ENNReal)⁻¹)⁻¹
  have hJ : Tendsto J atTop (𝓝 (∫⁻ r, (ρ r)⁻¹)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hρm.add_const _).inv.aemeasurable) (.of_forall fun r a b hab => ?_)
      (.of_forall fun r => ?_)
    · have hab' : (a : ENNReal) ≤ b := Nat.cast_le.2 hab
      exact ENNReal.inv_le_inv.2 (add_le_add le_rfl (ENNReal.inv_le_inv.2 hab'))
    · refine Tendsto.inv ?_
      simpa using (tendsto_const_nhds (x := ρ r)).add ENNReal.tendsto_inv_nat_nhds_zero
  have hI : ∫⁻ r, (ρ r)⁻¹ ≠ 0 := by
    intro h
    have h1 := (lintegral_eq_zero_iff hρm.inv).1 h
    obtain ⟨r, hr1, hr2⟩ := (h1.and hρ).exists
    exact hr2.ne (ENNReal.inv_eq_zero.1 hr1)
  have hlim := (ENNReal.tendsto_toReal (ENNReal.inv_ne_top.2 hI)).comp
    hJ.inv
  obtain ⟨n, hn, hn1⟩ := ((hlim.eventually_lt_const (lt_add_of_pos_right _ hε)).and
    (eventually_ge_atTop 1)).exists
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  let f : UnitAddCircle → ℝ := fun r => ((ρ r).toReal + (n : ℝ)⁻¹)⁻¹
  have hfpos : ∀ r, 0 < f r := fun r => by positivity
  have hfm : Measurable f := (hρm.ennreal_toReal.add_const _).inv
  have hfn : ∀ r, f r ≤ n := by
    intro r
    refine inv_le_of_inv_le₀ hn0 ?_
    exact le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hfb : ∀ r, ‖f r‖ ≤ n := fun r => by
    rw [Real.norm_eq_abs, abs_of_pos (hfpos r)]
    exact hfn r
  have hfi : Integrable f := Integrable.of_bound hfm.aestronglyMeasurable n (.of_forall hfb)
  let m : ℝ := ∫ r, f r
  have hm : 0 < m := by
    refine (integral_pos_iff_support_of_nonneg (fun r => (hfpos r).le) hfi).2 ?_
    have h : Function.support f = Set.univ :=
      Set.eq_univ_of_forall fun r => (hfpos r).ne'
    rw [h, UnitAddCircle.measure_univ]
    exact one_pos
  have hmJ : m = (J n).toReal := by
    change ∫ r, f r = _
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun r => (hfpos r).le)
      hfm.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hρ] with r hr
    change ENNReal.ofReal (((ρ r).toReal + (n : ℝ)⁻¹)⁻¹) = _
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add ENNReal.toReal_nonneg
      (by positivity), ENNReal.ofReal_toReal hr.ne, ENNReal.ofReal_inv_of_pos hn0,
      ENNReal.ofReal_natCast]
  refine ⟨fun r => m⁻¹ * f r, hfm.const_mul _, ⟨m⁻¹ * n, fun r => ?_⟩, ?_, ?_⟩
  · rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hm)]
    exact mul_le_mul_of_nonneg_left (hfb r) (inv_pos.2 hm).le
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'
  · have hsq : Integrable (fun r => (m⁻¹ * f r) ^ 2) ν := by
      refine MemLp.integrable_sq (MemLp.of_bound (hfm.const_mul _).aestronglyMeasurable
        (m⁻¹ * n) (.of_forall fun r => ?_))
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hm)]
      exact mul_le_mul_of_nonneg_left (hfb r) (inv_pos.2 hm).le
    calc ∫ r, (m⁻¹ * f r) ^ 2 ∂ν
        = ∫ r, (ρ r).toReal • (m⁻¹ * f r) ^ 2 := (integral_rnDeriv_smul hν).symm
      _ ≤ ∫ r, m⁻¹ ^ 2 * f r := by
          refine integral_mono ((integrable_rnDeriv_smul_iff hν).2 hsq) (hfi.const_mul _)
            fun r => ?_
          change (ρ r).toReal * (m⁻¹ * f r) ^ 2 ≤ m⁻¹ ^ 2 * f r
          have h1 : (ρ r).toReal * f r ≤ 1 := by
            have h2 : ((ρ r).toReal + (n : ℝ)⁻¹) * f r = 1 :=
              mul_inv_cancel₀ (by positivity)
            have h3 : 0 ≤ (n : ℝ)⁻¹ * f r := mul_nonneg (by positivity) (hfpos r).le
            linarith
          have h4 : 0 ≤ m⁻¹ ^ 2 * f r := mul_nonneg (sq_nonneg _) (hfpos r).le
          calc (ρ r).toReal * (m⁻¹ * f r) ^ 2 = m⁻¹ ^ 2 * f r * ((ρ r).toReal * f r) := by ring
            _ ≤ m⁻¹ ^ 2 * f r := mul_le_of_le_one_right h4 h1
      _ = ((J n)⁻¹).toReal := by
          rw [integral_const_mul, ENNReal.toReal_inv, ← hmJ]
          change m⁻¹ ^ 2 * m = m⁻¹
          field_simp
      _ ≤ _ := hn.le

/-- **The harmonic mean.** Let `ν` be a finite measure on the circle of length one that is
absolutely continuous, with the density `ρ`. The infimum of `∫ (φ' + 1)² dν` over all smooth
periodic functions `φ` is at most the harmonic mean `1 / ∫ ρ⁻¹`. The harmonic mean is zero if the
integral diverges. -/
theorem iInf_le_harmonicMean (ν : Measure UnitAddCircle) [IsFiniteMeasure ν]
    (hν : ν ≪ (volume : Measure UnitAddCircle)) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : UnitAddCircle → ℝ, ContDiff ℝ ⊤ (fun y : ℝ => φ (y : UnitAddCircle)) ∧
      ∫ r, (deriv (fun s : ℝ => φ (r + (s : UnitAddCircle))) 0 + 1) ^ 2 ∂ν ≤
        ((∫⁻ r, (ν.rnDeriv volume r)⁻¹)⁻¹).toReal + ε := by
  obtain ⟨w, hwm, ⟨C, hC⟩, hw1, hw⟩ := exists_profile ν hν (half_pos hε)
  have hwL : ∀ (μ : Measure UnitAddCircle) [IsFiniteMeasure μ], MemLp w 2 μ := fun μ _ =>
    MemLp.of_bound hwm.aestronglyMeasurable C (.of_forall hC)
  let A : ℝ := ∫ r, w r ^ 2 ∂ν
  have hA : 0 ≤ A := integral_nonneg fun r => sq_nonneg _
  let N : ℝ := ν.real Set.univ
  have hN : 0 ≤ N := measureReal_nonneg
  let t : ℝ := ε / (4 * (A + 1))
  have ht : 0 < t := by positivity
  have htA : t * A ≤ ε / 4 := by
    change ε / (4 * (A + 1)) * A ≤ ε / 4
    rw [show ε / (4 * (A + 1)) * A = ε / 4 * (A / (A + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  let η : ℝ := ε / 4 / ((1 + t⁻¹) * (2 + 2 * N))
  have hη : 0 < η := by positivity
  have hηeq : (1 + t⁻¹) * ((2 + 2 * N) * η) = ε / 4 := by
    change (1 + t⁻¹) * ((2 + 2 * N) * (ε / 4 / ((1 + t⁻¹) * (2 + 2 * N)))) = ε / 4
    have h1 : 1 + t⁻¹ ≠ 0 := by positivity
    have h2 : 2 + 2 * N ≠ 0 := by positivity
    field_simp
  obtain ⟨φ, q, hq, hφ, hφ', hqw⟩ := exists_phase_approx (ν + volume) (hwL _) hη
  refine ⟨φ, hφ, ?_⟩
  have hqL : ∀ (μ : Measure UnitAddCircle) [IsFiniteMeasure μ], MemLp q 2 μ := fun μ _ =>
    memLp_two_of_continuous μ hq
  have hdν := ((hqL ν).sub (hwL ν)).integrable_sq
  have hdv := ((hqL volume).sub (hwL volume)).integrable_sq
  simp only [Pi.sub_apply] at hdν hdv
  rw [integral_add_measure hdν hdv] at hqw
  have h0ν : 0 ≤ ∫ r, (q r - w r) ^ 2 ∂ν := integral_nonneg fun r => sq_nonneg _
  have h0v : 0 ≤ ∫ r, (q r - w r) ^ 2 := integral_nonneg fun r => sq_nonneg _
  let c : ℝ := ∫ r, q r
  have hi : Integrable (fun r => q r - w r) :=
    ((hqL volume).sub (hwL volume)).integrable one_le_two
  have hmean : ∫ r, (q r - w r) = c - 1 := by
    rw [integral_sub ((hqL volume).integrable one_le_two) ((hwL volume).integrable one_le_two), hw1]
  have hc : (c - 1) ^ 2 ≤ ∫ r, (q r - w r) ^ 2 := by
    have h1 : 0 ≤ ∫ r, ((q r - w r) - (c - 1)) ^ 2 := integral_nonneg fun r => sq_nonneg _
    have h2 : ∫ r, ((q r - w r) - (c - 1)) ^ 2 =
        ∫ r, ((q r - w r) ^ 2 - 2 * (c - 1) * (q r - w r) + (c - 1) ^ 2) :=
      integral_congr_ae (.of_forall fun r => by ring)
    have h3 : Integrable (fun r => 2 * (c - 1) * (q r - w r)) := hi.const_mul _
    have h4 : Integrable (fun r => (q r - w r) ^ 2 - 2 * (c - 1) * (q r - w r)) := hdv.sub h3
    rw [h2, integral_add h4 (integrable_const _),
      integral_sub hdv h3, integral_const_mul, hmean, integral_const,
      measureReal_def, UnitAddCircle.measure_univ, ENNReal.toReal_one, one_smul] at h1
    linarith
  have hpt : ∀ r, (deriv (fun s : ℝ => φ (r + (s : UnitAddCircle))) 0 + 1) ^ 2 ≤
      (1 + t) * w r ^ 2 + (1 + t⁻¹) * (2 * (q r - w r) ^ 2 + 2 * (c - 1) ^ 2) := by
    intro r
    rw [hφ' r]
    change (q r - c + 1) ^ 2 ≤ _
    have h1 : 0 ≤ (1 + t⁻¹) * ((q r - w r) + (c - 1)) ^ 2 := by positivity
    have h2 : 0 ≤ t⁻¹ * (t * w r - ((q r - w r) - (c - 1))) ^ 2 := by positivity
    have h3 : t⁻¹ * (t * w r - ((q r - w r) - (c - 1))) ^ 2 =
        t * w r ^ 2 - 2 * w r * ((q r - w r) - (c - 1)) +
          t⁻¹ * ((q r - w r) - (c - 1)) ^ 2 := by
      field_simp
      ring
    rw [h3] at h2
    linear_combination h1 + h2
  have hi1 : Integrable (fun r => (1 + t) * w r ^ 2) ν := (hwL ν).integrable_sq.const_mul _
  have hi2 : Integrable (fun r => 2 * (q r - w r) ^ 2) ν := hdν.const_mul 2
  have hi3 : Integrable (fun r => (1 + t⁻¹) * (2 * (q r - w r) ^ 2 + 2 * (c - 1) ^ 2)) ν :=
    (hi2.add (integrable_const _)).const_mul _
  have hint : Integrable (fun r => (1 + t) * w r ^ 2 +
      (1 + t⁻¹) * (2 * (q r - w r) ^ 2 + 2 * (c - 1) ^ 2)) ν := hi1.add hi3
  have hleft : Integrable
      (fun r => (deriv (fun s : ℝ => φ (r + (s : UnitAddCircle))) 0 + 1) ^ 2) ν := by
    simp_rw [hφ']
    exact (memLp_two_of_continuous ν
      ((hq.sub continuous_const).add continuous_const)).integrable_sq
  calc ∫ r, (deriv (fun s : ℝ => φ (r + (s : UnitAddCircle))) 0 + 1) ^ 2 ∂ν
      ≤ ∫ r, ((1 + t) * w r ^ 2 +
          (1 + t⁻¹) * (2 * (q r - w r) ^ 2 + 2 * (c - 1) ^ 2)) ∂ν :=
        integral_mono hleft hint hpt
    _ = (1 + t) * A + (1 + t⁻¹) * (2 * ∫ r, (q r - w r) ^ 2 ∂ν + N * (2 * (c - 1) ^ 2)) := by
        rw [integral_add hi1 hi3, integral_const_mul, integral_const_mul,
          integral_add hi2 (integrable_const _), integral_const_mul, integral_const, smul_eq_mul]
    _ ≤ (1 + t) * A + (1 + t⁻¹) * ((2 + 2 * N) * η) := by
        have h1 : (c - 1) ^ 2 ≤ η := by linarith
        have h2 : N * (2 * (c - 1) ^ 2) ≤ N * (2 * η) := by gcongr
        have h3 : 2 * ∫ r, (q r - w r) ^ 2 ∂ν + N * (2 * (c - 1) ^ 2) ≤ (2 + 2 * N) * η := by
          linarith
        have h4 : 0 ≤ 1 + t⁻¹ := by positivity
        have h5 := mul_le_mul_of_nonneg_left h3 h4
        linarith
    _ ≤ _ := by
        rw [hηeq]
        change A ≤ _ at hw
        linarith

end MazurDual
