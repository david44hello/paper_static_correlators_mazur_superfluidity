/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

/-!
# Density of polynomials without constant term

Let `ρ` be a finite measure on the line with exponential moments and without mass at zero. Then the
constant function `1` is a limit in `L²(ρ)` of polynomials without constant term.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Polynomial

namespace MazurDual

theorem mem_interior_of_exp {μ : Measure ℝ} {a : ℝ}
    (hμ : ∀ t, |t| < a → Integrable (fun ω => Real.exp (t * ω)) μ) {t : ℝ} (ht : |t| < a) :
    t ∈ interior (integrableExpSet id μ) :=
  interior_maximal (s := integrableExpSet id μ) (t := Set.Ioo (-a) a)
    (fun s hs => hμ s (abs_lt.2 hs)) isOpen_Ioo (abs_lt.1 ht)

/-- Two finite measures on the line with exponential moments are equal if all their moments are
equal. -/
theorem ext_of_moments {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a : ℝ}
    (ha : 0 < a) (hμ : ∀ t, |t| < a → Integrable (fun ω => Real.exp (t * ω)) μ)
    (hν : ∀ t, |t| < a → Integrable (fun ω => Real.exp (t * ω)) ν)
    (h : ∀ k : ℕ, ∫ ω, ω ^ k ∂μ = ∫ ω, ω ^ k ∂ν) : μ = ν := by
  have h0 : |(0 : ℂ).re| < a := by simpa using ha
  have hder : ∀ k, iteratedDeriv k (complexMGF id μ) 0 = iteratedDeriv k (complexMGF id ν) 0 := by
    intro k
    rw [iteratedDeriv_complexMGF (mem_interior_of_exp hμ h0),
      iteratedDeriv_complexMGF (mem_interior_of_exp hν h0)]
    simp only [zero_mul, Complex.exp_zero, mul_one, id, ← Complex.ofReal_pow,
      integral_complex_ofReal, h k]
  have hA : AnalyticOnNhd ℂ (complexMGF id μ) {z | z.re ∈ Set.Ioo (-a) a} := fun z hz =>
    analyticAt_complexMGF (mem_interior_of_exp hμ (abs_lt.2 hz))
  have hB : AnalyticOnNhd ℂ (complexMGF id ν) {z | z.re ∈ Set.Ioo (-a) a} := fun z hz =>
    analyticAt_complexMGF (mem_interior_of_exp hν (abs_lt.2 hz))
  have hev : complexMGF id μ =ᶠ[𝓝 0] complexMGF id ν := by
    have h1 := (hA 0 (abs_lt.1 h0)).hasFPowerSeriesAt
    have h2 := (hB 0 (abs_lt.1 h0)).hasFPowerSeriesAt
    simp only [hder] at h1
    have h3 := h1.sub h2
    rw [sub_self] at h3
    filter_upwards [h3.eventually_eq_zero] with z hz using sub_eq_zero.1 hz
  have hU : IsPreconnected {z : ℂ | z.re ∈ Set.Ioo (-a) a} :=
    ((convex_Ioo (-a) a).linear_preimage Complex.reLm).isPreconnected
  have heq := hA.eqOn_of_preconnected_of_eventuallyEq hB hU (abs_lt.1 h0) hev
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  exact heq (by simpa using ha)

variable {ρ : Measure ℝ}

theorem integrable_positivePart {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : Integrable (fun ω => f ω * g ω) ρ) :
    Integrable (fun ω => Real.toNNReal (f ω) • g ω) ρ := by
  refine h.mono (hf.real_toNNReal.smul hg).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [NNReal.smul_def, smul_eq_mul, norm_mul, norm_mul, Real.coe_toNNReal']
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

/-- A function with exponential moments whose moments all vanish is zero almost everywhere. -/
theorem ae_eq_zero_of_moments {f : ℝ → ℝ} (hf : Measurable f) {a : ℝ}
    (ha : 0 < a) (hint : ∀ t, |t| < a → Integrable (fun ω => f ω * Real.exp (t * ω)) ρ)
    (h : ∀ k : ℕ, ∫ ω, f ω * ω ^ k ∂ρ = 0) : f =ᵐ[ρ] 0 := by
  have hf0 : Integrable f ρ := by simpa using hint 0 (by simpa using ha)
  have hfn : Measurable fun ω => -f ω := hf.neg
  have key : ∀ g : ℝ → ℝ, Measurable g → Integrable g ρ →
      (∀ t, |t| < a → Integrable (fun ω => g ω * Real.exp (t * ω)) ρ) →
      IsFiniteMeasure (ρ.withDensity fun ω => (Real.toNNReal (g ω) : ENNReal)) ∧
      (∀ t, |t| < a → Integrable (fun ω => Real.exp (t * ω))
        (ρ.withDensity fun ω => (Real.toNNReal (g ω) : ENNReal))) ∧
      ∀ k : ℕ, Integrable (fun ω => Real.toNNReal (g ω) • ω ^ k) ρ := by
    intro g hg hg0 hgt
    have h1 : ∀ t, |t| < a → Integrable (fun ω => Real.exp (t * ω))
        (ρ.withDensity fun ω => (Real.toNNReal (g ω) : ENNReal)) := fun t ht =>
      (integrable_withDensity_iff_integrable_smul hg.real_toNNReal).2
        (integrable_positivePart hg (by fun_prop) (hgt t ht))
    refine ⟨isFiniteMeasure_withDensity_ofReal hg0.2, h1, fun k => ?_⟩
    refine (integrable_withDensity_iff_integrable_smul hg.real_toNNReal).1 ?_
    exact integrable_pow_of_mem_interior_integrableExpSet (X := id)
      (mem_interior_of_exp h1 (t := 0) (by simpa using ha)) k
  obtain ⟨fin1, exp1, pow1⟩ := key f hf hf0 hint
  obtain ⟨fin2, exp2, pow2⟩ := key (fun ω => -f ω) hfn hf0.neg fun t ht =>
    (hint t ht).neg.congr (ae_of_all _ fun ω => by simp)
  have heq := ext_of_moments ha exp1 exp2 fun k => by
    rw [integral_withDensity_eq_integral_smul hf.real_toNNReal,
      integral_withDensity_eq_integral_smul hfn.real_toNNReal, ← sub_eq_zero,
      ← integral_sub (pow1 k) (pow2 k), ← h k]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal']
    rw [← sub_mul, max_zero_sub_eq_self]
  rw [withDensity_eq_iff hf.real_toNNReal.coe_nnreal_ennreal.aemeasurable
    hfn.real_toNNReal.coe_nnreal_ennreal.aemeasurable] at heq
  · filter_upwards [heq] with ω hω
    have h1 : Real.toNNReal (f ω) = Real.toNNReal (-f ω) := ENNReal.coe_injective hω
    rcases le_total (f ω) 0 with h2 | h2
    · rw [Real.toNNReal_of_nonpos h2, eq_comm, Real.toNNReal_eq_zero] at h1
      exact le_antisymm h2 (neg_nonpos.1 h1)
    · rw [Real.toNNReal_of_nonpos (neg_nonpos.2 h2), Real.toNNReal_eq_zero] at h1
      exact le_antisymm h1 h2
  · have := fin1.measure_univ_lt_top
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at this
    exact this.ne

theorem memLp_pow_mul_exp {a : ℝ}
    (hexp : ∀ t, |t| < a → Integrable (fun ω => Real.exp (t * ω)) ρ) (k : ℕ) {t : ℝ}
    (ht : |t| < a / 2) : MemLp (fun ω => ω ^ k * Real.exp (t * ω)) 2 ρ := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h1 : |2 * t| < a := by
    rw [abs_mul, abs_two]
    linarith
  refine (integrable_pow_mul_exp_of_mem_interior_integrableExpSet (X := id)
    (mem_interior_of_exp hexp h1) (2 * k)).congr (ae_of_all _ fun ω => ?_)
  simp only [id]
  rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul, mul_comm k 2]
  push_cast
  ring_nf

theorem memLp_polynomial {a : ℝ} (ha : 0 < a)
    (hexp : ∀ t, |t| < a → Integrable (fun ω => Real.exp (t * ω)) ρ) (P : ℝ[X]) :
    MemLp (fun ω => P.eval ω) 2 ρ := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [eval_add]
    exact hP.add hQ
  | monomial k c =>
    simp only [eval_monomial]
    have h := memLp_pow_mul_exp hexp k (t := 0) (by simpa using ha)
    simp only [zero_mul, Real.exp_zero, mul_one] at h
    exact h.const_mul c

/-- The functions in `L²(ρ)` that are polynomials without constant term. -/
noncomputable def polynomialsWithoutConstant (ρ : Measure ℝ) : Submodule ℝ (Lp ℝ 2 ρ) where
  carrier := {g | ∃ P : ℝ[X], P.eval 0 = 0 ∧ g =ᵐ[ρ] fun ω => P.eval ω}
  add_mem' := by
    rintro g g' ⟨P, h0, hP⟩ ⟨Q, h0', hQ⟩
    refine ⟨P + Q, by rw [eval_add, h0, h0', add_zero], ?_⟩
    filter_upwards [Lp.coeFn_add g g', hP, hQ] with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, eval_add]
  zero_mem' := ⟨0, eval_zero, by
    filter_upwards [Lp.coeFn_zero ℝ 2 ρ] with ω h1
    rw [h1, eval_zero, Pi.zero_apply]⟩
  smul_mem' := by
    rintro c g ⟨P, h0, hP⟩
    refine ⟨C c * P, by rw [eval_mul, h0, mul_zero], ?_⟩
    filter_upwards [Lp.coeFn_smul c g, hP] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, eval_mul, eval_C, smul_eq_mul]

/-- For a measure with exponential moments and without mass at zero, the polynomials without
constant term are dense in `L²(ρ)`. -/
theorem polynomialsWithoutConstant_dense (hzero : ρ {0} = 0) {a : ℝ} (ha : 0 < a)
    (hexp : ∀ t, |t| < a → Integrable (fun ω => Real.exp (t * ω)) ρ) :
    (polynomialsWithoutConstant ρ).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  have hgm : Measurable (g : ℝ → ℝ) := (Lp.stronglyMeasurable g).measurable
  have h1 : (fun ω => ω * g ω) =ᵐ[ρ] 0 := by
    refine ae_eq_zero_of_moments (measurable_id.mul hgm) (half_pos ha) (fun t ht => ?_) fun k => ?_
    · refine ((memLp_pow_mul_exp hexp 1 ht).integrable_mul (Lp.memLp g)).congr
        (ae_of_all _ fun ω => ?_)
      simp only [Pi.mul_apply, pow_one]
      ring
    · have hP := memLp_polynomial ha hexp (X ^ (k + 1))
      have h2 := (Submodule.mem_orthogonal _ _).1 hg (hP.toLp _)
        ⟨X ^ (k + 1), by simp, hP.coeFn_toLp⟩
      rw [L2.inner_def] at h2
      rw [← h2]
      refine integral_congr_ae ?_
      filter_upwards [hP.coeFn_toLp] with ω hω
      rw [hω, RCLike.inner_apply, conj_trivial, eval_pow, eval_X, pow_succ]
      ring
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [h1, compl_mem_ae_iff.2 hzero] with ω h2 h3
  exact (mul_eq_zero.1 h2).resolve_left h3

/-- For a measure with exponential moments and without mass at zero, there are polynomials with
value `1` at zero and arbitrarily small norm in `L²(ρ)`. -/
theorem exists_polynomial_lt [IsFiniteMeasure ρ] (hzero : ρ {0} = 0) {a : ℝ} (ha : 0 < a)
    (hexp : ∀ t, |t| < a → Integrable (fun ω => Real.exp (t * ω)) ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℝ[X], P.eval 0 = 1 ∧ ∫ ω, P.eval ω ^ 2 ∂ρ < ε := by
  have hone : MemLp (fun _ : ℝ => (1 : ℝ)) 2 ρ := memLp_const 1
  have hmem : hone.toLp _ ∈ closure (polynomialsWithoutConstant ρ : Set (Lp ℝ 2 ρ)) := by
    rw [← Submodule.topologicalClosure_coe, polynomialsWithoutConstant_dense hzero ha hexp]
    trivial
  obtain ⟨g, ⟨P, h0, hP⟩, hg⟩ := Metric.mem_closure_iff.1 hmem (√ε) (Real.sqrt_pos.2 hε)
  refine ⟨1 - P, by rw [eval_sub, eval_one, h0, sub_zero], ?_⟩
  rw [dist_eq_norm] at hg
  have h1 : ∫ ω, (1 - P).eval ω ^ 2 ∂ρ = ‖hone.toLp _ - g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hone.toLp _) g, hone.coeFn_toLp, hP] with ω h2 h3 h4
    rw [h2, Pi.sub_apply, h3, h4, RCLike.inner_apply, conj_trivial, eval_sub, eval_one, sq]
  rw [h1, ← Real.sq_sqrt hε.le]
  exact pow_lt_pow_left₀ hg (norm_nonneg _) two_ne_zero

end MazurDual
