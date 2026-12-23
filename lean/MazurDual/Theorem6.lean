/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Theorem6Finite
public import MazurDual.Theorem6Density

/-!
# Theorem 6: Krylov commutators, optical moments and convergence

The statements in finite volume are in `Theorem6Finite.lean`. This file contains the convergence of
the bounds for a limiting measure whose moments grow at most factorially.
-/

@[expose] public section

open Matrix Filter Topology MeasureTheory

namespace MazurDual

variable {ρ : Measure ℝ}

/-- Moments that grow at most like `C (2k)! ω₀^(2k)` give exponential moments. -/
theorem integrable_exp_of_growth {C ω₀ : ℝ} (hω : 0 < ω₀)
    (hint : ∀ k : ℕ, Integrable (fun ω : ℝ => ω ^ (2 * k)) ρ)
    (hgrow : ∀ k : ℕ, evenMoment ρ k ≤ C * (2 * k).factorial * ω₀ ^ (2 * k)) {t : ℝ}
    (ht : |t| < ω₀⁻¹) : Integrable (fun ω => Real.exp (t * ω)) ρ := by
  have h1 : (t * ω₀) ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_mul, abs_of_pos hω, ← lt_inv_mul_iff₀' hω, mul_one]
    exact ht
  have hterm : ∀ (k : ℕ) (ω : ℝ), 0 ≤ (t * ω) ^ (2 * k) / (2 * k).factorial := fun k ω =>
    div_nonneg ((even_two_mul k).pow_nonneg _) (Nat.cast_nonneg _)
  have hcosh : Integrable (fun ω => Real.cosh (t * ω)) ρ := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => (Real.cosh_pos _).le)]
    have h2 : ∀ ω, ENNReal.ofReal (Real.cosh (t * ω)) =
        ∑' k : ℕ, ENNReal.ofReal ((t * ω) ^ (2 * k) / (2 * k).factorial) := by
      intro ω
      rw [← (Real.hasSum_cosh (t * ω)).tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun k => hterm k ω) (Real.hasSum_cosh _).summable
    simp only [h2]
    rw [lintegral_tsum fun k => by fun_prop]
    have h3 : ∀ k : ℕ, ∫⁻ ω, ENNReal.ofReal ((t * ω) ^ (2 * k) / (2 * k).factorial) ∂ρ ≤
        ENNReal.ofReal (C * ((t * ω₀) ^ 2) ^ k) := by
      intro k
      have h4 : ∀ ω : ℝ, (t * ω) ^ (2 * k) / (2 * k).factorial =
          t ^ (2 * k) / (2 * k).factorial * ω ^ (2 * k) := fun ω => by
        rw [mul_pow]
        ring
      have hi : Integrable (fun ω : ℝ => (t * ω) ^ (2 * k) / (2 * k).factorial) ρ := by
        simp only [h4]
        exact (hint k).const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hterm k))]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [h4]
      rw [integral_const_mul]
      have h5 : 0 ≤ t ^ (2 * k) / (2 * k).factorial :=
        div_nonneg ((even_two_mul k).pow_nonneg _) (Nat.cast_nonneg _)
      refine (mul_le_mul_of_nonneg_left (hgrow k) h5).trans (le_of_eq ?_)
      have h6 : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      rw [← pow_mul, mul_pow]
      field_simp
    refine (ENNReal.tsum_le_tsum h3).trans_lt ?_
    exact lt_top_iff_ne_top.2
      ((summable_geometric_of_lt_one (sq_nonneg _) h1).mul_left C).tsum_ofReal_ne_top
  refine (hcosh.const_mul 2).mono (by fun_prop) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (mul_nonneg zero_le_two (Real.cosh_pos _).le), Real.cosh_eq]
  linarith [Real.exp_pos (-(t * ω))]

/-- The even part of a polynomial is a polynomial in the square. -/
theorem exists_even_part (P : Polynomial ℝ) :
    ∃ R : Polynomial ℝ, ∀ ω : ℝ, (P.eval ω + P.eval (-ω)) / 2 = R.eval (ω ^ 2) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨R, hR⟩ := hP
    obtain ⟨S, hS⟩ := hQ
    refine ⟨R + S, fun ω => ?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_add, ← hR, ← hS]
    ring
  | monomial k c =>
    rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
    · refine ⟨Polynomial.monomial l c, fun ω => ?_⟩
      simp only [Polynomial.eval_monomial, pow_mul, neg_sq]
      ring
    · refine ⟨0, fun ω => ?_⟩
      simp only [Polynomial.eval_monomial, Polynomial.eval_zero, Odd.neg_pow ⟨l, rfl⟩]
      ring

/-- For a symmetric measure, even polynomials with value `1` at zero can have arbitrarily small norm
in `L²(ρ)`. -/
theorem exists_even_polynomial_lt [IsFiniteMeasure ρ] (hsymm : ρ.map (fun ω => -ω) = ρ)
    (hzero : ρ {0} = 0) {a : ℝ} (ha : 0 < a)
    (hexp : ∀ t, |t| < a → Integrable (fun ω => Real.exp (t * ω)) ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Polynomial ℝ, R.eval 0 = 1 ∧ ∫ ω, R.eval (ω ^ 2) ^ 2 ∂ρ < ε := by
  obtain ⟨P, h0, hP⟩ := exists_polynomial_lt hzero ha hexp hε
  obtain ⟨R, hR⟩ := exists_even_part P
  refine ⟨R, ?_, lt_of_le_of_lt ?_ hP⟩
  · have h := hR 0
    rw [neg_zero, h0, zero_pow two_ne_zero] at h
    rw [← h]
    norm_num
  have hi : ∀ Q : Polynomial ℝ, Integrable (fun ω => Q.eval ω ^ 2) ρ := fun Q =>
    (memLp_polynomial ha hexp Q).integrable_sq
  have hn : ∀ ω, P.eval (-ω) = (P.comp (-Polynomial.X)).eval ω := fun ω => by
    simp [Polynomial.eval_comp]
  have hi' : Integrable (fun ω => P.eval (-ω) ^ 2) ρ := by
    simp only [hn]
    exact hi _
  have hs : ∫ ω, P.eval (-ω) ^ 2 ∂ρ = ∫ ω, P.eval ω ^ 2 ∂ρ := by
    conv_rhs => rw [← hsymm]
    exact (integral_map (f := fun ω => P.eval ω ^ 2) measurable_neg.aemeasurable
      (by fun_prop)).symm
  have hle : ∫ ω, R.eval (ω ^ 2) ^ 2 ∂ρ ≤ ∫ ω, (P.eval ω ^ 2 + P.eval (-ω) ^ 2) / 2 ∂ρ := by
    refine integral_mono ?_ (((hi P).add hi').div_const 2) fun ω => ?_
    · refine (hi (R.comp (Polynomial.X ^ 2))).congr (ae_of_all _ fun ω => ?_)
      simp only [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
    · simp only [← hR]
      nlinarith [sq_nonneg (P.eval ω - P.eval (-ω))]
  refine hle.trans (le_of_eq ?_)
  rw [integral_div, integral_add (hi P) hi', hs]
  ring

/-- **Carleman's condition** for even moments that grow at most like `C (2k)! ω₀^(2k)`. -/
theorem carleman [IsFiniteMeasure ρ] (hzero : ρ {0} = 0) {C ω₀ : ℝ} (hω : 0 < ω₀)
    (hint : ∀ k : ℕ, Integrable (fun ω : ℝ => ω ^ (2 * k)) ρ)
    (hgrow : ∀ k : ℕ, evenMoment ρ k ≤ C * (2 * k).factorial * ω₀ ^ (2 * k)) (hρ : ρ ≠ 0) :
    ¬ Summable fun k : ℕ => evenMoment ρ (k + 1) ^ (-(1 / (2 * (k + 1 : ℝ)))) := by
  have hpos : ∀ k, 0 < evenMoment ρ k := by
    intro k
    have h0 : (0 : ℝ → ℝ) ≤ fun ω => ω ^ (2 * k) := fun ω => (even_two_mul k).pow_nonneg ω
    refine lt_of_le_of_ne (integral_nonneg h0) fun h => hρ ?_
    have h1 := (integral_eq_zero_iff_of_nonneg h0 (hint k)).1 h.symm
    rw [← ae_eq_bot, ← eventually_false_iff_eq_bot]
    filter_upwards [h1, compl_mem_ae_iff.2 hzero] with ω h2 h3
    exact h3 (eq_zero_of_pow_eq_zero h2)
  obtain ⟨D, hD⟩ : ∃ D, D = max C 1 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := hD ▸ le_max_right _ _
  have hDω : 0 < D * (2 * ω₀) := by positivity
  have hle : ∀ k : ℕ, (D * (2 * ω₀))⁻¹ * (1 / ((k + 1 : ℕ) : ℝ)) ≤
      evenMoment ρ (k + 1) ^ (-(1 / (2 * (k + 1 : ℝ)))) := by
    intro k
    obtain ⟨X, hX⟩ : ∃ X, X = D * (((2 * (k + 1) : ℕ) : ℝ) * ω₀) := ⟨_, rfl⟩
    have hX0 : 0 < X := by
      rw [hX]
      positivity
    have h1 : evenMoment ρ (k + 1) ≤ X ^ (2 * (k + 1)) := by
      refine (hgrow (k + 1)).trans ?_
      have h2 : ((2 * (k + 1)).factorial : ℝ) ≤ ((2 * (k + 1) : ℕ) : ℝ) ^ (2 * (k + 1)) := by
        exact_mod_cast Nat.factorial_le_pow _
      have h3 : C ≤ D ^ (2 * (k + 1)) :=
        (hD ▸ le_max_left C 1).trans (le_self_pow₀ hD1 (by positivity))
      rw [hX, mul_pow, mul_pow, ← mul_assoc]
      gcongr
    have h4 : ((2 * (k + 1) : ℕ) : ℝ) = 2 * (k + 1 : ℝ) := by push_cast; ring
    have h5 : (X ^ (2 * (k + 1))) ^ (-(1 / (2 * (k + 1 : ℝ)))) = X⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le, h4, mul_neg,
        mul_one_div_cancel (by positivity), Real.rpow_neg_one]
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_nonpos (hpos (k + 1)) h1
      (neg_nonpos.2 (by positivity)))
    rw [h5, hX, h4]
    push_cast
    field_simp
  intro hsum
  have h6 := Summable.of_nonneg_of_le (fun k => by positivity) hle hsum
  rw [summable_mul_left_iff (inv_ne_zero hDω.ne'),
    summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ)) 1] at h6
  exact Real.not_summable_one_div_natCast h6

/-- **Theorem 6, item 2.** Let `ρ` be a finite symmetric measure without mass at zero whose even
moments grow at most like `C (2k)! ω₀^(2k)`. If `ρ` is not zero, Carleman's condition holds. The
bounds with `m` Krylov operators, that is, with the moments `μ₂` to `μ_{4m}`, decrease to `κ₀ - μ₀`,
where `μ₀` is the total mass. -/
theorem theorem_6_limit (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hsymm : ρ.map (fun ω => -ω) = ρ)
    (hzero : ρ {0} = 0) {C ω₀ : ℝ} (hω : 0 < ω₀)
    (hint : ∀ k : ℕ, Integrable (fun ω : ℝ => ω ^ (2 * k)) ρ)
    (hgrow : ∀ k : ℕ, evenMoment ρ k ≤ C * (2 * k).factorial * ω₀ ^ (2 * k)) (κ₀ : ℝ) :
    (ρ ≠ 0 → ¬ Summable fun k : ℕ => evenMoment ρ (k + 1) ^ (-(1 / (2 * (k + 1 : ℝ))))) ∧
    Antitone (fun m => κ₀ - hankelBound ρ m) ∧
    Tendsto (fun m => κ₀ - hankelBound ρ m) atTop (𝓝 (κ₀ - evenMoment ρ 0)) := by
  refine ⟨carleman hzero hω hint hgrow,
    fun m m' hm => sub_le_sub_left (monotone_hankelBound hint hm) _, Tendsto.const_sub _ ?_⟩
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb =>
    Eventually.of_forall fun m => (hankel_range hint m).2.trans_lt hb⟩
  obtain ⟨R, h0, hR⟩ := exists_even_polynomial_lt hsymm hzero (inv_pos.2 hω)
    (fun t ht => integrable_exp_of_growth hω hint hgrow ht) (sub_pos.2 hb)
  filter_upwards [eventually_ge_atTop R.natDegree] with m hm
  have h := sub_integral_le_hankelBound hint h0 hm
  linarith

/-- An even function is integrable if it is integrable on the positive half-line. -/
theorem integrable_comp_abs_of_integrableOn {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) :
    Integrable fun ω => f |ω| := by
  have h1 : IntegrableOn (fun ω => f |ω|) (Set.Ioi 0) :=
    hf.congr_fun (fun ω hω => by rw [abs_of_pos hω]) measurableSet_Ioi
  have h2 : IntegrableOn (fun ω => f |ω|) (Set.Iic 0) := by
    have h3 : IntegrableOn (fun ω => f |ω|) (Set.Ici 0) :=
      Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h1
    have hm : MeasurableEmbedding fun ω : ℝ => -ω := (Homeomorph.neg ℝ).measurableEmbedding
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hm.integrableOn_map_iff]
    simpa [Function.comp_def] using h3
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

/-- **Theorem 6, item 2, for a conductivity.** The same for the measure `σ(|ω|) dω / π` of an
integrable optical conductivity `σ ≥ 0` on the positive half-line: Carleman's condition, unless `σ`
vanishes almost everywhere, and the decrease of the bounds to the limit. -/
theorem theorem_6_conductivity {σ : ℝ → ℝ} (hσ : Measurable σ) (hpos : ∀ ω, 0 ≤ σ ω) {C ω₀ : ℝ}
    (hω : 0 < ω₀) (hint : ∀ k : ℕ, IntegrableOn (fun ω : ℝ => ω ^ (2 * k) * σ ω) (Set.Ioi 0))
    (hgrow : ∀ k : ℕ, 2 / Real.pi * ∫ ω in Set.Ioi 0, ω ^ (2 * k) * σ ω ≤
      C * (2 * k).factorial * ω₀ ^ (2 * k)) (κ₀ : ℝ) :
    ((volume.withDensity fun ω => ENNReal.ofReal (σ |ω| / Real.pi)) ≠ 0 →
      ¬ Summable fun k : ℕ => evenMoment (volume.withDensity fun ω =>
        ENNReal.ofReal (σ |ω| / Real.pi)) (k + 1) ^ (-(1 / (2 * (k + 1 : ℝ))))) ∧
    Antitone (fun m => κ₀ - hankelBound
      (volume.withDensity fun ω => ENNReal.ofReal (σ |ω| / Real.pi)) m) ∧
    Tendsto (fun m => κ₀ - hankelBound
      (volume.withDensity fun ω => ENNReal.ofReal (σ |ω| / Real.pi)) m) atTop
      (𝓝 (κ₀ - 2 / Real.pi * ∫ ω in Set.Ioi 0, σ ω)) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ → ℝ, s = fun ω => σ |ω| / Real.pi := ⟨_, rfl⟩
  have hsm : Measurable s := by
    rw [hs]
    fun_prop
  have hs0 : ∀ ω, 0 ≤ s ω := fun ω => hs ▸ div_nonneg (hpos _) Real.pi_pos.le
  have habs : ∀ (k : ℕ) (ω : ℝ), ω ^ (2 * k) * s ω = |ω| ^ (2 * k) * σ |ω| / Real.pi := by
    intro k ω
    rw [hs, (even_two_mul k).pow_abs]
    ring
  have hi : ∀ k : ℕ, Integrable fun ω : ℝ => ω ^ (2 * k) * s ω := by
    intro k
    simp only [habs]
    refine Integrable.div_const ?_ _
    exact integrable_comp_abs_of_integrableOn (hint k)
  have hmom : ∀ k : ℕ, evenMoment (volume.withDensity fun ω => ENNReal.ofReal (s ω)) k =
      2 / Real.pi * ∫ ω in Set.Ioi 0, ω ^ (2 * k) * σ ω := by
    intro k
    rw [evenMoment, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun ω => ENNReal.ofReal_lt_top)]
    have h1 : ∀ ω : ℝ, (ENNReal.ofReal (s ω)).toReal • ω ^ (2 * k) =
        |ω| ^ (2 * k) * σ |ω| / Real.pi := fun ω => by
      rw [ENNReal.toReal_ofReal (hs0 ω), smul_eq_mul, mul_comm, habs]
    simp only [h1]
    rw [integral_div, integral_comp_abs (f := fun ω => ω ^ (2 * k) * σ ω)]
    ring
  have hfin : IsFiniteMeasure (volume.withDensity fun ω => ENNReal.ofReal (s ω)) :=
    isFiniteMeasure_withDensity_ofReal (by simpa using (hi 0).2)
  have hsymm : (volume.withDensity fun ω => ENNReal.ofReal (s ω)).map (fun ω => -ω) =
      volume.withDensity fun ω => ENNReal.ofReal (s ω) := by
    ext A hA
    rw [Measure.map_apply measurable_neg hA, withDensity_apply _ (measurable_neg hA),
      withDensity_apply _ hA, ← lintegral_indicator (measurable_neg hA), ← lintegral_indicator hA,
      ← lintegral_neg_eq_self]
    refine lintegral_congr fun ω => ?_
    have h1 : -ω ∈ (fun x : ℝ => -x) ⁻¹' A ↔ ω ∈ A := by rw [Set.mem_preimage, neg_neg]
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem (h1.2 h), Set.indicator_of_mem h, hs]
      simp only [abs_neg]
    · rw [Set.indicator_of_notMem (mt h1.1 h), Set.indicator_of_notMem h]
  have hzero : (volume.withDensity fun ω => ENNReal.ofReal (s ω)) {0} = 0 :=
    withDensity_absolutelyContinuous _ _ (measure_singleton 0)
  have h := (theorem_6_limit _ hsymm hzero hω (fun k => ?_)
    (fun k => (hmom k).le.trans (hgrow k)) κ₀)
  · rw [hmom] at h
    simp only [hs] at h
    refine ⟨h.1, h.2.1, ?_⟩
    simpa using h.2.2
  · refine (integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (ae_of_all _ fun ω => ENNReal.ofReal_lt_top)).2 ((hi k).congr (ae_of_all _ fun ω => ?_))
    simp only [ENNReal.toReal_ofReal (hs0 ω), smul_eq_mul]
    ring

end MazurDual
