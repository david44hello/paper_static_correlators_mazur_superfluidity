/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.ContinuumFourier

/-!
# The kinetic energy on the Fourier side

The kinetic energy multiplies the Fourier coefficients by `(2 m)⁻¹ ∑ (2 π k / L)²`. The operator
`(1 + T)^(-1/2)` maps the wave functions onto the Sobolev space and is compact, symmetric and
injective. The relative form bound makes the twisted form comparable to `1 + T`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace MazurDual

noncomputable section

/-! ## Gaussian sums -/

theorem summable_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => Real.exp (-a * (n : ℝ) ^ 2) := by
  have h1 : Summable fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
      (Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 ha))
    refine Real.exp_le_exp.2 ?_
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using h1, by simpa using h1⟩

theorem summable_prod_pi {P : Type} [Fintype P] {g : P → ℤ → ℝ} (h0 : ∀ p n, 0 ≤ g p n)
    (h : ∀ p, Summable (g p)) : Summable fun k : P → ℤ => ∏ p, g p (k p) := by
  classical
  refine summable_of_sum_le (c := ∏ p, ∑' n, g p n)
    (fun k => Finset.prod_nonneg fun p _ => h0 p _) fun s => ?_
  calc ∑ k ∈ s, ∏ p, g p (k p)
      ≤ ∑ k ∈ Fintype.piFinset fun p => s.image fun k => k p, ∏ p, g p (k p) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => Fintype.mem_piFinset.2 fun p => Finset.mem_image_of_mem _ hk)
          (fun k _ _ => Finset.prod_nonneg fun p _ => h0 p _)
    _ = ∏ p, ∑ n ∈ s.image fun k => k p, g p n := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ p, ∑' n, g p n :=
        Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun n _ => h0 p n)
          fun p _ => (h p).sum_le_tsum _ fun n _ => h0 p n

namespace Continuum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} (S : Continuum ι d)

/-! ## The kinetic energy of a plane wave -/

/-- The momentum `2 π k / L` of a plane wave in the coordinate `p`. -/
def waveNumber (k : ι × Fin d → ℤ) (p : ι × Fin d) : ℝ := 2 * Real.pi * k p / S.L p.2

/-- The kinetic energy of a plane wave. -/
def level (k : ι × Fin d → ℤ) : ℝ := (2 * S.m)⁻¹ * ∑ p, S.waveNumber k p ^ 2

/-- The multiplier `(1 + T)^(-1/2)`. -/
def weight (k : ι × Fin d → ℤ) : ℝ := (√(1 + S.level k))⁻¹

/-- The operator `(1 + T)^(-1/2)`. -/
def root : WaveFn ι d →L[ℂ] WaveFn ι d := multiplier fun k => (S.weight k : ℂ)

variable {S}

theorem level_nonneg (hm : 0 < S.m) (k : ι × Fin d → ℤ) : 0 ≤ S.level k := by
  unfold level
  positivity

theorem weight_pos (hm : 0 < S.m) (k : ι × Fin d → ℤ) : 0 < S.weight k := by
  have := level_nonneg hm k
  unfold weight
  positivity

theorem weight_sq (hm : 0 < S.m) (k : ι × Fin d → ℤ) :
    (1 + S.level k) * S.weight k ^ 2 = 1 := by
  have := level_nonneg hm k
  rw [weight, inv_pow, Real.sq_sqrt (by positivity)]
  exact mul_inv_cancel₀ (by positivity)

theorem weight_le_one (hm : 0 < S.m) (k : ι × Fin d → ℤ) : ‖(S.weight k : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (weight_pos hm k).le]
  have h1 := weight_sq hm k
  have h2 := level_nonneg hm k
  nlinarith [weight_pos hm k, mul_nonneg h2 (sq_nonneg (S.weight k))]

theorem abs_waveNumber_mul_weight_le (hm : 0 < S.m) (k : ι × Fin d → ℤ) (p : ι × Fin d) :
    |S.waveNumber k p * S.weight k| ≤ √(2 * S.m) := by
  refine Real.abs_le_sqrt ?_
  have h1 : S.waveNumber k p ^ 2 ≤ 2 * S.m * S.level k := by
    rw [level, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    exact Finset.single_le_sum (f := fun p => S.waveNumber k p ^ 2) (fun q _ => sq_nonneg _)
      (Finset.mem_univ p)
  calc (S.waveNumber k p * S.weight k) ^ 2 = S.waveNumber k p ^ 2 * S.weight k ^ 2 := mul_pow _ _ _
    _ ≤ 2 * S.m * S.level k * S.weight k ^ 2 := by gcongr
    _ ≤ 2 * S.m * ((1 + S.level k) * S.weight k ^ 2) := by
        nlinarith [mul_nonneg hm.le (sq_nonneg (S.weight k))]
    _ = 2 * S.m := by rw [weight_sq hm, mul_one]

theorem level_exchange (σ : Equiv.Perm ι) (k : ι × Fin d → ℤ) :
    S.level (fun p => k (σ p.1, p.2)) = S.level k := by
  unfold level
  congr 1
  exact (Equiv.prodCongr σ (Equiv.refl (Fin d))).sum_comp fun p => S.waveNumber k p ^ 2

theorem summable_exp_level (hm : 0 < S.m) (hL : ∀ a, 0 < S.L a) {c : ℝ} (hc : 0 < c) :
    Summable fun k => Real.exp (-c * S.level k) := by
  have h : ∀ p : ι × Fin d, 0 < c * (2 * S.m)⁻¹ * (2 * Real.pi / S.L p.2) ^ 2 := fun p => by
    have := hL p.2
    positivity
  refine (summable_prod_pi (fun p n => (Real.exp_pos _).le)
    fun p => summable_exp_neg_sq (h p)).congr fun k => ?_
  rw [← Real.exp_sum]
  congr 1
  rw [level, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [waveNumber]
  ring

theorem tendsto_weight (hm : 0 < S.m) (hL : ∀ a, 0 < S.L a) :
    Tendsto (fun k => (S.weight k : ℂ)) cofinite (𝓝 0) := by
  have h1 : Tendsto (fun k => -1 * S.level k) cofinite atBot :=
    Real.tendsto_exp_comp_nhds_zero.1 (summable_exp_level hm hL one_pos).tendsto_cofinite_zero
  have h2 : Tendsto (fun k => S.level k) cofinite atTop :=
    (tendsto_neg_atBot_atTop.comp h1).congr fun k => by simp
  have h3 : Tendsto (fun k => S.weight k) cofinite (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ 1 h2)).inv_tendsto_atTop
  have h4 := (Complex.continuous_ofReal.tendsto 0).comp h3
  rwa [Complex.ofReal_zero] at h4

/-! ## The operator `(1 + T)^(-1/2)` -/

theorem coeff_root (hm : 0 < S.m) (u : WaveFn ι d) (k : ι × Fin d → ℤ) :
    coeff (S.root u) k = S.weight k * coeff u k :=
  coeff_multiplier zero_le_one (weight_le_one hm) u k

theorem isCompactOperator_root (hm : 0 < S.m) (hL : ∀ a, 0 < S.L a) :
    IsCompactOperator S.root :=
  isCompactOperator_multiplier zero_le_one (weight_le_one hm) (tendsto_weight hm hL)

theorem inner_root (hm : 0 < S.m) (u v : WaveFn ι d) : ⟪S.root u, v⟫_ℂ = ⟪u, S.root v⟫_ℂ :=
  inner_multiplier (coeff_root hm) u v

theorem root_injective (hm : 0 < S.m) : Function.Injective S.root := by
  intro u v h
  refine coeff_ext fun k => ?_
  have h1 := congrArg (fun w => coeff w k) h
  simp only [coeff_root hm] at h1
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (weight_pos hm k).ne') h1

theorem exchange_root (hm : 0 < S.m) (σ : Equiv.Perm ι) (u : WaveFn ι d) :
    exchange σ (S.root u) = S.root (exchange σ u) := by
  refine coeff_ext fun k => ?_
  rw [coeff_exchange, coeff_root hm, coeff_root hm, coeff_exchange, weight, level_exchange, weight]

theorem root_mem_sobolev (hm : 0 < S.m) (hL : ∀ a, 0 < S.L a) (u : WaveFn ι d) :
    S.root u ∈ sobolev ι d := by
  intro p
  have hb : ∀ k, ‖2 * Real.pi * Complex.I * k p * S.weight k‖ ≤ S.L p.2 * √(2 * S.m) := by
    intro k
    have h1 : (2 * Real.pi * Complex.I * k p * S.weight k : ℂ) =
        Complex.I * ((S.L p.2 * (S.waveNumber k p * S.weight k) : ℝ) : ℂ) := by
      have h2 : S.L p.2 * (S.waveNumber k p * S.weight k) = 2 * Real.pi * k p * S.weight k := by
        rw [waveNumber]
        field_simp [(hL p.2).ne']
      rw [h2]
      push_cast
      ring
    rw [h1, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (hL p.2)]
    exact mul_le_mul_of_nonneg_left (abs_waveNumber_mul_weight_le hm k p) (hL p.2).le
  refine ⟨multiplier (fun k => 2 * Real.pi * Complex.I * k p * S.weight k) u,
    hasPartial_of_coeff fun k => ?_⟩
  rw [coeff_multiplier (mul_nonneg (hL p.2).le (Real.sqrt_nonneg _)) hb, coeff_root hm]
  ring

theorem mem_sector_iff {u : WaveFn ι d} :
    u ∈ sector ι d S.ε ↔ ∀ σ, exchange σ u = ((S.ε σ : ℤ) : ℂ) • u := Iff.rfl

theorem root_mem_sector (hm : 0 < S.m) {u : WaveFn ι d} :
    S.root u ∈ sector ι d S.ε ↔ u ∈ sector ι d S.ε := by
  rw [mem_sector_iff, mem_sector_iff]
  refine forall_congr' fun σ => ?_
  rw [exchange_root hm, ← map_smul]
  exact (root_injective hm).eq_iff

theorem isClosed_sector : IsClosed (sector ι d S.ε : Set (WaveFn ι d)) := by
  have h : (sector ι d S.ε : Set (WaveFn ι d)) =
      ⋂ σ, {u | exchange σ u = ((S.ε σ : ℤ) : ℂ) • u} := by
    ext u
    rw [Set.mem_iInter]
    exact mem_sector_iff
  rw [h]
  exact isClosed_iInter fun σ =>
    isClosed_eq (exchange σ).continuous (continuous_const_smul _)

/-! ## The kinetic energy -/

theorem coeff_momentum (θ : ℝ) {u : WaveFn ι d} (hu : u ∈ sobolev ι d) (p : ι × Fin d)
    (k : ι × Fin d → ℤ) : coeff (S.momentum θ p u) k =
      ((S.waveNumber k p - if p.2 = S.x then θ else 0 : ℝ) : ℂ) * coeff u k := by
  rw [momentum, coeff_sub, coeff_smul, coeff_smul, coeff_partialDeriv hu, waveNumber,
    Complex.ofReal_sub, sub_mul]
  congr 1
  push_cast
  linear_combination (-(2 * Real.pi * k p / S.L p.2 : ℂ) * coeff u k) * Complex.I_mul_I

theorem momentum_eq (θ : ℝ) (p : ι × Fin d) (u : WaveFn ι d) :
    S.momentum θ p u = S.momentum 0 p u - ((if p.2 = S.x then θ else 0 : ℝ) : ℂ) • u := by
  simp [momentum]

theorem kinetic_re (θ : ℝ) (u : WaveFn ι d) :
    (S.kinetic θ u u).re = (2 * S.m)⁻¹ * ∑ p, ‖S.momentum θ p u‖ ^ 2 := by
  have h : S.kinetic θ u u = (((2 * S.m)⁻¹ * ∑ p, ‖S.momentum θ p u‖ ^ 2 : ℝ) : ℂ) := by
    rw [kinetic, Complex.ofReal_mul (2 * S.m)⁻¹, Complex.ofReal_inv, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h, Complex.ofReal_re]

theorem kinetic_nonneg (hm : 0 < S.m) (θ : ℝ) (u : WaveFn ι d) : 0 ≤ (S.kinetic θ u u).re := by
  rw [kinetic_re]
  positivity

/-- The kinetic energy as a sum over the plane waves. -/
theorem hasSum_kinetic {u : WaveFn ι d} (hu : u ∈ sobolev ι d) :
    HasSum (fun k => S.level k * ‖coeff u k‖ ^ 2) (S.kinetic 0 u u).re := by
  rw [kinetic_re]
  have h1 := (hasSum_sum (s := Finset.univ)
    fun p _ => hasSum_sq_coeff (S.momentum 0 p u)).mul_left (2 * S.m)⁻¹
  refine h1.congr_fun fun k => ?_
  rw [level, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_momentum 0 hu, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp

/-- The norm of `u` is the norm of `(1 + T)^(-1/2) u` in the Sobolev space. -/
theorem norm_sq_root (hm : 0 < S.m) (hL : ∀ a, 0 < S.L a) (u : WaveFn ι d) :
    (S.kinetic 0 (S.root u) (S.root u)).re + ‖S.root u‖ ^ 2 = ‖u‖ ^ 2 := by
  refine ((hasSum_kinetic (root_mem_sobolev hm hL u)).add (hasSum_sq_coeff _)).unique
    ((hasSum_sq_coeff u).congr_fun fun k => ?_)
  rw [coeff_root hm, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linear_combination ‖coeff u k‖ ^ 2 * weight_sq hm k

/-- Every element of the Sobolev space is in the range of `(1 + T)^(-1/2)`. -/
theorem exists_root_eq (hm : 0 < S.m) {u : WaveFn ι d} (hu : u ∈ sobolev ι d) :
    ∃ f, S.root f = u := by
  have hb : ∀ p k, ‖((S.waveNumber k p * S.weight k : ℝ) : ℂ)‖ ≤ √(2 * S.m) := fun p k => by
    rw [Complex.norm_real]
    exact abs_waveNumber_mul_weight_le hm k p
  refine ⟨S.root u + (((2 * S.m)⁻¹ : ℝ) : ℂ) • ∑ p,
    multiplier (fun k => ((S.waveNumber k p * S.weight k : ℝ) : ℂ)) (S.momentum 0 p u),
    coeff_ext fun k => ?_⟩
  rw [coeff_root hm, coeff_add, coeff_root hm, coeff_smul, coeff_sum]
  have h1 : ∀ p, coeff (multiplier (fun k => ((S.waveNumber k p * S.weight k : ℝ) : ℂ))
      (S.momentum 0 p u)) k = ((S.waveNumber k p ^ 2 : ℝ) : ℂ) * (S.weight k * coeff u k) := by
    intro p
    rw [coeff_multiplier (Real.sqrt_nonneg _) (hb p), coeff_momentum 0 hu]
    simp only [ite_self, sub_zero]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun p _ => h1 p, ← Finset.sum_mul, ← Complex.ofReal_sum]
  have h2 : ((1 + S.level k) * S.weight k ^ 2 : ℂ) = 1 := by exact_mod_cast weight_sq hm k
  have h3 : (S.level k : ℂ) =
      (((2 * S.m)⁻¹ : ℝ) : ℂ) * ((∑ p, S.waveNumber k p ^ 2 : ℝ) : ℂ) := by
    rw [level, Complex.ofReal_mul]
  linear_combination coeff u k * h2 - S.weight k ^ 2 * coeff u k * h3

/-! ## Comparison of the form with the kinetic energy -/

theorem energyForm_re (θ : ℝ) (u : WaveFn ι d) :
    (S.energyForm θ u u).re = (S.kinetic θ u u).re + ∫ r, S.W r * ‖u r‖ ^ 2 := by
  have h : S.potential u u = ((∫ r, S.W r * ‖u r‖ ^ 2 : ℝ) : ℂ) := by
    rw [potential, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only [Complex.conj_mul']
    push_cast
    ring
  rw [energyForm, Complex.add_re, h, Complex.ofReal_re]

theorem norm_sub_sq_ge {E : Type} [SeminormedAddCommGroup E] (x y : E) {η : ℝ} (hη : 0 < η) :
    (1 - η) * ‖x‖ ^ 2 - η⁻¹ * ‖y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have h1 : (‖x‖ - ‖y‖) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [← sq_abs (‖x‖ - ‖y‖)]
    gcongr
    exact abs_norm_sub_norm_le x y
  have h2 : 0 ≤ η⁻¹ * (η * ‖x‖ - ‖y‖) ^ 2 := by positivity
  have h3 : η⁻¹ * (η * ‖x‖ - ‖y‖) ^ 2 = η * ‖x‖ ^ 2 - 2 * ‖x‖ * ‖y‖ + η⁻¹ * ‖y‖ ^ 2 := by
    field_simp
    ring
  nlinarith [sq_nonneg ‖y‖]

theorem norm_sub_sq_le {E : Type} [SeminormedAddCommGroup E] (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : ‖x - y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
    gcongr
    exact norm_sub_le x y
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem norm_twist_sq_le (θ : ℝ) (p : ι × Fin d) (u : WaveFn ι d) :
    ‖((if p.2 = S.x then θ else 0 : ℝ) : ℂ) • u‖ ^ 2 ≤ θ ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  split_ifs
  · exact le_rfl
  · simpa using sq_nonneg θ

/-- The twisted form is bounded above and below by the kinetic energy, up to a multiple of the
norm. -/
theorem exists_form_bounds (hS : S.IsAdmissible) (θ : ℝ) : ∃ δ c C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∀ u ∈ S.domain,
      δ * ((S.kinetic 0 u u).re + ‖u‖ ^ 2) ≤ (S.energyForm θ u u).re + c * ‖u‖ ^ 2 ∧
      (S.energyForm θ u u).re + c * ‖u‖ ^ 2 ≤ C * ((S.kinetic 0 u u).re + ‖u‖ ^ 2) := by
  obtain ⟨a, b, ha0, ha1, hb0, hW⟩ := hS.form_bound
  have hm := hS.m_pos
  set η : ℝ := (1 - a) / 2 with hη
  have hη0 : 0 < η := by linarith
  set N : ℝ := (2 * S.m)⁻¹ * (Fintype.card (ι × Fin d) * θ ^ 2) with hN
  have hN0 : 0 ≤ N := by positivity
  set c : ℝ := b + η⁻¹ * N + η with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨η, c, 2 + a + 2 * N + b + c, hη0, by positivity, fun u hu => ?_⟩
  have h0 := kinetic_nonneg hm 0 u
  have hu0 := sq_nonneg ‖u‖
  have h1 := abs_le.1 (hW u hu).2
  have hlow : (1 - η) * (S.kinetic 0 u u).re - η⁻¹ * N * ‖u‖ ^ 2 ≤ (S.kinetic θ u u).re := by
    have h2 : ∑ p, ((1 - η) * ‖S.momentum 0 p u‖ ^ 2 - η⁻¹ * (θ ^ 2 * ‖u‖ ^ 2)) ≤
        ∑ p, ‖S.momentum θ p u‖ ^ 2 := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [momentum_eq θ]
      refine le_trans ?_ (norm_sub_sq_ge _ _ hη0)
      gcongr
      exact norm_twist_sq_le θ p u
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (mul_nonneg zero_le_two hm.le))
    rw [kinetic_re, kinetic_re]
    refine le_trans (le_of_eq ?_) h3
    rw [hN]
    ring
  have hup : (S.kinetic θ u u).re ≤ 2 * (S.kinetic 0 u u).re + 2 * N * ‖u‖ ^ 2 := by
    have h2 : ∑ p, ‖S.momentum θ p u‖ ^ 2 ≤
        ∑ p, (2 * ‖S.momentum 0 p u‖ ^ 2 + 2 * (θ ^ 2 * ‖u‖ ^ 2)) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [momentum_eq θ]
      refine (norm_sub_sq_le _ _).trans ?_
      gcongr
      exact norm_twist_sq_le θ p u
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (mul_nonneg zero_le_two hm.le))
    rw [kinetic_re, kinetic_re]
    refine h3.trans (le_of_eq ?_)
    rw [hN]
    ring
  rw [energyForm_re]
  constructor
  · have h4 : 1 - η - a = η := by rw [hη]; ring
    have h5 : (1 - η) * (S.kinetic 0 u u).re - a * (S.kinetic 0 u u).re =
        η * (S.kinetic 0 u u).re := by rw [← sub_mul, h4]
    have h6 : c * ‖u‖ ^ 2 = b * ‖u‖ ^ 2 + η⁻¹ * N * ‖u‖ ^ 2 + η * ‖u‖ ^ 2 := by rw [hc]; ring
    linarith [h1.1]
  · have h7 : 0 ≤ (2 * N + b + c) * (S.kinetic 0 u u).re := by positivity
    have h8 : 0 ≤ (2 + a) * ‖u‖ ^ 2 := by positivity
    nlinarith [h1.2]

end Continuum

end

end MazurDual
