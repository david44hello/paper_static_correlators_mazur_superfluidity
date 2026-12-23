/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.ContinuumDefs
public import MazurDual.ContinuumCalculus

/-!
# The quadratic form of the continuum Hamiltonian

Derivatives in the mean square, the product rule for multiplication by a smooth phase, and the
dependence of the form on the twist.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace MazurDual

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem hasPartial_partialDeriv {u : WaveFn ι d} (hu : u ∈ sobolev ι d) (p : ι × Fin d) :
    HasPartial p u (partialDeriv p u) :=
  tendsto_nhds_limUnder (hu p)

theorem HasPartial.partialDeriv_eq {p : ι × Fin d} {u v : WaveFn ι d} (h : HasPartial p u v) :
    partialDeriv p u = v :=
  Tendsto.limUnder_eq h

/-- Integration by parts. -/
theorem inner_partialDeriv {u v : WaveFn ι d} (hu : u ∈ sobolev ι d) (hv : v ∈ sobolev ι d)
    (p : ι × Fin d) : ⟪partialDeriv p u, v⟫_ℂ = -⟪u, partialDeriv p v⟫_ℂ :=
  (hasPartial_partialDeriv hu p).inner_left (hasPartial_partialDeriv hv p)

theorem partialDeriv_add {u v : WaveFn ι d} (hu : u ∈ sobolev ι d) (hv : v ∈ sobolev ι d)
    (p : ι × Fin d) : partialDeriv p (u + v) = partialDeriv p u + partialDeriv p v :=
  ((hasPartial_partialDeriv hu p).add (hasPartial_partialDeriv hv p)).partialDeriv_eq

theorem partialDeriv_smul (c : ℂ) {u : WaveFn ι d} (hu : u ∈ sobolev ι d) (p : ι × Fin d) :
    partialDeriv p (c • u) = c • partialDeriv p u :=
  ((hasPartial_partialDeriv hu p).smul c).partialDeriv_eq

namespace Continuum

variable {S : Continuum ι d}

omit [DecidableEq ι] in
theorem coeFn_multiply {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (u : WaveFn ι d) :
    multiply Φ u =ᵐ[MeasureTheory.volume] fun r => (Φ r : ℂ) * u r :=
  coeFn_multiply_of_continuous hΦ.continuous u

omit [DecidableEq ι] in
theorem multiply_add {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (u v : WaveFn ι d) :
    multiply Φ (u + v) = multiply Φ u + multiply Φ v :=
  multiply_add_right hΦ.continuous u v

omit [DecidableEq ι] in
theorem multiply_smul {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (c : ℂ) (u : WaveFn ι d) :
    multiply Φ (c • u) = c • multiply Φ u :=
  multiply_smul_right hΦ.continuous c u

omit [DecidableEq ι] in
theorem inner_multiply {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (u v : WaveFn ι d) :
    ⟪multiply Φ u, v⟫_ℂ = ⟪u, multiply Φ v⟫_ℂ :=
  inner_multiply_of_continuous hΦ.continuous u v

/-- The gradient of a phase is continuous, so it is bounded. -/
theorem continuous_gradPhase (S : Continuum ι d) {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ)
    (p : ι × Fin d) : Continuous (S.gradPhase Φ p) :=
  continuous_const.mul (continuous_coordDeriv hΦ p)

theorem multiply_mem_sobolev {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) {u : WaveFn ι d}
    (hu : u ∈ sobolev ι d) : multiply Φ u ∈ sobolev ι d :=
  fun p => ⟨_, (hasPartial_partialDeriv hu p).mul_phase hΦ⟩

/-- **The product rule.** Multiplication by a phase maps the form domain to itself. -/
theorem multiply_mem_domain {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) {u : WaveFn ι d}
    (hu : u ∈ S.domain) : multiply Φ u ∈ S.domain := by
  refine ⟨multiply_mem_sobolev hΦ hu.1, fun σ => ?_⟩
  rw [exchange_multiply hΦ.continuous σ (hΦ.symmetric σ), hu.2 σ, multiply_smul hΦ]

/-- **The product rule** for the partial derivatives. -/
theorem partialDeriv_multiply {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) {u : WaveFn ι d}
    (hu : u ∈ sobolev ι d) {p : ι × Fin d} (hL : S.L p.2 ≠ 0) :
    partialDeriv p (multiply Φ u) =
      multiply Φ (partialDeriv p u) + (S.L p.2 : ℂ) • multiply (S.gradPhase Φ p) u := by
  rw [((hasPartial_partialDeriv hu p).mul_phase hΦ).partialDeriv_eq,
    ← multiply_smul_left (S.continuous_gradPhase hΦ p)]
  congr 2
  ext r
  rw [gradPhase, mul_inv_cancel_left₀ hL]
  rfl

/-! ## The momentum -/

theorem momentum_add (θ : ℝ) (p : ι × Fin d) {u v : WaveFn ι d} (hu : u ∈ sobolev ι d)
    (hv : v ∈ sobolev ι d) : S.momentum θ p (u + v) = S.momentum θ p u + S.momentum θ p v := by
  simp only [momentum, partialDeriv_add hu hv, smul_add]
  abel

theorem momentum_smul (θ : ℝ) (p : ι × Fin d) (c : ℂ) {u : WaveFn ι d} (hu : u ∈ sobolev ι d) :
    S.momentum θ p (c • u) = c • S.momentum θ p u := by
  simp only [momentum, partialDeriv_smul c hu, smul_sub]
  rw [smul_comm c, smul_comm c]

theorem momentum_zero (p : ι × Fin d) (u : WaveFn ι d) :
    S.momentum 0 p u = (-Complex.I / S.L p.2) • partialDeriv p u := by
  simp [momentum]

theorem momentum_eq_sub (θ : ℝ) (p : ι × Fin d) (u : WaveFn ι d) :
    S.momentum θ p u =
      S.momentum 0 p u - ((if p.2 = S.x then θ else 0 : ℝ) : ℂ) • u := by
  rw [momentum_zero, momentum]

/-- The momentum is symmetric on `H¹`. -/
theorem inner_momentum (θ : ℝ) (p : ι × Fin d) {u v : WaveFn ι d} (hu : u ∈ sobolev ι d)
    (hv : v ∈ sobolev ι d) : ⟪S.momentum θ p u, v⟫_ℂ = ⟪u, S.momentum θ p v⟫_ℂ := by
  simp only [momentum, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_partialDeriv hu hv p, map_div₀, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- The product rule for the momentum. -/
theorem momentum_multiply {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (hS : S.IsAdmissible)
    {u : WaveFn ι d} (hu : u ∈ sobolev ι d) (p : ι × Fin d) :
    S.momentum 0 p (multiply Φ u) =
      multiply Φ (S.momentum 0 p u) - Complex.I • multiply (S.gradPhase Φ p) u := by
  have hL : (S.L p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hS.L_pos p.2).ne'
  rw [momentum_zero, momentum_zero, partialDeriv_multiply (S := S) hΦ hu (hS.L_pos p.2).ne',
    multiply_smul hΦ, smul_add, smul_smul, div_mul_cancel₀ _ hL, neg_smul, sub_eq_add_neg]

/-! ## The current -/

theorem exchange_momentum {u : WaveFn ι d} (hu : u ∈ S.domain) (σ : Equiv.Perm ι) (j : ι)
    (a : Fin d) :
    exchange σ (S.momentum 0 (j, a) u) = ((S.ε σ : ℤ) : ℂ) • S.momentum 0 (σ j, a) u := by
  have h := ((hasPartial_partialDeriv hu.1 (j, a)).exchange σ).partialDeriv_eq
  rw [hu.2 σ, partialDeriv_smul _ hu.1] at h
  rw [momentum_zero, momentum_zero, map_smul, ← h, smul_comm]

theorem currentOp_mem_sector {u : WaveFn ι d} (hu : u ∈ S.domain) :
    S.currentOp u ∈ sector ι d S.ε := by
  intro σ
  rw [currentOp, map_smul, map_sum]
  simp only [exchange_momentum hu]
  rw [← Finset.smul_sum, Equiv.sum_comp σ fun j => S.momentum 0 (j, S.x) u, smul_comm]

theorem currentOp_add {u v : WaveFn ι d} (hu : u ∈ S.domain) (hv : v ∈ S.domain) :
    S.currentOp (u + v) = S.currentOp u + S.currentOp v := by
  simp only [currentOp, momentum_add 0 _ hu.1 hv.1, Finset.sum_add_distrib, smul_add]

theorem currentOp_smul (c : ℂ) {u : WaveFn ι d} (hu : u ∈ S.domain) :
    S.currentOp (c • u) = c • S.currentOp u := by
  simp only [currentOp, momentum_smul 0 _ c hu.1, ← Finset.smul_sum]
  rw [smul_comm]

set_option linter.unusedVariables false in
theorem inner_currentOp (hS : S.IsAdmissible) {u v : WaveFn ι d} (hu : u ∈ S.domain)
    (hv : v ∈ S.domain) : ⟪S.currentOp u, v⟫_ℂ = ⟪u, S.currentOp v⟫_ℂ := by
  simp only [currentOp, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
    inner_momentum 0 _ hu.1 hv.1, map_neg, map_inv₀, Complex.conj_ofReal]

/-! ## The form -/

theorem integrable_potential (hS : S.IsAdmissible) {u v : WaveFn ι d} (hu : u ∈ S.domain)
    (hv : v ∈ S.domain) :
    Integrable fun r => (S.W r : ℂ) * (starRingEnd ℂ (u r) * v r) := by
  obtain ⟨a, b, -, -, -, h⟩ := hS.form_bound
  refine Integrable.mono' ((h u hu).1.norm.add (h v hv).1.norm) ?_ (ae_of_all _ fun r => ?_)
  · exact (Complex.measurable_ofReal.comp hS.measurable).aestronglyMeasurable.mul
      ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).mul
        (Lp.aestronglyMeasurable v))
  · simp only [Pi.add_apply, norm_mul, norm_pow, norm_norm, Complex.norm_real, RCLike.norm_conj]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    nlinarith [sq_nonneg (‖u r‖ - ‖v r‖), sq_nonneg ‖u r‖, sq_nonneg ‖v r‖]

theorem kinetic_add_right (θ : ℝ) {u v w : WaveFn ι d} (hv : v ∈ sobolev ι d)
    (hw : w ∈ sobolev ι d) : S.kinetic θ u (v + w) = S.kinetic θ u v + S.kinetic θ u w := by
  simp only [kinetic, momentum_add θ _ hv hw, inner_add_right, Finset.sum_add_distrib, mul_add]

theorem potential_add_right (hS : S.IsAdmissible) {u v w : WaveFn ι d} (hu : u ∈ S.domain)
    (hv : v ∈ S.domain) (hw : w ∈ S.domain) :
    S.potential u (v + w) = S.potential u v + S.potential u w := by
  rw [potential, potential, potential,
    ← integral_add (integrable_potential hS hu hv) (integrable_potential hS hu hw)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add v w] with r h
  rw [h, Pi.add_apply]
  ring

theorem energyForm_add_right (hS : S.IsAdmissible) (θ : ℝ) {u v w : WaveFn ι d}
    (hu : u ∈ S.domain) (hv : v ∈ S.domain) (hw : w ∈ S.domain) :
    S.energyForm θ u (v + w) = S.energyForm θ u v + S.energyForm θ u w := by
  rw [energyForm, energyForm, energyForm, kinetic_add_right θ hv.1 hw.1,
    potential_add_right hS hu hv hw]
  ring

theorem kinetic_smul_right (θ : ℝ) (c : ℂ) {u v : WaveFn ι d} (hv : v ∈ sobolev ι d) :
    S.kinetic θ u (c • v) = c * S.kinetic θ u v := by
  simp only [kinetic, momentum_smul θ _ c hv, inner_smul_right, ← Finset.mul_sum]
  ring

theorem potential_smul_right (c : ℂ) (u v : WaveFn ι d) :
    S.potential u (c • v) = c * S.potential u v := by
  rw [potential, potential, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c v] with r h
  rw [h, Pi.smul_apply, smul_eq_mul]
  ring

set_option linter.unusedVariables false in
theorem energyForm_smul_right (θ : ℝ) (c : ℂ) {u v : WaveFn ι d}
    (hu : u ∈ S.domain) (hv : v ∈ S.domain) :
    S.energyForm θ u (c • v) = c * S.energyForm θ u v := by
  rw [energyForm, energyForm, kinetic_smul_right θ c hv.1, potential_smul_right, mul_add]

theorem energyForm_symm (θ : ℝ) (u v : WaveFn ι d) :
    (starRingEnd ℂ) (S.energyForm θ u v) = S.energyForm θ v u := by
  rw [energyForm, energyForm, map_add]
  congr 1
  · simp only [kinetic, map_mul, map_inv₀, Complex.conj_ofReal, map_sum, inner_conj_symm]
  · rw [potential, potential, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
    ring

omit [DecidableEq ι] in
theorem sum_direction (x : Fin d) (c : ℂ) (f : ι × Fin d → ℂ) :
    ∑ p, (if p.2 = x then c else 0) * f p = c * ∑ j : ι, f (j, x) := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- The dependence of the form on the twist. -/
theorem energyForm_twist (hS : S.IsAdmissible) (θ : ℝ) {u v : WaveFn ι d} (hu : u ∈ S.domain)
    (hv : v ∈ S.domain) :
    S.energyForm θ u v = S.energyForm 0 u v + θ * ⟪u, S.currentOp v⟫_ℂ +
      ((θ ^ 2 * (Fintype.card ι / (2 * S.m)) : ℝ) : ℂ) * ⟪u, v⟫_ℂ := by
  have hm : (S.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hS.m_pos.ne'
  have h1 : ∀ p : ι × Fin d, ⟪S.momentum θ p u, S.momentum θ p v⟫_ℂ =
      ⟪S.momentum 0 p u, S.momentum 0 p v⟫_ℂ +
        (if p.2 = S.x then (θ : ℂ) else 0) * (-2 * ⟪u, S.momentum 0 p v⟫_ℂ) +
        (if p.2 = S.x then (θ : ℂ) ^ 2 else 0) * ⟪u, v⟫_ℂ := fun p => by
    rw [momentum_eq_sub θ p u, momentum_eq_sub θ p v]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, inner_momentum 0 p hu.1 hv.1]
    split_ifs
    · ring
    · simp
  have h2 : S.kinetic θ u v = S.kinetic 0 u v + θ * ⟪u, S.currentOp v⟫_ℂ +
      ((θ ^ 2 * (Fintype.card ι / (2 * S.m)) : ℝ) : ℂ) * ⟪u, v⟫_ℂ := by
    rw [kinetic, kinetic, Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_add_distrib,
      Finset.sum_add_distrib, sum_direction S.x (θ : ℂ) fun p => -2 * ⟪u, S.momentum 0 p v⟫_ℂ,
      sum_direction S.x ((θ : ℂ) ^ 2) fun _ => ⟪u, v⟫_ℂ, ← Finset.mul_sum, currentOp,
      inner_smul_right, inner_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    field_simp
  rw [energyForm, energyForm, h2]
  ring

theorem kinetic_self (θ : ℝ) (u : WaveFn ι d) :
    S.kinetic θ u u = (((2 * S.m)⁻¹ * ∑ p, ‖S.momentum θ p u‖ ^ 2 : ℝ) : ℂ) := by
  simp only [kinetic, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem potential_self (u : WaveFn ι d) :
    S.potential u u = ((∫ r, S.W r * ‖u r‖ ^ 2 : ℝ) : ℂ) := by
  refine (integral_congr_ae (ae_of_all _ fun r => ?_)).trans (integral_ofReal (𝕜 := ℂ))
  simp only [RCLike.conj_mul]
  push_cast
  rfl

theorem norm_currentOp_sq_le (hS : S.IsAdmissible) (u : WaveFn ι d) :
    ‖S.currentOp u‖ ^ 2 ≤ 2 * Fintype.card ι / S.m * (S.kinetic 0 u u).re := by
  have hm := hS.m_pos
  have h1 : ‖S.currentOp u‖ ≤ S.m⁻¹ * ∑ j : ι, ‖S.momentum 0 (j, S.x) u‖ := by
    rw [currentOp, norm_smul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg hm.le]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_pos.2 hm).le
  have h2 : (∑ j : ι, ‖S.momentum 0 (j, S.x) u‖) ^ 2 ≤
      Fintype.card ι * ∑ j : ι, ‖S.momentum 0 (j, S.x) u‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun j : ι => ‖S.momentum 0 (j, S.x) u‖)
  have h3 : ∑ j : ι, ‖S.momentum 0 (j, S.x) u‖ ^ 2 ≤ ∑ p, ‖S.momentum 0 p u‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun j _ => Finset.single_le_sum
      (f := fun a => ‖S.momentum 0 (j, a) u‖ ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ S.x)
  rw [kinetic_self, Complex.ofReal_re]
  calc ‖S.currentOp u‖ ^ 2 ≤ (S.m⁻¹ * ∑ j : ι, ‖S.momentum 0 (j, S.x) u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = S.m⁻¹ ^ 2 * (∑ j : ι, ‖S.momentum 0 (j, S.x) u‖) ^ 2 := mul_pow _ _ _
    _ ≤ S.m⁻¹ ^ 2 * (Fintype.card ι * ∑ p, ‖S.momentum 0 p u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)))
          (sq_nonneg _)
    _ = 2 * Fintype.card ι / S.m * ((2 * S.m)⁻¹ * ∑ p, ‖S.momentum 0 p u‖ ^ 2) := by
        field_simp

/-- The form is bounded below, and the current is bounded relative to it. -/
theorem exists_form_lower_bound (hS : S.IsAdmissible) : ∃ c C : ℝ, 0 ≤ c ∧ 0 ≤ C ∧
    ∀ u ∈ S.domain, 0 ≤ (S.energyForm 0 u u).re + c * ‖u‖ ^ 2 ∧
      ‖S.currentOp u‖ ^ 2 ≤ C * ((S.energyForm 0 u u).re + c * ‖u‖ ^ 2) := by
  obtain ⟨a, b, -, ha, hb, h⟩ := hS.form_bound
  have ha' : 0 < 1 - a := sub_pos.2 ha
  have hK : 0 ≤ 2 * (Fintype.card ι : ℝ) / S.m :=
    div_nonneg (by positivity) hS.m_pos.le
  refine ⟨b, 2 * Fintype.card ι / S.m * (1 - a)⁻¹, hb, mul_nonneg hK (inv_pos.2 ha').le,
    fun u hu => ?_⟩
  have h1 := (abs_le.1 (h u hu).2).1
  have h2 : 0 ≤ (S.kinetic 0 u u).re := by
    rw [kinetic_self, Complex.ofReal_re]
    exact mul_nonneg (inv_nonneg.2 (by linarith [hS.m_pos]))
      (Finset.sum_nonneg fun p _ => sq_nonneg _)
  have h3 : (1 - a) * (S.kinetic 0 u u).re ≤ (S.energyForm 0 u u).re + b * ‖u‖ ^ 2 := by
    rw [energyForm, Complex.add_re, potential_self, Complex.ofReal_re]
    linarith
  refine ⟨(mul_nonneg ha'.le h2).trans h3, (norm_currentOp_sq_le hS u).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK
  rw [le_inv_mul_iff₀ ha']
  exact h3

/-! ## Commutators with a phase -/

omit [DecidableEq ι] in
theorem integral_sum_mul_norm_sq{κ : Type*} [Fintype κ] {g : κ → Positions ι d → ℝ}
    (hg : ∀ k, Continuous (g k)) (u : WaveFn ι d) :
    ∫ r, (∑ k, g k r) * ‖u r‖ ^ 2 = ∑ k, ∫ r, g k r * ‖u r‖ ^ 2 := by
  simp only [Finset.sum_mul]
  exact integral_finsetSum _ fun k _ => integrable_mul_norm_sq (hg k) u

/-- The commutator `i [J, Φ] = -(1/m) ∑ ∂_{j,x} Φ` in the sense of forms. -/
theorem commutator_current {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (hS : S.IsAdmissible)
    {u : WaveFn ι d} (hu : u ∈ S.domain) :
    Complex.I * (⟪S.currentOp u, multiply Φ u⟫_ℂ - ⟪multiply Φ u, S.currentOp u⟫_ℂ) =
      ((-S.m⁻¹ * ∫ r, (∑ j : ι, S.gradPhase Φ (j, S.x) r) * ‖u r‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ∀ p : ι × Fin d, ⟪S.momentum 0 p u, multiply Φ u⟫_ℂ =
      ⟪multiply Φ u, S.momentum 0 p u⟫_ℂ -
        Complex.I * ((∫ r, S.gradPhase Φ p r * ‖u r‖ ^ 2 : ℝ) : ℂ) := fun p => by
    rw [inner_momentum 0 p hu.1 (multiply_mem_sobolev hΦ hu.1), momentum_multiply hΦ hS hu.1,
      inner_sub_right, inner_smul_right, inner_multiply_self (S.continuous_gradPhase hΦ p),
      inner_multiply hΦ]
  rw [integral_sum_mul_norm_sq fun j => S.continuous_gradPhase hΦ (j, S.x)]
  simp only [currentOp, inner_smul_left, inner_smul_right, sum_inner, inner_sum, h1, map_neg,
    map_inv₀, Complex.conj_ofReal, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast
  linear_combination (S.m : ℂ)⁻¹ *
    (∑ j : ι, ((∫ r, S.gradPhase Φ (j, S.x) r * ‖u r‖ ^ 2 : ℝ) : ℂ)) * Complex.I_mul_I

theorem potential_multiply {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (u v : WaveFn ι d) :
    S.potential (multiply Φ u) v = S.potential u (multiply Φ v) := by
  refine integral_congr_ae ?_
  filter_upwards [coeFn_multiply hΦ u, coeFn_multiply hΦ v] with r h1 h2
  rw [h1, h2, map_mul, Complex.conj_ofReal]
  ring

theorem momentum_commutator {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (hS : S.IsAdmissible)
    {u : WaveFn ι d} (hu : u ∈ sobolev ι d) (p : ι × Fin d) :
    2 * ⟪S.momentum 0 p (multiply Φ u), S.momentum 0 p (multiply Φ u)⟫_ℂ -
        ⟪S.momentum 0 p (multiply Φ (multiply Φ u)), S.momentum 0 p u⟫_ℂ -
        ⟪S.momentum 0 p u, S.momentum 0 p (multiply Φ (multiply Φ u))⟫_ℂ =
      2 * ((∫ r, S.gradPhase Φ p r ^ 2 * ‖u r‖ ^ 2 : ℝ) : ℂ) := by
  have hg := S.continuous_gradPhase hΦ p
  have h1 : ⟪multiply (S.gradPhase Φ p) u, multiply (S.gradPhase Φ p) u⟫_ℂ =
      ((∫ r, S.gradPhase Φ p r ^ 2 * ‖u r‖ ^ 2 : ℝ) : ℂ) := by
    have hg2 : Continuous fun r => S.gradPhase Φ p r ^ 2 := hg.pow 2
    rw [inner_multiply_of_continuous hg, multiply_multiply hg hg, ← inner_multiply_self hg2]
    simp only [pow_two]
  rw [← h1, momentum_multiply hΦ hS (multiply_mem_sobolev hΦ hu), momentum_multiply hΦ hS hu,
    multiply_comm hg hΦ.continuous]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_multiply hΦ,
    multiply_sub_right hΦ.continuous, multiply_smul hΦ, Complex.conj_I]
  linear_combination (-2 * ⟪multiply (S.gradPhase Φ p) u, multiply (S.gradPhase Φ p) u⟫_ℂ) *
    Complex.I_mul_I

/-- The double commutator `[Φ, [H, Φ]] = (1/m) ∑ |∇_j Φ|²` in the sense of forms. -/
theorem commutator_energy {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (hS : S.IsAdmissible)
    {u : WaveFn ι d} (hu : u ∈ S.domain) :
    2 * S.energyForm 0 (multiply Φ u) (multiply Φ u) -
        S.energyForm 0 (multiply Φ (multiply Φ u)) u -
        S.energyForm 0 u (multiply Φ (multiply Φ u)) =
      ((S.m⁻¹ * ∫ r, (∑ p, S.gradPhase Φ p r ^ 2) * ‖u r‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := Finset.sum_congr rfl fun p (_ : p ∈ Finset.univ) =>
    momentum_commutator (S := S) hΦ hS hu.1 p
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  have hg2 : ∀ p, Continuous fun r => S.gradPhase Φ p r ^ 2 := fun p =>
    (S.continuous_gradPhase hΦ p).pow 2
  rw [integral_sum_mul_norm_sq hg2]
  simp only [energyForm, kinetic, potential_multiply hΦ]
  push_cast at h1 ⊢
  linear_combination (2 * (S.m : ℂ))⁻¹ * h1

end Continuum

end MazurDual
