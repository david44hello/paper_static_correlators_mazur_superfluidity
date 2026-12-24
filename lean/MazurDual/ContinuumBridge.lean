/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.ContinuumDrude
public import MazurDual.ContinuumZero
public import MazurDual.ContinuumDensityPhase

/-!
# The continuum system as a family of forms

The form of the Hamiltonian on the space of wave functions with the exchange sign of the particles
is a family `q + θ J + θ² N / 2m`. The general bounds for such families are translated back.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace MazurDual

namespace Continuum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {S : Continuum ι d}

/-- The continuum system as a family of forms on the space of wave functions with the exchange sign
of the particles. -/
noncomputable def twistForm (hS : S.IsAdmissible) : TwistForm (sector ι d S.ε) where
  Q := S.domain.comap (sector ι d S.ε).subtype
  q := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun u v => S.energyForm 0 (u : sector ι d S.ε) (v : sector ι d S.ε))
    (fun u u' v => energyForm_add_left hS 0 v.2 u.2 u'.2)
    (fun a u v => by
      have h := energyForm_smul_right (S := S) 0 a v.2 u.2
      rw [← energyForm_symm, ← energyForm_symm 0 ((v : sector ι d S.ε) : WaveFn ι d), smul_eq_mul,
        ← map_mul]
      exact congrArg _ h)
    (fun u v v' => energyForm_add_right hS 0 u.2 v.2 v'.2)
    (fun a u v => energyForm_smul_right 0 a u.2 v.2)
  J :=
    { toFun := fun u => ⟨S.currentOp (u : sector ι d S.ε), currentOp_mem_sector u.2⟩
      map_add' := fun u v => Subtype.ext (currentOp_add u.2 v.2)
      map_smul' := fun a u => Subtype.ext (currentOp_smul a u.2) }
  k := Fintype.card ι / S.m
  c := (exists_form_lower_bound hS).choose
  C := (exists_form_lower_bound hS).choose_spec.choose
  symm := fun u v => energyForm_symm 0 _ _
  J_symm := fun u v => inner_currentOp hS u.2 v.2
  C_nonneg := (exists_form_lower_bound hS).choose_spec.choose_spec.2.1
  lower := fun u => ((exists_form_lower_bound hS).choose_spec.choose_spec.2.2 _ u.2).1
  J_bound := fun u => ((exists_form_lower_bound hS).choose_spec.choose_spec.2.2 _ u.2).2

/-- An eigenbasis of the continuum system as an eigenbasis of the family of forms. -/
noncomputable def FormEigenBasis.toBasis (hS : S.IsAdmissible) {θ : ℝ} {κ : Type}
    (e : S.FormEigenBasis θ κ) : (twistForm hS).Basis θ κ where
  E := e.energy
  vec := e.state
  mem := e.mem_domain
  eig := fun n v => by
    have h := e.eigen n _ v.2
    rw [energyForm_twist hS θ (e.mem_domain n) v.2] at h
    rw [TwistForm.form_apply, show θ ^ 2 / 2 * (twistForm hS).k =
      θ ^ 2 * (Fintype.card ι / (2 * S.m)) by
        change θ ^ 2 / 2 * (Fintype.card ι / S.m) = _
        ring]
    exact h

variable {κ : Type}

theorem term_toBasis (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) (p : κ → ℝ) :
    (e.toBasis hS).term p = e.regularTerm p := rfl

/-- Multiplication by a phase as an operator on the form domain. -/
noncomputable def phaseOp (hS : S.IsAdmissible) {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) :
    (twistForm hS).Q →ₗ[ℂ] (twistForm hS).Q where
  toFun := fun u => ⟨⟨multiply Φ (u : sector ι d S.ε), (multiply_mem_domain hΦ u.2).2⟩,
    multiply_mem_domain hΦ u.2⟩
  map_add' := fun u v => Subtype.ext (Subtype.ext (multiply_add hΦ _ _))
  map_smul' := fun a u => Subtype.ext (Subtype.ext (multiply_smul hΦ a _))

/-- The mixtures of thermal equilibrium: higher levels are not more probable than lower ones, the
mean energy is finite, and the spectral weight of the current converges. -/
structure IsThermal (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) (p : κ → ℝ) : Prop where
  mixture : IsMixture p
  passive : ∀ n k, e.energy n ≤ e.energy k → p k ≤ p n
  mean_energy : Summable fun n => p n * (e.energy n + (twistForm hS).c)
  regular : Summable (e.regularTerm p)

theorem prob_passive (e : S.FormEigenBasis 0 κ) {β : ℝ} (hβ : 0 < β) {n k : κ}
    (h : e.energy n ≤ e.energy k) : e.prob β k ≤ e.prob β n := by
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_)
    (tsum_nonneg fun _ => (Real.exp_pos _).le)
  nlinarith

theorem isThermal_prob (hS : S.IsAdmissible) [Nonempty κ] (e : S.FormEigenBasis 0 κ) {β : ℝ}
    (hβ : 0 < β) : IsThermal hS e (e.prob β) := by
  have hmix := isMixture_prob hS e hβ
  have hpass : ∀ n k, e.energy n ≤ e.energy k → e.prob β k ≤ e.prob β n := fun n k h =>
    prob_passive e hβ h
  have hEc := (e.toBasis hS).E_add_nonneg
  have hE : Summable fun n => e.prob β n * (e.energy n + (twistForm hS).c) := by
    have h1 := ((summable_partition hS e (half_pos hβ)).mul_left
      (2 / β * Real.exp (β / 2 * (twistForm hS).c))).div_const (e.partition β)
    have hZ : 0 ≤ e.partition β := tsum_nonneg fun _ => (Real.exp_pos _).le
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hmix.nonneg n) (hEc n)) (fun n => ?_) h1
    have hx : e.energy n + (twistForm hS).c ≤
        2 / β * Real.exp (β / 2 * (e.energy n + (twistForm hS).c)) := by
      have h2 := Real.add_one_le_exp (β / 2 * (e.energy n + (twistForm hS).c))
      rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
      nlinarith
    rw [FormEigenBasis.prob, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hZ
    refine (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, mul_assoc (2 / β), ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  refine ⟨hmix, hpass, hE, ?_⟩
  rw [← term_toBasis hS]
  refine (e.toBasis hS).summable_term hmix.nonneg hpass hE hβ.le fun n k h => ?_
  have h' : e.energy n < e.energy k := h
  change (e.prob β n - e.prob β k) / (e.energy k - e.energy n) ≤ β * e.prob β n
  rw [div_le_iff₀ (sub_pos.2 h')]
  have h2 : e.prob β k = e.prob β n * Real.exp (-β * (e.energy k - e.energy n)) := by
    rw [FormEigenBasis.prob, FormEigenBasis.prob, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    ring
  have h3 := Real.add_one_le_exp (-β * (e.energy k - e.energy n))
  have h4 := mul_le_mul_of_nonneg_left h3 (hmix.nonneg n)
  rw [h2]
  linarith

theorem isThermal_groundProb (hS : S.IsAdmissible) [Nonempty κ] (e : S.FormEigenBasis 0 κ) :
    IsThermal hS e e.groundProb := by
  have hmix := isMixture_groundProb hS e
  obtain ⟨n₀, δ, hδ, hmin, hgap⟩ := exists_gap hS e
  have hiff : ∀ k, (∀ l, e.energy k ≤ e.energy l) ↔ e.energy k = e.energy n₀ := fun k =>
    ⟨fun h => le_antisymm (h n₀) (hmin k), fun h l => h ▸ hmin l⟩
  have hpass : ∀ n k, e.energy n ≤ e.energy k → e.groundProb k ≤ e.groundProb n := by
    intro n k h
    by_cases hk : ∀ l, e.energy k ≤ e.energy l
    · have hn : ∀ l, e.energy n ≤ e.energy l := fun l => h.trans (hk l)
      rw [FormEigenBasis.groundProb, FormEigenBasis.groundProb, ite_eq_left hk, ite_eq_left hn]
    · rw [show e.groundProb k = 0 from ite_eq_right hk]
      exact hmix.nonneg n
  have hE : Summable fun n => e.groundProb n * (e.energy n + (twistForm hS).c) := by
    refine (hmix.hasSum.summable.mul_right (e.energy n₀ + (twistForm hS).c)).congr fun n => ?_
    by_cases hn : ∀ l, e.energy n ≤ e.energy l
    · rw [(hiff n).1 hn]
    · rw [show e.groundProb n = 0 from ite_eq_right hn, zero_mul, zero_mul]
  refine ⟨hmix, hpass, hE, ?_⟩
  rw [← term_toBasis hS]
  refine (e.toBasis hS).summable_term hmix.nonneg hpass hE (inv_pos.2 hδ).le fun n k h => ?_
  have h' : e.energy n < e.energy k := h
  change (e.groundProb n - e.groundProb k) / (e.energy k - e.energy n) ≤ δ⁻¹ * e.groundProb n
  have hpos : 0 < e.energy k - e.energy n := sub_pos.2 h'
  by_cases hn : ∀ l, e.energy n ≤ e.energy l
  · have h2 := hgap k (by rw [← (hiff n).1 hn]; exact h'.ne')
    rw [← (hiff n).1 hn] at h2
    have h3 : 0 ≤ e.groundProb n := hmix.nonneg n
    have h4 : 0 ≤ e.groundProb k := hmix.nonneg k
    calc (e.groundProb n - e.groundProb k) / (e.energy k - e.energy n)
        ≤ e.groundProb n / (e.energy k - e.energy n) := by gcongr; linarith
      _ ≤ e.groundProb n / δ := by gcongr
      _ = δ⁻¹ * e.groundProb n := by rw [div_eq_inv_mul]
  · have h3 : e.groundProb n = 0 := ite_eq_right hn
    have h4 : 0 ≤ e.groundProb k := hmix.nonneg k
    rw [h3, mul_zero, zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 h4) hpos.le

/-- **The spectral weight and the correlators of a phase.** For every real `t`, the spectral weight
of the current per volume is at least `2 t b(Φ) - t² M(Φ, Φ)`. -/
theorem le_regular (hS : S.IsAdmissible) {e : S.FormEigenBasis 0 κ} {p : κ → ℝ}
    (hp : IsThermal hS e p) {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (t : ℝ) :
    2 * t * S.linPhase e p Φ - t ^ 2 * S.formPhase e p Φ Φ ≤
      S.volume⁻¹ * ∑' q, e.regularTerm p q := by
  have hsymm : ∀ u v : (twistForm hS).Q, ⟪(phaseOp hS hΦ u : sector ι d S.ε),
      (v : sector ι d S.ε)⟫_ℂ =
      ⟪(u : sector ι d S.ε), (phaseOp hS hΦ v : sector ι d S.ε)⟫_ℂ := fun u v =>
    inner_multiply hΦ _ _
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ u : WaveFn ι d, ‖multiply Φ u‖ ^ 2 ≤ R * ‖u‖ ^ 2 := by
    refine ⟨‖(⟨Φ, hΦ.continuous⟩ : C(Positions ι d, ℝ))‖ ^ 2, fun u => ?_⟩
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_multiply_le ⟨Φ, hΦ.continuous⟩ u) 2
  have hform : ∀ n, (e.toBasis hS).formTerm (phaseOp hS hΦ) n =
      (S.energyForm 0 (multiply Φ (e.state n)) (multiply Φ (e.state n)) +
        S.energyForm 0 (multiply Φ (e.state n)) (multiply Φ (e.state n)) -
        S.energyForm 0 (multiply Φ (multiply Φ (e.state n))) (e.state n) -
        S.energyForm 0 (e.state n) (multiply Φ (multiply Φ (e.state n)))).re := by
    intro n
    have h1 := e.eigen n _ (multiply_mem_domain hΦ (multiply_mem_domain hΦ (e.mem_domain n)))
    have h2 : ⟪(e.state n : WaveFn ι d), multiply Φ (multiply Φ (e.state n))⟫_ℂ =
        ((‖multiply Φ (e.state n : WaveFn ι d)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_multiply hΦ, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [h2, ← Complex.ofReal_mul] at h1
    rw [← energyForm_symm 0 (e.state n : WaveFn ι d) (multiply Φ (multiply Φ (e.state n))), h1,
      Complex.conj_ofReal, Complex.sub_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    change 2 * ((S.energyForm 0 (multiply Φ (e.state n)) (multiply Φ (e.state n))).re -
      e.energy n * ‖multiply Φ (e.state n : WaveFn ι d)‖ ^ 2) = _
    ring
  have hG : Summable fun n => p n * (e.toBasis hS).formTerm (phaseOp hS hΦ) n := by
    have hc : Continuous fun r => ∑ q, S.gradPhase Φ q r ^ 2 :=
      continuous_finsetSum _ fun q _ => (continuous_gradPhase S hΦ q).pow 2
    obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    refine Summable.of_norm_bounded (hp.mixture.hasSum.summable.mul_right (S.m⁻¹ * K)) fun n => ?_
    have h1 := congrArg Complex.re (commutator_energy hΦ hS (e.mem_domain n))
    rw [two_mul] at h1
    rw [hform, h1, Complex.ofReal_re, norm_mul, Real.norm_of_nonneg (hp.mixture.nonneg n), norm_mul,
      Real.norm_of_nonneg (inv_pos.2 hS.m_pos).le]
    have h2 : ‖∫ r, (∑ q, S.gradPhase Φ q r ^ 2) * ‖(e.state n : WaveFn ι d) r‖ ^ 2‖ ≤ K := by
      have h3 := norm_integral_le_of_norm_le
        ((integrable_norm_sq (e.state n : WaveFn ι d)).const_mul K)
        (.of_forall fun r => show ‖(∑ q, S.gradPhase Φ q r ^ 2) *
          ‖(e.state n : WaveFn ι d) r‖ ^ 2‖ ≤ K * ‖(e.state n : WaveFn ι d) r‖ ^ 2 by
            rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖(e.state n : WaveFn ι d) r‖)]
            exact mul_le_mul_of_nonneg_right (hK r (Set.mem_univ r)) (sq_nonneg _))
      rwa [integral_const_mul, integral_norm_sq, norm_state, one_pow, mul_one] at h3
    have := inv_pos.2 hS.m_pos
    gcongr
    exact hp.mixture.nonneg n
  have h := (e.toBasis hS).le_spectral_weight hp.mixture.nonneg hp.passive (phaseOp hS hΦ) hsymm
    (fun u => hR _) hp.mixture.hasSum.summable hp.mean_energy hp.regular hG t
  have hV := inv_pos.2 (volume_pos hS)
  have h1 : S.linPhase e p Φ = S.volume⁻¹ *
      ∑' n, p n * (e.toBasis hS).linTerm (phaseOp hS hΦ) n := rfl
  have h2 : S.formPhase e p Φ Φ = S.volume⁻¹ *
      ∑' n, p n * (e.toBasis hS).formTerm (phaseOp hS hΦ) n := by
    rw [formPhase]
    simp only [hform]
  rw [h1, h2]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hV.le)
  ring

end Continuum

end MazurDual
