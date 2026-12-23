/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.ContinuumBridge
public import MazurDual.ContinuumSymmetry
public import MazurDual.Theorem4Items

/-!
# Theorem 4: the phase bound for particles in the continuum
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace MazurDual

namespace Continuum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {S : Continuum ι d}

theorem FormEigenBasis.IsEquilibrium.isThermal (hS : S.IsAdmissible) {κ : Type}
    {e : S.FormEigenBasis 0 κ} {p : κ → ℝ} (hp : e.IsEquilibrium p) : IsThermal hS e p := by
  haveI := nonempty_index e
  rcases hp with ⟨β, hβ, rfl⟩ | rfl
  · exact isThermal_prob hS e hβ
  · exact isThermal_groundProb hS e

/-- The partition function does not depend on the eigenbasis. -/
theorem partition_le (hS : S.IsAdmissible) {θ : ℝ} {κ κ' : Type} (e : S.FormEigenBasis θ κ)
    (e' : S.FormEigenBasis θ κ') {β : ℝ} (hβ : 0 < β) : e'.partition β ≤ e.partition β := by
  obtain ⟨c', hc'⟩ := (twistForm hS).exists_form_lower θ
  have hs' := summable_partition hS e' hβ
  refine hs'.tsum_le_of_sum_le fun s => ?_
  refine FormCore.peierls e.state hβ (summable_partition hS e hβ) e'.state.orthonormal
    (a := e'.energy) (fun i => ?_) s
  have h := FormCore.expansion_le ((twistForm hS).form θ) ((twistForm hS).form_symm θ) hc'
    (e.toBasis hS).vec (e.toBasis hS).mem (e.toBasis hS).eig ⟨e'.state i, e'.mem_domain i⟩
  have h1 : ((twistForm hS).form θ ⟨e'.state i, e'.mem_domain i⟩
      ⟨e'.state i, e'.mem_domain i⟩).re = e'.energy i := by
    have h2 := (e'.toBasis hS).eig i ⟨e'.state i, e'.mem_domain i⟩
    have h3 : ⟪e'.state i, e'.state i⟫_ℂ = 1 :=
      inner_self_eq_one_of_norm_eq_one (e'.state.orthonormal.1 i)
    have h4 : (twistForm hS).form θ ⟨e'.state i, e'.mem_domain i⟩
        ⟨e'.state i, e'.mem_domain i⟩ = e'.energy i * ⟪e'.state i, e'.state i⟫_ℂ := h2
    rw [h4, h3, mul_one, Complex.ofReal_re]
  rw [h1] at h
  exact h

/-- **Theorem 4, spectrum and trace.** The relative form bound of the potential with `a < 1` gives a
complete orthonormal system of eigenvectors for every twist. The partition function is a convergent
sum at every positive temperature, it is positive, and it is the same for all eigenbases. -/
theorem theorem_4_spectrum (hS : S.IsAdmissible) (θ : ℝ) :
    (∃ κ : Type, Nonempty (S.FormEigenBasis θ κ)) ∧
    ∀ (κ : Type) (e : S.FormEigenBasis θ κ) (β : ℝ), 0 < β →
      (Summable fun n => Real.exp (-β * e.energy n)) ∧ 0 < e.partition β ∧
      ∀ (κ' : Type) (e' : S.FormEigenBasis θ κ'), e'.partition β = e.partition β := by
  refine ⟨exists_formEigenBasis hS θ, fun κ e β hβ => ⟨summable_partition hS e hβ, ?_,
    fun κ' e' => le_antisymm (partition_le hS e e' hβ) (partition_le hS e' e hβ)⟩⟩
  obtain ⟨n⟩ := nonempty_index e
  exact (summable_partition hS e hβ).tsum_pos (fun _ => (Real.exp_pos _).le) n (Real.exp_pos _)

/-- **Theorem 4, the correlators of a phase.** A phase commutes with the potential, and at every
temperature `T ≥ 0` its correlators are `b(Φ) = -(1 / (m V)) ⟨∑ ∂_{j,x} Φ⟩` and
`M(Φ, Φ) = (1 / (m V)) ⟨∑ |∇_j Φ|²⟩`. -/
theorem theorem_4_correlators (hS : S.IsAdmissible) {κ : Type} (e : S.FormEigenBasis 0 κ)
    {p : κ → ℝ} (hp : e.IsEquilibrium p) {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) :
    (∀ u ∈ S.domain, ∀ v ∈ S.domain, S.potential (multiply Φ u) v = S.potential u (multiply Φ v)) ∧
    S.linPhase e p Φ =
      -(S.m * S.volume)⁻¹ * e.mean p (fun r => ∑ j : ι, S.gradPhase Φ (j, S.x) r) ∧
    S.formPhase e p Φ Φ =
      (S.m * S.volume)⁻¹ * e.mean p (fun r => ∑ q, S.gradPhase Φ q r ^ 2) := by
  have hmix := (hp.isThermal hS).mixture
  refine ⟨fun u _ v _ => potential_multiply hΦ u v, ?_, ?_⟩
  · rw [linPhase_eq hS e hmix hΦ, mean_eq_integral e hmix
      (continuous_finsetSum _ fun j _ => continuous_gradPhase S hΦ (j, S.x))]
  · have hc : Continuous fun r => ∑ q, S.gradPhase Φ q r ^ 2 :=
      continuous_finsetSum _ fun q _ => (continuous_gradPhase S hΦ q).pow 2
    rw [formPhase_eq hS e hmix hΦ hΦ, mean_eq_integral e hmix hc]
    simp only [pow_two]

/-- The Drude weight is at most the phase bound, in every mixture of thermal equilibrium. -/
theorem drude_le_phaseBound [Nonempty ι] (hS : S.IsAdmissible) {κ : Type}
    {e : S.FormEigenBasis 0 κ} {p : κ → ℝ} (hp : IsThermal hS e p) {Φ : Positions ι d → ℝ}
    (hΦ : IsPhase Φ) : S.fraction * e.drude p ≤ S.phaseBound e p Φ := by
  rw [phaseBound_eq hS e hp.mixture hΦ, FormEigenBasis.drude]
  refine mul_le_mul_of_nonneg_left ?_ (fraction_pos hS).le
  have h := le_regular hS hp hΦ 1
  rw [mul_sub]
  linarith

/-- For small twists the second difference quotient of the free energy is at most the Drude weight,
up to any positive error. -/
theorem eventually_quotient_le (hS : S.IsAdmissible) {κ : ℝ → Type}
    (e : ∀ θ, S.FormEigenBasis θ (κ θ)) {β : ℝ} (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ in 𝓝[≠] (0 : ℝ), S.volume⁻¹ * (((e θ).freeEnergy β + (e (-θ)).freeEnergy β -
      2 * (e 0).freeEnergy β) / θ ^ 2) ≤ (e 0).drude ((e 0).prob β) + ε := by
  classical
  haveI := nonempty_index (e 0)
  have hth := isThermal_prob hS (e 0) hβ
  have hV := volume_pos hS
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ, 0 < δ ∧ S.volume⁻¹ * (2 * δ) = ε :=
    ⟨S.volume * ε / 2, by positivity, by field_simp⟩
  obtain ⟨t, ht⟩ := ((tendsto_order.1 hth.regular.hasSum).1
    (∑' q, (e 0).regularTerm ((e 0).prob β) q - δ) (sub_lt_self _ hδ)).exists
  let s : Finset (κ 0) := t.image Prod.fst ∪ t.image Prod.snd
  have hts : t ⊆ s ×ˢ s := fun x hx => Finset.mem_product.2
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)⟩
  have hle : ∑' q, (e 0).regularTerm ((e 0).prob β) q - δ ≤
      ∑ n ∈ s, ∑ k ∈ s, (e 0).regularTerm ((e 0).prob β) (n, k) := by
    rw [← Finset.sum_product']
    exact ht.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hts fun x _ _ =>
      ((e 0).toBasis hS).term_nonneg hth.passive x)
  have hJ : Summable fun n => (e 0).prob β n * (((e 0).toBasis hS).cur n n).re := by
    refine Summable.of_norm_bounded ((hth.mixture.hasSum.summable.add
      (hth.mean_energy.mul_left (twistForm hS).C))) fun n => ?_
    rw [norm_mul, Real.norm_of_nonneg (hth.mixture.nonneg n), Real.norm_eq_abs]
    have h1 : |(((e 0).toBasis hS).cur n n).re| ≤
        ‖(twistForm hS).J ⟨((e 0).toBasis hS).vec n, ((e 0).toBasis hS).mem n⟩‖ := by
      have h0 := norm_inner_le_norm (𝕜 := ℂ) (((e 0).toBasis hS).vec n)
        ((twistForm hS).J ⟨((e 0).toBasis hS).vec n, ((e 0).toBasis hS).mem n⟩)
      rw [((e 0).toBasis hS).vec.orthonormal.1 n, one_mul] at h0
      exact (Complex.abs_re_le_norm _).trans h0
    have h2 := ((e 0).toBasis hS).norm_J_le n
    have h3 : |(((e 0).toBasis hS).cur n n).re| ≤
        1 + (twistForm hS).C * ((e 0).energy n + (twistForm hS).c) := by
      have h4 : (twistForm hS).C * ((e 0).energy n + (twistForm hS).c) =
        (twistForm hS).C * (((e 0).toBasis hS).E n + (twistForm hS).c) := rfl
      rw [h4]
      nlinarith [sq_nonneg (‖(twistForm hS).J ⟨((e 0).toBasis hS).vec n,
        ((e 0).toBasis hS).mem n⟩‖ - 1)]
    refine (mul_le_mul_of_nonneg_left h3 (hth.mixture.nonneg n)).trans_eq ?_
    ring
  have hpos : 0 < ∑' n, Real.exp (-β * ((e 0).toBasis hS).E n) :=
    ((theorem_4_spectrum hS 0).2 _ (e 0) β hβ).2.1
  have h := TwistForm.curvature_bound (fun θ => (e θ).toBasis hS) hβ
    (fun θ => summable_partition hS (e θ) hβ) hpos (fr := fun θ => (e θ).freeEnergy β)
    (fun _ => rfl) (p := (e 0).prob β) (fun _ => rfl) hJ s hδ
  filter_upwards [h] with θ h1
  refine (mul_le_mul_of_nonneg_left h1 (inv_pos.2 hV).le).trans ?_
  have h2 : ∑ n ∈ s, ∑ k ∈ s, ((e 0).toBasis hS).term ((e 0).prob β) (n, k) =
      ∑ n ∈ s, ∑ k ∈ s, (e 0).regularTerm ((e 0).prob β) (n, k) := rfl
  rw [h2, FormEigenBasis.drude, ← hδε, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hV).le
  have h3 : (twistForm hS).k = Fintype.card ι / S.m := rfl
  rw [h3]
  linarith

/-- The upper curvature of the free energy is at most the Drude weight. -/
theorem upperStiffness_le (hS : S.IsAdmissible) {κ : ℝ → Type}
    (e : ∀ θ, S.FormEigenBasis θ (κ θ)) {β : ℝ} (hβ : 0 < β) :
    S.upperStiffness (fun θ => (e θ).freeEnergy β) ≤ ((e 0).drude ((e 0).prob β) : EReal) := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨r, hr, hrc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  have hr' := EReal.coe_lt_coe_iff.1 hr
  refine le_trans (limsup_le_of_le (by isBoundedDefault) ?_) hrc.le
  filter_upwards [eventually_quotient_le hS e hβ (sub_pos.2 hr')] with θ hθ
  rw [EReal.coe_le_coe_iff]
  linarith

/-- **Theorem 4, the phase bound.** `N ≥ 1` bosons or fermions move on a torus in a potential with a
relative form bound `a < 1`. At every positive temperature the spectral weight of the current
converges, and `f_s ≤ f_Drude ≤ N⁻¹ ⟨∑ |∇_j Φ + e_x|²⟩` for every smooth periodic symmetric phase
`Φ`. Here `f_s = (m V / N) D_s`, where `D_s` is the upper curvature of the free energy, and the
bound for `D_s = V⁻¹ F''(0)` follows whenever the free energy is twice differentiable at zero. -/
theorem theorem_4 [Nonempty ι] (hS : S.IsAdmissible) {κ : ℝ → Type}
    (e : ∀ θ, S.FormEigenBasis θ (κ θ)) {β : ℝ} (hβ : 0 < β) :
    Summable ((e 0).regularTerm ((e 0).prob β)) ∧
    (S.fraction : EReal) * S.upperStiffness (fun θ => (e θ).freeEnergy β) ≤
      ((S.fraction * (e 0).drude ((e 0).prob β) : ℝ) : EReal) ∧
    (∀ (F' : ℝ → ℝ) (F₂ : ℝ),
      (∀ᶠ θ in 𝓝 (0 : ℝ), HasDerivAt (fun θ => (e θ).freeEnergy β) (F' θ) θ) →
      HasDerivAt F' F₂ 0 →
      S.fraction * (S.volume⁻¹ * F₂) ≤ S.fraction * (e 0).drude ((e 0).prob β)) ∧
    ∀ Φ : Positions ι d → ℝ, IsPhase Φ →
      S.fraction * (e 0).drude ((e 0).prob β) ≤ S.phaseBound (e 0) ((e 0).prob β) Φ := by
  haveI := nonempty_index (e 0)
  have hth := isThermal_prob hS (e 0) hβ
  have hf := fraction_pos hS
  refine ⟨hth.regular, ?_, fun F' F₂ h1 h2 => ?_, fun Φ hΦ => drude_le_phaseBound hS hth hΦ⟩
  · rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (upperStiffness_le hS e hβ) (EReal.coe_nonneg.2 hf.le)
  · refine mul_le_mul_of_nonneg_left ?_ hf.le
    refine le_of_forall_pos_le_add fun ε hε => ?_
    exact le_of_tendsto ((tendsto_second_difference h1 h2).const_mul S.volume⁻¹)
      (eventually_quotient_le hS e hβ hε)

/-- **Theorem 4 at temperature zero.** The Drude weight and the phase bounds converge for `T → 0` to
their values in the equal mixture of all ground states. There the spectral weight converges, the
Drude weight is at most every phase bound, and it bounds the upper limit of the superfluid fraction
for `T → 0`. -/
theorem theorem_4_zero [Nonempty ι] (hS : S.IsAdmissible) {κ : ℝ → Type}
    (e : ∀ θ, S.FormEigenBasis θ (κ θ)) :
    Summable ((e 0).regularTerm (e 0).groundProb) ∧
    Tendsto (fun β => (e 0).drude ((e 0).prob β)) atTop (𝓝 ((e 0).drude (e 0).groundProb)) ∧
    limsup (fun β => (S.fraction : EReal) * S.upperStiffness fun θ => (e θ).freeEnergy β) atTop ≤
      ((S.fraction * (e 0).drude (e 0).groundProb : ℝ) : EReal) ∧
    ∀ Φ : Positions ι d → ℝ, IsPhase Φ →
      S.fraction * (e 0).drude (e 0).groundProb ≤ S.phaseBound (e 0) (e 0).groundProb Φ ∧
      Tendsto (fun β => S.phaseBound (e 0) ((e 0).prob β) Φ) atTop
        (𝓝 (S.phaseBound (e 0) (e 0).groundProb Φ)) := by
  haveI := nonempty_index (e 0)
  have hth := isThermal_groundProb hS (e 0)
  have hlim := tendsto_drude_groundProb hS (e 0)
  refine ⟨hth.regular, hlim, ?_, fun Φ hΦ => ⟨drude_le_phaseBound hS hth hΦ,
    (tendsto_mean_groundProb hS (e 0) (continuous_phaseDensity S hΦ)).const_mul _⟩⟩
  have h1 : Tendsto (fun β => ((S.fraction * (e 0).drude ((e 0).prob β) : ℝ) : EReal)) atTop
      (𝓝 ((S.fraction * (e 0).drude (e 0).groundProb : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp (hlim.const_mul _)
  rw [← h1.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  exact (theorem_4 hS e hβ).2.1

/-- **Theorem 4, item 1, the ceilings of Saslow and Leggett.** At every temperature `T ≥ 0` the
infimum of the phase bound over all one-body phases is Saslow's bound for the one-body density, and
`f_Drude ≤ f_Saslow ≤ f_Leggett`. -/
theorem theorem_4_ceilings [Nonempty ι] (hS : S.IsAdmissible) {κ : Type}
    (e : S.FormEigenBasis 0 κ) {p : κ → ℝ} (hp : e.IsEquilibrium p) :
    IsGLB {f | ∃ φ : UnitAddTorus (Fin d) → ℝ, IsOneBody φ ∧
      f = S.phaseBound e p (oneBodyPhase φ)} (S.saslow (ι := ι) (S.density e p)) ∧
    S.fraction * e.drude p ≤ S.saslow (ι := ι) (S.density e p) ∧
    S.saslow (ι := ι) (S.density e p) ≤ S.leggett (ι := ι) (S.density e p) := by
  have hth := hp.isThermal hS
  have h := theorem_4_one_body hS e hth.mixture
  refine ⟨h.1, h.1.2 ?_, h.2⟩
  rintro f ⟨φ, hφ, rfl⟩
  exact drude_le_phaseBound hS hth (phaseBound_oneBodyPhase hS e hth.mixture hφ).1

/-- The square of `b` is at most the spectral weight times `M`. -/
theorem linPhase_sq_le (hS : S.IsAdmissible) {κ : Type} {e : S.FormEigenBasis 0 κ} {p : κ → ℝ}
    (hp : IsThermal hS e p) {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) :
    S.linPhase e p Φ ^ 2 ≤ (S.volume⁻¹ * ∑' q, e.regularTerm p q) * S.formPhase e p Φ Φ := by
  have hmV : 0 < S.m * S.volume := mul_pos hS.m_pos (volume_pos hS)
  have hM : 0 ≤ S.formPhase e p Φ Φ := by
    rw [formPhase_eq hS e hp.mixture hΦ hΦ]
    exact mul_nonneg (inv_pos.2 hmV).le
      (integral_nonneg fun r => Finset.sum_nonneg fun q _ => mul_self_nonneg _)
  have h := le_regular hS hp hΦ
  generalize S.linPhase e p Φ = b at *
  generalize S.formPhase e p Φ Φ = M at *
  generalize S.volume⁻¹ * ∑' q, e.regularTerm p q = χ at *
  rcases hM.eq_or_lt with h0 | h0
  · rw [← h0] at h ⊢
    have hb : b = 0 := by
      by_contra hb
      have h1 := h ((|χ| + 1) / (2 * b))
      have h2 : 2 * ((|χ| + 1) / (2 * b)) * b = |χ| + 1 := by field_simp
      rw [h2] at h1
      linarith [le_abs_self χ]
    rw [hb]
    simp
  · have h1 := h (b / M)
    have h2 : 2 * (b / M) * b - (b / M) ^ 2 * M = b ^ 2 / M := by
      field_simp
      ring
    rwa [h2, div_le_iff₀ h0] at h1

/-- **Theorem 4, item 2, the gain by a two-body phase.** Let `𝒱` be a finite-dimensional space of
phases, for example of one-body phases, and `Φ₂` a further phase. There are an optimal phase `Φ₁` in
`𝒱` and a projection `P` of `Φ₂` on `𝒱` that is orthogonal with respect to `M`. With
`s = M(Φ₂ - P, Φ₂ - P)` and `r = b(Φ₂) - M(Φ₂, Φ₁)`, the least phase bound over the sum of `𝒱` and
the multiples of `Φ₂` is smaller than the least one over `𝒱` by `(m V / N) r² / s`, where
`0² / 0 = 0`. The gain is strict exactly if `r ≠ 0`, and then `s > 0`. -/
theorem theorem_4_two_body_gain [Nonempty ι] (hS : S.IsAdmissible) {κ : Type}
    (e : S.FormEigenBasis 0 κ) {p : κ → ℝ} (hp : e.IsEquilibrium p)
    (𝒱 : Submodule ℝ (Positions ι d → ℝ)) [FiniteDimensional ℝ 𝒱] (h𝒱 : ∀ Φ ∈ 𝒱, IsPhase Φ)
    {Φ₂ : Positions ι d → ℝ} (hΦ₂ : IsPhase Φ₂) :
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
        S.linPhase e p Φ₂ - S.formPhase e p Φ₂ Φ₁ ≠ 0) :=
  theorem_4_gain hS e (hp.isThermal hS).mixture 𝒱 h𝒱 hΦ₂
    fun _ hΦ => linPhase_sq_le hS (hp.isThermal hS) hΦ

/-- **Theorem 4, item 2, broken translation invariance.** If the potential does not change when all
particles move together in the direction `x`, then `b(Φ) = 0` for every phase, and no phase bound is
below one, the value for the phase zero. -/
theorem theorem_4_translation [Nonempty ι] (hS : S.IsAdmissible) (hinv : S.IsTranslationInvariant)
    {κ : Type} (e : S.FormEigenBasis 0 κ) {p : κ → ℝ} (hp : e.IsEquilibrium p)
    {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) :
    S.linPhase e p Φ = 0 ∧ 1 ≤ S.phaseBound e p Φ := by
  have hzero : S.linPhase e p Φ = 0 := by
    have h := linPhase_sq_le hS (hp.isThermal hS) hΦ
    have h1 : ∀ q, e.regularTerm p q = 0 := by
      intro q
      rw [FormEigenBasis.regularTerm]
      split_ifs with h2
      · rfl
      · rw [currentElem_eq_zero hS hinv e h2]
        simp
    simp only [h1, tsum_zero, mul_zero, zero_mul] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))
  have hth := hp.isThermal hS
  have hM : 0 ≤ S.formPhase e p Φ Φ := by
    rw [(theorem_4_correlators hS e hp hΦ).2.2]
    refine mul_nonneg (inv_nonneg.2 (mul_pos hS.m_pos (volume_pos hS)).le)
      (tsum_nonneg fun n => mul_nonneg (hth.mixture.nonneg n) (integral_nonneg fun r => ?_))
    exact mul_nonneg (Finset.sum_nonneg fun q _ => sq_nonneg _) (sq_nonneg _)
  have hf : S.fraction * (S.volume⁻¹ * (Fintype.card ι / S.m)) = 1 := by
    have hm := hS.m_pos.ne'
    have hV := (volume_pos hS).ne'
    have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [Continuum.fraction]
    field_simp
  have hf0 : 0 ≤ S.fraction :=
    div_nonneg (mul_nonneg hS.m_pos.le (volume_pos hS).le) (Nat.cast_nonneg _)
  rw [phaseBound_eq hS e hth.mixture hΦ, hzero, mul_zero, sub_zero, mul_add, hf]
  exact ⟨rfl, le_add_of_nonneg_right (mul_nonneg hf0 hM)⟩

end Continuum

end MazurDual
