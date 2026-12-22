/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.ContinuumDefs

/-!
# Translations and multiplication operators on the torus

Translations and exchanges of particles act on square-integrable wave functions, and so does the
multiplication by a continuous function. The difference quotients of a smooth phase converge
uniformly, and this gives the product rule for derivatives in the mean square.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace MazurDual

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-! ## Translations and exchanges -/

theorem coeFn_translate (p : ι × Fin d) (s : ℝ) (u : WaveFn ι d) :
    ∀ᵐ r : Positions ι d, translate p s u r = u (move p s r) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_move p s)

omit [DecidableEq ι] in
theorem coeFn_exchange (σ : Equiv.Perm ι) (u : WaveFn ι d) :
    ∀ᵐ r : Positions ι d, exchange σ u r = u fun p => r (σ p.1, p.2) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_exchange σ)

omit [Fintype ι] in
theorem move_move (p : ι × Fin d) (s t : ℝ) (r : Positions ι d) :
    move p s (move p t r) = move p (s + t) r := by
  ext q
  by_cases h : q = p
  · subst h
    simp only [move, Pi.add_apply, Pi.single_eq_same, AddCircle.coe_add]
    abel
  · simp [move, h]

omit [Fintype ι] in
theorem move_zero (p : ι × Fin d) (r : Positions ι d) : move p 0 r = r := by
  simp [move]

omit [Fintype ι] in
theorem continuous_move (p : ι × Fin d) :
    Continuous fun q : ℝ × Positions ι d => move p q.1 q.2 := by
  unfold move
  refine continuous_snd.add ?_
  exact (continuous_single p).comp ((AddCircle.continuous_mk' 1).comp continuous_fst)

theorem translate_translate (p : ι × Fin d) (s t : ℝ) (u : WaveFn ι d) :
    translate p s (translate p t u) = translate p (s + t) u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translate p s (translate p t u), coeFn_translate p (s + t) u,
    (measurePreserving_move p s).quasiMeasurePreserving.ae (coeFn_translate p t u)]
    with r h1 h2 h3
  rw [h1, h2, h3, move_move, add_comm]

theorem translate_zero (p : ι × Fin d) (u : WaveFn ι d) : translate p 0 u = u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translate p 0 u] with r h
  rw [h, move_zero]

theorem inner_translate (p : ι × Fin d) (s : ℝ) (u v : WaveFn ι d) :
    ⟪translate p s u, v⟫_ℂ = ⟪u, translate p (-s) v⟫_ℂ := by
  have h : translate p s (translate p (-s) v) = v := by
    rw [translate_translate, add_neg_cancel, translate_zero]
  conv_lhs => rw [← h]
  exact (translate p s).inner_map_map _ _

/-- An exchange of the particles permutes the directions of the translations. -/
theorem exchange_translate (σ : Equiv.Perm ι) (j : ι) (a : Fin d) (s : ℝ) (u : WaveFn ι d) :
    exchange σ (translate (j, a) s u) = translate (σ j, a) s (exchange σ u) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_exchange σ (translate (j, a) s u),
    (measurePreserving_exchange σ).quasiMeasurePreserving.ae (coeFn_translate (j, a) s u),
    coeFn_translate (σ j, a) s (exchange σ u),
    (measurePreserving_move (σ j, a) s).quasiMeasurePreserving.ae (coeFn_exchange σ u)]
    with r h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  congr 1
  ext q
  simp only [move, Pi.add_apply, Pi.single_apply, Prod.ext_iff, σ.injective.eq_iff]

theorem HasPartial.exchange {j : ι} {a : Fin d} {u v : WaveFn ι d} (h : HasPartial (j, a) u v)
    (σ : Equiv.Perm ι) :
    HasPartial (σ j, a) (MazurDual.exchange σ u) (MazurDual.exchange σ v) := by
  refine (((MazurDual.exchange σ).continuous.tendsto v).comp h).congr fun s => ?_
  rw [Function.comp_apply, map_smul, map_sub, exchange_translate]

theorem HasPartial.add {p : ι × Fin d} {u u' v v' : WaveFn ι d} (h : HasPartial p u v)
    (h' : HasPartial p u' v') : HasPartial p (u + u') (v + v') := by
  refine (Tendsto.add h h').congr fun s => ?_
  rw [map_add, ← smul_add]
  congr 1
  abel

theorem HasPartial.smul {p : ι × Fin d} {u v : WaveFn ι d} (h : HasPartial p u v) (c : ℂ) :
    HasPartial p (c • u) (c • v) := by
  refine (Tendsto.const_smul h c).congr fun s => ?_
  rw [map_smul, ← smul_sub, smul_comm]

/-- Integration by parts. -/
theorem HasPartial.inner_left {p : ι × Fin d} {u u' v v' : WaveFn ι d} (h : HasPartial p u u')
    (h' : HasPartial p v v') : ⟪u', v⟫_ℂ = -⟪u, v'⟫_ℂ := by
  have h1 : Tendsto (fun s : ℝ => ⟪(s : ℂ)⁻¹ • (translate p s u - u), v⟫_ℂ) (𝓝[≠] 0)
      (𝓝 ⟪u', v⟫_ℂ) := Tendsto.inner h tendsto_const_nhds
  have hneg : Tendsto (fun s : ℝ => -s) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_neg (G := ℝ)).tendsto 0
      rw [neg_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact neg_ne_zero.2 hs
  have h2 : Tendsto (fun s : ℝ => -⟪u, ((-s : ℝ) : ℂ)⁻¹ • (translate p (-s) v - v)⟫_ℂ) (𝓝[≠] 0)
      (𝓝 (-⟪u, v'⟫_ℂ)) := (Tendsto.inner tendsto_const_nhds (Tendsto.comp h' hneg)).neg
  refine tendsto_nhds_unique (h1.congr fun s => ?_) h2
  rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_translate, map_inv₀,
    Complex.conj_ofReal, Complex.ofReal_neg, inv_neg]
  ring

/-! ## Multiplication by a continuous function -/

namespace Continuum

section Multiply

variable {g h : Positions ι d → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem exists_abs_le (hg : Continuous g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |g r| ≤ C :=
  ⟨‖(⟨g, hg⟩ : C(Positions ι d, ℝ))‖, norm_nonneg _,
    fun r => (⟨g, hg⟩ : C(Positions ι d, ℝ)).norm_coe_le_norm r⟩

omit [DecidableEq ι] in
theorem memLp_multiply (hg : Continuous g) (u : WaveFn ι d) :
    MemLp (fun r => (g r : ℂ) * u r) 2 (MeasureTheory.volume : Measure (Positions ι d)) := by
  obtain ⟨C, -, hC⟩ := exists_abs_le hg
  refine (Lp.memLp u).of_le_mul (c := C) ?_ (ae_of_all _ fun r => ?_)
  · exact (Complex.continuous_ofReal.comp hg).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC r) (norm_nonneg _)

omit [DecidableEq ι] in
theorem coeFn_multiply_of_continuous (hg : Continuous g) (u : WaveFn ι d) :
    ∀ᵐ r, multiply g u r = (g r : ℂ) * u r := by
  rw [multiply, dite_eq_left (memLp_multiply hg u)]
  exact MemLp.coeFn_toLp _

omit [DecidableEq ι] in
theorem multiply_add_right (hg : Continuous g) (u v : WaveFn ι d) :
    multiply g (u + v) = multiply g u + multiply g v := by
  refine Lp.ext ?_
  filter_upwards [coeFn_multiply_of_continuous hg (u + v), coeFn_multiply_of_continuous hg u,
    coeFn_multiply_of_continuous hg v, Lp.coeFn_add u v,
    Lp.coeFn_add (multiply g u) (multiply g v)] with r h1 h2 h3 h4 h5
  rw [h1, h5, h4, Pi.add_apply, Pi.add_apply, h2, h3, mul_add]

omit [DecidableEq ι] in
theorem multiply_smul_right (hg : Continuous g) (c : ℂ) (u : WaveFn ι d) :
    multiply g (c • u) = c • multiply g u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_multiply_of_continuous hg (c • u), coeFn_multiply_of_continuous hg u,
    Lp.coeFn_smul c u, Lp.coeFn_smul c (multiply g u)] with r h1 h2 h3 h4
  rw [h1, h4, h3, Pi.smul_apply, Pi.smul_apply, h2, smul_eq_mul, smul_eq_mul]
  ring

omit [DecidableEq ι] in
theorem multiply_sub_right (hg : Continuous g) (u v : WaveFn ι d) :
    multiply g (u - v) = multiply g u - multiply g v := by
  rw [sub_eq_add_neg, multiply_add_right hg, ← neg_one_smul ℂ v, multiply_smul_right hg,
    neg_one_smul, ← sub_eq_add_neg]

omit [DecidableEq ι] in
theorem multiply_sub_left (hg : Continuous g) (hh : Continuous h) (u : WaveFn ι d) :
    multiply (fun r => g r - h r) u = multiply g u - multiply h u := by
  refine Lp.ext ?_
  have hd : Continuous fun r => g r - h r := hg.sub hh
  filter_upwards [coeFn_multiply_of_continuous hd u, coeFn_multiply_of_continuous hg u,
    coeFn_multiply_of_continuous hh u, Lp.coeFn_sub (multiply g u) (multiply h u)]
    with r h1 h2 h3 h4
  rw [h1, h4, Pi.sub_apply, h2, h3, Complex.ofReal_sub, sub_mul]

omit [DecidableEq ι] in
theorem multiply_smul_left (hg : Continuous g) (c : ℝ) (u : WaveFn ι d) :
    multiply (fun r => c * g r) u = (c : ℂ) • multiply g u := by
  refine Lp.ext ?_
  have hd : Continuous fun r => c * g r := continuous_const.mul hg
  filter_upwards [coeFn_multiply_of_continuous hd u,
    coeFn_multiply_of_continuous hg u, Lp.coeFn_smul (c : ℂ) (multiply g u)] with r h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, Complex.ofReal_mul, smul_eq_mul, mul_assoc]

omit [DecidableEq ι] in
theorem multiply_comm (hg : Continuous g) (hh : Continuous h) (u : WaveFn ι d) :
    multiply g (multiply h u) = multiply h (multiply g u) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_multiply_of_continuous hg (multiply h u), coeFn_multiply_of_continuous hh u,
    coeFn_multiply_of_continuous hh (multiply g u), coeFn_multiply_of_continuous hg u]
    with r h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

omit [DecidableEq ι] in
theorem multiply_multiply (hg : Continuous g) (hh : Continuous h) (u : WaveFn ι d) :
    multiply g (multiply h u) = multiply (fun r => g r * h r) u := by
  have hd : Continuous fun r => g r * h r := hg.mul hh
  refine Lp.ext ?_
  filter_upwards [coeFn_multiply_of_continuous hg (multiply h u), coeFn_multiply_of_continuous hh u,
    coeFn_multiply_of_continuous hd u] with r h1 h2 h3
  rw [h1, h2, h3, Complex.ofReal_mul, mul_assoc]

omit [DecidableEq ι] in
theorem inner_multiply_of_continuous(hg : Continuous g) (u v : WaveFn ι d) :
    ⟪multiply g u, v⟫_ℂ = ⟪u, multiply g v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_multiply_of_continuous hg u, coeFn_multiply_of_continuous hg v] with r h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

omit [DecidableEq ι] in
theorem inner_multiply_self (hg : Continuous g) (u : WaveFn ι d) :
    ⟪u, multiply g u⟫_ℂ = ((∫ r, g r * ‖u r‖ ^ 2 : ℝ) : ℂ) := by
  rw [L2.inner_def]
  refine (integral_congr_ae ?_).trans (integral_ofReal (𝕜 := ℂ))
  filter_upwards [coeFn_multiply_of_continuous hg u] with r h1
  rw [h1, RCLike.inner_apply, mul_assoc, RCLike.mul_conj]
  push_cast
  rfl

omit [DecidableEq ι] in
theorem integrable_mul_norm_sq (hg : Continuous g) (u : WaveFn ι d) :
    Integrable fun r => g r * ‖u r‖ ^ 2 := by
  obtain ⟨C, -, hC⟩ := exists_abs_le hg
  exact (Lp.memLp u).integrable_norm_pow two_ne_zero |>.bdd_mul (c := C)
    hg.aestronglyMeasurable (ae_of_all _ hC)

omit [DecidableEq ι] in
theorem norm_multiply_le (g : C(Positions ι d, ℝ)) (u : WaveFn ι d) :
    ‖multiply g u‖ ≤ ‖g‖ * ‖u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_multiply_of_continuous g.continuous u] with r h1
  rw [h1, norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm r) (norm_nonneg _)

omit [DecidableEq ι] in
/-- The product of a uniformly convergent family of functions and a family of wave functions that
converges in the mean square. -/
theorem tendsto_multiply {α : Type*} {l : Filter α} {G : α → C(Positions ι d, ℝ)}
    {G₀ : C(Positions ι d, ℝ)} {w : α → WaveFn ι d} {w₀ : WaveFn ι d}
    (hG : Tendsto G l (𝓝 G₀)) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun s => multiply (G s) (w s)) l (𝓝 (multiply G₀ w₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hw ⊢
  have hG' := tendsto_iff_norm_sub_tendsto_zero.1 hG
  have h0 : Tendsto (fun s => ‖G s‖ * ‖w s - w₀‖ + ‖G s - G₀‖ * ‖w₀‖) l (𝓝 0) := by
    simpa using (hG.norm.mul hw).add (hG'.mul_const ‖w₀‖)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h0
  have h1 : multiply (G s) (w s) - multiply G₀ w₀ =
      multiply (G s) (w s - w₀) + multiply (G s - G₀ : C(Positions ι d, ℝ)) w₀ := by
    rw [multiply_sub_right (G s).continuous, ContinuousMap.coe_sub]
    change _ = _ + multiply (fun r => G s r - G₀ r) w₀
    rw [multiply_sub_left (G s).continuous G₀.continuous]
    abel
  rw [h1]
  exact (norm_add_le _ _).trans (add_le_add (norm_multiply_le _ _) (norm_multiply_le _ _))

theorem translate_multiply (hg : Continuous g) (p : ι × Fin d) (s : ℝ) (u : WaveFn ι d) :
    translate p s (multiply g u) = multiply (fun r => g (move p s r)) (translate p s u) := by
  have hm : Continuous fun r : Positions ι d => move p s r :=
    (continuous_move p).comp (Continuous.prodMk_right s)
  refine Lp.ext ?_
  filter_upwards [coeFn_translate p s (multiply g u), coeFn_translate p s u,
    (measurePreserving_move p s).quasiMeasurePreserving.ae (coeFn_multiply_of_continuous hg u),
    coeFn_multiply_of_continuous (hg.comp hm) (translate p s u)] with r h1 h2 h3 h4
  rw [h1, h3, ← h2]
  exact h4.symm

omit [DecidableEq ι] in
theorem exchange_multiply (hg : Continuous g) (σ : Equiv.Perm ι)
    (hσ : ∀ r : Positions ι d, g (fun p => r (σ p.1, p.2)) = g r) (u : WaveFn ι d) :
    exchange σ (multiply g u) = multiply g (exchange σ u) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_exchange σ (multiply g u), coeFn_exchange σ u,
    (measurePreserving_exchange σ).quasiMeasurePreserving.ae (coeFn_multiply_of_continuous hg u),
    coeFn_multiply_of_continuous hg (exchange σ u)] with r h1 h2 h3 h4
  rw [h1, h3, h4, h2, hσ]

end Multiply

/-! ## Smooth phases -/

section Phase

variable {Φ : Positions ι d → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem isOpenQuotientMap_coe :
    IsOpenQuotientMap fun (y : ι × Fin d → ℝ) (p : ι × Fin d) => (y p : UnitAddCircle) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

omit [DecidableEq ι] in
theorem IsPhase.continuous (hΦ : IsPhase Φ) : Continuous Φ :=
  isOpenQuotientMap_coe.isQuotientMap.continuous_iff.2 hΦ.smooth.continuous

omit [Fintype ι] in
theorem move_coe (p : ι × Fin d) (s : ℝ) (y : ι × Fin d → ℝ) :
    move p s (fun q => (y q : UnitAddCircle)) =
      fun q => ((y + s • Pi.single p 1 : ι × Fin d → ℝ) q : UnitAddCircle) := by
  ext q
  by_cases h : q = p
  · subst h
    simp [move]
  · simp [move, h]

/-- The derivative of a function on the torus in the coordinate `p`. -/
noncomputable def coordDeriv (Φ : Positions ι d → ℝ) (p : ι × Fin d) (r : Positions ι d) : ℝ :=
  deriv (fun s : ℝ => Φ (move p s r)) 0

theorem hasDerivAt_coe (hΦ : IsPhase Φ) (p : ι × Fin d) (y : ι × Fin d → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => Φ (move p t fun q => (y q : UnitAddCircle)))
      (fderiv ℝ (fun z : ι × Fin d → ℝ => Φ fun q => (z q : UnitAddCircle))
        (y + s • Pi.single p 1) (Pi.single p 1)) s := by
  simp only [move_coe]
  have h1 : HasDerivAt (fun t : ℝ => y + t • (Pi.single p 1 : ι × Fin d → ℝ))
      (Pi.single p 1) s := by
    simpa using ((hasDerivAt_id s).smul_const (Pi.single p 1 : ι × Fin d → ℝ)).const_add y
  have h2 := (hΦ.smooth.differentiable (by simp) (y + s • Pi.single p 1)).hasFDerivAt
  exact h2.comp_hasDerivAt s h1

theorem coordDeriv_coe (hΦ : IsPhase Φ) (p : ι × Fin d) (y : ι × Fin d → ℝ) :
    coordDeriv Φ p (fun q => (y q : UnitAddCircle)) =
      fderiv ℝ (fun z : ι × Fin d → ℝ => Φ fun q => (z q : UnitAddCircle)) y
        (Pi.single p 1) := by
  have h := (hasDerivAt_coe hΦ p y 0).deriv
  rwa [zero_smul, add_zero] at h

theorem continuous_coordDeriv (hΦ : IsPhase Φ) (p : ι × Fin d) : Continuous (coordDeriv Φ p) := by
  refine isOpenQuotientMap_coe.isQuotientMap.continuous_iff.2 ?_
  have h : (coordDeriv Φ p ∘ fun (y : ι × Fin d → ℝ) (q : ι × Fin d) => (y q : UnitAddCircle)) =
      fun y => fderiv ℝ (fun z : ι × Fin d → ℝ => Φ fun q => (z q : UnitAddCircle)) y
        (Pi.single p 1) := funext fun y => coordDeriv_coe hΦ p y
  rw [h]
  exact (hΦ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasDerivAt_move (hΦ : IsPhase Φ) (p : ι × Fin d) (r : Positions ι d) (s : ℝ) :
    HasDerivAt (fun t : ℝ => Φ (move p t r)) (coordDeriv Φ p (move p s r)) s := by
  obtain ⟨y, rfl⟩ := isOpenQuotientMap_coe.surjective r
  rw [move_coe, coordDeriv_coe hΦ]
  exact hasDerivAt_coe hΦ p y s

/-- A continuous function on the torus with the coordinate `p` moved by `s`. -/
noncomputable def shift (G : C(Positions ι d, ℝ)) (p : ι × Fin d) (s : ℝ) :
    C(Positions ι d, ℝ) where
  toFun r := G (move p s r)
  continuous_toFun := G.continuous.comp ((continuous_move p).comp (Continuous.prodMk_right s))

omit [Fintype ι] in
theorem tendsto_shift (G : C(Positions ι d, ℝ)) (p : ι × Fin d) :
    Tendsto (shift G p) (𝓝 0) (𝓝 G) := by
  let K : C(ℝ × Positions ι d, ℝ) := ⟨fun q => G (move p q.1 q.2),
    G.continuous.comp (continuous_move p)⟩
  have h : Tendsto K.curry (𝓝 0) (𝓝 (K.curry 0)) := K.curry.continuous.tendsto 0
  have h0 : K.curry 0 = G := by
    ext r
    exact congrArg G (move_zero p r)
  rw [h0] at h
  exact h

/-- The difference quotients of a phase converge uniformly. -/
theorem tendsto_slope (hΦ : IsPhase Φ) (p : ι × Fin d) :
    Tendsto (fun s : ℝ => s⁻¹ • (shift ⟨Φ, hΦ.continuous⟩ p s - ⟨Φ, hΦ.continuous⟩)) (𝓝[≠] 0)
      (𝓝 (⟨coordDeriv Φ p, continuous_coordDeriv hΦ p⟩ : C(Positions ι d, ℝ))) := by
  set D : C(Positions ι d, ℝ) := ⟨coordDeriv Φ p, continuous_coordDeriv hΦ p⟩ with hD
  rw [Metric.tendsto_nhds]
  intro η hη
  have h1 := Metric.tendsto_nhds.1 (tendsto_shift D p) (η / 2) (half_pos hη)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ)]
    with s hs hsδ
  have hs0 : s ≠ 0 := hs
  refine lt_of_le_of_lt ?_ (half_lt_self hη)
  rw [dist_eq_norm, ContinuousMap.norm_le _ (half_pos hη).le]
  intro r
  have h3 : ∀ t ∈ Metric.ball (0 : ℝ) δ, HasDerivWithinAt
      (fun t : ℝ => Φ (move p t r) - t * coordDeriv Φ p r)
      (coordDeriv Φ p (move p t r) - coordDeriv Φ p r) (Metric.ball 0 δ) t := fun t _ => by
    have := (hasDerivAt_move hΦ p r t).sub ((hasDerivAt_id t).mul_const (coordDeriv Φ p r))
    rw [one_mul] at this
    exact this.hasDerivWithinAt
  have h4 : ∀ t ∈ Metric.ball (0 : ℝ) δ,
      ‖coordDeriv Φ p (move p t r) - coordDeriv Φ p r‖ ≤ η / 2 := fun t ht => by
    have h5 := (h2 t ht).le
    rw [dist_eq_norm] at h5
    exact ((shift D p t - D).norm_coe_le_norm r).trans h5
  have h6 := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le h3 h4
    (Metric.mem_ball_self hδ) hsδ
  simp only [move_zero, zero_mul, sub_zero] at h6
  have h7 : (s⁻¹ • (shift ⟨Φ, hΦ.continuous⟩ p s - ⟨Φ, hΦ.continuous⟩) - D) r =
      s⁻¹ * (Φ (move p s r) - s * coordDeriv Φ p r - Φ r) := by
    change s⁻¹ * (Φ (move p s r) - Φ r) - coordDeriv Φ p r = _
    field_simp
    ring
  rw [h7, norm_mul, norm_inv]
  rw [inv_mul_le_iff₀ (norm_pos_iff.2 hs0), mul_comm ‖s‖]
  exact h6

/-- **The product rule** for the multiplication by a phase. -/
theorem _root_.MazurDual.HasPartial.mul_phase {p : ι × Fin d} {u v : WaveFn ι d}
    (h : HasPartial p u v) (hΦ : IsPhase Φ) :
    HasPartial p (multiply Φ u) (multiply Φ v + multiply (coordDeriv Φ p) u) := by
  have hc := hΦ.continuous
  have h1 := tendsto_multiply ((tendsto_shift ⟨Φ, hc⟩ p).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))) h
  have h2 := tendsto_multiply (tendsto_slope hΦ p) (tendsto_const_nhds (x := u))
  refine (h1.add h2).congr fun s => ?_
  have h3 : multiply (s⁻¹ • (shift ⟨Φ, hc⟩ p s - ⟨Φ, hc⟩) : C(Positions ι d, ℝ)) u =
      (s : ℂ)⁻¹ • (multiply (shift ⟨Φ, hc⟩ p s) u - multiply Φ u) := by
    have hd : Continuous fun r => shift ⟨Φ, hc⟩ p s r - Φ r :=
      (shift ⟨Φ, hc⟩ p s).continuous.sub hc
    rw [← multiply_sub_left (shift ⟨Φ, hc⟩ p s).continuous hc, ← Complex.ofReal_inv,
      ← multiply_smul_left hd]
    rfl
  rw [h3, translate_multiply hc, multiply_smul_right (shift ⟨Φ, hc⟩ p s).continuous,
    multiply_sub_right (shift ⟨Φ, hc⟩ p s).continuous, ← smul_add]
  congr 1
  change _ = multiply (shift ⟨Φ, hc⟩ p s) (translate p s u) - _
  abel

end Phase

end Continuum

end MazurDual
