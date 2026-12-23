/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.ContinuumDefs

/-!
# Fourier coefficients of wave functions

The plane waves are an orthonormal basis of the square-integrable wave functions. A partial
derivative multiplies the coefficients by `2 π i k`, and bounded multipliers of the coefficients
are bounded operators, compact if the multiplier tends to zero.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace MazurDual

noncomputable section

/-! ## The basis of plane waves -/

/-- The plane waves are an orthonormal basis for the normalized Haar measure. -/
theorem exists_fourierBasis (P : Type) [Fintype P] (μ : Measure (UnitAddTorus P))
    (hμ : μ = Measure.pi fun _ => AddCircle.haarAddCircle) :
    ∃ b : HilbertBasis (P → ℤ) ℂ (Lp ℂ 2 μ), ∀ k, b k =ᵐ[μ] UnitAddTorus.mFourier k := by
  subst hμ
  refine ⟨UnitAddTorus.mFourierBasis, fun k => ?_⟩
  rw [UnitAddTorus.coe_mFourierBasis]
  exact UnitAddTorus.coeFn_mFourierLp 2 k

theorem volume_torus_eq (P : Type) [Fintype P] :
    (volume : Measure (UnitAddTorus P)) = Measure.pi fun _ => AddCircle.haarAddCircle := by
  rw [volume_pi]
  congr 1
  funext _
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- The orthonormal basis of plane waves. -/
def planeWave (ι : Type) [Fintype ι] (d : ℕ) : HilbertBasis (ι × Fin d → ℤ) ℂ (WaveFn ι d) :=
  (exists_fourierBasis (ι × Fin d) volume (volume_torus_eq _)).choose

theorem coeFn_planeWave (k : ι × Fin d → ℤ) :
    planeWave ι d k =ᵐ[volume] UnitAddTorus.mFourier k :=
  (exists_fourierBasis (ι × Fin d) volume (volume_torus_eq _)).choose_spec k

/-- The Fourier coefficient at the wave numbers `k`. -/
def coeff (u : WaveFn ι d) (k : ι × Fin d → ℤ) : ℂ := ⟪planeWave ι d k, u⟫_ℂ

theorem coeff_add (u v : WaveFn ι d) (k : ι × Fin d → ℤ) :
    coeff (u + v) k = coeff u k + coeff v k := inner_add_right _ _ _

theorem coeff_sub (u v : WaveFn ι d) (k : ι × Fin d → ℤ) :
    coeff (u - v) k = coeff u k - coeff v k := inner_sub_right _ _ _

theorem coeff_smul (c : ℂ) (u : WaveFn ι d) (k : ι × Fin d → ℤ) :
    coeff (c • u) k = c * coeff u k := inner_smul_right _ _ _

theorem coeff_sum {α : Type} (s : Finset α) (u : α → WaveFn ι d) (k : ι × Fin d → ℤ) :
    coeff (∑ i ∈ s, u i) k = ∑ i ∈ s, coeff (u i) k := inner_sum _ _ _

theorem continuous_coeff (k : ι × Fin d → ℤ) : Continuous fun u : WaveFn ι d => coeff u k :=
  continuous_const.inner continuous_id

theorem coeff_ext {u v : WaveFn ι d} (h : ∀ k, coeff u k = coeff v k) : u = v := by
  apply (planeWave ι d).repr.injective
  ext k
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  exact h k

/-- **Parseval's identity.** -/
theorem hasSum_sq_coeff (u : WaveFn ι d) : HasSum (fun k => ‖coeff u k‖ ^ 2) (‖u‖ ^ 2) := by
  have h := ((planeWave ι d).hasSum_inner_mul_inner u u).mapL Complex.reCLM
  convert! h using 1
  · funext k
    rw [← inner_conj_symm, Complex.reCLM_apply, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
    rfl
  · rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
    norm_cast

/-! ## Multipliers -/

theorem exists_multiplier (a : (ι × Fin d → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ k, ‖a k‖ ≤ C) :
    ∃ T : WaveFn ι d →L[ℂ] WaveFn ι d, ∀ u k, coeff (T u) k = a k * coeff u k := by
  have hT : ∀ k, ‖a k • ContinuousLinearMap.id ℂ ℂ‖ ≤ C := fun k => by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
    exact ha k
  refine ⟨((planeWave ι d).repr.symm : _ →L[ℂ] _) ∘L (lp.mapCLM 2 _ hC hT) ∘L
    ((planeWave ι d).repr : _ →L[ℂ] _), fun u k => ?_⟩
  unfold coeff
  rw [← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply]
  simp

open Classical in
/-- The bounded operator that multiplies the Fourier coefficients by `a`. -/
def multiplier (a : (ι × Fin d → ℤ) → ℂ) : WaveFn ι d →L[ℂ] WaveFn ι d :=
  if h : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖a k‖ ≤ C then
    (exists_multiplier a h.choose_spec.1 h.choose_spec.2).choose else 0

theorem coeff_multiplier {a : (ι × Fin d → ℤ) → ℂ} {C : ℝ} (hC : 0 ≤ C) (ha : ∀ k, ‖a k‖ ≤ C)
    (u : WaveFn ι d) (k : ι × Fin d → ℤ) : coeff (multiplier a u) k = a k * coeff u k := by
  have h : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖a k‖ ≤ C := ⟨C, hC, ha⟩
  rw [multiplier, dite_eq_left h]
  exact (exists_multiplier a h.choose_spec.1 h.choose_spec.2).choose_spec u k

theorem norm_le_of_coeff {T : WaveFn ι d →L[ℂ] WaveFn ι d} {a : (ι × Fin d → ℤ) → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ k, ‖a k‖ ≤ C) (hT : ∀ u k, coeff (T u) k = a k * coeff u k) :
    ‖T‖ ≤ C := by
  refine T.opNorm_le_bound hC fun u => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  refine hasSum_le (fun k => ?_) (hasSum_sq_coeff (T u)) ((hasSum_sq_coeff u).mul_left (C ^ 2))
  rw [hT, norm_mul, mul_pow]
  gcongr
  exact ha k

/-- A multiplier that tends to zero is a compact operator. -/
theorem isCompactOperator_multiplier {a : (ι × Fin d → ℤ) → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ k, ‖a k‖ ≤ C) (h0 : Tendsto a cofinite (𝓝 0)) :
    IsCompactOperator (multiplier a : WaveFn ι d →L[ℂ] WaveFn ι d) := by
  classical
  let F : Finset (ι × Fin d → ℤ) → WaveFn ι d →L[ℂ] WaveFn ι d := fun s =>
    ∑ k ∈ s, a k • (innerSL ℂ (planeWave ι d k)).smulRight (planeWave ι d k)
  have hF : ∀ s u k, coeff (F s u) k = (if k ∈ s then a k else 0) * coeff u k := by
    intro s u k
    simp only [F, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, coeff_sum, coeff_smul]
    have h1 : ∀ j, coeff (planeWave ι d j) k = if k = j then 1 else 0 := fun j =>
      orthonormal_iff_ite.1 (planeWave ι d).orthonormal k j
    simp only [h1]
    split_ifs with hk
    · rw [Finset.sum_eq_single k]
      · simp [coeff]
      · intro j _ hj
        simp [Ne.symm hj]
      · exact fun h => absurd hk h
    · rw [zero_mul]
      refine Finset.sum_eq_zero fun j hj => ?_
      have : k ≠ j := fun h => hk (h ▸ hj)
      simp [this]
  have hcomp : ∀ s, IsCompactOperator (F s) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [F] using! isCompactOperator_zero
    | insert k s hk ih =>
      have h2 : F (insert k s) =
          a k • (innerSL ℂ (planeWave ι d k)).smulRight (planeWave ι d k) + F s :=
        Finset.sum_insert hk
      rw [h2]
      refine IsCompactOperator.add (IsCompactOperator.smul ?_ _) ih
      have h3 := (isCompactOperator_of_locallyCompactSpace_rng
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (planeWave ι d k)))
      exact h3.comp_clm (innerSL ℂ (planeWave ι d k))
  refine isCompactOperator_of_tendsto (l := atTop) (F := F) ?_ (Eventually.of_forall hcomp)
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hfin : {k | ¬ ‖a k‖ < ε / 2}.Finite := by
    have := (tendsto_zero_iff_norm_tendsto_zero.1 h0).eventually (gt_mem_nhds (half_pos hε))
    exact this
  refine ⟨hfin.toFinset, fun s hs => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt (norm_le_of_coeff (a := fun k => (if k ∈ s then a k else 0) - a k)
    (half_pos hε).le (fun k => ?_) fun u k => ?_) (half_lt_self hε)
  · by_cases hk : k ∈ s
    · simpa [hk] using (half_pos hε).le
    · have h4 : ‖a k‖ < ε / 2 := by
        by_contra h
        exact hk (hs (hfin.mem_toFinset.2 h))
      simpa [hk] using h4.le
  · rw [sub_apply, coeff_sub, hF, coeff_multiplier hC ha, sub_mul]

/-- Real multipliers are symmetric. -/
theorem inner_multiplier {T : WaveFn ι d →L[ℂ] WaveFn ι d} {a : (ι × Fin d → ℤ) → ℝ}
    (hT : ∀ u k, coeff (T u) k = a k * coeff u k) (u v : WaveFn ι d) :
    ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ := by
  rw [← (planeWave ι d).tsum_inner_mul_inner, ← (planeWave ι d).tsum_inner_mul_inner]
  refine tsum_congr fun k => ?_
  have h1 := hT u k
  have h2 := hT v k
  unfold coeff at h1 h2
  rw [h2, ← inner_conj_symm, h1, ← inner_conj_symm u, map_mul, Complex.conj_ofReal]
  ring

/-! ## Exchange of particles and translations -/

/-- An exchange of particles exchanges the wave numbers. -/
theorem coeff_exchange (σ : Equiv.Perm ι) (u : WaveFn ι d) (k : ι × Fin d → ℤ) :
    coeff (exchange σ u) k = coeff u fun p => k (σ p.1, p.2) := by
  have h : exchange σ (planeWave ι d fun p => k (σ p.1, p.2)) = planeWave ι d k := by
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving (planeWave ι d fun p => k (σ p.1, p.2))
      (measurePreserving_exchange (d := d) σ)
    have h2 := (measurePreserving_exchange (d := d) σ).quasiMeasurePreserving.ae_eq_comp
      (coeFn_planeWave fun p => k (σ p.1, p.2))
    refine (h1.trans h2).trans (EventuallyEq.trans (Eventually.of_forall fun r => ?_)
      (coeFn_planeWave k).symm)
    exact (Equiv.prodCongr σ (Equiv.refl (Fin d))).prod_comp
      fun p => fourier (k p) (r p)
  rw [coeff, ← h, LinearIsometry.inner_map_map]
  rfl

variable [DecidableEq ι]

/-- A translation multiplies the Fourier coefficients by a phase. -/
theorem coeff_translate (p : ι × Fin d) (s : ℝ) (u : WaveFn ι d) (k : ι × Fin d → ℤ) :
    coeff (translate p s u) k = Complex.exp (2 * Real.pi * Complex.I * k p * s) * coeff u k := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * k p * s) with hz
  have hzc : (starRingEnd ℂ) z * z = 1 := by
    rw [hz, ← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofNat]
  have h : translate p s (planeWave ι d k) = z • planeWave ι d k := by
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving (planeWave ι d k) (measurePreserving_move p s)
    have h2 := (measurePreserving_move p s).quasiMeasurePreserving.ae_eq_comp (coeFn_planeWave k)
    refine (h1.trans h2).trans (EventuallyEq.trans
      (Eventually.of_forall fun r : Positions ι d => ?_)
      (((coeFn_planeWave k).fun_const_smul z).symm.trans
        (Lp.coeFn_smul z (planeWave ι d k)).symm))
    change ∏ q, fourier (k q) ((r + Pi.single p (s : UnitAddCircle) : Positions ι d) q) =
      z * ∏ q, fourier (k q) (r q)
    have h3 : ∀ q, fourier (k q) ((r + Pi.single p (s : UnitAddCircle) : Positions ι d) q) =
        (if q = p then z else 1) * fourier (k q) (r q) := by
      intro q
      have h4 : ∀ x y : UnitAddCircle, fourier (k q) (x + y) =
          fourier (k q) y * fourier (k q) x := fun x y => by
        simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul, mul_comm]
      rw [Pi.add_apply, h4]
      congr 1
      split_ifs with hq
      · subst hq
        rw [Pi.single_eq_same, fourier_coe_apply, hz]
        simp
      · rw [Pi.single_eq_of_ne hq, fourier_eval_zero]
    rw [Finset.prod_congr rfl fun q _ => h3 q, Finset.prod_mul_distrib, Finset.prod_ite_eq' ]
    simp
  have h5 : planeWave ι d k = (starRingEnd ℂ) z • translate p s (planeWave ι d k) := by
    rw [h, smul_smul, hzc, one_smul]
  rw [coeff, h5, inner_smul_left, LinearIsometry.inner_map_map, Complex.conj_conj]
  rfl

/-! ## Derivatives -/

theorem hasDerivAt_phase (n : ℤ) :
    HasDerivAt (fun s : ℝ => Complex.exp (2 * Real.pi * Complex.I * n * s))
      (2 * Real.pi * Complex.I * n) 0 := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_mul
    (2 * Real.pi * Complex.I * n)).cexp
  simpa using h

theorem tendsto_phase (n : ℤ) :
    Tendsto (fun s : ℝ => (s : ℂ)⁻¹ * (Complex.exp (2 * Real.pi * Complex.I * n * s) - 1))
      (𝓝[≠] 0) (𝓝 (2 * Real.pi * Complex.I * n)) := by
  have h := (hasDerivAt_phase n).tendsto_slope_zero
  refine h.congr fun s => ?_
  simp

theorem norm_phase_le (n : ℤ) (s : ℝ) :
    ‖(s : ℂ)⁻¹ * (Complex.exp (2 * Real.pi * Complex.I * n * s) - 1)‖ ≤
      ‖2 * Real.pi * Complex.I * n‖ := by
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using by positivity
  have h1 : (2 * Real.pi * Complex.I * n * s : ℂ) =
      Complex.I * ((2 * Real.pi * n * s : ℝ) : ℂ) := by
    push_cast
    ring
  have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * n * s)
  rw [h1, norm_mul, norm_inv]
  have h3 : ‖(2 * Real.pi * Complex.I * n : ℂ)‖ = ‖(2 * Real.pi * n : ℝ)‖ := by
    rw [← Complex.norm_real]
    push_cast
    simp
  have h4 : 0 < ‖(s : ℂ)‖ := by simpa using hs
  rw [inv_mul_le_iff₀ h4, h3, Complex.norm_real, ← norm_mul, mul_comm s]
  exact h2

theorem coeff_quotient (p : ι × Fin d) (s : ℝ) (u : WaveFn ι d) (k : ι × Fin d → ℤ) :
    coeff ((s : ℂ)⁻¹ • (translate p s u - u)) k =
      (s : ℂ)⁻¹ * (Complex.exp (2 * Real.pi * Complex.I * k p * s) - 1) * coeff u k := by
  rw [coeff_smul, coeff_sub, coeff_translate]
  ring

/-- A partial derivative multiplies the Fourier coefficients by `2 π i k`. -/
theorem HasPartial.coeff_eq {p : ι × Fin d} {u v : WaveFn ι d} (h : HasPartial p u v)
    (k : ι × Fin d → ℤ) : coeff v k = 2 * Real.pi * Complex.I * k p * coeff u k := by
  have h1 := ((continuous_coeff k).tendsto v).comp h
  refine tendsto_nhds_unique h1 (((tendsto_phase (k p)).mul_const (coeff u k)).congr fun s => ?_)
  exact (coeff_quotient p s u k).symm

/-- A wave function has a partial derivative if the coefficients `2 π i k u k` are
square-summable. -/
theorem hasPartial_of_coeff {p : ι × Fin d} {u v : WaveFn ι d}
    (h : ∀ k, coeff v k = 2 * Real.pi * Complex.I * k p * coeff u k) : HasPartial p u v := by
  rw [HasPartial, tendsto_iff_norm_sub_tendsto_zero]
  have key : Tendsto (fun s : ℝ => ‖(s : ℂ)⁻¹ • (translate p s u - u) - v‖ ^ 2) (𝓝[≠] 0)
      (𝓝 0) := by
    have h1 : ∀ s : ℝ, ‖(s : ℂ)⁻¹ • (translate p s u - u) - v‖ ^ 2 =
        ∑' k, ‖((s : ℂ)⁻¹ * (Complex.exp (2 * Real.pi * Complex.I * k p * s) - 1) -
          2 * Real.pi * Complex.I * k p) * coeff u k‖ ^ 2 := by
      intro s
      rw [← (hasSum_sq_coeff _).tsum_eq]
      refine tsum_congr fun k => ?_
      rw [coeff_sub, coeff_quotient, h, sub_mul]
    simp only [h1]
    rw [← tsum_zero (α := ℝ) (β := ι × Fin d → ℤ)]
    refine tendsto_tsum_of_dominated_convergence (bound := fun k => 4 * ‖coeff v k‖ ^ 2)
      ((hasSum_sq_coeff v).summable.mul_left 4) (fun k => ?_) (Eventually.of_forall fun s k => ?_)
    · have h2 := (((tendsto_phase (k p)).sub_const (2 * Real.pi * Complex.I * k p)).mul_const
        (coeff u k)).norm.pow 2
      simpa using h2
    · rw [norm_pow, norm_norm, h, norm_mul, norm_mul _ (coeff u k), mul_pow, mul_pow, ← mul_assoc]
      gcongr
      have h3 := (norm_sub_le _ _).trans
        (add_le_add_left (norm_phase_le (k p) s) ‖(2 * Real.pi * Complex.I * k p : ℂ)‖)
      calc _ ≤ (‖(2 * Real.pi * Complex.I * k p : ℂ)‖ +
              ‖(2 * Real.pi * Complex.I * k p : ℂ)‖) ^ 2 := by
            gcongr
        _ = _ := by ring
  have h5 := key.sqrt
  simpa [Real.sqrt_sq] using h5

theorem coeff_partialDeriv {u : WaveFn ι d} (hu : u ∈ sobolev ι d) (p : ι × Fin d)
    (k : ι × Fin d → ℤ) :
    coeff (partialDeriv p u) k = 2 * Real.pi * Complex.I * k p * coeff u k := by
  obtain ⟨v, hv⟩ := hu p
  have h : partialDeriv p u = v := Tendsto.limUnder_eq hv
  rw [h]
  exact hv.coeff_eq k

end

end MazurDual
