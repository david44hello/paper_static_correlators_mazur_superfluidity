/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.ContinuumCore
public import MazurDual.Mott

/-!
# The upper curvature of the free energy of a family of forms

The forms are `q + θ J + θ² k / 2`. Rotations among finitely many eigenvectors of `q` are trial
states for the inequality of Peierls and Bogoliubov. They bound the upper curvature of the free
energy by `k` minus the spectral weight of the current between these eigenvectors.
-/

@[expose] public section

open Filter Topology Matrix
open scoped InnerProductSpace

namespace MazurDual

/-! ## Second differences -/

/-- The symmetric second difference quotient converges to the second derivative. -/
theorem tendsto_second_difference {f f' : ℝ → ℝ} {l : ℝ}
    (hf : ∀ᶠ θ in 𝓝 (0 : ℝ), HasDerivAt f (f' θ) θ) (hf' : HasDerivAt f' l 0) :
    Tendsto (fun θ => (f θ + f (-θ) - 2 * f 0) / θ ^ 2) (𝓝[≠] 0) (𝓝 l) := by
  have hneg : Tendsto (fun θ : ℝ => -θ) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  have h1 : ∀ᶠ θ in 𝓝[≠] (0 : ℝ),
      HasDerivAt (fun θ => f θ + f (-θ) - 2 * f 0) (f' θ - f' (-θ)) θ := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [hf, hneg.eventually hf] with θ h2 h3
    have h4 : HasDerivAt (fun θ => f (-θ)) (f' (-θ) * -1) θ :=
      HasDerivAt.comp θ (h₂ := f) h3 (hasDerivAt_neg θ)
    exact ((h2.add h4).sub_const _).congr_deriv (by ring)
  have h2 : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), HasDerivAt (fun θ : ℝ => θ ^ 2) (2 * θ) θ :=
    Eventually.of_forall fun θ => by simpa using hasDerivAt_pow 2 θ
  have h3 : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), 2 * θ ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact mul_ne_zero two_ne_zero hθ
  have hc : ContinuousAt f 0 := hf.self_of_nhds.continuousAt
  have h4 : Tendsto (fun θ => f θ + f (-θ) - 2 * f 0) (𝓝[≠] 0) (𝓝 0) := by
    have h5 : Tendsto (fun θ => f θ + f (-θ) - 2 * f 0) (𝓝 0) (𝓝 (f 0 + f 0 - 2 * f 0)) :=
      (hc.tendsto.add (hc.tendsto.comp hneg)).sub_const _
    rw [show f 0 + f 0 - 2 * f 0 = 0 by ring] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  have h5 : Tendsto (fun θ : ℝ => θ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h6 : Tendsto (fun θ : ℝ => θ ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at h6
    exact h6.mono_left nhdsWithin_le_nhds
  refine HasDerivAt.lhopital_zero_nhdsNE h1 h2 h3 h4 h5 ?_
  have h6 := hf'.tendsto_slope
  have hneg' : Tendsto (fun θ : ℝ => -θ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hneg.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    simpa using hθ
  have h7 := (h6.add (h6.comp hneg')).div_const 2
  rw [show (l + l) / 2 = l by ring] at h7
  refine h7.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ' : θ ≠ 0 := hθ
  simp only [Function.comp_apply, slope_def_field, sub_zero, div_neg]
  field_simp
  ring

/-! ## Rotations in a Banach algebra -/

section Rotation

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

theorem hasDerivAt_rotate (X : 𝔸) {Y : ℝ → 𝔸} {Y' : 𝔸} {θ : ℝ} (hY : HasDerivAt Y Y' θ) :
    HasDerivAt (fun θ : ℝ => NormedSpace.exp (θ • X) * Y θ * NormedSpace.exp (θ • -X))
      (NormedSpace.exp (θ • X) * (X * Y θ - Y θ * X + Y') * NormedSpace.exp (θ • -X)) θ := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X θ
  have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-X) θ
  refine ((h1.mul hY).mul h2).congr_deriv ?_
  simp only [Pi.mul_apply]
  noncomm_ring

/-- The second derivative of a rotated family at zero. -/
theorem rotate_derivatives (X D J K : 𝔸) :
    ∃ φ' : ℝ → 𝔸, (∀ θ, HasDerivAt (fun θ : ℝ => NormedSpace.exp (θ • X) *
        (D + θ • J + (θ ^ 2 / 2) • K) * NormedSpace.exp (θ • -X)) (φ' θ) θ) ∧
      HasDerivAt φ' (X * (X * D - D * X + J) - (X * D - D * X + J) * X + (X * J - J * X + K))
          0 := by
  have hH : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => D + θ • J + (θ ^ 2 / 2) • K) (J + θ • K) θ := by
    intro θ
    have h1 : HasDerivAt (fun θ : ℝ => θ • J) ((1 : ℝ) • J) θ := (hasDerivAt_id θ).smul_const J
    have h2 : HasDerivAt (fun θ : ℝ => (θ ^ 2 / 2) • K) (θ • K) θ := by
      have h3 : HasDerivAt (fun θ : ℝ => θ ^ 2 / 2) θ θ :=
        ((hasDerivAt_pow 2 θ).div_const 2).congr_deriv (by simp)
      exact h3.smul_const K
    exact ((h1.const_add D).add h2).congr_deriv (by rw [one_smul])
  refine ⟨_, fun θ => hasDerivAt_rotate X (hH θ), ?_⟩
  have h1 : HasDerivAt (fun θ : ℝ => X * (D + θ • J + (θ ^ 2 / 2) • K) -
      (D + θ • J + (θ ^ 2 / 2) • K) * X + (J + θ • K)) (X * J - J * X + K) 0 := by
    have h2 := (((hH 0).const_mul X).sub ((hH 0).mul_const X)).add
      (((hasDerivAt_id (0 : ℝ)).smul_const K).const_add J)
    refine h2.congr_deriv ?_
    simp
  refine (hasDerivAt_rotate X h1).congr_deriv ?_
  simp [NormedSpace.exp_zero]

end Rotation

/-! ## Families of forms -/

/-- A family of forms `q + θ J + θ² k / 2` on a form domain `Q`. The form `q` is Hermitian and
bounded below, and `J` is symmetric and bounded relative to `q`. -/
structure TwistForm (𝓗 : Type*) [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] where
  /-- The form domain. -/
  Q : Submodule ℂ 𝓗
  /-- The form without twist. -/
  q : Q →ₗ⋆[ℂ] Q →ₗ[ℂ] ℂ
  /-- The current. -/
  J : Q →ₗ[ℂ] 𝓗
  /-- The diamagnetic constant. -/
  k : ℝ
  /-- The lower bound. -/
  c : ℝ
  /-- The relative bound of the current. -/
  C : ℝ
  symm : ∀ u v, starRingEnd ℂ (q u v) = q v u
  J_symm : ∀ u v : Q, ⟪J u, (v : 𝓗)⟫_ℂ = ⟪(u : 𝓗), J v⟫_ℂ
  C_nonneg : 0 ≤ C
  lower : ∀ u : Q, 0 ≤ (q u u).re + c * ‖(u : 𝓗)‖ ^ 2
  J_bound : ∀ u : Q, ‖J u‖ ^ 2 ≤ C * ((q u u).re + c * ‖(u : 𝓗)‖ ^ 2)

namespace TwistForm

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] (F : TwistForm 𝓗)

/-- The form with the twist `θ`. -/
noncomputable def form (θ : ℝ) : F.Q →ₗ⋆[ℂ] F.Q →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun u v => F.q u v + θ * ⟪(u : 𝓗), F.J v⟫_ℂ + ((θ ^ 2 / 2 * F.k : ℝ) : ℂ) * ⟪(u : 𝓗),
        (v : 𝓗)⟫_ℂ)
    (fun u u' v => by
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_left]
      ring)
    (fun a u v => by
      simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_left,
        smul_eq_mul]
      ring)
    (fun u v v' => by
      simp only [map_add, Submodule.coe_add, inner_add_right]
      ring)
    (fun a u v => by
      simp only [map_smul, Submodule.coe_smul, inner_smul_right, smul_eq_mul, RingHom.id_apply]
      ring)

theorem form_apply (θ : ℝ) (u v : F.Q) : F.form θ u v = F.q u v + θ * ⟪(u : 𝓗), F.J v⟫_ℂ +
    ((θ ^ 2 / 2 * F.k : ℝ) : ℂ) * ⟪(u : 𝓗), (v : 𝓗)⟫_ℂ := rfl

theorem form_symm (θ : ℝ) (u v : F.Q) : starRingEnd ℂ (F.form θ u v) = F.form θ v u := by
  rw [form_apply, form_apply, map_add, map_add, map_mul, map_mul, F.symm, Complex.conj_ofReal,
    Complex.conj_ofReal, inner_conj_symm, inner_conj_symm, F.J_symm]

theorem exists_form_lower (θ : ℝ) :
    ∃ c' : ℝ, ∀ u : F.Q, 0 ≤ (F.form θ u u).re + c' * ‖(u : 𝓗)‖ ^ 2 := by
  refine ⟨F.c + (F.C + 1) * θ ^ 2 + |θ ^ 2 / 2 * F.k|, fun u => ?_⟩
  have hC := F.C_nonneg
  have h1 := F.lower u
  have h2 := F.J_bound u
  have h3 : |(⟪(u : 𝓗), F.J u⟫_ℂ).re| ≤ ‖(u : 𝓗)‖ * ‖F.J u‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have h4 : (F.form θ u u).re = (F.q u u).re + θ * (⟪(u : 𝓗), F.J u⟫_ℂ).re +
      θ ^ 2 / 2 * F.k * ‖(u : 𝓗)‖ ^ 2 := by
    rw [form_apply, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  have h5 : |θ * (⟪(u : 𝓗), F.J u⟫_ℂ).re| ≤ |θ| * (‖(u : 𝓗)‖ * ‖F.J u‖) := by
    rw [abs_mul]
    gcongr
  have h6 := (abs_le.1 h5).1
  have h7 : |θ| * (‖(u : 𝓗)‖ * ‖F.J u‖) ≤
      (F.C + 1) * θ ^ 2 * ‖(u : 𝓗)‖ ^ 2 + ((F.q u u).re + F.c * ‖(u : 𝓗)‖ ^ 2) := by
    have hC1 : 0 < F.C + 1 := by linarith
    have h8 : ‖F.J u‖ ^ 2 / (F.C + 1) ≤ (F.q u u).re + F.c * ‖(u : 𝓗)‖ ^ 2 := by
      rw [div_le_iff₀ hC1]
      nlinarith
    have h9 : 2 * (|θ| * (‖(u : 𝓗)‖ * ‖F.J u‖)) ≤
        (F.C + 1) * θ ^ 2 * ‖(u : 𝓗)‖ ^ 2 + ‖F.J u‖ ^ 2 / (F.C + 1) := by
      have h10 : (F.C + 1) * θ ^ 2 * ‖(u : 𝓗)‖ ^ 2 + ‖F.J u‖ ^ 2 / (F.C + 1) -
          2 * (|θ| * (‖(u : 𝓗)‖ * ‖F.J u‖)) =
          ((F.C + 1) * |θ| * ‖(u : 𝓗)‖ - ‖F.J u‖) ^ 2 / (F.C + 1) := by
        rw [← sq_abs θ]
        field_simp
        ring
      have h11 : 0 ≤ ((F.C + 1) * |θ| * ‖(u : 𝓗)‖ - ‖F.J u‖) ^ 2 / (F.C + 1) := by positivity
      linarith
    have h12 : 0 ≤ (F.C + 1) * θ ^ 2 * ‖(u : 𝓗)‖ ^ 2 := by positivity
    linarith
  have h13 := mul_le_mul_of_nonneg_right (neg_abs_le (θ ^ 2 / 2 * F.k)) (sq_nonneg ‖(u : 𝓗)‖)
  rw [h4]
  nlinarith

/-- An orthonormal eigenbasis of the form with the twist `θ`. -/
structure Basis (θ : ℝ) (κ : Type*) where
  /-- The eigenvalues. -/
  E : κ → ℝ
  /-- The eigenvectors. -/
  vec : HilbertBasis κ ℂ 𝓗
  mem : ∀ n, vec n ∈ F.Q
  eig : ∀ n (v : F.Q), F.form θ ⟨vec n, mem n⟩ v = E n * ⟪vec n, (v : 𝓗)⟫_ℂ

variable {F} {κ : Type*}

/-- The matrix elements of the current. -/
noncomputable def Basis.cur (e : F.Basis 0 κ) (n m : κ) : ℂ :=
  ⟪e.vec n, F.J ⟨e.vec m, e.mem m⟩⟫_ℂ

/-- One term of the spectral weight of the current. -/
noncomputable def Basis.term (e : F.Basis 0 κ) (p : κ → ℝ) (x : κ × κ) : ℝ :=
  if e.E x.1 = e.E x.2 then 0 else
    (p x.1 - p x.2) / (e.E x.2 - e.E x.1) * ‖e.cur x.1 x.2‖ ^ 2

theorem Basis.cur_symm (e : F.Basis 0 κ) (n m : κ) : starRingEnd ℂ (e.cur n m) = e.cur m n := by
  rw [cur, cur, inner_conj_symm, F.J_symm ⟨e.vec m, e.mem m⟩ ⟨e.vec n, e.mem n⟩]

theorem Basis.q_eig (e : F.Basis 0 κ) (n : κ) (v : F.Q) :
    F.q ⟨e.vec n, e.mem n⟩ v = e.E n * ⟪e.vec n, (v : 𝓗)⟫_ℂ := by
  rw [← e.eig, form_apply]
  simp

/-! ## The curvature of the rotated levels -/

/-- The generator of the rotation: `J n m / (E n - E m)` between different levels. -/
noncomputable def generator {σ : Type*} (E : σ → ℝ) (J : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  Matrix.of fun n m => if E n = E m then 0 else J n m / ((E n - E m : ℝ) : ℂ)

theorem generator_conjTranspose {σ : Type*} (E : σ → ℝ) {J : Matrix σ σ ℂ} (hJ : J.IsHermitian) :
    (generator E J)ᴴ = -generator E J := by
  ext n m
  simp only [generator, conjTranspose_apply, of_apply, Matrix.neg_apply]
  by_cases h : E n = E m
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_div₀, hJ.apply, Complex.star_def,
      Complex.conj_ofReal,
      ← div_neg, ← Complex.ofReal_neg, neg_sub]

theorem sum_generator {σ : Type*} [Fintype σ] [DecidableEq σ] (E p : σ → ℝ) (k : ℝ)
    {J : Matrix σ σ ℂ} (hJ : J.IsHermitian) :
    ∑ n, p n * ((generator E J * (generator E J * diagonal (fun n => (E n : ℂ)) -
        diagonal (fun n => (E n : ℂ)) * generator E J + J) -
      (generator E J * diagonal (fun n => (E n : ℂ)) -
        diagonal (fun n => (E n : ℂ)) * generator E J + J) * generator E J +
      (generator E J * J - J * generator E J + (k : ℂ) • (1 : Matrix σ σ ℂ))) n n).re =
    k * ∑ n, p n - ∑ n, ∑ m, if E n = E m then 0 else
      (p n - p m) / (E m - E n) * ‖J n m‖ ^ 2 := by
  have hX : ∀ n m, generator E J n m = if E n = E m then 0 else J n m / ((E n - E m : ℝ) : ℂ) :=
    fun n m => rfl
  have hY : ∀ n m, (generator E J * diagonal (fun n => (E n : ℂ)) -
      diagonal (fun n => (E n : ℂ)) * generator E J + J) n m = if E n = E m then J n m else 0 := by
    intro n m
    rw [Matrix.add_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, hX]
    by_cases h : E n = E m
    · simp [h]
    · have h1 : ((E n - E m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 h
      rw [ite_eq_right h, ite_eq_right h]
      push_cast at h1 ⊢
      field_simp
      ring
  have hterm : ∀ n, ((generator E J * (generator E J * diagonal (fun n => (E n : ℂ)) -
        diagonal (fun n => (E n : ℂ)) * generator E J + J) -
      (generator E J * diagonal (fun n => (E n : ℂ)) -
        diagonal (fun n => (E n : ℂ)) * generator E J + J) * generator E J +
      (generator E J * J - J * generator E J + (k : ℂ) • (1 : Matrix σ σ ℂ))) n n).re =
      k + ∑ m, if E n = E m then 0 else 2 * ‖J n m‖ ^ 2 / (E n - E m) := by
    intro n
    have h1 : (generator E J * (generator E J * diagonal (fun n => (E n : ℂ)) -
        diagonal (fun n => (E n : ℂ)) * generator E J + J)) n n = 0 := by
      rw [mul_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [hX, hY]
      by_cases h : E n = E m
      · simp [h]
      · simp [Ne.symm h]
    have h2 : ((generator E J * diagonal (fun n => (E n : ℂ)) -
        diagonal (fun n => (E n : ℂ)) * generator E J + J) * generator E J) n n = 0 := by
      rw [mul_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [hX, hY]
      by_cases h : E n = E m
      · simp [h]
      · simp [h]
    rw [Matrix.add_apply, Matrix.sub_apply, h1, h2, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, sub_self, zero_add, Complex.add_re,
      Complex.ofReal_re, add_comm]
    congr 1
    rw [mul_apply, mul_apply, ← Finset.sum_sub_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hX, hX]
    by_cases h : E n = E m
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ite_eq_right h]
      have h3 : J m n = starRingEnd ℂ (J n m) := (hJ.apply m n).symm
      have h4 : J n m / ((E n - E m : ℝ) : ℂ) * J m n - J n m * (J m n / ((E m - E n : ℝ) : ℂ)) =
          ((2 * ‖J n m‖ ^ 2 / (E n - E m) : ℝ) : ℂ) := by
        have h5 : ((E n - E m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 h
        have h6 : ((E m - E n : ℝ) : ℂ) = -((E n - E m : ℝ) : ℂ) := by push_cast; ring
        have h7 : J n m * J m n = ((‖J n m‖ ^ 2 : ℝ) : ℂ) := by
          rw [h3, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h6, div_neg, mul_neg, sub_neg_eq_add, div_mul_eq_mul_div, mul_div_assoc', h7]
        push_cast
        ring
      rw [h4, Complex.ofReal_re]
  rw [Finset.sum_congr rfl fun n _ => congrArg (p n * ·) (hterm n)]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hswap : ∑ n, ∑ m, p n * (if E n = E m then 0 else 2 * ‖J n m‖ ^ 2 / (E n - E m)) =
      ∑ n, ∑ m, p m * (if E n = E m then 0 else 2 * ‖J n m‖ ^ 2 / (E m - E n)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    have h3 : ‖J m n‖ = ‖J n m‖ := by rw [← hJ.apply m n, norm_star]
    by_cases h : E n = E m
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), h3]
  have hhalf : ∑ n, ∑ m, p n * (if E n = E m then 0 else 2 * ‖J n m‖ ^ 2 / (E n - E m)) =
      -∑ n, ∑ m, if E n = E m then 0 else (p n - p m) / (E m - E n) * ‖J n m‖ ^ 2 := by
    have h1 : ∑ n, ∑ m, p n * (if E n = E m then 0 else 2 * ‖J n m‖ ^ 2 / (E n - E m)) +
        ∑ n, ∑ m, p m * (if E n = E m then 0 else 2 * ‖J n m‖ ^ 2 / (E m - E n)) =
        2 * -∑ n, ∑ m, if E n = E m then 0 else (p n - p m) / (E m - E n) * ‖J n m‖ ^ 2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases h : E n = E m
      · simp [h]
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
        have h2 : E n - E m ≠ 0 := sub_ne_zero.2 h
        have h3 : E m - E n = -(E n - E m) := by ring
        rw [h3]
        field_simp
        ring
    rw [← hswap] at h1
    linarith
  rw [hhalf]
  simp only [mul_comm k]
  ring

/-! ## Trial states -/

section Trial

variable [DecidableEq κ] (e : F.Basis 0 κ) (s : Finset κ)

/-- A combination of finitely many eigenvectors. -/
noncomputable def Basis.comb (v : EuclideanSpace ℂ s) : F.Q := ∑ m : s, v m • ⟨e.vec m, e.mem m⟩

theorem Basis.coe_comb (v : EuclideanSpace ℂ s) :
    (e.comb s v : 𝓗) = ∑ m : s, v m • e.vec m := by
  simp only [comb, Submodule.coe_sum, Submodule.coe_smul]

theorem Basis.inner_vec_comb (n : κ) (v : EuclideanSpace ℂ s) :
    ⟪e.vec n, (e.comb s v : 𝓗)⟫_ℂ = if h : n ∈ s then v ⟨n, h⟩ else 0 := by
  rw [coe_comb, inner_sum]
  have h1 : ∀ m : s, ⟪e.vec n, v m • e.vec m⟫_ℂ = if n = m then v m else 0 := by
    intro m
    rw [inner_smul_right, orthonormal_iff_ite.1 e.vec.orthonormal]
    split_ifs <;> simp
  simp only [h1]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨n, h⟩ : s)]
    · simp
    · intro m _ hm
      rw [ite_eq_right]
      rintro h2
      exact hm (Subtype.ext h2.symm)
    · simp
  · refine Finset.sum_eq_zero fun m _ => ite_eq_right ?_
    rintro rfl
    exact h m.2

theorem Basis.inner_comb (v w : EuclideanSpace ℂ s) :
    ⟪(e.comb s v : 𝓗), (e.comb s w : 𝓗)⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [coe_comb, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [inner_smul_left, inner_vec_comb, dite_eq_left m.2, RCLike.inner_apply, mul_comm]

/-- The Hamiltonian between finitely many eigenvectors, as an operator. -/
noncomputable def Basis.block (θ : ℝ) :
    EuclideanSpace ℂ s →L[ℂ] EuclideanSpace ℂ s :=
  euclid (diagonal fun n : s => (e.E n : ℂ)) +
    θ • euclid (Matrix.of fun n m : s => e.cur n m) +
    (θ ^ 2 / 2) • euclid ((F.k : ℂ) • (1 : Matrix s s ℂ))

theorem Basis.form_comb (θ : ℝ) (v w : EuclideanSpace ℂ s) :
    F.form θ (e.comb s v) (e.comb s w) = ⟪v, e.block s θ w⟫_ℂ := by
  have h1 : F.q (e.comb s v) (e.comb s w) =
      ∑ m : s, starRingEnd ℂ (v m) * (e.E m * w m) := by
    rw [comb, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, e.q_eig, inner_vec_comb, dite_eq_left m.2,
      smul_eq_mul]
  have h2 : ⟪(e.comb s v : 𝓗), F.J (e.comb s w)⟫_ℂ =
      ∑ m : s, starRingEnd ℂ (v m) * ∑ l : s, e.cur m l * w l := by
    rw [coe_comb, sum_inner]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_smul_left, comb, map_sum, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, inner_smul_right, mul_comm]
    rfl
  have h3 : ∀ m : s, (e.block s θ w) m = e.E m * w m + θ * ∑ l : s, e.cur m l * w l +
      ((θ ^ 2 / 2 * F.k : ℝ) : ℂ) * w m := by
    intro m
    have h4 : ∀ (r : ℝ) (A : Matrix s s ℂ), ((r • euclid A) w) m = (r : ℂ) * (euclid A w) m := by
      intro r A
      rw [_root_.smul_apply, PiLp.smul_apply, Complex.real_smul]
    rw [block, _root_.add_apply, _root_.add_apply, PiLp.add_apply,
      PiLp.add_apply, h4, h4, euclid_diagonal, euclid_apply]
    congr 1
    rw [euclid, map_smul, map_one, _root_.smul_apply, PiLp.smul_apply, smul_eq_mul,
      one_apply_eq_self]
    push_cast
    ring
  rw [form_apply, h1, h2, inner_comb, PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [h3, RCLike.inner_apply, RCLike.inner_apply]
  ring

/-- The trial states: finitely many eigenvectors are rotated, the others stay. -/
noncomputable def Basis.trial (U : EuclideanSpace ℂ s →L[ℂ] EuclideanSpace ℂ s) (n : κ) : F.Q :=
  if h : n ∈ s then e.comb s (U (EuclideanSpace.single ⟨n, h⟩ 1)) else ⟨e.vec n, e.mem n⟩

theorem Basis.orthonormal_trial {U : EuclideanSpace ℂ s →L[ℂ] EuclideanSpace ℂ s}
    (hU : ∀ v w, ⟪U v, U w⟫_ℂ = ⟪v, w⟫_ℂ) :
    Orthonormal ℂ fun n => (e.trial s U n : 𝓗) := by
  rw [orthonormal_iff_ite]
  intro n m
  have h0 := orthonormal_iff_ite.1 e.vec.orthonormal
  by_cases hn : n ∈ s <;> by_cases hm : m ∈ s
  · simp only [trial, dite_eq_left hn, dite_eq_left hm]
    rw [inner_comb, hU, EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul]
    simp only [Subtype.mk.injEq]
  · simp only [trial, dite_eq_left hn, dite_eq_right hm]
    rw [← inner_conj_symm, inner_vec_comb, dite_eq_right hm, map_zero, ite_eq_right]
    rintro rfl
    exact hm hn
  · simp only [trial, dite_eq_right hn, dite_eq_left hm]
    rw [inner_vec_comb, dite_eq_right hn, ite_eq_right]
    rintro rfl
    exact hn hm
  · simp only [trial, dite_eq_right hn, dite_eq_right hm]
    exact h0 n m

/-- The diagonal element of an operator, as a real functional. -/
noncomputable def diagRe (n : s) :
    (EuclideanSpace ℂ s →L[ℂ] EuclideanSpace ℂ s) →L[ℝ] ℝ :=
  Complex.reCLM ∘L ((innerSL ℂ (EuclideanSpace.single n (1 : ℂ))).restrictScalars ℝ) ∘L
    ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ s)
      (EuclideanSpace.single n (1 : ℂ))).restrictScalars ℝ)

theorem diagRe_apply (n : s) (Y : EuclideanSpace ℂ s →L[ℂ] EuclideanSpace ℂ s) :
    diagRe s n Y = (⟪EuclideanSpace.single n (1 : ℂ), Y (EuclideanSpace.single n 1)⟫_ℂ).re := rfl

theorem diagRe_euclid (n : s) (M : Matrix s s ℂ) : diagRe s n (euclid M) = (M n n).re := by
  rw [diagRe_apply, EuclideanSpace.inner_single_left, map_one, one_mul, euclid_apply]
  simp [PiLp.single_apply]

end Trial

theorem exp_mul_exp_neg {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (X : 𝔸)
    (θ : ℝ) : NormedSpace.exp (θ • X) * NormedSpace.exp (θ • -X) = 1 := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
  rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)),
    add_neg_cancel, NormedSpace.exp_zero]

/-- **The upper curvature of the free energy** is at most `k` minus the spectral weight of the
current between any finite set of eigenvectors. -/
theorem curvature_bound {κ' : ℝ → Type*} [DecidableEq (κ' 0)] (e : ∀ θ, F.Basis θ (κ' θ)) {β : ℝ}
    (hβ : 0 < β) (hZ : ∀ θ, Summable fun n => Real.exp (-β * (e θ).E n))
    (hpos : 0 < ∑' n, Real.exp (-β * (e 0).E n)) {fr : ℝ → ℝ}
    (hfr : ∀ θ, fr θ = -β⁻¹ * Real.log (∑' n, Real.exp (-β * (e θ).E n))) {p : κ' 0 → ℝ}
    (hp : ∀ n, p n = Real.exp (-β * (e 0).E n) / ∑' n, Real.exp (-β * (e 0).E n))
    (hJ : Summable fun n => p n * ((e 0).cur n n).re) (s : Finset (κ' 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ in 𝓝[≠] (0 : ℝ), (fr θ + fr (-θ) - 2 * fr 0) / θ ^ 2 ≤
      F.k - ∑ n ∈ s, ∑ m ∈ s, (e 0).term p (n, m) + ε := by
  obtain ⟨Jm, hJm⟩ : ∃ Jm : Matrix s s ℂ, Jm = Matrix.of fun n m : s => (e 0).cur n m := ⟨_, rfl⟩
  have hJmH : Jm.IsHermitian := by
    ext n m
    rw [conjTranspose_apply, hJm, of_apply, of_apply]
    exact (e 0).cur_symm m n
  obtain ⟨X, hX⟩ : ∃ X, X = euclid (generator (fun n : s => (e 0).E n) Jm) := ⟨_, rfl⟩
  have hXstar : star X = -X := by
    rw [hX, euclid, ← map_star, star_eq_conjTranspose, generator_conjTranspose _ hJmH, map_neg]
  haveI hc1 : CompleteSpace (EuclideanSpace ℂ s) := FiniteDimensional.complete ℂ _
  haveI hc2 : CompleteSpace (EuclideanSpace ℂ s →L[ℂ] EuclideanSpace ℂ s) :=
    ContinuousLinearMap.instCompleteSpace
  obtain ⟨φ', h1, h2⟩ := rotate_derivatives X (euclid (diagonal fun n : s => ((e 0).E n : ℂ)))
    (euclid Jm) (euclid ((F.k : ℂ) • (1 : Matrix s s ℂ)))
  have hblock : ∀ θ : ℝ, euclid (diagonal fun n : s => ((e 0).E n : ℂ)) + θ • euclid Jm +
      (θ ^ 2 / 2) • euclid ((F.k : ℂ) • (1 : Matrix s s ℂ)) = (e 0).block s θ := fun θ => by
    rw [hJm]
    rfl
  simp only [hblock] at h1
  let Λ : (EuclideanSpace ℂ s →L[ℂ] EuclideanSpace ℂ s) →L[ℝ] ℝ := ∑ n : s, p n • diagRe s n
  have hΛ : ∀ Y, Λ Y = ∑ n : s, p n * diagRe s n Y := by
    intro Y
    simp only [Λ, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, A = fun θ => Λ (NormedSpace.exp (θ • X) * (e 0).block s θ *
    NormedSpace.exp (θ • -X)) := ⟨_, rfl⟩
  have hA1 : ∀ θ, HasDerivAt A (Λ (φ' θ)) θ := fun θ => by
    rw [hA]
    exact Λ.hasFDerivAt.comp_hasDerivAt θ (h1 θ)
  have hA2 := tendsto_second_difference (Eventually.of_forall hA1)
    (Λ.hasFDerivAt.comp_hasDerivAt 0 h2)
  have hval : Λ (X * (X * euclid (diagonal fun n : s => ((e 0).E n : ℂ)) -
      euclid (diagonal fun n : s => ((e 0).E n : ℂ)) * X + euclid Jm) -
      (X * euclid (diagonal fun n : s => ((e 0).E n : ℂ)) -
        euclid (diagonal fun n : s => ((e 0).E n : ℂ)) * X + euclid Jm) * X +
      (X * euclid Jm - euclid Jm * X + euclid ((F.k : ℂ) • (1 : Matrix s s ℂ)))) =
      F.k * ∑ n ∈ s, p n - ∑ n ∈ s, ∑ m ∈ s, (e 0).term p (n, m) := by
    have h3 := sum_generator (fun n : s => (e 0).E n) (fun n : s => p n) F.k hJmH
    rw [hX]
    simp only [euclid, ← map_mul, ← map_sub, ← map_add]
    rw [hΛ]
    simp only [diagRe_euclid]
    rw [h3, Finset.sum_coe_sort s fun n => p n,
      ← Finset.sum_coe_sort s fun n => ∑ m ∈ s, (e 0).term p (n, m)]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_coe_sort s fun m => (e 0).term p (n, m)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hJm]
    rfl
  -- the trial states
  have hunit : ∀ (θ : ℝ) (v w : EuclideanSpace ℂ s), ⟪NormedSpace.exp (θ • -X) v, w⟫_ℂ =
      ⟪v, NormedSpace.exp (θ • X) w⟫_ℂ := by
    intro θ v w
    have h3 : star (NormedSpace.exp (θ • -X)) = NormedSpace.exp (θ • X) := by
      have h4 : θ • -X = (θ : ℂ) • -X := (Complex.coe_smul θ (-X)).symm
      have h5 : θ • X = (θ : ℂ) • X := (Complex.coe_smul θ X).symm
      rw [NormedSpace.star_exp, h4, h5, star_smul, star_neg, hXstar, neg_neg, Complex.star_def,
        Complex.conj_ofReal]
    rw [← h3, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hexp : ∀ θ : ℝ, NormedSpace.exp (θ • X) * NormedSpace.exp (θ • -X) = 1 := fun θ =>
    exp_mul_exp_neg X θ
  have hz : ∀ Y : EuclideanSpace ℂ s →L[ℂ] EuclideanSpace ℂ s, (0 : ℝ) • Y = 0 := fun Y =>
    zero_smul ℝ Y
  have hiso : ∀ (θ : ℝ) (v w : EuclideanSpace ℂ s),
      ⟪NormedSpace.exp (θ • -X) v, NormedSpace.exp (θ • -X) w⟫_ℂ = ⟪v, w⟫_ℂ := by
    intro θ v w
    rw [hunit, ← mul_apply_eq_comp, hexp, one_apply_eq_self]
  obtain ⟨a, ha⟩ : ∃ a : ℝ → κ' 0 → ℝ, a = fun θ n => (F.form θ
    ((e 0).trial s (NormedSpace.exp (θ • -X)) n) ((e 0).trial s (NormedSpace.exp (θ • -X)) n)).re :=
    ⟨_, rfl⟩
  have hin : ∀ θ, ∀ n : s, a θ n = diagRe s n (NormedSpace.exp (θ • X) * (e 0).block s θ *
      NormedSpace.exp (θ • -X)) := by
    intro θ n
    rw [ha, diagRe_apply]
    simp only [Basis.trial, dite_eq_left n.2]
    rw [(e 0).form_comb, hunit, mul_assoc, mul_apply_eq_comp,
      mul_apply_eq_comp]
  have hout : ∀ θ, ∀ n ∉ s, a θ n = (e 0).E n + θ * ((e 0).cur n n).re + θ ^ 2 / 2 * F.k := by
    intro θ n hn
    rw [ha]
    simp only [Basis.trial, dite_eq_right hn]
    have h3 : ⟪(e 0).vec n, (e 0).vec n⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, (e 0).vec.orthonormal.1 n]
      simp
    rw [form_apply, (e 0).q_eig, h3, mul_one, mul_one, Complex.add_re, Complex.add_re,
      Complex.re_ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
    rfl
  have hA0 : ∀ θ, A θ = ∑ n ∈ s, p n * a θ n := by
    intro θ
    rw [hA, ← Finset.sum_coe_sort s]
    simp only [hΛ, hin]
  have ha0 : ∀ n ∈ s, a 0 n = (e 0).E n := by
    intro n hn
    rw [hin 0 ⟨n, hn⟩, ← hblock]
    rw [zero_pow two_ne_zero, zero_div, hz, hz, hz, hz, NormedSpace.exp_zero, one_mul, mul_one,
      add_zero, add_zero]
    rw [diagRe_euclid, diagonal_apply_eq, Complex.ofReal_re]
  -- the sum over all levels
  have hpsum : HasSum p 1 := by
    have h3 := (hZ 0).hasSum.div_const (∑' n, Real.exp (-β * (e 0).E n))
    rw [div_self hpos.ne'] at h3
    exact h3.congr_fun fun n => hp n
  obtain ⟨T₁, hT₁⟩ : ∃ T₁, HasSum (fun n => if n ∈ s then 0 else p n * ((e 0).cur n n).re) T₁ := by
    refine Summable.of_norm_bounded hJ.norm fun n => ?_
    by_cases hn : n ∈ s
    · rw [ite_eq_left hn, norm_zero]
      exact norm_nonneg _
    · rw [ite_eq_right hn]
  have hT₀ : HasSum (fun n => if n ∈ s then 0 else p n) (1 - ∑ n ∈ s, p n) := by
    have h3 : HasSum (fun n => if n ∈ s then p n else 0) (∑ n ∈ s, p n) := by
      have : HasSum (fun n => if n ∈ s then p n else 0) (∑ n ∈ s, if n ∈ s then p n else 0) :=
        hasSum_sum_of_ne_finset_zero fun n hn => ite_eq_right hn
      rwa [Finset.sum_congr rfl fun n hn => ite_eq_left hn] at this
    refine (hpsum.sub h3).congr_fun fun n => ?_
    by_cases hn : n ∈ s <;> simp [hn]
  have hG : ∀ θ, HasSum (fun n => p n * (a θ n - (e 0).E n))
      (A θ - A 0 + θ * T₁ + θ ^ 2 / 2 * F.k * (1 - ∑ n ∈ s, p n)) := by
    intro θ
    have h3 : HasSum (fun n => if n ∈ s then p n * (a θ n - (e 0).E n) else 0) (A θ - A 0) := by
      have : HasSum (fun n => if n ∈ s then p n * (a θ n - (e 0).E n) else 0)
          (∑ n ∈ s, if n ∈ s then p n * (a θ n - (e 0).E n) else 0) :=
        hasSum_sum_of_ne_finset_zero fun n hn => ite_eq_right hn
      rw [Finset.sum_congr rfl fun n hn => ite_eq_left hn] at this
      have h4 : A θ - A 0 = ∑ n ∈ s, p n * (a θ n - (e 0).E n) := by
        rw [hA0, hA0, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [ha0 n hn]
        ring
      rwa [h4]
    refine ((h3.add (hT₁.mul_left θ)).add (hT₀.mul_left (θ ^ 2 / 2 * F.k))).congr_fun fun n => ?_
    by_cases hn : n ∈ s
    · simp [hn]
    · rw [hout θ n hn, ite_eq_right hn, ite_eq_right hn, ite_eq_right hn]
      ring
  have hPB : ∀ θ, fr θ ≤ fr 0 + (A θ - A 0 + θ * T₁ +
      θ ^ 2 / 2 * F.k * (1 - ∑ n ∈ s, p n)) := by
    intro θ
    obtain ⟨c', hc'⟩ := F.exists_form_lower θ
    have h3 := FormCore.peierls_bogoliubov (e θ).vec hβ (hZ θ)
      ((e 0).orthonormal_trial s (hiso θ)) (a := a θ) (E₀ := (e 0).E) (fun n => by
        have h4 := FormCore.expansion_le (F.form θ) (F.form_symm θ) hc' (e θ).vec (e θ).mem
            (e θ).eig
          ((e 0).trial s (NormedSpace.exp (θ • -X)) n)
        rw [ha]
        exact h4) (hZ 0) hpos (by simpa only [← hp] using (hG θ).summable)
    simp only [← hp] at h3
    rw [(hG θ).tsum_eq, ← hfr, ← hfr] at h3
    exact h3
  rw [hval] at hA2
  filter_upwards [hA2.eventually_lt_const (lt_add_of_pos_right _ hε), self_mem_nhdsWithin]
    with θ h3 h4
  have hθ : 0 < θ ^ 2 := by
    have : θ ≠ 0 := h4
    positivity
  rw [div_lt_iff₀ hθ] at h3
  rw [div_le_iff₀ hθ]
  have h5 := hPB θ
  have h6 := hPB (-θ)
  rw [neg_sq] at h6
  nlinarith

end TwistForm

end MazurDual
