/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Theorem2

/-!
# The curvature of a degenerate ground state

Let `P₀` be the projector on the ground states of `H = H(0)` and `R = Q₀ (H - E₀)⁻¹ Q₀` the reduced
resolvent. If `P₀ J P₀ = 0` and `P₀ (K - 2 J R J) P₀ = c P₀`, then all branches of the ground state
have the same curvature `c`, and it is `V` times the stiffness and `V` times the Drude weight at
temperature zero.

For the lowest eigenvalue `E₀(θ)` the change of variables `T = P₀ + θ (Q₀ - R J P₀)` is used. The
form `θ⁻² T† (H(θ) - E₀ - κ θ²) T` converges to `(c / 2 - κ) P₀ + (H - E₀)`, which is positive for
`κ < c / 2` and has a negative diagonal element for `κ > c / 2`.
-/

@[expose] public section

open Matrix Filter Topology
open scoped ComplexOrder

namespace MazurDual

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Expansions to second order -/

/-- Taylor's formula to second order for a function with a second derivative at one point. -/
theorem tendsto_second_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {f₂ : E} (hf : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ f s) (hf₂ : HasDerivAt (deriv f) f₂ 0) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (f t - f 0 - t • deriv f 0)) (𝓝[≠] 0)
      (𝓝 ((1 / 2 : ℝ) • f₂)) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hf
  have hopen : 𝓝[Metric.ball (0 : ℝ) r] 0 = 𝓝 0 :=
    Metric.isOpen_ball.nhdsWithin_eq (Metric.mem_ball_self hr)
  have h1 := Convex.isLittleO_pow_succ_real (n := 1)
    (f := fun t : ℝ => f t - t • deriv f 0 - (t ^ 2 / 2) • f₂)
    (f' := fun t : ℝ => deriv f t - deriv f 0 - t • f₂)
    (convex_ball (0 : ℝ) r) (Metric.mem_ball_self hr) (fun x hx => by
      have h2 := (hasDerivAt_id x).smul_const (deriv f 0)
      have h3 := (((hasDerivAt_id x).pow 2).div_const 2).smul_const f₂
      refine (((hball x hx).hasDerivAt.sub h2).sub h3).hasDerivWithinAt.congr_deriv ?_
      simp) (by
      rw [hopen]
      have h2 := hasDerivAt_iff_isLittleO.1 hf₂
      simpa using h2)
  rw [hopen] at h1
  have h2 := (h1.tendsto_inv_smul_nhds_zero.mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))).add_const ((1 / 2 : ℝ) • f₂)
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  have h3 : (t ^ 2)⁻¹ * (t ^ 2 / 2) = 1 / 2 := by field_simp
  simp only [sub_zero, zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, one_add_one_eq_two]
  rw [← h3, ← smul_smul, ← smul_add]
  congr 1
  abel

section Twist

variable {H : ℝ → Matrix n n ℂ}

theorem tendsto_ofReal_zero : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  simpa using h

theorem IsTwist.tendsto_first (hH : IsTwist H) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (H t - H 0)) (𝓝[≠] 0) (𝓝 (current H)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have h : HasDerivAt (fun θ => H θ i j) (current H i j) 0 :=
    ((hH.2 i j).differentiableAt (by simp)).hasDerivAt
  refine (hasDerivAt_iff_tendsto_slope_zero.1 h).congr fun t => ?_
  rw [zero_add, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_inv]

theorem IsTwist.tendsto_second (hH : IsTwist H) :
    Tendsto (fun t : ℝ => ((t : ℂ) ^ 2)⁻¹ • (H t - H 0 - (t : ℂ) • current H)) (𝓝[≠] 0)
      (𝓝 ((1 / 2 : ℂ) • diamagnetic H)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun θ => H θ i j) s := by
    filter_upwards [hH.eventually_hasDerivAt] with s hs
    exact (hasDerivAt_matrix.1 hs i j).differentiableAt
  have h2 : HasDerivAt (deriv fun θ => H θ i j) (diamagnetic H i j) 0 :=
    hasDerivAt_matrix.1 hH.hasDerivAt_slope i j
  have h3 := tendsto_second_order h1 h2
  have h4 : ((1 / 2 : ℂ) • diamagnetic H) i j = (1 / 2 : ℝ) • diamagnetic H i j := by
    rw [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    norm_num
  rw [h4]
  refine h3.congr fun t => ?_
  rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, Complex.real_smul, Complex.real_smul]
  push_cast
  rfl

theorem IsTwist.tendsto_zero (hH : IsTwist H) : Tendsto H (𝓝[≠] 0) (𝓝 (H 0)) := by
  refine (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_).mono_left nhdsWithin_le_nhds
  exact (hH.2 i j).continuousAt.tendsto

end Twist

/-! ## Positive matrices -/

theorem abs_re_form_le (Y : Matrix n n ℂ) (w : n → ℂ) :
    |(star w ⬝ᵥ Y *ᵥ w).re| ≤ (∑ i, ∑ j, ‖Y i j‖) * ∑ s, ‖w s‖ ^ 2 := by
  have hle : ∀ i, ‖w i‖ ^ 2 ≤ ∑ s, ‖w s‖ ^ 2 := fun i =>
    Finset.single_le_sum (f := fun s => ‖w s‖ ^ 2) (fun s _ => sq_nonneg _) (Finset.mem_univ i)
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, Pi.star_apply, norm_star, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul]
  have h1 : ‖w i‖ * ‖w j‖ ≤ ∑ s, ‖w s‖ ^ 2 := by
    nlinarith [sq_nonneg (‖w i‖ - ‖w j‖), hle i, hle j]
  calc ‖w i‖ * (‖Y i j‖ * ‖w j‖) = ‖Y i j‖ * (‖w i‖ * ‖w j‖) := by ring
    _ ≤ ‖Y i j‖ * ∑ s, ‖w s‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

/-- A Hermitian matrix with small entries does not destroy a positive multiple of the unit
matrix. -/
theorem posSemidef_add_small {Y : Matrix n n ℂ} (hY : Y.IsHermitian) {δ : ℝ}
    (h : ∑ i, ∑ j, ‖Y i j‖ ≤ δ) : ((δ : ℂ) • (1 : Matrix n n ℂ) + Y).PosSemidef := by
  have hherm : ((δ : ℂ) • (1 : Matrix n n ℂ) + Y).IsHermitian := by
    refine IsHermitian.add ?_ hY
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun w => ?_
  have him : (star w ⬝ᵥ ((δ : ℂ) • (1 : Matrix n n ℂ) + Y) *ᵥ w).im = 0 := by
    have h1 : star (star w ⬝ᵥ ((δ : ℂ) • (1 : Matrix n n ℂ) + Y) *ᵥ w) =
        star w ⬝ᵥ ((δ : ℂ) • (1 : Matrix n n ℂ) + Y) *ᵥ w := by
      rw [← star_dotProduct, star_mulVec, hherm.eq, ← dotProduct_mulVec]
    exact Complex.conj_eq_iff_im.1 h1
  have hre : (star w ⬝ᵥ ((δ : ℂ) • (1 : Matrix n n ℂ) + Y) *ᵥ w).re =
      δ * ∑ s, ‖w s‖ ^ 2 + (star w ⬝ᵥ Y *ᵥ w).re := by
    have h1 : star w ⬝ᵥ w = ((∑ s, ‖w s‖ ^ 2 : ℝ) : ℂ) := by
      rw [dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, h1, smul_eq_mul,
      Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
  refine Complex.nonneg_iff.2 ⟨?_, him.symm⟩
  rw [hre]
  have h2 := (abs_le.1 (abs_re_form_le Y w)).1
  have h3 : (∑ i, ∑ j, ‖Y i j‖) * ∑ s, ‖w s‖ ^ 2 ≤ δ * ∑ s, ‖w s‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun s _ => sq_nonneg _)
  linarith

/-- Hermitian matrices that converge to a positive definite one are positive in the end. -/
theorem eventually_posSemidef {α : Type*} {l : Filter α} {G : α → Matrix n n ℂ} {L : Matrix n n ℂ}
    (hG : ∀ a, (G a).IsHermitian) (hlim : Tendsto G l (𝓝 L)) {δ : ℝ} (hδ : 0 < δ)
    (hL : (L - (δ : ℂ) • 1).PosSemidef) : ∀ᶠ a in l, (G a).PosSemidef := by
  have hLh : L.IsHermitian := by
    have h1 : ((δ : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]
    simpa using hL.1.add h1
  have h1 : Tendsto (fun a => ∑ i, ∑ j, ‖(G a - L) i j‖) l (𝓝 0) := by
    have h2 : Tendsto (fun a => ∑ i, ∑ j, ‖(G a - L) i j‖) l (𝓝 (∑ i : n, ∑ j : n, ‖(0 : ℂ)‖)) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => Tendsto.norm ?_
      have h3 := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) j).sub_const (L i j)
      rwa [sub_self] at h3
    simpa using h2
  filter_upwards [h1.eventually_le_const hδ] with a ha
  have h2 := hL.add (posSemidef_add_small ((hG a).sub hLh) ha)
  rwa [← add_assoc, sub_add_cancel, add_sub_cancel] at h2

namespace EigenBasis

variable {H : Matrix n n ℂ} (e : EigenBasis H)

theorem elem_injective {A B : Matrix n n ℂ} (h : e.elem A = e.elem B) : A = B := by
  rw [← e.conj_elem A, h, e.conj_elem]

/-! ## The lowest eigenvalue -/

theorem spectrum_eq : spectrum ℝ H = Set.range e.energy := by
  have h1 : spectrum ℝ (e.elem H) = spectrum ℝ H := by
    obtain ⟨u, hu⟩ := e.isUnit_vec
    have hstar : e.vecᴴ = (↑(u⁻¹) : Matrix n n ℂ) := by
      rw [← e.inv_vec, ← hu, coe_units_inv]
    rw [elem, hstar, ← hu]
    exact spectrum.units_conjugate'
  rw [← h1, elem_self]
  ext r
  rw [← spectrum.algebraMap_mem_iff ℂ, spectrum_diagonal]
  simp only [Complex.coe_algebraMap, Set.mem_range, Complex.ofReal_inj]

theorem groundEnergy_eq {a : n} (ha : ∀ j, e.energy a ≤ e.energy j) :
    groundEnergy H = e.energy a := by
  rw [groundEnergy, e.spectrum_eq]
  refine IsLeast.csInf_eq ⟨⟨a, rfl⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact ha j

theorem elem_sub_smul (x : ℝ) : e.elem (H - (x : ℂ) • 1) =
    diagonal fun i => ((e.energy i - x : ℝ) : ℂ) := by
  rw [elem_sub, elem_self, elem_smul, elem_one]
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

include e in
/-- The lowest eigenvalue is at least `x` exactly if `H - x` is positive. -/
theorem posSemidef_sub_iff [Nonempty n] (x : ℝ) :
    (H - (x : ℂ) • 1).PosSemidef ↔ x ≤ groundEnergy H := by
  obtain ⟨a, ha⟩ := Finite.exists_min e.energy
  rw [e.groundEnergy_eq ha]
  constructor
  · intro h
    have h1 := (h.conjTranspose_mul_mul_same e.vec).diag_nonneg (i := a)
    have h2 : (e.vecᴴ * (H - (x : ℂ) • 1) * e.vec) a a = ((e.energy a - x : ℝ) : ℂ) := by
      have h3 := congrFun (congrFun (e.elem_sub_smul x) a) a
      rwa [diagonal_apply_eq] at h3
    rw [h2, Complex.zero_le_real] at h1
    linarith
  · intro h
    rw [← e.conj_elem (H - (x : ℂ) • 1), e.elem_sub_smul]
    refine PosSemidef.mul_mul_conjTranspose_same (PosSemidef.diagonal fun i => ?_) _
    rw [Pi.zero_apply, Complex.zero_le_real]
    linarith [ha i]

/-! ## The ground-state projector and the reduced resolvent -/

/-- The projector `P₀` on the ground states. -/
noncomputable def groundProj : Matrix n n ℂ :=
  e.vec * diagonal (fun i => if ∀ j, e.energy i ≤ e.energy j then 1 else 0) * e.vecᴴ

/-- The reduced resolvent `Q₀ (H - E₀)⁻¹ Q₀` with `Q₀ = 1 - P₀`. -/
noncomputable def reducedResolvent : Matrix n n ℂ :=
  e.vec * diagonal (fun i => if ∀ j, e.energy i ≤ e.energy j then 0 else
    ((e.energy i - groundEnergy H : ℝ) : ℂ)⁻¹) * e.vecᴴ

theorem elem_groundProj : e.elem e.groundProj =
    diagonal fun i => if ∀ j, e.energy i ≤ e.energy j then 1 else 0 := by
  rw [groundProj, elem_conj]

theorem elem_reducedResolvent : e.elem e.reducedResolvent =
    diagonal fun i => if ∀ j, e.energy i ≤ e.energy j then 0 else
      ((e.energy i - groundEnergy H : ℝ) : ℂ)⁻¹ := by
  rw [reducedResolvent, elem_conj]

theorem energy_eq_of_ground {i : n} (hi : ∀ j, e.energy i ≤ e.energy j) :
    e.energy i = groundEnergy H := (e.groundEnergy_eq hi).symm

theorem lt_energy_of_not_ground {i : n} (hi : ¬ ∀ j, e.energy i ≤ e.energy j) :
    groundEnergy H < e.energy i := by
  have : Nonempty n := ⟨i⟩
  obtain ⟨a, ha⟩ := Finite.exists_min e.energy
  rw [e.groundEnergy_eq ha]
  refine lt_of_le_of_ne (ha i) fun h => hi fun j => ?_
  rw [← h]
  exact ha j

/-- The relations between `P₀`, `R` and `H - E₀`. They say that `R` is the inverse of `H - E₀` on
the range of `Q₀` and zero on the ground states. -/
theorem ground_relations :
    e.groundProj * e.groundProj = e.groundProj ∧
    e.groundProjᴴ = e.groundProj ∧ e.reducedResolventᴴ = e.reducedResolvent ∧
    e.groundProj * e.reducedResolvent = 0 ∧ e.reducedResolvent * e.groundProj = 0 ∧
    e.groundProj * (H - (groundEnergy H : ℂ) • 1) = 0 ∧
    (H - (groundEnergy H : ℂ) • 1) * e.groundProj = 0 ∧
    e.reducedResolvent * (H - (groundEnergy H : ℂ) • 1) = 1 - e.groundProj ∧
    (H - (groundEnergy H : ℂ) • 1) * e.reducedResolvent = 1 - e.groundProj := by
  have h0 : ∀ i, (∀ j, e.energy i ≤ e.energy j) → e.energy i - groundEnergy H = 0 := fun i hi =>
    sub_eq_zero.2 (e.energy_eq_of_ground hi)
  have h1 : ∀ i, (¬ ∀ j, e.energy i ≤ e.energy j) →
      ((e.energy i - groundEnergy H : ℝ) : ℂ) ≠ 0 := fun i hi =>
    Complex.ofReal_ne_zero.2 (sub_pos.2 (e.lt_energy_of_not_ground hi)).ne'
  have h2 : (1 : Matrix n n ℂ) = diagonal fun _ => 1 := diagonal_one.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply e.elem_injective <;>
    simp only [elem_mul, elem_sub_smul, elem_groundProj, elem_reducedResolvent, elem_conjTranspose,
      diagonal_mul_diagonal, diagonal_conjTranspose]
  · congr 1; funext i; split_ifs <;> simp
  · congr 1; funext i; simp only [Pi.star_apply]; split_ifs <;> simp
  · congr 1; funext i; simp only [Pi.star_apply]; split_ifs <;> simp
  · rw [elem, mul_zero, zero_mul, ← diagonal_zero]; congr 1; funext i; split_ifs <;> simp
  · rw [elem, mul_zero, zero_mul, ← diagonal_zero]; congr 1; funext i; split_ifs <;> simp
  · rw [elem, mul_zero, zero_mul, ← diagonal_zero]; congr 1; funext i
    split_ifs with h
    · rw [h0 i h]; simp
    · simp
  · rw [elem, mul_zero, zero_mul, ← diagonal_zero]; congr 1; funext i
    split_ifs with h
    · rw [h0 i h]; simp
    · simp
  · rw [elem_sub, elem_one, elem_groundProj, h2, diagonal_sub]; congr 1; funext i
    split_ifs with h
    · simp
    · rw [inv_mul_cancel₀ (h1 i h), sub_zero]
  · rw [elem_sub, elem_one, elem_groundProj, h2, diagonal_sub]; congr 1; funext i
    split_ifs with h
    · simp
    · rw [mul_inv_cancel₀ (h1 i h), sub_zero]

end EigenBasis

/-! ## The change of variables -/

section Scaling

variable {P R J K M : Matrix n n ℂ}

/-- `T = P₀ + t (Q₀ - R J P₀)`. -/
def scaling (P R J : Matrix n n ℂ) (t : ℂ) : Matrix n n ℂ := P + t • (1 - P - R * J * P)

/-- For `t ≠ 0` the change of variables is invertible. -/
theorem scaling_mul_inv (hPP : P * P = P) (hPR : P * R = 0) {t : ℂ} (ht : t ≠ 0) :
    scaling P R J t * (P + t⁻¹ • (1 - P) + R * J * P) = 1 := by
  have h1 : (1 - P - R * J * P) * P = -(R * J * P) := by
    rw [sub_mul, sub_mul, one_mul, hPP, sub_self, zero_sub, mul_assoc _ P P, hPP]
  have h2 : (1 - P - R * J * P) * (1 - P) = 1 - P := by
    rw [mul_sub, mul_one, h1]
    abel
  have h3 : P * (R * J * P) = 0 := by
    rw [← mul_assoc, ← mul_assoc, hPR, zero_mul, zero_mul]
  have h4 : (1 - P - R * J * P) * (R * J * P) = R * J * P := by
    rw [sub_mul, sub_mul, one_mul, h3, mul_assoc (R * J) P, h3, mul_zero, sub_zero, sub_zero]
  have h5 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPP, sub_self]
  rw [scaling, add_mul, mul_add, mul_add, mul_smul_comm, hPP, h5, h3, smul_mul_assoc, mul_add,
    mul_add, h1, mul_smul_comm, h2, h4, smul_add, smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul,
    smul_neg, smul_zero]
  abel

theorem scaling_expand (P X Y N : Matrix n n ℂ) (t : ℂ) : (P + t • Y) * N * (P + t • X) =
    P * N * P + t • (Y * N * P) + t • (P * N * X) + t ^ 2 • (Y * N * X) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, pow_two]
  abel

/-- The rescaled form, written with the difference quotients of first and second order. -/
theorem scaling_form (hPM : P * M = 0) (hMP : M * P = 0) (hJ : P * J * P = 0)
    (X Y D : Matrix n n ℂ) {t : ℂ} (ht : t ≠ 0) :
    (t ^ 2)⁻¹ • ((P + t • Y) * (M + D) * (P + t • X)) =
      P * ((t ^ 2)⁻¹ • (D - t • J)) * P + Y * (t⁻¹ • D) * P + P * (t⁻¹ • D) * X +
        Y * (M + D) * X := by
  have h1 : P * (M + D) = P * D := by rw [mul_add, hPM, zero_add]
  have h2 : Y * (M + D) * P = Y * D * P := by
    rw [mul_add, add_mul, mul_assoc Y M P, hMP, mul_zero, zero_add]
  have h3 : P * (D - t • J) * P = P * D * P := by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hJ, smul_zero, sub_zero]
  have h4 : (t ^ 2)⁻¹ * t = t⁻¹ := by field_simp
  have h5 : (t ^ 2)⁻¹ * t ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 ht)
  rw [scaling_expand, h1, h2, smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, h4, h5,
    one_smul, mul_smul_comm, smul_mul_assoc, h3, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc]

/-- The limit of the rescaled form. -/
theorem scaling_limit (hMP : M * P = 0) (hPM : P * M = 0) (hRM : R * M = 1 - P)
    (hMR : M * R = 1 - P) (hJ : P * J * P = 0) :
    P * ((1 / 2 : ℂ) • K) * P + (1 - P - P * J * R) * J * P + P * J * (1 - P - R * J * P) +
        (1 - P - P * J * R) * M * (1 - P - R * J * P) =
      (1 / 2 : ℂ) • (P * (K - (2 : ℂ) • (J * R * J)) * P) + M := by
  have h1 : M * (1 - P - R * J * P) = M - J * P := by
    have h : M * (R * J * P) = J * P := by
      rw [← mul_assoc, ← mul_assoc, hMR, sub_mul, sub_mul, one_mul, hJ, sub_zero]
    rw [mul_sub, mul_sub, mul_one, hMP, sub_zero, h]
  have h2 : (1 - P - P * J * R) * M = M - P * J := by
    have h : P * J * R * M = P * J := by
      rw [mul_assoc, hRM, mul_sub, mul_one, hJ, sub_zero]
    rw [sub_mul, sub_mul, one_mul, hPM, sub_zero, h]
  have h3 : (1 - P - P * J * R) * J * P = J * P - P * J * R * J * P := by
    rw [sub_mul, sub_mul, sub_mul, sub_mul, one_mul, hJ, sub_zero]
  have h4 : P * J * (1 - P - R * J * P) = P * J - P * J * R * J * P := by
    rw [mul_sub, mul_sub, mul_one, hJ, sub_zero]
    simp only [mul_assoc]
  have h5 : (1 - P - P * J * R) * M * (1 - P - R * J * P) =
      M - J * P - P * J + P * J * R * J * P := by
    rw [mul_assoc, h1, mul_sub, h2, ← mul_assoc, h3]
    abel
  have h6 : P * (K - (2 : ℂ) • (J * R * J)) * P =
      P * K * P - (2 : ℂ) • (P * J * R * J * P) := by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    simp only [mul_assoc]
  have h7 : (1 / 2 : ℂ) * 2 = 1 := by norm_num
  rw [h3, h4, h5, h6, smul_sub, smul_smul, h7, one_smul, mul_smul_comm, smul_mul_assoc]
  abel

end Scaling

/-! ## The curvature of the lowest eigenvalue -/

section Curvature

variable [Nonempty n] {H : ℝ → Matrix n n ℂ} {c : ℝ}

/-- The form `θ⁻² T† (H(θ) - E₀ - κ θ²) T`. -/
noncomputable def scaledForm (H : ℝ → Matrix n n ℂ) (e : EigenBasis (H 0)) (κ θ : ℝ) :
    Matrix n n ℂ :=
  ((θ : ℂ) ^ 2)⁻¹ • ((scaling e.groundProj e.reducedResolvent (current H) θ)ᴴ *
    (H θ - ((groundEnergy (H 0) + κ * θ ^ 2 : ℝ) : ℂ) • 1) *
      scaling e.groundProj e.reducedResolvent (current H) θ)

theorem scaledForm_isHermitian (hH : IsTwist H) (e : EigenBasis (H 0)) (κ θ : ℝ) :
    (scaledForm H e κ θ).IsHermitian := by
  have h1 : (H θ - ((groundEnergy (H 0) + κ * θ ^ 2 : ℝ) : ℂ) • 1).IsHermitian := by
    refine (hH.1 θ).sub ?_
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]
  have h2 := isHermitian_conjTranspose_mul_mul
    (scaling e.groundProj e.reducedResolvent (current H) θ) h1
  rw [scaledForm, IsHermitian, conjTranspose_smul, h2.eq, RCLike.star_def, map_inv₀, map_pow,
    Complex.conj_ofReal]

/-- The rescaled form is positive exactly if the lowest eigenvalue is at least `E₀ + κ θ²`. -/
theorem posSemidef_scaledForm_iff (hH : IsTwist H) (e : EigenBasis (H 0)) (κ : ℝ) {θ : ℝ}
    (hθ : θ ≠ 0) :
    (scaledForm H e κ θ).PosSemidef ↔ groundEnergy (H 0) + κ * θ ^ 2 ≤ groundEnergy (H θ) := by
  obtain ⟨hPP, -, -, hPR, -⟩ := e.ground_relations
  have hθ' : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hθ
  have hsq : 0 < θ ^ 2 := by positivity
  rw [← (EigenBasis.ofHermitian (hH.1 θ)).posSemidef_sub_iff]
  constructor
  · intro h
    have hinv := scaling_mul_inv (J := current H) hPP hPR hθ'
    have h1 : (0 : ℂ) ≤ ((θ ^ 2 : ℝ) : ℂ) := Complex.zero_le_real.2 hsq.le
    have h2 := (h.smul h1).conjTranspose_mul_mul_same (e.groundProj +
      (θ : ℂ)⁻¹ • (1 - e.groundProj) + e.reducedResolvent * current H * e.groundProj)
    rw [scaledForm, smul_smul, Complex.ofReal_pow, mul_inv_cancel₀ (pow_ne_zero 2 hθ'),
      one_smul] at h2
    generalize scaling e.groundProj e.reducedResolvent (current H) θ = T at h2 hinv
    generalize e.groundProj + (θ : ℂ)⁻¹ • (1 - e.groundProj) +
      e.reducedResolvent * current H * e.groundProj = T' at h2 hinv
    have hinv' : T'ᴴ * Tᴴ = 1 := by rw [← conjTranspose_mul, hinv, conjTranspose_one]
    have h3 : ∀ A : Matrix n n ℂ, T'ᴴ * (Tᴴ * A * T) * T' = A := fun A => by
      calc T'ᴴ * (Tᴴ * A * T) * T' = (T'ᴴ * Tᴴ) * A * (T * T') := by simp only [mul_assoc]
        _ = A := by rw [hinv, hinv', one_mul, mul_one]
    rwa [h3] at h2
  · intro h
    have h1 : (0 : ℂ) ≤ ((θ : ℂ) ^ 2)⁻¹ := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.zero_le_real]
      exact (inv_pos.2 hsq).le
    exact (h.conjTranspose_mul_mul_same _).smul h1

/-- The limit of the rescaled form for `θ → 0`. -/
theorem tendsto_scaledForm (hH : IsTwist H) (e : EigenBasis (H 0))
    (hJ : e.groundProj * current H * e.groundProj = 0)
    (hK : e.groundProj * (diamagnetic H -
      (2 : ℂ) • (current H * e.reducedResolvent * current H)) * e.groundProj =
        (c : ℂ) • e.groundProj) (κ : ℝ) :
    Tendsto (scaledForm H e κ) (𝓝[≠] 0) (𝓝 (((c / 2 - κ : ℝ) : ℂ) • e.groundProj +
      (H 0 - (groundEnergy (H 0) : ℂ) • 1))) := by
  obtain ⟨hPP, hPh, hRh, -, -, hPM, hMP, hRM, hMR⟩ := e.ground_relations
  have hJh := hH.current_isHermitian
  have ht := tendsto_ofReal_zero
  have hT : ∀ θ : ℝ, (scaling e.groundProj e.reducedResolvent (current H) θ)ᴴ =
      e.groundProj + (θ : ℂ) • (1 - e.groundProj -
        e.groundProj * current H * e.reducedResolvent) := fun θ => by
    rw [scaling, conjTranspose_add, conjTranspose_smul, conjTranspose_sub, conjTranspose_sub,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_one, hPh, hRh, hJh.eq, RCLike.star_def,
      Complex.conj_ofReal, mul_assoc]
  have hD : Tendsto (fun θ : ℝ => H θ - H 0) (𝓝[≠] 0) (𝓝 0) := by
    have h := hH.tendsto_zero.sub_const (H 0)
    rwa [sub_self] at h
  have hlim := scaling_limit (K := diamagnetic H) hMP hPM hRM hMR hJ
  rw [hK, smul_smul] at hlim
  generalize hP : e.groundProj = P at *
  generalize hR : e.reducedResolvent = R at *
  -- the form without the term `κ θ²`
  have h1 : Tendsto (fun θ : ℝ => ((θ : ℂ) ^ 2)⁻¹ • ((P + (θ : ℂ) • (1 - P - P * current H * R)) *
      (H 0 - (groundEnergy (H 0) : ℂ) • 1 + (H θ - H 0)) *
        (P + (θ : ℂ) • (1 - P - R * current H * P)))) (𝓝[≠] 0)
      (𝓝 (((1 / 2 : ℂ) * c) • P + (H 0 - (groundEnergy (H 0) : ℂ) • 1))) := by
    rw [← hlim]
    have h2 := ((tendsto_const_nhds (x := P)).mul hH.tendsto_second).mul_const P
    have h3 := ((tendsto_const_nhds (x := 1 - P - P * current H * R)).mul
      hH.tendsto_first).mul_const P
    have h4 := ((tendsto_const_nhds (x := P)).mul hH.tendsto_first).mul_const
      (1 - P - R * current H * P)
    have h5 := ((tendsto_const_nhds (x := 1 - P - P * current H * R)).mul
      (hD.const_add (H 0 - (groundEnergy (H 0) : ℂ) • 1))).mul_const (1 - P - R * current H * P)
    rw [add_zero] at h5
    refine (((h2.add h3).add h4).add h5).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact (scaling_form hPM hMP hJ _ _ _ (Complex.ofReal_ne_zero.2 hθ)).symm
  -- the term `κ θ²`
  have h2 : Tendsto (fun θ : ℝ => (κ : ℂ) • ((P + (θ : ℂ) • (1 - P - P * current H * R)) *
      (P + (θ : ℂ) • (1 - P - R * current H * P)))) (𝓝[≠] 0) (𝓝 ((κ : ℂ) • P)) := by
    have h3 := ((ht.smul_const (1 - P - P * current H * R)).const_add P).mul
      ((ht.smul_const (1 - P - R * current H * P)).const_add P)
    rw [zero_smul, zero_smul, add_zero, hPP] at h3
    exact h3.const_smul (κ : ℂ)
  have h3 := h1.sub h2
  have h4 : ((1 / 2 : ℂ) * c) • P + (H 0 - (groundEnergy (H 0) : ℂ) • 1) - (κ : ℂ) • P =
      ((c / 2 - κ : ℝ) : ℂ) • P + (H 0 - (groundEnergy (H 0) : ℂ) • 1) := by
    have h5 : ((c / 2 - κ : ℝ) : ℂ) = (1 / 2 : ℂ) * c - κ := by
      push_cast
      ring
    rw [h5, sub_smul]
    abel
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ' : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hθ
  have h5 : H θ - ((groundEnergy (H 0) + κ * θ ^ 2 : ℝ) : ℂ) • 1 =
      (H 0 - (groundEnergy (H 0) : ℂ) • 1 + (H θ - H 0)) - ((κ : ℂ) * (θ : ℂ) ^ 2) • 1 := by
    push_cast
    rw [add_smul]
    abel
  have h6 : ((θ : ℂ) ^ 2)⁻¹ * ((κ : ℂ) * (θ : ℂ) ^ 2) = κ := by field_simp
  rw [scaledForm, hP, hR, hT, scaling, h5]
  generalize P + (θ : ℂ) • (1 - P - P * current H * R) = A
  generalize P + (θ : ℂ) • (1 - P - R * current H * P) = B
  rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, smul_sub, smul_smul, h6]

/-- **The lowest eigenvalue to second order.** It is `E₀ + c θ² / 2 + o(θ²)`. -/
theorem tendsto_groundEnergy (hH : IsTwist H) (e : EigenBasis (H 0))
    (hJ : e.groundProj * current H * e.groundProj = 0)
    (hK : e.groundProj * (diamagnetic H -
      (2 : ℂ) • (current H * e.reducedResolvent * current H)) * e.groundProj =
        (c : ℂ) • e.groundProj) :
    Tendsto (fun θ => (groundEnergy (H θ) - groundEnergy (H 0)) / θ ^ 2) (𝓝[≠] 0)
      (𝓝 (c / 2)) := by
  have helem : ∀ κ : ℝ, e.elem (((c / 2 - κ : ℝ) : ℂ) • e.groundProj +
      (H 0 - (groundEnergy (H 0) : ℂ) • 1)) = diagonal fun i =>
        ((if ∀ j, e.energy i ≤ e.energy j then c / 2 - κ else
          e.energy i - groundEnergy (H 0) : ℝ) : ℂ) := by
    intro κ
    rw [e.elem_add, e.elem_smul, e.elem_groundProj, e.elem_sub_smul, ← diagonal_smul, diagonal_add]
    congr 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · rw [e.energy_eq_of_ground h]
      simp
    · simp
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨κ, hκ1, hκ2⟩ := exists_between ha
    have hlim := tendsto_scaledForm hH e hJ hK κ
    let g : n → ℝ := fun i => if ∀ j, e.energy i ≤ e.energy j then c / 2 - κ else
      e.energy i - groundEnergy (H 0)
    obtain ⟨m, hm⟩ := Finite.exists_min g
    have hgm : 0 < g m := by
      simp only [g]
      split_ifs with h
      · exact sub_pos.2 hκ2
      · exact sub_pos.2 (e.lt_energy_of_not_ground h)
    have hL : (((c / 2 - κ : ℝ) : ℂ) • e.groundProj + (H 0 - (groundEnergy (H 0) : ℂ) • 1) -
        (g m : ℂ) • 1).PosSemidef := by
      rw [← e.conj_elem (_ - (g m : ℂ) • 1), e.elem_sub, helem, e.elem_smul, e.elem_one,
        ← diagonal_one, ← diagonal_smul, diagonal_sub]
      refine PosSemidef.mul_mul_conjTranspose_same (PosSemidef.diagonal fun i => ?_) _
      rw [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, mul_one, ← Complex.ofReal_sub,
        Complex.zero_le_real]
      exact sub_nonneg.2 (hm i)
    filter_upwards [eventually_posSemidef (scaledForm_isHermitian hH e κ) hlim hgm hL,
      self_mem_nhdsWithin] with θ h1 hθ
    have hθ' : θ ≠ 0 := hθ
    have h2 := (posSemidef_scaledForm_iff hH e κ hθ').1 h1
    refine hκ1.trans_le ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  · obtain ⟨κ, hκ1, hκ2⟩ := exists_between hb
    obtain ⟨a, ha⟩ := Finite.exists_min e.energy
    have hcont : Continuous fun A : Matrix n n ℂ => (e.elem A a a).re := by
      have h1 : Continuous fun A : Matrix n n ℂ => e.elem A := by
        unfold EigenBasis.elem
        fun_prop
      exact Complex.continuous_re.comp ((continuous_apply a).comp ((continuous_apply a).comp h1))
    have hlim := (hcont.tendsto _).comp (tendsto_scaledForm hH e hJ hK κ)
    rw [helem, diagonal_apply_eq, ite_eq_left ha, Complex.ofReal_re] at hlim
    filter_upwards [hlim.eventually_lt_const (sub_neg.2 hκ1), self_mem_nhdsWithin] with θ h1 hθ
    have hθ' : θ ≠ 0 := hθ
    by_contra h2
    have h3 : κ ≤ (groundEnergy (H θ) - groundEnergy (H 0)) / θ ^ 2 := hκ2.le.trans (not_lt.1 h2)
    rw [le_div_iff₀ (by positivity)] at h3
    have h4 := (posSemidef_scaledForm_iff hH e κ hθ').2 (by linarith)
    have h5 := (h4.conjTranspose_mul_mul_same e.vec).diag_nonneg (i := a)
    have h6 := (Complex.nonneg_iff.1 h5).1
    exact absurd h1 (not_lt.2 h6)

end Curvature

/-! ## The stiffness and the Drude weight -/

namespace EigenBasis

variable {H J K : Matrix n n ℂ} (e : EigenBasis H) {c : ℝ}

/-- The reduced resolvent in the eigenbasis. -/
noncomputable def gapInv (i : n) : ℝ :=
  if ∀ j, e.energy i ≤ e.energy j then 0 else (e.energy i - groundEnergy H)⁻¹

theorem groundProb_eq_zero {i : n} (hi : ¬ ∀ j, e.energy i ≤ e.energy j) : e.groundProb i = 0 := by
  rw [groundProb, ite_eq_right hi]

theorem elem_eq_zero_of_ground (hJ : e.groundProj * J * e.groundProj = 0) {i j : n}
    (hi : ∀ k, e.energy i ≤ e.energy k) (hj : ∀ k, e.energy j ≤ e.energy k) :
    e.elem J i j = 0 := by
  have h := congrFun (congrFun (congrArg e.elem hJ) i) j
  rw [elem_mul, elem_mul, elem_groundProj, mul_diagonal, diagonal_mul, ite_eq_left hi,
    ite_eq_left hj, one_mul, mul_one, elem, elem, mul_zero, zero_mul, Matrix.zero_apply] at h
  exact h

theorem fluctuation_eq_zero (hJ : e.groundProj * J * e.groundProj = 0) :
    e.fluctuation e.groundProb J = 0 := by
  have h1 : ∀ i, ∀ j, (if e.energy i = e.energy j then
      e.groundProb i * ‖e.elem J i j‖ ^ 2 else 0) = 0 := by
    intro i j
    split_ifs with h
    · by_cases hi : ∀ k, e.energy i ≤ e.energy k
      · rw [e.elem_eq_zero_of_ground hJ hi fun k => h ▸ hi k]
        simp
      · rw [e.groundProb_eq_zero hi, zero_mul]
    · rfl
  have h2 : ∀ i, e.groundProb i * (e.elem J i i).re = 0 := by
    intro i
    by_cases hi : ∀ k, e.energy i ≤ e.energy k
    · rw [e.elem_eq_zero_of_ground hJ hi hi, Complex.zero_re, mul_zero]
    · rw [e.groundProb_eq_zero hi, zero_mul]
  rw [fluctuation]
  simp [h1, h2]

/-- The spectral weight at temperature zero as a sum over the ground states. -/
theorem regularWeight_groundProb (V : ℝ) (hJ : J.IsHermitian) :
    e.regularWeight V e.groundProb J =
      V⁻¹ * (2 * ∑ i, e.groundProb i * ∑ j, e.gapInv j * ‖e.elem J i j‖ ^ 2) := by
  have hsymm : ∀ i j, ‖e.elem J i j‖ = ‖e.elem J j i‖ := fun i j => by
    rw [← (e.elem_isHermitian hJ).apply i j, norm_star]
  have hterm : ∀ i j, (if e.energy i = e.energy j then 0 else
      (e.groundProb i - e.groundProb j) / (e.energy j - e.energy i) * ‖e.elem J i j‖ ^ 2) =
        e.groundProb i * (e.gapInv j * ‖e.elem J i j‖ ^ 2) +
          e.groundProb j * (e.gapInv i * ‖e.elem J j i‖ ^ 2) := by
    intro i j
    rw [hsymm j i, gapInv, gapInv]
    by_cases hi : ∀ k, e.energy i ≤ e.energy k <;> by_cases hj : ∀ k, e.energy j ≤ e.energy k
    · rw [ite_eq_left hi, ite_eq_left hj, ite_eq_left (le_antisymm (hi j) (hj i))]
      simp
    · have h := e.lt_energy_of_not_ground hj
      rw [ite_eq_left hi, ite_eq_right hj, e.groundProb_eq_zero hj, e.energy_eq_of_ground hi,
        ite_eq_right h.ne]
      ring
    · have h := e.lt_energy_of_not_ground hi
      rw [ite_eq_right hi, ite_eq_left hj, e.groundProb_eq_zero hi, e.energy_eq_of_ground hj,
        ite_eq_right h.ne', zero_sub, ← neg_sub (e.energy i), neg_div_neg_eq]
      ring
    · rw [e.groundProb_eq_zero hi, e.groundProb_eq_zero hj]
      simp
  rw [regularWeight]
  congr 1
  simp only [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => e.groundProb j * (e.gapInv i * ‖e.elem J j i‖ ^ 2)),
    ← two_mul]
  simp only [Finset.mul_sum]

theorem curvature_elem (hJh : J.IsHermitian)
    (hK : e.groundProj * (K - (2 : ℂ) • (J * e.reducedResolvent * J)) * e.groundProj =
      (c : ℂ) • e.groundProj) {i : n} (hi : ∀ j, e.energy i ≤ e.energy j) :
    (e.elem K i i).re - 2 * ∑ j, e.gapInv j * ‖e.elem J i j‖ ^ 2 = c := by
  have h1 : e.elem (J * e.reducedResolvent * J) i i =
      ((∑ j, e.gapInv j * ‖e.elem J i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [elem_mul, elem_mul, elem_reducedResolvent, mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : e.elem J i j * e.elem J j i = ((‖e.elem J i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [← (e.elem_isHermitian hJh).apply j i, RCLike.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    rw [mul_diagonal, mul_right_comm, h2, gapInv]
    split_ifs
    · simp
    · push_cast
      ring
  have h := congrFun (congrFun (congrArg e.elem hK) i) i
  rw [elem_mul, elem_mul, elem_groundProj, mul_diagonal, diagonal_mul, elem_smul, elem_groundProj,
    Matrix.smul_apply, diagonal_apply_eq, ite_eq_left hi, one_mul, mul_one, smul_eq_mul, mul_one,
    elem_sub, elem_smul, Matrix.sub_apply, Matrix.smul_apply, h1, smul_eq_mul] at h
  have h3 := congrArg Complex.re h
  rw [Complex.sub_re, Complex.ofReal_re, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_mul, Complex.ofReal_re] at h3
  exact h3

theorem drude_ground_eq [Nonempty n] (V : ℝ) (hJh : J.IsHermitian)
    (hK : e.groundProj * (K - (2 : ℂ) • (J * e.reducedResolvent * J)) * e.groundProj =
      (c : ℂ) • e.groundProj) :
    V⁻¹ * (expect e.groundState K).re - e.regularWeight V e.groundProb J = V⁻¹ * c := by
  have h1 : ∀ i, e.groundProb i * (e.elem K i i).re -
      2 * (e.groundProb i * ∑ j, e.gapInv j * ‖e.elem J i j‖ ^ 2) = e.groundProb i * c := by
    intro i
    by_cases hi : ∀ j, e.energy i ≤ e.energy j
    · rw [← e.curvature_elem hJh hK hi]
      ring
    · rw [e.groundProb_eq_zero hi]
      ring
  rw [e.regularWeight_groundProb V hJh, ← mul_sub, e.expect_eq e.elem_groundState, Complex.re_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [Complex.re_ofReal_mul, h1]
  rw [← Finset.sum_mul, e.sum_groundProb, one_mul]

end EigenBasis

/-- **A degenerate ground state whose branches share one curvature.** If `P₀ J P₀ = 0` and
`P₀ (K - 2 J Q₀ (H - E₀)⁻¹ Q₀ J) P₀ = c P₀`, then the stiffness and the Drude weight at temperature
zero are both `c / V`. The lowest eigenvalue is `E₀ + c θ² / 2 + o(θ²)`, and wherever its second
derivative at `θ = 0` exists, it is `c`. -/
theorem degenerate_ground_state [Nonempty n] {H : ℝ → Matrix n n ℂ} (hH : IsTwist H)
    (e : EigenBasis (H 0)) {V c : ℝ} (hV : 0 < V)
    (hJ : e.groundProj * current H * e.groundProj = 0)
    (hK : e.groundProj * (diamagnetic H -
      (2 : ℂ) • (current H * e.reducedResolvent * current H)) * e.groundProj =
        (c : ℂ) • e.groundProj) :
    stiffnessZero V H = ((V⁻¹ * c : ℝ) : EReal) ∧
    e.drudeZero V (current H) (diamagnetic H) = V⁻¹ * c ∧
    Tendsto (fun θ => (groundEnergy (H θ) - groundEnergy (H 0)) / θ ^ 2) (𝓝[≠] 0) (𝓝 (c / 2)) ∧
    ((∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun θ => groundEnergy (H θ)) s) →
      DifferentiableAt ℝ (deriv fun θ => groundEnergy (H θ)) 0 →
        deriv (deriv fun θ => groundEnergy (H θ)) 0 = c) := by
  have hval := e.drude_ground_eq V hH.current_isHermitian hK
  have hlim := tendsto_groundEnergy hH e hJ hK
  refine ⟨?_, ?_, hlim, fun h1 h2 => ?_⟩
  · have h := tendsto_stiffness hH e hV
    rw [ite_eq_left (e.fluctuation_eq_zero hJ), hval] at h
    exact h.limUnder_eq
  · rw [← hval]
    exact (e.tendsto_drude V (current H) (diamagnetic H)).limUnder_eq
  · let f : ℝ → ℝ := fun θ => groundEnergy (H θ)
    have h3 := tendsto_second_order h1 h2.hasDerivAt
    have h4 : Tendsto (fun θ : ℝ => θ⁻¹ * deriv f 0) (𝓝[≠] 0)
        (𝓝 (c / 2 - (1 / 2 : ℝ) • deriv (deriv f) 0)) := by
      refine (hlim.sub h3).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      have hθ' : θ ≠ 0 := hθ
      simp only [smul_eq_mul, f]
      field_simp
      ring
    have h5 : deriv f 0 = 0 := by
      have h6 : Tendsto (fun θ : ℝ => θ) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have h7 := h6.mul h4
      rw [zero_mul] at h7
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h7
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      have hθ' : θ ≠ 0 := hθ
      rw [mul_inv_cancel_left₀ hθ']
    rw [h5] at h4
    simp only [mul_zero, smul_eq_mul] at h4
    have h8 := tendsto_nhds_unique h4 tendsto_const_nhds
    change deriv (deriv f) 0 = c
    linarith

end MazurDual
