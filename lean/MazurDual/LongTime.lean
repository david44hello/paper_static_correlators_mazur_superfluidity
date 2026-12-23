/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Theorem2

/-!
# The plateau as a long-time average, and a ground state with two branches

The plateau of the current correlations is the average of `(β / V) ⟨δJ(t) δJ⟩` over long times. If
the current fluctuates inside the ground-state mixture, the plateau grows in proportion to `β`.
The family `H(θ) = diag(0, θ²)` shows that the stiffness at temperature zero can differ from the
curvature of the lowest eigenvalue.
-/

@[expose] public section

open Matrix Filter Topology

namespace MazurDual

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The long-time average -/

/-- The operator `A(t) = exp (i t H) A exp (-i t H)` in the Heisenberg picture. -/
noncomputable def heisenberg (H A : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp ((Complex.I * t) • H) * A * NormedSpace.exp (-(Complex.I * t) • H)

/-- The correlation function `(β / V) ⟨δJ(t) δJ⟩` of the centered current. -/
noncomputable def currentCorrelation (V β : ℝ) (H J : Matrix n n ℂ) (t : ℝ) : ℂ :=
  ((β / V : ℝ) : ℂ) * expect (gibbs β H) (heisenberg H (centered β H J) t * centered β H J)

/-- The long-time average of an oscillation is zero, unless its frequency is zero. -/
theorem tendsto_average_exp (ω : ℝ) :
    Tendsto (fun τ : ℝ => (τ : ℂ)⁻¹ * ∫ t in (0 : ℝ)..τ, Complex.exp (Complex.I * ω * t)) atTop
      (𝓝 (if ω = 0 then 1 else 0)) := by
  split_ifs with h
  · subst h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have h1 : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
    simp [h1]
  · have hc : Complex.I * (ω : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 h)
    have hlim : Tendsto (fun τ : ℝ => 2 / |ω| * τ⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (2 / |ω|)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have hnorm : ∀ s : ℝ, ‖Complex.exp (Complex.I * ω * s)‖ = 1 := fun s => by
      rw [show Complex.I * (ω : ℂ) * s = ((ω * s : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have h2 : ‖Complex.exp (Complex.I * ω * τ) - Complex.exp (Complex.I * ω * (0 : ℝ))‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [hnorm, hnorm]
      norm_num
    rw [integral_exp_mul_complex hc, norm_mul, norm_div, norm_inv, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hτ, mul_comm]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 (abs_nonneg _))
      (inv_nonneg.2 hτ.le)

namespace EigenBasis

variable {H : Matrix n n ℂ} (e : EigenBasis H)

theorem elem_heisenberg (A : Matrix n n ℂ) (t : ℝ) (i j : n) : e.elem (heisenberg H A t) i j =
    Complex.exp (Complex.I * ((e.energy i - e.energy j : ℝ) : ℂ) * t) * e.elem A i j := by
  rw [heisenberg, elem_mul, elem_mul, e.exp_smul, e.exp_smul, elem_conj, elem_conj, mul_diagonal,
    diagonal_mul, mul_right_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The correlation function is a finite sum of oscillations with the frequencies `E i - E j`. -/
theorem currentCorrelation_eq (V β : ℝ) {J : Matrix n n ℂ} (hJ : J.IsHermitian) (t : ℝ) :
    currentCorrelation V β H J t = ∑ i, ∑ j,
      ((β / V * (e.prob β i * ‖e.elem (centered β H J) i j‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((e.energy i - e.energy j : ℝ) : ℂ) * t) := by
  have hH : H.IsHermitian := e.isHermitian_of_elem e.elem_self
  have hδ := e.elem_isHermitian (centered_isHermitian hH hJ β)
  rw [currentCorrelation, e.expect_eq (e.elem_gibbs β), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [elem_mul, mul_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : e.elem (centered β H J) i j * e.elem (centered β H J) j i =
      ((‖e.elem (centered β H J) i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hδ.apply j i, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [elem_heisenberg, mul_assoc, h1]
  push_cast
  ring

/-- **The plateau is the long-time average of the current correlations,**
`τ⁻¹ ∫₀^τ (β / V) ⟨δJ(t) δJ⟩ dt` for `τ → ∞`. -/
theorem tendsto_average_currentCorrelation [Nonempty n] (V β : ℝ) {J : Matrix n n ℂ}
    (hJ : J.IsHermitian) :
    Tendsto (fun τ : ℝ => (τ : ℂ)⁻¹ * ∫ t in (0 : ℝ)..τ, currentCorrelation V β H J t) atTop
      (𝓝 (e.plateau V β J : ℂ)) := by
  let c : n → n → ℂ := fun i j =>
    ((β / V * (e.prob β i * ‖e.elem (centered β H J) i j‖ ^ 2) : ℝ) : ℂ)
  have hcont : ∀ i j, Continuous fun t : ℝ =>
      c i j * Complex.exp (Complex.I * ((e.energy i - e.energy j : ℝ) : ℂ) * t) := fun i j => by
    fun_prop
  have hsum : ∀ τ : ℝ, (τ : ℂ)⁻¹ * ∫ t in (0 : ℝ)..τ, currentCorrelation V β H J t =
      ∑ i, ∑ j, c i j * ((τ : ℂ)⁻¹ * ∫ t in (0 : ℝ)..τ,
        Complex.exp (Complex.I * ((e.energy i - e.energy j : ℝ) : ℂ) * t)) := by
    intro τ
    simp only [e.currentCorrelation_eq V β hJ]
    rw [intervalIntegral.integral_finsetSum fun i _ =>
      (continuous_finsetSum _ fun j _ => hcont i j).intervalIntegrable _ _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => (hcont i j).intervalIntegrable _ _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul]
    ring
  have hlim : ∑ i, ∑ j, c i j * (if e.energy i - e.energy j = 0 then 1 else 0) =
      (e.plateau V β J : ℂ) := by
    rw [← e.conservedForm_centered V β hJ, conservedForm_self, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [sub_eq_zero, c]
    split_ifs <;> simp
  rw [← hlim]
  refine Tendsto.congr (fun τ => (hsum τ).symm) ?_
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (tendsto_average_exp _).const_mul _

/-- **The growth of the plateau.** For `β → ∞` the plateau divided by `β` tends to the fluctuation
of the current inside the ground-state mixture, divided by `V`. If this fluctuation is not zero, the
plateau diverges. The Drude weight always has a finite limit. -/
theorem tendsto_plateau_div [Nonempty n] {V : ℝ} (hV : 0 < V) (J K : Matrix n n ℂ) :
    Tendsto (fun β => e.plateau V β J / β) atTop (𝓝 (e.fluctuation e.groundProb J / V)) ∧
    (e.fluctuation e.groundProb J ≠ 0 → Tendsto (fun β => e.plateau V β J) atTop atTop) ∧
    Tendsto (fun β => e.drude V β J K) atTop (𝓝 (e.drudeZero V J K)) := by
  have h1 : Tendsto (fun β => e.plateau V β J / β) atTop
      (𝓝 (e.fluctuation e.groundProb J / V)) := by
    have h2 := (e.tendsto_mul_fluctuation_sub J).mul tendsto_inv_atTop_zero
    have h3 := ((h2.add_const (e.fluctuation e.groundProb J)).div_const V)
    rw [mul_zero, zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [e.plateau_eq]
    field_simp
    ring
  refine ⟨h1, fun h => ?_, tendsto_nhds_limUnder ⟨_, e.tendsto_drude V J K⟩⟩
  have h2 : 0 < e.fluctuation e.groundProb J / V :=
    div_pos (lt_of_le_of_ne (e.fluctuation_nonneg e.groundProb_nonneg e.sum_groundProb _)
      (Ne.symm h)) hV
  refine (h1.pos_mul_atTop h2 tendsto_id).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  exact div_mul_cancel₀ _ hβ.ne'

end EigenBasis

/-! ## Two branches with different curvatures -/

namespace TwoBranch

/-- `H(θ) = diag(0, θ²)`. -/
def ham (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, (θ : ℂ) ^ 2]

theorem isTwist : IsTwist ham := by
  have h : ContDiff ℝ 2 (fun θ : ℝ => (θ : ℂ)) := Complex.ofRealCLM.contDiff
  constructor
  · intro θ
    rw [ham, IsHermitian, diagonal_conjTranspose]
    congr 1
    funext i
    fin_cases i <;> simp
  · intro i j
    refine ContDiff.contDiffAt ?_
    fin_cases i <;> fin_cases j <;> simp only [ham, diagonal_apply, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, zero_ne_one, one_ne_zero, ite_true, ite_false, cons_val_zero, cons_val_one,
      cons_val_fin_one] <;> fun_prop

theorem hasDerivAt_sq (s : ℝ) : HasDerivAt (fun θ : ℝ => (θ : ℂ) ^ 2) (2 * (s : ℂ)) s := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := s)).pow 2
  refine h.congr_deriv ?_
  simp

theorem current_eq : current ham = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [current, ham, of_apply, diagonal_apply, Fin.zero_eta,
    Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, ite_true, ite_false, cons_val_zero,
    cons_val_one, cons_val_fin_one, Matrix.zero_apply, deriv_const]
  rw [(hasDerivAt_sq 0).deriv]
  simp

theorem diamagnetic_eq : diamagnetic ham = diagonal ![0, 2] := by
  have h1 : deriv (deriv fun θ : ℝ => (θ : ℂ) ^ 2) 0 = 2 := by
    rw [show (deriv fun θ : ℝ => (θ : ℂ) ^ 2) = fun s : ℝ => 2 * (s : ℂ) from
      funext fun s => (hasDerivAt_sq s).deriv]
    have h2 := (Complex.ofRealCLM.hasDerivAt (x := 0)).const_mul (2 : ℂ)
    exact h2.deriv.trans (by simp)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diamagnetic, ham, diagonal_apply, h1]

/-- The eigenbasis at `θ = 0`: both energies are zero. -/
def basis : EigenBasis (ham 0) where
  energy := 0
  vec := 1
  vec_mem := one_mem _
  mul_vec := by
    rw [mul_one, one_mul, ham]
    congr 1
    funext i
    fin_cases i <;> simp

theorem stiffness_eq {β : ℝ} (hβ : β ≠ 0) (V : ℝ) : stiffness V β ham = V⁻¹ := by
  have h1 : ∀ i j, basis.elem (current ham) i j = 0 := fun i j => by
    rw [current_eq, EigenBasis.elem, mul_zero, zero_mul, Matrix.zero_apply]
  have h2 : (expect (gibbs β (ham 0)) (diamagnetic ham)).re = 1 := by
    rw [basis.expect_eq (basis.elem_gibbs β), diamagnetic_eq]
    simp [EigenBasis.elem, basis, EigenBasis.prob]
  have h3 : expect (gibbs β (ham 0)) (current ham) = 0 := by
    rw [current_eq, expect, mul_zero, trace_zero]
  rw [MazurDual.stiffness_eq_of_ne_zero isTwist basis hβ, h2, h3]
  simp [h1]

theorem groundEnergy_eq (θ : ℝ) : groundEnergy (ham θ) = 0 := by
  have h : spectrum ℝ (ham θ) = {0, θ ^ 2} := by
    ext r
    rw [← spectrum.algebraMap_mem_iff ℂ, ham, spectrum_diagonal]
    simp only [Complex.coe_algebraMap, Set.mem_range, Fin.exists_fin_two, cons_val_zero,
      cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine or_congr ?_ ?_
    · rw [eq_comm, Complex.ofReal_eq_zero]
    · rw [eq_comm]
      exact_mod_cast Iff.rfl
  rw [groundEnergy, h]
  refine (IsLeast.csInf_eq ⟨Set.mem_insert _ _, ?_⟩)
  rintro r (rfl | rfl)
  · exact le_rfl
  · exact sq_nonneg θ

/-- **Two branches.** For `H(θ) = diag(0, θ²)` the current is zero, the curvature of the free energy
is `1` at every temperature, and so is its limit at temperature zero. The lowest eigenvalue is `0`
for all `θ`, and its curvature is `0`. -/
theorem two_branches :
    current ham = 0 ∧
    (∀ β, 0 < β → deriv (deriv fun θ => freeEnergy β (ham θ)) 0 = 1) ∧
    Tendsto (fun β => deriv (deriv fun θ => freeEnergy β (ham θ)) 0) atTop (𝓝 1) ∧
    (∀ V, stiffnessZero V ham = ((V⁻¹ : ℝ) : EReal)) ∧
    (∀ θ, groundEnergy (ham θ) = 0) ∧
    deriv (deriv fun θ => groundEnergy (ham θ)) 0 = 0 := by
  have h1 : ∀ β, 0 < β → deriv (deriv fun θ => freeEnergy β (ham θ)) 0 = 1 := fun β hβ => by
    have h := stiffness_eq hβ.ne' 1
    rwa [stiffness, inv_one, one_mul] at h
  refine ⟨current_eq, h1, ?_, fun V => ?_, groundEnergy_eq, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact (h1 β hβ).symm
  · refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [stiffness_eq hβ.ne' V]
  · simp only [groundEnergy_eq]
    simp

end TwoBranch

end MazurDual
