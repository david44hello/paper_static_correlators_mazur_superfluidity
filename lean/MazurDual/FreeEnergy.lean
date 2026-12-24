/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Basis
public import MazurDual.ExpDeriv

/-!
# The curvature of the free energy

The free energy of a twisted Hamiltonian is twice differentiable at `θ = 0`, and its second
derivative is the sum over levels in the paper.
-/

@[expose] public section

open Matrix Filter Topology

namespace MazurDual

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem hasDerivAt_mul {P Q : ℝ → Matrix n n ℂ} {P' Q' : Matrix n n ℂ} {t : ℝ}
    (hP : HasDerivAt P P' t) (hQ : HasDerivAt Q Q' t) :
    HasDerivAt (fun s => P s * Q s) (P' * Q t + P t * Q') t := by
  rw [hasDerivAt_matrix] at hP hQ ⊢
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hP i k).mul (hQ k j)

theorem hasDerivAt_trace_re {P : ℝ → Matrix n n ℂ} {P' : Matrix n n ℂ} {t : ℝ}
    (hP : HasDerivAt P P' t) : HasDerivAt (fun s => (trace (P s)).re) (trace P').re t := by
  rw [hasDerivAt_matrix] at hP
  have h : HasDerivAt (fun s => ∑ i, P s i i) (∑ i, P' i i) t :=
    HasDerivAt.fun_sum fun i _ => hP i i
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

namespace EigenBasis

theorem hasDerivAt_exp {X : ℝ → Matrix n n ℂ} {X' : Matrix n n ℂ} {t : ℝ}
    (hX : HasDerivAt X X' t) (e : EigenBasis (X t)) (β : ℝ) :
    HasDerivAt (fun s => NormedSpace.exp (-(β : ℂ) • X s))
      (e.vec * (of fun i j => expDiv (-(β : ℂ) * e.energy i) (-(β : ℂ) * e.energy j) *
        (-(β : ℂ) * e.elem X' i j)) * e.vecᴴ) t := by
  have h1 : HasDerivAt (fun s => -(β : ℂ) • X s) (-(β : ℂ) • X') t := by
    rw [hasDerivAt_matrix] at hX ⊢
    exact fun i j => (hX i j).const_mul (-(β : ℂ))
  have h2 : -(β : ℂ) • X t = e.vec * diagonal (fun i => -(β : ℂ) * e.energy i) * e.vecᴴ := by
    conv_lhs => rw [e.eq_conj]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have h3 := hasDerivAt_exp_curve h1 e.vec_mem h2
  convert h3 using 4
  ext i j
  rw [Matrix.mul_smul, Matrix.smul_mul]
  rfl

theorem trace_vec_mul (M : Matrix n n ℂ) {H : Matrix n n ℂ} (e : EigenBasis H) :
    trace (e.vec * M * e.vecᴴ) = trace M := by
  rw [trace_mul_comm, ← mul_assoc, e.star_mul_vec, one_mul]

theorem trace_exp_mul {H : Matrix n n ℂ} (e : EigenBasis H) [Nonempty n] (β : ℝ)
    (A : Matrix n n ℂ) : trace (NormedSpace.exp (-(β : ℂ) • H) * A) =
      (partition β H : ℂ) * expect (gibbs β H) A := by
  have h : (partition β H : ℂ) ≠ 0 := by exact_mod_cast (e.partition_pos β).ne'
  rw [expect, gibbs, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_inv_cancel_left₀ h]

theorem hasDerivAt_partition [Nonempty n] {X : ℝ → Matrix n n ℂ} {X' : Matrix n n ℂ} {t : ℝ}
    (hX : HasDerivAt X X' t) (e : EigenBasis (X t)) (β : ℝ) :
    HasDerivAt (fun s => partition β (X s))
      (-β * (partition β (X t) * (expect (gibbs β (X t)) X').re)) t := by
  have h := hasDerivAt_trace_re (e.hasDerivAt_exp hX β)
  refine h.congr_deriv ?_
  rw [trace_vec_mul, e.expect_eq (e.elem_gibbs β), trace]
  simp only [diag_apply, of_apply, expDiv, ite_true, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : Complex.exp (-(β : ℂ) * e.energy i) = ((partition β (X t) * e.prob β i : ℝ) : ℂ) := by
    rw [← e.exp_eq]; push_cast; rfl
  have h2 : (-(β : ℂ)) = ((-β : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, h2, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

theorem expDiv_eq [Nonempty n] {H : Matrix n n ℂ} (e : EigenBasis H) {β : ℝ} (hβ : β ≠ 0)
    (i j : n) : expDiv (-(β : ℂ) * e.energy i) (-(β : ℂ) * e.energy j) * β =
      ((partition β H * e.kernel β i j : ℝ) : ℂ) := by
  have h1 : ∀ i, Complex.exp (-(β : ℂ) * e.energy i) =
      ((partition β H * e.prob β i : ℝ) : ℂ) := by
    intro i; rw [← e.exp_eq]; push_cast; rfl
  have h2 : -(β : ℂ) * e.energy i = -(β : ℂ) * e.energy j ↔ e.energy i = e.energy j := by
    rw [mul_right_inj' (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hβ)), Complex.ofReal_inj]
  rw [expDiv, kernel]
  by_cases h : e.energy i = e.energy j
  · rw [ite_eq_left (h2.2 h), ite_eq_left h, h1]
    push_cast
    ring
  · rw [ite_eq_right (fun h' => h (h2.1 h')), ite_eq_right h, h1, h1]
    have h3 : (e.energy i : ℂ) - e.energy j ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 h)
    have h4 : (e.energy j : ℂ) - e.energy i ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 h3
    have h5 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ
    have h6 : -(β : ℂ) * e.energy i - -(β : ℂ) * e.energy j =
        β * ((e.energy j : ℂ) - e.energy i) := by ring
    rw [h6]
    push_cast
    field_simp

end EigenBasis

/-! ## The two derivatives of the free energy -/

section Twist

variable {H : ℝ → Matrix n n ℂ}

theorem IsTwist.current_isHermitian (hH : IsTwist H) : (current H).IsHermitian := by
  ext i j
  have h : (fun θ => H θ i j) = fun θ => star (H θ j i) := by
    funext θ
    exact ((hH.1 θ).apply i j).symm
  rw [conjTranspose_apply, current, of_apply, of_apply, h, deriv.star]

theorem IsTwist.diamagnetic_isHermitian (hH : IsTwist H) : (diamagnetic H).IsHermitian := by
  ext i j
  have h : (fun θ => H θ i j) = fun θ => star (H θ j i) := by
    funext θ
    exact ((hH.1 θ).apply i j).symm
  have h1 : (deriv fun θ => star (H θ j i)) = fun s => star (deriv (fun θ => H θ j i) s) := by
    funext s
    exact deriv.star
  rw [conjTranspose_apply, diamagnetic, of_apply, of_apply, h, h1, deriv.star]

/-- The derivative of the twisted Hamiltonian at the twist `s`, entry by entry. -/
noncomputable def slope (H : ℝ → Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ :=
  of fun i j => deriv (fun θ => H θ i j) s

theorem IsTwist.eventually_hasDerivAt (hH : IsTwist H) :
    ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt H (slope H s) s := by
  have h : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i j, ContDiffAt ℝ 2 (fun θ => H θ i j) s := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    exact (hH.2 i j).eventually (by simp)
  filter_upwards [h] with s hs
  rw [hasDerivAt_matrix]
  exact fun i j => ((hs i j).differentiableAt (by simp)).hasDerivAt

theorem IsTwist.hasDerivAt_slope (hH : IsTwist H) :
    HasDerivAt (slope H) (diamagnetic H) 0 := by
  rw [hasDerivAt_matrix]
  intro i j
  have h : ContDiffAt ℝ 1 (deriv fun θ => H θ i j) 0 :=
    (hH.2 i j).derivWithin (by norm_num)
  exact (h.differentiableAt (by simp)).hasDerivAt

theorem hasDerivAt_freeEnergy [Nonempty n] {β : ℝ} (hβ : β ≠ 0) {s : ℝ} {X' : Matrix n n ℂ}
    (hs : (H s).IsHermitian) (hX : HasDerivAt H X' s) :
    HasDerivAt (fun θ => freeEnergy β (H θ)) (expect (gibbs β (H s)) X').re s := by
  have hZ := (EigenBasis.ofHermitian hs).partition_pos β
  have h := (((EigenBasis.ofHermitian hs).hasDerivAt_partition hX β).log hZ.ne').const_mul (-β⁻¹)
  refine h.congr_deriv ?_
  field_simp

/-- The free energy is differentiable near `θ = 0`. -/
theorem IsTwist.eventually_differentiableAt_freeEnergy [Nonempty n] (hH : IsTwist H) {β : ℝ}
    (hβ : β ≠ 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun θ => freeEnergy β (H θ)) s := by
  filter_upwards [hH.eventually_hasDerivAt] with s hs
  exact (hasDerivAt_freeEnergy hβ (hH.1 s) hs).differentiableAt

/-- **The curvature of the free energy.** The derivative of the free energy, which exists near
`θ = 0`, is itself differentiable at `θ = 0`. -/
theorem hasDerivAt_deriv_freeEnergy [Nonempty n] (hH : IsTwist H) (e : EigenBasis (H 0)) {β : ℝ}
    (hβ : β ≠ 0) : HasDerivAt (deriv fun θ => freeEnergy β (H θ))
      ((expect (gibbs β (H 0)) (diamagnetic H)).re
        - ∑ i, ∑ j, e.kernel β i j * ‖e.elem (current H) i j‖ ^ 2
        + β * (expect (gibbs β (H 0)) (current H)).re ^ 2) 0 := by
  have hZ := e.partition_pos β
  have h0 : slope H 0 = current H := rfl
  have hev : (deriv fun θ => freeEnergy β (H θ)) =ᶠ[𝓝 0] fun s =>
      (trace (NormedSpace.exp (-(β : ℂ) • H s) * slope H s)).re / partition β (H s) := by
    filter_upwards [hH.eventually_hasDerivAt] with s hs
    have e' := EigenBasis.ofHermitian (hH.1 s)
    rw [(hasDerivAt_freeEnergy hβ (hH.1 s) hs).deriv, e'.trace_exp_mul, Complex.re_ofReal_mul,
      mul_div_cancel_left₀ _ (e'.partition_pos β).ne']
  have hd0 : HasDerivAt H (current H) 0 := hH.eventually_hasDerivAt.self_of_nhds
  have h1 := hasDerivAt_trace_re (hasDerivAt_mul (e.hasDerivAt_exp hd0 β) hH.hasDerivAt_slope)
  have h2 := e.hasDerivAt_partition hd0 β
  have h3 := h1.div h2 hZ.ne'
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  refine h3.congr_deriv ?_
  have h4 : (trace (e.vec * (of fun i j =>
      expDiv (-(β : ℂ) * e.energy i) (-(β : ℂ) * e.energy j) *
        (-(β : ℂ) * e.elem (current H) i j)) * e.vecᴴ * current H)).re =
      -(partition β (H 0) * ∑ i, ∑ j, e.kernel β i j * ‖e.elem (current H) i j‖ ^ 2) := by
    rw [← e.trace_elem, e.elem_mul, e.elem_conj, trace]
    simp only [diag_apply, Matrix.mul_apply, of_apply, Complex.re_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h5 : e.elem (current H) j i = star (e.elem (current H) i j) :=
      ((e.elem_isHermitian hH.current_isHermitian).apply j i).symm
    have h6 : expDiv (-(β : ℂ) * e.energy i) (-(β : ℂ) * e.energy j) *
        (-(β : ℂ) * e.elem (current H) i j) * e.elem (current H) j i =
        -(((partition β (H 0) * (e.kernel β i j * ‖e.elem (current H) i j‖ ^ 2) : ℝ)) : ℂ) := by
      rw [h5]
      calc _ = -((expDiv (-(β : ℂ) * e.energy i) (-(β : ℂ) * e.energy j) * β) *
            (e.elem (current H) i j * star (e.elem (current H) i j))) := by ring
        _ = _ := by
          rw [e.expDiv_eq hβ, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast
          ring
    rw [h6, Complex.neg_re, Complex.ofReal_re]
  rw [trace_add, Complex.add_re, h0, h4, e.trace_exp_mul, e.trace_exp_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  field_simp
  ring

/-- The sum over levels for every `β ≠ 0` and every `V`. Outside the domain of the physical quantities,
`β > 0` and `V > 0`, this is only an algebraic identity. -/
theorem stiffness_eq_of_ne_zero [Nonempty n] (hH : IsTwist H) (e : EigenBasis (H 0)) {V β : ℝ} (hβ : β ≠ 0) :
    stiffness V β H = V⁻¹ * ((expect (gibbs β (H 0)) (diamagnetic H)).re
      - (∑ i, ∑ j, if e.energy i = e.energy j then 0 else
          (e.prob β i - e.prob β j) / (e.energy j - e.energy i) * ‖e.elem (current H) i j‖ ^ 2)
      - β * (∑ i, ∑ j, if e.energy i = e.energy j then
          e.prob β i * ‖e.elem (current H) i j‖ ^ 2 else 0)
      + β * (expect (gibbs β (H 0)) (current H)).re ^ 2) := by
  rw [stiffness, (hasDerivAt_deriv_freeEnergy hH e hβ).deriv]
  have h : ∑ i, ∑ j, e.kernel β i j * ‖e.elem (current H) i j‖ ^ 2 =
      (∑ i, ∑ j, if e.energy i = e.energy j then 0 else
          (e.prob β i - e.prob β j) / (e.energy j - e.energy i) * ‖e.elem (current H) i j‖ ^ 2)
      + β * (∑ i, ∑ j, if e.energy i = e.energy j then
          e.prob β i * ‖e.elem (current H) i j‖ ^ 2 else 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [EigenBasis.kernel]
    split_ifs <;> ring
  rw [h]
  ring

set_option linter.unusedVariables false in
/-- **The superfluid stiffness as a sum over levels**, for a twist of class `C²`, `β > 0` and a volume `V > 0`. -/
theorem stiffness_eq [Nonempty n] (hH : IsTwist H) (e : EigenBasis (H 0)) {V β : ℝ} (hV : 0 < V)
    (hβ : 0 < β) :
    stiffness V β H = V⁻¹ * ((expect (gibbs β (H 0)) (diamagnetic H)).re
      - (∑ i, ∑ j, if e.energy i = e.energy j then 0 else
          (e.prob β i - e.prob β j) / (e.energy j - e.energy i) * ‖e.elem (current H) i j‖ ^ 2)
      - β * (∑ i, ∑ j, if e.energy i = e.energy j then
          e.prob β i * ‖e.elem (current H) i j‖ ^ 2 else 0)
      + β * (expect (gibbs β (H 0)) (current H)).re ^ 2) :=
  stiffness_eq_of_ne_zero hH e hβ.ne'

/-- The Drude identity for every `β ≠ 0` and every `V`. Outside the domain of the physical quantities,
`β > 0` and `V > 0`, this is only an algebraic identity. -/
theorem drude_eq_stiffness_add_plateau_of_ne_zero [Nonempty n] (hH : IsTwist H) (e : EigenBasis (H 0))
    {V β : ℝ} (hβ : β ≠ 0) :
    e.drude V β (current H) (diamagnetic H) = stiffness V β H + e.plateau V β (current H) := by
  rw [stiffness_eq_of_ne_zero hH e hβ, EigenBasis.drude, EigenBasis.plateau, EigenBasis.regularWeight]
  ring

set_option linter.unusedVariables false in
/-- **The Drude weight is the stiffness plus the plateau** of the current correlations, for `β > 0` and
a volume `V > 0`. -/
theorem drude_eq_stiffness_add_plateau [Nonempty n] (hH : IsTwist H) (e : EigenBasis (H 0))
    {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) :
    e.drude V β (current H) (diamagnetic H) = stiffness V β H + e.plateau V β (current H) :=
  drude_eq_stiffness_add_plateau_of_ne_zero hH e hβ.ne'

end Twist

end MazurDual
