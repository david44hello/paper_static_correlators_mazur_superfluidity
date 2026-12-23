/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Theorem1

/-!
# Theorem 2: the exact dual of Mazur's inequality
-/

@[expose] public section

open Matrix Filter Topology

namespace MazurDual

variable {n : Type*} [Fintype n] [DecidableEq n]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace EigenBasis

variable {H : Matrix n n ℂ} (e : EigenBasis H)

theorem elem_optimalTest (J : Matrix n n ℂ) (i j : n) : e.elem (e.optimalTest J) i j =
    if e.energy i = e.energy j then 0 else
      Complex.I * e.elem J i j / ((e.energy j : ℂ) - e.energy i) := by
  rw [optimalTest, elem_conj, of_apply]

theorem optimalTest_isHermitian {J : Matrix n n ℂ} (hJ : J.IsHermitian) :
    (e.optimalTest J).IsHermitian := by
  have h : (e.elem (e.optimalTest J)).IsHermitian := by
    ext i j
    rw [conjTranspose_apply, elem_optimalTest, elem_optimalTest]
    by_cases h : e.energy i = e.energy j
    · rw [ite_eq_left h, ite_eq_left h.symm, star_zero]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ← (e.elem_isHermitian hJ).apply i j]
      simp only [RCLike.star_def, map_div₀, map_mul, Complex.conj_I, map_sub, Complex.conj_ofReal]
      rw [← neg_sub (e.energy i : ℂ), div_neg, ← neg_div, neg_mul]
  rw [← e.conj_elem (e.optimalTest J), IsHermitian, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, h.eq, mul_assoc]

/-- The commutator with the optimal test operator is the part of `J` between different energies. -/
theorem elem_lie_optimalTest (J : Matrix n n ℂ) (i j : n) :
    e.elem (Complex.I • ⁅H, e.optimalTest J⁆) i j =
      if e.energy i = e.energy j then 0 else e.elem J i j := by
  rw [elem_smul, Matrix.smul_apply, elem_lie_self, elem_optimalTest]
  split_ifs with h
  · simp
  · have h1 : (e.energy j : ℂ) - e.energy i ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (Ne.symm h))
    rw [smul_eq_mul]
    field_simp
    linear_combination (-(e.elem J i j) * ((e.energy j : ℂ) - e.energy i)) * Complex.I_sq

/-- **The exact minimum** for a mixture of eigenstates: the least trial value over all Hermitian
test operators is `V⁻¹ ⟨K⟩` minus the spectral weight, attained at the optimal test operator. -/
theorem isLeast_trial {ρ : Matrix n n ℂ} {p : n → ℝ}
    (hρ : e.elem ρ = diagonal fun i => (p i : ℂ)) (hp : e.Passive p) {V : ℝ} (hV : 0 < V)
    {J : Matrix n n ℂ} (hJ : J.IsHermitian) (K : Matrix n n ℂ) :
    IsLeast ((fun O => V⁻¹ * (expect ρ K).re - 2 * staticLin V ρ J O + staticForm V ρ H O O) ''
      {O | O.IsHermitian}) (V⁻¹ * (expect ρ K).re - e.regularWeight V p J) ∧
    V⁻¹ * (expect ρ K).re - 2 * staticLin V ρ J (e.optimalTest J)
      + staticForm V ρ H (e.optimalTest J) (e.optimalTest J) =
        V⁻¹ * (expect ρ K).re - e.regularWeight V p J := by
  have hopt := e.trial_eq hρ hp V J (e.optimalTest_isHermitian hJ)
  have hzero : e.regularWeight V p (J - Complex.I • ⁅H, e.optimalTest J⁆) = 0 := by
    rw [regularWeight]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_)
    split_ifs with h
    · rfl
    · rw [elem_sub, Matrix.sub_apply, elem_lie_optimalTest, ite_eq_right h, sub_self]
      simp
  rw [hzero] at hopt
  have heq : V⁻¹ * (expect ρ K).re - 2 * staticLin V ρ J (e.optimalTest J)
      + staticForm V ρ H (e.optimalTest J) (e.optimalTest J) =
        V⁻¹ * (expect ρ K).re - e.regularWeight V p J := by linarith
  refine ⟨⟨⟨_, e.optimalTest_isHermitian hJ, heq⟩, ?_⟩, heq⟩
  rintro _ ⟨O, hO, rfl⟩
  have h1 := e.trial_eq hρ hp V J hO
  have h2 := hp.regularWeight_nonneg hV (J - Complex.I • ⁅H, O⁆)
  dsimp only
  linarith

/-- The inner product of the parts that conserve the energy, `(β / V) ∑ p i conj (A i j) B i j` over
all pairs with `E i = E j`. -/
noncomputable def conservedForm (V β : ℝ) (A B : Matrix n n ℂ) : ℝ :=
  β / V * ∑ i, ∑ j, if e.energy i = e.energy j then
    e.prob β i * (star (e.elem A i j) * e.elem B i j).re else 0

theorem conservedForm_self (V β : ℝ) (A : Matrix n n ℂ) : e.conservedForm V β A A =
    β / V * ∑ i, ∑ j, if e.energy i = e.energy j then e.prob β i * ‖e.elem A i j‖ ^ 2 else 0 := by
  rw [conservedForm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (star _), RCLike.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem conservedForm_nonneg {V β : ℝ} (hV : 0 < V) (hβ : 0 ≤ β) (A : Matrix n n ℂ) :
    0 ≤ e.conservedForm V β A A := by
  rw [conservedForm_self]
  refine mul_nonneg (div_nonneg hβ hV.le) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => ?_)
  split_ifs
  · exact mul_nonneg (e.prob_pos β i).le (sq_nonneg _)
  · exact le_rfl

/-- An operator that commutes with `H` has no matrix elements between different energies. -/
theorem elem_eq_zero_of_lie {Q : Matrix n n ℂ} (hQ : ⁅H, Q⁆ = 0) {i j : n}
    (h : e.energy i ≠ e.energy j) : e.elem Q i j = 0 := by
  have h1 := e.elem_lie_self Q i j
  rw [hQ, elem, mul_zero, zero_mul, Matrix.zero_apply] at h1
  refine (mul_eq_zero.1 h1.symm).resolve_left ?_
  rw [← Complex.ofReal_sub]
  exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 h)

/-- For a conserved Hermitian `Q` the inner product is an equal-time correlator. -/
theorem conservedForm_eq_expect {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (hc : ⁅H, Q⁆ = 0)
    (V β : ℝ) (B : Matrix n n ℂ) :
    e.conservedForm V β Q B = β / V * (expect (gibbs β H) (Q * B)).re := by
  rw [conservedForm, e.expect_eq (e.elem_gibbs β), Complex.re_sum]
  congr 1
  have h1 : ∀ i j, (if e.energy i = e.energy j then
      e.prob β i * (star (e.elem Q i j) * e.elem B i j).re else 0) =
      e.prob β j * (e.elem Q j i * e.elem B i j).re := by
    intro i j
    split_ifs with h
    · rw [(e.elem_isHermitian hQ).apply j i, e.prob_congr h]
    · rw [e.elem_eq_zero_of_lie hc (Ne.symm h), zero_mul, Complex.zero_re, mul_zero]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_ofReal_mul, elem_mul, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]

theorem conservedForm_comm (V β : ℝ) (A B : Matrix n n ℂ) :
    e.conservedForm V β A B = e.conservedForm V β B A := by
  rw [conservedForm, conservedForm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · congr 1
    rw [← Complex.conj_re, map_mul, RCLike.star_def, Complex.conj_conj, mul_comm]
  · rfl

theorem conservedForm_sub_combination (V β : ℝ) (A : Matrix n n ℂ) (Q : ι → Matrix n n ℂ)
    (c : ι → ℝ) : e.conservedForm V β (A - combination c Q) (A - combination c Q) =
      e.conservedForm V β A A - 2 * (c ⬝ᵥ fun a => e.conservedForm V β (Q a) A)
        + c ⬝ᵥ (of fun a b => e.conservedForm V β (Q a) (Q b)) *ᵥ c := by
  have hadd : ∀ X Y Z, e.conservedForm V β (X - Y) Z =
      e.conservedForm V β X Z - e.conservedForm V β Y Z := by
    intro X Y Z
    rw [conservedForm, conservedForm, conservedForm, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [elem_sub, Matrix.sub_apply, star_sub, sub_mul, Complex.sub_re, mul_sub]
    · rw [sub_zero]
  have hcomb : ∀ Z, e.conservedForm V β (combination c Q) Z =
      ∑ a, c a * e.conservedForm V β (Q a) Z := by
    intro Z
    have hterm : ∀ i j, (if e.energy i = e.energy j then
        e.prob β i * (star (e.elem (combination c Q) i j) * e.elem Z i j).re else 0) =
        ∑ a, c a * (if e.energy i = e.energy j then
          e.prob β i * (star (e.elem (Q a) i j) * e.elem Z i j).re else 0) := by
      intro i j
      split_ifs
      · rw [combination, elem_sum, Matrix.sum_apply, star_sum, Finset.sum_mul, Complex.re_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [elem_smul, Matrix.smul_apply, smul_eq_mul, star_mul', RCLike.star_def,
          Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
        ring
      · simp
    have hswap : ∀ f : n → n → ι → ℝ, ∑ i, ∑ j, ∑ a, f i j a = ∑ a, ∑ i, ∑ j, f i j a := by
      intro f
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
      exact Finset.sum_comm
    simp only [conservedForm, hterm]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [← Finset.mul_sum]
    ring
  have hr : ∀ X Y Z, e.conservedForm V β X (Y - Z) =
      e.conservedForm V β X Y - e.conservedForm V β X Z := by
    intro X Y Z
    rw [e.conservedForm_comm, hadd, e.conservedForm_comm V β Y, e.conservedForm_comm V β Z]
  rw [hadd, hr, hr, hcomb, hcomb, e.conservedForm_comm V β A (combination c Q), hcomb]
  have h1 : ∀ a, e.conservedForm V β (Q a) (combination c Q) =
      ∑ b, e.conservedForm V β (Q a) (Q b) * c b := by
    intro a
    rw [e.conservedForm_comm, hcomb]
    exact Finset.sum_congr rfl fun b _ => by rw [e.conservedForm_comm V β (Q b), mul_comm]
  simp only [h1]
  have h2 : (c ⬝ᵥ fun a => e.conservedForm V β (Q a) A) =
      ∑ a, c a * e.conservedForm V β (Q a) A := rfl
  have h3 : c ⬝ᵥ (of fun a b => e.conservedForm V β (Q a) (Q b)) *ᵥ c =
      ∑ a, c a * ∑ b, e.conservedForm V β (Q a) (Q b) * c b := rfl
  rw [h2, h3]
  ring

theorem elem_centered (β : ℝ) (A : Matrix n n ℂ) (i j : n) : e.elem (centered β H A) i j =
    e.elem A i j - if i = j then expect (gibbs β H) A else 0 := by
  rw [centered, elem_sub, Matrix.sub_apply, elem_smul, elem_one, Matrix.smul_apply,
      Matrix.one_apply]
  split_ifs <;> simp

/-- The plateau is the squared length of the conserved part of the centered current. -/
theorem conservedForm_centered [Nonempty n] (V β : ℝ) {J : Matrix n n ℂ} (hJ : J.IsHermitian) :
    e.conservedForm V β (centered β H J) (centered β H J) = e.plateau V β J := by
  have hρ := e.isHermitian_of_elem (e.elem_gibbs β)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (expect (gibbs β H) J).re := ⟨_, rfl⟩
  have hmc : expect (gibbs β H) J = (m : ℂ) := by rw [hm, expect_real hρ hJ]
  have hmean : m = ∑ i, e.prob β i * (e.elem J i i).re := by
    rw [hm, e.expect_eq (e.elem_gibbs β), Complex.re_sum]
    simp only [Complex.re_ofReal_mul]
  have hterm : ∀ i j, (if e.energy i = e.energy j then
      e.prob β i * ‖e.elem (centered β H J) i j‖ ^ 2 else 0) =
      (if e.energy i = e.energy j then e.prob β i * ‖e.elem J i j‖ ^ 2 else 0) +
        if i = j then e.prob β i * (m ^ 2 - 2 * m * (e.elem J i i).re) else 0 := by
    intro i j
    rw [elem_centered, hmc]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ←
          Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    · rw [ite_eq_right hij, ite_eq_right hij, sub_zero, add_zero]
  rw [conservedForm_self, plateau, ← hm]
  congr 1
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h1 : ∑ i, e.prob β i * (m ^ 2 - 2 * m * (e.elem J i i).re) = -m ^ 2 := by
    have h2 : ∀ i, e.prob β i * (m ^ 2 - 2 * m * (e.elem J i i).re) =
        m ^ 2 * e.prob β i - 2 * m * (e.prob β i * (e.elem J i i).re) := fun i => by ring
    simp only [h2, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [e.sum_prob, ← hmean]
    ring
  rw [h1]
  ring

end EigenBasis

/-! ## Conserved charges -/

theorem centered_isHermitian {H A : Matrix n n ℂ} (hH : H.IsHermitian) (hA : A.IsHermitian)
    (β : ℝ) : (centered β H A).IsHermitian := by
  rw [centered, ← expect_real (gibbs_isHermitian hH β) hA]
  refine hA.sub ?_
  rw [IsHermitian, conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]

theorem lie_centered {H A : Matrix n n ℂ} (h : ⁅H, A⁆ = 0) (β : ℝ) :
    ⁅H, centered β H A⁆ = 0 := by
  rw [← h, centered]
  simp only [Ring.lie_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  abel

section Charges

variable [Nonempty n] {H J : Matrix n n ℂ} (e : EigenBasis H) {Q : ι → Matrix n n ℂ}

include e in
/-- The remainder of the projection of the current onto the charges. -/
theorem plateau_sub (hJ : J.IsHermitian) (hQ : ∀ a, (Q a).IsHermitian) (hc : ∀ a, ⁅H, Q a⁆ = 0)
    (V β : ℝ) (c : ι → ℝ) :
    e.conservedForm V β (centered β H J - combination c fun a => centered β H (Q a))
        (centered β H J - combination c fun a => centered β H (Q a)) =
      e.plateau V β J - 2 * (c ⬝ᵥ chargeVec V β H J Q) + c ⬝ᵥ chargeGram V β H Q *ᵥ c := by
  have hH : H.IsHermitian := e.isHermitian_of_elem e.elem_self
  have h1 : ∀ a B, e.conservedForm V β (centered β H (Q a)) B =
      β / V * (expect (gibbs β H) (centered β H (Q a) * B)).re := fun a B =>
    e.conservedForm_eq_expect (centered_isHermitian hH (hQ a) β) (lie_centered (hc a) β) V β B
  rw [e.conservedForm_sub_combination, e.conservedForm_centered V β hJ]
  simp only [h1]
  rfl

include e in
theorem chargeGram_posSemidef (hQ : ∀ a, (Q a).IsHermitian) (hc : ∀ a, ⁅H, Q a⁆ = 0) {V β : ℝ}
    (hV : 0 < V) (hβ : 0 ≤ β) : (chargeGram V β H Q).PosSemidef := by
  have hH : H.IsHermitian := e.isHermitian_of_elem e.elem_self
  have h1 : ∀ a B, e.conservedForm V β (centered β H (Q a)) B =
      β / V * (expect (gibbs β H) (centered β H (Q a) * B)).re := fun a B =>
    e.conservedForm_eq_expect (centered_isHermitian hH (hQ a) β) (lie_centered (hc a) β) V β B
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c => ?_
  · ext a b
    rw [conjTranspose_apply, star_trivial, chargeGram, of_apply, of_apply, ← h1, ← h1,
      e.conservedForm_comm]
  · have h2 := e.conservedForm_sub_combination V β 0 (fun a => centered β H (Q a)) c
    have h3 := e.conservedForm_nonneg hV hβ (0 - combination c fun a => centered β H (Q a))
    have h4 : ∀ B, e.conservedForm V β B 0 = 0 := by
      intro B
      simp [EigenBasis.conservedForm, EigenBasis.elem]
    have h5 : (c ⬝ᵥ fun a => e.conservedForm V β (centered β H (Q a)) 0) = 0 := by
      simp [h4, dotProduct]
    rw [h2, h4, h5] at h3
    simp only [h1] at h3
    rw [star_trivial]
    rw [mul_zero, sub_zero, zero_add] at h3
    exact h3

include e in
/-- **Mazur's inequality** in finite volume, for conserved Hermitian charges. -/
theorem mazur (hJ : J.IsHermitian) (hQ : ∀ a, (Q a).IsHermitian) (hc : ∀ a, ⁅H, Q a⁆ = 0)
    {V β : ℝ} (hV : 0 < V) (hβ : 0 ≤ β) :
    chargeGram V β H Q *ᵥ pinv (chargeGram V β H Q) *ᵥ chargeVec V β H J Q =
        chargeVec V β H J Q ∧
      chargeVec V β H J Q ⬝ᵥ pinv (chargeGram V β H Q) *ᵥ chargeVec V β H J Q ≤
        e.plateau V β J := by
  have h := pinv_form_le (chargeGram_posSemidef e hQ hc hV hβ).isHermitian
    (b := chargeVec V β H J Q) (a := e.plateau V β J) (fun c => by
      have h1 := e.conservedForm_nonneg hV hβ
        (centered β H J - combination c fun a => centered β H (Q a))
      rw [plateau_sub e hJ hQ hc] at h1
      simpa using h1)
  simpa using h

end Charges

/-! ## The statements of Theorem 2 -/

/-- **Theorem 2, item 1.** The least trial bound over all Hermitian test operators is the Drude
weight, at every positive temperature and at temperature zero. One and the same Hermitian test
operator attains it at all temperatures. -/
theorem theorem_2_saturation [Nonempty n] {H : ℝ → Matrix n n ℂ} (hH : IsTwist H)
    (e : EigenBasis (H 0)) {V : ℝ} (hV : 0 < V) :
    (e.optimalTest (current H)).IsHermitian ∧
    (∀ β, 0 < β →
      IsLeast (trialOne V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H) '' {O | O.IsHermitian})
        (e.drude V β (current H) (diamagnetic H)) ∧
      trialOne V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H) (e.optimalTest (current H)) =
        e.drude V β (current H) (diamagnetic H)) ∧
    IsLeast (trialOne V e.groundState (H 0) (current H) (diamagnetic H) '' {O | O.IsHermitian})
      (e.drudeZero V (current H) (diamagnetic H)) ∧
    trialOne V e.groundState (H 0) (current H) (diamagnetic H) (e.optimalTest (current H)) =
      e.drudeZero V (current H) (diamagnetic H) := by
  have hJ := hH.current_isHermitian
  have h0 : e.drudeZero V (current H) (diamagnetic H) =
      V⁻¹ * (expect e.groundState (diamagnetic H)).re
        - e.regularWeight V e.groundProb (current H) :=
    (e.tendsto_drude V (current H) (diamagnetic H)).limUnder_eq
  have h1 := e.isLeast_trial e.elem_groundState e.passive_groundProb hV hJ (diamagnetic H)
  rw [h0]
  exact ⟨e.optimalTest_isHermitian hJ, fun β hβ =>
    e.isLeast_trial (e.elem_gibbs β) (e.passive_prob hβ) hV hJ (diamagnetic H), h1.1, h1.2⟩

/-- **Theorem 2, item 2, the two-sided bracket.** For conserved Hermitian charges and Hermitian test
operators, Mazur's projection bounds the plateau from below, and the Schur complement bounds the
Drude weight from above. If the stiffness is nonnegative, the plateau is at most the Drude weight,
and all four quantities stand in one chain. -/
theorem theorem_2_bracket [Nonempty n] {H : ℝ → Matrix n n ℂ} (hH : IsTwist H)
    (e : EigenBasis (H 0)) {Q : ι → Matrix n n ℂ} (hQ : ∀ a, (Q a).IsHermitian)
    (hc : ∀ a, ⁅H 0, Q a⁆ = 0) {O : κ → Matrix n n ℂ} (hO : ∀ μ, (O μ).IsHermitian) {V β : ℝ}
    (hV : 0 < V) (hβ : 0 < β) :
    mazurBound V β (H 0) (current H) Q ≤ e.plateau V β (current H) ∧
    e.drude V β (current H) (diamagnetic H) = stiffness V β H + e.plateau V β (current H) ∧
    e.drude V β (current H) (diamagnetic H) ≤
      schurBound V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H) O ∧
    (0 ≤ stiffness V β H → e.plateau V β (current H) ≤ e.drude V β (current H)
        (diamagnetic H)) := by
  have h1 := theorem_1 hH e hO hV hβ
  have h2 := drude_eq_stiffness_add_plateau_of_ne_zero hH e (V := V) hβ.ne'
  exact ⟨(mazur e hH.current_isHermitian hQ hc hV hβ.le).2, h2, h1.2.1,
    fun h => by rw [h2]; exact le_add_of_nonneg_left h⟩

/-- The stiffness is nonnegative if `θ = 0` is a local minimum of the free energy, in particular if
it is a global one. -/
theorem stiffness_nonneg_of_isLocalMin [Nonempty n] {H : ℝ → Matrix n n ℂ} (hH : IsTwist H)
    {V β : ℝ} (hV : 0 < V) (hβ : 0 < β)
    (hmin : IsLocalMin (fun θ => freeEnergy β (H θ)) 0) : 0 ≤ stiffness V β H := by
  refine mul_nonneg (inv_nonneg.2 hV.le) ?_
  by_contra hneg
  rw [not_le] at hneg
  have hd := hH.eventually_hasDerivAt.self_of_nhds
  have hF := hasDerivAt_freeEnergy hβ.ne' (hH.1 0) hd
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero hF.continuousAt
  have hconst : (fun θ => freeEnergy β (H θ)) =ᶠ[𝓝 0] fun _ => freeEnergy β (H 0) := by
    filter_upwards [hmin, hmax] with θ h1 h2
    exact le_antisymm h2 h1
  have h3 : (deriv fun θ => freeEnergy β (H θ)) =ᶠ[𝓝 0] fun _ => 0 := by
    refine hconst.deriv.trans (Eventually.of_forall fun θ => ?_)
    simp
  rw [h3.deriv_eq, deriv_const] at hneg
  exact lt_irrefl _ hneg

/-- The part of an operator that conserves the energy. -/
noncomputable def EigenBasis.conservedPart {H : Matrix n n ℂ} (e : EigenBasis H)
    (A : Matrix n n ℂ) : Matrix n n ℂ :=
  e.vec * (of fun i j => if e.energy i = e.energy j then e.elem A i j else 0) * e.vecᴴ

theorem EigenBasis.elem_conservedPart {H : Matrix n n ℂ} (e : EigenBasis H) (A : Matrix n n ℂ)
    (i j : n) : e.elem (e.conservedPart A) i j =
      if e.energy i = e.energy j then e.elem A i j else 0 := by
  rw [conservedPart, elem_conj, of_apply]

/-- **Theorem 2, item 2, closing the bracket.** If the charges span all conserved Hermitian
operators, Mazur's lower bound equals the plateau. If the test operators span all commutators
`i [H, X]` with Hermitian `X`, the upper bound equals the Drude weight. So for vanishing stiffness
both sides of the bracket are equal. -/
theorem theorem_2_closing [Nonempty n] {H : ℝ → Matrix n n ℂ} (hH : IsTwist H)
    (e : EigenBasis (H 0)) {Q : ι → Matrix n n ℂ} (hQ : ∀ a, (Q a).IsHermitian)
    (hc : ∀ a, ⁅H 0, Q a⁆ = 0) {O : κ → Matrix n n ℂ} (hO : ∀ μ, (O μ).IsHermitian)
    (hspanQ : ∀ X : Matrix n n ℂ, X.IsHermitian → ⁅H 0, X⁆ = 0 → ∃ c : ι → ℝ, combination c Q = X)
    (hspanO : ∀ X : Matrix n n ℂ, X.IsHermitian →
      ∃ c : κ → ℝ, combination c O = Complex.I • ⁅H 0, X⁆)
    {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) :
    mazurBound V β (H 0) (current H) Q = e.plateau V β (current H) ∧
    schurBound V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H) O =
      e.drude V β (current H) (diamagnetic H) ∧
    (stiffness V β H = 0 → mazurBound V β (H 0) (current H) Q =
      schurBound V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H) O) := by
  have hJ := hH.current_isHermitian
  have hm := mazur e hJ hQ hc hV hβ.le
  have hherm : ∀ A : Matrix n n ℂ, (e.elem A).IsHermitian → A.IsHermitian := by
    intro A hA
    rw [← e.conj_elem A, IsHermitian, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hA.eq, mul_assoc]
  have h1 : chargeVec V β (H 0) (current H) Q ⬝ᵥ pinv (chargeGram V β (H 0) Q) *ᵥ
      chargeVec V β (H 0) (current H) Q = e.plateau V β (current H) := by
    refine le_antisymm hm.2 ?_
    have hP : (e.conservedPart (current H)).IsHermitian := by
      refine hherm _ ?_
      ext i j
      rw [conjTranspose_apply, e.elem_conservedPart, e.elem_conservedPart]
      by_cases h : e.energy i = e.energy j
      · rw [ite_eq_left h, ite_eq_left h.symm, (e.elem_isHermitian hJ).apply i j]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]
    have hPc : ⁅H 0, e.conservedPart (current H)⁆ = 0 := by
      have h : e.elem ⁅H 0, e.conservedPart (current H)⁆ = 0 := by
        ext i j
        rw [e.elem_lie_self, e.elem_conservedPart, Matrix.zero_apply]
        split_ifs with h
        · rw [h, sub_self, zero_mul]
        · rw [mul_zero]
      rw [← e.conj_elem ⁅H 0, _⁆, h, mul_zero, zero_mul]
    obtain ⟨c, hc'⟩ := hspanQ _ hP hPc
    have hzero := plateau_sub e hJ hQ hc V β c
    have hmean : expect (gibbs β (H 0)) (e.conservedPart (current H)) =
        expect (gibbs β (H 0)) (current H) := by
      rw [e.expect_eq (e.elem_gibbs β), e.expect_eq (e.elem_gibbs β)]
      exact Finset.sum_congr rfl fun i _ => by rw [e.elem_conservedPart, ite_eq_left rfl]
    have hcomb : combination c (fun a => centered β (H 0) (Q a)) =
        centered β (H 0) (e.conservedPart (current H)) := by
      rw [centered, ← hc', combination, combination, expect_sum, Finset.sum_smul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [centered, smul_sub, expect_smul, smul_smul]
    have hlhs : e.conservedForm V β
        (centered β (H 0) (current H) - combination c fun a => centered β (H 0) (Q a))
        (centered β (H 0) (current H) - combination c fun a => centered β (H 0) (Q a)) = 0 := by
      rw [e.conservedForm_self, hcomb]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_)
      split_ifs with h
      · rw [e.elem_sub, Matrix.sub_apply, e.elem_centered, e.elem_centered, hmean,
          e.elem_conservedPart, ite_eq_left h, sub_self]
        simp
      · rfl
    rw [hlhs] at hzero
    have hmin := pinv_form_min (chargeGram_posSemidef e hQ hc hV hβ.le) hm.1 c
    linarith
  have h2 : schurBound V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H) O =
      e.drude V β (current H) (diamagnetic H) := by
    have hs := e.schur (e.elem_gibbs β) (e.passive_prob hβ) hV (current H) (diamagnetic H) hO
    refine le_antisymm ?_ hs.1
    -- the optimal test operator is itself a commutator with `H`
    let X : Matrix n n ℂ := e.vec * (of fun i j => if e.energy i = e.energy j then 0 else
      -(e.elem (current H) i j) / (((e.energy j - e.energy i) ^ 2 : ℝ) : ℂ)) * e.vecᴴ
    have hXe : ∀ i j, e.elem X i j = if e.energy i = e.energy j then 0 else
        -(e.elem (current H) i j) / (((e.energy j - e.energy i) ^ 2 : ℝ) : ℂ) := by
      intro i j
      rw [e.elem_conj, of_apply]
    have hX : X.IsHermitian := by
      refine hherm _ ?_
      ext i j
      rw [conjTranspose_apply, hXe, hXe]
      by_cases h : e.energy i = e.energy j
      · rw [ite_eq_left h, ite_eq_left h.symm, star_zero]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ← (e.elem_isHermitian hJ).apply i j]
        simp only [RCLike.star_def, map_div₀, map_neg, Complex.conj_ofReal]
        rw [← neg_sub (e.energy i) (e.energy j), neg_sq]
    have hopt : Complex.I • ⁅H 0, X⁆ = e.optimalTest (current H) := by
      rw [← e.conj_elem (Complex.I • ⁅H 0, X⁆), ← e.conj_elem (e.optimalTest (current H))]
      congr 2
      ext i j
      rw [e.elem_smul, Matrix.smul_apply, e.elem_lie_self, hXe, e.elem_optimalTest, smul_eq_mul]
      by_cases h : e.energy i = e.energy j
      · rw [ite_eq_left h, ite_eq_left h, mul_zero, mul_zero]
      · have h3 : (e.energy j : ℂ) - e.energy i ≠ 0 := by
          rw [← Complex.ofReal_sub]
          exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (Ne.symm h))
        rw [ite_eq_right h, ite_eq_right h]
        push_cast
        field_simp
        ring
    obtain ⟨c, hcO⟩ := hspanO X hX
    have h4 := hs.2.2 ⟨c, rfl⟩
    have h5 := (e.isLeast_trial (e.elem_gibbs β) (e.passive_prob hβ) hV hJ (diamagnetic H)).2
    rw [trialBound, ← staticLin_combination, ← staticForm_combination, hcO, hopt, h5] at h4
    exact h4
  refine ⟨h1, h2, fun h0 => ?_⟩
  rw [show mazurBound V β (H 0) (current H) Q = _ from h1, h2,
    drude_eq_stiffness_add_plateau_of_ne_zero hH e hβ.ne', h0, zero_add]

end MazurDual
