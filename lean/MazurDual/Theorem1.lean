/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.ZeroTemp

/-!
# Lemma 1 and Theorem 1

The static collapse of the inner product of Bogoliubov, Kubo and Mori, and the universal Schur
complement bound on the superfluid stiffness and on the Drude weight.
-/

@[expose] public section

open Matrix Filter Topology

namespace MazurDual

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Nonempty n] in
theorem gibbs_isHermitian {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (gibbs β H).IsHermitian :=
  (EigenBasis.ofHermitian hH).isHermitian_of_elem ((EigenBasis.ofHermitian hH).elem_gibbs β)

omit [Nonempty n] in
theorem lie_sub_smul_one (J O : Matrix n n ℂ) (c : ℂ) : ⁅J - c • 1, O⁆ = ⁅J, O⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  abel

/-- **Lemma 1, the static collapse.** For Hermitian operators, the inner product with `i [H, O μ]`
is an equal-time expectation value: `b μ` for the current, with or without its mean value, and
`M μ ν` for `i [H, O ν]`. Both are real. The matrix `M` is symmetric and positive semidefinite, and
`b` lies in its range. -/
theorem lemma_1 {H J : Matrix n n ℂ} (hH : H.IsHermitian) (hJ : J.IsHermitian)
    {O : κ → Matrix n n ℂ} (hO : ∀ μ, (O μ).IsHermitian) {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) :
    (∀ μ, bkm V β H (Complex.I • ⁅H, O μ⁆) (J - expect (gibbs β H) J • 1) =
        bkm V β H (Complex.I • ⁅H, O μ⁆) J ∧
      bkm V β H (Complex.I • ⁅H, O μ⁆) J =
        (V : ℂ)⁻¹ * expect (gibbs β H) (Complex.I • ⁅J, O μ⁆) ∧
      (V : ℂ)⁻¹ * expect (gibbs β H) (Complex.I • ⁅J, O μ⁆) =
        staticVec V (gibbs β H) J O μ) ∧
    (∀ μ ν, bkm V β H (Complex.I • ⁅H, O μ⁆) (Complex.I • ⁅H, O ν⁆) =
        (V : ℂ)⁻¹ * expect (gibbs β H) ⁅O μ, ⁅H, O ν⁆⁆ ∧
      (V : ℂ)⁻¹ * expect (gibbs β H) ⁅O μ, ⁅H, O ν⁆⁆ =
        (2 * V : ℂ)⁻¹ * expect (gibbs β H) (⁅O μ, ⁅H, O ν⁆⁆ + ⁅O ν, ⁅H, O μ⁆⁆) ∧
      (V : ℂ)⁻¹ * expect (gibbs β H) ⁅O μ, ⁅H, O ν⁆⁆ =
        staticGram V (gibbs β H) H O μ ν) ∧
    (staticGram V (gibbs β H) H O).IsSymm ∧ (staticGram V (gibbs β H) H O).PosSemidef ∧
    staticVec V (gibbs β H) J O ∈ Set.range (staticGram V (gibbs β H) H O).mulVec := by
  have e := EigenBasis.ofHermitian hH
  have hρ := gibbs_isHermitian hH β
  have hM : ∀ μ ν, (V : ℂ)⁻¹ * expect (gibbs β H) ⁅O μ, ⁅H, O ν⁆⁆ =
      staticGram V (gibbs β H) H O μ ν := by
    intro μ ν
    rw [staticGram, of_apply, staticForm, ← expect_real hρ (isHermitian_lie_lie (hO μ) hH (hO ν))]
    push_cast
    rfl
  have hs : (staticGram V (gibbs β H) H O).IsSymm := by
    ext μ ν
    exact e.staticForm_comm (e.elem_gibbs β) V (O ν) (O μ)
  refine ⟨fun μ => ⟨?_, e.bkm_lie V β (hO μ) J, ?_⟩, fun μ ν => ⟨?_, ?_, hM μ ν⟩, hs,
    e.staticGram_posSemidef (e.elem_gibbs β) (e.passive_prob hβ) hV hO,
    ⟨_, e.staticGram_mulVec_pinv (e.elem_gibbs β) (e.passive_prob hβ) hV J hO⟩⟩
  · rw [e.bkm_lie V β (hO μ), e.bkm_lie V β (hO μ), lie_sub_smul_one]
  · rw [staticVec, staticLin, ← expect_real hρ (isHermitian_I_smul_lie hJ (hO μ))]
    push_cast
    rfl
  · rw [e.bkm_lie V β (hO μ)]
    congr 2
    simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul,
      Complex.I_mul_I]
    rw [neg_one_smul, neg_sub]
  · have h1 : (V : ℂ)⁻¹ * expect (gibbs β H) ⁅O ν, ⁅H, O μ⁆⁆ =
        (V : ℂ)⁻¹ * expect (gibbs β H) ⁅O μ, ⁅H, O ν⁆⁆ := by
      rw [hM, hM]
      exact_mod_cast hs.apply μ ν
    rw [expect_add, mul_add, mul_inv, mul_assoc, mul_assoc, h1]
    ring

/-- **Lemma 1 at temperature zero.** At fixed volume the correlators `b` and `M` converge to those
of the equal-weight mixture of all ground states, for which `M` is positive semidefinite and `b`
lies in its range as well, also when the ground state is degenerate. -/
theorem lemma_1_zero {H J : Matrix n n ℂ} (e : EigenBasis H) {O : κ → Matrix n n ℂ}
    (hO : ∀ μ, (O μ).IsHermitian) {V : ℝ} (hV : 0 < V) :
    Tendsto (fun β => gibbs β H) atTop (𝓝 e.groundState) ∧
    Tendsto (fun β => staticVec V (gibbs β H) J O) atTop (𝓝 (staticVec V e.groundState J O)) ∧
    Tendsto (fun β => staticGram V (gibbs β H) H O) atTop (𝓝 (staticGram V e.groundState H O)) ∧
    (staticGram V e.groundState H O).PosSemidef ∧
    staticVec V e.groundState J O ∈ Set.range (staticGram V e.groundState H O).mulVec := by
  refine ⟨e.tendsto_gibbs, ?_, ?_,
    e.staticGram_posSemidef e.elem_groundState e.passive_groundProb hV hO,
    ⟨_, e.staticGram_mulVec_pinv e.elem_groundState e.passive_groundProb hV J hO⟩⟩
  · exact tendsto_pi_nhds.2 fun μ =>
      ((Complex.continuous_re.tendsto _).comp (e.tendsto_expect _)).const_mul _
  · exact tendsto_pi_nhds.2 fun μ => tendsto_pi_nhds.2 fun ν =>
      ((Complex.continuous_re.tendsto _).comp (e.tendsto_expect _)).const_mul _

/-- **Theorem 1, the universal static Schur complement bound** for Hermitian test operators, at
positive temperature. The stiffness is at most the Drude weight, and the Drude weight is at most
`V⁻¹ ⟨K⟩ - bᵀ M⁺ b`, which is the least value of the quadratic trial bound. -/
theorem theorem_1 {H : ℝ → Matrix n n ℂ} (hH : IsTwist H) (e : EigenBasis (H 0))
    {O : κ → Matrix n n ℂ} (hO : ∀ μ, (O μ).IsHermitian) {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) :
    stiffness V β H ≤ e.drude V β (current H) (diamagnetic H) ∧
    e.drude V β (current H) (diamagnetic H) ≤
      schurBound V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H) O ∧
    IsLeast (Set.range (trialBound V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H) O))
      (schurBound V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H) O) := by
  have h := e.schur (e.elem_gibbs β) (e.passive_prob hβ) hV (current H) (diamagnetic H) hO
  refine ⟨?_, h.1, h.2⟩
  rw [drude_eq_stiffness_add_plateau_of_ne_zero hH e hβ.ne']
  exact le_add_of_nonneg_right (e.plateau_nonneg hV hβ.le _)

/-- **Theorem 1 at temperature zero.** For a twist of class `C²` both limits `β → ∞` exist, the one of the stiffness
possibly as `-∞`, and for Hermitian test operators the bound holds with the correlators of the ground-state mixture. -/
theorem theorem_1_zero {H : ℝ → Matrix n n ℂ} (hH : IsTwist H) (e : EigenBasis (H 0))
    {O : κ → Matrix n n ℂ} (hO : ∀ μ, (O μ).IsHermitian) {V : ℝ} (hV : 0 < V) :
    Tendsto (fun β => (stiffness V β H : EReal)) atTop (𝓝 (stiffnessZero V H)) ∧
    Tendsto (fun β => e.drude V β (current H) (diamagnetic H)) atTop
      (𝓝 (e.drudeZero V (current H) (diamagnetic H))) ∧
    stiffnessZero V H ≤ (e.drudeZero V (current H) (diamagnetic H) : EReal) ∧
    e.drudeZero V (current H) (diamagnetic H) ≤
      schurBound V e.groundState (H 0) (current H) (diamagnetic H) O ∧
    IsLeast (Set.range (trialBound V e.groundState (H 0) (current H) (diamagnetic H) O))
      (schurBound V e.groundState (H 0) (current H) (diamagnetic H) O) := by
  have h1 : Tendsto (fun β => (stiffness V β H : EReal)) atTop (𝓝 (stiffnessZero V H)) :=
    tendsto_nhds_limUnder ⟨_, tendsto_stiffness hH e hV⟩
  have h2 := e.tendsto_drude V (current H) (diamagnetic H)
  have h3 : e.drudeZero V (current H) (diamagnetic H) =
      V⁻¹ * (expect e.groundState (diamagnetic H)).re
        - e.regularWeight V e.groundProb (current H) := h2.limUnder_eq
  rw [← h3] at h2
  have h := e.schur e.elem_groundState e.passive_groundProb hV (current H) (diamagnetic H) hO
  refine ⟨h1, h2, ?_, h3 ▸ h.1, h.2⟩
  refine le_of_tendsto_of_tendsto h1 ((continuous_coe_real_ereal.tendsto _).comp h2) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  exact EReal.coe_le_coe_iff.2 (theorem_1 hH e hO hV hβ).1

/-- **Theorem 1, monotonicity.** A larger family of Hermitian test operators gives a bound that is
at least as good, at every positive temperature and at temperature zero. -/
theorem theorem_1_mono {κ' : Type*} [Fintype κ'] [DecidableEq κ'] {H J K : Matrix n n ℂ}
    (e : EigenBasis H) {O : κ → Matrix n n ℂ} {O' : κ' → Matrix n n ℂ}
    (hO' : ∀ μ, (O' μ).IsHermitian) (hsub : Set.range O ⊆ Set.range O') {V : ℝ} (hV : 0 < V) :
    (∀ β, 0 < β → schurBound V (gibbs β H) H J K O' ≤ schurBound V (gibbs β H) H J K O) ∧
    schurBound V e.groundState H J K O' ≤ schurBound V e.groundState H J K O := by
  classical
  have hO : ∀ μ, (O μ).IsHermitian := fun μ => by
    obtain ⟨ν, hν⟩ := hsub ⟨μ, rfl⟩
    exact hν ▸ hO' ν
  choose f hf using fun μ => hsub ⟨μ, rfl⟩
  have key : ∀ (ρ : Matrix n n ℂ) (p : n → ℝ), (e.elem ρ = diagonal fun i => (p i : ℂ)) →
      e.Passive p → schurBound V ρ H J K O' ≤ schurBound V ρ H J K O := by
    intro ρ p hρ hp
    obtain ⟨c, hc⟩ := (e.schur hρ hp hV J K hO).2.1
    have h := (e.schur hρ hp hV J K hO').2.2
      ⟨fun ν => ∑ μ ∈ Finset.univ.filter fun μ => f μ = ν, c μ, rfl⟩
    refine h.trans (le_of_eq ?_)
    have hcomb : combination (fun ν => ∑ μ ∈ Finset.univ.filter fun μ => f μ = ν, c μ) O' =
        combination c O := by
      simp only [combination, Complex.ofReal_sum, Finset.sum_smul]
      rw [← Finset.sum_fiberwise (s := Finset.univ) (g := f)]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ hμ => ?_
      rw [← hf μ, (Finset.mem_filter.1 hμ).2]
    rw [← hc, trialBound, trialBound, ← staticLin_combination, ← staticForm_combination,
      ← staticLin_combination, ← staticForm_combination, hcomb]
  exact ⟨fun β hβ => key _ _ (e.elem_gibbs β) (e.passive_prob hβ),
    key _ _ e.elem_groundState e.passive_groundProb⟩

end MazurDual
