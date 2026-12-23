/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Collapse
public import MazurDual.Pinv

/-!
# The Schur complement bound for mixtures of eigenstates

The arguments of this file hold for every state that is diagonal in the eigenbasis and gives lower
levels at least the probability of higher ones. Gibbs states and the ground-state mixture are of
this kind, so temperature zero needs no separate proof.
-/

@[expose] public section

open Matrix

namespace MazurDual

variable {n : Type*} [Fintype n] [DecidableEq n] {κ : Type*} [Fintype κ] [DecidableEq κ]

namespace EigenBasis

variable {H : Matrix n n ℂ} (e : EigenBasis H)

/-- Different probabilities belong to different energies, the larger one to the lower energy. -/
def Passive (p : n → ℝ) : Prop :=
  ∀ i j, p i ≠ p j → 0 < (p i - p j) * (e.energy j - e.energy i)

theorem passive_prob {β : ℝ} (hβ : 0 < β) : e.Passive (e.prob β) := by
  have key : ∀ i j, e.energy i < e.energy j → e.prob β j < e.prob β i := by
    intro i j h
    rw [prob, prob]
    refine div_lt_div_of_pos_right (Real.exp_lt_exp.2 ?_)
      (Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨i, Finset.mem_univ i⟩)
    nlinarith
  intro i j hij
  rcases lt_trichotomy (e.energy i) (e.energy j) with h | h | h
  · exact mul_pos (sub_pos.2 (key i j h)) (sub_pos.2 h)
  · exact absurd (e.prob_congr h) hij
  · exact mul_pos_of_neg_of_neg (sub_neg.2 (key j i h)) (sub_neg.2 h)

theorem passive_groundProb : e.Passive e.groundProb := by
  have hpos : ∀ i, (∀ j, e.energy i ≤ e.energy j) →
      (0 : ℝ) < ((Finset.univ.filter fun i => ∀ j, e.energy i ≤ e.energy j).card : ℝ)⁻¹ :=
    fun i hi => inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, by simpa using hi⟩))
  have key : ∀ i j, (∀ k, e.energy i ≤ e.energy k) → ¬ (∀ k, e.energy j ≤ e.energy k) →
      e.energy i < e.energy j := by
    intro i j hi hj
    refine lt_of_le_of_ne (hi j) fun h => hj fun k => h ▸ hi k
  intro i j hij
  rw [groundProb, groundProb] at hij ⊢
  by_cases hi : ∀ k, e.energy i ≤ e.energy k <;> by_cases hj : ∀ k, e.energy j ≤ e.energy k
  · rw [ite_eq_left hi, ite_eq_left hj] at hij
    exact absurd rfl hij
  · rw [ite_eq_left hi, ite_eq_right hj, sub_zero]
    exact mul_pos (hpos i hi) (sub_pos.2 (key i j hi hj))
  · rw [ite_eq_right hi, ite_eq_left hj, zero_sub]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (hpos j hj)) (sub_neg.2 (key j i hj hi))
  · rw [ite_eq_right hi, ite_eq_right hj] at hij
    exact absurd rfl hij

variable {e} {p : n → ℝ} {ρ : Matrix n n ℂ}

theorem Passive.eq_of_energy (hp : e.Passive p) {i j : n} (h : e.energy i = e.energy j) :
    p i = p j := by
  by_contra hij
  have := hp i j hij
  rw [h, sub_self, mul_zero] at this
  exact lt_irrefl _ this

theorem Passive.weight_nonneg (hp : e.Passive p) (i j : n) :
    0 ≤ (p i - p j) * (e.energy j - e.energy i) := by
  by_cases h : p i = p j
  · rw [h, sub_self, zero_mul]
  · exact (hp i j h).le

theorem Passive.regularWeight_nonneg (hp : e.Passive p) {V : ℝ} (hV : 0 < V) (J : Matrix n n ℂ) :
    0 ≤ e.regularWeight V p J := by
  refine mul_nonneg (inv_nonneg.2 hV.le) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => ?_)
  split_ifs with h
  · exact le_rfl
  · refine mul_nonneg ?_ (sq_nonneg _)
    have h1 : e.energy j - e.energy i ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    rw [← mul_div_mul_right _ _ h1]
    exact div_nonneg (hp.weight_nonneg i j) (mul_self_nonneg _)

variable (e)

theorem staticLin_eq (hρ : e.elem ρ = diagonal fun i => (p i : ℂ)) (V : ℝ) (J O : Matrix n n ℂ) :
    staticLin V ρ J O = V⁻¹ * ∑ i, ∑ j,
      (p i - p j) * (Complex.I * (e.elem J i j * e.elem O j i)).re := by
  rw [staticLin, expect_smul, e.expect_lie hρ, Finset.mul_sum, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.re_ofReal_mul]
  congr 1
  ring

theorem staticForm_eq (hρ : e.elem ρ = diagonal fun i => (p i : ℂ)) (V : ℝ)
    (O O' : Matrix n n ℂ) :
    staticForm V ρ H O O' = V⁻¹ * ∑ i, ∑ j,
      (p i - p j) * (e.energy j - e.energy i) * (e.elem O i j * e.elem O' j i).re := by
  rw [staticForm, e.expect_lie hρ, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e.elem_lie_self, ← Complex.re_ofReal_mul]
  congr 1
  push_cast
  ring

/-- The matrix `M` is symmetric. -/
theorem staticForm_comm (hρ : e.elem ρ = diagonal fun i => (p i : ℂ)) (V : ℝ)
    (O O' : Matrix n n ℂ) : staticForm V ρ H O O' = staticForm V ρ H O' O := by
  rw [e.staticForm_eq hρ, e.staticForm_eq hρ, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (e.elem O j i)]
  ring

theorem staticForm_self (hρ : e.elem ρ = diagonal fun i => (p i : ℂ)) (V : ℝ)
    {O : Matrix n n ℂ} (hO : O.IsHermitian) :
    staticForm V ρ H O O = V⁻¹ * ∑ i, ∑ j,
      (p i - p j) * (e.energy j - e.energy i) * ‖e.elem O i j‖ ^ 2 := by
  rw [e.staticForm_eq hρ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← (e.elem_isHermitian hO).apply j i, RCLike.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- **The exact remainder.** The trial bound of `O` exceeds the Drude weight by the spectral weight
of `J - i [H, O]` at nonzero frequency. -/
theorem trial_eq (hρ : e.elem ρ = diagonal fun i => (p i : ℂ)) (hp : e.Passive p) (V : ℝ)
    (J : Matrix n n ℂ) {O : Matrix n n ℂ} (hO : O.IsHermitian) :
    e.regularWeight V p J - 2 * staticLin V ρ J O + staticForm V ρ H O O =
      e.regularWeight V p (J - Complex.I • ⁅H, O⁆) := by
  rw [e.staticLin_eq hρ, e.staticForm_self hρ V hO, regularWeight, regularWeight, mul_left_comm,
    ← mul_sub, ← mul_add]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : e.energy i = e.energy j
  · rw [ite_eq_left h, ite_eq_left h, hp.eq_of_energy h, sub_self]
    ring
  · have h1 : e.energy j - e.energy i ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    rw [ite_eq_right h, ite_eq_right h, elem_sub, Matrix.sub_apply, elem_smul, Matrix.smul_apply,
      elem_lie_self, ← (e.elem_isHermitian hO).apply j i, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, smul_eq_mul, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      RCLike.star_def, Complex.conj_re, Complex.conj_im]
    field_simp
    ring

theorem staticForm_nonneg (hρ : e.elem ρ = diagonal fun i => (p i : ℂ)) (hp : e.Passive p)
    {V : ℝ} (hV : 0 < V) {O : Matrix n n ℂ} (hO : O.IsHermitian) : 0 ≤ staticForm V ρ H O O := by
  rw [e.staticForm_self hρ V hO]
  exact mul_nonneg (inv_nonneg.2 hV.le) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hp.weight_nonneg i j) (sq_nonneg _))

/-- If `M(O, O)` vanishes, then `b(O)` vanishes, for all currents. -/
theorem staticLin_eq_zero (hρ : e.elem ρ = diagonal fun i => (p i : ℂ)) (hp : e.Passive p)
    {V : ℝ} (hV : 0 < V) {O : Matrix n n ℂ} (hO : O.IsHermitian)
    (h : staticForm V ρ H O O = 0) (J : Matrix n n ℂ) : staticLin V ρ J O = 0 := by
  have h0 : ∀ i j, 0 ≤ (p i - p j) * (e.energy j - e.energy i) * ‖e.elem O i j‖ ^ 2 :=
    fun i j => mul_nonneg (hp.weight_nonneg i j) (sq_nonneg _)
  rw [e.staticForm_self hρ V hO, mul_eq_zero, or_iff_right (inv_ne_zero hV.ne'),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => h0 i j] at h
  rw [e.staticLin_eq hρ]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h0 i j).1 (h i hi) j hj
  by_cases hij : p i = p j
  · rw [hij, sub_self, zero_mul]
  · have h2 : e.elem O i j = 0 := by simpa [(hp i j hij).ne'] using h1
    rw [← (e.elem_isHermitian hO).apply j i, h2]
    simp

end EigenBasis

/-! ## Families of test operators -/

omit [Fintype n] [DecidableEq n] [DecidableEq κ] in
theorem combination_isHermitian (c : κ → ℝ) {O : κ → Matrix n n ℂ}
    (hO : ∀ μ, (O μ).IsHermitian) : (combination c O).IsHermitian := by
  rw [IsHermitian, combination, conjTranspose_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [conjTranspose_smul, (hO μ).eq, RCLike.star_def, Complex.conj_ofReal]

omit [DecidableEq n] [DecidableEq κ] in
theorem lie_combination (A : Matrix n n ℂ) (c : κ → ℝ) (O : κ → Matrix n n ℂ) :
    ⁅A, combination c O⁆ = ∑ μ, (c μ : ℂ) • ⁅A, O μ⁆ := by
  simp only [combination, Ring.lie_def, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, smul_sub, Finset.sum_sub_distrib]

omit [DecidableEq n] [DecidableEq κ] in
theorem combination_lie (A : Matrix n n ℂ) (c : κ → ℝ) (O : κ → Matrix n n ℂ) :
    ⁅combination c O, A⁆ = ∑ μ, (c μ : ℂ) • ⁅O μ, A⁆ := by
  simp only [combination, Ring.lie_def, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, smul_sub, Finset.sum_sub_distrib]

omit [DecidableEq κ] in
theorem staticLin_combination (V : ℝ) (ρ J : Matrix n n ℂ) (O : κ → Matrix n n ℂ) (c : κ → ℝ) :
    staticLin V ρ J (combination c O) = c ⬝ᵥ staticVec V ρ J O := by
  rw [staticLin, lie_combination, Finset.smul_sum, expect_sum, Complex.re_sum, Finset.mul_sum,
    dotProduct]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [smul_comm, expect_smul, Complex.re_ofReal_mul, staticVec, staticLin]
  ring

omit [DecidableEq κ] in
theorem staticForm_combination_left (V : ℝ) (ρ H X : Matrix n n ℂ) (O : κ → Matrix n n ℂ)
    (c : κ → ℝ) :
    staticForm V ρ H (combination c O) X = ∑ μ, c μ * staticForm V ρ H (O μ) X := by
  rw [staticForm, combination_lie, expect_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [expect_smul, Complex.re_ofReal_mul, staticForm]
  ring

omit [DecidableEq κ] in
theorem staticForm_combination_right (V : ℝ) (ρ H X : Matrix n n ℂ) (O : κ → Matrix n n ℂ)
    (c : κ → ℝ) :
    staticForm V ρ H X (combination c O) = ∑ ν, staticForm V ρ H X (O ν) * c ν := by
  rw [staticForm, lie_combination H, ← combination, lie_combination, expect_sum, Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [expect_smul, Complex.re_ofReal_mul, staticForm]
  ring

omit [DecidableEq κ] in
theorem staticForm_combination (V : ℝ) (ρ H : Matrix n n ℂ) (O : κ → Matrix n n ℂ) (c : κ → ℝ) :
    staticForm V ρ H (combination c O) (combination c O) = c ⬝ᵥ staticGram V ρ H O *ᵥ c := by
  rw [staticForm_combination_left]
  simp only [staticForm_combination_right]
  rfl

namespace EigenBasis

variable {H : Matrix n n ℂ} (e : EigenBasis H) {p : n → ℝ} {ρ : Matrix n n ℂ}

/-- The matrix `M` is positive semidefinite. -/
theorem staticGram_posSemidef (hρ : e.elem ρ = diagonal fun i => (p i : ℂ)) (hp : e.Passive p)
    {V : ℝ} (hV : 0 < V) {O : κ → Matrix n n ℂ} (hO : ∀ μ, (O μ).IsHermitian) :
    (staticGram V ρ H O).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c => ?_
  · ext μ ν
    exact e.staticForm_comm hρ V (O ν) (O μ)
  · rw [star_trivial, ← staticForm_combination]
    exact e.staticForm_nonneg hρ hp hV (combination_isHermitian c hO)

/-- The vector `b` lies in the range of the matrix `M`, and `M⁺ b` is a preimage. -/
theorem staticGram_mulVec_pinv (hρ : e.elem ρ = diagonal fun i => (p i : ℂ)) (hp : e.Passive p)
    {V : ℝ} (hV : 0 < V) (J : Matrix n n ℂ) {O : κ → Matrix n n ℂ}
    (hO : ∀ μ, (O μ).IsHermitian) :
    staticGram V ρ H O *ᵥ pinv (staticGram V ρ H O) *ᵥ staticVec V ρ J O = staticVec V ρ J O := by
  refine mulVec_pinv (e.staticGram_posSemidef hρ hp hV hO).isHermitian fun c hc => ?_
  rw [star_trivial, ← staticLin_combination]
  refine e.staticLin_eq_zero hρ hp hV (combination_isHermitian c hO) ?_ J
  rw [staticForm_combination, hc, dotProduct_zero]

/-- The trial bound is the Schur complement bound plus a square. -/
theorem trialBound_eq (hρ : e.elem ρ = diagonal fun i => (p i : ℂ)) (hp : e.Passive p)
    {V : ℝ} (hV : 0 < V) (J K : Matrix n n ℂ) {O : κ → Matrix n n ℂ}
    (hO : ∀ μ, (O μ).IsHermitian) (c : κ → ℝ) :
    trialBound V ρ H J K O c = schurBound V ρ H J K O +
      (c - pinv (staticGram V ρ H O) *ᵥ staticVec V ρ J O) ⬝ᵥ staticGram V ρ H O *ᵥ
        (c - pinv (staticGram V ρ H O) *ᵥ staticVec V ρ J O) := by
  have h1 := e.staticGram_mulVec_pinv hρ hp hV J hO
  have hM : (staticGram V ρ H O)ᵀ = staticGram V ρ H O := by
    have := (e.staticGram_posSemidef hρ hp hV hO).isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [trialBound, schurBound]
  generalize staticGram V ρ H O = M at h1 hM ⊢
  generalize staticVec V ρ J O = b at h1 ⊢
  obtain ⟨x, hx⟩ : ∃ x, x = pinv M *ᵥ b := ⟨_, rfl⟩
  rw [← hx] at h1 ⊢
  have h2 : x ⬝ᵥ M *ᵥ c = c ⬝ᵥ b := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, h1, dotProduct_comm]
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, h2, dotProduct_comm b x]
  ring

/-- **The Schur complement bound** for a mixture of eigenstates. -/
theorem schur (hρ : e.elem ρ = diagonal fun i => (p i : ℂ)) (hp : e.Passive p)
    {V : ℝ} (hV : 0 < V) (J K : Matrix n n ℂ) {O : κ → Matrix n n ℂ}
    (hO : ∀ μ, (O μ).IsHermitian) :
    V⁻¹ * (expect ρ K).re - e.regularWeight V p J ≤ schurBound V ρ H J K O ∧
      IsLeast (Set.range (trialBound V ρ H J K O)) (schurBound V ρ H J K O) := by
  have hle : ∀ c, V⁻¹ * (expect ρ K).re - e.regularWeight V p J ≤ trialBound V ρ H J K O c := by
    intro c
    have h1 := e.trial_eq hρ hp V J (combination_isHermitian c hO)
    have h2 := hp.regularWeight_nonneg hV (J - Complex.I • ⁅H, combination c O⁆)
    rw [staticLin_combination, staticForm_combination] at h1
    rw [trialBound]
    linarith
  have hmem : trialBound V ρ H J K O (pinv (staticGram V ρ H O) *ᵥ staticVec V ρ J O) =
      schurBound V ρ H J K O := by
    rw [e.trialBound_eq hρ hp hV J K hO, sub_self, mulVec_zero, dotProduct_zero, add_zero]
  refine ⟨hmem ▸ hle _, ⟨⟨_, hmem⟩, ?_⟩⟩
  rintro _ ⟨c, rfl⟩
  rw [e.trialBound_eq hρ hp hV J K hO]
  have h := (e.staticGram_posSemidef hρ hp hV hO).dotProduct_mulVec_nonneg
    (c - pinv (staticGram V ρ H O) *ᵥ staticVec V ρ J O)
  rw [star_trivial] at h
  linarith

end EigenBasis

/-- The trial bound of a family with one member and the coefficient one. -/
theorem trialBound_unit (V : ℝ) (ρ H J K O : Matrix n n ℂ) :
    trialBound V ρ H J K (fun _ : Unit => O) (fun _ => 1) = trialOne V ρ H J K O := by
  simp [trialBound, trialOne, dotProduct, mulVec, staticVec, staticGram]

end MazurDual
