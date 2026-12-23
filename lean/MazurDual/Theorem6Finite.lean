/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Theorem1
public import MazurDual.Theorem6Hankel

/-!
# Theorem 6 in finite volume: Krylov commutators and optical moments
-/

@[expose] public section

open Matrix Filter Topology MeasureTheory

namespace MazurDual

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace EigenBasis

variable {H J : Matrix n n ℂ} (e : EigenBasis H) {V : ℝ} {p : n → ℝ} {ρ : Matrix n n ℂ}

/-- The point mass of the regular optical measure that belongs to a pair of levels. -/
noncomputable def opticalWeight (V : ℝ) (p : n → ℝ) (J : Matrix n n ℂ) (i j : n) : ℝ :=
  if e.energy i = e.energy j then 0 else
    V⁻¹ * ((p i - p j) / (e.energy j - e.energy i) * ‖e.elem J i j‖ ^ 2)

theorem opticalWeight_nonneg (hV : 0 < V) (hp : e.Passive p) (J : Matrix n n ℂ) (i j : n) :
    0 ≤ e.opticalWeight V p J i j := by
  rw [opticalWeight]
  split_ifs with h
  · exact le_rfl
  · refine mul_nonneg (inv_nonneg.2 hV.le) (mul_nonneg ?_ (sq_nonneg _))
    have h1 : e.energy j - e.energy i ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    rw [← mul_div_mul_right _ _ h1]
    exact div_nonneg (hp.weight_nonneg i j) (mul_self_nonneg _)

theorem opticalMeasure_eq (V : ℝ) (p : n → ℝ) (J : Matrix n n ℂ) :
    e.opticalMeasure V p J = ∑ i, ∑ j,
      ENNReal.ofReal (e.opticalWeight V p J i j) • Measure.dirac (e.energy j - e.energy i) := by
  rw [opticalMeasure]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [opticalWeight]
  split_ifs
  · rw [ENNReal.ofReal_zero, zero_smul]
  · rfl

theorem integrable_opticalMeasure (V : ℝ) (p : n → ℝ) (J : Matrix n n ℂ) (f : ℝ → ℝ) :
    Integrable f (e.opticalMeasure V p J) := by
  rw [opticalMeasure_eq]
  exact integrable_finsetSum_measure.2 fun i _ => integrable_finsetSum_measure.2 fun j _ =>
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

/-- Integrals against the regular optical measure are finite sums. -/
theorem integral_opticalMeasure (hV : 0 < V) (hp : e.Passive p) (J : Matrix n n ℂ) (f : ℝ → ℝ) :
    ∫ ω, f ω ∂(e.opticalMeasure V p J) =
      ∑ i, ∑ j, e.opticalWeight V p J i j * f (e.energy j - e.energy i) := by
  have h1 : ∀ i j, Integrable f (ENNReal.ofReal (e.opticalWeight V p J i j) •
      Measure.dirac (e.energy j - e.energy i)) := fun i j =>
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [opticalMeasure_eq, integral_finsetSum_measure fun i _ =>
    integrable_finsetSum_measure.2 fun j _ => h1 i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum_measure fun j _ => h1 i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (e.opticalWeight_nonneg hV hp J i j), smul_eq_mul]

theorem norm_elem_comm (hJ : J.IsHermitian) (i j : n) : ‖e.elem J i j‖ = ‖e.elem J j i‖ := by
  rw [← (e.elem_isHermitian hJ).apply i j, norm_star]

theorem opticalWeight_comm (hJ : J.IsHermitian) (V : ℝ) (i j : n) :
    e.opticalWeight V p J i j = e.opticalWeight V p J j i := by
  rw [opticalWeight, opticalWeight, e.norm_elem_comm hJ i j]
  by_cases h : e.energy i = e.energy j
  · simp only [h, ite_true]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ← neg_sub (p j), ← neg_sub (e.energy i),
      neg_div_neg_eq]

/-- The matrix elements of the iterated commutators. -/
theorem elem_iterLie (J : Matrix n n ℂ) (k : ℕ) (i j : n) :
    e.elem (iterLie H J k) i j = ((e.energy i : ℂ) - e.energy j) ^ k * e.elem J i j := by
  induction k with
  | zero => rw [iterLie, Function.iterate_zero, id, pow_zero, one_mul]
  | succ k ih =>
    have h : iterLie H J (k + 1) = ⁅H, iterLie H J k⁆ := by
      rw [iterLie, Function.iterate_succ_apply', ← iterLie]
    rw [h, elem_lie_self, ih, pow_succ]
    ring

/-- Commutators of two iterated commutators give the moments of the optical measure. -/
theorem expect_lie_iterLie (hρ : e.elem ρ = diagonal fun i => (p i : ℂ)) (hJ : J.IsHermitian)
    (hV : 0 < V) (hp : e.Passive p) (a b : ℕ) :
    V⁻¹ * (expect ρ ⁅iterLie H J a, iterLie H J b⁆).re =
      (-1) ^ a * ∫ ω, ω ^ (a + b + 1) ∂(e.opticalMeasure V p J) := by
  rw [e.integral_opticalMeasure hV hp, e.expect_lie hρ, Complex.re_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : e.elem J i j * e.elem J j i = ((‖e.elem J i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← (e.elem_isHermitian hJ).apply j i, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have h2 : ((p i - p j : ℝ) : ℂ) *
      (e.elem (iterLie H J a) i j * e.elem (iterLie H J b) j i) =
      (((p i - p j) * ((-1) ^ a * (e.energy j - e.energy i) ^ (a + b) *
        ‖e.elem J i j‖ ^ 2) : ℝ) : ℂ) := by
    rw [elem_iterLie, elem_iterLie, mul_mul_mul_comm, h1, ← neg_sub (e.energy j : ℂ),
      neg_pow, pow_add]
    push_cast
    ring
  rw [h2, Complex.ofReal_re, opticalWeight]
  split_ifs with h
  · rw [hp.eq_of_energy h, sub_self]
    ring
  · have h3 : e.energy j - e.energy i ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    field_simp
    ring

theorem isHermitian_of_eigenBasis (e : EigenBasis H) : H.IsHermitian :=
  e.isHermitian_of_elem e.elem_self

end EigenBasis

theorem iterLie_conjTranspose {H J : Matrix n n ℂ} (hH : H.IsHermitian) (hJ : J.IsHermitian)
    (k : ℕ) : (iterLie H J k)ᴴ = (-1 : ℂ) ^ k • iterLie H J k := by
  induction k with
  | zero => rw [iterLie, Function.iterate_zero, id, pow_zero, one_smul, hJ.eq]
  | succ k ih =>
    have h : iterLie H J (k + 1) = ⁅H, iterLie H J k⁆ := by
      rw [iterLie, Function.iterate_succ_apply', ← iterLie]
    rw [h, Ring.lie_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, ih, hH.eq,
      pow_succ, mul_neg_one, neg_smul, smul_sub, smul_mul_assoc, mul_smul_comm, neg_sub]

theorem krylovTest_isHermitian {H J : Matrix n n ℂ} (hH : H.IsHermitian) (hJ : J.IsHermitian)
    (m : ℕ) (k : Fin m) : (krylovTest H J m k).IsHermitian := by
  rw [IsHermitian, krylovTest, conjTranspose_smul, iterLie_conjTranspose hH hJ,
    Odd.neg_one_pow ⟨k, rfl⟩, RCLike.star_def, Complex.conj_I, smul_smul, neg_mul_neg, mul_one]

/-- The moments of the optical measure for every mixture of eigenstates in which lower levels are at
least as probable. -/
theorem moments_of_passive {H J : Matrix n n ℂ} (e : EigenBasis H) {ρ : Matrix n n ℂ} {p : n → ℝ}
    (hρ : e.elem ρ = diagonal fun i => (p i : ℂ)) (hp : e.Passive p) (hJ : J.IsHermitian) {V : ℝ}
    (hV : 0 < V) (m : ℕ) :
    evenMoment (e.opticalMeasure V p J) 0 = e.regularWeight V p J ∧
    (∀ k, evenMoment (e.opticalMeasure V p J) k =
      2 * ∫ ω in Set.Ioi 0, ω ^ (2 * k) ∂(e.opticalMeasure V p J)) ∧
    (∀ k, evenMoment (e.opticalMeasure V p J) (k + 1) =
        V⁻¹ * (expect ρ ⁅J, iterLie H J (2 * k + 1)⁆).re ∧
      0 ≤ evenMoment (e.opticalMeasure V p J) (k + 1)) ∧
    (∀ k, (krylovTest H J m k).IsHermitian) ∧
    (∀ k, staticVec V ρ J (krylovTest H J m) k =
      -momentVec (e.opticalMeasure V p J) m k) ∧
    staticGram V ρ H (krylovTest H J m) = hankel (e.opticalMeasure V p J) m ∧
    (hankel (e.opticalMeasure V p J) m).PosSemidef := by
  have h1 : ∀ k, evenMoment (e.opticalMeasure V p J) (k + 1) =
      V⁻¹ * (expect ρ ⁅J, iterLie H J (2 * k + 1)⁆).re := by
    intro k
    have h := e.expect_lie_iterLie hρ hJ hV hp 0 (2 * k + 1)
    rw [pow_zero, one_mul, zero_add] at h
    exact h.symm
  refine ⟨?_, ?_, fun k => ⟨h1 k, ?_⟩, krylovTest_isHermitian e.isHermitian_of_eigenBasis hJ m,
    ?_, ?_, hankel_posSemidef (fun k => e.integrable_opticalMeasure V p J _) m⟩
  · rw [evenMoment, e.integral_opticalMeasure hV hp, EigenBasis.regularWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [EigenBasis.opticalWeight, mul_zero, pow_zero, mul_one]
    split_ifs
    · rw [mul_zero]
    · rfl
  · intro k
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = (Set.Ioi 0).indicator fun ω => ω ^ (2 * k) := ⟨_, rfl⟩
    have h2 : ∑ i, ∑ j, e.opticalWeight V p J i j * g (e.energy j - e.energy i) =
        ∑ i, ∑ j, e.opticalWeight V p J i j * g (e.energy i - e.energy j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [e.opticalWeight_comm hJ]
    rw [evenMoment, ← integral_indicator measurableSet_Ioi, ← hg,
      e.integral_opticalMeasure hV hp, e.integral_opticalMeasure hV hp,
      two_mul (∑ i, ∑ j, e.opticalWeight V p J i j * g (e.energy j - e.energy i))]
    nth_rewrite 2 [h2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy (e.energy i) (e.energy j) with h | h | h
    · rw [hg, Set.indicator_of_mem (Set.mem_Ioi.2 (sub_pos.2 h)),
        Set.indicator_of_notMem (by simpa using h.le), mul_zero, add_zero]
    · rw [EigenBasis.opticalWeight, ite_eq_left h]
      ring
    · rw [hg, Set.indicator_of_mem (Set.mem_Ioi.2 (sub_pos.2 h)),
        Set.indicator_of_notMem (by simpa using h.le), mul_zero, zero_add, pow_mul, pow_mul,
        ← neg_sub (e.energy i), neg_sq]
  · exact integral_nonneg fun ω => (even_two_mul (k + 1)).pow_nonneg ω
  · intro k
    rw [staticVec, staticLin, krylovTest, momentVec, h1]
    simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul,
      Complex.I_mul_I]
    rw [neg_one_smul, expect, mul_neg, trace_neg, Complex.neg_re, mul_neg, expect]
  · ext k l
    have h := e.expect_lie_iterLie hρ hJ hV hp (2 * k + 1) (2 * l + 2)
    have h2 : iterLie H J (2 * l + 2) = ⁅H, iterLie H J (2 * l + 1)⁆ := by
      rw [iterLie, Function.iterate_succ_apply', ← iterLie]
    rw [Odd.neg_one_pow ⟨k, rfl⟩, h2] at h
    rw [staticGram, of_apply, staticForm, krylovTest, krylovTest, hankel, of_apply, evenMoment]
    have h3 : 2 * ((k : ℕ) + 1 + (l + 1)) = 2 * k + 1 + (2 * l + 2) + 1 := by ring
    have h4 : ∫ ω, ω ^ (2 * (k : ℕ) + 1 + (2 * l + 2) + 1) ∂(e.opticalMeasure V p J) =
        -(V⁻¹ * (expect ρ
          ⁅iterLie H J (2 * k + 1), ⁅H, iterLie H J (2 * l + 1)⁆⁆).re) := by
      rw [h]
      ring
    rw [h3, h4]
    simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul,
      Complex.I_mul_I]
    rw [neg_one_smul, expect, mul_neg, trace_neg, Complex.neg_re, mul_neg, expect]

/-- **Theorem 6, the moments.** The Krylov test operators are Hermitian. Their correlators `b` are
`-(μ₂, μ₄, …)`, and `M` is the Hankel matrix of the even moments of the regular optical measure `ρ`.
The moments are equal-time expectation values and twice the integrals over positive frequencies. The
total mass is the spectral weight at nonzero frequency. -/
theorem theorem_6_moments [Nonempty n] {H J : Matrix n n ℂ} (e : EigenBasis H) (hJ : J.IsHermitian)
    {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) {ρ : Measure ℝ} (hρ : ρ = e.opticalMeasure V (e.prob β) J) (m : ℕ) :
    evenMoment ρ 0 = e.regularWeight V (e.prob β) J ∧
    (∀ k, evenMoment ρ k = 2 * ∫ ω in Set.Ioi 0, ω ^ (2 * k) ∂ρ) ∧
    (∀ k, evenMoment ρ (k + 1) = V⁻¹ * (expect (gibbs β H) ⁅J, iterLie H J (2 * k + 1)⁆).re ∧
      0 ≤ evenMoment ρ (k + 1)) ∧
    (∀ k, (krylovTest H J m k).IsHermitian) ∧
    (∀ k, staticVec V (gibbs β H) J (krylovTest H J m) k = -momentVec ρ m k) ∧
    staticGram V (gibbs β H) H (krylovTest H J m) = hankel ρ m ∧ (hankel ρ m).PosSemidef := by
  subst hρ
  exact moments_of_passive e (e.elem_gibbs β) (e.passive_prob hβ) hJ hV m

/-- The bound with `m ≥ 1` Krylov operators is at least the one with `μ₂` and `μ₄`. -/
theorem single_le_hankelBound {ρ : Measure ℝ}
    (hint : ∀ k : ℕ, Integrable (fun ω : ℝ => ω ^ (2 * k)) ρ)
    {m : ℕ} (hm : 0 < m) :
    evenMoment ρ 1 ^ 2 * (evenMoment ρ 2)⁻¹ ≤ hankelBound ρ m := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos hm).symm⟩
  have h1 := le_hankelBound hint
    (Pi.single (0 : Fin (m + 1)) (evenMoment ρ 1 * (evenMoment ρ 2)⁻¹))
  have h2 : momentVec ρ (m + 1) 0 = evenMoment ρ 1 := by simp [momentVec]
  have h3 : hankel ρ (m + 1) 0 0 = evenMoment ρ 2 := by simp [hankel]
  rw [single_dotProduct, single_dotProduct, mulVec, dotProduct_single, h2, h3] at h1
  refine le_trans (le_of_eq ?_) h1
  by_cases h4 : evenMoment ρ 2 = 0
  · simp [h4]
  · field_simp
    ring

/-- **Theorem 6, the bound** with `m` Krylov operators, and its weakest case with `μ₂` and `μ₄`,
where `0² / 0 = 0`. -/
theorem theorem_6_bound [Nonempty n] {H : ℝ → Matrix n n ℂ} (hH : IsTwist H) (e : EigenBasis (H 0))
    {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) {ρ : Measure ℝ}
    (hρ : ρ = e.opticalMeasure V (e.prob β) (current H)) {m : ℕ} (hm : 0 < m) :
    stiffness V β H ≤ e.drude V β (current H) (diamagnetic H) ∧
    e.drude V β (current H) (diamagnetic H) ≤
      V⁻¹ * (expect (gibbs β (H 0)) (diamagnetic H)).re - hankelBound ρ m ∧
    V⁻¹ * (expect (gibbs β (H 0)) (diamagnetic H)).re - hankelBound ρ m ≤
      V⁻¹ * (expect (gibbs β (H 0)) (diamagnetic H)).re
        - evenMoment ρ 1 ^ 2 * (evenMoment ρ 2)⁻¹ := by
  subst hρ
  obtain ⟨_, _, _, hO, hb, hM, _⟩ := theorem_6_moments e hH.current_isHermitian hV hβ rfl m
  have h := theorem_1 hH e hO hV hβ
  have hb' : staticVec V (gibbs β (H 0)) (current H) (krylovTest (H 0) (current H) m) =
      -momentVec (e.opticalMeasure V (e.prob β) (current H)) m := funext hb
  have hs : schurBound V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H)
      (krylovTest (H 0) (current H) m) = V⁻¹ * (expect (gibbs β (H 0)) (diamagnetic H)).re
        - hankelBound (e.opticalMeasure V (e.prob β) (current H)) m := by
    rw [schurBound, hb', hM, hankelBound, mulVec_neg, neg_dotProduct_neg]
  refine ⟨h.1, hs ▸ h.2.1, sub_le_sub_left ?_ _⟩
  exact single_le_hankelBound (fun k => e.integrable_opticalMeasure V _ _ _) hm

/-- Monotonicity and saturation for every mixture of eigenstates in which lower levels are at least
as probable. -/
theorem saturation_of_passive {H J : Matrix n n ℂ} (e : EigenBasis H) {ρ : Matrix n n ℂ}
    {p : n → ℝ} (hρ : e.elem ρ = diagonal fun i => (p i : ℂ)) (hp : e.Passive p)
    (hJ : J.IsHermitian) {V : ℝ} (hV : 0 < V) (k₀ : ℝ) :
    Antitone (fun m => k₀ - hankelBound (e.opticalMeasure V p J) m) ∧
    ∀ m, ((Finset.univ.filter fun x : n × n => e.energy x.1 ≠ e.energy x.2).image
        fun x => |e.energy x.1 - e.energy x.2|).card ≤ m →
      hankelBound (e.opticalMeasure V p J) m = e.regularWeight V p J := by
  have hint : ∀ k : ℕ, Integrable (fun ω : ℝ => ω ^ (2 * k)) (e.opticalMeasure V p J) :=
    fun k => e.integrable_opticalMeasure V p J _
  refine ⟨fun m m' hm => sub_le_sub_left (monotone_hankelBound hint hm) _, fun m hm => ?_⟩
  rw [← (moments_of_passive e hρ hp hJ hV m).1]
  refine le_antisymm (hankel_range hint m).2 ?_
  obtain ⟨S, hS⟩ : ∃ S, S = (Finset.univ.filter fun x : n × n =>
    e.energy x.1 ≠ e.energy x.2).image fun x => |e.energy x.1 - e.energy x.2| := ⟨_, rfl⟩
  rw [← hS] at hm
  have h0 : (∏ w ∈ S, (1 - Polynomial.C (w ^ 2)⁻¹ * Polynomial.X)).eval 0 = 1 := by
    simp [Polynomial.eval_prod]
  have hdeg : (∏ w ∈ S, (1 - Polynomial.C (w ^ 2)⁻¹ * Polynomial.X)).natDegree ≤ m := by
    refine (Polynomial.natDegree_prod_le _ _).trans (le_trans ?_ hm)
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun w _ => ?_
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have h := sub_integral_le_hankelBound hint h0 hdeg
  rw [e.integral_opticalMeasure hV hp, Finset.sum_eq_zero, sub_zero] at h
  · exact h
  intro i _
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : e.energy i = e.energy j
  · rw [EigenBasis.opticalWeight, ite_eq_left hij, zero_mul]
  · have hw : |e.energy i - e.energy j| ∈ S := by
      rw [hS]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ (i, j), hij⟩)
    have hz : (e.energy j - e.energy i) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (Ne.symm hij))
    rw [Polynomial.eval_prod, Finset.prod_eq_zero hw, zero_pow two_ne_zero, mul_zero]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, sq_abs]
    rw [← neg_sub (e.energy j), neg_sq, inv_mul_cancel₀ hz, sub_self]

/-- **Theorem 6, item 1.** In finite volume the bounds do not increase with the number `m` of Krylov
operators. They reach the Drude weight if `m` is at least the number of distinct nonzero transition
frequencies. -/
theorem theorem_6_saturation [Nonempty n] {H J : Matrix n n ℂ} (e : EigenBasis H) (hJ : J.IsHermitian)
    (K : Matrix n n ℂ) {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) {ρ : Measure ℝ}
    (hρ : ρ = e.opticalMeasure V (e.prob β) J) :
    Antitone (fun m => V⁻¹ * (expect (gibbs β H) K).re - hankelBound ρ m) ∧
    ∀ m, ((Finset.univ.filter fun x : n × n => e.energy x.1 ≠ e.energy x.2).image
        fun x => |e.energy x.1 - e.energy x.2|).card ≤ m →
      V⁻¹ * (expect (gibbs β H) K).re - hankelBound ρ m = e.drude V β J K := by
  subst hρ
  have h := saturation_of_passive e (e.elem_gibbs β) (e.passive_prob hβ) hJ hV
    (V⁻¹ * (expect (gibbs β H) K).re)
  exact ⟨h.1, fun m hm => by rw [h.2 m hm, EigenBasis.drude]⟩

/-- **Theorem 6 at temperature zero.** The same for the equal-weight mixture of all ground states:
the static correlators are given by the moments of its optical measure `ρ`, the bounds hold for the
limits of the stiffness and of the Drude weight, they do not increase with the number of Krylov
operators, and they reach the Drude weight after finitely many steps. -/
theorem theorem_6_zero [Nonempty n] {H : ℝ → Matrix n n ℂ} (hH : IsTwist H) (e : EigenBasis (H 0))
    {V : ℝ} (hV : 0 < V) {ρ : Measure ℝ} (hρ : ρ = e.opticalMeasure V e.groundProb (current H))
    {κ₀ : ℝ} (hκ : κ₀ = V⁻¹ * (expect e.groundState (diamagnetic H)).re) :
    (∀ k, evenMoment ρ (k + 1) =
      V⁻¹ * (expect e.groundState ⁅current H, iterLie (H 0) (current H) (2 * k + 1)⁆).re) ∧
    (∀ m k, staticVec V e.groundState (current H) (krylovTest (H 0) (current H) m) k =
      -momentVec ρ m k) ∧
    (∀ m, staticGram V e.groundState (H 0) (krylovTest (H 0) (current H) m) = hankel ρ m) ∧
    stiffnessZero V H ≤ (e.drudeZero V (current H) (diamagnetic H) : EReal) ∧
    (∀ m, e.drudeZero V (current H) (diamagnetic H) ≤ κ₀ - hankelBound ρ m) ∧
    (∀ m, 0 < m → κ₀ - hankelBound ρ m ≤ κ₀ - evenMoment ρ 1 ^ 2 * (evenMoment ρ 2)⁻¹) ∧
    Antitone (fun m => κ₀ - hankelBound ρ m) ∧
    ∀ m, ((Finset.univ.filter fun x : n × n => e.energy x.1 ≠ e.energy x.2).image
        fun x => |e.energy x.1 - e.energy x.2|).card ≤ m →
      κ₀ - hankelBound ρ m = e.drudeZero V (current H) (diamagnetic H) := by
  subst hρ hκ
  have hJ := hH.current_isHermitian
  have hmom := fun m => moments_of_passive e e.elem_groundState e.passive_groundProb hJ hV m
  have hsat := saturation_of_passive e e.elem_groundState e.passive_groundProb hJ hV
    (V⁻¹ * (expect e.groundState (diamagnetic H)).re)
  have hzero : e.drudeZero V (current H) (diamagnetic H) =
      V⁻¹ * (expect e.groundState (diamagnetic H)).re
        - e.regularWeight V e.groundProb (current H) :=
    (e.tendsto_drude V (current H) (diamagnetic H)).limUnder_eq
  refine ⟨fun k => ((hmom 0).2.2.1 k).1, fun m => (hmom m).2.2.2.2.1,
    fun m => (hmom m).2.2.2.2.2.1, ?_, fun m => ?_, fun m hm => sub_le_sub_left
      (single_le_hankelBound (fun k => e.integrable_opticalMeasure V _ _ _) hm) _, hsat.1,
    fun m hm => by rw [hsat.2 m hm, hzero]⟩
  · exact (theorem_1_zero hH e (hmom 0).2.2.2.1 hV).2.2.1
  · have h := (theorem_1_zero hH e (hmom m).2.2.2.1 hV).2.2.2.1
    have hb' : staticVec V e.groundState (current H) (krylovTest (H 0) (current H) m) =
        -momentVec (e.opticalMeasure V e.groundProb (current H)) m :=
      funext (hmom m).2.2.2.2.1
    rwa [schurBound, hb', (hmom m).2.2.2.2.2.1, mulVec_neg, neg_dotProduct_neg,
      ← hankelBound] at h

end MazurDual
