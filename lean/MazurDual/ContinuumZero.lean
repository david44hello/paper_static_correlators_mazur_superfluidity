/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.ContinuumMean

/-!
# The limit of zero temperature in the continuum

The averages of continuous functions of the positions and the Drude weight in thermal equilibrium
converge to their values in the equal mixture of all ground states. Both are sums over the levels
that are dominated uniformly for `β ≥ 1`, because the ground states are separated by a gap from all
other levels.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace MazurDual

namespace Continuum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {S : Continuum ι d} {κ : Type}

/-- The ground states are separated by a gap from all other levels. -/
theorem exists_gap (hS : S.IsAdmissible) [Nonempty κ] (e : S.FormEigenBasis 0 κ) :
    ∃ (n₀ : κ) (δ : ℝ), 0 < δ ∧ (∀ k, e.energy n₀ ≤ e.energy k) ∧
      ∀ k, e.energy k ≠ e.energy n₀ → δ ≤ e.energy k - e.energy n₀ := by
  obtain ⟨-, n₀, hn₀⟩ := finite_ground hS e
  have hs := summable_partition hS e one_pos
  have hfin : {n | e.energy n ≤ e.energy n₀ + 1 ∧ e.energy n ≠ e.energy n₀}.Finite := by
    have h := hs.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (Real.exp_pos (-1 * (e.energy n₀ + 1))))
    refine (Filter.eventually_cofinite.1 h).subset fun n hn => ?_
    simp only [Set.mem_ofPred_eq, not_lt, Real.exp_le_exp] at hn ⊢
    linarith [hn.1]
  rcases Set.eq_empty_or_nonempty
    {n | e.energy n ≤ e.energy n₀ + 1 ∧ e.energy n ≠ e.energy n₀} with h | h
  · refine ⟨n₀, 1, one_pos, hn₀, fun k hk => ?_⟩
    by_contra hlt
    exact Set.eq_empty_iff_forall_notMem.1 h k ⟨by linarith [not_le.1 hlt], hk⟩
  · obtain ⟨m, hm, hmin⟩ := Set.exists_min_image _ e.energy hfin h
    refine ⟨n₀, e.energy m - e.energy n₀, sub_pos.2 (lt_of_le_of_ne (hn₀ m) hm.2.symm), hn₀,
      fun k hk => sub_le_sub_right ?_ _⟩
    by_cases hk1 : e.energy k ≤ e.energy n₀ + 1
    · exact hmin k ⟨hk1, hk⟩
    · exact hm.1.trans (not_le.1 hk1).le

/-! ## The Boltzmann probabilities, with energies relative to the ground state -/

theorem exp_shift (β E E₀ : ℝ) :
    Real.exp (-β * (E - E₀)) = Real.exp (β * E₀) * Real.exp (-β * E) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem summable_shifted (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) (E₀ : ℝ) {β : ℝ}
    (hβ : 0 < β) : Summable fun n => Real.exp (-β * (e.energy n - E₀)) := by
  simp only [exp_shift]
  exact (summable_partition hS e hβ).mul_left _

theorem prob_eq_shifted (e : S.FormEigenBasis 0 κ) (E₀ β : ℝ) (n : κ) :
    e.prob β n = Real.exp (-β * (e.energy n - E₀)) /
      ∑' k, Real.exp (-β * (e.energy k - E₀)) := by
  simp only [exp_shift]
  rw [tsum_mul_left, mul_div_mul_left _ _ (Real.exp_ne_zero _)]
  rfl

theorem one_le_shifted (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) (n₀ : κ) {β : ℝ}
    (hβ : 0 < β) : 1 ≤ ∑' k, Real.exp (-β * (e.energy k - e.energy n₀)) := by
  have h := (summable_shifted hS e (e.energy n₀) hβ).le_tsum n₀ fun _ _ => (Real.exp_pos _).le
  simpa using h

theorem tendsto_exp_shifted {E E₀ : ℝ} (h : E₀ ≤ E) :
    Tendsto (fun β : ℝ => Real.exp (-β * (E - E₀))) atTop (𝓝 (if E = E₀ then 1 else 0)) := by
  split_ifs with h1
  · simp [h1]
  · have h2 : 0 < E - E₀ := sub_pos.2 (lt_of_le_of_ne h (Ne.symm h1))
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const h2)

theorem exp_shifted_le {x β : ℝ} (hx : 0 ≤ x) (hβ : 1 ≤ β) :
    Real.exp (-β * x) ≤ Real.exp (-1 * x) :=
  Real.exp_le_exp.2 (by nlinarith)

/-- The Boltzmann probabilities converge to those of temperature zero. -/
theorem tendsto_prob_groundProb (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) (n : κ) :
    Tendsto (fun β => e.prob β n) atTop (𝓝 (e.groundProb n)) := by
  classical
  have : Nonempty κ := ⟨n⟩
  obtain ⟨n₀, δ, -, hmin, -⟩ := exists_gap hS e
  obtain ⟨hfin, -⟩ := finite_ground hS e
  have hiff : ∀ k, (∀ l, e.energy k ≤ e.energy l) ↔ e.energy k = e.energy n₀ := fun k =>
    ⟨fun h => le_antisymm (h n₀) (hmin k), fun h l => h ▸ hmin l⟩
  have hlim : Tendsto (fun β : ℝ => ∑' k, Real.exp (-β * (e.energy k - e.energy n₀))) atTop
      (𝓝 (∑' k, if e.energy k = e.energy n₀ then (1 : ℝ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence
      (summable_shifted hS e (e.energy n₀) one_pos) (fun k => tendsto_exp_shifted (hmin k)) ?_
    filter_upwards [eventually_ge_atTop 1] with β hβ k
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact exp_shifted_le (sub_nonneg.2 (hmin k)) hβ
  have hcard : (∑' k, if e.energy k = e.energy n₀ then (1 : ℝ) else 0) =
      (Nat.card {k // ∀ l, e.energy k ≤ e.energy l} : ℝ) := by
    rw [show Nat.card {k // ∀ l, e.energy k ≤ e.energy l} = hfin.toFinset.card from
      Nat.card_eq_card_finite_toFinset hfin, tsum_eq_sum (s := hfin.toFinset) fun k hk => ?_]
    · rw [Finset.sum_congr rfl fun k hk => ite_eq_left ((hiff k).1 (hfin.mem_toFinset.1 hk)),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    · exact ite_eq_right fun h => hk (hfin.mem_toFinset.2 ((hiff k).2 h))
  have hne : (∑' k, if e.energy k = e.energy n₀ then (1 : ℝ) else 0) ≠ 0 := by
    refine (lt_of_lt_of_le one_pos (ge_of_tendsto hlim ?_)).ne'
    filter_upwards [eventually_gt_atTop 0] with β hβ
    exact one_le_shifted hS e n₀ hβ
  have h := (tendsto_exp_shifted (hmin n)).div hlim hne
  have hval : e.groundProb n = (if e.energy n = e.energy n₀ then (1 : ℝ) else 0) /
      ∑' k, if e.energy k = e.energy n₀ then (1 : ℝ) else 0 := by
    rw [hcard, FormEigenBasis.groundProb]
    simp only [hiff]
    split_ifs <;> simp
  rw [hval]
  exact h.congr fun β => (prob_eq_shifted e _ β n).symm

theorem prob_nonneg (e : S.FormEigenBasis 0 κ) (β : ℝ) (n : κ) : 0 ≤ e.prob β n :=
  div_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => (Real.exp_pos _).le)

theorem prob_le_shifted (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) {n₀ : κ}
    (hmin : ∀ k, e.energy n₀ ≤ e.energy k) {β : ℝ} (hβ : 1 ≤ β) (n : κ) :
    e.prob β n ≤ Real.exp (-1 * (e.energy n - e.energy n₀)) := by
  rw [prob_eq_shifted e (e.energy n₀)]
  exact (div_le_self (Real.exp_pos _).le (one_le_shifted hS e n₀ (one_pos.trans_le hβ))).trans
    (exp_shifted_le (sub_nonneg.2 (hmin n)) hβ)

/-- **The limit of zero temperature for functions of the positions.** -/
theorem tendsto_mean_groundProb (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ)
    {g : Positions ι d → ℝ} (hg : Continuous g) :
    Tendsto (fun β => e.mean (e.prob β) g) atTop (𝓝 (e.mean e.groundProb g)) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp only [FormEigenBasis.mean, tsum_empty]
    exact tendsto_const_nhds
  obtain ⟨n₀, δ, -, hmin, -⟩ := exists_gap hS e
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hbound : ∀ n, ‖∫ r, g r * ‖(e.state n : WaveFn ι d) r‖ ^ 2‖ ≤ C := by
    intro n
    have h := norm_integral_le_of_norm_le
      ((integrable_norm_sq (e.state n : WaveFn ι d)).const_mul C)
      (.of_forall fun r => show ‖g r * ‖(e.state n : WaveFn ι d) r‖ ^ 2‖ ≤
        C * ‖(e.state n : WaveFn ι d) r‖ ^ 2 by
          rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖(e.state n : WaveFn ι d) r‖)]
          exact mul_le_mul_of_nonneg_right (hC r (Set.mem_univ r)) (sq_nonneg _))
    rwa [integral_const_mul, integral_norm_sq, norm_state, one_pow, mul_one] at h
  refine tendsto_tsum_of_dominated_convergence
    ((summable_shifted hS e (e.energy n₀) one_pos).mul_right C)
    (fun n => (tendsto_prob_groundProb hS e n).mul_const _) ?_
  filter_upwards [eventually_ge_atTop 1] with β hβ n
  rw [norm_mul, Real.norm_of_nonneg (prob_nonneg e β n)]
  exact mul_le_mul (prob_le_shifted hS e hmin hβ n) (hbound n) (norm_nonneg _) (Real.exp_pos _).le

/-! ## The spectral weight of the current -/

/-- The weight of a pair of levels, bounded uniformly for `β ≥ 1`. -/
theorem shifted_weight_le {δ x y β : ℝ} (hδ : 0 < δ) (hβ : 1 ≤ β) (hx : 0 ≤ x)
    (hxδ : x ≠ 0 → δ ≤ x) (hyδ : y ≠ 0 → δ ≤ y) (hxy : x < y) :
    (Real.exp (-β * x) - Real.exp (-β * y)) / (y - x) ≤ 2 / δ * Real.exp (-(1 / 2) * x) := by
  have hyx : 0 < y - x := sub_pos.2 hxy
  have hβ0 : 0 < β := one_pos.trans_le hβ
  rw [div_le_iff₀ hyx]
  rcases eq_or_ne x 0 with rfl | hx0
  · have hy := hyδ hxy.ne'
    have h1 : 1 ≤ 2 / δ * y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith
    have h2 := Real.exp_pos (-β * y)
    simp only [mul_zero, Real.exp_zero, mul_one, sub_zero]
    linarith
  · have hxδ' := hxδ hx0
    have hx' : 0 < x := hδ.trans_le hxδ'
    have h1 : Real.exp (-β * x) - Real.exp (-β * y) ≤ Real.exp (-β * x) * (β * (y - x)) := by
      have h2 : Real.exp (-β * y) = Real.exp (-β * x) * Real.exp (-(β * (y - x))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h3 := Real.add_one_le_exp (-(β * (y - x)))
      rw [h2]
      nlinarith [Real.exp_pos (-β * x)]
    have h4 : β * Real.exp (-β * x) ≤ 2 / δ * Real.exp (-(1 / 2) * x) := by
      have h5 : Real.exp (-β * x) = Real.exp (-(β * x / 2)) * Real.exp (-(β * x / 2)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h6 : β * Real.exp (-(β * x / 2)) ≤ 2 / δ := by
        have h7 := Real.add_one_le_exp (β * x / 2)
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hδ]
        nlinarith
      have h8 : Real.exp (-(β * x / 2)) ≤ Real.exp (-(1 / 2) * x) :=
        Real.exp_le_exp.2 (by nlinarith)
      rw [h5, ← mul_assoc]
      exact mul_le_mul h6 h8 (Real.exp_pos _).le (by positivity)
    calc Real.exp (-β * x) - Real.exp (-β * y) ≤ β * Real.exp (-β * x) * (y - x) :=
          h1.trans_eq (by ring)
      _ ≤ 2 / δ * Real.exp (-(1 / 2) * x) * (y - x) := mul_le_mul_of_nonneg_right h4 hyx.le

theorem norm_currentElem_symm (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) (n k : κ) :
    ‖e.currentElem n k‖ = ‖e.currentElem k n‖ := by
  rw [FormEigenBasis.currentElem, FormEigenBasis.currentElem,
    ← inner_currentOp hS (e.mem_domain n) (e.mem_domain k), norm_inner_symm]

/-- The current in an eigenstate, expanded in all eigenstates, is bounded by the energy. -/
theorem exists_current_bound (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) :
    ∃ c C : ℝ, 0 ≤ C ∧ ∀ n, (Summable fun k => ‖e.currentElem k n‖ ^ 2) ∧
      ∑' k, ‖e.currentElem k n‖ ^ 2 ≤ C * (e.energy n + c) := by
  obtain ⟨c, C, -, hC, hlow⟩ := exists_form_lower_bound hS
  have ho : Orthonormal ℂ fun n => (e.state n : WaveFn ι d) :=
    e.state.orthonormal.comp_linearIsometry (sector ι d S.ε).subtypeₗᵢ
  refine ⟨c, C, hC, fun n => ⟨ho.inner_products_summable (S.currentOp (e.state n)),
    (ho.tsum_inner_products_le (S.currentOp (e.state n))).trans ?_⟩⟩
  have hE : (S.energyForm 0 (e.state n) (e.state n)).re = e.energy n := by
    rw [e.eigen n _ (e.mem_domain n), inner_self_eq_norm_sq_to_K, norm_state]
    simp
  have h := (hlow _ (e.mem_domain n)).2
  rwa [hE, norm_state, one_pow, mul_one] at h

/-- A sum over pairs with a weight on the first index. -/
theorem summable_weighted_pairs {w B : κ → ℝ} {a : κ → κ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (ha : ∀ n k, 0 ≤ a n k) (hs : ∀ n, Summable (a n)) (hB : ∀ n, w n * ∑' k, a n k ≤ B n)
    (hBs : Summable B) : Summable fun q : κ × κ => w q.1 * a q.1 q.2 := by
  have h1 : ∀ n, Summable fun k => w n * a n k := fun n => (hs n).mul_left (w n)
  have h2 : ∀ n, ∑' k, w n * a n k = w n * ∑' k, a n k := fun n => tsum_mul_left
  have h3 : Summable fun n => ∑' k, w n * a n k := by
    simp only [h2]
    exact Summable.of_nonneg_of_le (fun n => mul_nonneg (hw n) (tsum_nonneg (ha n))) hB hBs
  exact (summable_prod_of_nonneg (f := fun q : κ × κ => w q.1 * a q.1 q.2)
    fun q => mul_nonneg (hw q.1) (ha q.1 q.2)).2 ⟨h1, h3⟩

theorem exp_half_mul_le {x b : ℝ} (hx : 0 ≤ x) :
    Real.exp (-(1 / 2) * x) * (x + b) ≤ (4 + |b|) * Real.exp (-(1 / 4) * x) := by
  have h2 : Real.exp (-(1 / 2) * x) = Real.exp (-(1 / 4) * x) * Real.exp (-(1 / 4) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h0 := Real.exp_pos (-(1 / 4) * x)
  have h4 : Real.exp (-(1 / 4) * x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h5 : Real.exp (-(1 / 4) * x) * x ≤ 4 := by
    have h6 := Real.add_one_le_exp (1 / 4 * x)
    have h7 : Real.exp (-(1 / 4) * x) * Real.exp (1 / 4 * x) = 1 := by
      rw [← Real.exp_add, ← add_mul, neg_add_cancel, zero_mul, Real.exp_zero]
    nlinarith
  have h8 : Real.exp (-(1 / 4) * x) * b ≤ |b| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) h0.le).trans
      (mul_le_of_le_one_left (abs_nonneg _) h4)
  rw [h2, mul_assoc, mul_comm (4 + |b|)]
  refine mul_le_mul_of_nonneg_left ?_ h0.le
  rw [mul_add]
  linarith

/-- The weight of the current in the states, summed over all pairs of levels. -/
theorem summable_current_weight (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) {n₀ : κ}
    (hmin : ∀ k, e.energy n₀ ≤ e.energy k) :
    Summable fun q : κ × κ => Real.exp (-(1 / 2) * (e.energy q.1 - e.energy n₀)) *
      ‖e.currentElem q.2 q.1‖ ^ 2 := by
  obtain ⟨c, C, hC, hJ⟩ := exists_current_bound hS e
  refine summable_weighted_pairs
    (w := fun n => Real.exp (-(1 / 2) * (e.energy n - e.energy n₀)))
    (a := fun n k => ‖e.currentElem k n‖ ^ 2)
    (fun n => (Real.exp_pos _).le) (fun n k => sq_nonneg _) (fun n => (hJ n).1) (fun n => ?_)
    ((summable_shifted hS e (e.energy n₀) (show (0 : ℝ) < 1 / 4 by norm_num)).mul_left
      (C * (4 + |e.energy n₀ + c|)))
  have h1 := mul_le_mul_of_nonneg_left (hJ n).2
    (Real.exp_pos (-(1 / 2) * (e.energy n - e.energy n₀))).le
  have h2 := mul_le_mul_of_nonneg_left
    (exp_half_mul_le (b := e.energy n₀ + c) (sub_nonneg.2 (hmin n))) hC
  have h3 : e.energy n - e.energy n₀ + (e.energy n₀ + c) = e.energy n + c := by ring
  rw [h3] at h2
  refine h1.trans ?_
  calc Real.exp (-(1 / 2) * (e.energy n - e.energy n₀)) * (C * (e.energy n + c))
      = C * (Real.exp (-(1 / 2) * (e.energy n - e.energy n₀)) * (e.energy n + c)) := by ring
    _ ≤ C * ((4 + |e.energy n₀ + c|) * Real.exp (-(1 / 4) * (e.energy n - e.energy n₀))) := h2
    _ = _ := by ring

/-- **The limit of zero temperature for the Drude weight.** -/
theorem tendsto_drude_groundProb (hS : S.IsAdmissible) (e : S.FormEigenBasis 0 κ) :
    Tendsto (fun β => e.drude (e.prob β)) atTop (𝓝 (e.drude e.groundProb)) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp only [FormEigenBasis.drude, tsum_empty]
    exact tendsto_const_nhds
  obtain ⟨n₀, δ, hδ, hmin, hgap⟩ := exists_gap hS e
  have h1 := (summable_current_weight hS e hmin).mul_left (2 / δ)
  have h2 := h1.add ((Equiv.prodComm κ κ).summable_iff.2 h1)
  refine (tendsto_const_nhds.sub
    (tendsto_tsum_of_dominated_convergence h2 (fun q => ?_) ?_)).const_mul _
  · simp only [FormEigenBasis.regularTerm]
    split_ifs
    · exact tendsto_const_nhds
    · exact (((tendsto_prob_groundProb hS e q.1).sub
        (tendsto_prob_groundProb hS e q.2)).div_const _).mul_const _
  filter_upwards [eventually_ge_atTop 1] with β hβ
  have hweight : ∀ n k, e.energy n < e.energy k →
      0 ≤ (e.prob β n - e.prob β k) / (e.energy k - e.energy n) ∧
        (e.prob β n - e.prob β k) / (e.energy k - e.energy n) ≤
          2 / δ * Real.exp (-(1 / 2) * (e.energy n - e.energy n₀)) := by
    intro n k hnk
    have hZ := one_le_shifted hS e n₀ (one_pos.trans_le hβ)
    have h3 := shifted_weight_le hδ hβ (sub_nonneg.2 (hmin n))
      (fun h => hgap n (sub_ne_zero.1 h)) (fun h => hgap k (sub_ne_zero.1 h))
      (sub_lt_sub_right hnk (e.energy n₀))
    rw [sub_sub_sub_cancel_right] at h3
    have h4 : 0 ≤ (Real.exp (-β * (e.energy n - e.energy n₀)) -
        Real.exp (-β * (e.energy k - e.energy n₀))) / (e.energy k - e.energy n) := by
      refine div_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 ?_)) (sub_pos.2 hnk).le
      nlinarith
    rw [prob_eq_shifted e (e.energy n₀) β n, prob_eq_shifted e (e.energy n₀) β k, ← sub_div,
      div_right_comm]
    exact ⟨div_nonneg h4 (one_pos.trans_le hZ).le, (div_le_self h4 hZ).trans h3⟩
  rintro ⟨n, k⟩
  have hn : 0 ≤ 2 / δ * (Real.exp (-(1 / 2) * (e.energy n - e.energy n₀)) *
      ‖e.currentElem k n‖ ^ 2) := by positivity
  have hk : 0 ≤ 2 / δ * (Real.exp (-(1 / 2) * (e.energy k - e.energy n₀)) *
      ‖e.currentElem n k‖ ^ 2) := by positivity
  change ‖e.regularTerm (e.prob β) (n, k)‖ ≤
    2 / δ * (Real.exp (-(1 / 2) * (e.energy n - e.energy n₀)) * ‖e.currentElem k n‖ ^ 2) +
      2 / δ * (Real.exp (-(1 / 2) * (e.energy k - e.energy n₀)) * ‖e.currentElem n k‖ ^ 2)
  rw [FormEigenBasis.regularTerm]
  simp only
  split_ifs with h
  · rw [norm_zero]
    exact add_nonneg hn hk
  rcases lt_or_gt_of_ne h with h5 | h5
  · obtain ⟨h6, h7⟩ := hweight n k h5
    rw [Real.norm_of_nonneg (mul_nonneg h6 (sq_nonneg _))]
    refine le_add_of_le_of_nonneg ?_ hk
    rw [← mul_assoc, norm_currentElem_symm hS e k n]
    exact mul_le_mul_of_nonneg_right h7 (sq_nonneg _)
  · obtain ⟨h6, h7⟩ := hweight k n h5
    rw [show (e.prob β n - e.prob β k) / (e.energy k - e.energy n) =
      (e.prob β k - e.prob β n) / (e.energy n - e.energy k) by
        rw [← neg_sub (e.prob β k), ← neg_sub (e.energy n), neg_div_neg_eq],
      Real.norm_of_nonneg (mul_nonneg h6 (sq_nonneg _))]
    refine le_add_of_nonneg_of_le hn ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h7 (sq_nonneg _)

end Continuum

end MazurDual
