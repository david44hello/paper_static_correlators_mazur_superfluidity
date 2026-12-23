/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Schur
public import MazurDual.FreeEnergy

/-!
# The limit of temperature zero

At fixed volume the Gibbs state converges to the equal-weight mixture of all ground states, faster
than the temperature. The Drude weight has a finite limit. The stiffness has the same
limit if the current does not fluctuate in the ground-state mixture, and tends to `-∞` otherwise.
-/

@[expose] public section

open Matrix Filter Topology

namespace MazurDual

variable {n : Type*} [Fintype n] [DecidableEq n] {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem tendsto_mul_exp_neg {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun β : ℝ => β * Real.exp (-β * δ)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.atTop_mul_const hδ)
  have h2 := h1.mul_const δ⁻¹
  rw [zero_mul] at h2
  refine h2.congr fun β => ?_
  simp only [Function.comp_apply, id, pow_one]
  rw [neg_mul]
  field_simp

namespace EigenBasis

variable {H : Matrix n n ℂ} (e : EigenBasis H)

theorem sum_groundProb [Nonempty n] : ∑ i, e.groundProb i = 1 := by
  obtain ⟨a, ha⟩ := Finite.exists_min e.energy
  have hc : 0 < (Finset.univ.filter fun i => ∀ j, e.energy i ≤ e.energy j).card :=
    Finset.card_pos.2 ⟨a, by simpa using ha⟩
  simp only [groundProb]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hc.ne')

theorem groundProb_nonneg (i : n) : 0 ≤ e.groundProb i := by
  rw [groundProb]
  split_ifs
  · exact inv_nonneg.2 (Nat.cast_nonneg _)
  · exact le_rfl

/-- The Boltzmann probabilities converge to the ground-state probabilities, faster than `1 / β`. -/
theorem tendsto_mul_prob_sub (i : n) :
    Tendsto (fun β => β * (e.prob β i - e.groundProb i)) atTop (𝓝 0) := by
  classical
  have hne : Nonempty n := ⟨i⟩
  obtain ⟨a, ha⟩ := Finite.exists_min e.energy
  let G : Finset n := Finset.univ.filter fun i => ∀ j, e.energy i ≤ e.energy j
  have hG : ∀ k, k ∈ G ↔ e.energy k = e.energy a := by
    intro k
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => le_antisymm (h a) (ha k), fun h j => h ▸ ha j⟩
  have hgp : ∀ k, e.groundProb k = if k ∈ G then ((G.card : ℝ))⁻¹ else 0 := by
    intro k
    simp only [groundProb, G, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard : (1 : ℝ) ≤ G.card := by
    exact_mod_cast Finset.card_pos.2 ⟨a, (hG a).2 rfl⟩
  let w : ℝ → n → ℝ := fun β k => Real.exp (-β * (e.energy k - e.energy a))
  let r : ℝ → ℝ := fun β => ∑ k ∈ Gᶜ, w β k
  have hwpos : ∀ β k, 0 < w β k := fun β k => Real.exp_pos _
  have hr : ∀ β, 0 ≤ r β := fun β => Finset.sum_nonneg fun k _ => (hwpos β k).le
  have hsum : ∀ β, ∑ k, w β k = G.card + r β := by
    intro β
    rw [← Finset.sum_add_sum_compl G]
    congr 1
    rw [Finset.sum_congr rfl fun k hk => show w β k = 1 by simp [w, (hG k).1 hk]]
    simp
  have hprob : ∀ β k, e.prob β k = w β k / (G.card + r β) := by
    intro β k
    have h1 : ∀ k, Real.exp (-β * e.energy k) = w β k * Real.exp (-β * e.energy a) := by
      intro k
      simp only [w]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [prob, h1, Finset.sum_congr rfl fun k _ => h1 k, ← Finset.sum_mul, hsum]
    exact mul_div_mul_right _ _ (Real.exp_pos _).ne'
  have hbound : ∀ β, |e.prob β i - e.groundProb i| ≤ r β := by
    intro β
    have hpos : (0 : ℝ) < G.card + r β := by linarith [hr β]
    rw [hprob, hgp]
    by_cases hi : i ∈ G
    · have hw : w β i = 1 := by simp [w, (hG i).1 hi]
      rw [ite_eq_left hi, hw, abs_sub_comm, abs_of_nonneg]
      · have h1 : (1 : ℝ) ≤ G.card * (G.card + r β) := by nlinarith [hr β]
        rw [inv_eq_one_div, div_sub_div _ _ (by linarith) hpos.ne', div_le_iff₀ (by linarith)]
        nlinarith [mul_nonneg (hr β) (sub_nonneg.2 h1)]
      · rw [sub_nonneg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by linarith) (by linarith [hr β])
    · rw [ite_eq_right hi, sub_zero, abs_of_nonneg (div_nonneg (hwpos β i).le hpos.le)]
      calc w β i / (G.card + r β) ≤ w β i / 1 :=
            div_le_div_of_nonneg_left (hwpos β i).le one_pos (by linarith [hr β])
        _ = w β i := div_one _
        _ ≤ r β := Finset.single_le_sum (f := w β) (fun k _ => (hwpos β k).le)
            (Finset.mem_compl.2 hi)
  have hlim : Tendsto (fun β => β * r β) atTop (𝓝 0) := by
    have h1 : ∀ k ∈ Gᶜ, Tendsto (fun β => β * w β k) atTop (𝓝 0) := by
      intro k hk
      refine tendsto_mul_exp_neg (sub_pos.2 (lt_of_le_of_ne (ha k) fun h => ?_))
      exact Finset.mem_compl.1 hk ((hG k).2 h.symm)
    have h2 := tendsto_finsetSum _ h1
    simpa only [Finset.sum_const_zero, ← Finset.mul_sum] using h2
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hβ]
  exact mul_le_mul_of_nonneg_left (hbound β) hβ

theorem tendsto_prob (i : n) : Tendsto (fun β => e.prob β i) atTop (𝓝 (e.groundProb i)) := by
  have h1 := (e.tendsto_mul_prob_sub i).mul tendsto_inv_atTop_zero
  rw [mul_zero] at h1
  have h2 := (h1.add_const (e.groundProb i))
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  field_simp
  ring

/-- The Gibbs state converges to the equal-weight mixture of all ground states. -/
theorem tendsto_gibbs : Tendsto (fun β => gibbs β H) atTop (𝓝 e.groundState) := by
  have h1 : ∀ β, gibbs β H = e.vec * diagonal (fun i => (e.prob β i : ℂ)) * e.vecᴴ := by
    intro β
    rw [← e.elem_gibbs, e.conj_elem]
  have h2 : Tendsto (fun β => diagonal fun i => (e.prob β i : ℂ)) atTop
      (𝓝 (diagonal fun i => (e.groundProb i : ℂ))) := by
    have h3 : Continuous fun d : n → ℂ => diagonal d := continuous_id.matrix_diagonal
    refine (h3.tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
    exact (Complex.continuous_ofReal.tendsto _).comp (e.tendsto_prob i)
  simp only [h1, groundState]
  exact (h2.const_mul _).mul_const _

theorem tendsto_expect (A : Matrix n n ℂ) :
    Tendsto (fun β => expect (gibbs β H) A) atTop (𝓝 (expect e.groundState A)) := by
  have h : Continuous fun ρ : Matrix n n ℂ => expect ρ A := by unfold expect; fun_prop
  exact (h.tendsto _).comp e.tendsto_gibbs

theorem tendsto_drude (V : ℝ) (J K : Matrix n n ℂ) :
    Tendsto (fun β => e.drude V β J K) atTop
      (𝓝 (V⁻¹ * (expect e.groundState K).re - e.regularWeight V e.groundProb J)) := by
  refine Tendsto.sub (((Complex.continuous_re.tendsto _).comp (e.tendsto_expect K)).const_mul _) ?_
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_)
  split_ifs
  · exact tendsto_const_nhds
  · exact (((e.tendsto_prob i).sub (e.tendsto_prob j)).div_const _).mul_const _

/-- The fluctuation of the current inside the levels, for a mixture with probabilities `p`. -/
noncomputable def fluctuation (p : n → ℝ) (J : Matrix n n ℂ) : ℝ :=
  (∑ i, ∑ j, if e.energy i = e.energy j then p i * ‖e.elem J i j‖ ^ 2 else 0)
    - (∑ i, p i * (e.elem J i i).re) ^ 2

theorem fluctuation_nonneg {p : n → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (J : Matrix n n ℂ) : 0 ≤ e.fluctuation p J := by
  have h1 : (∑ i, p i * (e.elem J i i).re) ^ 2 ≤ ∑ i, p i * (e.elem J i i).re ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => √(p i))
      (fun i => √(p i) * (e.elem J i i).re)
    simp only [← mul_assoc, Real.mul_self_sqrt (hp _), mul_pow, Real.sq_sqrt (hp _), hs,
      one_mul] at hcs
    exact hcs
  have h2 : ∑ i, p i * (e.elem J i i).re ^ 2 ≤
      ∑ i, ∑ j, if e.energy i = e.energy j then p i * ‖e.elem J i j‖ ^ 2 else 0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 : p i * (e.elem J i i).re ^ 2 ≤
        if e.energy i = e.energy i then p i * ‖e.elem J i i‖ ^ 2 else 0 := by
      rw [ite_eq_left rfl, ← sq_abs]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2) (hp i)
    refine h3.trans (Finset.single_le_sum (f := fun j => if e.energy i = e.energy j then
      p i * ‖e.elem J i j‖ ^ 2 else 0) (fun j _ => ?_) (Finset.mem_univ i))
    split_ifs
    · exact mul_nonneg (hp i) (sq_nonneg _)
    · exact le_rfl
  rw [fluctuation]
  linarith

theorem plateau_eq (V β : ℝ) (J : Matrix n n ℂ) :
    e.plateau V β J = β / V * e.fluctuation (e.prob β) J := by
  rw [plateau, fluctuation, e.expect_eq (e.elem_gibbs β), Complex.re_sum]
  simp only [Complex.re_ofReal_mul]

/-- The plateau is nonnegative. -/
theorem plateau_nonneg [Nonempty n] {V β : ℝ} (hV : 0 < V) (hβ : 0 ≤ β) (J : Matrix n n ℂ) :
    0 ≤ e.plateau V β J := by
  rw [plateau_eq]
  exact mul_nonneg (div_nonneg hβ hV.le)
    (e.fluctuation_nonneg (fun i => (e.prob_pos β i).le) (e.sum_prob β) J)

theorem tendsto_mul_fluctuation_sub (J : Matrix n n ℂ) :
    Tendsto (fun β => β * (e.fluctuation (e.prob β) J - e.fluctuation e.groundProb J))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun β => ∑ i, ∑ j, if e.energy i = e.energy j then
      β * (e.prob β i - e.groundProb i) * ‖e.elem J i j‖ ^ 2 else 0) atTop (𝓝 0) := by
    have h : Tendsto (fun β => ∑ i, ∑ j, if e.energy i = e.energy j then
        β * (e.prob β i - e.groundProb i) * ‖e.elem J i j‖ ^ 2 else 0) atTop
        (𝓝 (∑ _i : n, ∑ _j : n, (0 : ℝ))) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      split_ifs
      · simpa using (e.tendsto_mul_prob_sub i).mul_const (‖e.elem J i j‖ ^ 2)
      · exact tendsto_const_nhds
    simpa using h
  have h2 : Tendsto (fun β => ∑ i, β * (e.prob β i - e.groundProb i) * (e.elem J i i).re) atTop
      (𝓝 0) := by
    have h : Tendsto (fun β => ∑ i, β * (e.prob β i - e.groundProb i) * (e.elem J i i).re) atTop
        (𝓝 (∑ _i : n, (0 : ℝ))) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      simpa using (e.tendsto_mul_prob_sub i).mul_const (e.elem J i i).re
    simpa using h
  have h3 : Tendsto (fun β => ∑ i, (e.prob β i + e.groundProb i) * (e.elem J i i).re) atTop
      (𝓝 (∑ i, (e.groundProb i + e.groundProb i) * (e.elem J i i).re)) :=
    tendsto_finsetSum _ fun i _ => ((e.tendsto_prob i).add_const _).mul_const _
  have h4 := h1.sub (h2.mul h3)
  rw [zero_mul, sub_zero] at h4
  refine h4.congr fun β => ?_
  have h5 : ∑ i, β * (e.prob β i - e.groundProb i) * (e.elem J i i).re =
      β * (∑ i, e.prob β i * (e.elem J i i).re - ∑ i, e.groundProb i * (e.elem J i i).re) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h6 : ∑ i, (e.prob β i + e.groundProb i) * (e.elem J i i).re =
      ∑ i, e.prob β i * (e.elem J i i).re + ∑ i, e.groundProb i * (e.elem J i i).re := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h7 : (∑ i, ∑ j, if e.energy i = e.energy j then
      β * (e.prob β i - e.groundProb i) * ‖e.elem J i j‖ ^ 2 else 0) =
      β * ((∑ i, ∑ j, if e.energy i = e.energy j then e.prob β i * ‖e.elem J i j‖ ^ 2 else 0) -
        ∑ i, ∑ j, if e.energy i = e.energy j then e.groundProb i * ‖e.elem J i j‖ ^ 2 else 0) := by
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [h5, h6, h7, fluctuation, fluctuation]
  ring

end EigenBasis

/-- **The stiffness at temperature zero.** It equals the Drude weight if the current does not
fluctuate inside the ground-state mixture, and is `-∞` otherwise. -/
theorem tendsto_stiffness [Nonempty n] {H : ℝ → Matrix n n ℂ} (hH : IsTwist H)
    (e : EigenBasis (H 0)) {V : ℝ} (hV : 0 < V) :
    Tendsto (fun β => (stiffness V β H : EReal)) atTop
      (𝓝 (if e.fluctuation e.groundProb (current H) = 0 then
        ((V⁻¹ * (expect e.groundState (diamagnetic H)).re
          - e.regularWeight V e.groundProb (current H) : ℝ) : EReal) else ⊥)) := by
  have h1 : ∀ᶠ β in atTop, e.drude V β (current H) (diamagnetic H)
      - V⁻¹ * (β * (e.fluctuation (e.prob β) (current H)
        - e.fluctuation e.groundProb (current H)))
      - V⁻¹ * (β * e.fluctuation e.groundProb (current H)) = stiffness V β H := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [drude_eq_stiffness_add_plateau_of_ne_zero hH e hβ.ne', e.plateau_eq]
    ring
  have h2 := (e.tendsto_drude V (current H) (diamagnetic H)).sub
    ((e.tendsto_mul_fluctuation_sub (current H)).const_mul V⁻¹)
  rw [mul_zero, sub_zero] at h2
  split_ifs with h
  · refine (continuous_coe_real_ereal.tendsto _).comp (h2.congr' ?_)
    filter_upwards [h1] with β hβ
    rw [← hβ, h]
    ring
  · have h3 : 0 < e.fluctuation e.groundProb (current H) :=
      lt_of_le_of_ne (e.fluctuation_nonneg e.groundProb_nonneg e.sum_groundProb _) (Ne.symm h)
    have h4 : Tendsto (fun β => V⁻¹ * (β * e.fluctuation e.groundProb (current H))) atTop atTop :=
      (tendsto_id.atTop_mul_const h3).const_mul_atTop (inv_pos.2 hV)
    have h5 := h2.add_atBot (tendsto_neg_atTop_atBot.comp h4)
    refine EReal.tendsto_coe_nhds_bot_iff.2 (h5.congr' ?_)
    filter_upwards [h1] with β hβ
    rw [← hβ]
    simp only [Function.comp_apply]
    ring

end MazurDual
