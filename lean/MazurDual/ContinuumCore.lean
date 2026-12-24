/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

/-!
# Quadratic forms with discrete spectrum

The inequality of Peierls and Bogoliubov for a quadratic form with an orthonormal eigenbasis, from
Jensen's inequality and Bessel's inequality.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace MazurDual

namespace FormCore

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] {κ κ' : Type*}

/-! ## Expansion in an orthonormal basis -/

theorem hasSum_weight (e : HilbertBasis κ ℂ 𝓗) (u : 𝓗) :
    HasSum (fun n => ‖⟪e n, u⟫_ℂ‖ ^ 2) (‖u‖ ^ 2) := by
  have h := Complex.hasSum_re (e.hasSum_inner_mul_inner u u)
  have h1 : ∀ n, (⟪u, e n⟫_ℂ * ⟪e n, u⟫_ℂ).re = ‖⟪e n, u⟫_ℂ‖ ^ 2 := by
    intro n
    rw [← inner_conj_symm u (e n), mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have h2 : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  simpa only [h1, h2] using h

section Form

variable {Q : Submodule ℂ 𝓗} (b : Q →ₗ⋆[ℂ] Q →ₗ[ℂ] ℂ) (hsymm : ∀ u v, starRingEnd ℂ (b u v) = b v u)
  {c : ℝ} (hlow : ∀ u : Q, 0 ≤ (b u u).re + c * ‖(u : 𝓗)‖ ^ 2) (e : HilbertBasis κ ℂ 𝓗)
  (hmem : ∀ n, e n ∈ Q) {E : κ → ℝ} (heig : ∀ n (v : Q), b ⟨e n, hmem n⟩ v = E n * ⟪e n, (v : 𝓗)⟫_ℂ)

include hlow heig in
theorem energy_add_nonneg (n : κ) : 0 ≤ E n + c := by
  have h := hlow ⟨e n, hmem n⟩
  have h1 : ‖e n‖ = 1 := e.orthonormal.1 n
  rw [heig, inner_self_eq_norm_sq_to_K, h1] at h
  simpa using h

include hsymm hlow heig in
/-- The eigenvalue expansion is at most the value of the form. -/
theorem expansion_le (u : Q) : (Summable fun n => ‖⟪e n, (u : 𝓗)⟫_ℂ‖ ^ 2 * E n) ∧
    ∑' n, ‖⟪e n, (u : 𝓗)⟫_ℂ‖ ^ 2 * E n ≤ (b u u).re := by
  classical
  have hw := hasSum_weight e (u : 𝓗)
  have hfin : ∀ s : Finset κ, ∑ n ∈ s, ‖⟪e n, (u : 𝓗)⟫_ℂ‖ ^ 2 * (E n + c) ≤
      (b u u).re + c * ‖(u : 𝓗)‖ ^ 2 := by
    intro s
    let P : Q := ∑ n ∈ s, ⟪e n, (u : 𝓗)⟫_ℂ • (⟨e n, hmem n⟩ : Q)
    have hP : (P : 𝓗) = ∑ n ∈ s, ⟪e n, (u : 𝓗)⟫_ℂ • e n := by
      simp only [P, Submodule.coe_sum, Submodule.coe_smul]
    have hPu : ∀ v : Q, b P v = ∑ n ∈ s, starRingEnd ℂ ⟪e n, (u : 𝓗)⟫_ℂ *
        (E n * ⟪e n, (v : 𝓗)⟫_ℂ) := by
      intro v
      simp only [P, map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
        smul_eq_mul, heig]
    have hval : ∀ v : Q, (∀ n ∈ s, ⟪e n, (v : 𝓗)⟫_ℂ = ⟪e n, (u : 𝓗)⟫_ℂ) →
        b P v = ((∑ n ∈ s, ‖⟪e n, (u : 𝓗)⟫_ℂ‖ ^ 2 * E n : ℝ) : ℂ) := by
      intro v hv
      rw [hPu, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hv n hn, mul_left_comm, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, mul_comm]
    have hcP : ∀ n ∈ s, ⟪e n, (P : 𝓗)⟫_ℂ = ⟪e n, (u : 𝓗)⟫_ℂ := by
      intro n hn
      rw [hP, e.orthonormal.inner_right_sum _ hn]
    have h1 := hval u fun _ _ => rfl
    have h2 := hval P hcP
    have h3 : b u P = ((∑ n ∈ s, ‖⟪e n, (u : 𝓗)⟫_ℂ‖ ^ 2 * E n : ℝ) : ℂ) := by
      rw [← hsymm, h1, Complex.conj_ofReal]
    have h4 := hlow (u - P)
    have h5 : (b (u - P) (u - P)).re = (b u u).re - ∑ n ∈ s, ‖⟪e n, (u : 𝓗)⟫_ℂ‖ ^ 2 * E n := by
      rw [map_sub b, LinearMap.sub_apply, map_sub, map_sub, h1, h2, h3, sub_self, sub_zero,
        Complex.sub_re, Complex.ofReal_re]
    have h6 : ‖((u - P : Q) : 𝓗)‖ ^ 2 = ‖(u : 𝓗)‖ ^ 2 - ∑ n ∈ s, ‖⟪e n, (u : 𝓗)⟫_ℂ‖ ^ 2 := by
      have h7 : ⟪(P : 𝓗), (u : 𝓗)⟫_ℂ = ((∑ n ∈ s, ‖⟪e n, (u : 𝓗)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [hP, sum_inner, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [inner_smul_left, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h8 : ⟪(P : 𝓗), (P : 𝓗)⟫_ℂ = ((∑ n ∈ s, ‖⟪e n, (u : 𝓗)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        conv_lhs => rw [hP]
        rw [sum_inner, Complex.ofReal_sum, ← hP]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [inner_smul_left, hcP n hn, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h9 : ∀ x : 𝓗, ‖x‖ ^ 2 = (⟪x, x⟫_ℂ).re := fun x => by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [h9, Submodule.coe_sub, inner_sub_left, inner_sub_right, inner_sub_right, h7, h8,
        ← inner_conj_symm (u : 𝓗) (P : 𝓗), h7, Complex.conj_ofReal, sub_self, sub_zero,
        Complex.sub_re, ← h9, Complex.ofReal_re]
    rw [h5, h6] at h4
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    nlinarith
  have hnn : ∀ n, 0 ≤ ‖⟪e n, (u : 𝓗)⟫_ℂ‖ ^ 2 * (E n + c) := fun n =>
    mul_nonneg (sq_nonneg _) (energy_add_nonneg b hlow e hmem heig n)
  have hs1 : Summable fun n => ‖⟪e n, (u : 𝓗)⟫_ℂ‖ ^ 2 * (E n + c) :=
    summable_of_sum_le hnn hfin
  have hle : ∑' n, ‖⟪e n, (u : 𝓗)⟫_ℂ‖ ^ 2 * (E n + c) ≤ (b u u).re + c * ‖(u : 𝓗)‖ ^ 2 :=
    hs1.tsum_le_of_sum_le hfin
  have heq : (fun n => ‖⟪e n, (u : 𝓗)⟫_ℂ‖ ^ 2 * E n) = fun n =>
      ‖⟪e n, (u : 𝓗)⟫_ℂ‖ ^ 2 * (E n + c) - ‖⟪e n, (u : 𝓗)⟫_ℂ‖ ^ 2 * c := by
    funext n
    ring
  have hs2 := hw.summable.mul_right c
  rw [heq]
  refine ⟨hs1.sub hs2, ?_⟩
  rw [hs1.tsum_sub hs2, tsum_mul_right, hw.tsum_eq]
  linarith

end Form

/-! ## The inequality of Peierls and Bogoliubov -/

theorem exp_tangent (x y : ℝ) : Real.exp x * (1 + (y - x)) ≤ Real.exp y := by
  have h := Real.add_one_le_exp (y - x)
  calc Real.exp x * (1 + (y - x)) ≤ Real.exp x * Real.exp (y - x) := by
        gcongr
        linarith
    _ = Real.exp y := by rw [← Real.exp_add]; ring_nf

/-- **Peierls' inequality.** The sum of `exp (-β a i)` over the values `a i` of the form for an
orthonormal family is at most the partition function. -/
theorem peierls (e : HilbertBasis κ' ℂ 𝓗) {E : κ' → ℝ} {β : ℝ} (hβ : 0 < β)
    (hZ : Summable fun n => Real.exp (-β * E n)) {f : κ → 𝓗} (hf : Orthonormal ℂ f) {a : κ → ℝ}
    (ha : ∀ i, (Summable fun n => ‖⟪e n, f i⟫_ℂ‖ ^ 2 * E n) ∧
      ∑' n, ‖⟪e n, f i⟫_ℂ‖ ^ 2 * E n ≤ a i) (s : Finset κ) :
    ∑ i ∈ s, Real.exp (-β * a i) ≤ ∑' n, Real.exp (-β * E n) := by
  have hle1 : ∀ i n, ‖⟪e n, f i⟫_ℂ‖ ^ 2 ≤ 1 := by
    intro i n
    have h := norm_inner_le_norm (𝕜 := ℂ) (e n) (f i)
    rw [e.orthonormal.1 n, hf.1 i, mul_one] at h
    exact pow_le_one₀ (norm_nonneg _) h
  have hsum : ∀ i, Summable fun n => ‖⟪e n, f i⟫_ℂ‖ ^ 2 * Real.exp (-β * E n) := fun i =>
    Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => mul_le_of_le_one_left (Real.exp_pos _).le (hle1 i n)) hZ
  have hone : ∀ i, Real.exp (-β * a i) ≤ ∑' n, ‖⟪e n, f i⟫_ℂ‖ ^ 2 * Real.exp (-β * E n) := by
    intro i
    have hw := hasSum_weight e (f i)
    rw [hf.1 i, one_pow] at hw
    have h1 : HasSum (fun n => Real.exp (-β * a i) * ((1 + β * a i) * ‖⟪e n, f i⟫_ℂ‖ ^ 2 -
        β * (‖⟪e n, f i⟫_ℂ‖ ^ 2 * E n))) (Real.exp (-β * a i) * ((1 + β * a i) * 1 -
          β * ∑' n, ‖⟪e n, f i⟫_ℂ‖ ^ 2 * E n)) :=
      ((hw.mul_left _).sub ((ha i).1.hasSum.mul_left β)).mul_left _
    have h2 := hasSum_le (fun n => ?_) h1 (hsum i).hasSum
    · refine le_trans ?_ h2
      have h3 := mul_le_mul_of_nonneg_left (ha i).2 hβ.le
      have h4 : (1 : ℝ) ≤ (1 + β * a i) * 1 - β * ∑' n, ‖⟪e n, f i⟫_ℂ‖ ^ 2 * E n := by linarith
      exact le_mul_of_one_le_right (Real.exp_pos _).le h4
    · have h3 := mul_le_mul_of_nonneg_left (exp_tangent (-β * a i) (-β * E n))
        (sq_nonneg ‖⟪e n, f i⟫_ℂ‖)
      refine le_trans (le_of_eq ?_) h3
      ring
  calc ∑ i ∈ s, Real.exp (-β * a i)
      ≤ ∑ i ∈ s, ∑' n, ‖⟪e n, f i⟫_ℂ‖ ^ 2 * Real.exp (-β * E n) :=
        Finset.sum_le_sum fun i _ => hone i
    _ = ∑' n, ∑ i ∈ s, ‖⟪e n, f i⟫_ℂ‖ ^ 2 * Real.exp (-β * E n) :=
        (Summable.tsum_finsetSum fun i _ => hsum i).symm
    _ ≤ ∑' n, Real.exp (-β * E n) := by
        refine (summable_sum fun i _ => hsum i).tsum_le_tsum (fun n => ?_) hZ
        rw [← Finset.sum_mul]
        refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
        have h := hf.sum_inner_products_le (s := s) (e n)
        rw [e.orthonormal.1 n, one_pow] at h
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
        rw [norm_inner_symm]

/-- **The inequality of Peierls and Bogoliubov.** The free energy is at most the free energy of the
levels `E₀ i` plus the mean change of the energy. -/
theorem peierls_bogoliubov (e : HilbertBasis κ' ℂ 𝓗) {E : κ' → ℝ} {β : ℝ} (hβ : 0 < β)
    (hZ : Summable fun n => Real.exp (-β * E n)) {f : κ → 𝓗} (hf : Orthonormal ℂ f)
    {a E₀ : κ → ℝ} (ha : ∀ i, (Summable fun n => ‖⟪e n, f i⟫_ℂ‖ ^ 2 * E n) ∧
      ∑' n, ‖⟪e n, f i⟫_ℂ‖ ^ 2 * E n ≤ a i) (hZ₀ : Summable fun i => Real.exp (-β * E₀ i))
    (hpos : 0 < ∑' i, Real.exp (-β * E₀ i))
    (hsum : Summable fun i => Real.exp (-β * E₀ i) / (∑' i, Real.exp (-β * E₀ i)) * (a i - E₀ i)) :
    -β⁻¹ * Real.log (∑' n, Real.exp (-β * E n)) ≤
      -β⁻¹ * Real.log (∑' i, Real.exp (-β * E₀ i)) +
        ∑' i, Real.exp (-β * E₀ i) / (∑' i, Real.exp (-β * E₀ i)) * (a i - E₀ i) := by
  obtain ⟨Z₀, hZ₀def⟩ : ∃ Z₀, Z₀ = ∑' i, Real.exp (-β * E₀ i) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ∑' i, Real.exp (-β * E₀ i) / Z₀ * (a i - E₀ i) := ⟨_, rfl⟩
  rw [← hZ₀def] at hpos hsum ⊢
  rw [← hD]
  have h1 : HasSum (fun i => Real.exp (-β * D) * ((1 + β * D) * Real.exp (-β * E₀ i) -
      β * Z₀ * (Real.exp (-β * E₀ i) / Z₀ * (a i - E₀ i))))
      (Real.exp (-β * D) * ((1 + β * D) * Z₀ - β * Z₀ * D)) := by
    have h2 := hsum.hasSum
    rw [← hD] at h2
    have h3 := hZ₀.hasSum
    rw [← hZ₀def] at h3
    exact ((h3.mul_left _).sub (h2.mul_left _)).mul_left _
  have h4 : ∀ i, Real.exp (-β * D) * ((1 + β * D) * Real.exp (-β * E₀ i) -
      β * Z₀ * (Real.exp (-β * E₀ i) / Z₀ * (a i - E₀ i))) ≤ Real.exp (-β * a i) := by
    intro i
    have h5 := mul_le_mul_of_nonneg_left (exp_tangent (-β * D) (-β * (a i - E₀ i)))
      (Real.exp_pos (-β * E₀ i)).le
    refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_))
    · field_simp
      ring
    · rw [← Real.exp_add]
      ring_nf
  have h5 : Real.exp (-β * D) * Z₀ ≤ ∑' n, Real.exp (-β * E n) := by
    have h6 : Real.exp (-β * D) * ((1 + β * D) * Z₀ - β * Z₀ * D) = Real.exp (-β * D) * Z₀ := by
      ring
    rw [← h6]
    exact hasSum_le_of_sum_le h1 fun s =>
      (Finset.sum_le_sum fun i _ => h4 i).trans (peierls e hβ hZ hf ha s)
  have h6 := Real.log_le_log (by positivity) h5
  rw [Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp] at h6
  have h7 := mul_le_mul_of_nonneg_left h6 (inv_pos.2 hβ).le
  have h8 : β⁻¹ * (-β * D + Real.log Z₀) = -D + β⁻¹ * Real.log Z₀ := by
    field_simp
  rw [h8] at h7
  linarith

end FormCore

end MazurDual
