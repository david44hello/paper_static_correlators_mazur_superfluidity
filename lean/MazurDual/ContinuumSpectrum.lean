/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.ContinuumForm
public import MazurDual.ContinuumFourierBasis
public import MazurDual.ContinuumFourierForm

/-!
# Discrete spectrum and trace class

The relative form bound of the potential gives a complete orthonormal system of eigenvectors for
every twist, and the partition function is finite at every positive temperature.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace MazurDual

namespace Continuum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {S : Continuum ι d}

theorem root_mem_domain (hS : S.IsAdmissible) {u : WaveFn ι d} (hu : u ∈ sector ι d S.ε) :
    S.root u ∈ S.domain :=
  ⟨root_mem_sobolev hS.m_pos hS.L_pos u, (root_mem_sector hS.m_pos).2 hu⟩

/-- **Discrete spectrum.** An eigenbasis exists for every twist. -/
theorem exists_formEigenBasis (hS : S.IsAdmissible) (θ : ℝ) :
    ∃ κ : Type, Nonempty (S.FormEigenBasis θ κ) := by
  have hm := hS.m_pos
  have hL := hS.L_pos
  obtain ⟨δ, c, C, hδ, hC, hbound⟩ := exists_form_bounds hS θ
  have hcomplete : CompleteSpace (sector ι d S.ε) := isClosed_sector.completeSpace_coe
  have hmem : ∀ f : sector ι d S.ε, S.root f ∈ S.domain := fun f => root_mem_domain hS f.2
  let R : sector ι d S.ε →L[ℂ] sector ι d S.ε :=
    (S.root ∘L (sector ι d S.ε).subtypeL).codRestrict _ fun f => (hmem f).2
  have hRc : ∀ f, (R f : WaveFn ι d) = S.root f := fun f => rfl
  have hR : IsCompactOperator R :=
    ((isCompactOperator_root hm hL).comp_clm (sector ι d S.ε).subtypeL).codRestrict
      (fun f => (hmem f).2) isClosed_sector
  let B : sector ι d S.ε → sector ι d S.ε → ℂ := fun f g =>
    S.energyForm θ (S.root f) (S.root g) + c * ⟪S.root f, S.root g⟫_ℂ
  have hBre : ∀ f, (B f f).re = (S.energyForm θ (S.root f) (S.root f)).re + c * ‖S.root f‖ ^ 2 := by
    intro f
    have h1 : (c * ⟪S.root f, S.root f⟫_ℂ : ℂ) = ((c * ‖S.root f‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_mul, Complex.ofReal_pow]
      rfl
    simp only [B]
    rw [h1, Complex.add_re, Complex.ofReal_re]
  obtain ⟨κ, b, μ, f, hf⟩ := exists_eigenbasis_of_form R hR
    (fun f g => inner_root hm (f : WaveFn ι d) g)
    (fun f hf => Subtype.ext (root_injective hm (by
      rw [← hRc, hf, Submodule.coe_zero, map_zero])))
    B
    (fun f g h => by
      simp only [B]
      rw [Submodule.coe_add, map_add, energyForm_add_right hS θ (hmem f) (hmem g) (hmem h),
        inner_add_right]
      ring)
    (fun z f g => by
      simp only [B]
      rw [Submodule.coe_smul, map_smul, energyForm_smul_right θ z (hmem f) (hmem g),
        inner_smul_right]
      ring)
    (fun f g => by
      simp only [B]
      rw [map_add, map_mul, energyForm_symm, inner_conj_symm, Complex.conj_ofReal])
    hδ hC
    (fun f => by
      rw [hBre, ← Submodule.norm_coe f, ← norm_sq_root hm hL (f : WaveFn ι d)]
      exact (hbound _ (hmem f)).1)
    (fun f => by
      rw [hBre, ← Submodule.norm_coe f, ← norm_sq_root hm hL (f : WaveFn ι d)]
      exact (hbound _ (hmem f)).2)
  have hbf : ∀ n, (b n : WaveFn ι d) = S.root (f n) := fun n => congrArg Subtype.val (hf n).1
  refine ⟨κ, ⟨⟨fun n => μ n - c, b, fun n => ?_, fun n v hv => ?_⟩⟩⟩
  · rw [hbf]
    exact hmem _
  · obtain ⟨g, rfl⟩ := exists_root_eq hm hv.1
    have hg : g ∈ sector ι d S.ε := (root_mem_sector hm).1 hv.2
    have h1 : S.energyForm θ (S.root (f n)) (S.root g) + c * ⟪S.root (f n), S.root g⟫_ℂ =
        μ n * ⟪(b n : WaveFn ι d), S.root g⟫_ℂ := (hf n).2 ⟨g, hg⟩
    rw [hbf] at h1 ⊢
    push_cast
    linear_combination h1

/-- Jensen's inequality for the exponential function and a weighted sum. -/
theorem exp_neg_tsum_le {K : Type} {p y : K → ℝ} {Y : ℝ} (hp : ∀ k, 0 ≤ p k) (h1 : HasSum p 1)
    (hY : HasSum (fun k => y k * p k) Y) (hs : Summable fun k => p k * Real.exp (-y k)) :
    Real.exp (-Y) ≤ ∑' k, p k * Real.exp (-y k) := by
  have h2 : HasSum (fun k => Real.exp (-Y) * ((1 + Y) * p k - y k * p k)) (Real.exp (-Y)) := by
    have h3 := ((h1.mul_left (1 + Y)).sub hY).mul_left (Real.exp (-Y))
    simpa using h3
  refine hasSum_le (fun k => ?_) h2 hs.hasSum
  have h4 : Real.exp (-Y) * (1 + Y - y k) ≤ Real.exp (-y k) := by
    have h5 : Real.exp (-y k) = Real.exp (-Y) * Real.exp (Y - y k) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h5]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    linarith [Real.add_one_le_exp (Y - y k)]
  calc Real.exp (-Y) * ((1 + Y) * p k - y k * p k)
      = p k * (Real.exp (-Y) * (1 + Y - y k)) := by ring
    _ ≤ p k * Real.exp (-y k) := mul_le_mul_of_nonneg_left h4 (hp k)

/-- **Trace class.** The partition function is a convergent sum at every positive temperature. -/
theorem summable_partition (hS : S.IsAdmissible) {θ : ℝ} {κ : Type} (e : S.FormEigenBasis θ κ)
    {β : ℝ} (hβ : 0 < β) : Summable fun n => Real.exp (-β * e.energy n) := by
  have hm := hS.m_pos
  obtain ⟨δ, c, C, hδ, hC, hbound⟩ := exists_form_bounds hS θ
  have ho : Orthonormal ℂ fun n => (e.state n : WaveFn ι d) :=
    e.state.orthonormal.comp_linearIsometry (sector ι d S.ε).subtypeₗᵢ
  have hG := summable_exp_level hm hS.L_pos (mul_pos hβ hδ)
  have hGle : ∀ k, Real.exp (-(β * δ * S.level k)) ≤ 1 := fun k => by
    rw [Real.exp_le_one_iff, neg_nonpos]
    have := level_nonneg hm k
    positivity
  have hs : ∀ u : WaveFn ι d,
      Summable fun k => ‖coeff u k‖ ^ 2 * Real.exp (-(β * δ * S.level k)) := fun u =>
    Summable.of_nonneg_of_le (fun k => by positivity)
      (fun k => mul_le_of_le_one_right (sq_nonneg _) (hGle k)) (hasSum_sq_coeff u).summable
  have key : ∀ n, Real.exp (-β * e.energy n) ≤ Real.exp (β * c) *
      ∑' k, ‖coeff (e.state n : WaveFn ι d) k‖ ^ 2 * Real.exp (-(β * δ * S.level k)) := by
    intro n
    have hn : ‖(e.state n : WaveFn ι d)‖ = 1 := ho.norm_eq_one n
    have hE : (S.energyForm θ (e.state n) (e.state n)).re = e.energy n := by
      rw [e.eigen n _ (e.mem_domain n), inner_self_eq_norm_sq_to_K, hn]
      simp
    have h1 := (hbound _ (e.mem_domain n)).1
    rw [hE, hn] at h1
    have h2 := (hasSum_kinetic (S := S) (e.mem_domain n).1).mul_left (β * δ)
    have h3 := exp_neg_tsum_le (fun k => sq_nonneg ‖coeff (e.state n : WaveFn ι d) k‖)
      (by simpa [hn] using hasSum_sq_coeff (e.state n : WaveFn ι d))
      (h2.congr_fun fun k => by ring) (hs _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 := mul_le_mul_of_nonneg_left h1 hβ.le
    nlinarith [mul_pos hβ hδ]
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) key (Summable.mul_left _ ?_)
  refine summable_of_sum_le (c := ∑' k, Real.exp (-(β * δ) * S.level k))
    (fun n => tsum_nonneg fun k => by positivity) fun s => ?_
  rw [← Summable.tsum_finsetSum fun n _ => hs _]
  refine Summable.tsum_le_tsum (fun k => ?_) (summable_sum fun n _ => hs _) hG
  rw [← Finset.sum_mul, neg_mul]
  refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
  have h5 := ho.sum_inner_products_le (planeWave ι d k) (s := s)
  rw [(planeWave ι d).orthonormal.norm_eq_one k, one_pow] at h5
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) h5
  rw [coeff, norm_inner_symm]

end Continuum

end MazurDual
