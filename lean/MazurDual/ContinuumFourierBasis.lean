/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

/-!
# Eigenvectors of a quadratic form with a compact embedding

A bounded, Hermitian and coercive form, transported by a compact, symmetric and injective operator,
has a complete orthonormal system of eigenvectors.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace MazurDual

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem hilbertBasis_ext {κ : Type} (b : HilbertBasis κ ℂ H) {x : H} (h : ∀ i, ⟪b i, x⟫_ℂ = 0) :
    x = 0 := by
  apply b.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply, h, map_zero]
  rfl

/-- The **spectral theorem** for a compact symmetric operator, with an orthonormal basis of
eigenvectors. -/
theorem exists_hilbertBasis_eigenvectors (K : H →L[ℂ] H) (hK : IsCompactOperator K)
    (hsymm : (K : H →ₗ[ℂ] H).IsSymmetric) :
    ∃ (κ : Type) (b : HilbertBasis κ ℂ H) (ν : κ → ℂ), ∀ n, K (b n) = ν n • b n := by
  let V : ℂ → Submodule ℂ H := fun z => Module.End.eigenspace (K : Module.End ℂ H) z
  have hV : ∀ z x, x ∈ V z ↔ K x = z • x := fun z x => Module.End.mem_eigenspace_iff
  have hc : ∀ z, CompleteSpace (V z) := fun z => by
    have h1 : IsClosed (V z : Set H) := by
      have h2 : (V z : Set H) = {x | K x = z • x} := Set.ext fun x => hV z x
      rw [h2]
      exact isClosed_eq K.continuous (continuous_const_smul z)
    exact h1.completeSpace_coe
  choose w b hb using fun z => exists_hilbertBasis ℂ (V z)
  have ho : Orthonormal ℂ fun a : Σ z, w z => ((b a.1 a.2 : V a.1) : H) :=
    hsymm.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal fun z => (b z).orthonormal
  have hbot :
      (Submodule.span ℂ (Set.range fun a : Σ z, w z => ((b a.1 a.2 : V a.1) : H)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h1 : x ∈ (⨆ z, V z)ᗮ := by
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro z
      rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff]
      refine hilbertBasis_ext (b z) fun i => ?_
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      exact (Submodule.mem_orthogonal _ x).1 hx _ (Submodule.subset_span (Set.mem_range_self
        (f := fun a : Σ z, w z => ((b a.1 a.2 : V a.1) : H)) ⟨z, i⟩))
    have h2 := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hK hsymm
    exact (Submodule.eq_bot_iff _).1 h2 x h1
  refine ⟨Σ z, w z, HilbertBasis.mkOfOrthogonalEqBot ho hbot, fun a => a.1, fun a => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (hV _ _).1 (b a.1 a.2).2

omit [CompleteSpace H] in
/-- The Cauchy–Schwarz inequality for a nonnegative Hermitian form. -/
theorem form_norm_le (B : H → H → ℂ) (hadd : ∀ f g h, B f (g + h) = B f g + B f h)
    (hsmul : ∀ (c : ℂ) f g, B f (c • g) = c * B f g)
    (hconj : ∀ f g, (starRingEnd ℂ) (B f g) = B g f) {C : ℝ} (hC : 0 ≤ C)
    (hlow : ∀ f, 0 ≤ (B f f).re) (hup : ∀ f, (B f f).re ≤ C * ‖f‖ ^ 2) (f g : H) :
    ‖B f g‖ ≤ C * ‖f‖ * ‖g‖ := by
  let core : PreInnerProductSpace.Core ℂ H :=
    { inner := B
      conj_inner_symm := fun x y => hconj y x
      re_inner_nonneg := hlow
      add_left := fun x y z => by rw [← hconj, hadd, map_add, hconj, hconj]
      smul_left := fun x y c => by rw [← hconj, hsmul, map_mul, hconj] }
  have h1 : ‖B f g‖ * ‖B g f‖ ≤ (B f f).re * (B g g).re :=
    @InnerProductSpace.Core.inner_mul_inner_self_le ℂ H _ _ _ core f g
  have h2 : ‖B g f‖ = ‖B f g‖ := by rw [← hconj, RCLike.norm_conj]
  rw [h2] at h1
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  calc ‖B f g‖ ^ 2 = ‖B f g‖ * ‖B f g‖ := sq _
    _ ≤ (B f f).re * (B g g).re := h1
    _ ≤ (C * ‖f‖ ^ 2) * (C * ‖g‖ ^ 2) :=
        mul_le_mul (hup f) (hup g) (hlow g) (by positivity)
    _ = (C * ‖f‖ * ‖g‖) ^ 2 := by ring

/-- **Eigenvectors of a form.** The form `B` is Hermitian, bounded and coercive, and `R` is compact,
symmetric and injective. Then there is an orthonormal basis `R (f n)` with
`B (f n) g = μ n ⟪R (f n), R g⟫` for all `g`. -/
theorem exists_eigenbasis_of_form (R : H →L[ℂ] H) (hR : IsCompactOperator R)
    (hsymm : ∀ f g, ⟪R f, g⟫_ℂ = ⟪f, R g⟫_ℂ) (hinj : ∀ f, R f = 0 → f = 0)
    (B : H → H → ℂ) (hadd : ∀ f g h, B f (g + h) = B f g + B f h)
    (hsmul : ∀ (c : ℂ) f g, B f (c • g) = c * B f g)
    (hconj : ∀ f g, (starRingEnd ℂ) (B f g) = B g f) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hlow : ∀ f, δ * ‖f‖ ^ 2 ≤ (B f f).re) (hup : ∀ f, (B f f).re ≤ C * ‖f‖ ^ 2) :
    ∃ (κ : Type) (b : HilbertBasis κ ℂ H) (μ : κ → ℝ) (f : κ → H),
      ∀ n, b n = R (f n) ∧ ∀ g, B (f n) g = μ n * ⟪b n, R g⟫_ℂ := by
  have hbound := form_norm_le B hadd hsmul hconj hC
    (fun f => le_trans (by positivity) (hlow f)) hup
  let B' : H →L⋆[ℂ] H →L[ℂ] ℂ :=
    LinearMap.mkContinuous₂ (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) B
      (fun x y z => by rw [← hconj, hadd, map_add, hconj, hconj])
      (fun c x y => by rw [← hconj, hsmul, map_mul, hconj]; rfl)
      hadd hsmul) C hbound
  let A : H →L[ℂ] H := InnerProductSpace.continuousLinearMapOfBilin B'
  have hA : ∀ f g, ⟪A f, g⟫_ℂ = B f g := fun f g =>
    InnerProductSpace.continuousLinearMapOfBilin_apply B' f g
  have hunit : IsUnit A := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map A (c := ⟨δ, hδ.le⟩) hδ
      fun x => ?_
    rw [hA, mul_comm]
    exact (hlow x).trans (Complex.re_le_norm _)
  obtain ⟨U, hU⟩ := hunit
  let Ai : H →L[ℂ] H := ↑U⁻¹
  have hAi : ∀ x, A (Ai x) = x := fun x => by
    have h : A * Ai = 1 := by rw [← hU]; exact U.mul_inv
    exact congrArg (fun T : H →L[ℂ] H => T x) h
  have hAisymm : ∀ x y, ⟪Ai x, y⟫_ℂ = ⟪x, Ai y⟫_ℂ := fun x y => by
    have h1 : ⟪Ai x, y⟫_ℂ = ⟪Ai x, A (Ai y)⟫_ℂ := by rw [hAi]
    have h2 : ⟪x, Ai y⟫_ℂ = ⟪A (Ai x), Ai y⟫_ℂ := by rw [hAi]
    rw [h1, h2, hA, ← inner_conj_symm, hA, hconj]
  let K : H →L[ℂ] H := R ∘L Ai ∘L R
  have hKsymm : (K : H →ₗ[ℂ] H).IsSymmetric := fun x y => by
    change ⟪R (Ai (R x)), y⟫_ℂ = ⟪x, R (Ai (R y))⟫_ℂ
    rw [hsymm, hAisymm, hsymm]
  have hKcomp : IsCompactOperator K := hR.comp_clm (Ai ∘L R)
  obtain ⟨κ, b, ν, hν⟩ := exists_hilbertBasis_eigenvectors K hKcomp hKsymm
  have hb0 : ∀ n, b n ≠ 0 := fun n => b.orthonormal.ne_zero n
  have hν0 : ∀ n, ν n ≠ 0 := by
    intro n h0
    have h1 : R (Ai (R (b n))) = 0 := by
      have := hν n
      rw [h0, zero_smul] at this
      exact this
    have h2 : R (b n) = 0 := by rw [← hAi (R (b n)), hinj _ h1, map_zero]
    exact hb0 n (hinj _ h2)
  have hνreal : ∀ n, (starRingEnd ℂ) (ν n) = ν n := fun n =>
    hKsymm.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (hν n), hb0 n⟩)
  refine ⟨κ, b, fun n => (ν n)⁻¹.re, fun n => (ν n)⁻¹ • Ai (R (b n)), fun n => ⟨?_, fun g => ?_⟩⟩
  · rw [map_smul]
    have h1 : R (Ai (R (b n))) = ν n • b n := hν n
    rw [h1, smul_smul, inv_mul_cancel₀ (hν0 n), one_smul]
  · have h1 : (((ν n)⁻¹.re : ℝ) : ℂ) = (ν n)⁻¹ :=
      Complex.conj_eq_iff_re.1 (by rw [map_inv₀, hνreal])
    rw [h1, ← hA, map_smul, hAi, inner_smul_left, map_inv₀, hνreal, hsymm]

end MazurDual
