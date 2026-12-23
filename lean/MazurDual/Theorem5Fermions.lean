/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.HopModel
public import MazurDual.FermionCeiling
public import MazurDual.FermionSector

/-!
# Theorem 5, item 2, for fermions with spin 1/2, and the no-doublon bound of Proposition 1
-/

@[expose] public section

open Matrix

namespace MazurDual

variable {Λ : Type*} [Fintype Λ] [LinearOrder Λ] {d : ℕ}

/-- **Proposition 1, item 1, the no-doublon kinetic ceiling.** Let the lattice be periodic with at
least two sites in the direction `x`, let `t ≥ 0`, and let `Ψ` be a normalized state without doubly
occupied sites. If the mean number of holes is `δ V`, then the kinetic term `V⁻¹ ⟨K⟩` is at most
`2 δ t`. -/
theorem proposition_1_no_doublon {L : Fin d → ℕ} [∀ a, NeZero (L a)] {x : Fin d} (hx : 2 ≤ L x)
    (φ : Λ ≃ Torus L) {t : ℝ} (ht : 0 ≤ t) (W : Config (Λ ×ₗ Fin 2) → ℝ)
    {Ψ : Config (Λ ×ₗ Fin 2) → ℂ} (hΨ : ∑ s, ‖Ψ s‖ ^ 2 = 1)
    (hdoublon : ∀ s i, siteNumber s i = 2 → Ψ s = 0) {δ : ℝ}
    (hδ : ∑ s, ‖Ψ s‖ ^ 2 * ∑ i, holon s i = δ * Fintype.card Λ) :
    (Fintype.card Λ : ℝ)⁻¹ * (star Ψ ⬝ᵥ diamagnetic
      (hopHam (fun a => ∑ b ∈ periodicBonds φ a, hop b) x t W) *ᵥ Ψ).re ≤ 2 * δ * t := by
  have h1 := two_re_hops_le hx φ hdoublon
  rw [hδ] at h1
  have hV : (0 : ℝ) < Fintype.card Λ := by
    have : Nonempty Λ := ⟨φ.symm 0⟩
    exact_mod_cast Fintype.card_pos
  rw [hopHam_second_deriv, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
    re_add_conjTranspose]
  calc _ ≤ (Fintype.card Λ : ℝ)⁻¹ * (t * (2 * (δ * Fintype.card Λ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 ht) (inv_nonneg.2 hV.le)
    _ = 2 * δ * t := by field_simp

/-- The Mott cancellation for fermions at half filling on a lattice with two alternating kinds of
layers in the direction `x`. -/
theorem mottCancels_fermions [Nonempty Λ] {B : Fin d → Finset (Λ × Λ)} {x : Fin d}
    {color : Λ → ZMod 2} (hB : IsBondSystem B x color) {layer : Λ → Bool}
    (hx : ∀ b ∈ B x, layer b.1 ≠ layer b.2)
    (hy : ∀ a, a ≠ x → ∀ b ∈ B a, layer b.1 = layer b.2) (hne : (B x).Nonempty) :
    MottCancels (Fintype.card Λ : ℝ) (fermiHubbard (Fintype.card Λ) B x)
      (fermionDipole (Fintype.card Λ) (B x)) fun s => ∑ i, doublon s.1 i := by
  have hD : (fun s : Sector Λ (Fintype.card Λ) => ∑ i, doublon s.1 i) =
      fun s => excitations 1 (siteNumber s.1) :=
    funext fun s => (excitations_siteNumber s.2).symm
  have h := mottCancels_of_occupation hB (n₀ := 1)
    (fun s : Sector Λ (Fintype.card Λ) => siteNumber s.1) (fun s => by rw [one_mul]; exact s.2)
    ⟨⟨spinUp, sum_siteNumber_of_eq_one siteNumber_spinUp⟩, congrFun siteNumber_spinUp⟩
    (T := fun a => fermionHop (Fintype.card Λ) (B a))
    (fun a s s' h => by
      have h1 : (∑ b ∈ B a, hop b) s.1 s'.1 ≠ 0 := h
      rw [Matrix.sum_apply] at h1
      obtain ⟨b, hb, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      exact ⟨b, hb, exists_of_hop h2⟩)
    (W := fun U s => U * ∑ i, doublon s.1 i)
    (fun U => ⟨0, fun s => by rw [excitations_siteNumber s.2, add_zero]⟩)
    (o := fun s => dipole (holon s.1) (doublon s.1) (B x))
    (fun s => by
      unfold holon doublon
      simp only [Nat.add_eq_right, Nat.reduceAdd])
    (V := Fintype.card Λ) (by exact_mod_cast Fintype.card_pos)
    (fermion_lower_bound hB hx hy hne)
  rw [hD]
  exact h

/-- **Theorem 5, item 2, for fermions** at half filling on a periodic hypercubic lattice with an
even number of sites in every direction and at least three in the direction `x`. -/
theorem theorem_5_fermions_periodic {L : Fin d → ℕ} [∀ a, NeZero (L a)] (hL : ∀ a, Even (L a))
    {x : Fin d} (hx : 3 ≤ L x) (φ : Λ ≃ Torus L) :
    MottCancels (Fintype.card Λ : ℝ) (fermiHubbard (Fintype.card Λ) (periodicBonds φ) x)
      (fermionDipole (Fintype.card Λ) (periodicBonds φ x)) fun s => ∑ i, doublon s.1 i := by
  obtain ⟨color, hB⟩ := isBondSystem_periodic hL hx φ
  have : Nonempty Λ := ⟨φ.symm 0⟩
  let parity : ZMod (L x) →+* ZMod 2 := ZMod.castHom (hL x).two_dvd (ZMod 2)
  refine mottCancels_fermions hB (layer := fun i => decide (parity (φ i x) = 0)) ?_ ?_ ?_
  · intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hb
    dsimp only
    rw [Equiv.apply_symm_apply, Pi.add_apply, Pi.single_eq_same, map_add parity, map_one parity]
    generalize parity (φ i x) = z
    revert z
    decide
  · intro a ha b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hb
    dsimp only
    rw [Equiv.apply_symm_apply, Pi.add_apply, Pi.single_eq_of_ne ha.symm, add_zero]
  · exact Finset.univ_nonempty.image _

/-- **Theorem 5, item 2, for fermions** at half filling on a hypercubic box with open boundary
conditions and at least two sites in the direction `x`. -/
theorem theorem_5_fermions_open {L : Fin d → ℕ} (hL : ∀ a, 1 ≤ L a) {x : Fin d} (hx : 2 ≤ L x)
    (φ : Λ ≃ ∀ a, Fin (L a)) :
    MottCancels (Fintype.card Λ : ℝ) (fermiHubbard (Fintype.card Λ) (openBonds φ) x)
      (fermionDipole (Fintype.card Λ) (openBonds φ x)) fun s => ∑ i, doublon s.1 i := by
  obtain ⟨color, hB⟩ := isBondSystem_open x φ
  obtain ⟨p, hp⟩ : ∃ p : ∀ a, Fin (L a), ∀ a, (p a : ℕ) = 0 := ⟨fun a => ⟨0, hL a⟩, fun _ => rfl⟩
  have : Nonempty Λ := ⟨φ.symm p⟩
  refine mottCancels_fermions hB (layer := fun i => decide ((φ i x : ℕ) % 2 = 0)) ?_ ?_ ?_
  · intro b hb h
    have h1 := (Finset.mem_filter.1 hb).2.1
    have h2 := decide_eq_decide.1 h
    omega
  · intro a ha b hb
    rw [(Finset.mem_filter.1 hb).2.2 x ha.symm]
  · refine ⟨(φ.symm p, φ.symm (Function.update p x ⟨1, hx⟩)), ?_⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun c hc => ?_⟩
    · simp [hp]
    · simp [hc]

end MazurDual
