/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.ContinuumForm

/-!
# Phases and their gradients

Phases form a real vector space on which the gradient is linear. One-body and two-body functions
give phases, and their gradients are gradients of functions of one position.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff

namespace MazurDual

namespace Continuum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {S : Continuum ι d}

theorem exists_coe_eq_torus {κ : Type*} (r : UnitAddTorus κ) :
    ∃ y : κ → ℝ, (fun p => (y p : UnitAddCircle)) = r := by
  choose y hy using fun p => QuotientAddGroup.mk_surjective (r p)
  exact ⟨y, funext hy⟩

theorem coe_add_single_torus {κ : Type*} [DecidableEq κ] (y : κ → ℝ) (p : κ) (s : ℝ) :
    (fun q => (y q : UnitAddCircle)) + Pi.single p (s : UnitAddCircle) =
      fun q => (((y + (Pi.single p s : κ → ℝ)) q : ℝ) : UnitAddCircle) := by
  funext q
  by_cases hq : q = p
  · subst hq
    simp
  · simp [hq]

/-- A smooth periodic function is differentiable along every coordinate line. -/
theorem differentiableAt_line {κ : Type*} [Fintype κ] [DecidableEq κ] {g : UnitAddTorus κ → ℝ}
    (hg : ContDiff ℝ ∞ fun y : κ → ℝ => g fun p => (y p : UnitAddCircle)) (p : κ)
    (r : UnitAddTorus κ) :
    DifferentiableAt ℝ (fun s : ℝ => g (r + Pi.single p (s : UnitAddCircle))) 0 := by
  obtain ⟨y, rfl⟩ := exists_coe_eq_torus r
  have h : (fun s : ℝ => g ((fun q => (y q : UnitAddCircle)) + Pi.single p (s : UnitAddCircle))) =
      (fun y : κ → ℝ => g fun p => (y p : UnitAddCircle)) ∘
        fun s : ℝ => y + (Pi.single p s : κ → ℝ) := by
    funext s
    simp only [Function.comp, coe_add_single_torus]
  rw [h]
  have h1 : Differentiable ℝ fun y : κ → ℝ => g fun p => (y p : UnitAddCircle) :=
    hg.differentiable (by simp)
  have h2 : Differentiable ℝ fun s : ℝ => y + (Pi.single p s : κ → ℝ) :=
    (differentiable_const y).add (ContinuousLinearMap.single ℝ (fun _ : κ => ℝ) p).differentiable
  exact (h1.comp h2).differentiableAt

theorem IsPhase.differentiableAt_move {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (p : ι × Fin d)
    (r : Positions ι d) : DifferentiableAt ℝ (fun s : ℝ => Φ (move p s r)) 0 :=
  differentiableAt_line hΦ.smooth p r

/-! ## The vector space of phases -/

/-- The real vector space of all phases. -/
def phases (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) : Submodule ℝ (Positions ι d → ℝ) where
  carrier := {Φ | IsPhase Φ}
  zero_mem' := ⟨contDiff_const, fun _ _ => rfl⟩
  add_mem' := fun {Φ Ψ} hΦ hΨ => ⟨hΦ.smooth.add hΨ.smooth, fun σ r => by
    simp only [Pi.add_apply, hΦ.symmetric σ r, hΨ.symmetric σ r]⟩
  smul_mem' := fun c {Φ} hΦ => ⟨contDiff_const.mul hΦ.smooth, fun σ r => by
    simp only [Pi.smul_apply, hΦ.symmetric σ r]⟩

theorem mem_phases {Φ : Positions ι d → ℝ} : Φ ∈ phases ι d ↔ IsPhase Φ := Iff.rfl

theorem IsPhase.add {Φ Ψ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (hΨ : IsPhase Ψ) :
    IsPhase (Φ + Ψ) := (phases ι d).add_mem hΦ hΨ

theorem IsPhase.smul {Φ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (c : ℝ) : IsPhase (c • Φ) :=
  (phases ι d).smul_mem c hΦ

theorem gradPhase_add {Φ Ψ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (hΨ : IsPhase Ψ)
    (p : ι × Fin d) (r : Positions ι d) :
    S.gradPhase (Φ + Ψ) p r = S.gradPhase Φ p r + S.gradPhase Ψ p r := by
  simp only [gradPhase, Pi.add_apply]
  rw [deriv_fun_add (hΦ.differentiableAt_move p r) (hΨ.differentiableAt_move p r), mul_add]

theorem gradPhase_smul (c : ℝ) (Φ : Positions ι d → ℝ) (p : ι × Fin d) (r : Positions ι d) :
    S.gradPhase (c • Φ) p r = c * S.gradPhase Φ p r := by
  simp only [gradPhase, Pi.smul_apply, smul_eq_mul]
  rw [deriv_const_mul_field]
  ring

theorem multiply_add_phase {Φ Ψ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (hΨ : IsPhase Ψ)
    (u : WaveFn ι d) : multiply (Φ + Ψ) u = multiply Φ u + multiply Ψ u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_multiply (hΦ.add hΨ) u, coeFn_multiply hΦ u, coeFn_multiply hΨ u,
    Lp.coeFn_add (multiply Φ u) (multiply Ψ u)] with r h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, Pi.add_apply, h2, h3]
  push_cast
  ring

theorem multiply_comm_phase {Φ Ψ : Positions ι d → ℝ} (hΦ : IsPhase Φ) (hΨ : IsPhase Ψ)
    (u : WaveFn ι d) : multiply Φ (multiply Ψ u) = multiply Ψ (multiply Φ u) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_multiply hΦ (multiply Ψ u), coeFn_multiply hΨ (multiply Φ u),
    coeFn_multiply hΦ u, coeFn_multiply hΨ u] with r h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

/-! ## One-body functions -/

theorem position_move_self (j : ι) (a : Fin d) (s : ℝ) (r : Positions ι d) :
    position j (move (j, a) s r) = position j r + Pi.single a (s : UnitAddCircle) := by
  funext c
  by_cases hc : c = a
  · subst hc
    simp [position, move]
  · simp [position, move, hc]

theorem position_move_of_ne {j k : ι} (h : k ≠ j) (a : Fin d) (s : ℝ) (r : Positions ι d) :
    position k (move (j, a) s r) = position k r := by
  funext c
  simp [position, move, h]

theorem continuous_position (j : ι) : Continuous (position j : Positions ι d → _) := by
  unfold position
  fun_prop

theorem isPhase_oneBodyPhase {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsOneBody φ) :
    IsPhase (oneBodyPhase (ι := ι) φ) := by
  constructor
  · unfold oneBodyPhase position
    refine ContDiff.sum fun j _ => ?_
    exact ContDiff.comp (g := fun y : Fin d → ℝ => φ fun a => (y a : UnitAddCircle)) hφ
      (f := fun (y : ι × Fin d → ℝ) a => y (j, a)) (by fun_prop)
  · intro σ r
    exact Equiv.sum_comp σ fun j => φ (position j r)

theorem gradPhase_oneBodyPhase (φ : UnitAddTorus (Fin d) → ℝ) (j : ι) (a : Fin d)
    (r : Positions ι d) :
    S.gradPhase (oneBodyPhase φ) (j, a) r = S.gradOne φ a (position j r) := by
  have h : (fun s : ℝ => oneBodyPhase φ (move (j, a) s r)) = fun s : ℝ =>
      φ (position j r + Pi.single a (s : UnitAddCircle)) +
        ∑ k ∈ Finset.univ.erase j, φ (position k r) := by
    funext s
    rw [oneBodyPhase, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), position_move_self]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [position_move_of_ne (Finset.ne_of_mem_erase hk)]
  rw [gradPhase, h, deriv_add_const, gradOne]

/-- The gradient of a smooth periodic function of one position is continuous. -/
theorem continuous_gradOne (S : Continuum ι d) {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsOneBody φ)
    (a : Fin d) : Continuous (S.gradOne φ a) := by
  let S' : Continuum Unit d := ⟨S.L, S.m, S.x, 1, 0⟩
  have h := (continuous_gradPhase S' (isPhase_oneBodyPhase (ι := Unit) hφ) ((), a)).comp
    (f := fun (r : UnitAddTorus (Fin d)) (p : Unit × Fin d) => r p.2) (by fun_prop)
  convert! h using 1
  funext r
  exact (gradPhase_oneBodyPhase (S := S') φ () a fun p => r p.2).symm

/-! ## Two-body functions -/

theorem IsTwoBody.isOneBody {φ : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ}
    (hφ : IsTwoBody φ) (r' : UnitAddTorus (Fin d)) : IsOneBody fun r => φ r r' := by
  obtain ⟨y', rfl⟩ := exists_coe_eq_torus r'
  exact ContDiff.comp (g := fun y : (Fin d → ℝ) × (Fin d → ℝ) =>
    φ (fun a => (y.1 a : UnitAddCircle)) fun a => (y.2 a : UnitAddCircle)) hφ.smooth
    (f := fun y : Fin d → ℝ => (y, y')) (by fun_prop)

theorem sum_pairs_perm (σ : Equiv.Perm ι) (f : ι → ι → ℝ) :
    ∑ j, ∑ k ∈ Finset.univ.erase j, f (σ j) (σ k) = ∑ j, ∑ k ∈ Finset.univ.erase j, f j k := by
  rw [← Equiv.sum_comp σ fun j => ∑ k ∈ Finset.univ.erase j, f j k]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_bij (fun k _ => σ k) ?_ ?_ ?_ ?_
  · intro k hk
    simpa using hk
  · intro k _ l _ h
    exact σ.injective h
  · intro k hk
    exact ⟨σ.symm k, by simpa [Equiv.symm_apply_eq] using hk, by simp⟩
  · intro k _
    rfl

theorem isPhase_twoBodyPhase {φ : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ}
    (hφ : IsTwoBody φ) : IsPhase (twoBodyPhase (ι := ι) φ) := by
  constructor
  · unfold twoBodyPhase position
    refine contDiff_const.mul (ContDiff.sum fun j _ => ContDiff.sum fun k _ => ?_)
    exact ContDiff.comp (g := fun y : (Fin d → ℝ) × (Fin d → ℝ) =>
      φ (fun a => (y.1 a : UnitAddCircle)) fun a => (y.2 a : UnitAddCircle)) hφ.smooth
      (f := fun y : ι × Fin d → ℝ => (fun a => y (j, a), fun a => y (k, a))) (by fun_prop)
  · intro σ r
    exact congrArg (2⁻¹ * ·) (sum_pairs_perm σ fun j k => φ (position j r) (position k r))

theorem twoBodyPhase_move {φ : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ}
    (hφ : ∀ r r', φ r r' = φ r' r) (j : ι) (a : Fin d) (s : ℝ) (r : Positions ι d) :
    twoBodyPhase φ (move (j, a) s r) =
      ∑ k ∈ Finset.univ.erase j,
        φ (position j r + Pi.single a (s : UnitAddCircle)) (position k r) +
      2⁻¹ * ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase k).erase j,
        φ (position k r) (position l r) := by
  have h1 : ∑ k ∈ Finset.univ.erase j,
      φ (position j (move (j, a) s r)) (position k (move (j, a) s r)) =
      ∑ k ∈ Finset.univ.erase j,
        φ (position j r + Pi.single a (s : UnitAddCircle)) (position k r) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [position_move_self, position_move_of_ne (Finset.ne_of_mem_erase hk)]
  have h2 : ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k,
      φ (position k (move (j, a) s r)) (position l (move (j, a) s r)) =
      ∑ k ∈ Finset.univ.erase j,
        φ (position j r + Pi.single a (s : UnitAddCircle)) (position k r) +
      ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase k).erase j,
        φ (position k r) (position l r) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj := Finset.ne_of_mem_erase hk
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hkj.symm, Finset.mem_univ j⟩),
      position_move_self, position_move_of_ne hkj, hφ (position k r)]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [position_move_of_ne (Finset.ne_of_mem_erase hl)]
  rw [twoBodyPhase, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), h1, h2]
  ring

theorem gradPhase_twoBodyPhase {φ : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ}
    (hφ : IsTwoBody φ) (j : ι) (a : Fin d) (r : Positions ι d) :
    S.gradPhase (twoBodyPhase φ) (j, a) r =
      ∑ k ∈ Finset.univ.erase j, S.gradOne (fun r' => φ r' (position k r)) a (position j r) := by
  simp only [gradPhase, twoBodyPhase_move hφ.symmetric, deriv_add_const]
  rw [deriv_fun_sum fun k _ => differentiableAt_line (g := fun r' => φ r' (position k r))
      (hφ.isOneBody (position k r)) a _,
    Finset.mul_sum]
  rfl

/-- The gradient of a two-body function is continuous in both positions. -/
theorem continuous_gradOne_pair (S : Continuum ι d)
    {φ : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ} (hφ : IsTwoBody φ) (a : Fin d) :
    Continuous fun q : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      S.gradOne (fun r => φ r q.2) a q.1 := by
  let S' : Continuum (Fin 2) d := ⟨S.L, S.m, S.x, 1, 0⟩
  have h := (continuous_gradPhase S' (isPhase_twoBodyPhase (ι := Fin 2) hφ) (0, a)).comp
    (f := fun (q : UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) (p : Fin 2 × Fin d) =>
      if p.1 = 0 then q.1 p.2 else q.2 p.2)
    (continuous_pi fun p => by split_ifs <;> fun_prop)
  convert! h using 1
  funext q
  have he : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  rw [Function.comp_apply, gradPhase_twoBodyPhase (S := S') hφ, he, Finset.sum_singleton]
  rfl

end Continuum

end MazurDual
