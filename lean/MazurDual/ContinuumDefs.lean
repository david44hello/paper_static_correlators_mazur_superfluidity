/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Defs

/-!
# Further definitions for particles in the continuum: two-body phases and densities
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff

namespace MazurDual

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Moving one coordinate keeps the measure. -/
theorem measurePreserving_move (p : ι × Fin d) (s : ℝ) :
    MeasurePreserving (move p s : Positions ι d → Positions ι d) :=
  measurePreserving_add_right volume _

namespace Continuum

variable (S : Continuum ι d)

/-- The two-body density, a sum over all ordered pairs of different particles. -/
def pairDensity {κ : Type} (e : S.FormEigenBasis 0 κ) (p : κ → ℝ) :
    Measure (UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) :=
  ∑ j, ∑ k ∈ Finset.univ.erase j, (S.positionLaw e p).map fun r => (position j r, position k r)

/-- The three-body density, a sum over all ordered triples of different particles. -/
def tripleDensity {κ : Type} (e : S.FormEigenBasis 0 κ) (p : κ → ℝ) :
    Measure (UnitAddTorus (Fin d) × UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) :=
  ∑ j, ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
    (S.positionLaw e p).map fun r => (position j r, position k r, position l r)

/-- A smooth periodic function of two positions, symmetric under their exchange. -/
structure IsTwoBody (φ : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ fun y : (Fin d → ℝ) × (Fin d → ℝ) =>
    φ (fun a => (y.1 a : UnitAddCircle)) fun a => (y.2 a : UnitAddCircle)
  symmetric : ∀ r r', φ r r' = φ r' r

/-- The phase `½ ∑ φ(r_j, r_k)` over all ordered pairs of different particles. -/
def twoBodyPhase (φ : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ) (r : Positions ι d) : ℝ :=
  2⁻¹ * ∑ j, ∑ k ∈ Finset.univ.erase j, φ (position j r) (position k r)

/-- The probabilities of a mixture. -/
structure IsMixture {κ : Type} (p : κ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ p n
  hasSum : HasSum p 1

end Continuum

end

end MazurDual
