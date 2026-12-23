/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Defs

/-!
# The block of a matrix on a set of basis states
-/

@[expose] public section

namespace MazurDual

variable {n : Type*}

/-- The block of a matrix that belongs to the basis states with the property `P`. -/
def restrict (P : n → Prop) (A : Matrix n n ℂ) : Matrix {s // P s} {s // P s} ℂ :=
  A.submatrix Subtype.val Subtype.val

end MazurDual
