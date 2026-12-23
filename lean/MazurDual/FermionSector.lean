/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.FermionRotation

/-!
# The leading term of the Mott cancellation for fermions is bounded below

At half filling and small `t / U`, the hops in the direction `x` do not annihilate the part of a
ground state without excitations. If they did, a rotation of the spins on every other layer would
lower the energy.
-/

@[expose] public section

open Matrix

namespace MazurDual

variable {Λ : Type*} [Fintype Λ] [LinearOrder Λ] {d N : ℕ}

section Extension

/-- A state with `N` fermions as a state on all occupations. -/
noncomputable def ofSector (φ : Sector Λ N → ℂ) : Config (Λ ×ₗ Fin 2) → ℂ := fun s =>
  if h : ∑ i, siteNumber s i = N then φ ⟨s, h⟩ else 0

omit [LinearOrder Λ] in
theorem ofSector_val (φ : Sector Λ N → ℂ) (s : Sector Λ N) : ofSector φ s.1 = φ s := by
  unfold ofSector
  simp [s.2]

omit [LinearOrder Λ] in
theorem ofSector_eq_zero (φ : Sector Λ N → ℂ) {s : Config (Λ ×ₗ Fin 2)}
    (h : ∑ i, siteNumber s i ≠ N) : ofSector φ s = 0 := by
  unfold ofSector
  simp [h]

theorem sum_sector {M : Type*} [AddCommMonoid M] (g : Config (Λ ×ₗ Fin 2) → M)
    (hg : ∀ s, ∑ i, siteNumber s i ≠ N → g s = 0) : ∑ s : Sector Λ N, g s.1 = ∑ s, g s := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun s => ∑ i, siteNumber s i = N) g]
  have h : ∑ s : {s : Config (Λ ×ₗ Fin 2) // ¬ ∑ i, siteNumber s i = N}, g s.1 = 0 :=
    Finset.sum_eq_zero fun s _ => hg s.1 s.2
  rw [h, add_zero]

theorem restrict_mulVec (A : Op (Λ ×ₗ Fin 2)) (φ : Sector Λ N → ℂ) (s : Sector Λ N) :
    (restrict (fun s => ∑ i, siteNumber s i = N) A *ᵥ φ) s = (A *ᵥ ofSector φ) s.1 := by
  have h := sum_sector (N := N) (fun s' => A s.1 s' * ofSector φ s') fun s' hs' => by
    rw [ofSector_eq_zero φ hs', mul_zero]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [ofSector_val]
  rfl

theorem vecNorm_ofSector (φ : Sector Λ N → ℂ) : vecNorm (ofSector φ) ^ 2 = vecNorm φ ^ 2 := by
  have h := sum_sector (N := N) (fun s => ‖ofSector φ s‖ ^ 2) fun s hs => by
    rw [ofSector_eq_zero φ hs]
    simp
  rw [vecNorm_sq, vecNorm_sq]
  refine h.symm.trans ?_
  exact Finset.sum_congr rfl fun s _ => by rw [ofSector_val]

/-- For an operator that conserves the number of fermions, the restriction to `N` fermions does not
change norms. -/
theorem vecNorm_restrict {A : Op (Λ ×ₗ Fin 2)}
    (hA : ∀ s s', A s s' ≠ 0 → ∑ i, siteNumber s i = ∑ i, siteNumber s' i) (φ : Sector Λ N → ℂ) :
    vecNorm (restrict (fun s => ∑ i, siteNumber s i = N) A *ᵥ φ) ^ 2 =
      vecNorm (A *ᵥ ofSector φ) ^ 2 := by
  have h3 := sum_sector (N := N) (fun s => ‖(A *ᵥ ofSector φ) s‖ ^ 2) fun s hs => by
    have h : (A *ᵥ ofSector φ) s = 0 := by
      refine Finset.sum_eq_zero fun s' _ => ?_
      by_cases h1 : A s s' = 0
      · simp only [h1, zero_mul]
      · have h2 := hA s s' h1
        simp only [ofSector_eq_zero φ (h2 ▸ hs), mul_zero]
    rw [h]
    simp
  rw [vecNorm_sq, vecNorm_sq]
  refine Eq.trans ?_ h3
  exact Finset.sum_congr rfl fun s _ => by rw [restrict_mulVec]

omit [LinearOrder Λ] in
theorem ofSector_restrict {χ : Config (Λ ×ₗ Fin 2) → ℂ}
    (hχ : ∀ s, χ s ≠ 0 → ∑ i, siteNumber s i = N) :
    ofSector (fun s : Sector Λ N => χ s.1) = χ := by
  funext s
  by_cases h : ∑ i, siteNumber s i = N
  · exact ofSector_val (fun s : Sector Λ N => χ s.1) ⟨s, h⟩
  · rw [ofSector_eq_zero _ h]
    by_contra h1
    exact h (hχ s (Ne.symm h1))

end Extension

section Hops

/-- All hops of the lattice in both directions. -/
noncomputable def allHops (B : Fin d → Finset (Λ × Λ)) (x : Fin d) : Op (Λ ×ₗ Fin 2) :=
  bondHop (B x) + transverseHop B x

theorem bondHop_eq (S : Finset (Λ × Λ)) : bondHop S = ∑ b ∈ S, hop b + (∑ b ∈ S, hop b)ᴴ := by
  unfold bondHop
  rw [Finset.sum_add_distrib, conjTranspose_sum]
  simp only [hop_conjTranspose]

theorem bondHop_isHermitian (S : Finset (Λ × Λ)) : (bondHop S).IsHermitian := by
  rw [bondHop_eq]
  exact isHermitian_add_transpose_self _

theorem allHops_isHermitian (B : Fin d → Finset (Λ × Λ)) (x : Fin d) :
    (allHops B x).IsHermitian := by
  unfold allHops transverseHop
  refine (bondHop_isHermitian _).add ?_
  unfold IsHermitian
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun a _ => bondHop_isHermitian (B a)

theorem allHops_eq (B : Fin d → Finset (Λ × Λ)) (x : Fin d) :
    allHops B x = ∑ a, bondHop (B a) := by
  unfold allHops transverseHop
  exact Finset.add_sum_erase Finset.univ (fun a => bondHop (B a)) (Finset.mem_univ x)

theorem exists_of_bondHop {S : Finset (Λ × Λ)} {s s' : Config (Λ ×ₗ Fin 2)}
    (h : bondHop S s s' ≠ 0) : ∃ b ∈ S, hop b s s' ≠ 0 ∨ hop b.swap s s' ≠ 0 := by
  unfold bondHop at h
  rw [Matrix.sum_apply] at h
  obtain ⟨b, hb, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨b, hb, ?_⟩
  by_contra h3
  push Not at h3
  exact h2 (by rw [Matrix.add_apply, h3.1, h3.2, add_zero])

/-- Every hop moves one fermion from one site to another. -/
theorem exists_of_allHops {B : Fin d → Finset (Λ × Λ)} {x : Fin d} {color : Λ → ZMod 2}
    (hB : IsBondSystem B x color) {s s' : Config (Λ ×ₗ Fin 2)} (h : allHops B x s s' ≠ 0) :
    ∃ b : Λ × Λ, b.1 ≠ b.2 ∧ hop b s s' ≠ 0 := by
  rw [allHops_eq, Matrix.sum_apply] at h
  obtain ⟨a, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b, hb, h2 | h2⟩ := exists_of_bondHop h1
  · exact ⟨b, hB.ne hb, h2⟩
  · exact ⟨b.swap, (hB.ne hb).symm, h2⟩

/-- A hop conserves the number of fermions. -/
theorem sum_siteNumber_of_hop {b : Λ × Λ} {s s' : Config (Λ ×ₗ Fin 2)} (h : hop b s s' ≠ 0) :
    ∑ i, siteNumber s i = ∑ i, siteNumber s' i := by
  obtain ⟨m, h1, h2⟩ := exists_of_hop h
  rw [h1, h2]
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
    ite_true]

theorem sum_siteNumber_of_bondHop {S : Finset (Λ × Λ)} {s s' : Config (Λ ×ₗ Fin 2)}
    (h : bondHop S s s' ≠ 0) : ∑ i, siteNumber s i = ∑ i, siteNumber s' i := by
  obtain ⟨b, _, h1 | h1⟩ := exists_of_bondHop h <;> exact sum_siteNumber_of_hop h1

theorem restrict_bondHop (S : Finset (Λ × Λ)) :
    restrict (fun s => ∑ i, siteNumber s i = N) (bondHop S) =
      fermionHop N S + (fermionHop N S)ᴴ := by
  rw [bondHop_eq]
  rfl

/-- The Hamiltonian without twist. -/
theorem hopHam_fermions_zero (B : Fin d → Finset (Λ × Λ)) (x : Fin d) (t : ℝ)
    (W : Sector Λ N → ℝ) : hopHam (fun a => fermionHop N (B a)) x t W 0 =
      -(t : ℂ) • restrict (fun s => ∑ i, siteNumber s i = N) (allHops B x) +
        diagonal fun s => (W s : ℂ) := by
  have h : restrict (fun s => ∑ i, siteNumber s i = N) (allHops B x) =
      ∑ a, (fermionHop N (B a) + (fermionHop N (B a))ᴴ) := by
    simp only [← restrict_bondHop, allHops_eq]
    ext s s'
    unfold restrict
    simp only [submatrix_apply, Matrix.sum_apply]
  unfold hopHam
  rw [h, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

end Hops

section Doublons

omit [Fintype Λ] [LinearOrder Λ] in
theorem doublon_nonneg (s : Config (Λ ×ₗ Fin 2)) (i : Λ) : 0 ≤ doublon s i := by
  unfold doublon
  split_ifs <;> norm_num

omit [LinearOrder Λ] in
theorem sum_doublon_eq_zero_or (s : Config (Λ ×ₗ Fin 2)) :
    ∑ i, doublon s i = 0 ∨ 1 ≤ ∑ i, doublon s i := by
  by_cases h : ∃ i, siteNumber s i = 2
  · obtain ⟨i, hi⟩ := h
    right
    have h1 : doublon s i = 1 := ite_eq_left hi
    rw [← h1]
    exact Finset.single_le_sum (fun j _ => doublon_nonneg s j) (Finset.mem_univ i)
  · push Not at h
    left
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (h i)

omit [LinearOrder Λ] in
/-- At half filling the number of excitations is the number of doubly occupied sites. -/
theorem excitations_siteNumber {s : Config (Λ ×ₗ Fin 2)}
    (hs : ∑ i, siteNumber s i = Fintype.card Λ) :
    excitations 1 (siteNumber s) = ∑ i, doublon s i := by
  have h : ∀ i, ((siteNumber s i : ℝ) - (1 : ℕ)) ^ 2 =
      2 * doublon s i - ((siteNumber s i : ℝ) - 1) := fun i => by
    have h1 := siteNumber_le_two s i
    unfold doublon
    interval_cases siteNumber s i <;> norm_num
  have h2 : ∑ i, (siteNumber s i : ℝ) = Fintype.card Λ := by exact_mod_cast hs
  unfold excitations
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, h2, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, sub_self, sub_zero]
  ring

omit [LinearOrder Λ] in
/-- At half filling, an occupation without doubly occupied sites has one fermion at every site. -/
theorem siteNumber_eq_one {s : Config (Λ ×ₗ Fin 2)}
    (hs : ∑ i, siteNumber s i = Fintype.card Λ) (h : ∑ i, doublon s i = 0) : siteNumber s = 1 := by
  rw [← excitations_siteNumber hs] at h
  unfold excitations at h
  have h1 : ∑ i, ((siteNumber s i : ℝ) - (1 : ℕ)) ^ 2 = 0 :=
    (div_eq_zero_iff.1 h).resolve_right two_ne_zero
  funext i
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h1 i (Finset.mem_univ i)
  have h3 := pow_eq_zero_iff two_ne_zero |>.1 h2
  exact_mod_cast sub_eq_zero.1 h3

omit [LinearOrder Λ] in
theorem sum_doublon_of_eq_one {s : Config (Λ ×ₗ Fin 2)} (h : siteNumber s = 1) :
    ∑ i, doublon s i = 0 := by
  refine Finset.sum_eq_zero fun i _ => ite_eq_right ?_
  simp [h]

/-- A hop from an occupation with one fermion at every site creates one doubly occupied site. -/
theorem sum_doublon_of_hop {b : Λ × Λ} (hb : b.1 ≠ b.2) {s s' : Config (Λ ×ₗ Fin 2)}
    (h : hop b s s' ≠ 0) (h' : siteNumber s' = 1) : ∑ i, doublon s i = 1 := by
  obtain ⟨m, h1, h2⟩ := exists_of_hop h
  rw [h'] at h2
  have h3 : ∀ i, doublon s i = if i = b.2 then 1 else 0 := fun i => by
    have h4 := congrFun h2 i
    unfold doublon
    rw [h1]
    simp only [Pi.add_apply, Pi.one_apply, Pi.single_apply] at h4 ⊢
    by_cases h5 : i = b.2
    · subst h5
      simp only [hb.symm, ite_false, ite_true] at h4 ⊢
      have h6 : m b.2 = 1 := by omega
      rw [h6]
      norm_num
    · simp only [h5, ite_false, add_zero] at h4 ⊢
      refine ite_eq_right ?_
      split_ifs at h4 <;> omega
  simp only [h3, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- One fermion with spin up at every site. -/
def spinUp : Config (Λ ×ₗ Fin 2) := fun p => if (ofLex p).2 = 0 then 1 else 0

omit [Fintype Λ] [LinearOrder Λ] in
theorem siteNumber_spinUp : siteNumber (spinUp : Config (Λ ×ₗ Fin 2)) = 1 := by
  funext i
  simp [siteNumber, spinUp]

omit [LinearOrder Λ] in
theorem sum_siteNumber_of_eq_one {s : Config (Λ ×ₗ Fin 2)} (h : siteNumber s = 1) :
    ∑ i, siteNumber s i = Fintype.card Λ := by
  rw [h]
  simp

end Doublons

/-- **The lower bound for fermions.** Let the lattice be a stack of layers of two alternating kinds,
such that the bonds in the direction `x` join layers of different kind and all others stay inside a
layer. For small `t / U`, the squared norm of the hops in the direction `x`, applied to the part of
a ground state without excitations, is at least `1 / 4`. -/
theorem fermion_lower_bound {B : Fin d → Finset (Λ × Λ)} {x : Fin d} {color : Λ → ZMod 2}
    (hB : IsBondSystem B x color) {layer : Λ → Bool} (hx : ∀ b ∈ B x, layer b.1 ≠ layer b.2)
    (hy : ∀ a, a ≠ x → ∀ b ∈ B a, layer b.1 = layer b.2) (hne : (B x).Nonempty) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ t U E : ℝ, 0 < t → 0 < U → t ≤ r * U →
      ∀ ψ : Sector Λ (Fintype.card Λ) → ℂ, ∑ s, ‖ψ s‖ ^ 2 = 1 →
      hopHam (fun a => fermionHop (Fintype.card Λ) (B a)) x t
        (fun s => U * ∑ i, doublon s.1 i) 0 *ᵥ ψ = (E : ℂ) • ψ →
      (∀ φ : Sector Λ (Fintype.card Λ) → ℂ, E * ∑ s, ‖φ s‖ ^ 2 ≤
        (star φ ⬝ᵥ hopHam (fun a => fermionHop (Fintype.card Λ) (B a)) x t
          (fun s => U * ∑ i, doublon s.1 i) 0 *ᵥ φ).re) →
      c ≤ ∑ s, ‖((fermionHop (Fintype.card Λ) (B x) + (fermionHop (Fintype.card Λ) (B x))ᴴ) *ᵥ
        fun s' => if excitations 1 (siteNumber s'.1) = 0 then ψ s' else 0) s‖ ^ 2 := by
  have hX : (restrict (fun s => ∑ i, siteNumber s i = Fintype.card Λ)
      (allHops B x)).IsHermitian := (allHops_isHermitian B x).submatrix _
  have hcons : ∀ s s', allHops B x s s' ≠ 0 → ∑ i, siteNumber s i = ∑ i, siteNumber s' i :=
    fun s s' h => by
      obtain ⟨b, _, h1⟩ := exists_of_allHops hB h
      exact sum_siteNumber_of_hop h1
  have hX1 : ∀ s s' : Sector Λ (Fintype.card Λ), ∑ i, doublon s'.1 i = 0 →
      restrict (fun s => ∑ i, siteNumber s i = Fintype.card Λ) (allHops B x) s s' ≠ 0 →
      ∑ i, doublon s.1 i = 1 := fun s s' h h1 => by
    obtain ⟨b, hb, h2⟩ := exists_of_allHops hB h1
    exact sum_doublon_of_hop hb h2 (siteNumber_eq_one s'.2 h)
  obtain ⟨C, hC, hmax⟩ := ground_part_maximizes hX (fun s => sum_doublon_eq_zero_or s.1)
    ⟨⟨spinUp, sum_siteNumber_of_eq_one siteNumber_spinUp⟩,
      sum_doublon_of_eq_one siteNumber_spinUp⟩ hX1
  refine ⟨1 / 4, 1 / (4 * C), by norm_num, by positivity, ?_⟩
  intro t U E ht hU htU ψ hψ hE hmin
  have hCt : C * t ≤ U / 4 := by
    calc C * t ≤ C * (1 / (4 * C) * U) := mul_le_mul_of_nonneg_left htU hC.le
      _ = U / 4 := by field_simp
  have hCε : C * (t / U) ≤ 1 / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ hU]
    linarith
  simp only [hopHam_fermions_zero] at hE hmin
  obtain ⟨hhalf, hbound⟩ := hmax t U E ht hU (by linarith) ψ hψ hE hmin
  obtain ⟨ψ₀, h₀⟩ : ∃ ψ₀ : Sector Λ (Fintype.card Λ) → ℂ,
    ψ₀ = fun s => if ∑ i, doublon s.1 i = 0 then ψ s else 0 := ⟨_, rfl⟩
  have h₀' : (fun s' : Sector Λ (Fintype.card Λ) =>
      if excitations 1 (siteNumber s'.1) = 0 then ψ s' else 0) = ψ₀ := by
    rw [h₀]
    funext s
    rw [excitations_siteNumber s.2]
  have hn : vecNorm ψ₀ ^ 2 ≤ 1 := by
    rw [vecNorm_sq, ← hψ, h₀]
    refine Finset.sum_le_sum fun s _ => ?_
    dsimp only
    split_ifs
    · exact le_rfl
    · simp
  have hhalf' : 1 / 2 ≤ vecNorm ψ₀ ^ 2 := by
    rw [vecNorm_sq, h₀]
    exact hhalf
  have hu : IsUniform (ofSector ψ₀) := fun s hs => by
    by_cases h1 : ∑ i, siteNumber s i = Fintype.card Λ
    · refine siteNumber_eq_one h1 ?_
      by_contra h2
      refine hs ((ofSector_val ψ₀ ⟨s, h1⟩).trans ?_)
      rw [h₀]
      exact ite_eq_right h2
    · exact absurd (ofSector_eq_zero ψ₀ h1) hs
  obtain ⟨η, hη, hηn, hηs⟩ := exists_rotations hB hx hy hu
  have h2 : ∀ a, vecNorm (allHops B x *ᵥ η a) ^ 2 ≤
      vecNorm (allHops B x *ᵥ ofSector ψ₀) ^ 2 + 1 / 4 := fun a => by
    have h3 : ofSector (fun s : Sector Λ (Fintype.card Λ) => η a s.1) = η a :=
      ofSector_restrict fun s hs => sum_siteNumber_of_eq_one (hη a s hs)
    have h4 := hbound (fun s => η a s.1) (fun s hs => by
        by_contra h5
        exact hs (sum_doublon_of_eq_one (hη a s.1 h5))) (by
        rw [← vecNorm_sq, ← vecNorm_ofSector, h3, hηn, vecNorm_ofSector]
        exact hn)
    rw [← h₀, ← vecNorm_sq, ← vecNorm_sq, vecNorm_restrict hcons, vecNorm_restrict hcons, h3] at h4
    linarith
  have h5 := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin 4))) => h2 a
  have h6 : (1 : ℝ) ≤ (B x).card := by exact_mod_cast hne.card_pos
  have h7 : 1 / 2 ≤ ((B x).card : ℝ) * vecNorm (ofSector ψ₀) ^ 2 := by
    rw [vecNorm_ofSector]
    nlinarith
  have h8 := vecNorm_hops hB hu
  unfold allHops at h5
  rw [hηs, h8, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  rw [h₀', ← restrict_bondHop, ← vecNorm_sq,
    vecNorm_restrict fun s s' h => sum_siteNumber_of_bondHop h]
  push_cast at h5
  linarith

end MazurDual
