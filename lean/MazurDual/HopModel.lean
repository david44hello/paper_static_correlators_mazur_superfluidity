/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.LatticeDefs
public import MazurDual.GroundVector
public import MazurDual.HopTwist
public import MazurDual.Proposition1

/-!
# From occupation numbers to the Mott cancellation

The strong-coupling expansion needs only what a hop does to the numbers of particles at the sites.
So fermions and bosons are treated together.
-/

@[expose] public section

open Matrix

namespace MazurDual

/-- The directed bonds of a bipartite lattice: every bond changes the colour, no bond in the
direction `x` is also a reversed one, and no bond of another direction joins the ends of a bond in
the direction `x`. -/
structure IsBondSystem {Λ : Type*} {d : ℕ} (B : Fin d → Finset (Λ × Λ)) (x : Fin d)
    (color : Λ → ZMod 2) : Prop where
  color : ∀ a, ∀ b ∈ B a, color b.2 = color b.1 + 1
  oriented : ∀ b ∈ B x, (b.2, b.1) ∉ B x
  distinct : ∀ a, a ≠ x → ∀ b ∈ B a, b ∉ B x ∧ (b.2, b.1) ∉ B x

section Bonds

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {d : ℕ}

private theorem natCast_ne_zero_of_lt {k L : ℕ} (hk : 0 < k) (hL : k < L) : (k : ZMod L) ≠ 0 :=
  fun h => absurd (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k L).1 h)) (not_le.2 hL)

theorem mem_periodicBonds {L : Fin d → ℕ} [∀ a, NeZero (L a)] {φ : Λ ≃ Torus L} {a : Fin d}
    {b : Λ × Λ} : b ∈ periodicBonds φ a ↔ φ b.2 = φ b.1 + Pi.single a 1 := by
  simp only [periodicBonds, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    simp
  · intro h
    exact ⟨b.1, Prod.ext rfl (by rw [← h, Equiv.symm_apply_apply])⟩

omit [DecidableEq Λ] in
theorem mem_openBonds {L : Fin d → ℕ} {φ : Λ ≃ ∀ a, Fin (L a)} {a : Fin d} {b : Λ × Λ} :
    b ∈ openBonds φ a ↔
      (φ b.2 a : ℕ) = φ b.1 a + 1 ∧ ∀ c, c ≠ a → φ b.2 c = φ b.1 c := by
  simp [openBonds]

theorem isBondSystem_periodic {L : Fin d → ℕ} [∀ a, NeZero (L a)] (hL : ∀ a, Even (L a))
    {x : Fin d} (hx : 3 ≤ L x) (φ : Λ ≃ Torus L) :
    ∃ color, IsBondSystem (periodicBonds φ) x color := by
  have h1 : (1 : ZMod (L x)) ≠ 0 := by
    have h := natCast_ne_zero_of_lt (k := 1) one_pos (by omega : 1 < L x)
    rwa [Nat.cast_one] at h
  have h2 : (2 : ZMod (L x)) ≠ 0 := natCast_ne_zero_of_lt (k := 2) two_pos (by omega : 2 < L x)
  refine ⟨fun i => ∑ a, ZMod.castHom (hL a).two_dvd (ZMod 2) (φ i a), ?_, ?_, ?_⟩
  · intro a b hb
    have hs : ∑ c, ZMod.castHom (hL c).two_dvd (ZMod 2)
        ((Pi.single a 1 : ∀ c, ZMod (L c)) c) = 1 := by
      rw [Finset.sum_eq_single a (fun c _ hc => by rw [Pi.single_eq_of_ne hc, map_zero])
        (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same, map_one]
    simp only [mem_periodicBonds.1 hb, Pi.add_apply, map_add, Finset.sum_add_distrib, hs]
  · intro b hb hb'
    have h := congrFun (mem_periodicBonds.1 hb) x
    have h' := congrFun (mem_periodicBonds.1 hb') x
    simp only [Pi.add_apply, Pi.single_eq_same] at h h'
    exact h2 (by linear_combination -h - h')
  · intro a ha b hb
    have h := congrFun (mem_periodicBonds.1 hb) x
    rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm ha), add_zero] at h
    refine ⟨fun hb' => ?_, fun hb' => ?_⟩
    · have h' := congrFun (mem_periodicBonds.1 hb') x
      simp only [Pi.add_apply, Pi.single_eq_same] at h'
      exact h1 (by linear_combination h - h')
    · have h' := congrFun (mem_periodicBonds.1 hb') x
      simp only [Pi.add_apply, Pi.single_eq_same] at h'
      exact h1 (by linear_combination -h - h')

omit [DecidableEq Λ] in
theorem isBondSystem_open {L : Fin d → ℕ} (x : Fin d) (φ : Λ ≃ ∀ a, Fin (L a)) :
    ∃ color, IsBondSystem (openBonds φ) x color := by
  refine ⟨fun i => ∑ a, ((φ i a : ℕ) : ZMod 2), ?_, ?_, ?_⟩
  · intro a b hb
    obtain ⟨h, h'⟩ := mem_openBonds.1 hb
    simp only [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    rw [h, Finset.sum_congr rfl fun c hc => by rw [h' c (Finset.ne_of_mem_erase hc)]]
    push_cast
    ring
  · intro b hb hb'
    have h := (mem_openBonds.1 hb).1
    have h' := (mem_openBonds.1 hb').1
    simp only at h'
    omega
  · intro a ha b hb
    have h : (φ b.2 x : ℕ) = φ b.1 x := by rw [(mem_openBonds.1 hb).2 x (Ne.symm ha)]
    refine ⟨fun hb' => ?_, fun hb' => ?_⟩
    · have h' := (mem_openBonds.1 hb').1
      omega
    · have h' := (mem_openBonds.1 hb').1
      simp only at h'
      omega

end Bonds

section Model

variable {n : Type*} [Fintype n] [DecidableEq n] {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {d : ℕ}

/-- The number of excitations above the uniform filling `n₀`, half the sum of `(n_i - n₀)²`. -/
noncomputable def excitations (n₀ : ℕ) (m : Λ → ℕ) : ℝ := (∑ i, ((m i : ℝ) - n₀) ^ 2) / 2

omit [DecidableEq Λ] in
theorem excitations_nonneg (n₀ : ℕ) (m : Λ → ℕ) : 0 ≤ excitations n₀ m :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_two

omit [DecidableEq Λ] in
theorem excitations_eq_zero {n₀ : ℕ} {m : Λ → ℕ} : excitations n₀ m = 0 ↔ ∀ i, m i = n₀ := by
  rw [excitations, div_eq_zero_iff, or_iff_left two_ne_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  simp [sub_eq_zero]

/-- The number of excitations as a natural number. -/
def excitationCount (n₀ : ℕ) (m : Λ → ℕ) : ℕ := (∑ i, ((m i : ℤ) - n₀) ^ 2).natAbs / 2

omit [DecidableEq Λ] in
/-- At the filling `n₀` the sum of the squares is even. -/
theorem excitationCount_cast {n₀ : ℕ} {m : Λ → ℕ} (h : ∑ i, m i = n₀ * Fintype.card Λ) :
    ((excitationCount n₀ m : ℕ) : ℝ) = excitations n₀ m := by
  have h1 : Even (∑ i, ((m i : ℤ) - n₀) ^ 2) := by
    have h2 : ∑ i, ((m i : ℤ) - n₀) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_sum,
        h]
      push_cast
      ring
    have h3 : ∑ i, ((m i : ℤ) - n₀) ^ 2 = ∑ i, ((m i : ℤ) - n₀) * (((m i : ℤ) - n₀) - 1) := by
      rw [← sub_zero (∑ i, ((m i : ℤ) - n₀) ^ 2), ← h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3]
    exact Finset.even_sum _ fun i _ => Int.even_mul_pred_self _
  have h0 : 0 ≤ ∑ i, ((m i : ℤ) - n₀) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨k, hk⟩ := h1
  have hk0 : 0 ≤ k := by omega
  lift k to ℕ using hk0
  have h4 : excitationCount n₀ m = k := by
    rw [excitationCount, hk]
    omega
  have h5 := congrArg (Int.cast : ℤ → ℝ) hk
  push_cast at h5
  rw [h4, excitations]
  linarith

/-- One particle moved along the pair `b` out of the uniform occupation: one excitation, and the
dipole counts whether `b` or the reversed pair is a bond. -/
theorem hop_from_ground {n₀ : ℕ} {m m₁ m₂ : Λ → ℕ} {b : Λ × Λ} (hb : b.1 ≠ b.2)
    (h₁ : m₁ = m + Pi.single b.2 1) (h₂ : m₂ = m + Pi.single b.1 1) (hm : ∀ i, m₂ i = n₀) :
    excitationCount n₀ m₁ = 1 ∧ ∀ B : Finset (Λ × Λ),
      dipole (fun i => if m₁ i + 1 = n₀ then 1 else 0) (fun i => if m₁ i = n₀ + 1 then 1 else 0) B =
        (if b ∈ B then 1 else 0) - if (b.2, b.1) ∈ B then 1 else 0 := by
  obtain ⟨i, j⟩ := b
  simp only at hb h₁ h₂ ⊢
  have hval : ∀ k, m₁ k + (if k = i then 1 else 0) = n₀ + if k = j then 1 else 0 := by
    intro k
    have h3 := hm k
    rw [h₂, Pi.add_apply, Pi.single_apply] at h3
    rw [h₁, Pi.add_apply, Pi.single_apply]
    omega
  constructor
  · have h4 : ∑ k, ((m₁ k : ℤ) - n₀) ^ 2 = 2 := by
      have h5 : ∀ k, ((m₁ k : ℤ) - n₀) ^ 2 = (if k = i then 1 else 0) + if k = j then 1 else 0 := by
        intro k
        have h6 := congrArg (Nat.cast : ℕ → ℤ) (hval k)
        push_cast at h6
        have h7 : (m₁ k : ℤ) - n₀ = (if k = j then 1 else 0) - if k = i then 1 else 0 := by
          linarith
        rw [h7]
        by_cases h8 : k = i
        · have : k ≠ j := fun h9 => hb (h8.symm.trans h9)
          simp [h8, h8 ▸ this]
        · by_cases h9 : k = j
          · have h10 : j ≠ i := fun h => h8 (h9.trans h)
            simp [h9, h10]
          · simp [h8, h9]
      simp only [h5, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
    rw [excitationCount, h4]
    rfl
  · intro B
    have hh : ∀ k, m₁ k + 1 = n₀ ↔ k = i := by
      intro k
      have := hval k
      by_cases h8 : k = i
      · have h9 : k ≠ j := fun h9 => hb (h8.symm.trans h9)
        rw [ite_eq_left h8, ite_eq_right h9] at this
        simp [h8]
        rw [h8] at this
        omega
      · rw [ite_eq_right h8] at this
        split_ifs at this <;> simp [h8] <;> omega
    have hd : ∀ k, m₁ k = n₀ + 1 ↔ k = j := by
      intro k
      have := hval k
      by_cases h8 : k = j
      · have h9 : k ≠ i := fun h9 => hb (h9.symm.trans h8)
        rw [ite_eq_left h8, ite_eq_right h9] at this
        simp [h8]
        rw [h8] at this
        omega
      · rw [ite_eq_right h8] at this
        split_ifs at this <;> simp [h8] <;> omega
    simp only [dipole, hh, hd]
    have h5 : ∀ c : Λ × Λ, ((if c.1 = i then (1 : ℝ) else 0) * (if c.2 = j then 1 else 0) -
        (if c.1 = j then 1 else 0) * if c.2 = i then 1 else 0) =
        (if c = (i, j) then 1 else 0) - if c = (j, i) then 1 else 0 := by
      intro c
      simp only [Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul]
    simp only [h5, Finset.sum_sub_distrib, Finset.sum_ite_eq']

/-- The parity of an occupation: the number of particles on the sites of colour one, relative to the
uniform occupation. -/
def occParity (color : Λ → ZMod 2) (n₀ : ℕ) (m : Λ → ℕ) : ZMod 2 :=
  ∑ i, color i * (m i : ZMod 2) - n₀ * ∑ i, color i

theorem occParity_hop {color : Λ → ZMod 2} {n₀ : ℕ} {m m₁ m₂ : Λ → ℕ} {b : Λ × Λ}
    (hb : color b.2 = color b.1 + 1) (h₁ : m₁ = m + Pi.single b.2 1)
    (h₂ : m₂ = m + Pi.single b.1 1) : occParity color n₀ m₁ = occParity color n₀ m₂ + 1 := by
  have h : ∀ j, ∑ i, color i * (((m + Pi.single j 1 : Λ → ℕ) i : ℕ) : ZMod 2) =
      ∑ i, color i * (m i : ZMod 2) + color j := by
    intro j
    have h3 : ∀ i, color i * (((m + Pi.single j 1 : Λ → ℕ) i : ℕ) : ZMod 2) =
        color i * (m i : ZMod 2) + if i = j then color i else 0 := by
      intro i
      rw [Pi.add_apply, Pi.single_apply]
      split_ifs <;> simp [mul_add]
    simp only [h3, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [occParity, occParity, h₁, h₂, h, h, hb]
  ring

section Occupation

variable {B : Fin d → Finset (Λ × Λ)} {x : Fin d} {color : Λ → ZMod 2} {n₀ : ℕ} {occ : n → Λ → ℕ}
  {T : Fin d → Matrix n n ℂ} {o : n → ℝ}

omit [Fintype n] [DecidableEq n] in
/-- Hops along the bonds of a bipartite lattice satisfy the conditions of the strong-coupling
expansion. -/
theorem isHopModel_of_occupation (hB : IsBondSystem B x color)
    (hocc : ∀ s, ∑ i, occ s i = n₀ * Fintype.card Λ) (hground : ∃ s, ∀ i, occ s i = n₀)
    (hT : ∀ a s s', T a s s' ≠ 0 → ∃ b ∈ B a, ∃ m : Λ → ℕ,
      occ s = m + Pi.single b.2 1 ∧ occ s' = m + Pi.single b.1 1)
    (ho : ∀ s, o s = dipole (fun i => if occ s i + 1 = n₀ then 1 else 0)
      (fun i => if occ s i = n₀ + 1 then 1 else 0) (B x)) :
    IsHopModel (T x) (∑ a ∈ Finset.univ.erase x, (T a + (T a)ᴴ))
      (fun s => excitationCount n₀ (occ s)) o fun s => occParity color n₀ (occ s) := by
  have hzero : ∀ s, excitationCount n₀ (occ s) = 0 ↔ ∀ i, occ s i = n₀ := by
    intro s
    rw [← excitations_eq_zero, ← excitationCount_cast (hocc s), Nat.cast_eq_zero]
  have hne : ∀ a, ∀ b ∈ B a, b.1 ≠ b.2 := by
    intro a b hb h
    have h1 := hB.color a b hb
    rw [h] at h1
    have h2 : (0 : ZMod 2) = 1 := add_left_cancel ((add_zero _).trans h1)
    exact absurd h2 (by decide)
  have hflip : ∀ a, FlipsParity (fun s => occParity color n₀ (occ s)) (T a) := by
    intro a s s' h
    obtain ⟨b, hb, m, h1, h2⟩ := hT a s s' h
    exact occParity_hop (hB.color a b hb) h1 h2
  have hside : ∀ a, FlipsParity (fun s => occParity color n₀ (occ s)) (T a + (T a)ᴴ) := fun a =>
    (hflip a).add (hflip a).conjTranspose
  have hsum : ∀ s s', (∑ a ∈ Finset.univ.erase x, (T a + (T a)ᴴ)) s s' ≠ 0 →
      ∃ a, a ≠ x ∧ (T a + (T a)ᴴ) s s' ≠ 0 := by
    intro s s' h
    rw [Matrix.sum_apply] at h
    obtain ⟨a, ha, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨a, Finset.ne_of_mem_erase ha, h1⟩
  refine ⟨?_, hflip x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun a _ => isHermitian_add_transpose_self (T a)
  · intro s s' h
    obtain ⟨a, -, h1⟩ := hsum s s' h
    exact hside a s s' h1
  · intro s hs
    have h1 := (hzero s).1 hs
    simp only [occParity, h1]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun i _ => by ring
  · obtain ⟨s, hs⟩ := hground
    exact ⟨s, (hzero s).2 hs⟩
  · intro s hs
    have h1 := (hzero s).1 hs
    rw [ho, dipole]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [h1]
  · intro s s' hs' h
    obtain ⟨b, hb, m, h1, h2⟩ := hT x s s' h
    obtain ⟨h3, h4⟩ := hop_from_ground (hne x b hb) h1 h2 ((hzero s').1 hs')
    refine ⟨h3, ?_⟩
    rw [ho, h4, ite_eq_left hb, ite_eq_right (hB.oriented b hb), sub_zero]
  · intro s s' hs' h
    obtain ⟨b, hb, m, h1, h2⟩ := hT x s' s h
    obtain ⟨h3, h4⟩ := hop_from_ground (b := (b.2, b.1)) (hne x b hb).symm h2 h1 ((hzero s').1 hs')
    refine ⟨h3, ?_⟩
    rw [ho, h4, ite_eq_right (hB.oriented b hb), ite_eq_left hb, zero_sub]
  · intro s s' hs' h
    obtain ⟨a, ha, h0⟩ := hsum s s' h
    by_cases h5 : T a s s' = 0
    · have h6 : T a s' s ≠ 0 := fun h7 => h0 (by simp [h5, h7])
      obtain ⟨b, hb, m, h1, h2⟩ := hT a s' s h6
      obtain ⟨h3, h4⟩ :=
        hop_from_ground (b := (b.2, b.1)) (hne a b hb).symm h2 h1 ((hzero s').1 hs')
      refine ⟨h3, ?_⟩
      rw [ho, h4, ite_eq_right (hB.distinct a ha b hb).2, ite_eq_right (hB.distinct a ha b hb).1,
          sub_zero]
    · obtain ⟨b, hb, m, h1, h2⟩ := hT a s s' h5
      obtain ⟨h3, h4⟩ := hop_from_ground (hne a b hb) h1 h2 ((hzero s').1 hs')
      refine ⟨h3, ?_⟩
      rw [ho, h4, ite_eq_right (hB.distinct a ha b hb).1, ite_eq_right (hB.distinct a ha b hb).2,
          sub_zero]

/-- The Hamiltonian of the hopping model is that of the strong-coupling expansion, up to a multiple
of the identity. -/
theorem hopHam_eq_strongHam (hocc : ∀ s, ∑ i, occ s i = n₀ * Fintype.card Λ) {W : n → ℝ}
    {U w₀ : ℝ} (hW : ∀ s, W s = U * excitations n₀ (occ s) + w₀) (t : ℝ) :
    hopHam T x t W 0 = strongHam (T x) (∑ a ∈ Finset.univ.erase x, (T a + (T a)ᴴ))
      (fun s => excitationCount n₀ (occ s)) t U + (w₀ : ℂ) • (1 : Matrix n n ℂ) := by
  rw [hopHam_zero, strongHam, Finset.add_sum_erase _ (fun a => T a + (T a)ᴴ) (Finset.mem_univ x),
    add_assoc]
  congr 1
  ext s s'
  by_cases h : s = s'
  · subst h
    simp only [diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
      mul_one, hW, excitationCount_cast (hocc s)]
    push_cast
    ring
  · simp [h]

end Occupation

/-- The leading term for the normalized part `(√N)⁻¹ ψ₀` of the ground state without excitations. -/
theorem leading_sum {T Y : Matrix n n ℂ} {D : n → ℕ} {o : n → ℝ} {par : n → ZMod 2}
    (hm : IsHopModel T Y D o par) (ψ : n → ℂ) (t : ℝ) {N : ℝ} (hN0 : 0 < N) :
    ∑ s, (if (D s : ℝ) = 1 then ‖(((t : ℂ) • (T + Tᴴ)) *ᵥ
        fun s => (((√N)⁻¹ : ℝ) : ℂ) * groundPart D ψ s) s‖ ^ 2 else 0) =
      t ^ 2 * ((∑ s, ‖((T + Tᴴ) *ᵥ groundPart D ψ) s‖ ^ 2) / N) := by
  have h2 : ∀ s, (((t : ℂ) • (T + Tᴴ)) *ᵥ
      fun s => (((√N)⁻¹ : ℝ) : ℂ) * groundPart D ψ s) s =
        ((t * (√N)⁻¹ : ℝ) : ℂ) * ((T + Tᴴ) *ᵥ groundPart D ψ) s := by
    intro s
    rw [show (fun s => (((√N)⁻¹ : ℝ) : ℂ) * groundPart D ψ s) =
        (((√N)⁻¹ : ℝ) : ℂ) • groundPart D ψ from rfl, mulVec_smul, smul_mulVec, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have h3 : ∀ s, D s ≠ 1 → ((T + Tᴴ) *ᵥ groundPart D ψ) s = 0 := by
    intro s hs
    refine Finset.sum_eq_zero fun s' _ => ?_
    by_cases h0 : D s' = 0
    · have h4 : T s s' = 0 := by
        by_contra h5
        exact hs (hm.forward s s' h0 h5).1
      have h5 : T s' s = 0 := by
        by_contra h6
        exact hs (hm.backward s s' h0 h6).1
      simp [h4, h5]
    · simp [groundPart, h0]
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : D s = 1
  · rw [ite_eq_left (by rw [hs, Nat.cast_one]), h2, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt hN0.le]
    ring
  · rw [ite_eq_right (by exact_mod_cast hs), h3 s hs]
    simp

theorem leading_lower {V t U c A N : ℝ} (hV : 0 < V) (ht : 0 < t) (hU : 0 < U) (hc : 0 < c)
    (hcA : c ≤ A) (hN0 : 0 < N) (hN1 : N ≤ 1) :
    2 * c / V * (t ^ 2 / U) ≤ 2 / (V * U) * (t ^ 2 * (A / N)) := by
  have h2 : c ≤ A / N := by
    rw [le_div_iff₀ hN0]
    nlinarith
  calc 2 * c / V * (t ^ 2 / U) = 2 / (V * U) * (t ^ 2 * c) := by
        field_simp
    _ ≤ 2 / (V * U) * (t ^ 2 * (A / N)) := by gcongr

/-- The leading term, computed with the normalized part of the ground state without excitations. -/
theorem leading_error {V t U C A N K S : ℝ} (hV : 0 < V) (ht : 0 < t) (hU : 0 < U) (hC : 0 < C)
    (hA : 0 ≤ A) (hAS : A ≤ S) (hN1 : N ≤ 1) (hN2 : 1 / 2 ≤ N) (hN : 1 - N ≤ C * (t / U) ^ 2)
    (hK : |K - 2 * (t ^ 2 / U) * A| ≤ C * (t ^ 4 / U ^ 3)) :
    |V⁻¹ * K - 2 / (V * U) * (t ^ 2 * (A / N))| ≤ V⁻¹ * (C + 4 * S * C) * (t ^ 4 / U ^ 3) := by
  have hN0 : 0 < N := by linarith
  have h1 : V⁻¹ * K - 2 / (V * U) * (t ^ 2 * (A / N)) =
      V⁻¹ * ((K - 2 * (t ^ 2 / U) * A) - 2 * (t ^ 2 / U) * (A * ((1 - N) / N))) := by
    field_simp
    ring
  have h2 : (1 - N) / N ≤ 2 * (C * (t / U) ^ 2) := by
    rw [div_le_iff₀ hN0]
    have : 0 ≤ C * (t / U) ^ 2 := by positivity
    nlinarith
  have h3 : 0 ≤ (1 - N) / N := div_nonneg (by linarith) hN0.le
  have h4 : A * ((1 - N) / N) ≤ S * (2 * (C * (t / U) ^ 2)) :=
    mul_le_mul hAS h2 h3 (hA.trans hAS)
  have h5 : 2 * (t ^ 2 / U) * (A * ((1 - N) / N)) ≤ 4 * S * C * (t ^ 4 / U ^ 3) := by
    calc _ ≤ 2 * (t ^ 2 / U) * (S * (2 * (C * (t / U) ^ 2))) := by gcongr
      _ = 4 * S * C * (t ^ 4 / U ^ 3) := by
        field_simp
        ring
  have h6 : 0 ≤ 2 * (t ^ 2 / U) * (A * ((1 - N) / N)) := by positivity
  rw [h1, abs_mul, abs_of_pos (inv_pos.2 hV), mul_assoc V⁻¹]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hV).le
  rw [abs_le] at hK ⊢
  constructor <;> linarith [hK.1, hK.2]

/-- The distance of a normalized vector from its normalized part without excitations. -/
theorem ground_distance {D : n → ℕ} {ψ : n → ℂ} (hψ : ∑ s, ‖ψ s‖ ^ 2 = 1) {ν : ℝ} (hν : 0 < ν)
    (hν2 : ∑ s, ‖groundPart D ψ s‖ ^ 2 = ν ^ 2) :
    ν ≤ 1 ∧ ∑ s, ‖ψ s - ((ν⁻¹ : ℝ) : ℂ) * groundPart D ψ s‖ ^ 2 ≤ 2 * (1 - ν ^ 2) := by
  have h1 : ν ^ 2 ≤ 1 := by
    rw [← hν2, ← hψ]
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases hs : D s = 0 <;> simp [groundPart, hs]
  have h2 : ν ≤ 1 := by nlinarith
  refine ⟨h2, ?_⟩
  have h3 : ∀ s, ‖ψ s - ((ν⁻¹ : ℝ) : ℂ) * groundPart D ψ s‖ ^ 2 =
      ‖ψ s‖ ^ 2 - ‖groundPart D ψ s‖ ^ 2 + (1 - ν⁻¹) ^ 2 * ‖groundPart D ψ s‖ ^ 2 := by
    intro s
    by_cases hs : D s = 0
    · have h4 : ψ s - ((ν⁻¹ : ℝ) : ℂ) * ψ s = ((1 - ν⁻¹ : ℝ) : ℂ) * ψ s := by
        push_cast
        ring
      simp only [groundPart, hs, ite_true]
      rw [h4, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    · simp [groundPart, hs]
  simp only [h3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hψ, hν2]
  have h5 : (1 - ν⁻¹) ^ 2 * ν ^ 2 = (1 - ν) ^ 2 := by
    field_simp
    ring
  rw [h5]
  nlinarith

/-- **The Mott cancellation from occupation numbers.** `occ s i` is the number of particles at the
site `i`. Each hop `T a` moves one particle along a bond of `B a`. The last hypothesis is a lower
bound on the leading term for ground states at small `t / U`. -/
theorem mottCancels_of_occupation {B : Fin d → Finset (Λ × Λ)} {x : Fin d} {color : Λ → ZMod 2}
    (hB : IsBondSystem B x color) {n₀ : ℕ} (occ : n → Λ → ℕ)
    (hocc : ∀ s, ∑ i, occ s i = n₀ * Fintype.card Λ) (hground : ∃ s, ∀ i, occ s i = n₀)
    {T : Fin d → Matrix n n ℂ}
    (hT : ∀ a s s', T a s s' ≠ 0 → ∃ b ∈ B a, ∃ m : Λ → ℕ,
      occ s = m + Pi.single b.2 1 ∧ occ s' = m + Pi.single b.1 1)
    {W : ℝ → n → ℝ} (hW : ∀ U, ∃ w₀ : ℝ, ∀ s, W U s = U * excitations n₀ (occ s) + w₀)
    {o : n → ℝ} (ho : ∀ s, o s = dipole (fun i => if occ s i + 1 = n₀ then 1 else 0)
      (fun i => if occ s i = n₀ + 1 then 1 else 0) (B x)) {V : ℝ} (hV : 0 < V)
    (hlow : ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ t U E : ℝ, 0 < t → 0 < U → t ≤ r * U → ∀ ψ : n → ℂ,
      ∑ s, ‖ψ s‖ ^ 2 = 1 → hopHam T x t (W U) 0 *ᵥ ψ = (E : ℂ) • ψ →
      (∀ φ : n → ℂ, E * ∑ s, ‖φ s‖ ^ 2 ≤ (star φ ⬝ᵥ hopHam T x t (W U) 0 *ᵥ φ).re) →
      c ≤ ∑ s, ‖((T x + (T x)ᴴ) *ᵥ
        fun s' => if excitations n₀ (occ s') = 0 then ψ s' else 0) s‖ ^ 2) :
    MottCancels V (fun t U θ => hopHam T x t (W U) θ) (diagonal fun s => (o s : ℂ))
      fun s => excitations n₀ (occ s) := by
  classical
  have hm := isHopModel_of_occupation hB hocc hground hT ho
  set Y := ∑ a ∈ Finset.univ.erase x, (T a + (T a)ᴴ) with hY
  set D : n → ℕ := fun s => excitationCount n₀ (occ s) with hD
  have hDe : ∀ s, excitations n₀ (occ s) = (D s : ℝ) := fun s =>
      (excitationCount_cast (hocc s)).symm
  obtain ⟨C₀, hC₀, hsc⟩ := strong_coupling hm
  obtain ⟨c, r₀, hc, hr₀, hlow⟩ := hlow
  obtain ⟨C₁, r₁, hC₁, hr₁, hr₁1, hres⟩ := residual_bound hC₀ hc
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ‖euclid (T x + (T x)ᴴ)‖ ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ sq_nonneg _
  refine ⟨2 * C₀ + V⁻¹ * (C₀ + 4 * S * C₀) + V⁻¹ * C₁, 2 * c / V, min (min r₀ r₁) (1 / (2 * C₀)),
    by positivity, by positivity, by positivity, ?_⟩
  intro t U ht hU htU e a ha
  have hr0 : 0 < t / U := div_pos ht hU
  have hle : ∀ {r : ℝ}, min (min r₀ r₁) (1 / (2 * C₀)) ≤ r → t ≤ r * U := fun h =>
    htU.trans (mul_le_mul_of_nonneg_right h hU.le)
  have ht0 : t ≤ r₀ * U := hle ((min_le_left _ _).trans (min_le_left _ _))
  have ht1 : t ≤ r₁ * U := hle ((min_le_left _ _).trans (min_le_right _ _))
  have ht2 : t / U ≤ 1 / (2 * C₀) := (div_le_iff₀ hU).2 (hle (min_le_right _ _))
  have htU1 : t ≤ U := ht1.trans (mul_le_of_le_one_left hU.le hr₁1)
  have hr1 : t / U ≤ 1 := (div_le_one hU).2 htU1
  -- the ground state
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : n → ℂ, ψ = fun s => e.vec s a := ⟨_, rfl⟩
  have hψ : ∑ s, ‖ψ s‖ ^ 2 = 1 := by
    rw [hψdef]
    exact e.norm_vec a
  have heig : hopHam T x t (W U) 0 *ᵥ ψ = (e.energy a : ℂ) • ψ := by
    rw [hψdef]
    exact e.mulVec_vec a
  have hvar : ∀ φ : n → ℂ, e.energy a * ∑ s, ‖φ s‖ ^ 2 ≤
      (star φ ⬝ᵥ hopHam T x t (W U) 0 *ᵥ φ).re := e.energy_le ha
  have hexp : ∀ A, expect e.groundState A = star ψ ⬝ᵥ A *ᵥ ψ := by
    rw [hψdef]
    exact e.expect_simple ha
  obtain ⟨w₀, hw₀⟩ := hW U
  have hH := hopHam_eq_strongHam (T := T) (x := x) hocc hw₀ t
  have heig' : strongHam (T x) Y D t U *ᵥ ψ = ((e.energy a - w₀ : ℝ) : ℂ) • ψ := by
    have h1 := heig
    rw [hH, add_mulVec, smul_mulVec, one_mulVec] at h1
    rw [eq_sub_of_add_eq h1, ← sub_smul, Complex.ofReal_sub]
  have hvar' : ∀ φ : n → ℂ, (e.energy a - w₀) * ∑ s, ‖φ s‖ ^ 2 ≤
      (star φ ⬝ᵥ strongHam (T x) Y D t U *ᵥ φ).re := by
    intro φ
    have h1 := hvar φ
    have h2 : star φ ⬝ᵥ φ = ((∑ s, ‖φ s‖ ^ 2 : ℝ) : ℂ) := by
      rw [dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hH, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, h2, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re] at h1
    linarith
  obtain ⟨h1, hK, hb, hM, -⟩ := hsc t U (e.energy a - w₀) ht htU1 ψ hψ heig' hvar'
  have hgp : (fun s' => if excitations n₀ (occ s') = 0 then ψ s' else 0) = groundPart D ψ := by
    funext s
    simp only [groundPart, hDe, Nat.cast_eq_zero]
  have hcA := hlow t U (e.energy a) ht hU ht0 ψ hψ heig hvar
  rw [hgp] at hcA
  -- the correlators
  have hKe : (expect e.groundState (diamagnetic fun θ => hopHam T x t (W U) θ)).re =
      t * (star ψ ⬝ᵥ (T x + (T x)ᴴ) *ᵥ ψ).re := by
    rw [hexp, show (fun θ => hopHam T x t (W U) θ) = hopHam T x t (W U) from rfl,
      diamagnetic_hopHam, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hbe : staticLin V e.groundState (current fun θ => hopHam T x t (W U) θ)
      (diagonal fun s => (o s : ℂ)) = V⁻¹ * (star ψ ⬝ᵥ (Complex.I •
        ⁅(Complex.I * t) • (T x - (T x)ᴴ), diagonal fun s => (o s : ℂ)⁆) *ᵥ ψ).re := by
    rw [staticLin, hexp, show (fun θ => hopHam T x t (W U) θ) = hopHam T x t (W U) from rfl,
      current_hopHam]
  have hMe : staticForm V e.groundState (hopHam T x t (W U) 0) (diagonal fun s => (o s : ℂ))
      (diagonal fun s => (o s : ℂ)) = V⁻¹ * (star ψ ⬝ᵥ ⁅diagonal fun s => (o s : ℂ),
        ⁅strongHam (T x) Y D t U, diagonal fun s => (o s : ℂ)⁆⁆ *ᵥ ψ).re := by
    have h2 : ⁅hopHam T x t (W U) 0, diagonal fun s => (o s : ℂ)⁆ =
        ⁅strongHam (T x) Y D t U, diagonal fun s => (o s : ℂ)⁆ := by
      rw [hH, Ring.lie_def, Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
        mul_one, add_sub_add_right_eq_sub]
    rw [staticForm, hexp, h2]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ s, ‖((T x + (T x)ᴴ) *ᵥ groundPart D ψ) s‖ ^ 2 := ⟨_, rfl⟩
  rw [← hA] at hK hb hM hcA
  obtain ⟨hMpos, hR⟩ := hres t U _ _ _ A ht hU ht1 hcA hK hb hM
  -- the norm of the part without excitations
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ s, ‖groundPart D ψ s‖ ^ 2 := ⟨_, rfl⟩
  rw [← hN] at h1
  have hsmall : C₀ * (t / U) ^ 2 ≤ 1 / 2 := by
    have h2 : (t / U) ^ 2 ≤ t / U := by nlinarith
    calc C₀ * (t / U) ^ 2 ≤ C₀ * (1 / (2 * C₀)) := by
          gcongr
          exact h2.trans ht2
      _ = 1 / 2 := by field_simp
  have hN2 : 1 / 2 ≤ N := by linarith [(abs_le.1 h1).1]
  have hN0 : 0 < N := by linarith
  have hν : 0 < √N := Real.sqrt_pos.2 hN0
  have hν2 : ∑ s, ‖groundPart D ψ s‖ ^ 2 = √N ^ 2 := by rw [← hN, Real.sq_sqrt hN0.le]
  obtain ⟨hν1, hdist⟩ := ground_distance hψ hν hν2
  rw [Real.sq_sqrt hN0.le] at hdist
  have hN1 : N ≤ 1 := by
    rw [← Real.sq_sqrt hN0.le]
    exact pow_le_one₀ hν.le hν1
  have hNdiff : 1 - N ≤ C₀ * (t / U) ^ 2 := by linarith [(abs_le.1 h1).1]
  have hA0 : 0 ≤ A := hc.le.trans hcA
  have hAS : A ≤ S := by
    rw [hA, sum_norm_sq_mulVec, hS]
    have h2 : ‖(WithLp.toLp 2 (groundPart D ψ) : EuclideanSpace ℂ n)‖ ≤ 1 := by
      have h3 : ‖(WithLp.toLp 2 (groundPart D ψ) : EuclideanSpace ℂ n)‖ ^ 2 = N := by
        rw [EuclideanSpace.norm_sq_eq, hN]
      nlinarith [norm_nonneg (WithLp.toLp 2 (groundPart D ψ) : EuclideanSpace ℂ n)]
    have h4 := norm_euclid_le (le_refl ‖euclid (T x + (T x)ᴴ)‖) h2
    rw [mul_one] at h4
    exact pow_le_pow_left₀ (norm_nonneg _) h4 2
  -- the leading term
  have hlead : ∑ s, (if excitations n₀ (occ s) = 1 then
      ‖(diamagnetic (fun θ => hopHam T x t (W U) θ) *ᵥ
        fun s => (((√N)⁻¹ : ℝ) : ℂ) * groundPart D ψ s) s‖ ^ 2 else 0) = t ^ 2 * (A / N) := by
    simp only [hDe]
    rw [show (fun θ => hopHam T x t (W U) θ) = hopHam T x t (W U) from rfl, diamagnetic_hopHam, hA]
    exact leading_sum hm ψ t hN0
  have hε : 0 < t ^ 4 / U ^ 3 := by positivity
  have hVi : 0 < V⁻¹ := inv_pos.2 hV
  have hbig : ∀ {z : ℝ}, z ≤ V⁻¹ * (C₀ + 4 * S * C₀) * (t ^ 4 / U ^ 3) →
      z ≤ (2 * C₀ + V⁻¹ * (C₀ + 4 * S * C₀) + V⁻¹ * C₁) * (t ^ 4 / U ^ 3) := by
    intro z hz
    refine hz.trans (mul_le_mul_of_nonneg_right ?_ hε.le)
    have : 0 ≤ V⁻¹ * C₁ := by positivity
    linarith
  haveI : Nonempty n := ⟨a⟩
  have hsingle := proposition_1_single (isTwist_hopHam T x t (W U)) e
    (O := diagonal fun s => (o s : ℂ)) (by
      rw [IsHermitian, diagonal_conjTranspose]
      congr 1
      funext s
      simp) hV
  unfold boundOne at hsingle
  have hres2 : |V⁻¹ * (expect e.groundState (diamagnetic fun θ => hopHam T x t (W U) θ)).re -
      staticLin V e.groundState (current fun θ => hopHam T x t (W U) θ)
        (diagonal fun s => (o s : ℂ)) ^ 2 *
          (staticForm V e.groundState (hopHam T x t (W U) 0) (diagonal fun s => (o s : ℂ))
            (diagonal fun s => (o s : ℂ)))⁻¹| ≤ V⁻¹ * C₁ * (t ^ 4 / U ^ 3) := by
    rw [hKe, hbe, hMe]
    generalize (star ψ ⬝ᵥ ⁅diagonal fun s => (o s : ℂ),
        ⁅strongHam (T x) Y D t U, diagonal fun s => (o s : ℂ)⁆⁆ *ᵥ ψ).re = M at *
    generalize (star ψ ⬝ᵥ (Complex.I •
        ⁅(Complex.I * t) • (T x - (T x)ᴴ), diagonal fun s => (o s : ℂ)⁆) *ᵥ ψ).re = b at *
    generalize t * (star ψ ⬝ᵥ (T x + (T x)ᴴ) *ᵥ ψ).re = K at *
    have h2 : V⁻¹ * K - (V⁻¹ * b) ^ 2 * (V⁻¹ * M)⁻¹ = V⁻¹ * (K - b ^ 2 * M⁻¹) := by
      field_simp
    rw [h2, abs_mul, abs_of_pos hVi, mul_assoc]
    exact mul_le_mul_of_nonneg_left hR hVi.le
  refine ⟨fun s => (((√N)⁻¹ : ℝ) : ℂ) * groundPart D ψ s,
    ⟨(√N)⁻¹, inv_pos.2 hν, fun s => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h2 : excitations n₀ (occ s) = 0 ↔ D s = 0 := by rw [hDe, Nat.cast_eq_zero]
    have h4 : e.vec s a = ψ s := (congrFun hψdef s).symm
    rw [h4]
    by_cases h3 : D s = 0
    · simp only [groundPart, h3, h2.2 h3, ite_true]
    · simp only [groundPart, h3, mt h2.1 h3, ite_false, mul_zero]
  · simp only [norm_mul, mul_pow, ← Finset.mul_sum, ← hN, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, inv_pow, Real.sq_sqrt hN0.le]
    exact inv_mul_cancel₀ hN0.ne'
  · rw [hψdef] at hdist
    rw [hψdef]
    refine hdist.trans ?_
    have h2 : 0 ≤ (V⁻¹ * (C₀ + 4 * S * C₀) + V⁻¹ * C₁) * (t / U) ^ 2 := by positivity
    linarith
  · rw [leadingTerm, hlead]
    exact leading_lower hV ht hU hc hcA hN0 hN1
  · rintro y (rfl | rfl | rfl)
    · rw [leadingTerm, hlead, hKe]
      exact hbig (leading_error hV ht hU hC₀ hA0 hAS hN1 hN2 hNdiff hK)
    · rw [leadingTerm, hlead, hbe]
      exact hbig (leading_error hV ht hU hC₀ hA0 hAS hN1 hN2 hNdiff hb)
    · rw [leadingTerm, hlead, hMe]
      exact hbig (leading_error hV ht hU hC₀ hA0 hAS hN1 hN2 hNdiff hM)
  · refine hsingle.2.2.1.trans ?_
    exact_mod_cast hsingle.2.2.2
  · refine hres2.trans (mul_le_mul_of_nonneg_right ?_ hε.le)
    have : 0 ≤ V⁻¹ * (C₀ + 4 * S * C₀) := by positivity
    linarith

end Model

end MazurDual
