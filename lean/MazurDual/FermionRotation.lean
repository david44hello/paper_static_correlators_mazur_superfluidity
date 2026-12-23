/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.HopModel
public import MazurDual.Fock.Apply
public import MazurDual.Fock.Exponential
public import MazurDual.FermionVariational

/-!
# Spin rotations on every other layer

Let every site hold one fermion. A hop along a bond sees only the singlet part of the two spins at
its ends. Rotate the spins on every other layer by the identity and the three Pauli matrices. Then
the four Bell states of a bond between two layers add up to one, and the hops inside a layer do not
change.
-/

@[expose] public section

open Matrix

namespace MazurDual

section Pauli

/-- The identity and the three Pauli matrices. -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

theorem pauli_conjTranspose (a : Fin 4) : (pauli a)ᴴ = pauli a := by
  ext σ ρ
  fin_cases a <;> fin_cases σ <;> fin_cases ρ <;> simp [pauli]

theorem pauli_mul_self (a : Fin 4) : pauli a * pauli a = 1 := by
  ext σ ρ
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases σ <;> fin_cases ρ <;> simp [pauli]

/-- The completeness relation of the four Bell states. -/
theorem sum_pauli (z : Fin 2 → Fin 2 → ℂ) :
    ∑ a, ‖∑ σ, ∑ ρ, pauli a σ ρ * z σ ρ‖ ^ 2 = 2 * ∑ σ, ∑ ρ, ‖z σ ρ‖ ^ 2 := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
  simp [pauli]
  ring

end Pauli

section Rotation

variable {Λ : Type*} [Fintype Λ] [LinearOrder Λ]

omit [LinearOrder Λ] in
theorem sum_lex {M : Type*} [AddCommMonoid M] (f : Λ ×ₗ Fin 2 → M) :
    ∑ p, f p = ∑ i, ∑ σ, f (toLex (i, σ)) := by
  rw [← Equiv.sum_comp toLex f, Fintype.sum_prod_type]

/-- The one-particle matrix that acts on the spin at the site `i` with the matrix `v i`. -/
def siteMatrix (v : Λ → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Λ ×ₗ Fin 2) (Λ ×ₗ Fin 2) ℂ :=
  of fun p q => if (ofLex p).1 = (ofLex q).1 then v (ofLex p).1 (ofLex p).2 (ofLex q).2 else 0

omit [Fintype Λ] in
theorem siteMatrix_apply (v : Λ → Matrix (Fin 2) (Fin 2) ℂ) (i j : Λ) (σ ρ : Fin 2) :
    siteMatrix v (toLex (i, σ)) (toLex (j, ρ)) = if i = j then v i σ ρ else 0 := rfl

theorem siteMatrix_mem {v : Λ → Matrix (Fin 2) (Fin 2) ℂ} (hv : ∀ i, v i * (v i)ᴴ = 1) :
    siteMatrix v ∈ unitaryGroup (Λ ×ₗ Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext p q
  obtain ⟨⟨i, σ⟩, rfl⟩ := toLex.surjective p
  obtain ⟨⟨j, ρ⟩, rfl⟩ := toLex.surjective q
  rw [star_eq_conjTranspose, Matrix.mul_apply, sum_lex]
  simp only [conjTranspose_apply, siteMatrix_apply]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm]) (by simp)]
  by_cases h : i = j
  · subst h
    have h1 := congrFun (congrFun (hv i) σ) ρ
    rw [Matrix.mul_apply] at h1
    simp only [conjTranspose_apply] at h1
    simp only [ite_true, h1, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
      true_and]
  · simp [h, Ne.symm h]

/-- A rotation of the spin at every site is implemented by a unitary operator. -/
theorem exists_rotation {v : Λ → Matrix (Fin 2) (Fin 2) ℂ} (hv : ∀ i, v i * (v i)ᴴ = 1) :
    ∃ G ∈ unitaryGroup (Config (Λ ×ₗ Fin 2)) ℂ, ∀ i σ,
      Gᴴ * annihilate (toLex (i, σ)) * G = ∑ ρ, v i σ ρ • annihilate (toLex (i, ρ)) := by
  obtain ⟨G, hG, h, -⟩ := exists_second_quantization (u := siteMatrix v)
    (by convert siteMatrix_mem hv)
  refine ⟨G, hG, fun i σ => ?_⟩
  have h1 : ∀ k, k ≠ i → ∑ ρ, siteMatrix v (toLex (i, σ)) (toLex (k, ρ)) •
      (annihilate (toLex (k, ρ)) : Op (Λ ×ₗ Fin 2)) = 0 := fun k hk => by
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [siteMatrix_apply, ite_eq_right hk.symm, zero_smul]
  rw [h, sum_lex]
  refine (Finset.sum_eq_single i (fun k _ hk => h1 k hk)
    fun h2 => absurd (Finset.mem_univ i) h2).trans ?_
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [siteMatrix_apply, ite_eq_left rfl]

/-- A hop after a rotation of the spins. -/
theorem rotation_hop {v : Λ → Matrix (Fin 2) (Fin 2) ℂ} {G : Op (Λ ×ₗ Fin 2)}
    (hG : G ∈ unitaryGroup (Config (Λ ×ₗ Fin 2)) ℂ) (h : ∀ i σ,
      Gᴴ * annihilate (toLex (i, σ)) * G = ∑ ρ, v i σ ρ • annihilate (toLex (i, ρ))) (i j : Λ) :
    Gᴴ * hop (i, j) * G = ∑ σ, ∑ ρ, ((v j)ᴴ * v i) σ ρ •
      (create (toLex (j, σ)) * annihilate (toLex (i, ρ))) := by
  have hG2 : G * Gᴴ = 1 := mem_unitaryGroup_iff.1 hG
  have h1 : ∀ τ, Gᴴ * create (toLex (j, τ)) * G =
      ∑ σ, star (v j τ σ) • create (toLex (j, σ)) := fun τ => by
    have h2 := congrArg conjTranspose (h j τ)
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sum,
      conjTranspose_smul, Matrix.mul_assoc, create] using h2
  have h3 : ∀ τ, Gᴴ * (create (toLex (j, τ)) * annihilate (toLex (i, τ))) * G =
      (Gᴴ * create (toLex (j, τ)) * G) * (Gᴴ * annihilate (toLex (i, τ)) * G) := fun τ => by
    calc _ = Gᴴ * create (toLex (j, τ)) * 1 * annihilate (toLex (i, τ)) * G := by
          simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = _ := by
          rw [← hG2]
          simp only [Matrix.mul_assoc]
  unfold hop
  rw [Finset.mul_sum, Finset.sum_mul]
  simp only [h3, h1, h, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_apply, conjTranspose_apply, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [mul_comm]

/-- The rotation by a Pauli matrix on one of two kinds of layers. Hops inside a layer commute with
it, and hops between layers get the Pauli matrix as amplitudes of the two spins. -/
theorem exists_layer_rotation (layer : Λ → Bool) (a : Fin 4) :
    ∃ G ∈ unitaryGroup (Config (Λ ×ₗ Fin 2)) ℂ,
      (∀ i j, layer i = layer j → hop (i, j) * G = G * hop (i, j)) ∧
      ∀ i j, layer i ≠ layer j → Gᴴ * hop (i, j) * G = ∑ σ, ∑ ρ, pauli a σ ρ •
        (create (toLex (j, σ)) * annihilate (toLex (i, ρ))) := by
  obtain ⟨v, hv⟩ : ∃ v : Λ → Matrix (Fin 2) (Fin 2) ℂ, v = fun i =>
    if layer i then pauli a else 1 := ⟨_, rfl⟩
  have hv1 : ∀ i, v i * (v i)ᴴ = 1 := fun i => by
    rw [hv]
    dsimp only
    split_ifs
    · rw [pauli_conjTranspose, pauli_mul_self]
    · simp
  have hv2 : ∀ i, (v i)ᴴ * v i = 1 := fun i => mul_eq_one_comm.1 (hv1 i)
  obtain ⟨G, hG, h⟩ := exists_rotation hv1
  have hG2 : G * Gᴴ = 1 := mem_unitaryGroup_iff.1 hG
  refine ⟨G, hG, fun i j hij => ?_, fun i j hij => ?_⟩
  · have h1 : v j = v i := by
      rw [hv]
      dsimp only
      rw [hij]
    have h2 : Gᴴ * hop (i, j) * G = hop (i, j) := by
      rw [rotation_hop hG h, h1, hv2]
      unfold hop
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Matrix.one_apply]
    calc hop (i, j) * G = G * Gᴴ * hop (i, j) * G := by rw [hG2, Matrix.one_mul]
      _ = G * (Gᴴ * hop (i, j) * G) := by simp only [Matrix.mul_assoc]
      _ = G * hop (i, j) := by rw [h2]
  · have h1 : (v j)ᴴ * v i = pauli a := by
      rw [hv]
      dsimp only
      cases hi : layer i <;> cases hj : layer j
      · exact absurd (hi.trans hj.symm) hij
      · simp [pauli_conjTranspose]
      · simp
      · exact absurd (hi.trans hj.symm) hij
    rw [rotation_hop hG h, h1]

end Rotation

section Uniform

variable {Λ : Type*} [Fintype Λ] [LinearOrder Λ]

theorem vecNorm_unitary {n : Type*} [Fintype n] [DecidableEq n] {G : Matrix n n ℂ}
    (hG : G ∈ unitaryGroup n ℂ) (φ : n → ℂ) : vecNorm (G *ᵥ φ) ^ 2 = vecNorm φ ^ 2 := by
  have h : Gᴴ * G = 1 := mem_unitaryGroup_iff'.1 hG
  rw [← star_dotProduct_self_re, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec,
    star_dotProduct_self_re]

/-- The state `χ` contains only occupations with one fermion at every site. -/
def IsUniform (χ : Config (Λ ×ₗ Fin 2) → ℂ) : Prop := ∀ s, χ s ≠ 0 → siteNumber s = 1

/-- An operator that commutes with the number of fermions at every site conserves uniform states. -/
theorem IsUniform.mulVec {G : Op (Λ ×ₗ Fin 2)} (hG : ∀ i : Λ, hop (i, i) * G = G * hop (i, i))
    {χ : Config (Λ ×ₗ Fin 2) → ℂ} (hχ : IsUniform χ) : IsUniform (G *ᵥ χ) := by
  intro s hs
  obtain ⟨s', _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have h2 := left_ne_zero_of_mul h1
  rw [← hχ s' (right_ne_zero_of_mul h1)]
  funext i
  have h3 := congrFun (congrFun (hG i) s) s'
  rw [hop_self, diagonal_mul, mul_diagonal, mul_comm] at h3
  exact_mod_cast mul_left_cancel₀ h2 h3

/-- After a hop along `(i, j)` from a uniform state, the site `i` is empty and `j` holds two
fermions. -/
theorem IsUniform.hop_support {χ : Config (Λ ×ₗ Fin 2) → ℂ} (hχ : IsUniform χ) {b : Λ × Λ}
    {s : Config (Λ ×ₗ Fin 2)} (hs : (hop b *ᵥ χ) s ≠ 0) :
    siteNumber s + Pi.single b.1 1 = 1 + Pi.single b.2 1 := by
  obtain ⟨s', _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨m, h2, h3⟩ := exists_of_hop (left_ne_zero_of_mul h1)
  rw [← hχ s' (right_ne_zero_of_mul h1), h2, h3]
  exact add_right_comm _ _ _

omit [Fintype Λ] in
/-- The occupation after a hop from a uniform one determines the bond. -/
theorem bond_unique {m : Λ → ℕ} {b b' : Λ × Λ} (hb : b.1 ≠ b.2)
    (h : m + Pi.single b.1 1 = 1 + Pi.single b.2 1)
    (h' : m + Pi.single b'.1 1 = 1 + Pi.single b'.2 1) : b = b' := by
  have h1 := congrFun h b.1
  have h2 := congrFun h b.2
  have h3 := congrFun h' b.1
  have h4 := congrFun h' b.2
  simp only [Pi.add_apply, Pi.one_apply, Pi.single_eq_same, Pi.single_eq_of_ne hb,
    Pi.single_eq_of_ne hb.symm] at h1 h2 h3 h4
  have h5 : b.1 = b'.1 := by
    by_contra h6
    rw [Pi.single_eq_of_ne h6] at h3
    omega
  have h7 : b.2 = b'.2 := by
    by_contra h6
    rw [Pi.single_eq_of_ne h6] at h4
    omega
  exact Prod.ext h5 h7

/-- The four rotations of a uniform state share the norm of one hop between two layers equally among
the four Bell states. -/
theorem sum_rotation_hop {G : Fin 4 → Op (Λ ×ₗ Fin 2)}
    (hG : ∀ a, G a ∈ unitaryGroup (Config (Λ ×ₗ Fin 2)) ℂ) {i j : Λ} (hij : i ≠ j)
    (h : ∀ a, (G a)ᴴ * hop (i, j) * G a = ∑ σ, ∑ ρ, pauli a σ ρ •
      (create (toLex (j, σ)) * annihilate (toLex (i, ρ))))
    {χ : Config (Λ ×ₗ Fin 2) → ℂ} (hχ : IsUniform χ) :
    ∑ a, vecNorm (hop (i, j) *ᵥ (G a *ᵥ χ)) ^ 2 = 2 * vecNorm χ ^ 2 := by
  have h1 : ∀ a, vecNorm (hop (i, j) *ᵥ (G a *ᵥ χ)) ^ 2 = ∑ s, ‖∑ σ, ∑ ρ, pauli a σ ρ *
      ((create (toLex (j, σ)) * annihilate (toLex (i, ρ))) *ᵥ χ) s‖ ^ 2 := fun a => by
    have h2 : (G a)ᴴ ∈ unitaryGroup (Config (Λ ×ₗ Fin 2)) ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact mem_unitaryGroup_iff'.1 (hG a)
    rw [← vecNorm_unitary h2, mulVec_mulVec, mulVec_mulVec, h, vecNorm_sq]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [sum_pauli fun σ ρ =>
    ((create (toLex (j, σ)) * annihilate (toLex (i, ρ))) *ᵥ χ) _]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have h3 : ∀ σ : Fin 2, ∑ s, ∑ ρ : Fin 2,
      ‖((create (toLex (j, σ)) * annihilate (toLex (i, ρ))) *ᵥ χ) s‖ ^ 2 =
      ∑ s, ∑ ρ : Fin 2, if s (toLex (i, ρ)) = 1 ∧ s (toLex (j, σ)) = 0 then ‖χ s‖ ^ 2 else 0 := by
    intro σ
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => sum_norm_sq_create_annihilate ?_ χ
    intro h4
    exact hij (congrArg Prod.fst (toLex.injective h4))
  simp only [h3]
  rw [Finset.sum_comm, vecNorm_sq]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : χ s = 0
  · simp [hs]
  · have h5 := hχ s hs
    have h6 := sum_spin_occupied s i
    have h7 := sum_spin_empty s j
    rw [h5, Pi.one_apply, Nat.cast_one] at h6 h7
    have h8 : ∀ σ ρ : Fin 2,
        (if s (toLex (i, ρ)) = 1 ∧ s (toLex (j, σ)) = 0 then ‖χ s‖ ^ 2 else 0) =
        ‖χ s‖ ^ 2 * ((if s (toLex (j, σ)) = 0 then (1 : ℝ) else 0) *
          if s (toLex (i, ρ)) = 1 then (1 : ℝ) else 0) := fun σ ρ => by
      by_cases h9 : s (toLex (i, ρ)) = 1 <;> by_cases h10 : s (toLex (j, σ)) = 0 <;> simp [h9, h10]
    simp only [h8, ← Finset.mul_sum, h6, mul_one, h7]
    norm_num

end Uniform

section Bonds

variable {Λ : Type*} [Fintype Λ] [LinearOrder Λ] {d : ℕ}

/-- The hops along the bonds `S` in both directions. -/
noncomputable def bondHop (S : Finset (Λ × Λ)) : Op (Λ ×ₗ Fin 2) := ∑ b ∈ S, (hop b + hop b.swap)

/-- The norm of a sum with at most one term different from zero. -/
theorem norm_sq_sum_of_unique {κ : Type*} (S : Finset κ) (f : κ → ℂ)
    (h : ∀ a ∈ S, ∀ b ∈ S, f a ≠ 0 → f b ≠ 0 → a = b) :
    ‖∑ a ∈ S, f a‖ ^ 2 = ∑ a ∈ S, ‖f a‖ ^ 2 := by
  by_cases h1 : ∃ a ∈ S, f a ≠ 0
  · obtain ⟨a, ha, ha0⟩ := h1
    have h2 : ∀ b ∈ S, b ≠ a → f b = 0 := fun b hb hba => by
      by_contra h3
      exact hba (h b hb a ha h3 ha0)
    rw [Finset.sum_eq_single a h2 fun h3 => absurd ha h3,
      Finset.sum_eq_single a (fun b hb hba => by rw [h2 b hb hba]; simp) fun h3 => absurd ha h3]
  · push Not at h1
    rw [Finset.sum_eq_zero h1, Finset.sum_eq_zero fun a ha => by rw [h1 a ha]; simp]
    simp

/-- Different bonds lead from a uniform state to different occupations. So the squared norms add
up. -/
theorem vecNorm_bondHop {S : Finset (Λ × Λ)} (hS : ∀ b ∈ S, b.1 ≠ b.2)
    (hS' : ∀ b ∈ S, (b.2, b.1) ∉ S) {χ : Config (Λ ×ₗ Fin 2) → ℂ} (hχ : IsUniform χ) :
    vecNorm (bondHop S *ᵥ χ) ^ 2 =
      ∑ b ∈ S, (vecNorm (hop b *ᵥ χ) ^ 2 + vecNorm (hop b.swap *ᵥ χ) ^ 2) := by
  simp only [vecNorm_sq, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : (bondHop S *ᵥ χ) s = ∑ b ∈ S, ((hop b *ᵥ χ) s + (hop b.swap *ᵥ χ) s) := by
    unfold bondHop
    simp only [sum_mulVec, add_mulVec, Finset.sum_apply, Pi.add_apply]
  have h2 : ∀ b ∈ S, (hop b *ᵥ χ) s ≠ 0 → (hop b.swap *ᵥ χ) s = 0 := fun b hb h3 => by
    by_contra h4
    have h5 := bond_unique (hS b hb) (hχ.hop_support h3) (hχ.hop_support h4)
    exact hS b hb (congrArg Prod.fst h5)
  rw [h1, norm_sq_sum_of_unique]
  · refine Finset.sum_congr rfl fun b hb => ?_
    by_cases h3 : (hop b *ᵥ χ) s = 0
    · simp [h3]
    · simp [h2 b hb h3]
  · have h6 : ∀ b, (hop b *ᵥ χ) s + (hop b.swap *ᵥ χ) s ≠ 0 →
        (hop b *ᵥ χ) s ≠ 0 ∨ (hop b.swap *ᵥ χ) s ≠ 0 := fun b h7 => by
      by_contra h8
      push Not at h8
      exact h7 (by rw [h8.1, h8.2, add_zero])
    intro b hb b' hb' h7 h8
    rcases h6 b h7 with h9 | h9 <;> rcases h6 b' h8 with h10 | h10
    · exact bond_unique (hS b hb) (hχ.hop_support h9) (hχ.hop_support h10)
    · have h11 := bond_unique (hS b hb) (hχ.hop_support h9) (hχ.hop_support h10)
      exact absurd (by rw [h11]; exact hb') (hS' b hb)
    · have h11 := bond_unique (hS b' hb') (hχ.hop_support h10) (hχ.hop_support h9)
      exact absurd (by rw [h11]; exact hb) (hS' b' hb')
    · exact Prod.swap_injective
        (bond_unique (hS b hb).symm (hχ.hop_support h9) (hχ.hop_support h10))

variable {B : Fin d → Finset (Λ × Λ)} {x : Fin d} {color : Λ → ZMod 2}

omit [Fintype Λ] [LinearOrder Λ] in
theorem IsBondSystem.ne (hB : IsBondSystem B x color) {a : Fin d} {b : Λ × Λ} (hb : b ∈ B a) :
    b.1 ≠ b.2 := fun h => by
  have h1 := hB.color a b hb
  rw [h] at h1
  exact one_ne_zero (left_eq_add.1 h1)

/-- The hops in all directions but `x`. -/
noncomputable def transverseHop (B : Fin d → Finset (Λ × Λ)) (x : Fin d) : Op (Λ ×ₗ Fin 2) :=
  ∑ a ∈ Finset.univ.erase x, bondHop (B a)

/-- The hops in the direction `x` and those in the other directions lead from a uniform state to
different occupations. -/
theorem vecNorm_hops (hB : IsBondSystem B x color) {χ : Config (Λ ×ₗ Fin 2) → ℂ}
    (hχ : IsUniform χ) : vecNorm ((bondHop (B x) + transverseHop B x) *ᵥ χ) ^ 2 =
      vecNorm (bondHop (B x) *ᵥ χ) ^ 2 + vecNorm (transverseHop B x *ᵥ χ) ^ 2 := by
  simp only [vecNorm_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h0 : ∀ S : Finset (Λ × Λ), (bondHop S *ᵥ χ) s ≠ 0 → ∃ b ∈ S,
      (hop b *ᵥ χ) s ≠ 0 ∨ (hop b.swap *ᵥ χ) s ≠ 0 := fun S h1 => by
    unfold bondHop at h1
    rw [sum_mulVec, Finset.sum_apply] at h1
    obtain ⟨b, hb, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    refine ⟨b, hb, ?_⟩
    by_contra h3
    push Not at h3
    exact h2 (by rw [add_mulVec, Pi.add_apply, h3.1, h3.2, add_zero])
  rw [add_mulVec, Pi.add_apply]
  by_cases h1 : (bondHop (B x) *ᵥ χ) s = 0
  · simp [h1]
  · have h2 : (transverseHop B x *ᵥ χ) s = 0 := by
      by_contra h3
      unfold transverseHop at h3
      rw [sum_mulVec, Finset.sum_apply] at h3
      obtain ⟨a, ha, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
      have hax := Finset.ne_of_mem_erase ha
      obtain ⟨b, hb, h5⟩ := h0 _ h1
      obtain ⟨b', hb', h6⟩ := h0 _ h4
      have h7 := hB.distinct a hax b' hb'
      rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6
      · have h8 := bond_unique (hB.ne hb) (hχ.hop_support h5) (hχ.hop_support h6)
        exact h7.1 (h8 ▸ hb)
      · have h8 := bond_unique (hB.ne hb) (hχ.hop_support h5) (hχ.hop_support h6)
        rw [h8] at hb
        exact h7.2 hb
      · have h8 := bond_unique (hB.ne hb') (hχ.hop_support h6) (hχ.hop_support h5)
        refine h7.2 ?_
        rw [h8]
        exact hb
      · have h8 := bond_unique (hB.ne hb').symm (hχ.hop_support h6) (hχ.hop_support h5)
        exact h7.1 (Prod.swap_injective h8 ▸ hb)
    simp [h2]

/-- **The average over the four rotations.** For a uniform state `χ` there are four uniform states
of the same norm such that the squared norms of all hops add up to four times that of the hops in
the directions other than `x`, plus four times the number of bonds in the direction `x`. -/
theorem exists_rotations (hB : IsBondSystem B x color) {layer : Λ → Bool}
    (hx : ∀ b ∈ B x, layer b.1 ≠ layer b.2)
    (hy : ∀ a, a ≠ x → ∀ b ∈ B a, layer b.1 = layer b.2)
    {χ : Config (Λ ×ₗ Fin 2) → ℂ} (hχ : IsUniform χ) :
    ∃ η : Fin 4 → Config (Λ ×ₗ Fin 2) → ℂ, (∀ a, IsUniform (η a)) ∧
      (∀ a, vecNorm (η a) ^ 2 = vecNorm χ ^ 2) ∧
      ∑ a, vecNorm ((bondHop (B x) + transverseHop B x) *ᵥ η a) ^ 2 =
        4 * vecNorm (transverseHop B x *ᵥ χ) ^ 2 + 4 * ((B x).card * vecNorm χ ^ 2) := by
  choose G hG h1 h2 using exists_layer_rotation layer
  have hu : ∀ a, IsUniform (G a *ᵥ χ) := fun a => hχ.mulVec fun i => h1 a i i rfl
  refine ⟨fun a => G a *ᵥ χ, hu, fun a => vecNorm_unitary (hG a) χ, ?_⟩
  have h3 : ∀ a, vecNorm (transverseHop B x *ᵥ (G a *ᵥ χ)) ^ 2 =
      vecNorm (transverseHop B x *ᵥ χ) ^ 2 := fun a => by
    have h4 : transverseHop B x * G a = G a * transverseHop B x := by
      unfold transverseHop bondHop
      simp only [Finset.sum_mul, Finset.mul_sum, Matrix.add_mul, Matrix.mul_add]
      refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun b hb => ?_
      have h5 := hy c (Finset.ne_of_mem_erase hc) b hb
      exact congrArg₂ (· + ·) (h1 a b.1 b.2 h5) (h1 a b.2 b.1 h5.symm)
    rw [mulVec_mulVec, h4, ← mulVec_mulVec, vecNorm_unitary (hG a)]
  simp only [vecNorm_hops hB (hu _), h3, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [add_comm]
  congr 1
  simp only [vecNorm_bondHop (fun b hb => hB.ne hb) hB.oriented (hu _)]
  rw [Finset.sum_comm]
  have h6 : ∀ b ∈ B x, ∑ a, (vecNorm (hop b *ᵥ (G a *ᵥ χ)) ^ 2 +
      vecNorm (hop b.swap *ᵥ (G a *ᵥ χ)) ^ 2) = 4 * vecNorm χ ^ 2 := fun b hb => by
    have h7 := sum_rotation_hop hG (hB.ne hb) (fun a => h2 a b.1 b.2 (hx b hb)) hχ
    have h8 := sum_rotation_hop hG (hB.ne hb).symm (fun a => h2 a b.2 b.1 (hx b hb).symm) hχ
    rw [Finset.sum_add_distrib]
    change ∑ a, vecNorm (hop (b.1, b.2) *ᵥ (G a *ᵥ χ)) ^ 2 +
      ∑ a, vecNorm (hop (b.2, b.1) *ᵥ (G a *ᵥ χ)) ^ 2 = _
    rw [h7, h8]
    ring
  rw [Finset.sum_congr rfl h6, Finset.sum_const, nsmul_eq_mul]
  ring

end Bonds

end MazurDual
