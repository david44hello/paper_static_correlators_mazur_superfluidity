/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.ContinuumForm
public import MazurDual.ContinuumFourier

/-!
# Wave functions with exchange symmetry, and translation invariance

The sum of all exchanges of a plane wave, each with its sign, is a wave function with the exchange
sign of the particles. It is not zero if all particles have different wave numbers.

If the potential does not change when all particles move together, then the common translation is a
unitary operator that leaves the form of the Hamiltonian unchanged. So it does not connect different
energies, and neither does its derivative, the total current.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace MazurDual

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-! ## Wave functions with every exchange sign -/

omit [DecidableEq ι] in
theorem exchange_exchange (σ τ : Equiv.Perm ι) (u : WaveFn ι d) :
    exchange σ (exchange τ u) = exchange (σ * τ) u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_exchange σ (exchange τ u), coeFn_exchange (σ * τ) u,
    (measurePreserving_exchange σ).quasiMeasurePreserving.ae (coeFn_exchange τ u)] with r h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-- The sum over all exchanges of a wave function, each with its sign. -/
noncomputable def symmetrize (ε : Equiv.Perm ι →* ℤˣ) (u : WaveFn ι d) : WaveFn ι d :=
  ∑ σ, ((ε σ : ℤ) : ℂ) • exchange σ u

theorem symmetrize_mem_sector (ε : Equiv.Perm ι →* ℤˣ) (u : WaveFn ι d) :
    symmetrize ε u ∈ sector ι d ε := by
  intro τ
  have hsq : ((ε τ : ℤ) : ℂ) * ((ε τ : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [symmetrize, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  rw [map_smul, exchange_exchange, smul_smul, Equiv.coe_mulLeft, map_mul, Units.val_mul,
    Int.cast_mul, ← mul_assoc, hsq, one_mul]

/-- The sum is not zero for a plane wave in which all particles have different wave numbers. -/
theorem coeff_symmetrize (ε : Equiv.Perm ι →* ℤˣ) {k : ι × Fin d → ℤ}
    (hk : ∀ σ : Equiv.Perm ι, (fun p : ι × Fin d => k (σ p.1, p.2)) = k → σ = 1) :
    coeff (symmetrize ε (planeWave ι d k)) k = 1 := by
  rw [symmetrize, coeff_sum, Finset.sum_eq_single 1]
  · rw [coeff_smul, coeff_exchange, coeff, map_one]
    simp only [Equiv.Perm.coe_one, id_eq, Prod.mk.eta]
    rw [inner_self_eq_norm_sq_to_K, (planeWave ι d).orthonormal.norm_eq_one k]
    simp
  · intro σ _ hσ
    rw [coeff_smul, coeff_exchange, coeff,
      (planeWave ι d).orthonormal.inner_eq_zero fun h => hσ (hk σ h), mul_zero]
  · simp

/-! ## Moving several particles together -/

/-- The positions with the particles in `A` moved by `s` in the direction `x`. -/
noncomputable def moveSet (x : Fin d) (A : Finset ι) (s : ℝ) (r : Positions ι d) :
    Positions ι d :=
  r + fun q => if q.1 ∈ A ∧ q.2 = x then (s : UnitAddCircle) else 0

theorem measurePreserving_moveSet (x : Fin d) (A : Finset ι) (s : ℝ) :
    MeasurePreserving (moveSet x A s : Positions ι d → Positions ι d) :=
  measurePreserving_add_right volume _

/-- The wave function with the particles in `A` moved by `s` in the direction `x`. -/
noncomputable def translateSet (x : Fin d) (A : Finset ι) (s : ℝ) : WaveFn ι d →ₗᵢ[ℂ] WaveFn ι d :=
  Lp.compMeasurePreservingₗᵢ ℂ (moveSet x A s) (measurePreserving_moveSet x A s)

theorem coeFn_translateSet (x : Fin d) (A : Finset ι) (s : ℝ) (u : WaveFn ι d) :
    ∀ᵐ r : Positions ι d, translateSet x A s u r = u (moveSet x A s r) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_moveSet x A s)

theorem translateSet_empty (x : Fin d) (s : ℝ) (u : WaveFn ι d) :
    translateSet x ∅ s u = u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translateSet x ∅ s u] with r h
  rw [h]
  congr 1
  ext q
  simp [moveSet]

omit [Fintype ι] in
theorem moveSet_insert (x : Fin d) {A : Finset ι} {j : ι} (hj : j ∉ A) (s : ℝ)
    (r : Positions ι d) : moveSet x (insert j A) s r = moveSet x A s (move (j, x) s r) := by
  ext ⟨i, a⟩
  simp only [moveSet, move, Pi.add_apply, Pi.single_apply, Prod.mk.injEq, Finset.mem_insert]
  by_cases hi : i = j
  · subst hi
    by_cases ha : a = x <;> simp [ha, hj]
  · simp [hi]

theorem translateSet_insert (x : Fin d) {A : Finset ι} {j : ι} (hj : j ∉ A) (s : ℝ)
    (u : WaveFn ι d) :
    translateSet x (insert j A) s u = translate (j, x) s (translateSet x A s u) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translateSet x (insert j A) s u,
    coeFn_translate (j, x) s (translateSet x A s u),
    (measurePreserving_move (j, x) s).quasiMeasurePreserving.ae (coeFn_translateSet x A s u)]
    with r h1 h2 h3
  rw [h1, h2, h3, moveSet_insert x hj]

theorem translate_translateSet (p : ι × Fin d) (t : ℝ) (x : Fin d) (A : Finset ι) (s : ℝ)
    (u : WaveFn ι d) :
    translate p t (translateSet x A s u) = translateSet x A s (translate p t u) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translate p t (translateSet x A s u),
    (measurePreserving_move p t).quasiMeasurePreserving.ae (coeFn_translateSet x A s u),
    coeFn_translateSet x A s (translate p t u),
    (measurePreserving_moveSet x A s).quasiMeasurePreserving.ae (coeFn_translate p t u)]
    with r h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  congr 1
  exact add_right_comm _ _ _

theorem translateSet_neg (x : Fin d) (A : Finset ι) (s : ℝ) (u : WaveFn ι d) :
    translateSet x A s (translateSet x A (-s) u) = u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translateSet x A s (translateSet x A (-s) u),
    (measurePreserving_moveSet x A s).quasiMeasurePreserving.ae (coeFn_translateSet x A (-s) u)]
    with r h1 h2
  rw [h1, h2]
  congr 1
  ext q
  simp only [moveSet, Pi.add_apply]
  split_ifs <;> simp

theorem exchange_translateSet (σ : Equiv.Perm ι) (x : Fin d) (s : ℝ) (u : WaveFn ι d) :
    exchange σ (translateSet x Finset.univ s u) = translateSet x Finset.univ s (exchange σ u) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_exchange σ (translateSet x Finset.univ s u),
    (measurePreserving_exchange σ).quasiMeasurePreserving.ae (coeFn_translateSet x Finset.univ s u),
    coeFn_translateSet x Finset.univ s (exchange σ u),
    (measurePreserving_moveSet x Finset.univ s).quasiMeasurePreserving.ae (coeFn_exchange σ u)]
    with r h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  congr 1
  ext q
  simp [moveSet]

theorem HasPartial.translateSet {p : ι × Fin d} {u v : WaveFn ι d} (h : HasPartial p u v)
    (x : Fin d) (A : Finset ι) (s : ℝ) :
    HasPartial p (MazurDual.translateSet x A s u) (MazurDual.translateSet x A s v) := by
  refine (((MazurDual.translateSet x A s).continuous.tendsto v).comp h).congr fun t => ?_
  rw [Function.comp_apply, map_smul, map_sub, translate_translateSet]

/-- Translations by a small distance are strongly continuous. -/
theorem tendsto_translate (p : ι × Fin d) {w : ℝ → WaveFn ι d} {w₀ : WaveFn ι d}
    (h : Tendsto w (𝓝[≠] 0) (𝓝 w₀)) :
    Tendsto (fun s => translate p s (w s)) (𝓝[≠] 0) (𝓝 w₀) := by
  let K : C(ℝ × Positions ι d, Positions ι d) := ⟨fun q => move p q.1 q.2, continuous_move p⟩
  have hK : Tendsto K.curry (𝓝[≠] 0) (𝓝 (K.curry 0)) :=
    (K.curry.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 := h.compMeasurePreservingLp hK (fun s => measurePreserving_move p s)
    (measurePreserving_move p 0) (by norm_num)
  have h2 : Lp.compMeasurePreserving (K.curry 0) (measurePreserving_move p 0) w₀ = w₀ :=
    translate_zero p w₀
  rw [h2] at h1
  exact h1

/-- The derivative of a common translation is the sum of the partial derivatives. -/
theorem tendsto_translateSet (x : Fin d) (A : Finset ι) {u : WaveFn ι d} {v : ι → WaveFn ι d}
    (h : ∀ j ∈ A, HasPartial (j, x) u (v j)) :
    Tendsto (fun s : ℝ => (s : ℂ)⁻¹ • (translateSet x A s u - u)) (𝓝[≠] 0)
      (𝓝 (∑ j ∈ A, v j)) := by
  induction A using Finset.induction_on with
  | empty =>
    simp only [translateSet_empty, sub_self, smul_zero, Finset.sum_empty]
    exact tendsto_const_nhds
  | insert j A hj ih =>
    rw [Finset.sum_insert hj, add_comm]
    have h1 := tendsto_translate (j, x) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h2 := h j (Finset.mem_insert_self j A)
    refine (h1.add h2).congr fun s => ?_
    rw [translateSet_insert x hj, map_smul, map_sub, ← smul_add]
    congr 1
    abel

namespace Continuum

variable {S : Continuum ι d}

/-- There are wave functions with every exchange sign, so an eigenbasis is not empty. -/
theorem nonempty_index {θ : ℝ} {κ : Type} (e : S.FormEigenBasis θ κ) : Nonempty κ := by
  by_contra hκ
  rw [not_nonempty_iff] at hκ
  let k : ι × Fin d → ℤ := fun p => if p.2 = S.x then ((Fintype.equivFin ι p.1 : ℕ) : ℤ) else 0
  have hk : ∀ σ : Equiv.Perm ι, (fun p : ι × Fin d => k (σ p.1, p.2)) = k → σ = 1 := by
    intro σ h
    ext j
    have h1 := congrFun h (j, S.x)
    simp only [k, ite_true, Nat.cast_inj, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq] at h1
    simpa using h1
  let w : sector ι d S.ε := ⟨symmetrize S.ε (planeWave ι d k), symmetrize_mem_sector _ _⟩
  have hw : w = 0 := by
    apply e.state.repr.injective
    ext n
    exact hκ.elim n
  have h1 := coeff_symmetrize S.ε hk
  have h2 : symmetrize S.ε (planeWave ι d k) = 0 := congrArg Subtype.val hw
  rw [h2, coeff, inner_zero_right] at h1
  exact zero_ne_one h1

theorem translateSet_mem_domain (s : ℝ) {u : WaveFn ι d} (hu : u ∈ S.domain) :
    translateSet S.x Finset.univ s u ∈ S.domain := by
  refine ⟨fun p => ?_, fun σ => ?_⟩
  · obtain ⟨v, hv⟩ := hu.1 p
    exact ⟨_, hv.translateSet S.x Finset.univ s⟩
  · rw [exchange_translateSet, hu.2 σ, map_smul]

theorem momentum_translateSet (s : ℝ) (p : ι × Fin d) {u : WaveFn ι d} (hu : u ∈ sobolev ι d) :
    S.momentum 0 p (translateSet S.x Finset.univ s u) =
      translateSet S.x Finset.univ s (S.momentum 0 p u) := by
  rw [momentum_zero, momentum_zero, map_smul,
    ((hasPartial_partialDeriv hu p).translateSet S.x Finset.univ s).partialDeriv_eq]

theorem potential_translateSet (hinv : S.IsTranslationInvariant) (s : ℝ) (u v : WaveFn ι d) :
    S.potential (translateSet S.x Finset.univ s u) (translateSet S.x Finset.univ s v) =
      S.potential u v := by
  rw [potential, potential, ← integral_add_right_eq_self
    (fun r : Positions ι d => (S.W r : ℂ) * (starRingEnd ℂ (u r) * v r))
    (fun q : ι × Fin d => if q.1 ∈ Finset.univ ∧ q.2 = S.x then (s : UnitAddCircle) else 0)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_translateSet S.x Finset.univ s u, coeFn_translateSet S.x Finset.univ s v]
    with r h1 h2
  have h3 : S.W (r + fun q : ι × Fin d =>
      if q.1 ∈ Finset.univ ∧ q.2 = S.x then (s : UnitAddCircle) else 0) = S.W r := by
    rw [← hinv s r]
    congr 1
    ext q
    simp
  rw [h1, h2, h3]
  rfl

/-- A common translation leaves the form unchanged. -/
theorem energyForm_translateSet (hinv : S.IsTranslationInvariant) (s : ℝ) {u v : WaveFn ι d}
    (hu : u ∈ S.domain) (hv : v ∈ S.domain) :
    S.energyForm 0 (translateSet S.x Finset.univ s u) (translateSet S.x Finset.univ s v) =
      S.energyForm 0 u v := by
  rw [energyForm, energyForm, potential_translateSet hinv, kinetic, kinetic]
  simp only [momentum_translateSet s _ hu.1, momentum_translateSet s _ hv.1,
    LinearIsometry.inner_map_map]

/-- A common translation does not connect different energies. -/
theorem inner_translateSet_eq_zero (hinv : S.IsTranslationInvariant) {κ : Type}
    (e : S.FormEigenBasis 0 κ) {n k : κ} (h : e.energy n ≠ e.energy k) (s : ℝ) :
    ⟪(e.state n : WaveFn ι d), translateSet S.x Finset.univ s (e.state k)⟫_ℂ = 0 := by
  have hn := e.mem_domain n
  have hk := e.mem_domain k
  have h1 := e.eigen n _ (translateSet_mem_domain s hk)
  have h2 := e.eigen k _ (translateSet_mem_domain (-s) hn)
  have h3 := energyForm_translateSet hinv s (translateSet_mem_domain (-s) hn) hk
  have h5 : ⟪translateSet S.x Finset.univ (-s) (e.state n), (e.state k : WaveFn ι d)⟫_ℂ =
      ⟪(e.state n : WaveFn ι d), translateSet S.x Finset.univ s (e.state k)⟫_ℂ := by
    rw [← (translateSet S.x Finset.univ s).inner_map_map (translateSet S.x Finset.univ (-s) _),
      translateSet_neg]
  rw [translateSet_neg, h1, ← energyForm_symm, h2, map_mul, Complex.conj_ofReal, inner_conj_symm,
    h5] at h3
  have h4 : ((e.energy n : ℂ) - e.energy k) *
      ⟪(e.state n : WaveFn ι d), translateSet S.x Finset.univ s (e.state k)⟫_ℂ = 0 := by
    rw [sub_mul, h3, sub_self]
  refine (mul_eq_zero.1 h4).resolve_left ?_
  rw [← Complex.ofReal_sub]
  exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 h)

set_option linter.unusedVariables false in
/-- Without external forces in the direction `x` the current has no matrix elements between
different energies. -/
theorem currentElem_eq_zero (hS : S.IsAdmissible) (hinv : S.IsTranslationInvariant) {κ : Type}
    (e : S.FormEigenBasis 0 κ) {n k : κ} (h : e.energy n ≠ e.energy k) : e.currentElem n k = 0 := by
  have h0 : ⟪(e.state n : WaveFn ι d), (e.state k : WaveFn ι d)⟫_ℂ = 0 := by
    have h1 := e.state.orthonormal.inner_eq_zero fun hnk : n = k => h (congrArg e.energy hnk)
    rwa [Submodule.coe_inner] at h1
  have hlim := tendsto_translateSet S.x Finset.univ (u := (e.state k : WaveFn ι d))
    (v := fun j => partialDeriv (j, S.x) (e.state k))
    fun j _ => hasPartial_partialDeriv (e.mem_domain k).1 (j, S.x)
  have h1 : ⟪(e.state n : WaveFn ι d), ∑ j, partialDeriv (j, S.x) (e.state k)⟫_ℂ = 0 := by
    refine tendsto_nhds_unique (Tendsto.inner tendsto_const_nhds hlim)
      (tendsto_const_nhds.congr fun s => ?_)
    rw [inner_smul_right, inner_sub_right, inner_translateSet_eq_zero hinv e h, h0, sub_zero,
      mul_zero]
  rw [FormEigenBasis.currentElem, currentOp]
  simp only [momentum_zero]
  rw [← Finset.smul_sum, inner_smul_right, inner_smul_right, h1, mul_zero, mul_zero]

end Continuum

end MazurDual
