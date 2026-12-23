/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Theorem3Form
public import MazurDual.Theorem3Fourier
public import MazurDual.Theorem3Range

/-!
# Theorem 3: transverse wavevectors and the thermodynamic limit
-/

@[expose] public section

open Matrix Filter Topology
open scoped ComplexOrder

namespace MazurDual

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {κ : Type} [Fintype κ]
  [DecidableEq κ]

omit [DecidableEq n] [Nonempty n] in
theorem I_smul_lie_I_smul (A B : Matrix n n ℂ) :
    Complex.I • ⁅Complex.I • B, A⁆ = ⁅A, B⁆ := by
  rw [Ring.lie_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul, Complex.I_mul_I,
    neg_one_smul, neg_sub, Ring.lie_def]

omit [Nonempty n] [Fintype κ] [DecidableEq κ] in
/-- The vector `b(q)` consists of inner products of `i [H, O μ(q)]` with the current. -/
theorem transverseVec_eq_bkm {d : ℕ} {L : Fin d → ℕ} [∀ a, NeZero (L a)] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (j : Torus L → Matrix n n ℂ) {o : κ → Torus L → Matrix n n ℂ}
    (ho : ∀ μ r, (o μ r).IsHermitian) (V β : ℝ) (q : Fin d → ℝ) :
    transverseVec V (gibbs β H) j o q = fun μ =>
      bkm V β H (Complex.I • ⁅H, fourierOp q (o μ)⁆) (centered β H (fourierOp q j)) := by
  funext μ
  rw [transverseVec, (EigenBasis.ofHermitian hH).bkm_lie_left, fourierOp_conjTranspose q (ho μ),
    centered, lie_sub_smul_one]

omit [Nonempty n] [Fintype κ] [DecidableEq κ] in
/-- The matrix `M(q)` is the matrix of inner products of the operators `i [H, O μ(q)]`. -/
theorem transverseGram_eq_bkm {d : ℕ} {L : Fin d → ℕ} [∀ a, NeZero (L a)] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {o : κ → Torus L → Matrix n n ℂ}
    (ho : ∀ μ r, (o μ r).IsHermitian) (V β : ℝ) (q : Fin d → ℝ) :
    transverseGram V (gibbs β H) H o q = of fun μ ν =>
      bkm V β H (Complex.I • ⁅H, fourierOp q (o μ)⁆) (Complex.I • ⁅H, fourierOp q (o ν)⁆) := by
  ext μ ν
  rw [transverseGram, of_apply, of_apply, (EigenBasis.ofHermitian hH).bkm_lie_left,
    fourierOp_conjTranspose q (ho μ), I_smul_lie_I_smul]

/-- **Theorem 3, item 1.** In finite volume and for every wavevector `q`, the matrix `M(q)` is
positive semidefinite, `b(q)` lies in its range, and the Schur complement and every trial vector
bound the transverse response from above. -/
theorem theorem_3_finite {d : ℕ} {L : Fin d → ℕ} [∀ a, NeZero (L a)] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (K : Matrix n n ℂ) {j : Torus L → Matrix n n ℂ}
    (hj : ∀ r, (j r).IsHermitian) {o : κ → Torus L → Matrix n n ℂ}
    (ho : ∀ μ r, (o μ r).IsHermitian) {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) (q : Fin d → ℝ)
    {b : κ → ℂ} (hb : b = transverseVec V (gibbs β H) j o q)
    {M : Matrix κ κ ℂ} (hM : M = transverseGram V (gibbs β H) H o q) :
    (transverseKernel V β H j q).im = 0 ∧ M.PosSemidef ∧ b ∈ Set.range M.mulVec ∧
    V⁻¹ * (expect (gibbs β H) K).re - (transverseKernel V β H j q).re ≤
      V⁻¹ * (expect (gibbs β H) K).re - (star b ⬝ᵥ pinv M *ᵥ b).re ∧
    ∀ c : κ → ℂ, V⁻¹ * (expect (gibbs β H) K).re - (star b ⬝ᵥ pinv M *ᵥ b).re ≤
      V⁻¹ * (expect (gibbs β H) K).re - 2 * (star c ⬝ᵥ b).re + (star c ⬝ᵥ M *ᵥ c).re := by
  subst hb hM
  rw [transverseVec_eq_bkm hH j ho, transverseGram_eq_bkm hH ho, transverseKernel]
  exact (EigenBasis.ofHermitian hH).bkm_schur hV hβ (centered β H (fourierOp q j))
    (fun μ => Complex.I • ⁅H, fourierOp q (o μ)⁆) _

/-! ## The limit of large volume -/

/-- A pointwise limit of functions with a common modulus of continuity at `0` is continuous
there. -/
theorem tendsto_of_modulus {P : Set ℝ} {f : ℕ → ℝ → ℂ} {F : ℝ → ℂ} {φ : ℝ → ℝ} {q : ℝ → ℕ → ℝ}
    (hq : ∀ t ∈ P, Tendsto (q t) atTop (𝓝 t)) (hq0 : ∀ m, q 0 m = 0)
    (hf : ∀ t ∈ insert 0 P, Tendsto (fun m => f m (q t m)) atTop (𝓝 (F t)))
    (hφc : Continuous φ) (hφ : φ 0 = 0)
    (h : ∀ t ∈ P, ∀ᶠ m in atTop, ‖f m (q t m) - f m 0‖ ≤ φ (q t m)) :
    Tendsto F (𝓝[P \ {0}] 0) (𝓝 (F 0)) := by
  have hf0 : Tendsto (fun m => f m 0) atTop (𝓝 (F 0)) := by
    simpa only [hq0] using hf 0 (Or.inl rfl)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_
    ((hφc.tendsto' 0 0 hφ).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact le_of_tendsto_of_tendsto ((hf t (Or.inr ht.1)).sub hf0).norm
    ((hφc.tendsto t).comp (hq t ht.1)) (h t ht.1)

theorem continuous_phaseModulus {d : ℕ} (y : Fin d) {g : (Fin d → ℤ) → ℝ} (hg : Summable g) :
    Continuous (phaseModulus y g) := by
  refine continuous_tsum (fun z => by fun_prop) (hg.abs.mul_left 2) fun z t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_norm, abs_abs]
  exact mul_le_mul_of_nonneg_right (norm_phase_sub_one_le _) (abs_nonneg _)

theorem phaseModulus_zero {d : ℕ} (y : Fin d) (g : (Fin d → ℤ) → ℝ) : phaseModulus y g 0 = 0 := by
  simp [phaseModulus]

namespace LatticeSystem

variable {d : ℕ} (S : LatticeSystem d κ)

omit [Fintype κ] [DecidableEq κ] in
theorem norm_transverseVec_sub_le (y : Fin d) {g : (Fin d → ℤ) → ℝ} (hg : Summable g)
    {ρ : Matrix S.n S.n ℂ} {μ : κ}
    (h : ∀ r r', ‖expect ρ ⁅S.j r, S.o μ r'⁆‖ ≤ g (S.displacement r r')) {t : ℝ} {z : ℤ}
    (hz : t * S.L y = 2 * Real.pi * z) :
    ‖transverseVec S.volume ρ S.j S.o (Pi.single y t) μ -
      transverseVec S.volume ρ S.j S.o (Pi.single y 0) μ‖ ≤ phaseModulus y g t := by
  refine le_trans (le_of_eq ?_) (S.norm_correlator_sub_le y hg h hz)
  rw [transverseVec, transverseVec, expect_smul, expect_smul, mul_left_comm, mul_left_comm _ _
    (expect ρ ⁅fourierOp (Pi.single y 0) S.j, _⁆), ← mul_sub, norm_mul, Complex.norm_I, one_mul]

omit [Fintype κ] [DecidableEq κ] in
theorem transverseGram_single (y : Fin d) (V : ℝ) (ρ : Matrix S.n S.n ℂ) (t : ℝ) (μ ν : κ) :
    transverseGram V ρ S.H S.o (Pi.single y t) μ ν =
      (V : ℂ)⁻¹ * expect ρ ⁅fourierOp (Pi.single y (-t)) (S.o μ),
        fourierOp (-Pi.single y (-t)) fun r => ⁅S.H, S.o ν r⁆⁆ := by
  rw [transverseGram, of_apply, lie_fourierOp, Pi.single_neg, neg_neg]

omit [Fintype κ] [DecidableEq κ] in
theorem norm_transverseGram_sub_le (y : Fin d) {g : (Fin d → ℤ) → ℝ} (hg : Summable g)
    {ρ : Matrix S.n S.n ℂ} {μ ν : κ}
    (h : ∀ r r', ‖expect ρ ⁅S.o μ r, ⁅S.H, S.o ν r'⁆⁆‖ ≤ g (S.displacement r r')) {t : ℝ} {z : ℤ}
    (hz : t * S.L y = 2 * Real.pi * z) :
    ‖transverseGram S.volume ρ S.H S.o (Pi.single y t) μ ν -
      transverseGram S.volume ρ S.H S.o (Pi.single y 0) μ ν‖ ≤ phaseModulus y g (-t) := by
  have hz' : -t * S.L y = 2 * Real.pi * ((-z : ℤ) : ℝ) := by
    push_cast
    linear_combination -hz
  rw [transverseGram_single, transverseGram_single, neg_zero]
  exact S.norm_correlator_sub_le y hg h hz'

omit [Fintype κ] [DecidableEq κ] in
theorem fourierOp_zero_isHermitian {a : Torus S.L → Matrix S.n S.n ℂ}
    (ha : ∀ r, (a r).IsHermitian) : (fourierOp 0 a).IsHermitian := by
  rw [IsHermitian, fourierOp_conjTranspose 0 ha, neg_zero]

omit [Fintype κ] [DecidableEq κ] in
/-- At wavevector zero the vector `b` is real. -/
theorem transverseVec_zero_im (V β : ℝ) (μ : κ) :
    (transverseVec V (gibbs β S.H) S.j S.o 0 μ).im = 0 := by
  rw [transverseVec, neg_zero, ← expect_real (gibbs_isHermitian S.isHermitian_H β)
    (isHermitian_I_smul_lie (S.fourierOp_zero_isHermitian S.isHermitian_j)
      (S.fourierOp_zero_isHermitian (S.isHermitian_o μ))), ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_im]

omit [Fintype κ] [DecidableEq κ] in
/-- At wavevector zero the matrix `M` is real. -/
theorem transverseGram_zero_im (V β : ℝ) (μ ν : κ) :
    (transverseGram V (gibbs β S.H) S.H S.o 0 μ ν).im = 0 := by
  rw [transverseGram, of_apply, neg_zero, ← expect_real (gibbs_isHermitian S.isHermitian_H β)
    (isHermitian_lie_lie (S.fourierOp_zero_isHermitian (S.isHermitian_o μ)) S.isHermitian_H
      (S.fourierOp_zero_isHermitian (S.isHermitian_o ν))), ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_im]

end LatticeSystem

omit [DecidableEq κ] in
/-- The trial bound depends continuously on its coefficients. -/
theorem tendsto_trial {ι : Type*} {l : Filter ι} (c : κ → ℂ) {a : ι → ℝ} {a₀ : ℝ}
    {b : ι → κ → ℂ} {b₀ : κ → ℂ} {M : ι → Matrix κ κ ℂ} {M₀ : Matrix κ κ ℂ}
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) (hM : Tendsto M l (𝓝 M₀)) :
    Tendsto (fun x => a x - 2 * (star c ⬝ᵥ b x).re + (star c ⬝ᵥ M x *ᵥ c).re) l
      (𝓝 (a₀ - 2 * (star c ⬝ᵥ b₀).re + (star c ⬝ᵥ M₀ *ᵥ c).re)) := by
  have h1 : Continuous fun b : κ → ℂ => (star c ⬝ᵥ b).re :=
    Complex.continuous_re.comp (continuous_const.dotProduct continuous_id)
  have h2 : Continuous fun M : Matrix κ κ ℂ => (star c ⬝ᵥ M *ᵥ c).re :=
    Complex.continuous_re.comp
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
  exact (ha.sub (((h1.tendsto _).comp hb).const_mul 2)).add ((h2.tendsto _).comp hM)

omit [DecidableEq κ] in
theorem re_star_dotProduct (c : κ → ℝ) (b : κ → ℂ) :
    (star (fun μ => (c μ : ℂ)) ⬝ᵥ b).re = c ⬝ᵥ fun μ => (b μ).re := by
  simp [dotProduct]

omit [DecidableEq κ] in
theorem re_star_dotProduct_mulVec (c : κ → ℝ) (M : Matrix κ κ ℂ) :
    (star (fun μ => (c μ : ℂ)) ⬝ᵥ M *ᵥ fun μ => (c μ : ℂ)).re =
      c ⬝ᵥ (of fun μ ν => (M μ ν).re) *ᵥ c := by
  rw [re_star_dotProduct]
  congr 1
  funext μ
  simp [mulVec, dotProduct]

/-- **Theorem 3, item 2.** Consider a sequence of finite periodic lattices whose commutators
`[j(r), o(r')]` and `[o(r), [H, o(r')]]` have expectation values bounded by a fixed summable
function of the displacement. Let the limits of the kinetic term, of `b(q)`, `M(q)` and `Λ(q)` exist
along a set `P` of wavenumbers in the direction `y` that accumulates at `0`: each `t` in `P` is the
limit of wavenumbers `q t m` that are allowed on the lattice `m` for large `m`. If `D` is the limit
of `⟨K⟩ / V - Λ(q)` for `q → 0`, taken after the limit of large volume, then the Schur complement
bound with the limits of `b(0)` and `M(0)` holds for `D`. -/
theorem theorem_3_limit {d : ℕ} (y : Fin d) (S : ℕ → LatticeSystem d κ) {β : ℝ} (hβ : 0 < β)
    {g : (Fin d → ℤ) → ℝ} (hS : LatticeSystem.HasSummableBound S β g)
    {P : Set ℝ} (hP : (𝓝[P \ {0}] (0 : ℝ)).NeBot)
    {q : ℝ → ℕ → ℝ} (hq : ∀ t ∈ P, Tendsto (q t) atTop (𝓝 t)) (hq0 : ∀ m, q 0 m = 0)
    (hallowed : ∀ t ∈ P, ∀ᶠ m in atTop, ∃ z : ℤ, q t m * (S m).L y = 2 * Real.pi * z)
    {k : ℝ} {b : ℝ → κ → ℂ} {M : ℝ → Matrix κ κ ℂ} {Λ : ℝ → ℝ} {D : ℝ}
    (hk : Tendsto (fun m => (S m).volume⁻¹ * (expect (gibbs β (S m).H) (S m).K).re) atTop (𝓝 k))
    (hb : ∀ t ∈ insert 0 P, Tendsto (fun m => transverseVec (S m).volume (gibbs β (S m).H)
      (S m).j (S m).o (Pi.single y (q t m))) atTop (𝓝 (b t)))
    (hM : ∀ t ∈ insert 0 P, Tendsto (fun m => transverseGram (S m).volume (gibbs β (S m).H)
      (S m).H (S m).o (Pi.single y (q t m))) atTop (𝓝 (M t)))
    (hΛ : ∀ t ∈ P \ {0}, Tendsto (fun m => (transverseKernel (S m).volume β (S m).H (S m).j
      (Pi.single y (q t m))).re) atTop (𝓝 (Λ t)))
    (hD : Tendsto (fun t => k - Λ t) (𝓝[P \ {0}] 0) (𝓝 D)) :
    ∃ (b₀ : κ → ℝ) (M₀ : Matrix κ κ ℝ), (∀ μ, b 0 μ = b₀ μ) ∧ (∀ μ ν, M 0 μ ν = M₀ μ ν) ∧
      M₀.PosSemidef ∧ b₀ ∈ Set.range M₀.mulVec ∧ D ≤ k - b₀ ⬝ᵥ pinv M₀ *ᵥ b₀ := by
  obtain ⟨hg, hj, ho⟩ := hS
  have hfin : ∀ m t, _ := fun m t => theorem_3_finite (S m).isHermitian_H (S m).K
    (S m).isHermitian_j (S m).isHermitian_o (S m).volume_pos hβ (Pi.single y t) rfl rfl
  -- continuity of the limits at `0`
  have hb0 : Tendsto b (𝓝[P \ {0}] 0) (𝓝 (b 0)) := by
    refine tendsto_pi_nhds.2 fun μ => tendsto_of_modulus
      (f := fun m t => transverseVec (S m).volume (gibbs β (S m).H) (S m).j (S m).o
        (Pi.single y t) μ) hq hq0 (fun t ht => tendsto_pi_nhds.1 (hb t ht) μ)
            (continuous_phaseModulus y hg) (phaseModulus_zero y g) fun t ht => ?_
    filter_upwards [hallowed t ht] with m hm
    obtain ⟨z, hz⟩ := hm
    exact (S m).norm_transverseVec_sub_le y hg (hj m μ) hz
  have hentry : ∀ t ∈ insert 0 P, ∀ μ ν, Tendsto (fun m => transverseGram (S m).volume
      (gibbs β (S m).H) (S m).H (S m).o (Pi.single y (q t m)) μ ν) atTop (𝓝 (M t μ ν)) :=
    fun t ht μ ν => ((continuous_id.matrix_elem μ ν).tendsto (M t)).comp (hM t ht)
  have hM0 : Tendsto M (𝓝[P \ {0}] 0) (𝓝 (M 0)) := by
    refine tendsto_pi_nhds.2 fun μ => tendsto_pi_nhds.2 fun ν => tendsto_of_modulus
      (f := fun m t => transverseGram (S m).volume (gibbs β (S m).H) (S m).H (S m).o
        (Pi.single y t) μ ν) hq hq0 (fun t ht => hentry t ht μ ν)
      ((continuous_phaseModulus y hg).comp continuous_neg)
      (by rw [Function.comp_apply, neg_zero, phaseModulus_zero]) fun t ht => ?_
    filter_upwards [hallowed t ht] with m hm
    obtain ⟨z, hz⟩ := hm
    exact (S m).norm_transverseGram_sub_le y hg (ho m μ ν) hz
  -- the trial bound for the limit
  have htrial : ∀ c : κ → ℂ,
      D ≤ k - 2 * (star c ⬝ᵥ b 0).re + (star c ⬝ᵥ M 0 *ᵥ c).re := by
    intro c
    refine le_of_tendsto_of_tendsto hD (tendsto_trial c tendsto_const_nhds hb0 hM0) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine le_of_tendsto_of_tendsto' (hk.sub (hΛ t ht))
      (tendsto_trial c hk (hb t (Or.inr ht.1)) (hM t (Or.inr ht.1))) fun m => ?_
    exact (hfin m (q t m)).2.2.2.1.trans ((hfin m (q t m)).2.2.2.2 c)
  -- at `0` the limits are real, and `M 0` is positive semidefinite
  have hbr : ∀ μ, b 0 μ = ((b 0 μ).re : ℂ) := by
    intro μ
    have h1 := (Complex.continuous_im.tendsto _).comp
      (tendsto_pi_nhds.1 (hb 0 (Set.mem_insert 0 P)) μ)
    have h2 : (b 0 μ).im = 0 := by
      refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun m => ?_)
      rw [Function.comp_apply, hq0, Pi.single_zero, (S m).transverseVec_zero_im]
    exact Complex.ext rfl (by rw [h2, Complex.ofReal_im])
  have hMr : ∀ μ ν, M 0 μ ν = ((M 0 μ ν).re : ℂ) := by
    intro μ ν
    have h1 := (Complex.continuous_im.tendsto _).comp (hentry 0 (Set.mem_insert 0 P) μ ν)
    have h2 : (M 0 μ ν).im = 0 := by
      refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun m => ?_)
      rw [Function.comp_apply, hq0, Pi.single_zero, (S m).transverseGram_zero_im]
    exact Complex.ext rfl (by rw [h2, Complex.ofReal_im])
  have hMs : ∀ μ ν, (M 0 ν μ).re = (M 0 μ ν).re := by
    intro μ ν
    refine tendsto_nhds_unique
      ((Complex.continuous_re.tendsto _).comp (hentry 0 (Set.mem_insert 0 P) ν μ))
      (((Complex.continuous_re.tendsto _).comp (hentry 0 (Set.mem_insert 0 P) μ ν)).congr
        fun m => ?_)
    have h1 := congrArg Complex.re ((hfin m (q 0 m)).2.1.isHermitian.apply ν μ)
    rwa [RCLike.star_def, Complex.conj_re] at h1
  have hMn : ∀ c : κ → ℂ, 0 ≤ (star c ⬝ᵥ M 0 *ᵥ c).re := by
    intro c
    have h1 := tendsto_trial c tendsto_const_nhds tendsto_const_nhds
      (hM 0 (Set.mem_insert 0 P)) (a₀ := 0) (b₀ := 0)
    simp only [dotProduct_zero, Complex.zero_re, mul_zero, sub_zero, zero_add] at h1
    exact ge_of_tendsto' h1 fun m =>
      (Complex.le_def.1 ((hfin m (q 0 m)).2.1.dotProduct_mulVec_nonneg c)).1
  have hpos : (of fun μ ν => (M 0 μ ν).re : Matrix κ κ ℝ).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c => ?_
    · ext μ ν
      exact hMs μ ν
    · rw [star_trivial, ← re_star_dotProduct_mulVec]
      exact hMn _
  have hmin := pinv_form_le hpos.isHermitian (b := fun μ => (b 0 μ).re) (a := k - D) fun c => by
    have h1 := htrial fun μ => (c μ : ℂ)
    rw [re_star_dotProduct, re_star_dotProduct_mulVec] at h1
    rw [star_trivial, RCLike.re_to_real, RCLike.re_to_real]
    linarith
  refine ⟨fun μ => (b 0 μ).re, of fun μ ν => (M 0 μ ν).re, hbr, hMr, hpos, ⟨_, hmin.1⟩, ?_⟩
  have h1 := hmin.2
  rw [star_trivial, RCLike.re_to_real] at h1
  linarith

namespace LatticeSystem

variable {d : ℕ} (S : LatticeSystem d κ)

omit [Fintype κ] [DecidableEq κ] in
/-- Two balls that are not disjoint have centres with a small displacement. -/
theorem abs_displacement_le_of_ball {r r' : Torus S.L} {R : ℕ}
    (h : ¬ Disjoint (S.ball r R) (S.ball r' R)) (a : Fin d) : |S.displacement r r' a| ≤ 2 * R := by
  obtain ⟨s, h1, h2⟩ := Set.not_disjoint_iff.1 h
  have h3 := S.abs_displacement_le r r' s a
  have h4 := h1 a
  have h5 := h2 a
  rw [S.abs_displacement_comm s r] at h4
  linarith

omit [Fintype κ] [DecidableEq κ] in
/-- If a term `h(s)` of the Hamiltonian does not commute with `o(r')`, and `o(r)` does not commute
with their commutator, then `s` is near `r'`, and `r` is not far from `r'`. -/
theorem lie_lie_eq_zero {R : ℕ} {𝒜 : Set (Torus S.L) → Subalgebra ℂ (Matrix S.n S.n ℂ)}
    (hmono : ∀ X Y, X ⊆ Y → 𝒜 X ≤ 𝒜 Y)
    (hcomm : ∀ X Y, Disjoint X Y → ∀ A ∈ 𝒜 X, ∀ A' ∈ 𝒜 Y, Commute A A')
    {r s r' : Torus S.L} {A h A' : Matrix S.n S.n ℂ} (hA : A ∈ 𝒜 (S.ball r R))
    (hh : h ∈ 𝒜 (S.ball s R)) (hA' : A' ∈ 𝒜 (S.ball r' R))
    (hfar : ¬ ((∀ a, |S.displacement r' s a| ≤ ((2 * R : ℕ) : ℤ)) ∧
      ∀ a, |S.displacement r r' a| ≤ 4 * R)) : ⁅A, ⁅h, A'⁆⁆ = 0 := by
  by_cases h1 : Disjoint (S.ball s R) (S.ball r' R)
  · rw [commute_iff_lie_eq.1 (hcomm _ _ h1 _ hh _ hA'), Ring.lie_def, mul_zero, zero_mul, sub_zero]
  have h2 := S.abs_displacement_le_of_ball h1
  have h3 : ¬ ∀ a, |S.displacement r r' a| ≤ 4 * R := by
    refine fun h => hfar ⟨fun a => ?_, h⟩
    rw [S.abs_displacement_comm]
    push_cast
    exact h2 a
  refine commute_iff_lie_eq.1 (hcomm (S.ball r R) (S.ball s R ∪ S.ball r' R) ?_ _ hA _ ?_)
  · rw [Set.disjoint_union_right]
    constructor <;> by_contra h4 <;> refine h3 fun a => ?_
    · have h5 := S.abs_displacement_le_of_ball h4 a
      linarith [S.abs_displacement_le r r' s a, h2 a]
    · linarith [S.abs_displacement_le_of_ball h4 a, Nat.cast_nonneg (α := ℤ) R]
  · have h4 := hmono _ (S.ball s R ∪ S.ball r' R) Set.subset_union_left hh
    have h5 := hmono _ (S.ball s R ∪ S.ball r' R) Set.subset_union_right hA'
    rw [Ring.lie_def]
    exact sub_mem (mul_mem h4 h5) (mul_mem h5 h4)

open scoped Matrix.Norms.L2Operator in
omit [Fintype κ] [DecidableEq κ] in
/-- The double commutator with a Hamiltonian of finite range is bounded, and it vanishes at large
displacement. -/
theorem norm_lie_lie_le {R : ℕ} {B : ℝ}
    {𝒜 : Set (Torus S.L) → Subalgebra ℂ (Matrix S.n S.n ℂ)}
    (hmono : ∀ X Y, X ⊆ Y → 𝒜 X ≤ 𝒜 Y)
    (hcomm : ∀ X Y, Disjoint X Y → ∀ A ∈ 𝒜 X, ∀ A' ∈ 𝒜 Y, Commute A A')
    {h : Torus S.L → Matrix S.n S.n ℂ} (hH : S.H = ∑ r, h r)
    (hh : ∀ r, h r ∈ 𝒜 (S.ball r R) ∧ ‖h r‖ ≤ B)
    {r r' : Torus S.L} {A A' : Matrix S.n S.n ℂ} (hA : A ∈ 𝒜 (S.ball r R) ∧ ‖A‖ ≤ B)
    (hA' : A' ∈ 𝒜 (S.ball r' R) ∧ ‖A'‖ ≤ B) :
    ‖⁅A, ⁅S.H, A'⁆⁆‖ ≤ if ∀ a, |S.displacement r r' a| ≤ 4 * R then
      ((2 * (2 * R) + 1) ^ d : ℕ) * (4 * B ^ 3) else 0 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hA.2
  have hsum : ⁅A, ⁅S.H, A'⁆⁆ = ∑ s, ⁅A, ⁅h s, A'⁆⁆ := by
    have h1 : ⁅S.H, A'⁆ = ∑ s, ⁅h s, A'⁆ := by
      rw [hH]
      simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
    rw [h1, Ring.lie_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    simp only [← Ring.lie_def]
  rw [hsum]
  split_ifs with hr
  · have hs : ∀ s, ‖⁅A, ⁅h s, A'⁆⁆‖ ≤
        if ∀ a, |S.displacement r' s a| ≤ ((2 * R : ℕ) : ℤ) then 4 * B ^ 3 else 0 := by
      intro s
      split_ifs with h1
      · have h2 : ‖⁅h s, A'⁆‖ ≤ 2 * (B * B) := (norm_lie_le_two_mul _ _).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul (hh s).2 hA'.2 (norm_nonneg _) hB) zero_le_two)
        calc _ ≤ 2 * (‖A‖ * ‖⁅h s, A'⁆‖) := norm_lie_le_two_mul _ _
          _ ≤ 2 * (B * (2 * (B * B))) := mul_le_mul_of_nonneg_left
              (mul_le_mul hA.2 h2 (norm_nonneg _) hB) zero_le_two
          _ = _ := by ring
      · rw [S.lie_lie_eq_zero hmono hcomm hA.1 (hh s).1 hA'.1 fun h => h1 h.1, norm_zero]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => hs s).trans ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (S.card_near_le r' (2 * R))) (by positivity)
  · rw [Finset.sum_eq_zero fun s _ =>
      S.lie_lie_eq_zero hmono hcomm hA.1 (hh s).1 hA'.1 fun h => hr h.2, norm_zero]

open scoped Matrix.Norms.L2Operator in
omit [Fintype κ] [DecidableEq κ] in
/-- The commutator of two local operators is bounded, and it vanishes at large displacement. -/
theorem norm_lie_le_ite {R : ℕ} {B : ℝ}
    {𝒜 : Set (Torus S.L) → Subalgebra ℂ (Matrix S.n S.n ℂ)}
    (hcomm : ∀ X Y, Disjoint X Y → ∀ A ∈ 𝒜 X, ∀ A' ∈ 𝒜 Y, Commute A A')
    {r r' : Torus S.L} {A A' : Matrix S.n S.n ℂ} (hA : A ∈ 𝒜 (S.ball r R) ∧ ‖A‖ ≤ B)
    (hA' : A' ∈ 𝒜 (S.ball r' R) ∧ ‖A'‖ ≤ B) :
    ‖⁅A, A'⁆‖ ≤ if ∀ a, |S.displacement r r' a| ≤ 4 * R then 2 * B ^ 2 else 0 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hA.2
  split_ifs with hr
  · rw [pow_two]
    exact (norm_lie_le_two_mul _ _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul hA.2 hA'.2 (norm_nonneg _) hB) zero_le_two)
  · have h1 : Disjoint (S.ball r R) (S.ball r' R) := by
      by_contra h2
      refine hr fun a => ?_
      linarith [S.abs_displacement_le_of_ball h2 a, Nat.cast_nonneg (α := ℤ) R]
    rw [commute_iff_lie_eq.1 (hcomm _ _ h1 _ hA.1 _ hA'.1), norm_zero]

end LatticeSystem

/-- A function that is constant on a box and zero outside is summable. -/
theorem summable_box {d : ℕ} (m : ℤ) (C : ℝ) :
    Summable fun z : Fin d → ℤ => if ∀ a, |z a| ≤ m then C else 0 := by
  refine summable_of_ne_finset_zero (s := Fintype.piFinset fun _ => Finset.Icc (-m) m)
    fun z hz => ite_eq_right fun h => hz ?_
  exact Fintype.mem_piFinset.2 fun a => Finset.mem_Icc.2 (abs_le.1 (h a))

set_option linter.unusedVariables false in
omit [Fintype κ] [DecidableEq κ] in
open scoped Matrix.Norms.L2Operator in
/-- **Finite range implies the summable bounds** of Theorem 3, for `β > 0`. The observables of a region form an
algebra `𝒜 X` that grows with the region, and observables of disjoint regions commute. For spins,
and for bosons with a bounded number of particles at each site, these are all operators of the
region, for fermions the ones of even parity. If the Hamiltonian is a sum of terms `h(r)`, and all
`h(r)`, `j(r)` and `o(r)` belong to balls of a fixed radius and are bounded by a fixed constant,
then the commutators are bounded by a fixed function of the displacement with finite support. -/
theorem theorem_3_finite_range {d : ℕ} (S : ℕ → LatticeSystem d κ) {β : ℝ} (hβ : 0 < β) (R : ℕ)
    (B : ℝ)
    (𝒜 : ∀ m, Set (Torus (S m).L) → Subalgebra ℂ (Matrix (S m).n (S m).n ℂ))
    (hmono : ∀ m X Y, X ⊆ Y → 𝒜 m X ≤ 𝒜 m Y)
    (hcomm : ∀ m X Y, Disjoint X Y → ∀ A ∈ 𝒜 m X, ∀ A' ∈ 𝒜 m Y, Commute A A')
    (h : ∀ m, Torus (S m).L → Matrix (S m).n (S m).n ℂ) (hH : ∀ m, (S m).H = ∑ r, h m r)
    (hh : ∀ m r, h m r ∈ 𝒜 m ((S m).ball r R) ∧ ‖h m r‖ ≤ B)
    (hj : ∀ m r, (S m).j r ∈ 𝒜 m ((S m).ball r R) ∧ ‖(S m).j r‖ ≤ B)
    (ho : ∀ m μ r, (S m).o μ r ∈ 𝒜 m ((S m).ball r R) ∧ ‖(S m).o μ r‖ ≤ B) :
    ∃ g, LatticeSystem.HasSummableBound S β g := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hh 0 0).2
  refine ⟨fun z => if ∀ a, |z a| ≤ 4 * (R : ℤ) then
    2 * B ^ 2 + ((2 * (2 * R) + 1) ^ d : ℕ) * (4 * B ^ 3) else 0, summable_box _ _, ?_, ?_⟩
  · intro m μ r r'
    refine (norm_expect_gibbs_le (S m).isHermitian_H β _).trans
      (((S m).norm_lie_le_ite (hcomm m) (hj m r) (ho m μ r')).trans ?_)
    dsimp only
    split_ifs
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_rfl
  · intro m μ ν r r'
    refine (norm_expect_gibbs_le (S m).isHermitian_H β _).trans
      (((S m).norm_lie_lie_le (hmono m) (hcomm m) (hH m) (hh m) (ho m μ r) (ho m ν r')).trans ?_)
    dsimp only
    split_ifs
    · exact le_add_of_nonneg_left (by positivity)
    · exact le_rfl

end MazurDual
