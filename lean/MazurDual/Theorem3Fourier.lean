/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Theorem2

/-!
# Fourier sums of local operators on a periodic lattice

Commutators of two Fourier sums are double sums over sites. At an allowed wavenumber the phase of a
pair of sites depends only on their displacement. This gives a bound for the change of the static
correlators with the wavenumber that does not depend on the lattice.
-/

@[expose] public section

open Matrix Filter Topology

namespace MazurDual

variable {n : Type*} [Fintype n] [DecidableEq n]

section Fourier

variable {d : ℕ} {L : Fin d → ℕ} [∀ a, NeZero (L a)]

omit [Fintype n] [DecidableEq n] in
/-- The adjoint of a Fourier sum of Hermitian operators is the sum at the opposite wavevector. -/
theorem fourierOp_conjTranspose (q : Fin d → ℝ) {a : Torus L → Matrix n n ℂ}
    (ha : ∀ r, (a r).IsHermitian) : (fourierOp q a)ᴴ = fourierOp (-q) a := by
  rw [fourierOp, conjTranspose_sum, fourierOp]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [conjTranspose_smul, (ha r).eq, RCLike.star_def, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib, Complex.ofReal_neg, mul_neg, neg_neg]

omit [DecidableEq n] in
theorem lie_fourierOp (H : Matrix n n ℂ) (q : Fin d → ℝ) (a : Torus L → Matrix n n ℂ) :
    ⁅H, fourierOp q a⁆ = fourierOp q fun r => ⁅H, a r⁆ := by
  simp only [fourierOp, Ring.lie_def, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, smul_sub, Finset.sum_sub_distrib]

omit [Fintype n] [DecidableEq n] in
theorem fourierOp_single (y : Fin d) (t : ℝ) (a : Torus L → Matrix n n ℂ) :
    fourierOp (Pi.single y t) a =
      ∑ r, Complex.exp (-Complex.I * ((t * ((r y).val : ℝ) : ℝ) : ℂ)) • a r := by
  rw [fourierOp]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 4
  rw [Finset.sum_eq_single y (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_mul])
    (fun h => absurd (Finset.mem_univ y) h), Pi.single_eq_same]

/-- At an allowed wavenumber the phase of a pair of sites depends only on the displacement. -/
theorem phase_mul {N : ℕ} [NeZero N] {t : ℝ} {z : ℤ} (hz : t * N = 2 * Real.pi * z)
    (x x' : ZMod N) :
    Complex.exp (-Complex.I * ((t * (x.val : ℝ) : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((-t * (x'.val : ℝ) : ℝ) : ℂ)) =
    Complex.exp (-Complex.I * ((t * ((x - x').valMinAbs : ℝ) : ℝ) : ℂ)) := by
  obtain ⟨w, hw⟩ : (N : ℤ) ∣ ((x.val : ℤ) - x'.val) - (x - x').valMinAbs := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hw' : (x.val : ℝ) - x'.val = (x - x').valMinAbs + N * w := by
    have : ((x.val : ℤ) - x'.val : ℤ) = (x - x').valMinAbs + N * w := by linarith
    exact_mod_cast this
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(z * w), ?_⟩
  have h1 : t * (x.val : ℝ) + -t * (x'.val : ℝ) =
      t * ((x - x').valMinAbs : ℝ) + 2 * Real.pi * z * w := by
    rw [← hz]
    linear_combination t * hw'
  rw [← mul_add, ← Complex.ofReal_add, h1]
  push_cast
  ring

omit [DecidableEq n] in
theorem expect_lie_sum {ι : Type*} [Fintype ι] (ρ : Matrix n n ℂ) (f f' : ι → ℂ)
    (a a' : ι → Matrix n n ℂ) : expect ρ ⁅∑ r, f r • a r, ∑ r', f' r' • a' r'⁆ =
      ∑ r, ∑ r', f r * f' r' * expect ρ ⁅a r, a' r'⁆ := by
  have h1 : (∑ r', f' r' • a' r') * ∑ r, f r • a r =
      ∑ r, ∑ r', (f r * f' r') • (a' r' * a r) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
    rw [smul_mul_smul_comm, mul_comm]
  have h2 : (∑ r, f r • a r) * ∑ r', f' r' • a' r' =
      ∑ r, ∑ r', (f r * f' r') • (a r * a' r') := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
    rw [smul_mul_smul_comm]
  rw [Ring.lie_def, h1, h2, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← smul_sub, ← Ring.lie_def]
  simp only [expect, Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul, smul_eq_mul]

omit [DecidableEq n] in
/-- The commutator of two Fourier sums at opposite allowed wavenumbers. -/
theorem expect_lie_fourierOp (ρ : Matrix n n ℂ) (y : Fin d) {t : ℝ} {z : ℤ}
    (hz : t * L y = 2 * Real.pi * z) (a a' : Torus L → Matrix n n ℂ) :
    expect ρ ⁅fourierOp (Pi.single y t) a, fourierOp (-Pi.single y t) a'⁆ =
      ∑ r, ∑ r', Complex.exp (-Complex.I * ((t * ((r y - r' y).valMinAbs : ℝ) : ℝ) : ℂ)) *
        expect ρ ⁅a r, a' r'⁆ := by
  rw [← Pi.single_neg, fourierOp_single, fourierOp_single, expect_lie_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
  rw [phase_mul hz]

end Fourier

/-! ## A modulus of continuity -/

/-- The bound `∑ |exp (-i t z y) - 1| |g z|` for the change between the wavenumbers `t` and `0`. -/
noncomputable def phaseModulus {d : ℕ} (y : Fin d) (g : (Fin d → ℤ) → ℝ) (t : ℝ) : ℝ :=
  ∑' z : Fin d → ℤ, ‖Complex.exp (-Complex.I * ((t * (z y : ℝ) : ℝ) : ℂ)) - 1‖ * |g z|

theorem norm_phase_sub_one_le (x : ℝ) : ‖Complex.exp (-Complex.I * (x : ℂ)) - 1‖ ≤ 2 := by
  have h : ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
    rw [neg_mul, ← mul_neg, mul_comm, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  calc _ ≤ ‖Complex.exp (-Complex.I * (x : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [h, norm_one]; norm_num

theorem summable_phaseModulus {d : ℕ} (y : Fin d) {g : (Fin d → ℤ) → ℝ} (hg : Summable g) (t : ℝ) :
    Summable fun z : Fin d → ℤ =>
      ‖Complex.exp (-Complex.I * ((t * (z y : ℝ) : ℝ) : ℂ)) - 1‖ * |g z| :=
  Summable.of_nonneg_of_le (fun z => by positivity)
    (fun z => mul_le_mul_of_nonneg_right (norm_phase_sub_one_le _) (abs_nonneg _))
    (hg.abs.mul_left 2)

theorem tendsto_phaseModulus {d : ℕ} (y : Fin d) {g : (Fin d → ℤ) → ℝ} (hg : Summable g) :
    Tendsto (phaseModulus y g) (𝓝 0) (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝 (0 : ℝ))
    (f := fun t (z : Fin d → ℤ) =>
      ‖Complex.exp (-Complex.I * ((t * (z y : ℝ) : ℝ) : ℂ)) - 1‖ * |g z|)
    (g := fun _ => (0 : ℝ)) (hg.abs.mul_left 2) ?_ ?_
  · rw [tsum_zero] at h
    exact h
  · intro z
    have hc : Continuous fun t : ℝ =>
        ‖Complex.exp (-Complex.I * ((t * (z y : ℝ) : ℝ) : ℂ)) - 1‖ * |g z| := by fun_prop
    have := hc.tendsto 0
    simpa using this
  · refine Eventually.of_forall fun t z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (norm_phase_sub_one_le _) (abs_nonneg _)

namespace LatticeSystem

variable {d : ℕ} {κ : Type} (S : LatticeSystem d κ)

theorem displacement_injective (r : Torus S.L) : Function.Injective (S.displacement r) := by
  intro x x' h
  funext a
  have h1 := ZMod.injective_valMinAbs (congrFun h a)
  exact sub_right_injective h1

theorem volume_pos : 0 < S.volume := Nat.cast_pos.2 Fintype.card_pos

/-- The change of a correlator of two Fourier sums between the wavenumbers `t` and `0`. -/
theorem norm_correlator_sub_le (y : Fin d) {g : (Fin d → ℤ) → ℝ} (hg : Summable g)
    {ρ : Matrix S.n S.n ℂ} {a a' : Torus S.L → Matrix S.n S.n ℂ}
    (h : ∀ r r', ‖expect ρ ⁅a r, a' r'⁆‖ ≤ g (S.displacement r r')) {t : ℝ} {z : ℤ}
    (hz : t * S.L y = 2 * Real.pi * z) :
    ‖(S.volume : ℂ)⁻¹ * expect ρ ⁅fourierOp (Pi.single y t) a, fourierOp (-Pi.single y t) a'⁆ -
      (S.volume : ℂ)⁻¹ * expect ρ ⁅fourierOp (Pi.single y 0) a, fourierOp (-Pi.single y 0) a'⁆‖ ≤
      phaseModulus y g t := by
  have hz0 : (0 : ℝ) * S.L y = 2 * Real.pi * ((0 : ℤ) : ℝ) := by simp
  have key : ∀ r, ∑ r', ‖Complex.exp (-Complex.I * ((t * ((r y - r' y).valMinAbs : ℝ) : ℝ) : ℂ)) *
      expect ρ ⁅a r, a' r'⁆ - expect ρ ⁅a r, a' r'⁆‖ ≤ phaseModulus y g t := by
    intro r
    have h1 : ∀ r', ‖Complex.exp (-Complex.I * ((t * ((r y - r' y).valMinAbs : ℝ) : ℝ) : ℂ)) *
        expect ρ ⁅a r, a' r'⁆ - expect ρ ⁅a r, a' r'⁆‖ ≤
        ‖Complex.exp (-Complex.I * ((t * (S.displacement r r' y : ℝ) : ℝ) : ℂ)) - 1‖ *
          |g (S.displacement r r')| := by
      intro r'
      rw [← sub_one_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left ((h r r').trans (le_abs_self _)) (norm_nonneg _)
    have h2 := (summable_phaseModulus y hg t).sum_le_tsum
      (Finset.univ.map ⟨S.displacement r, S.displacement_injective r⟩) fun z _ => by positivity
    rw [Finset.sum_map] at h2
    exact (Finset.sum_le_sum fun r' _ => h1 r').trans h2
  rw [expect_lie_fourierOp ρ y hz, expect_lie_fourierOp ρ y hz0, ← mul_sub,
    ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos S.volume_pos]
  simp only [← Finset.sum_sub_distrib, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_mul]
  rw [inv_mul_le_iff₀ S.volume_pos]
  calc _ ≤ ∑ r : Torus S.L, phaseModulus y g t :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => (norm_sum_le _ _).trans (key r))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, volume, Finset.card_univ]

end LatticeSystem

end MazurDual
