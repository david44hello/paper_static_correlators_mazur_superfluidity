/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.FreeEnergy

/-!
# Calculus of a smooth family of spectral projectors

For `h = ∑ ε n P n` and `A = i ∑ P n P n'` the operator `h'' + 2 i [h', A] + [A, [h, A]]` is the
curvature `∑ ε n'' P n` of the bands plus a commutator with `h`.
-/

@[expose] public section

open Matrix Filter Topology

namespace MazurDual

variable {𝕆 𝔹 : Type*} [Fintype 𝕆] [DecidableEq 𝕆] [Fintype 𝔹]

theorem hasDerivAt_ofReal_smul {f : ℝ → ℝ} {f' : ℝ} {P : ℝ → Matrix 𝕆 𝕆 ℂ} {P' : Matrix 𝕆 𝕆 ℂ}
    {s : ℝ} (hf : HasDerivAt f f' s) (hP : HasDerivAt P P' s) :
    HasDerivAt (fun s => (f s : ℂ) • P s) ((f' : ℂ) • P s + (f s : ℂ) • P') s := by
  rw [hasDerivAt_matrix] at hP ⊢
  exact fun i j => hf.ofReal_comp.mul (hP i j)

theorem hasDerivAt_matrix_sum {P : 𝔹 → ℝ → Matrix 𝕆 𝕆 ℂ} {P' : 𝔹 → Matrix 𝕆 𝕆 ℂ} {s : ℝ}
    (hP : ∀ n, HasDerivAt (P n) (P' n) s) :
    HasDerivAt (fun s => ∑ n, P n s) (∑ n, P' n) s := by
  rw [hasDerivAt_matrix]
  intro i j
  simp only [Matrix.sum_apply]
  exact HasDerivAt.fun_sum fun n _ => hasDerivAt_matrix.1 (hP n) i j

theorem hasDerivAt_matrix_unique {X : ℝ → Matrix 𝕆 𝕆 ℂ} {A B : Matrix 𝕆 𝕆 ℂ} {s : ℝ}
    (hA : HasDerivAt X A s) (hB : HasDerivAt X B s) : A = B := by
  ext i j
  exact (hasDerivAt_matrix.1 hA i j).unique (hasDerivAt_matrix.1 hB i j)

/-- The commutator of `∑ a n P n` with `i ∑ P n P n'` is `i ∑ a n P n'`. -/
theorem lie_projector_sum {P P' : 𝔹 → Matrix 𝕆 𝕆 ℂ} (hprod : ∀ n, P' n = P' n * P n + P n * P' n)
    (hsum : ∑ n, P' n = 0) (horth : ∀ n m, n ≠ m → P n * P m = 0)
    (hidem : ∀ n, P n * P n = P n) (a : 𝔹 → ℂ) :
    ⁅∑ n, a n • P n, Complex.I • ∑ n, P n * P' n⁆ = Complex.I • ∑ n, a n • P' n := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ n, P n * P' n := ⟨_, rfl⟩
  have h1 : S = -∑ n, P' n * P n := by
    have h2 : ∑ n, P' n = ∑ n, P' n * P n + S := by
      rw [hS, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => hprod n
    rw [hsum] at h2
    exact (neg_eq_of_add_eq_zero_right h2.symm).symm
  have hr : ∀ n, S * P n = -(P' n * P n) := by
    intro n
    rw [h1, Matrix.neg_mul, Matrix.sum_mul, Finset.sum_eq_single n]
    · rw [mul_assoc, hidem]
    · intro m _ hm
      rw [mul_assoc, horth m n hm, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ n) h
  have hl : ∀ n, P n * S = P n * P' n := by
    intro n
    rw [hS, Matrix.mul_sum, Finset.sum_eq_single n]
    · rw [← mul_assoc, hidem]
    · intro m _ hm
      rw [← mul_assoc, horth n m (Ne.symm hm), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ n) h
  have key : ∀ n, P n * S - S * P n = P' n := by
    intro n
    rw [hl, hr, sub_neg_eq_add, add_comm, ← hprod]
  rw [← hS, Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.sum_mul,
    Matrix.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, key]

/-- **The exact intraband identity** for one wavevector. -/
theorem band_identity {P P' : 𝔹 → ℝ → Matrix 𝕆 𝕆 ℂ} {P'' : 𝔹 → Matrix 𝕆 𝕆 ℂ}
    {ε ε' : 𝔹 → ℝ → ℝ} {ε'' : 𝔹 → ℝ}
    (hP : ∀ n, ∀ᶠ s in 𝓝 0, HasDerivAt (P n) (P' n s) s)
    (hP' : ∀ n, HasDerivAt (P' n) (P'' n) 0)
    (hε : ∀ n, ∀ᶠ s in 𝓝 0, HasDerivAt (ε n) (ε' n s) s)
    (hε' : ∀ n, HasDerivAt (ε' n) (ε'' n) 0)
    (hidem : ∀ n s, P n s * P n s = P n s) (horth : ∀ n m s, n ≠ m → P n s * P m s = 0)
    (hone : ∀ s, ∑ n, P n s = 1) :
    ∃ (h' : ℝ → Matrix 𝕆 𝕆 ℂ) (h'' X : Matrix 𝕆 𝕆 ℂ),
      (∀ᶠ s in 𝓝 0, HasDerivAt (fun s => ∑ n, (ε n s : ℂ) • P n s) (h' s) s) ∧
      HasDerivAt h' h'' 0 ∧
      h'' + (2 * Complex.I) • ⁅h' 0, Complex.I • ∑ n, P n 0 * P' n 0⁆ +
        ⁅Complex.I • ∑ n, P n 0 * P' n 0,
          ⁅∑ n, (ε n 0 : ℂ) • P n 0, Complex.I • ∑ n, P n 0 * P' n 0⁆⁆ =
        ∑ n, (ε'' n : ℂ) • P n 0 + ⁅∑ n, (ε n 0 : ℂ) • P n 0, X⁆ := by
  have hP0 : ∀ᶠ s in 𝓝 0, ∀ n, HasDerivAt (P n) (P' n s) s := eventually_all.2 hP
  have hε0 : ∀ᶠ s in 𝓝 0, ∀ n, HasDerivAt (ε n) (ε' n s) s := eventually_all.2 hε
  have hprod : ∀ᶠ s in 𝓝 0, ∀ n, P' n s = P' n s * P n s + P n s * P' n s := by
    filter_upwards [hP0] with s hs n
    have h1 := hasDerivAt_mul (hs n) (hs n)
    simp only [hidem] at h1
    exact hasDerivAt_matrix_unique (hs n) h1
  have hzero : ∀ᶠ s in 𝓝 0, ∑ n, P' n s = 0 := by
    filter_upwards [hP0] with s hs
    have h1 := hasDerivAt_matrix_sum hs
    simp only [hone] at h1
    exact hasDerivAt_matrix_unique h1 (hasDerivAt_matrix.2 fun i j => hasDerivAt_const s _)
  let h' : ℝ → Matrix 𝕆 𝕆 ℂ := fun s =>
    ∑ n, (ε' n s : ℂ) • P n s + ∑ n, (ε n s : ℂ) • P' n s
  have hh : ∀ᶠ s in 𝓝 0, HasDerivAt (fun s => ∑ n, (ε n s : ℂ) • P n s) (h' s) s := by
    filter_upwards [hP0, hε0] with s h1 h2
    have h3 := hasDerivAt_matrix_sum fun n => hasDerivAt_ofReal_smul (h2 n) (h1 n)
    simp only [Finset.sum_add_distrib] at h3
    exact h3
  -- the generator and its derivative
  let A : ℝ → Matrix 𝕆 𝕆 ℂ := fun s => Complex.I • ∑ n, P n s * P' n s
  let A' : Matrix 𝕆 𝕆 ℂ := Complex.I • ∑ n, (P' n 0 * P' n 0 + P n 0 * P'' n)
  have hA : HasDerivAt A A' 0 := by
    have h1 := hasDerivAt_matrix_sum fun n => hasDerivAt_mul (hP0.self_of_nhds n) (hP' n)
    rw [hasDerivAt_matrix] at h1 ⊢
    exact fun i j => (h1 i j).const_mul Complex.I
  -- the derivative of the two parts of `h'`
  have hD : HasDerivAt (fun s => ∑ n, (ε' n s : ℂ) • P n s)
      (∑ n, (ε'' n : ℂ) • P n 0 + ∑ n, (ε' n 0 : ℂ) • P' n 0) 0 := by
    have h3 := hasDerivAt_matrix_sum fun n => hasDerivAt_ofReal_smul (hε' n) (hP0.self_of_nhds n)
    simp only [Finset.sum_add_distrib] at h3
    exact h3
  have hh0 := hh.self_of_nhds
  -- the interband part is a commutator with the generator
  have hY : (fun s => ∑ n, (ε n s : ℂ) • P' n s) =ᶠ[𝓝 0] fun s =>
      -(Complex.I • ((∑ n, (ε n s : ℂ) • P n s) * A s - A s * ∑ n, (ε n s : ℂ) • P n s)) := by
    filter_upwards [hprod, hzero] with s h1 h2
    have h3 := lie_projector_sum h1 h2 (fun n m => horth n m s) (fun n => hidem n s)
      fun n => (ε n s : ℂ)
    rw [Ring.lie_def] at h3
    rw [h3, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hYd : HasDerivAt (fun s => ∑ n, (ε n s : ℂ) • P' n s)
      (-(Complex.I • ((h' 0 * A 0 + (∑ n, (ε n 0 : ℂ) • P n 0) * A') -
        (A' * (∑ n, (ε n 0 : ℂ) • P n 0) + A 0 * h' 0)))) 0 := by
    have h1 := hasDerivAt_mul hh0 hA
    have h2 := hasDerivAt_mul hA hh0
    rw [hasDerivAt_matrix] at h1 h2 ⊢
    intro i j
    refine HasDerivAt.congr_of_eventuallyEq (((h1 i j).sub (h2 i j)).const_mul Complex.I).neg ?_
    exact hY.mono fun s hs => congrFun (congrFun hs i) j
  have htot : HasDerivAt h' ((∑ n, (ε'' n : ℂ) • P n 0 + ∑ n, (ε' n 0 : ℂ) • P' n 0) +
      -(Complex.I • ((h' 0 * A 0 + (∑ n, (ε n 0 : ℂ) • P n 0) * A') -
        (A' * (∑ n, (ε n 0 : ℂ) • P n 0) + A 0 * h' 0)))) 0 :=
    hasDerivAt_matrix.2 fun i j =>
      (hasDerivAt_matrix.1 hD i j).add (hasDerivAt_matrix.1 hYd i j)
  refine ⟨h', _, -(Complex.I • A'), hh, htot, ?_⟩
  have e1 := lie_projector_sum hprod.self_of_nhds hzero.self_of_nhds (fun n m => horth n m 0)
    (fun n => hidem n 0) fun n => (ε n 0 : ℂ)
  have e2 := lie_projector_sum hprod.self_of_nhds hzero.self_of_nhds (fun n m => horth n m 0)
    (fun n => hidem n 0) fun n => (ε' n 0 : ℂ)
  have hA0 : A 0 = Complex.I • ∑ n, P n 0 * P' n 0 := rfl
  have hh'0 : h' 0 = ∑ n, (ε' n 0 : ℂ) • P n 0 + ∑ n, (ε n 0 : ℂ) • P' n 0 := rfl
  rw [← hA0] at e1 e2 ⊢
  generalize A 0 = B at *
  generalize hD0 : ∑ n, (ε' n 0 : ℂ) • P n 0 = D at *
  generalize hD1 : ∑ n, (ε' n 0 : ℂ) • P' n 0 = D' at *
  generalize hY0 : ∑ n, (ε n 0 : ℂ) • P' n 0 = Y at *
  generalize hH0 : ∑ n, (ε n 0 : ℂ) • P n 0 = H at *
  generalize ∑ n, (ε'' n : ℂ) • P n 0 = E at *
  have e3 : D' = -(Complex.I • (D * B - B * D)) := by
    rw [← Ring.lie_def, e2, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have e4 : ⁅H, B⁆ = Complex.I • Y := e1
  rw [e4, hh'0, e3]
  simp only [Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_neg, Matrix.neg_mul, smul_add, smul_sub, smul_neg, mul_smul, two_smul]
  abel

end MazurDual
