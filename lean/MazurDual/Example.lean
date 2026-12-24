/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Theorem1

/-!
# A two-level example

For `H(θ) = σ_z + θ σ_x + θ² 1` and the single test operator `σ_y` all hypotheses of Lemma 1 and
Theorem 1 hold together, the correlators `b` and `M` are not zero, and the bound is attained.
-/

@[expose] public section

open Matrix

namespace MazurDual

namespace TwoLevel

/-- `H(θ) = σ_z + θ σ_x + θ² 1`. -/
def ham (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![1 + (θ : ℂ) ^ 2, θ; θ, -1 + (θ : ℂ) ^ 2]

/-- The test operator `σ_y`. -/
def test : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

theorem isTwist : IsTwist ham := by
  have h : ContDiff ℝ 2 (fun θ : ℝ => (θ : ℂ)) := Complex.ofRealCLM.contDiff
  constructor
  · intro θ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ham]
  · intro i j
    refine ContDiff.contDiffAt ?_
    fin_cases i <;> fin_cases j <;> simp only [ham, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> fun_prop

theorem hasDerivAt_coe (s : ℝ) : HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 s :=
  Complex.ofRealCLM.hasDerivAt

theorem hasDerivAt_sq (c : ℂ) (s : ℝ) :
    HasDerivAt (fun θ : ℝ => c + (θ : ℂ) ^ 2) (2 * (s : ℂ)) s := by
  have h := ((hasDerivAt_coe s).pow 2).const_add c
  refine h.congr_deriv ?_
  norm_num

theorem current_eq : current ham = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [current, ham, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · rw [(hasDerivAt_sq _ 0).deriv]; simp
  · exact (hasDerivAt_coe 0).deriv
  · exact (hasDerivAt_coe 0).deriv
  · rw [(hasDerivAt_sq _ 0).deriv]; simp

theorem diamagnetic_eq : diamagnetic ham = !![2, 0; 0, 2] := by
  have h1 : ∀ c : ℂ, deriv (deriv fun θ : ℝ => c + (θ : ℂ) ^ 2) 0 = 2 := by
    intro c
    have h : (deriv fun θ : ℝ => c + (θ : ℂ) ^ 2) = fun s : ℝ => 2 * (s : ℂ) := by
      funext s; exact (hasDerivAt_sq c s).deriv
    rw [h]
    simpa using ((hasDerivAt_coe 0).const_mul 2).deriv
  have h2 : deriv (deriv fun θ : ℝ => (θ : ℂ)) 0 = 0 := by
    have h : (deriv fun θ : ℝ => (θ : ℂ)) = fun _ => 1 := by
      funext s; exact (hasDerivAt_coe s).deriv
    rw [h, deriv_const]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [diamagnetic, ham, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · exact h1 _
  · exact h2
  · exact h2
  · exact h1 _

/-- The standard basis is an eigenbasis at `θ = 0`. -/
def basis : EigenBasis (ham 0) where
  energy := ![1, -1]
  vec := 1
  vec_mem := one_mem _
  mul_vec := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ham]

theorem elem_basis (A : Matrix (Fin 2) (Fin 2) ℂ) : basis.elem A = A := by
  simp [EigenBasis.elem, basis]

theorem prob_sub (β : ℝ) : basis.prob β 0 - basis.prob β 1 = -Real.tanh β := by
  have h : Real.exp (-β) + Real.exp β ≠ 0 := by positivity
  simp only [EigenBasis.prob, basis, Fin.sum_univ_two, cons_val_zero, cons_val_one,
    cons_val_fin_one, mul_one, mul_neg, neg_neg]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  field_simp
  ring

theorem prob_add (β : ℝ) : basis.prob β 0 + basis.prob β 1 = 1 := by
  rw [← Fin.sum_univ_two]
  exact basis.sum_prob β

theorem staticVec_eq (β : ℝ) :
    staticVec 1 (gibbs β (ham 0)) (current ham) (fun _ : Unit => test) () = 2 * Real.tanh β := by
  have h := prob_sub β
  rw [staticVec, basis.staticLin_eq (basis.elem_gibbs β), elem_basis, elem_basis, current_eq]
  simp [Fin.sum_univ_two, test]
  linarith

theorem staticGram_eq (β : ℝ) :
    staticGram 1 (gibbs β (ham 0)) (ham 0) (fun _ : Unit => test) () () = 4 * Real.tanh β := by
  have h := prob_sub β
  rw [staticGram, of_apply, basis.staticForm_eq (basis.elem_gibbs β), elem_basis]
  simp [Fin.sum_univ_two, test, basis] at h ⊢
  linarith

theorem expect_diamagnetic (β : ℝ) : (expect (gibbs β (ham 0)) (diamagnetic ham)).re = 2 := by
  have h := prob_add β
  rw [basis.expect_eq (basis.elem_gibbs β), elem_basis, diamagnetic_eq]
  simp [Fin.sum_univ_two]
  linarith

theorem drude_eq (β : ℝ) :
    basis.drude 1 β (current ham) (diamagnetic ham) = 2 - Real.tanh β := by
  have h := prob_sub β
  rw [EigenBasis.drude, expect_diamagnetic, EigenBasis.regularWeight, elem_basis, current_eq]
  have h1 : basis.energy 0 = 1 := rfl
  have h2 : basis.energy 1 = -1 := rfl
  simp only [Fin.sum_univ_two, h1, h2]
  norm_num
  linarith

theorem stiffness_eq {β : ℝ} (hβ : β ≠ 0) : stiffness 1 β ham = 2 - Real.tanh β := by
  have h1 := drude_eq_stiffness_add_plateau_of_ne_zero isTwist basis (V := 1) hβ
  have h2 : basis.plateau 1 β (current ham) = 0 := by
    have h3 : basis.energy 0 = 1 := rfl
    have h4 : basis.energy 1 = -1 := rfl
    rw [EigenBasis.plateau, basis.expect_eq (basis.elem_gibbs β), elem_basis, current_eq]
    simp only [Fin.sum_univ_two, h3, h4]
    norm_num
  rw [drude_eq, h2, add_zero] at h1
  exact h1.symm

/-- **All hypotheses hold together, and the bound is attained.** The stiffness, the Drude weight and
the Schur complement bound all equal `2 - tanh β`, with `b = 2 tanh β` and `M = 4 tanh β`. -/
theorem attained {β : ℝ} (hβ : 0 < β) :
    IsTwist ham ∧ test.IsHermitian ∧
    stiffness 1 β ham = 2 - Real.tanh β ∧
    basis.drude 1 β (current ham) (diamagnetic ham) = 2 - Real.tanh β ∧
    schurBound 1 (gibbs β (ham 0)) (ham 0) (current ham) (diamagnetic ham)
      (fun _ : Unit => test) = 2 - Real.tanh β ∧
    staticVec 1 (gibbs β (ham 0)) (current ham) (fun _ : Unit => test) () = 2 * Real.tanh β ∧
    staticGram 1 (gibbs β (ham 0)) (ham 0) (fun _ : Unit => test) () () = 4 * Real.tanh β ∧
    0 < Real.tanh β := by
  have ht : test.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [test]
  obtain ⟨-, h2, h3⟩ := theorem_1 isTwist basis (O := fun _ : Unit => test) (fun _ => ht)
    one_pos hβ
  refine ⟨isTwist, ht, stiffness_eq hβ.ne', drude_eq β, le_antisymm ?_ ?_, staticVec_eq β,
    staticGram_eq β, ?_⟩
  · refine (h3.2 ⟨fun _ => 1 / 2, rfl⟩).trans (le_of_eq ?_)
    simp only [trialBound, dotProduct, mulVec, Finset.univ_unique, Finset.sum_singleton,
      PUnit.default_eq_unit, expect_diamagnetic, staticVec_eq, staticGram_eq]
    ring
  · rw [← drude_eq]
    exact h2
  · rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hβ) (Real.cosh_pos _)

end TwoLevel

end MazurDual
