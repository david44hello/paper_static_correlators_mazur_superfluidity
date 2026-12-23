/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Defs

/-!
# A variational property of ground states at strong coupling

For the Hamiltonian `-t X + U D` with small `t / U`, the part of a ground state without excitations
nearly maximizes the norm of `X χ` among all states `χ` without excitations. The proof compares the
energy of the ground state with that of the trial state `χ + (t / U) X χ`.
-/

@[expose] public section

open Matrix

namespace MazurDual

section Norm

variable {n : Type*} [Fintype n]

/-- The norm of a vector. -/
noncomputable def vecNorm (φ : n → ℂ) : ℝ := √(∑ s, ‖φ s‖ ^ 2)

theorem vecNorm_nonneg (φ : n → ℂ) : 0 ≤ vecNorm φ := Real.sqrt_nonneg _

theorem vecNorm_sq (φ : n → ℂ) : vecNorm φ ^ 2 = ∑ s, ‖φ s‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem star_dotProduct_self_re (φ : n → ℂ) : (star φ ⬝ᵥ φ).re = vecNorm φ ^ 2 := by
  rw [vecNorm_sq, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem abs_re_dotProduct_le (φ χ : n → ℂ) : |(star φ ⬝ᵥ χ).re| ≤ vecNorm φ * vecNorm χ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  simp only [norm_mul, Pi.star_apply, norm_star]
  exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun s => ‖φ s‖) fun s => ‖χ s‖

/-- Every matrix is a bounded operator. -/
theorem exists_vecNorm_mulVec_le (X : Matrix n n ℂ) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ φ : n → ℂ, vecNorm (X *ᵥ φ) ≤ κ * vecNorm φ := by
  refine ⟨√(∑ s, ∑ s', ‖X s s'‖ ^ 2), Real.sqrt_nonneg _, fun φ => ?_⟩
  unfold vecNorm
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_mul]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun s _ => ?_)
  have h1 : ‖(X *ᵥ φ) s‖ ≤ ∑ s', ‖X s s'‖ * ‖φ s'‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun s' _ => (norm_mul _ _).le)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

end Norm

/-- The inequality behind the comparison of energies, for real numbers. -/
theorem variational_core {κ ε A b w m e : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hεκ : ε * κ ≤ 1 / 2) (hA : 0 ≤ A) (hAκ : A ≤ κ ^ 2) (hb : b ^ 2 ≤ κ ^ 2) (hm : m ≤ 1)
    (hm0 : 0 ≤ m) (h1 : e * (m + ε ^ 2 * A) ≤ -(ε ^ 2 * A) + ε ^ 3 * κ * A)
    (h2 : -(2 * ε * b * w) + (1 - ε * κ) * w ^ 2 ≤ e) :
    A ≤ b ^ 2 + (2 * κ ^ 3 + κ ^ 4) * ε := by
  have h0 : 0 ≤ 1 - ε * κ := by linarith
  have h3 : -(ε ^ 2 * b ^ 2) ≤ (1 - ε * κ) * e := by
    nlinarith [mul_le_mul_of_nonneg_left h2 h0, sq_nonneg ((1 - ε * κ) * w - ε * b)]
  have hmA : 0 ≤ m + ε ^ 2 * A := by positivity
  have h4 : ε ^ 2 * ((1 - ε * κ) ^ 2 * A) ≤ ε ^ 2 * (b ^ 2 * (m + ε ^ 2 * A)) := by
    nlinarith [mul_le_mul_of_nonneg_right h3 hmA, mul_le_mul_of_nonneg_left h1 h0]
  have h5 : (1 - ε * κ) ^ 2 * A ≤ b ^ 2 * (m + ε ^ 2 * A) :=
    le_of_mul_le_mul_left h4 (by positivity)
  have h6 : b ^ 2 * m ≤ b ^ 2 := mul_le_of_le_one_right (sq_nonneg b) hm
  have h7 : ε * κ * A ≤ ε * κ * κ ^ 2 := mul_le_mul_of_nonneg_left hAκ (by positivity)
  have h8 : b ^ 2 * (ε ^ 2 * A) ≤ κ ^ 2 * (ε * κ ^ 2) := by
    refine mul_le_mul hb ?_ (by positivity) (by positivity)
    exact mul_le_mul (by nlinarith) hAκ hA hε.le
  have h9 : 0 ≤ (ε * κ) ^ 2 * A := by positivity
  nlinarith

section Energy

variable {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} {D : n → ℝ}

theorem energy_eq (X : Matrix n n ℂ) (D : n → ℝ) (t U : ℝ) (φ : n → ℂ) :
    (star φ ⬝ᵥ (-(t : ℂ) • X + diagonal fun s => ((U * D s : ℝ) : ℂ)) *ᵥ φ).re =
      -t * (star φ ⬝ᵥ X *ᵥ φ).re + U * ∑ s, D s * ‖φ s‖ ^ 2 := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, Complex.add_re, smul_eq_mul,
    ← Complex.ofReal_neg, Complex.re_ofReal_mul]
  congr 1
  rw [dotProduct, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc]

omit [DecidableEq n] in
theorem dotProduct_mulVec_hermitian(hX : X.IsHermitian) (φ χ : n → ℂ) :
    star φ ⬝ᵥ X *ᵥ χ = star (X *ᵥ φ) ⬝ᵥ χ := by
  rw [dotProduct_mulVec, star_mulVec, hX.eq]

omit [DecidableEq n] in
theorem star_dotProduct_eq_zero {φ χ : n → ℂ} (h : ∀ s, φ s = 0 ∨ χ s = 0) : star φ ⬝ᵥ χ = 0 := by
  refine Finset.sum_eq_zero fun s _ => ?_
  rcases h s with h | h <;> simp [h]

omit [DecidableEq n] in
/-- The operator `X` maps states without excitations to states with one excitation. -/
theorem mulVec_eq_zero_of_ne_one (h : ∀ s s', D s' = 0 → X s s' ≠ 0 → D s = 1) {χ : n → ℂ}
    (hχ : ∀ s, D s ≠ 0 → χ s = 0) {s : n} (hs : D s ≠ 1) : (X *ᵥ χ) s = 0 := by
  refine Finset.sum_eq_zero fun s' _ => ?_
  by_cases h1 : D s' = 0
  · have h2 : X s s' = 0 := by
      by_contra h3
      exact hs (h s s' h1 h3)
    simp only [h2, zero_mul]
  · simp only [hχ s' h1, mul_zero]

omit [DecidableEq n] in
theorem star_dotProduct_mulVec_self_eq_zero (h : ∀ s s', D s' = 0 → X s s' ≠ 0 → D s = 1)
    {χ : n → ℂ} (hχ : ∀ s, D s ≠ 0 → χ s = 0) : star χ ⬝ᵥ X *ᵥ χ = 0 :=
  star_dotProduct_eq_zero fun s => by
    by_cases hs : D s = 0
    · exact Or.inr (mulVec_eq_zero_of_ne_one h hχ (by rw [hs]; exact zero_ne_one))
    · exact Or.inl (hχ s hs)

/-- The energy of the trial state `χ + ε X χ`. -/
theorem trial_energy (hX : X.IsHermitian) (h : ∀ s s', D s' = 0 → X s s' ≠ 0 → D s = 1)
    {χ : n → ℂ} (hχ : ∀ s, D s ≠ 0 → χ s = 0) (t U ε : ℝ) :
    (star (χ + (ε : ℂ) • X *ᵥ χ) ⬝ᵥ (-(t : ℂ) • X + diagonal fun s => ((U * D s : ℝ) : ℂ)) *ᵥ
      (χ + (ε : ℂ) • X *ᵥ χ)).re =
      -t * (2 * ε * vecNorm (X *ᵥ χ) ^ 2 +
        ε ^ 2 * (star (X *ᵥ χ) ⬝ᵥ X *ᵥ (X *ᵥ χ)).re) + U * (ε ^ 2 * vecNorm (X *ᵥ χ) ^ 2) := by
  have hη : ∀ s, D s ≠ 1 → (X *ᵥ χ) s = 0 := fun s hs => mulVec_eq_zero_of_ne_one h hχ hs
  have h0 := star_dotProduct_mulVec_self_eq_zero h hχ
  have h1 : star χ ⬝ᵥ X *ᵥ (X *ᵥ χ) = star (X *ᵥ χ) ⬝ᵥ (X *ᵥ χ) :=
    dotProduct_mulVec_hermitian hX _ _
  have h2 := star_dotProduct_self_re (X *ᵥ χ)
  rw [energy_eq, mulVec_add, mulVec_smul]
  generalize X *ᵥ χ = η at *
  congr 2
  · have h3 : star (χ + (ε : ℂ) • η) ⬝ᵥ (η + (ε : ℂ) • X *ᵥ η) =
        ((2 * ε : ℝ) : ℂ) * (star η ⬝ᵥ η) + ((ε ^ 2 : ℝ) : ℂ) * (star η ⬝ᵥ X *ᵥ η) := by
      rw [star_add, star_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, h0, h1, Complex.star_def,
        Complex.conj_ofReal]
      simp only [smul_eq_mul]
      push_cast
      ring
    rw [h3, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h2]
  · rw [vecNorm_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h4 : D s = 0
    · rw [h4, hη s (by rw [h4]; exact zero_ne_one)]
      simp
    · rw [hχ s h4, zero_add, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      by_cases h5 : D s = 1
      · rw [h5, one_mul]
      · rw [hη s h5]
        simp

omit [DecidableEq n] in
/-- The norm of the trial state `χ + ε X χ`. -/
theorem trial_norm (h : ∀ s s', D s' = 0 → X s s' ≠ 0 → D s = 1)
    {χ : n → ℂ} (hχ : ∀ s, D s ≠ 0 → χ s = 0) (ε : ℝ) :
    ∑ s, ‖(χ + (ε : ℂ) • X *ᵥ χ) s‖ ^ 2 =
      vecNorm χ ^ 2 + ε ^ 2 * vecNorm (X *ᵥ χ) ^ 2 := by
  rw [vecNorm_sq, vecNorm_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h4 : D s = 0
  · rw [mulVec_eq_zero_of_ne_one h hχ (s := s) (by rw [h4]; exact zero_ne_one)]
    simp
  · rw [hχ s h4, zero_add, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    simp

/-- A lower bound for the energy of a state in terms of its parts with and without excitations. -/
theorem energy_ge (hX : X.IsHermitian) {κ : ℝ}
    (hκ : ∀ φ : n → ℂ, vecNorm (X *ᵥ φ) ≤ κ * vecNorm φ) (hD : ∀ s, D s = 0 ∨ 1 ≤ D s)
    (h : ∀ s s', D s' = 0 → X s s' ≠ 0 → D s = 1) {t U : ℝ} (ht : 0 ≤ t) (hU : 0 ≤ U)
    {ψ ψ₀ ψ₁ : n → ℂ} (h₀ : ψ₀ = fun s => if D s = 0 then ψ s else 0)
    (h₁ : ψ₁ = fun s => if D s = 0 then 0 else ψ s) :
    -t * (2 * vecNorm (X *ᵥ ψ₀) * vecNorm ψ₁ + κ * vecNorm ψ₁ ^ 2) + U * vecNorm ψ₁ ^ 2 ≤
      (star ψ ⬝ᵥ (-(t : ℂ) • X + diagonal fun s => ((U * D s : ℝ) : ℂ)) *ᵥ ψ).re := by
  have hψ : ψ = ψ₀ + ψ₁ := by
    funext s
    rw [h₀, h₁, Pi.add_apply]
    by_cases hs : D s = 0 <;> simp [hs]
  have h2 : star ψ₀ ⬝ᵥ X *ᵥ ψ₀ = 0 := star_dotProduct_mulVec_self_eq_zero h fun s hs => by
    rw [h₀]
    exact ite_eq_right hs
  have h3 : (star ψ ⬝ᵥ X *ᵥ ψ).re ≤
      2 * vecNorm (X *ᵥ ψ₀) * vecNorm ψ₁ + κ * vecNorm ψ₁ ^ 2 := by
    rw [hψ, star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h2,
      dotProduct_mulVec_hermitian hX ψ₀ ψ₁]
    simp only [Complex.add_re, Complex.zero_re]
    have h4 := le_of_abs_le (abs_re_dotProduct_le (X *ᵥ ψ₀) ψ₁)
    have h5 := le_of_abs_le (abs_re_dotProduct_le ψ₁ (X *ᵥ ψ₀))
    have h6 := le_of_abs_le (abs_re_dotProduct_le ψ₁ (X *ᵥ ψ₁))
    have h7 := mul_le_mul_of_nonneg_left (hκ ψ₁) (vecNorm_nonneg ψ₁)
    nlinarith
  have h8 : vecNorm ψ₁ ^ 2 ≤ ∑ s, D s * ‖ψ s‖ ^ 2 := by
    rw [vecNorm_sq]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [h₁]
    rcases hD s with hs | hs
    · simp [hs]
    · have hs' : D s ≠ 0 := (zero_lt_one.trans_le hs).ne'
      simp only [hs', ite_false]
      exact le_mul_of_one_le_left (sq_nonneg _) hs
  rw [energy_eq]
  nlinarith [mul_le_mul_of_nonneg_left h3 ht, mul_le_mul_of_nonneg_left h8 hU]

/-- **The part of a ground state without excitations nearly maximizes the norm of `X χ`.** Let `X`
map states without excitations to states with one excitation. For small `t / U`, the part `ψ₀` of a
normalized ground state of `-t X + U D` without excitations has at least half of the norm squared,
and `‖X χ‖² ≤ ‖X ψ₀‖² + C t / U` for every state `χ` without excitations and norm at most one. -/
theorem ground_part_maximizes (hX : X.IsHermitian) (hD : ∀ s, D s = 0 ∨ 1 ≤ D s)
    (hD0 : ∃ s, D s = 0) (h : ∀ s s', D s' = 0 → X s s' ≠ 0 → D s = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t U E : ℝ, 0 < t → 0 < U → C * t ≤ U → ∀ ψ : n → ℂ, ∑ s, ‖ψ s‖ ^ 2 = 1 →
      (-(t : ℂ) • X + diagonal fun s => ((U * D s : ℝ) : ℂ)) *ᵥ ψ = (E : ℂ) • ψ →
      (∀ φ : n → ℂ, E * ∑ s, ‖φ s‖ ^ 2 ≤
        (star φ ⬝ᵥ (-(t : ℂ) • X + diagonal fun s => ((U * D s : ℝ) : ℂ)) *ᵥ φ).re) →
      1 / 2 ≤ ∑ s, ‖if D s = 0 then ψ s else 0‖ ^ 2 ∧
      ∀ χ : n → ℂ, (∀ s, D s ≠ 0 → χ s = 0) → ∑ s, ‖χ s‖ ^ 2 ≤ 1 →
        ∑ s, ‖(X *ᵥ χ) s‖ ^ 2 ≤
          ∑ s, ‖(X *ᵥ fun s' => if D s' = 0 then ψ s' else 0) s‖ ^ 2 + C * (t / U) := by
  obtain ⟨κ, hκ0, hκ⟩ := exists_vecNorm_mulVec_le X
  have hC1 : 0 ≤ 2 * κ + 32 * κ ^ 2 + (2 * κ ^ 3 + κ ^ 4) := by positivity
  refine ⟨1 + (2 * κ + 32 * κ ^ 2 + (2 * κ ^ 3 + κ ^ 4)), by linarith, ?_⟩
  intro t U E ht hU htU ψ hψ1 hψE hmin
  obtain ⟨ε, hε⟩ : ∃ ε, ε = t / U := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = E / U := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have htε : t = ε * U := by rw [hε, div_mul_cancel₀ _ hU.ne']
  have hEe : E = e * U := by rw [he, div_mul_cancel₀ _ hU.ne']
  have hCε : (1 + (2 * κ + 32 * κ ^ 2 + (2 * κ ^ 3 + κ ^ 4))) * ε ≤ 1 := by
    rw [hε, ← mul_div_assoc]
    exact (div_le_one hU).2 htU
  have hp1 : 0 ≤ 2 * κ * ε := by positivity
  have hp2 : 0 ≤ 32 * κ ^ 2 * ε := by positivity
  have hp3 : 0 ≤ (2 * κ ^ 3 + κ ^ 4) * ε := by positivity
  have hε1 : ε ≤ 1 := by linarith
  have hεκ : ε * κ ≤ 1 / 2 := by linarith
  have hεκ2 : 32 * κ ^ 2 * ε ≤ 1 := by linarith
  obtain ⟨ψ₀, h₀⟩ : ∃ ψ₀ : n → ℂ, ψ₀ = fun s => if D s = 0 then ψ s else 0 := ⟨_, rfl⟩
  obtain ⟨ψ₁, h₁⟩ : ∃ ψ₁ : n → ℂ, ψ₁ = fun s => if D s = 0 then 0 else ψ s := ⟨_, rfl⟩
  have hsum : vecNorm ψ₀ ^ 2 + vecNorm ψ₁ ^ 2 = 1 := by
    rw [vecNorm_sq, vecNorm_sq, ← Finset.sum_add_distrib, ← hψ1, h₀, h₁]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : D s = 0 <;> simp [hs]
  -- the two bounds on the energy
  have hlow : -(2 * ε * vecNorm (X *ᵥ ψ₀) * vecNorm ψ₁) + (1 - ε * κ) * vecNorm ψ₁ ^ 2 ≤ e := by
    have h2 := energy_ge hX hκ hD h ht.le hU.le h₀ h₁
    rw [hψE, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, star_dotProduct_self_re,
      (vecNorm_sq ψ).trans hψ1, mul_one, hEe, htε] at h2
    refine le_of_mul_le_mul_right ?_ hU
    linarith
  have hup : ∀ χ : n → ℂ, (∀ s, D s ≠ 0 → χ s = 0) →
      e * (vecNorm χ ^ 2 + ε ^ 2 * vecNorm (X *ᵥ χ) ^ 2) ≤
        -(ε ^ 2 * vecNorm (X *ᵥ χ) ^ 2) + ε ^ 3 * κ * vecNorm (X *ᵥ χ) ^ 2 := by
    intro χ hχ
    have h2 := hmin (χ + (ε : ℂ) • X *ᵥ χ)
    rw [trial_energy hX h hχ, trial_norm h hχ, hEe, htε] at h2
    have h3 := neg_le_of_abs_le (abs_re_dotProduct_le (X *ᵥ χ) (X *ᵥ (X *ᵥ χ)))
    have h4 := mul_le_mul_of_nonneg_left (hκ (X *ᵥ χ)) (vecNorm_nonneg (X *ᵥ χ))
    have h5 : -(κ * vecNorm (X *ᵥ χ) ^ 2) ≤ (star (X *ᵥ χ) ⬝ᵥ X *ᵥ (X *ᵥ χ)).re := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ ε ^ 3 * U)
    refine le_of_mul_le_mul_right ?_ hU
    linarith
  have hb : vecNorm (X *ᵥ ψ₀) ≤ κ := by
    refine (hκ ψ₀).trans (mul_le_of_le_one_right hκ0 ?_)
    nlinarith [sq_nonneg (vecNorm ψ₁), vecNorm_nonneg ψ₀]
  have hb2 : vecNorm (X *ᵥ ψ₀) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (vecNorm_nonneg _) hb 2
  constructor
  · obtain ⟨s₀, hs₀⟩ := hD0
    have h2 := hup (Pi.single s₀ 1) fun s hs => by
      have h3 : s ≠ s₀ := fun h4 => hs (by rw [h4]; exact hs₀)
      exact Pi.single_eq_of_ne h3 _
    have h3 : vecNorm (Pi.single s₀ 1 : n → ℂ) ^ 2 = 1 := by
      rw [vecNorm_sq, Finset.sum_eq_single s₀ (fun s _ hs => by simp [hs]) (by simp)]
      simp
    rw [h3] at h2
    have h4 : 0 ≤ ε ^ 2 * vecNorm (X *ᵥ Pi.single s₀ 1) ^ 2 := by positivity
    have h5 : e ≤ 0 := by
      by_contra h6
      push Not at h6
      nlinarith [mul_pos h6 (by linarith : 0 < 1 + ε ^ 2 * vecNorm (X *ᵥ Pi.single s₀ 1) ^ 2)]
    have hw := vecNorm_nonneg ψ₁
    have h6 : vecNorm ψ₁ ^ 2 ≤ 4 * (ε * κ) * vecNorm ψ₁ := by
      have h7 := mul_le_mul_of_nonneg_right hb (mul_nonneg hε0.le hw)
      have h8 := mul_le_mul_of_nonneg_right hεκ (sq_nonneg (vecNorm ψ₁))
      nlinarith
    have h7 : vecNorm ψ₁ ≤ 4 * (ε * κ) := by
      rcases hw.eq_or_lt with h8 | h8
      · rw [← h8]
        positivity
      · refine le_of_mul_le_mul_right ?_ h8
        rw [← sq]
        exact h6
    have h8 : vecNorm ψ₁ ^ 2 ≤ 1 / 2 := by
      have h9 := pow_le_pow_left₀ hw h7 2
      have h10 : ε * (κ ^ 2 * ε) ≤ 1 * (κ ^ 2 * ε) :=
        mul_le_mul_of_nonneg_right hε1 (by positivity)
      nlinarith
    have h9 := vecNorm_sq ψ₀
    rw [h₀] at h9 hsum
    rw [← h9]
    linarith
  · intro χ hχ hχ1
    rw [← vecNorm_sq] at hχ1
    have h2 : vecNorm (X *ᵥ χ) ≤ κ := by
      refine (hκ χ).trans (mul_le_of_le_one_right hκ0 ?_)
      nlinarith [vecNorm_nonneg χ]
    have h3 := variational_core hκ0 hε0 hε1 hεκ (sq_nonneg (vecNorm (X *ᵥ χ)))
      (pow_le_pow_left₀ (vecNorm_nonneg _) h2 2) hb2 hχ1 (sq_nonneg _) (hup χ hχ) hlow
    rw [← h₀, ← hε, ← vecNorm_sq, ← vecNorm_sq]
    linarith

end Energy

end MazurDual
