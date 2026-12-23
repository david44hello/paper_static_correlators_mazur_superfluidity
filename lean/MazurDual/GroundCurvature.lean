/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Theorem2

/-!
# The curvature of a simple ground state

If the lowest level at `θ = 0` is simple, then the lowest eigenvalue is twice differentiable there,
and its curvature is both the stiffness and the Drude weight at temperature zero.
-/

@[expose] public section

open Matrix Filter Topology

namespace MazurDual

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Constant matrix curves have zero derivative, proved entrywise so that no matrix norm instance is
needed. -/
private theorem ground_hasDerivAt_const (A : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun _ : ℝ => A) (0 : Matrix n n ℂ) t := by
  apply hasDerivAt_matrix.mpr
  intro i j
  exact hasDerivAt_const t (A i j)

/-- Differentiation commutes with the fixed change to an eigenbasis. -/
private theorem ground_hasDerivAt_elem {B : Matrix n n ℂ} (e : EigenBasis B)
    {X : ℝ → Matrix n n ℂ} {X' : Matrix n n ℂ} {t : ℝ}
    (hX : HasDerivAt X X' t) :
    HasDerivAt (fun s => e.elem (X s)) (e.elem X') t := by
  have hleft :
      HasDerivAt (fun s => e.vecᴴ * X s) (e.vecᴴ * X') t := by
    simpa only [zero_mul, zero_add] using
      (MazurDual.hasDerivAt_mul (ground_hasDerivAt_const e.vecᴴ t) hX)
  simpa only [EigenBasis.elem, mul_zero, add_zero] using
    (MazurDual.hasDerivAt_mul hleft (ground_hasDerivAt_const e.vec t))

private theorem ground_eventually_hasDerivAt_elem
    {H : ℝ → Matrix n n ℂ} (hH : IsTwist H) (e : EigenBasis (H 0)) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun θ => e.elem (H θ)) (e.elem (slope H s)) s := by
  filter_upwards [hH.eventually_hasDerivAt] with s hs
  exact ground_hasDerivAt_elem e hs

private theorem ground_hasDerivAt_elem_slope
    {H : ℝ → Matrix n n ℂ} (hH : IsTwist H) (e : EigenBasis (H 0)) :
    HasDerivAt (fun s => e.elem (slope H s)) (e.elem (diamagnetic H)) 0 := by
  exact ground_hasDerivAt_elem e hH.hasDerivAt_slope

/-- The fixed change to an eigenbasis preserves the real spectrum. -/
private theorem ground_spectrum_elem {B : Matrix n n ℂ} (e : EigenBasis B)
    (A : Matrix n n ℂ) :
    spectrum ℝ (e.elem A) = spectrum ℝ A := by
  obtain ⟨u, hu⟩ := e.isUnit_vec
  have hstar : e.vecᴴ = (↑(u⁻¹) : Matrix n n ℂ) := by
    calc
      e.vecᴴ = e.vecᴴ * ((u : Matrix n n ℂ) * ↑(u⁻¹)) := by simp
      _ = (e.vecᴴ * (u : Matrix n n ℂ)) * ↑(u⁻¹) :=
        (mul_assoc _ _ _).symm
      _ = ↑(u⁻¹) := by rw [hu, e.star_mul_vec, one_mul]
  unfold EigenBasis.elem
  rw [hstar, ← hu]
  exact spectrum.units_conjugate' (R := ℝ) (a := A) (u := u)

/-- Consequently the fixed change to an eigenbasis preserves the ground energy. -/
private theorem groundEnergy_elem {B : Matrix n n ℂ} (e : EigenBasis B)
    (A : Matrix n n ℂ) :
    groundEnergy (e.elem A) = groundEnergy A := by
  unfold groundEnergy
  rw [ground_spectrum_elem e A]

/-- The linearization of the normalized eigenpair equations is invertible at a simple level. The
first output is the normalization equation, and the second is the eigenvector equation. -/
private theorem simple_ground_linearization_bijective
    (E : n → ℝ) {a : n} (ha : ∀ i, i ≠ a → E a < E i) :
    Function.Bijective (fun p : ℂ × (n → ℂ) =>
      (p.2 a, fun i =>
        ((E i : ℂ) - (E a : ℂ)) * p.2 i -
          (if i = a then p.1 else 0))) := by
  classical
  have hgap (i : n) (hi : i ≠ a) :
      (E i : ℂ) - (E a : ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (ne_of_gt (ha i hi))
  let L : ℂ × (n → ℂ) → ℂ × (n → ℂ) := fun p =>
    (p.2 a, fun i =>
      ((E i : ℂ) - (E a : ℂ)) * p.2 i -
        (if i = a then p.1 else 0))
  let R : ℂ × (n → ℂ) → ℂ × (n → ℂ) := fun q =>
    (-q.2 a, fun i =>
      if i = a then q.1 else q.2 i / ((E i : ℂ) - (E a : ℂ)))
  change Function.Bijective L
  have hleft : Function.LeftInverse R L := by
    rintro ⟨z, v⟩
    apply Prod.ext
    · simp [R, L]
    · funext i
      by_cases hi : i = a
      · subst i
        simp [R, L]
      · simp [R, L, hi, div_eq_mul_inv, hgap i hi,
          mul_comm, mul_left_comm, mul_assoc]
  have hright : Function.RightInverse R L := by
    rintro ⟨c, b⟩
    apply Prod.ext
    · simp [R, L]
    · funext i
      by_cases hi : i = a
      · subst i
        simp [R, L]
      · simp [R, L, hi, div_eq_mul_inv, hgap i hi,
          mul_comm, mul_left_comm, mul_assoc]
  exact ⟨hleft.injective, hright.surjective⟩

/-- The eigenpair linearization, packaged as a real continuous linear equivalence for the implicit
function theorem. Continuity of the inverse follows from finite dimensionality. -/
private theorem simple_ground_linearization_equiv
    (E : n → ℝ) {a : n} (ha : ∀ i, i ≠ a → E a < E i) :
    ∃ L : (ℂ × (n → ℂ)) ≃L[ℝ] (ℂ × (n → ℂ)),
      ∀ p, L p =
        (p.2 a, fun i =>
          ((E i : ℂ) - (E a : ℂ)) * p.2 i -
            (if i = a then p.1 else 0)) := by
  let L : (ℂ × (n → ℂ)) →ₗ[ℝ] (ℂ × (n → ℂ)) :=
    { toFun := fun p =>
        (p.2 a, fun i =>
          ((E i : ℂ) - (E a : ℂ)) * p.2 i -
            (if i = a then p.1 else 0))
      map_add' := by
        intro p q
        apply Prod.ext
        · rfl
        · funext i
          change
            ((E i : ℂ) - (E a : ℂ)) * (p.2 i + q.2 i) -
                (if i = a then p.1 + q.1 else 0) =
              (((E i : ℂ) - (E a : ℂ)) * p.2 i -
                (if i = a then p.1 else 0)) +
              (((E i : ℂ) - (E a : ℂ)) * q.2 i -
                (if i = a then q.1 else 0))
          split_ifs <;> ring
      map_smul' := by
        intro c p
        apply Prod.ext
        · rfl
        · funext i
          change
            ((E i : ℂ) - (E a : ℂ)) * (c • p.2 i) -
                (if i = a then c • p.1 else 0) =
              c • (((E i : ℂ) - (E a : ℂ)) * p.2 i -
                (if i = a then p.1 else 0))
          by_cases hi : i = a
          · simp only [ite_eq_left hi, mul_smul_comm, smul_sub]
          · simp only [ite_eq_right hi, sub_zero, mul_smul_comm] }
  have hL : Function.Bijective L :=
    simple_ground_linearization_bijective E ha
  exact ⟨(LinearEquiv.ofBijective L hL).toContinuousLinearEquiv, fun _ => rfl⟩

/-- Solving the differentiated normalized eigenpair equation gives the usual first-order eigenvector
correction. -/
private theorem simple_ground_first_variation
    (E : n → ℝ) {a : n} (ha : ∀ i, i ≠ a → E a < E i)
    (J : Matrix n n ℂ) {μ : ℂ} {v : n → ℂ}
    (hv : v a = 0)
    (heq : ∀ i,
      ((E i : ℂ) - (E a : ℂ)) * v i -
        (if i = a then μ else 0) = -J i a) :
    μ = J a a ∧
      ∀ i, v i = if i = a then 0 else -J i a / ((E i : ℂ) - (E a : ℂ)) := by
  classical
  have hgap (i : n) (hi : i ≠ a) :
      (E i : ℂ) - (E a : ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (ne_of_gt (ha i hi))
  constructor
  · simpa using heq a
  · intro i
    by_cases hi : i = a
    · subst i
      simpa using hv
    · rw [ite_eq_right hi]
      apply (eq_div_iff (hgap i hi)).2
      simpa [hi, mul_comm] using heq i

private theorem simple_ground_minimizer {H : Matrix n n ℂ} (e : EigenBasis H)
    {a : n} (ha : ∀ i, i ≠ a → e.energy a < e.energy i) (i : n) :
    (∀ j, e.energy i ≤ e.energy j) ↔ i = a := by
  classical
  constructor
  · intro hi
    by_contra hia
    exact (not_le_of_gt (ha i hia)) (hi a)
  · intro hia
    subst i
    intro j
    by_cases hj : j = a
    · subst j
      exact le_rfl
    · exact (ha j hj).le

private theorem simple_groundProb {H : Matrix n n ℂ} (e : EigenBasis H)
    {a : n} (ha : ∀ i, i ≠ a → e.energy a < e.energy i) (i : n) :
    e.groundProb i = if i = a then 1 else 0 := by
  classical
  have hset :
      (Finset.univ.filter fun j : n => ∀ k, e.energy j ≤ e.energy k) = {a} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact simple_ground_minimizer e ha j
  simp only [EigenBasis.groundProb, hset, Finset.card_singleton, Nat.cast_one,
    inv_one, simple_ground_minimizer e ha i]

private theorem simple_expect_groundState {H : Matrix n n ℂ} (e : EigenBasis H)
    {a : n} (ha : ∀ i, i ≠ a → e.energy a < e.energy i) (A : Matrix n n ℂ) :
    expect e.groundState A = e.elem A a a := by
  classical
  rw [e.expect_eq e.elem_groundState A]
  calc
    _ = (e.groundProb a : ℂ) * e.elem A a a := by
      apply Finset.sum_eq_single a
      · intro i _ hi
        simp [simple_groundProb e ha, hi]
      · simp
    _ = _ := by simp [simple_groundProb e ha]

private theorem hermitian_diag_norm_sq {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (i : n) :
    ‖A i i‖ ^ 2 = (A i i).re ^ 2 := by
  have hstar : star (A i i) = A i i :=
    congrArg (fun M : Matrix n n ℂ => M i i) hA
  have him : (A i i).im = 0 := by
    have hh : -(A i i).im = (A i i).im := by
      simpa only [Complex.star_def, Complex.conj_im] using congrArg Complex.im hstar
    linarith
  have hz : A i i = ((A i i).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [hz]
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem simple_ground_fluctuation {H : Matrix n n ℂ} (e : EigenBasis H)
    {a : n} (ha : ∀ i, i ≠ a → e.energy a < e.energy i)
    {J : Matrix n n ℂ} (hJ : J.IsHermitian) :
    e.fluctuation e.groundProb J = 0 := by
  classical
  have henergy (j : n) : e.energy a = e.energy j ↔ j = a := by
    constructor
    · intro hj
      by_contra hja
      exact (ne_of_lt (ha j hja)) hj
    · intro hj
      subst j
      rfl
  have hs :
      (∑ i, ∑ j, if e.energy i = e.energy j then
        e.groundProb i * ‖e.elem J i j‖ ^ 2 else 0) =
        ‖e.elem J a a‖ ^ 2 := by
    calc
      _ = ∑ j, if e.energy a = e.energy j then
          e.groundProb a * ‖e.elem J a j‖ ^ 2 else 0 := by
        apply Finset.sum_eq_single a
        · intro i _ hi
          simp [simple_groundProb e ha, hi]
        · simp
      _ = _ := by
        simp [simple_groundProb e ha, henergy]
  have hm :
      (∑ i, e.groundProb i * (e.elem J i i).re) = (e.elem J a a).re := by
    calc
      _ = e.groundProb a * (e.elem J a a).re := by
        apply Finset.sum_eq_single a
        · intro i _ hi
          simp [simple_groundProb e ha, hi]
        · simp
      _ = _ := by simp [simple_groundProb e ha]
  unfold EigenBasis.fluctuation
  rw [hs, hm, hermitian_diag_norm_sq (e.elem_isHermitian hJ) a, sub_self]

private theorem simple_regularWeight {H : Matrix n n ℂ} (e : EigenBasis H)
    {a : n} (ha : ∀ i, i ≠ a → e.energy a < e.energy i) (V : ℝ)
    {J : Matrix n n ℂ} (hJ : J.IsHermitian) :
    e.regularWeight V e.groundProb J =
      V⁻¹ * (2 * ∑ i, if i = a then 0 else
        ‖e.elem J i a‖ ^ 2 / (e.energy i - e.energy a)) := by
  classical
  let w : n → ℝ := fun i =>
    if i = a then 0 else ‖e.elem J i a‖ ^ 2 / (e.energy i - e.energy a)
  have hnorm (i j : n) : ‖e.elem J i j‖ = ‖e.elem J j i‖ := by
    have hs : star (e.elem J j i) = e.elem J i j :=
      congrArg (fun M : Matrix n n ℂ => M i j) (e.elem_isHermitian hJ)
    calc
      ‖e.elem J i j‖ = ‖star (e.elem J j i)‖ := congrArg norm hs.symm
      _ = ‖e.elem J j i‖ := norm_star _
  have hterm (i j : n) :
      (if e.energy i = e.energy j then 0 else
        (e.groundProb i - e.groundProb j) / (e.energy j - e.energy i) *
          ‖e.elem J i j‖ ^ 2) =
        (if i = a then w j else 0) + (if j = a then w i else 0) := by
    by_cases hi : i = a
    · subst i
      by_cases hj : j = a
      · subst j
        simp [w]
      · have hne : e.energy a ≠ e.energy j := ne_of_lt (ha j hj)
        rw [ite_eq_right hne, ite_eq_left rfl, ite_eq_right hj]
        rw [simple_groundProb e ha a, simple_groundProb e ha j,
          ite_eq_left rfl, ite_eq_right hj, sub_zero, add_zero]
        change (1 : ℝ) / (e.energy j - e.energy a) * ‖e.elem J a j‖ ^ 2 =
          if j = a then 0 else ‖e.elem J j a‖ ^ 2 / (e.energy j - e.energy a)
        rw [ite_eq_right hj, hnorm a j]
        ring
    · by_cases hj : j = a
      · subst j
        have hne : e.energy i ≠ e.energy a := ne_of_gt (ha i hi)
        rw [ite_eq_right hne, ite_eq_right hi, ite_eq_left rfl]
        rw [simple_groundProb e ha i, simple_groundProb e ha a,
          ite_eq_right hi, ite_eq_left rfl, zero_sub, zero_add]
        change (-(1 : ℝ)) / (e.energy a - e.energy i) * ‖e.elem J i a‖ ^ 2 =
          if i = a then 0 else ‖e.elem J i a‖ ^ 2 / (e.energy i - e.energy a)
        rw [ite_eq_right hi,
          show e.energy a - e.energy i = -(e.energy i - e.energy a) by ring,
          neg_div_neg_eq]
        ring
      · simp [w, simple_groundProb e ha, hi, hj]
  have hrow :
      (∑ i, ∑ j, if i = a then w j else 0) = ∑ i, w i := by
    calc
      _ = ∑ j, if a = a then w j else 0 := by
        apply Finset.sum_eq_single a
        · intro i _ hi
          simp [hi]
        · simp
      _ = _ := by simp
  have hcol :
      (∑ i, ∑ j, if j = a then w i else 0) = ∑ i, w i := by
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = (if a = a then w i else 0) := by
        apply Finset.sum_eq_single a
        · intro j _ hj
          simp [hj]
        · simp
      _ = w i := by simp
  have hsum :
      (∑ i, ∑ j, if e.energy i = e.energy j then 0 else
        (e.groundProb i - e.groundProb j) / (e.energy j - e.energy i) *
          ‖e.elem J i j‖ ^ 2) =
        2 * ∑ i, w i := by
    calc
      _ = (∑ i, ∑ j, if i = a then w j else 0) +
          (∑ i, ∑ j, if j = a then w i else 0) := by
        simp_rw [hterm, Finset.sum_add_distrib]
      _ = _ := by
        rw [hrow, hcol]
        ring
  unfold EigenBasis.regularWeight
  change V⁻¹ * _ = V⁻¹ * (2 * ∑ i, w i)
  rw [hsum]

set_option backward.isDefEq.respectTransparency false in
/-- A finite sum of scalar curves can be differentiated term by term. -/
private theorem ground_hasDerivAt_finset_sum {ι : Type*}
    (s : Finset ι) (f : ι → ℝ → ℂ) (f' : ι → ℂ) (t : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) t := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simpa using hasDerivAt_const t (0 : ℂ)
  | @insert i s hi ih =>
      intro hf
      have hs := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have hadd :
          HasDerivAt (fun x => f i x + ∑ j ∈ s, f j x)
            (f' i + ∑ j ∈ s, f' j) t :=
        (hf i (Finset.mem_insert_self i s)).add hs
      simpa only [Finset.sum_insert hi] using hadd

/-- The algebraic part of the second variation, after the normalized eigenvector's first variation
has been determined. -/
private theorem simple_ground_second_variation
    (E : n → ℝ) (a : n) {J : Matrix n n ℂ} (hJ : J.IsHermitian)
    (K : Matrix n n ℂ) (v : n → ℂ) {η : ℂ}
    (hv : ∀ i, v i = if i = a then 0 else
      -J i a / ((E i : ℂ) - (E a : ℂ)))
    (hη : η = K a a + 2 * ∑ i, J a i * v i) :
    η.re = (K a a).re - 2 * ∑ i, if i = a then 0 else
      ‖J i a‖ ^ 2 / (E i - E a) := by
  classical
  have hprod (z : ℂ) :
      star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · change (star z * z).re = ‖z‖ ^ 2
      rw [← Complex.normSq_eq_norm_sq]
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.normSq_apply]
      ring
    · change (star z * z).im = 0
      simp only [Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
  have hterm (i : n) :
      J a i * v i =
        -((if i = a then 0 else ‖J i a‖ ^ 2 / (E i - E a) : ℝ) : ℂ) := by
    rw [hv i]
    by_cases hi : i = a
    · simp [hi]
    · simp only [ite_eq_right hi]
      have hstar : J a i = star (J i a) :=
        (congrArg (fun M : Matrix n n ℂ => M a i) hJ).symm
      calc
        J a i * (-J i a / ((E i : ℂ) - (E a : ℂ))) =
            -(star (J i a) * J i a) / ((E i - E a : ℝ) : ℂ) := by
          rw [hstar]
          push_cast
          ring
        _ = -((‖J i a‖ ^ 2 / (E i - E a) : ℝ) : ℂ) := by
          rw [hprod]
          push_cast
          ring
  have hsum :
      (∑ i, J a i * v i) =
        -((∑ i, if i = a then 0 else ‖J i a‖ ^ 2 / (E i - E a) : ℝ) : ℂ) := by
    calc
      _ = ∑ i, -((if i = a then 0 else
          ‖J i a‖ ^ 2 / (E i - E a) : ℝ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hterm i
      _ = _ := by simp
  rw [hη, hsum]
  simp [Complex.mul_re, sub_eq_add_neg]

private theorem abs_form_le (K : Matrix n n ℂ) (w : n → ℂ) :
    |(star w ⬝ᵥ K *ᵥ w).re| ≤ (∑ i, ∑ j, ‖K i j‖) * ∑ s, ‖w s‖ ^ 2 := by
  have hle : ∀ i, ‖w i‖ ^ 2 ≤ ∑ s, ‖w s‖ ^ 2 := fun i =>
    Finset.single_le_sum (f := fun s => ‖w s‖ ^ 2) (fun s _ => sq_nonneg _) (Finset.mem_univ i)
  calc |(star w ⬝ᵥ K *ᵥ w).re| ≤ ‖star w ⬝ᵥ K *ᵥ w‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ‖w i‖ * ∑ j, ‖K i j‖ * ‖w j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, Pi.star_apply, norm_star]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
        exact Finset.sum_le_sum fun j _ => (norm_mul _ _).le
    _ ≤ ∑ i, ∑ j, ‖K i j‖ * ∑ s, ‖w s‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have h : ‖w i‖ * ‖w j‖ ≤ ∑ s, ‖w s‖ ^ 2 := by
          nlinarith [hle i, hle j, sq_nonneg (‖w i‖ - ‖w j‖)]
        nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg (K i j))]
    _ = (∑ i, ∑ j, ‖K i j‖) * ∑ s, ‖w s‖ ^ 2 := by simp only [Finset.sum_mul]

private theorem star_dotProduct_self (w : n → ℂ) :
    star w ⬝ᵥ w = ((∑ s, ‖w s‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- An eigenvalue is the lowest one if the quadratic form is not below it on the vectors that vanish
in a coordinate in which the eigenvector is one. -/
private theorem eq_groundEnergy {A : Matrix n n ℂ} (hA : A.IsHermitian) {a : n} {μ : ℂ}
    {φ : n → ℂ} (hφ : φ a = 1) (heig : A *ᵥ φ = μ • φ)
    (hgap : ∀ w : n → ℂ, w a = 0 → μ.re * ∑ s, ‖w s‖ ^ 2 ≤ (star w ⬝ᵥ A *ᵥ w).re) :
    μ = (groundEnergy A : ℂ) := by
  have hmove : ∀ v w : n → ℂ, star v ⬝ᵥ A *ᵥ w = star (star w ⬝ᵥ A *ᵥ v) := by
    intro v w
    rw [← star_dotProduct, star_mulVec, hA.eq, ← dotProduct_mulVec]
  have hpos : 0 < ∑ s, ‖φ s‖ ^ 2 := by
    refine Finset.sum_pos' (fun s _ => sq_nonneg _) ⟨a, Finset.mem_univ a, ?_⟩
    rw [hφ]
    norm_num
  have hμ : μ = (μ.re : ℂ) := by
    have h1 := hmove φ φ
    rw [heig, dotProduct_smul, star_dotProduct_self, smul_eq_mul, star_mul', Complex.star_def,
      Complex.conj_ofReal] at h1
    have h2 : ((∑ s, ‖φ s‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    exact (Complex.conj_eq_iff_real.1 (mul_right_cancel₀ h2 h1).symm).elim fun r hr => by
      rw [hr, Complex.ofReal_re]
  have hall : ∀ v : n → ℂ, μ.re * ∑ s, ‖v s‖ ^ 2 ≤ (star v ⬝ᵥ A *ᵥ v).re := by
    intro v
    have hw := hgap (v - v a • φ) (by simp [hφ])
    have h1 : (star (v - v a • φ) ⬝ᵥ A *ᵥ (v - v a • φ)) -
        μ * (star (v - v a • φ) ⬝ᵥ (v - v a • φ)) =
        star v ⬝ᵥ A *ᵥ v - μ * (star v ⬝ᵥ v) := by
      have h2 : A *ᵥ (v - v a • φ) = A *ᵥ v - (μ * v a) • φ := by
        rw [mulVec_sub, mulVec_smul, heig, smul_smul, mul_comm]
      have h3 : star φ ⬝ᵥ A *ᵥ v = μ * (star φ ⬝ᵥ v) := by
        rw [hmove, heig, dotProduct_smul, smul_eq_mul, star_mul', ← star_dotProduct,
          Complex.star_def]
        congr 1
        exact Complex.conj_eq_iff_real.2 ⟨μ.re, hμ⟩
      rw [h2]
      simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, h3]
      ring
    rw [star_dotProduct_self, star_dotProduct_self] at h1
    have h4 := congrArg Complex.re h1
    rw [hμ, Complex.sub_re, Complex.sub_re, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_re] at h4
    linarith
  have hleast : IsLeast (spectrum ℝ A) μ.re := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    let f := EigenBasis.ofHermitian hA
    have hf : f.energy = hA.eigenvalues := rfl
    rw [← hf]
    constructor
    · by_contra hne
      have h1 : ∀ i, f.energy i ≠ μ.re := fun i hi => hne ⟨i, hi⟩
      have h2 : f.vecᴴ *ᵥ φ = 0 := by
        funext i
        have h3 : f.vecᴴ *ᵥ (A *ᵥ φ) = (diagonal fun i => (f.energy i : ℂ)) *ᵥ (f.vecᴴ *ᵥ φ) := by
          rw [mulVec_mulVec, mulVec_mulVec]
          congr 1
          rw [← f.elem_self, EigenBasis.elem, Matrix.mul_assoc _ f.vec, f.vec_mul_star,
            Matrix.mul_one]
        have h4 := congrFun h3 i
        rw [heig, mulVec_smul, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h4
        have h5 : (μ - f.energy i) * (f.vecᴴ *ᵥ φ) i = 0 := by rw [sub_mul, h4, sub_self]
        refine (mul_eq_zero.1 h5).resolve_left fun h6 => h1 i ?_
        rw [sub_eq_zero.1 h6, Complex.ofReal_re]
      have h3 : φ = 0 := by
        rw [← one_mulVec φ, ← f.vec_mul_star, ← mulVec_mulVec, h2, mulVec_zero]
      rw [h3] at hφ
      simp at hφ
    · rintro _ ⟨i, rfl⟩
      have h1 := hall fun s => f.vec s i
      have h2 : A *ᵥ (fun s => f.vec s i) = (f.energy i : ℂ) • fun s => f.vec s i := by
        funext s
        have h := congrFun (congrFun f.mul_vec s) i
        rw [mul_diagonal, mul_apply] at h
        rw [Pi.smul_apply, smul_eq_mul, mul_comm]
        exact h
      have h3 : ∑ s, ‖f.vec s i‖ ^ 2 = 1 := by
        have h := congrFun (congrFun f.star_mul_vec i) i
        rw [mul_apply, one_apply_eq] at h
        have h4 := star_dotProduct_self fun s => f.vec s i
        have h5 : star (fun s => f.vec s i) ⬝ᵥ (fun s => f.vec s i) = 1 := h
        rw [h5] at h4
        exact_mod_cast h4.symm
      rw [h2, dotProduct_smul, star_dotProduct_self, h3, smul_eq_mul, Complex.ofReal_one, mul_one,
        mul_one, Complex.ofReal_re] at h1
      exact h1
  rw [groundEnergy, hleast.csInf_eq]
  exact hμ

/-- The eigenvector of a simple lowest level, normalized by one of its coordinates, is twice
differentiable by the implicit function theorem. -/
private theorem simple_ground_smooth_eigenvector
    {H : ℝ → Matrix n n ℂ} (hH : IsTwist H) (e : EigenBasis (H 0))
    {a : n} (ha : ∀ i, i ≠ a → e.energy a < e.energy i) :
    ∃ (φ φd : ℝ → n → ℂ) (φdd : n → ℂ),
      φ 0 = Pi.single a 1 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), φ s a = 1) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ),
        ∀ i, HasDerivAt (fun t => φ t i) (φd s i) s) ∧
      (∀ i, HasDerivAt (fun s => φd s i) (φdd i) 0) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ),
        ∀ i, (∑ j, e.elem (H s) i j * φ s j) =
          (groundEnergy (H s) : ℂ) * φ s i) := by
  classical
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Matrix n n ℂ, G = fun s => e.elem (H s) := ⟨_, rfl⟩
  have hGs : ∀ s, e.elem (H s) = G s := fun s => by rw [hG]
  have hGC : ∀ i j, ContDiffAt ℝ 2 (fun s => G s i j) 0 := by
    intro i j
    have h1 : (fun s => G s i j) =
        fun s => ∑ k, (∑ l, e.vecᴴ i l * H s l k) * e.vec k j := by
      funext s
      rw [hG]
      simp only [EigenBasis.elem, Matrix.mul_apply]
    rw [h1]
    exact ContDiffAt.sum fun k _ => (ContDiffAt.sum fun l _ =>
      contDiffAt_const.mul (hH.2 l k)).mul contDiffAt_const
  have hG0 : ∀ i j, G 0 i j = if i = j then (e.energy i : ℂ) else 0 := by
    intro i j
    rw [← hGs, e.elem_self, diagonal_apply]
  have hGH : ∀ s, (G s).IsHermitian := fun s => by
    rw [← hGs]
    exact e.elem_isHermitian (hH.1 s)
  obtain ⟨L, hL⟩ := simple_ground_linearization_equiv e.energy ha
  let F : ℝ × (ℂ × (n → ℂ)) → ℂ × (n → ℂ) := fun p =>
    (p.2.2 a, fun i => ∑ j, G p.1 i j * p.2.2 j - p.2.1 * p.2.2 i)
  have hFdef : ∀ s x, F (s, x) = (x.2 a, fun i => ∑ j, G s i j * x.2 j - x.1 * x.2 i) :=
    fun s x => rfl
  let u : ℝ × (ℂ × (n → ℂ)) := (0, ((e.energy a : ℂ), Pi.single a 1))
  have hF : ContDiffAt ℝ 2 F u := by
    have hv : ∀ j, ContDiffAt ℝ 2 (fun p : ℝ × (ℂ × (n → ℂ)) => p.2.2 j) u := fun j =>
      contDiffAt_pi.1 contDiffAt_snd.snd j
    refine (hv a).prodMk (contDiffAt_pi.2 fun i => ?_)
    refine (ContDiffAt.sum fun j _ => ContDiffAt.mul ?_ (hv j)).sub (contDiffAt_snd.fst.mul (hv i))
    exact ContDiffAt.comp (g := fun s => G s i j) u (hGC i j) contDiffAt_fst
  have hF0 : F u = (1, 0) := by
    rw [hFdef]
    ext i
    · simp
    · by_cases hi : i = a
      · subst hi
        simp [hG0]
      · simp [hG0, hi]
  have hder : HasFDerivAt (fun x => F (0, x))
      (L : (ℂ × (n → ℂ)) →L[ℝ] (ℂ × (n → ℂ))) u.2 := by
    have h1 : (fun x : ℂ × (n → ℂ) => F (0, x)) =
        fun x => (x.2 a, fun i => (e.energy i : ℂ) * x.2 i - x.1 * x.2 i) := by
      funext x
      rw [hFdef]
      simp only [hG0, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [h1]
    have hs : ∀ j, HasFDerivAt (fun x : ℂ × (n → ℂ) => x.2 j)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => ℂ) j).comp
          (ContinuousLinearMap.snd ℝ ℂ (n → ℂ))) u.2 := fun j =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => ℂ) j).comp
        (ContinuousLinearMap.snd ℝ ℂ (n → ℂ))).hasFDerivAt
    have hf : HasFDerivAt (fun x : ℂ × (n → ℂ) => x.1)
        (ContinuousLinearMap.fst ℝ ℂ (n → ℂ)) u.2 := hasFDerivAt_fst
    have h2 := (hs a).prodMk (hasFDerivAt_pi.2 fun i =>
      ((hs i).const_mul (e.energy i : ℂ)).sub (hf.mul (hs i)))
    refine h2.congr_fderiv ?_
    ext x
    · simp [hL]
    · rename_i i
      by_cases hi : i = a <;> simp [hL, u, hi]
    · simp [hL]
    · simp [hL, u]
      ring
  have hinv : (fderiv ℝ F u ∘L .inr ℝ ℝ (ℂ × (n → ℂ))).IsInvertible := by
    have h1 : HasFDerivAt (fun x => F (0, x)) (fderiv ℝ F u ∘L .inr ℝ ℝ (ℂ × (n → ℂ))) u.2 :=
      (hF.differentiableAt (by norm_num)).hasFDerivAt.comp u.2 (hasFDerivAt_prodMk_right 0 u.2)
    exact ⟨L, hder.unique h1⟩
  obtain ⟨f, hfdef⟩ : ∃ f, f = hF.implicitFunction two_ne_zero hinv := ⟨_, rfl⟩
  have hf0 : f 0 = ((e.energy a : ℂ), Pi.single a 1) := by
    rw [hfdef]
    exact hF.implicitFunction_apply_self two_ne_zero hinv
  have hfC : ContDiffAt ℝ 2 f 0 := by
    rw [hfdef]
    exact hF.contDiffAt_implicitFunction two_ne_zero hinv
  have hfF : ∀ᶠ s in 𝓝 (0 : ℝ), F (s, f s) = (1, 0) := by
    rw [hfdef, ← hF0]
    exact hF.eventually_apply_implicitFunction two_ne_zero hinv
  have hφC : ∀ i, ContDiffAt ℝ 2 (fun s => (f s).2 i) 0 := contDiffAt_pi.1 hfC.snd
  have hη : Tendsto (fun s => (f s).1.re + ∑ i, ∑ j, ‖(G s - G 0) i j‖) (𝓝 0)
      (𝓝 (e.energy a)) := by
    have h1 : ContinuousAt (fun s => (f s).1.re + ∑ i, ∑ j, ‖G s i j - G 0 i j‖) 0 := by
      refine (Complex.continuous_re.continuousAt.comp hfC.continuousAt.fst).add ?_
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      exact ((hGC i j).continuousAt.sub continuousAt_const).norm
    have h2 := h1.tendsto
    simpa [hf0] using h2
  have hgap : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, i ≠ a →
      (f s).1.re + ∑ i, ∑ j, ‖(G s - G 0) i j‖ < e.energy i := by
    rw [eventually_all]
    intro i
    by_cases hi : i = a
    · exact Eventually.of_forall fun s h => absurd hi h
    · filter_upwards [hη.eventually_lt_const (ha i hi)] with s hs _
      exact hs
  refine ⟨fun s => (f s).2, fun s i => deriv (fun t => (f t).2 i) s,
    fun i => deriv (deriv fun t => (f t).2 i) 0, by simp only [hf0], ?_, ?_, ?_, ?_⟩
  · filter_upwards [hfF] with s hs
    exact congrArg Prod.fst hs
  · rw [eventually_all]
    intro i
    filter_upwards [(hφC i).eventually (by simp)] with s hs
    exact (hs.differentiableAt (by simp)).hasDerivAt
  · intro i
    have h1 : ContDiffAt ℝ 1 (deriv fun t => (f t).2 i) 0 := (hφC i).derivWithin (by norm_num)
    exact (h1.differentiableAt (by simp)).hasDerivAt
  · filter_upwards [hfF, hgap] with s hs hg i
    have h1 : (f s).2 a = 1 := congrArg Prod.fst hs
    have h2 : G s *ᵥ (f s).2 = (f s).1 • (f s).2 := by
      funext i
      have h3 := congrFun (congrArg Prod.snd hs) i
      exact sub_eq_zero.1 h3
    have h4 : (f s).1 = (groundEnergy (G s) : ℂ) := by
      refine eq_groundEnergy (hGH s) h1 h2 fun w hw => ?_
      have h5 : star w ⬝ᵥ G s *ᵥ w = star w ⬝ᵥ G 0 *ᵥ w + star w ⬝ᵥ (G s - G 0) *ᵥ w := by
        rw [sub_mulVec, dotProduct_sub, add_sub_cancel]
      have h6 : (star w ⬝ᵥ G 0 *ᵥ w).re = ∑ i, e.energy i * ‖w i‖ ^ 2 := by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h7 : (G 0 *ᵥ w) i = (e.energy i : ℂ) * w i := by
          simp only [mulVec, dotProduct, hG0, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ite_true]
        rw [h7, Pi.star_apply, Complex.star_def, mul_left_comm, Complex.re_ofReal_mul,
          mul_comm ((starRingEnd ℂ) (w i)), Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      have h8 := (abs_le.1 (abs_form_le (G s - G 0) w)).1
      have h9 : ((f s).1.re + ∑ i, ∑ j, ‖(G s - G 0) i j‖) * ∑ i, ‖w i‖ ^ 2 ≤
          ∑ i, e.energy i * ‖w i‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : i = a
        · rw [hi, hw]
          simp
        · exact mul_le_mul_of_nonneg_right (hg i hi).le (sq_nonneg _)
      rw [h5, Complex.add_re, h6]
      linarith
    have h5 := congrFun h2 i
    rw [h4, ← hGs, groundEnergy_elem] at h5
    exact h5

set_option backward.isDefEq.respectTransparency false in
/-- A local twice differentiable eigenpair for the ground level, in the gauge whose distinguished
coordinate is constant. The derivative witnesses are stated explicitly so that subsequent
calculations need only scalar differentiation. -/
private theorem simple_ground_smooth_eigenpair
    {H : ℝ → Matrix n n ℂ} (hH : IsTwist H) (e : EigenBasis (H 0))
    {a : n} (ha : ∀ i, i ≠ a → e.energy a < e.energy i) :
    ∃ (μ μd : ℝ → ℂ) (μdd : ℂ)
      (φ φd : ℝ → n → ℂ) (φdd : n → ℂ),
      μ 0 = (e.energy a : ℂ) ∧
      φ 0 = Pi.single a 1 ∧
      φd 0 a = 0 ∧
      φdd a = 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), μ s = (groundEnergy (H s) : ℂ)) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt μ (μd s) s) ∧
      HasDerivAt μd μdd 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ),
        ∀ i, HasDerivAt (fun t => φ t i) (φd s i) s) ∧
      (∀ i, HasDerivAt (fun s => φd s i) (φdd i) 0) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ),
        ∀ i, (∑ j, e.elem (H s) i j * φ s j) = μ s * φ s i) := by
  classical
  obtain ⟨φ, φd, φdd, hφ0, hnorm, hφ, hφd, heig⟩ :=
    simple_ground_smooth_eigenvector hH e ha
  have hnorm_local :
      ∀ᶠ s in 𝓝 (0 : ℝ),
        (fun t => φ t a) =ᶠ[𝓝 s] (fun _ => (1 : ℂ)) :=
    eventually_eventually_nhds.mpr hnorm
  have hφda_eventually : ∀ᶠ s in 𝓝 (0 : ℝ), φd s a = 0 := by
    filter_upwards [hφ, hnorm_local] with s hs hsame
    have hc : HasDerivAt (fun t => φ t a) 0 s :=
      (hasDerivAt_const s (1 : ℂ)).congr_of_eventuallyEq hsame
    exact (hs a).unique hc
  have hφda : φd 0 a = 0 := hφda_eventually.self_of_nhds
  have hφdda : φdd a = 0 := by
    have hc : HasDerivAt (fun s => φd s a) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hφda_eventually
    exact (hφd a).unique hc
  let G : ℝ → Matrix n n ℂ := fun s => e.elem (H s)
  let D : ℝ → Matrix n n ℂ := fun s => e.elem (slope H s)
  let J : Matrix n n ℂ := e.elem (current H)
  let K : Matrix n n ℂ := e.elem (diamagnetic H)
  have hG : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt G (D s) s :=
    ground_eventually_hasDerivAt_elem hH e
  have hD : HasDerivAt D K 0 :=
    ground_hasDerivAt_elem_slope hH e
  have hD0 : D 0 = J := rfl
  have hG0 : G 0 = diagonal (fun i => (e.energy i : ℂ)) :=
    e.elem_self
  have hGzero : HasDerivAt G J 0 := by
    simpa only [hD0] using hG.self_of_nhds
  have hφzero : ∀ i, HasDerivAt (fun s => φ s i) (φd 0 i) 0 :=
    hφ.self_of_nhds
  have hsingle_sum (A : Matrix n n ℂ) (i : n) :
      (∑ j, A i j * φ 0 j) = A i a := by
    rw [hφ0]
    simp [Pi.single_apply, mul_ite]
  have hdiag_sum (v : n → ℂ) (i : n) :
      (∑ j, G 0 i j * v j) = (e.energy i : ℂ) * v i := by
    rw [hG0]
    simp [Matrix.diagonal]
  let μ : ℝ → ℂ := fun s => ∑ j, G s a j * φ s j
  let μd : ℝ → ℂ := fun s =>
    ∑ j, (D s a j * φ s j + G s a j * φd s j)
  have hμ0 : μ 0 = (e.energy a : ℂ) := by
    change (∑ j, G 0 a j * φ 0 j) = (e.energy a : ℂ)
    rw [hsingle_sum (G 0) a, hG0]
    simp [Matrix.diagonal]
  have hground :
      ∀ᶠ s in 𝓝 (0 : ℝ), μ s = (groundEnergy (H s) : ℂ) := by
    filter_upwards [hnorm, heig] with s hns hes
    change (∑ j, G s a j * φ s j) = (groundEnergy (H s) : ℂ)
    calc
      _ = (groundEnergy (H s) : ℂ) * φ s a := hes a
      _ = _ := by rw [hns, mul_one]
  have hμ : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt μ (μd s) s := by
    filter_upwards [hG, hφ] with s hGs hφs
    change HasDerivAt (fun t => ∑ j, G t a j * φ t j)
      (∑ j, (D s a j * φ s j + G s a j * φd s j)) s
    refine ground_hasDerivAt_finset_sum Finset.univ
      (fun j t => G t a j * φ t j)
      (fun j => D s a j * φ s j + G s a j * φd s j) s ?_
    intro j _
    exact (hasDerivAt_matrix.mp hGs a j).mul (hφs j)
  have hsum_second :
      (∑ j,
        ((K a j * φ 0 j + J a j * φd 0 j) +
          (J a j * φd 0 j + G 0 a j * φdd j))) =
        K a a + 2 * ∑ j, J a j * φd 0 j := by
    simp only [Finset.sum_add_distrib]
    rw [hsingle_sum K a, hdiag_sum φdd a, hφdda, mul_zero]
    ring
  have hμd :
      HasDerivAt μd (K a a + 2 * ∑ j, J a j * φd 0 j) 0 := by
    have hd :
        HasDerivAt μd
          (∑ j,
            ((K a j * φ 0 j + J a j * φd 0 j) +
              (J a j * φd 0 j + G 0 a j * φdd j))) 0 := by
      change HasDerivAt
        (fun s => ∑ j, (D s a j * φ s j + G s a j * φd s j))
        (∑ j,
          ((K a j * φ 0 j + J a j * φd 0 j) +
            (J a j * φd 0 j + G 0 a j * φdd j))) 0
      refine ground_hasDerivAt_finset_sum Finset.univ
        (fun j s => D s a j * φ s j + G s a j * φd s j)
        (fun j =>
          (K a j * φ 0 j + J a j * φd 0 j) +
            (J a j * φd 0 j + G 0 a j * φdd j)) 0 ?_
      intro j _
      exact ((hasDerivAt_matrix.mp hD a j).mul (hφzero j)).add
        ((hasDerivAt_matrix.mp hGzero a j).mul (hφd j))
    rw [hsum_second] at hd
    exact hd
  refine ⟨μ, μd, K a a + 2 * ∑ j, J a j * φd 0 j,
    φ, φd, φdd, hμ0, hφ0, hφda, hφdda, hground, hμ, hμd, hφ, hφd, ?_⟩
  filter_upwards [heig, hground] with s hes hgs
  intro i
  rw [hgs]
  exact hes i

set_option backward.isDefEq.respectTransparency false in
/-- **Second-order perturbation theory** for a simple lowest level. -/
theorem hasDerivAt_deriv_groundEnergy {H : ℝ → Matrix n n ℂ} (hH : IsTwist H)
    (e : EigenBasis (H 0)) {a : n} (ha : ∀ i, i ≠ a → e.energy a < e.energy i) :
    (∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun θ => groundEnergy (H θ)) s) ∧
    HasDerivAt (deriv fun θ => groundEnergy (H θ))
      ((e.elem (diamagnetic H) a a).re - 2 * ∑ i, if i = a then 0 else
        ‖e.elem (current H) i a‖ ^ 2 / (e.energy i - e.energy a)) 0 := by
  classical
  obtain ⟨μ, μd, μdd, φ, φd, φdd, hμ0, hφ0, hφda, hφdda,
    hground, hμ, hμd, hφ, hφd, heig⟩ :=
    simple_ground_smooth_eigenpair hH e ha
  let G : ℝ → Matrix n n ℂ := fun s => e.elem (H s)
  let D : ℝ → Matrix n n ℂ := fun s => e.elem (slope H s)
  let J : Matrix n n ℂ := e.elem (current H)
  let K : Matrix n n ℂ := e.elem (diamagnetic H)
  have hG : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt G (D s) s :=
    ground_eventually_hasDerivAt_elem hH e
  have hD : HasDerivAt D K 0 :=
    ground_hasDerivAt_elem_slope hH e
  have hD0 : D 0 = J := rfl
  have hG0 : G 0 = diagonal (fun i => (e.energy i : ℂ)) :=
    e.elem_self
  have hGzero : HasDerivAt G J 0 := by
    simpa only [hD0] using hG.self_of_nhds
  have hμzero : HasDerivAt μ (μd 0) 0 := hμ.self_of_nhds
  have hφzero : ∀ i, HasDerivAt (fun s => φ s i) (φd 0 i) 0 :=
    hφ.self_of_nhds
  have heigG :
      ∀ᶠ s in 𝓝 (0 : ℝ),
        ∀ i, (∑ j, G s i j * φ s j) = μ s * φ s i :=
    heig
  have heigG_local :
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ t in 𝓝 s,
        ∀ i, (∑ j, G t i j * φ t j) = μ t * φ t i :=
    eventually_eventually_nhds.mpr heigG
  have hdiffeq :
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i,
        (∑ j, (D s i j * φ s j + G s i j * φd s j)) =
          μd s * φ s i + μ s * φd s i := by
    filter_upwards [hG, hφ, hμ, heigG_local] with s hGs hφs hμs hes
    intro i
    have hleft :
        HasDerivAt (fun t => ∑ j, G t i j * φ t j)
          (∑ j, (D s i j * φ s j + G s i j * φd s j)) s := by
      refine ground_hasDerivAt_finset_sum Finset.univ
        (fun j t => G t i j * φ t j)
        (fun j => D s i j * φ s j + G s i j * φd s j) s ?_
      intro j _
      exact (hasDerivAt_matrix.mp hGs i j).mul (hφs j)
    have hright := hμs.mul (hφs i)
    exact hleft.unique
      (hright.congr_of_eventuallyEq (hes.mono fun t ht => ht i))
  have hsingle_sum (A : Matrix n n ℂ) (i : n) :
      (∑ j, A i j * φ 0 j) = A i a := by
    rw [hφ0]
    simp [Pi.single_apply, mul_ite]
  have hdiag_sum (v : n → ℂ) (i : n) :
      (∑ j, G 0 i j * v j) = (e.energy i : ℂ) * v i := by
    rw [hG0]
    simp [Matrix.diagonal]
  have hfirst :
      ∀ i, ((e.energy i : ℂ) - (e.energy a : ℂ)) * φd 0 i -
        (if i = a then μd 0 else 0) = -J i a := by
    intro i
    have hi := hdiffeq.self_of_nhds i
    rw [Finset.sum_add_distrib, hD0, hsingle_sum J i,
      hdiag_sum (φd 0) i, hμ0] at hi
    have hφterm :
        μd 0 * φ 0 i = if i = a then μd 0 else 0 := by
      rw [hφ0]
      simp [Pi.single_apply, mul_ite]
    rw [hφterm] at hi
    linear_combination hi
  obtain ⟨hμfirst, hv⟩ :=
    simple_ground_first_variation e.energy ha J hφda hfirst
  have hleft_second :
      HasDerivAt
        (fun s => ∑ j, (D s a j * φ s j + G s a j * φd s j))
        (∑ j,
          ((K a j * φ 0 j + J a j * φd 0 j) +
            (J a j * φd 0 j + G 0 a j * φdd j))) 0 := by
    refine ground_hasDerivAt_finset_sum Finset.univ
      (fun j s => D s a j * φ s j + G s a j * φd s j)
      (fun j =>
        (K a j * φ 0 j + J a j * φd 0 j) +
          (J a j * φd 0 j + G 0 a j * φdd j)) 0 ?_
    intro j _
    exact ((hasDerivAt_matrix.mp hD a j).mul (hφzero j)).add
      ((hasDerivAt_matrix.mp hGzero a j).mul (hφd j))
  have hright_second :=
    (hμd.mul (hφzero a)).add (hμzero.mul (hφd a))
  have hsecond_eq := hleft_second.unique
    (hright_second.congr_of_eventuallyEq (hdiffeq.mono fun s hs => hs a))
  have hsum_second :
      (∑ j,
        ((K a j * φ 0 j + J a j * φd 0 j) +
          (J a j * φd 0 j + G 0 a j * φdd j))) =
        K a a + 2 * ∑ j, J a j * φd 0 j := by
    simp only [Finset.sum_add_distrib]
    rw [hsingle_sum K a, hdiag_sum φdd a, hφdda, mul_zero]
    ring
  have hφa : φ 0 a = 1 := by
    rw [hφ0]
    simp
  have hsecond : μdd = K a a + 2 * ∑ j, J a j * φd 0 j := by
    rw [hsum_second, hφa, hφda, hφdda] at hsecond_eq
    simpa only [mul_one, mul_zero, zero_add, add_zero] using hsecond_eq.symm
  have hcurv :
      μdd.re = (K a a).re - 2 * ∑ i, if i = a then 0 else
        ‖J i a‖ ^ 2 / (e.energy i - e.energy a) :=
    simple_ground_second_variation e.energy a
      (e.elem_isHermitian hH.current_isHermitian) K (φd 0) hv hsecond
  have hground_re :
      (fun s => (μ s).re) =ᶠ[𝓝 (0 : ℝ)] (fun s => groundEnergy (H s)) := by
    filter_upwards [hground] with s hs
    rw [hs]
    rfl
  have hground_re_local :
      ∀ᶠ s in 𝓝 (0 : ℝ),
        (fun t => (μ t).re) =ᶠ[𝓝 s] (fun t => groundEnergy (H t)) :=
    eventually_eventually_nhds.mpr hground_re
  have hgroundDeriv :
      ∀ᶠ s in 𝓝 (0 : ℝ),
        HasDerivAt (fun θ => groundEnergy (H θ)) (μd s).re s := by
    filter_upwards [hμ, hground_re_local] with s hs hsame
    have hre : HasDerivAt (fun t => (μ t).re) (μd s).re s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hs
    exact hre.congr_of_eventuallyEq hsame.symm
  have hgroundDeriv_eq :
      (deriv fun θ => groundEnergy (H θ)) =ᶠ[𝓝 (0 : ℝ)]
        (fun s => (μd s).re) :=
    hgroundDeriv.mono fun s hs => hs.deriv
  have hdreal : HasDerivAt (fun s => (μd s).re) μdd.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hμd
  constructor
  · exact hgroundDeriv.mono fun s hs => hs.differentiableAt
  · have hd := hdreal.congr_of_eventuallyEq hgroundDeriv_eq
    rw [hcurv] at hd
    exact hd

/-- **Theorem 2, item 1, simple ground state.** If the ground state at `θ = 0` is not degenerate,
the stiffness and the Drude weight at temperature zero are equal, and both are the curvature
`V⁻¹ ∂²E₀/∂θ²` of the lowest eigenvalue. -/
theorem theorem_2_simple_ground_state [Nonempty n] {H : ℝ → Matrix n n ℂ} (hH : IsTwist H)
    (e : EigenBasis (H 0)) {a : n} (ha : ∀ i, i ≠ a → e.energy a < e.energy i) {V : ℝ}
    (hV : 0 < V) :
    stiffnessZero V H =
      ((V⁻¹ * deriv (deriv fun θ => groundEnergy (H θ)) 0 : ℝ) : EReal) ∧
    e.drudeZero V (current H) (diamagnetic H) =
      V⁻¹ * deriv (deriv fun θ => groundEnergy (H θ)) 0 := by
  classical
  have hcurv := (hasDerivAt_deriv_groundEnergy hH e ha).2.deriv
  have hfluct : e.fluctuation e.groundProb (current H) = 0 :=
    simple_ground_fluctuation e ha hH.current_isHermitian
  have hvalue :
      V⁻¹ * (expect e.groundState (diamagnetic H)).re -
          e.regularWeight V e.groundProb (current H) =
        V⁻¹ * deriv (deriv fun θ => groundEnergy (H θ)) 0 := by
    rw [simple_expect_groundState e ha (diamagnetic H),
      simple_regularWeight e ha V hH.current_isHermitian, hcurv]
    ring
  constructor
  · have hs := (tendsto_stiffness hH e hV).limUnder_eq
    rw [ite_eq_left hfluct, hvalue] at hs
    exact hs
  · exact (e.tendsto_drude V (current H) (diamagnetic H)).limUnder_eq.trans hvalue

end MazurDual
