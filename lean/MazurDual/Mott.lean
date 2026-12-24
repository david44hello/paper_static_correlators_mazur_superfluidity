/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Theorem2

/-!
# The strong-coupling expansion of a hopping model

The Hamiltonian is `-t (T + T† + Y) + U D`, where `D` counts the excitations of an occupation. Every
hop changes the parity of the occupation, and all occupations without excitation are even. So the
corrections to the leading order come with two more powers of `t / U`.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace

namespace MazurDual

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The properties of the hops that the expansion uses. `T` hops forward in one direction, `Y`
contains the hops in all other directions, `D` counts excitations, `o` is the oriented dipole and
`par` the parity of an occupation. -/
structure IsHopModel (T Y : Matrix n n ℂ) (D : n → ℕ) (o : n → ℝ) (par : n → ZMod 2) : Prop where
  isHermitian_Y : Y.IsHermitian
  parity_T : ∀ s s', T s s' ≠ 0 → par s = par s' + 1
  parity_Y : ∀ s s', Y s s' ≠ 0 → par s = par s' + 1
  even : ∀ s, D s = 0 → par s = 0
  exists_ground : ∃ s, D s = 0
  dipole_ground : ∀ s, D s = 0 → o s = 0
  forward : ∀ s s', D s' = 0 → T s s' ≠ 0 → D s = 1 ∧ o s = 1
  backward : ∀ s s', D s' = 0 → T s' s ≠ 0 → D s = 1 ∧ o s = -1
  transverse : ∀ s s', D s' = 0 → Y s s' ≠ 0 → D s = 1 ∧ o s = 0

/-- The Hamiltonian `-t (T + T† + Y) + U D`. -/
noncomputable def strongHam (T Y : Matrix n n ℂ) (D : n → ℕ) (t U : ℝ) : Matrix n n ℂ :=
  -(t : ℂ) • (T + Tᴴ + Y) + diagonal fun s => ((U * D s : ℝ) : ℂ)

/-- The part of a vector without excitations. -/
def groundPart (D : n → ℕ) (ψ : n → ℂ) : n → ℂ := fun s => if D s = 0 then ψ s else 0

/-! ## Matrices as operators on the Euclidean space -/

/-- A matrix as an operator on the Euclidean space. -/
noncomputable abbrev euclid (A : Matrix n n ℂ) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A

theorem euclid_apply (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) (s : n) :
    euclid A v s = ∑ s', A s s' * v s' := by
  have := congrFun (Matrix.ofLp_toEuclideanCLM A v) s
  simpa [mulVec, dotProduct] using this

theorem euclid_diagonal (d : n → ℂ) (v : EuclideanSpace ℂ n) (s : n) :
    euclid (diagonal d) v s = d s * v s := by
  rw [euclid_apply]
  simp [diagonal_apply]

theorem inner_euclid (A : Matrix n n ℂ) (u v : EuclideanSpace ℂ n) :
    ⟪u, euclid A v⟫_ℂ = ⟪euclid Aᴴ u, v⟫_ℂ := by
  have h : euclid Aᴴ = ContinuousLinearMap.adjoint (euclid A) := by
    rw [← star_eq_conjTranspose, euclid, map_star]
    rfl
  rw [h, ContinuousLinearMap.adjoint_inner_left]

theorem star_dotProduct_euclid (A : Matrix n n ℂ) (v : n → ℂ) :
    star v ⬝ᵥ A *ᵥ v = ⟪WithLp.toLp 2 v, euclid A (WithLp.toLp 2 v)⟫_ℂ := by
  rw [toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]

theorem sum_norm_sq_mulVec (A : Matrix n n ℂ) (v : n → ℂ) :
    ∑ s, ‖(A *ᵥ v) s‖ ^ 2 = ‖euclid A (WithLp.toLp 2 v)‖ ^ 2 := by
  rw [toEuclideanCLM_toLp, EuclideanSpace.norm_sq_eq]

theorem norm_euclid_le {A : Matrix n n ℂ} {B b : ℝ} (hA : ‖euclid A‖ ≤ B)
    {v : EuclideanSpace ℂ n} (hv : ‖v‖ ≤ b) : ‖euclid A v‖ ≤ B * b :=
  ((euclid A).le_of_opNorm_le hA v).trans
    (mul_le_mul_of_nonneg_left hv ((norm_nonneg _).trans hA))

theorem inner_eq_zero_of {u v : EuclideanSpace ℂ n} (h : ∀ s, u s = 0 ∨ v s = 0) :
    ⟪u, v⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  rcases h s with h | h <;> simp [h]

theorem abs_re_inner_le {u v : EuclideanSpace ℂ n} {a b : ℝ} (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) :
    |(⟪u, v⟫_ℂ).re| ≤ a * b :=
  (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm u v).trans
    (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)))

theorem re_inner_symm (u v : EuclideanSpace ℂ n) : (⟪u, v⟫_ℂ).re = (⟪v, u⟫_ℂ).re := by
  rw [← inner_conj_symm, Complex.conj_re]

theorem re_inner_self (u : EuclideanSpace ℂ n) : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

theorem norm_le_of_entry {a b : EuclideanSpace ℂ n} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s, ‖a s‖ ≤ c * ‖b s‖) : ‖a‖ ≤ c * ‖b‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (norm_nonneg b))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h s) 2

theorem re_inner_diagonal (d : n → ℝ) (u : EuclideanSpace ℂ n) :
    (⟪u, euclid (diagonal fun s => (d s : ℂ)) u⟫_ℂ).re = ∑ s, d s * ‖u s‖ ^ 2 := by
  rw [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [euclid_diagonal, RCLike.inner_apply, mul_assoc, Complex.re_ofReal_mul, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-! ## Parity -/

/-- The vector lives on the basis states of parity `c`. -/
def HasParity (par : n → ZMod 2) (c : ZMod 2) (v : EuclideanSpace ℂ n) : Prop :=
  ∀ s, par s ≠ c → v s = 0

/-- The matrix connects only basis states of different parity. -/
def FlipsParity (par : n → ZMod 2) (A : Matrix n n ℂ) : Prop :=
  ∀ s s', A s s' ≠ 0 → par s = par s' + 1

variable {par : n → ZMod 2}

omit [Fintype n] [DecidableEq n] in
theorem FlipsParity.add {A A' : Matrix n n ℂ} (h : FlipsParity par A) (h' : FlipsParity par A') :
    FlipsParity par (A + A') := by
  intro s s' hs
  by_cases h0 : A s s' = 0
  · exact h' s s' fun h1 => hs (by simp [h0, h1])
  · exact h s s' h0

omit [Fintype n] [DecidableEq n] in
theorem FlipsParity.sub {A A' : Matrix n n ℂ} (h : FlipsParity par A) (h' : FlipsParity par A') :
    FlipsParity par (A - A') := by
  intro s s' hs
  by_cases h0 : A s s' = 0
  · exact h' s s' fun h1 => hs (by simp [h0, h1])
  · exact h s s' h0

omit [Fintype n] [DecidableEq n] in
theorem FlipsParity.conjTranspose {A : Matrix n n ℂ} (h : FlipsParity par A) :
    FlipsParity par Aᴴ := by
  intro s s' hs
  have h1 := h s' s fun h0 => hs (by simp [conjTranspose_apply, h0])
  rw [h1, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]

theorem HasParity.flip {A : Matrix n n ℂ} (hA : FlipsParity par A) {c c' : ZMod 2}
    (hc : c' = c + 1) {v : EuclideanSpace ℂ n} (hv : HasParity par c v) :
    HasParity par c' (euclid A v) := by
  intro s hs
  rw [euclid_apply]
  refine Finset.sum_eq_zero fun s' _ => ?_
  by_cases h0 : A s s' = 0
  · rw [h0, zero_mul]
  · rw [hv s' fun h1 => hs (by rw [hA s s' h0, h1, hc]), mul_zero]

theorem HasParity.diagonal {d : n → ℂ} {c : ZMod 2} {v : EuclideanSpace ℂ n}
    (hv : HasParity par c v) : HasParity par c (euclid (Matrix.diagonal d) v) := by
  intro s hs
  rw [euclid_diagonal, hv s hs, mul_zero]

omit [Fintype n] [DecidableEq n] in
theorem HasParity.add {c : ZMod 2} {v v' : EuclideanSpace ℂ n} (hv : HasParity par c v)
    (hv' : HasParity par c v') : HasParity par c (v + v') := by
  intro s hs
  rw [PiLp.add_apply, hv s hs, hv' s hs, add_zero]

omit [DecidableEq n] in
theorem HasParity.inner_eq_zero {c c' : ZMod 2} (hc : c ≠ c') {u v : EuclideanSpace ℂ n}
    (hu : HasParity par c u) (hv : HasParity par c' v) : ⟪u, v⟫_ℂ = 0 := by
  classical
  refine inner_eq_zero_of fun s => ?_
  by_cases h : par s = c
  · exact Or.inr (hv s (h ▸ hc))
  · exact Or.inl (hu s h)

/-- The mean value of a Hermitian matrix that flips the parity. -/
theorem re_inner_flip {A : Matrix n n ℂ} (hA : A.IsHermitian) (hflip : FlipsParity par A)
    {e q : EuclideanSpace ℂ n} (he : HasParity par 0 e) (hq : HasParity par 1 q) :
    (⟪e + q, euclid A (e + q)⟫_ℂ).re = 2 * (⟪euclid A e, q⟫_ℂ).re := by
  have h1 : ⟪e, euclid A e⟫_ℂ = 0 := he.inner_eq_zero (by decide) (he.flip hflip (c' := 1) rfl)
  have h2 : ⟪q, euclid A q⟫_ℂ = 0 := hq.inner_eq_zero (by decide) (hq.flip hflip (c' := 0) rfl)
  have h3 : ⟪e, euclid A q⟫_ℂ = ⟪euclid A e, q⟫_ℂ := by rw [inner_euclid, hA.eq]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h1, h2, h3, zero_add, add_zero,
    Complex.add_re, re_inner_symm q]
  ring

/-! ## The ground state -/

omit [Fintype n] [DecidableEq n] in
theorem norm_le_of_level {z x : ℂ} {d t U : ℝ} (hU : 0 < U) (hd : U ≤ d)
    (h : (d : ℂ) * z = t * x) (ht : 0 ≤ t) : ‖z‖ ≤ t / U * ‖x‖ := by
  have h1 : d * ‖z‖ = t * ‖x‖ := by
    have := congrArg norm h
    rwa [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht,
      Real.norm_of_nonneg (hU.le.trans hd)] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ hU, ← h1, mul_comm]
  exact mul_le_mul_of_nonneg_right hd (norm_nonneg z)

variable {T Y : Matrix n n ℂ} {D : n → ℕ} {o : n → ℝ}

omit [Fintype n] [DecidableEq n] in
theorem IsHopModel.flips (h : IsHopModel T Y D o par) : FlipsParity par (T + Tᴴ + Y) :=
  (FlipsParity.add h.parity_T (FlipsParity.conjTranspose h.parity_T)).add h.parity_Y

omit [Fintype n] [DecidableEq n] in
theorem IsHopModel.isHermitian (h : IsHopModel T Y D o par) : (T + Tᴴ + Y).IsHermitian :=
  (isHermitian_add_transpose_self T).add h.isHermitian_Y

/-- The ground state is the sum of its part `g` without excitations, a part `w` of even parity that
is of second order in `t / U`, and a part `q` of odd parity that agrees with `(t / U) X g` up to
third order. -/
theorem ground_split (h : IsHopModel T Y D o par) {B : ℝ} (hB : 1 ≤ B)
    (hX : ‖euclid (T + Tᴴ + Y)‖ ≤ B) {t U E : ℝ} (ht : 0 < t) (htU : t ≤ U)
    {ψ : EuclideanSpace ℂ n} (hψ : ‖ψ‖ = 1)
    (heig : -(t : ℂ) • euclid (T + Tᴴ + Y) ψ +
      (U : ℂ) • euclid (diagonal fun s => ((D s : ℝ) : ℂ)) ψ = (E : ℂ) • ψ) (hE : E ≤ 0) :
    ∃ g w q : EuclideanSpace ℂ n, ψ = g + w + q ∧ (∀ s, g s = if D s = 0 then ψ s else 0) ∧
      HasParity par 0 g ∧ HasParity par 0 w ∧ HasParity par 1 q ∧ ‖g‖ ≤ 1 ∧
      ‖w‖ ≤ (t / U) ^ 2 * B ^ 2 ∧ ‖q‖ ≤ t / U * B ∧
      ‖q - ((t / U : ℝ) : ℂ) • euclid (T + Tᴴ + Y) g‖ ≤ 3 * (t / U) ^ 3 * B ^ 3 ∧
      ‖g‖ ^ 2 + ‖w‖ ^ 2 + ‖q‖ ^ 2 = 1 ∧
      -(t ^ 2 / U) * (‖euclid (T + Tᴴ + Y) g‖ ^ 2 + 2 * (t / U) ^ 2 * B ^ 4) ≤ E := by
  set X := T + Tᴴ + Y with hXdef
  have hU : 0 < U := ht.trans_le htU
  set r := t / U with hr
  have hr0 : 0 < r := div_pos ht hU
  have hflip : FlipsParity par X := h.flips
  let g : EuclideanSpace ℂ n := WithLp.toLp 2 fun s => if D s = 0 then ψ s else 0
  let w : EuclideanSpace ℂ n :=
    WithLp.toLp 2 fun s => if D s = 0 then 0 else if par s = 0 then ψ s else 0
  let q : EuclideanSpace ℂ n := WithLp.toLp 2 fun s => if par s = 0 then 0 else ψ s
  have hgs : ∀ s, g s = if D s = 0 then ψ s else 0 := fun s => rfl
  have hws : ∀ s, w s = if D s = 0 then 0 else if par s = 0 then ψ s else 0 := fun s => rfl
  have hqs : ∀ s, q s = if par s = 0 then 0 else ψ s := fun s => rfl
  have hodd : ∀ s, par s ≠ 0 → D s ≠ 0 := fun s hs h0 => hs (h.even s h0)
  have hsum : ψ = g + w + q := by
    ext s
    rw [PiLp.add_apply, PiLp.add_apply, hgs, hws, hqs]
    by_cases h0 : D s = 0
    · simp [h0, h.even s h0]
    · by_cases h1 : par s = 0 <;> simp [h0, h1]
  have hg : HasParity par 0 g := fun s hs => by simp [hgs, hodd s hs]
  have hw : HasParity par 0 w := fun s hs => by simp [hws, hs]
  have hq : HasParity par 1 q := fun s hs => by
    have : par s = 0 := by
      generalize par s = c at hs
      revert hs
      revert c
      decide
    simp [hqs, this]
  have hnorm : ‖g‖ ^ 2 + ‖w‖ ^ 2 + ‖q‖ ^ 2 = 1 := by
    rw [← one_pow 2, ← hψ, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hgs, hws, hqs]
    by_cases h0 : D s = 0
    · simp [h0, h.even s h0]
    · by_cases h1 : par s = 0 <;> simp [h0, h1]
  have hg1 : ‖g‖ ≤ 1 := by
    nlinarith [sq_nonneg ‖w‖, sq_nonneg ‖q‖, norm_nonneg g]
  have he1 : ‖g + w‖ ≤ 1 := by
    rw [← hψ, ← one_mul ‖ψ‖]
    refine norm_le_of_entry zero_le_one fun s => ?_
    rw [PiLp.add_apply, hgs, hws]
    by_cases h0 : D s = 0
    · simp [h0]
    · by_cases h1 : par s = 0 <;> simp [h0, h1]
  -- the eigenvalue equation at one basis state
  have hlevel : ∀ s, ((U * D s - E : ℝ) : ℂ) * ψ s = t * euclid X ψ s := by
    intro s
    have h1 := congrArg (fun v : EuclideanSpace ℂ n => v s) heig
    simp only [PiLp.add_apply, PiLp.smul_apply, euclid_diagonal, smul_eq_mul] at h1
    push_cast at h1 ⊢
    linear_combination h1
  have hge : ∀ s, D s ≠ 0 → U ≤ U * D s - E := by
    intro s hs
    have : (1 : ℝ) ≤ D s := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hs
    nlinarith
  have hXodd : ∀ s, par s ≠ 0 → euclid X ψ s = euclid X (g + w) s := by
    intro s hs
    have h1 : euclid X q s = 0 := (hq.flip hflip (c' := 0) rfl) s hs
    conv_lhs => rw [hsum, map_add, PiLp.add_apply, h1, add_zero]
  have hXeven : ∀ s, par s = 0 → euclid X ψ s = euclid X q s := by
    intro s hs
    have h1 : euclid X (g + w) s = 0 :=
      ((hg.add hw).flip hflip (c' := 1) rfl) s (by rw [hs]; decide)
    conv_lhs => rw [hsum, map_add, PiLp.add_apply, h1, zero_add]
  have hq1 : ‖q‖ ≤ r * B := by
    have h1 : ‖q‖ ≤ r * ‖euclid X (g + w)‖ := by
      refine norm_le_of_entry hr0.le fun s => ?_
      rw [hqs]
      by_cases h1 : par s = 0
      · rw [ite_eq_left h1, norm_zero]
        positivity
      · rw [ite_eq_right h1, ← hXodd s h1]
        exact norm_le_of_level hU (hge s (hodd s h1)) (hlevel s) ht.le
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hr0.le)
    simpa using norm_euclid_le hX he1
  have hw1 : ‖w‖ ≤ r ^ 2 * B ^ 2 := by
    have h1 : ‖w‖ ≤ r * ‖euclid X q‖ := by
      refine norm_le_of_entry hr0.le fun s => ?_
      rw [hws]
      by_cases h0 : D s = 0
      · rw [ite_eq_left h0, norm_zero]
        positivity
      · by_cases h1 : par s = 0
        · rw [ite_eq_right h0, ite_eq_left h1, ← hXeven s h1]
          exact norm_le_of_level hU (hge s h0) (hlevel s) ht.le
        · rw [ite_eq_right h0, ite_eq_right h1, norm_zero]
          positivity
    refine (h1.trans (mul_le_mul_of_nonneg_left (norm_euclid_le hX hq1) hr0.le)).trans_eq ?_
    ring
  -- the energy
  have henergy : E = -(2 * t) * (⟪euclid X (g + w), q⟫_ℂ).re + U * ∑ s, (D s : ℝ) * ‖ψ s‖ ^ 2 := by
    have h1 := congrArg (fun v => (⟪ψ, v⟫_ℂ).re) heig
    simp only [inner_add_right, inner_smul_right, Complex.add_re] at h1
    rw [← Complex.ofReal_neg, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      re_inner_self, hψ, re_inner_diagonal (fun s => (D s : ℝ))] at h1
    have h2 := re_inner_flip h.isHermitian hflip (hg.add hw) hq
    rw [← hsum] at h2
    rw [h2] at h1
    linarith
  have hDq : ‖q‖ ^ 2 ≤ ∑ s, (D s : ℝ) * ‖ψ s‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [hqs]
    by_cases h1 : par s = 0
    · rw [ite_eq_left h1, norm_zero, zero_pow two_ne_zero]
      positivity
    · rw [ite_eq_right h1]
      have : (1 : ℝ) ≤ D s := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (hodd s h1)
      nlinarith [sq_nonneg ‖ψ s‖]
  have hEabs : |E| ≤ 2 * t * r * B ^ 2 := by
    have h1 := abs_re_inner_le (norm_euclid_le hX he1) hq1
    have h2 := (abs_le.1 h1).2
    rw [abs_of_nonpos hE]
    have h3 : 0 ≤ U * ∑ s, (D s : ℝ) * ‖ψ s‖ ^ 2 := by positivity
    nlinarith
  -- the odd part to third order
  have hsupp : ∀ s, D s ≠ 1 → euclid X g s = 0 := by
    intro s hs
    rw [euclid_apply]
    refine Finset.sum_eq_zero fun s' _ => ?_
    by_cases h0 : D s' = 0
    · have : X s s' = 0 := by
        have h1 : T s s' = 0 := by
          by_contra h1
          exact hs (h.forward s s' h0 h1).1
        have h2 : T s' s = 0 := by
          by_contra h2
          exact hs (h.backward s s' h0 h2).1
        have h3 : Y s s' = 0 := by
          by_contra h3
          exact hs (h.transverse s s' h0 h3).1
        simp [hXdef, conjTranspose_apply, h1, h2, h3]
      rw [this, zero_mul]
    · rw [hgs, ite_eq_right h0, mul_zero]
  have hδ : ‖q - ((r : ℝ) : ℂ) • euclid X g‖ ≤ 3 * r ^ 3 * B ^ 3 := by
    let a : EuclideanSpace ℂ n := WithLp.toLp 2 fun s =>
      if par s = 0 then 0 else (t : ℂ) / ((U * D s - E : ℝ) : ℂ) * euclid X w s
    have has : ∀ s, a s =
        if par s = 0 then 0 else (t : ℂ) / ((U * D s - E : ℝ) : ℂ) * euclid X w s := fun s => rfl
    have ha : ‖a‖ ≤ r * ‖euclid X w‖ := by
      refine norm_le_of_entry hr0.le fun s => ?_
      rw [has]
      by_cases h1 : par s = 0
      · rw [ite_eq_left h1, norm_zero]
        positivity
      · rw [ite_eq_right h1]
        have hd := hge s (hodd s h1)
        refine norm_le_of_level hU hd ?_ ht.le
        have : ((U * D s - E : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (hU.trans_le hd).ne'
        field_simp
    have hb : ‖(q - ((r : ℝ) : ℂ) • euclid X g) - a‖ ≤ t * |E| / U ^ 2 * ‖euclid X g‖ := by
      refine norm_le_of_entry (by positivity) fun s => ?_
      rw [PiLp.sub_apply, PiLp.sub_apply, PiLp.smul_apply, has, hqs, smul_eq_mul]
      by_cases h1 : par s = 0
      · have h2 : euclid X g s = 0 := (hg.flip hflip (c' := 1) rfl) s (by rw [h1]; decide)
        simp [h1, h2]
      · rw [ite_eq_right h1, ite_eq_right h1]
        have hd := hge s (hodd s h1)
        have hd0 : ((U * D s - E : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hU.trans_le hd).ne'
        have h2 : ψ s = (t : ℂ) / ((U * D s - E : ℝ) : ℂ) * (euclid X g s + euclid X w s) := by
          have h3 := hlevel s
          rw [hXodd s h1, map_add, PiLp.add_apply] at h3
          rw [div_mul_eq_mul_div, eq_div_iff hd0, ← h3, mul_comm]
        by_cases h3 : D s = 1
        · have h4 : ψ s - ((r : ℝ) : ℂ) * euclid X g s -
              (t : ℂ) / ((U * D s - E : ℝ) : ℂ) * euclid X w s =
              ((t / (U * D s - E) - t / U : ℝ) : ℂ) * euclid X g s := by
            rw [h2, hr]
            push_cast
            ring
          rw [h4, norm_mul, Complex.norm_real]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [h3, Nat.cast_one, mul_one, Real.norm_eq_abs]
          have hUE : 0 < U - E := by linarith
          have h5 : t / (U - E) - t / U = t * E / ((U - E) * U) := by
            field_simp
            ring
          rw [h5, abs_div, abs_mul, abs_of_pos ht, abs_of_pos (mul_pos hUE hU)]
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          nlinarith
        · rw [h2, hsupp s h3]
          simp
    have h1 : ‖q - ((r : ℝ) : ℂ) • euclid X g‖ ≤ ‖(q - ((r : ℝ) : ℂ) • euclid X g) - a‖ + ‖a‖ := by
      simpa using norm_add_le ((q - ((r : ℝ) : ℂ) • euclid X g) - a) a
    have h2 : ‖euclid X g‖ ≤ B * 1 := norm_euclid_le hX hg1
    have h3 : ‖euclid X w‖ ≤ B * (r ^ 2 * B ^ 2) := norm_euclid_le hX hw1
    have h4 : t * |E| / U ^ 2 ≤ 2 * r ^ 3 * B ^ 2 := by
      have : t * |E| / U ^ 2 ≤ t * (2 * t * r * B ^ 2) / U ^ 2 := by gcongr
      refine this.trans_eq ?_
      rw [hr]
      field_simp
    calc _ ≤ t * |E| / U ^ 2 * ‖euclid X g‖ + r * ‖euclid X w‖ := h1.trans (add_le_add hb ha)
      _ ≤ 2 * r ^ 3 * B ^ 2 * (B * 1) + r * (B * (r ^ 2 * B ^ 2)) := by gcongr
      _ = 3 * r ^ 3 * B ^ 3 := by ring
  have hElow : -(t ^ 2 / U) * (‖euclid X g‖ ^ 2 + 2 * r ^ 2 * B ^ 4) ≤ E := by
    have h1 := (abs_le.1 (abs_re_inner_le (norm_euclid_le hX hw1) hq1)).2
    have h2 : (⟪euclid X g, q⟫_ℂ).re ≤ ‖euclid X g‖ * ‖q‖ :=
      (abs_le.1 (abs_re_inner_le le_rfl le_rfl)).2
    have h3 : (⟪euclid X (g + w), q⟫_ℂ).re = (⟪euclid X g, q⟫_ℂ).re + (⟪euclid X w, q⟫_ℂ).re := by
      rw [map_add, inner_add_left, Complex.add_re]
    have h4 : -(t ^ 2 / U) * ‖euclid X g‖ ^ 2 ≤ -(2 * t) * (‖euclid X g‖ * ‖q‖) + U * ‖q‖ ^ 2 := by
      have h5 : -(2 * t) * (‖euclid X g‖ * ‖q‖) + U * ‖q‖ ^ 2 - -(t ^ 2 / U) * ‖euclid X g‖ ^ 2 =
          U * (‖q‖ - t / U * ‖euclid X g‖) ^ 2 := by
        field_simp
        ring
      have h6 : 0 ≤ U * (‖q‖ - t / U * ‖euclid X g‖) ^ 2 := by positivity
      linarith
    have h7 : U * ‖q‖ ^ 2 ≤ U * ∑ s, (D s : ℝ) * ‖ψ s‖ ^ 2 := by gcongr
    have h8 : t ^ 2 / U = t * r := by rw [hr]; ring
    rw [henergy, h3]
    rw [h8] at h4 ⊢
    nlinarith
  exact ⟨g, w, q, hsum, hgs, hg, hw, hq, hg1, hw1, hq1, hδ, hnorm, hElow⟩

/-- The leading term of a correlator between the even and the odd part. -/
theorem leading_term {A R X : Matrix n n ℂ} {B r : ℝ} (hB : 1 ≤ B) (hr : 0 < r)
    (hA : ‖euclid A‖ ≤ B) (hR : ‖euclid R‖ ≤ B) {g w q : EuclideanSpace ℂ n} (hg : ‖g‖ ≤ 1)
    (hw : ‖w‖ ≤ r ^ 2 * B ^ 2) (hq : ‖q‖ ≤ r * B)
    (hδ : ‖q - (r : ℂ) • euclid X g‖ ≤ 3 * r ^ 3 * B ^ 3) :
    |(⟪euclid A (g + w), euclid R q⟫_ℂ).re - r * (⟪euclid A g, euclid R (euclid X g)⟫_ℂ).re| ≤
      4 * r ^ 3 * B ^ 5 := by
  have h1 : (⟪euclid A (g + w), euclid R q⟫_ℂ).re -
      r * (⟪euclid A g, euclid R (euclid X g)⟫_ℂ).re =
      (⟪euclid A g, euclid R (q - (r : ℂ) • euclid X g)⟫_ℂ).re +
        (⟪euclid A w, euclid R q⟫_ℂ).re := by
    rw [map_add, map_sub, map_smul, inner_add_left, inner_sub_right, inner_smul_right,
      Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]
    ring
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_re_inner_le (norm_euclid_le hA hg) (norm_euclid_le hR hδ))
    (abs_re_inner_le (norm_euclid_le hA hw) (norm_euclid_le hR hq))).trans_eq ?_
  ring

/-- The even and the odd part contribute to a mean value of `2 Re ⟨A ψ, R ψ⟩` only in the mixed
terms. -/
theorem mixed_terms {A R : Matrix n n ℂ} {d : n → ℂ} (hA : FlipsParity par A)
    (hR : R = Matrix.diagonal d) {g w q : EuclideanSpace ℂ n} (hg : HasParity par 0 g)
    (hw : HasParity par 0 w) (hq : HasParity par 1 q) (hRg : euclid R g = 0) :
    (⟪euclid A (g + w + q), euclid R (g + w + q)⟫_ℂ).re =
      (⟪euclid A (g + w), euclid R q⟫_ℂ).re + (⟪euclid A q, euclid R w⟫_ℂ).re := by
  subst hR
  have h1 : ⟪euclid A (g + w), euclid (Matrix.diagonal d) w⟫_ℂ = 0 :=
    ((hg.add hw).flip hA (c' := 1) rfl).inner_eq_zero (by decide) hw.diagonal
  have h2 : ⟪euclid A q, euclid (Matrix.diagonal d) q⟫_ℂ = 0 :=
    (hq.flip hA (c' := 0) rfl).inner_eq_zero (by decide) hq.diagonal
  rw [map_add (euclid A) (g + w) q, map_add (euclid (Matrix.diagonal d)) (g + w) q,
    map_add (euclid (Matrix.diagonal d)) g w, hRg, zero_add,
    inner_add_left, inner_add_right, inner_add_right, h1, h2, zero_add, add_zero, Complex.add_re]

/-- The three images of the part without excitations under the forward hops, the backward hops and
the hops in the other directions are orthogonal, and the dipole acts on them by `1`, `-1`, `0`. -/
theorem IsHopModel.images (h : IsHopModel T Y D o par) {g : EuclideanSpace ℂ n}
    (hg : ∀ s, D s ≠ 0 → g s = 0) :
    let a := euclid T g
    let b := euclid Tᴴ g
    let c := euclid Y g
    let O := euclid (diagonal fun s => (o s : ℂ))
    ⟪a, b⟫_ℂ = 0 ∧ ⟪b, a⟫_ℂ = 0 ∧ ⟪a, c⟫_ℂ = 0 ∧ ⟪c, a⟫_ℂ = 0 ∧ ⟪b, c⟫_ℂ = 0 ∧ ⟪c, b⟫_ℂ = 0 ∧
      O a = a ∧ O b = -b ∧ O c = 0 ∧
      euclid (diagonal fun s => ((D s : ℝ) : ℂ)) (a + b + c) = a + b + c := by
  intro a b c O
  have supp : ∀ {A : Matrix n n ℂ} {P : n → Prop}, (∀ s s', D s' = 0 → A s s' ≠ 0 → P s) →
      ∀ s, euclid A g s ≠ 0 → P s := by
    intro A P hA s hs
    by_contra hP
    refine hs ?_
    rw [euclid_apply]
    refine Finset.sum_eq_zero fun s' _ => ?_
    by_cases h0 : D s' = 0
    · rw [show A s s' = 0 by by_contra h1; exact hP (hA s s' h0 h1), zero_mul]
    · rw [hg s' h0, mul_zero]
  have ha : ∀ s, a s ≠ 0 → D s = 1 ∧ o s = 1 := supp h.forward
  have hb : ∀ s, b s ≠ 0 → D s = 1 ∧ o s = -1 := supp fun s s' h0 h1 =>
    h.backward s s' h0 fun h2 => h1 (by simp [conjTranspose_apply, h2])
  have hc : ∀ s, c s ≠ 0 → D s = 1 ∧ o s = 0 := supp h.transverse
  have hab : ∀ s, a s = 0 ∨ b s = 0 := fun s => by
    by_contra! h0
    have := (ha s h0.1).2.symm.trans (hb s h0.2).2
    norm_num at this
  have hac : ∀ s, a s = 0 ∨ c s = 0 := fun s => by
    by_contra! h0
    have := (ha s h0.1).2.symm.trans (hc s h0.2).2
    norm_num at this
  have hbc : ∀ s, b s = 0 ∨ c s = 0 := fun s => by
    by_contra! h0
    have := (hb s h0.1).2.symm.trans (hc s h0.2).2
    norm_num at this
  refine ⟨inner_eq_zero_of hab, inner_eq_zero_of fun s => (hab s).symm, inner_eq_zero_of hac,
    inner_eq_zero_of fun s => (hac s).symm, inner_eq_zero_of hbc,
    inner_eq_zero_of fun s => (hbc s).symm, ?_, ?_, ?_, ?_⟩
  · ext s
    rw [euclid_diagonal]
    by_cases h0 : a s = 0
    · rw [h0, mul_zero]
    · rw [(ha s h0).2, Complex.ofReal_one, one_mul]
  · ext s
    rw [euclid_diagonal, PiLp.neg_apply]
    by_cases h0 : b s = 0
    · rw [h0, mul_zero, neg_zero]
    · rw [(hb s h0).2, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
  · ext s
    rw [euclid_diagonal, PiLp.zero_apply]
    by_cases h0 : c s = 0
    · rw [h0, mul_zero]
    · rw [(hc s h0).2, Complex.ofReal_zero, zero_mul]
  · ext s
    rw [euclid_diagonal]
    by_cases h0 : (a + b + c) s = 0
    · rw [h0, mul_zero]
    · have : D s = 1 := by
        by_contra h1
        refine h0 ?_
        have ha0 : a s = 0 := by by_contra h2; exact h1 (ha s h2).1
        have hb0 : b s = 0 := by by_contra h2; exact h1 (hb s h2).1
        have hc0 : c s = 0 := by by_contra h2; exact h1 (hc s h2).1
        rw [PiLp.add_apply, PiLp.add_apply, ha0, hb0, hc0, add_zero, add_zero]
      rw [this, Nat.cast_one, Complex.ofReal_one, one_mul]

/-- The part without excitations nearly maximizes the norm of `X χ`. -/
theorem max_ground (h : IsHopModel T Y D o par) {B : ℝ} (hB : 1 ≤ B)
    (hX : ‖euclid (T + Tᴴ + Y)‖ ≤ B) {t U E : ℝ} (ht : 0 < t) (htU : t ≤ U)
    {g χ : EuclideanSpace ℂ n} (hg : ‖g‖ ≤ 1)
    (hElow : -(t ^ 2 / U) * (‖euclid (T + Tᴴ + Y) g‖ ^ 2 + 2 * (t / U) ^ 2 * B ^ 4) ≤ E)
    (hvar : ∀ φ : EuclideanSpace ℂ n, E * ‖φ‖ ^ 2 ≤ (⟪φ, -(t : ℂ) • euclid (T + Tᴴ + Y) φ +
      (U : ℂ) • euclid (diagonal fun s => ((D s : ℝ) : ℂ)) φ⟫_ℂ).re)
    (hχ : ∀ s, D s ≠ 0 → χ s = 0) (hχ1 : ‖χ‖ = 1) :
    ‖euclid (T + Tᴴ + Y) χ‖ ^ 2 ≤
      ‖euclid (T + Tᴴ + Y) g‖ ^ 2 + 5 * B ^ 6 * (t / U) ^ 2 := by
  set X := T + Tᴴ + Y with hXdef
  have hU : 0 < U := ht.trans_le htU
  set r := t / U with hr
  have hr0 : 0 < r := div_pos ht hU
  have hr1 : r ≤ 1 := (div_le_one hU).2 htU
  have hflip : FlipsParity par X := h.flips
  have hpar : HasParity par 0 χ := fun s hs => hχ s fun h0 => hs (h.even s h0)
  set v := euclid X χ with hv
  have hvpar : HasParity par 1 v := hpar.flip hflip rfl
  have hDv : euclid (diagonal fun s => ((D s : ℝ) : ℂ)) v = v := by
    have h1 := (h.images hχ).2.2.2.2.2.2.2.2.2
    rwa [← _root_.add_apply, ← _root_.add_apply, ← map_add,
      ← map_add] at h1
  have hDχ : euclid (diagonal fun s => ((D s : ℝ) : ℂ)) χ = 0 := by
    ext s
    rw [euclid_diagonal, PiLp.zero_apply]
    by_cases h0 : D s = 0
    · simp [h0]
    · rw [hχ s h0, mul_zero]
  have hvχ : ⟪v, χ⟫_ℂ = 0 := hvpar.inner_eq_zero (by decide) hpar
  have hχv : ⟪χ, v⟫_ℂ = 0 := hpar.inner_eq_zero (by decide) hvpar
  have hrpar : HasParity par 1 ((r : ℂ) • v) := fun s hs => by
    rw [PiLp.smul_apply, hvpar s hs, smul_zero]
  have hφ : ‖χ + (r : ℂ) • v‖ ^ 2 = 1 + r ^ 2 * ‖v‖ ^ 2 := by
    rw [← re_inner_self, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right, hvχ, hχv, Complex.conj_ofReal]
    simp only [mul_zero, add_zero, zero_add, Complex.add_re, Complex.re_ofReal_mul, re_inner_self,
      hχ1]
    ring
  have h1 := hvar (χ + (r : ℂ) • v)
  have h2 := re_inner_flip h.isHermitian hflip hpar hrpar
  rw [← hv, inner_smul_right, Complex.re_ofReal_mul, re_inner_self] at h2
  have h3 : (⟪χ + (r : ℂ) • v, euclid (diagonal fun s => ((D s : ℝ) : ℂ))
      (χ + (r : ℂ) • v)⟫_ℂ).re = r ^ 2 * ‖v‖ ^ 2 := by
    rw [map_add, hDχ, zero_add, map_smul, hDv, inner_add_left, inner_smul_right, inner_smul_right,
      inner_smul_left, hχv, Complex.conj_ofReal]
    simp only [mul_zero, zero_add, Complex.re_ofReal_mul, re_inner_self]
    ring
  rw [inner_add_right, inner_smul_right, inner_smul_right, Complex.add_re, ← Complex.ofReal_neg,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, h2, h3, hφ] at h1
  have hN : ‖v‖ ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by simpa using norm_euclid_le hX hχ1.le) 2
  have hG : ‖euclid X g‖ ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by simpa using norm_euclid_le hX hg) 2
  have h4 : t ^ 2 / U = t * r := by rw [hr]; ring
  have h5 : U * r = t := by rw [hr]; field_simp
  rw [h4] at hElow
  have h6 : -t * (2 * (r * ‖v‖ ^ 2)) + U * (r ^ 2 * ‖v‖ ^ 2) = -(t * r) * ‖v‖ ^ 2 := by
    linear_combination (r * ‖v‖ ^ 2) * h5
  rw [h6] at h1
  have htr : 0 < t * r := by positivity
  have hNG : ‖v‖ ^ 2 ≤
      (‖euclid X g‖ ^ 2 + 2 * r ^ 2 * B ^ 4) * (1 + r ^ 2 * ‖v‖ ^ 2) := by
    have h7 : 0 ≤ 1 + r ^ 2 * ‖v‖ ^ 2 := by positivity
    have h8 := (mul_le_mul_of_nonneg_right hElow h7).trans h1
    refine le_of_mul_le_mul_left ?_ htr
    linarith
  have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr0.le hr1
  have hB2 : B ^ 4 ≤ B ^ 6 := pow_le_pow_right₀ hB (by norm_num)
  have h9 : r ^ 2 * ‖v‖ ^ 2 * (‖euclid X g‖ ^ 2 + 2 * r ^ 2 * B ^ 4) ≤
      r ^ 2 * B ^ 2 * (B ^ 2 + 2 * 1 * B ^ 4) := by gcongr
  have h10 : r ^ 2 * B ^ 4 ≤ r ^ 2 * B ^ 6 := by gcongr
  nlinarith

theorem euclid_strongHam (t U : ℝ) (v : EuclideanSpace ℂ n) :
    euclid (strongHam T Y D t U) v = -(t : ℂ) • euclid (T + Tᴴ + Y) v +
      (U : ℂ) • euclid (diagonal fun s => ((D s : ℝ) : ℂ)) v := by
  have h1 : (diagonal fun s => ((U * D s : ℝ) : ℂ)) =
      (U : ℂ) • diagonal fun s => ((D s : ℝ) : ℂ) := by
    rw [← diagonal_smul]
    congr 1
    funext s
    simp
  rw [strongHam, h1, euclid, map_add, map_smul, map_smul]
  rfl

theorem lie_strongHam (t U : ℝ) :
    ⁅diagonal fun s => (o s : ℂ), ⁅strongHam T Y D t U, diagonal fun s => (o s : ℂ)⁆⁆ =
      -(t : ℂ) • ((2 : ℂ) • ((diagonal fun s => (o s : ℂ)) * ((T + Tᴴ + Y) *
        diagonal fun s => (o s : ℂ))) - (diagonal fun s => (o s : ℂ)) *
          ((diagonal fun s => (o s : ℂ)) * (T + Tᴴ + Y)) -
        (T + Tᴴ + Y) * ((diagonal fun s => (o s : ℂ)) * diagonal fun s => (o s : ℂ))) := by
  have h1 : (diagonal fun s => ((U * D s : ℝ) : ℂ)) * (diagonal fun s => (o s : ℂ)) =
      (diagonal fun s => (o s : ℂ)) * diagonal fun s => ((U * D s : ℝ) : ℂ) := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext s
    ring
  have h2 : ⁅strongHam T Y D t U, diagonal fun s => (o s : ℂ)⁆ =
      -(t : ℂ) • ((T + Tᴴ + Y) * (diagonal fun s => (o s : ℂ)) -
        (diagonal fun s => (o s : ℂ)) * (T + Tᴴ + Y)) := by
    rw [Ring.lie_def, strongHam, add_mul, mul_add, h1, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  rw [h2, Ring.lie_def, mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_sub, sub_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, two_smul]
  congr 1
  abel

theorem ground_nonpos (h : IsHopModel T Y D o par) {t U E : ℝ}
    (hvar : ∀ φ : EuclideanSpace ℂ n, E * ‖φ‖ ^ 2 ≤ (⟪φ, -(t : ℂ) • euclid (T + Tᴴ + Y) φ +
      (U : ℂ) • euclid (diagonal fun s => ((D s : ℝ) : ℂ)) φ⟫_ℂ).re) : E ≤ 0 := by
  obtain ⟨s₀, hs₀⟩ := h.exists_ground
  have h1 := hvar (EuclideanSpace.single s₀ 1)
  have h2 : HasParity par 0 (EuclideanSpace.single s₀ (1 : ℂ)) := by
    intro s hs
    rw [PiLp.single_apply, ite_eq_right]
    rintro rfl
    exact hs (h.even s hs₀)
  have h3 : ⟪EuclideanSpace.single s₀ (1 : ℂ),
      euclid (T + Tᴴ + Y) (EuclideanSpace.single s₀ 1)⟫_ℂ = 0 :=
    h2.inner_eq_zero (by decide) (h2.flip h.flips (c' := 1) rfl)
  have h4 : euclid (diagonal fun s => ((D s : ℝ) : ℂ)) (EuclideanSpace.single s₀ (1 : ℂ)) = 0 := by
    ext s
    rw [euclid_diagonal, PiLp.single_apply, PiLp.zero_apply]
    by_cases hs : s = s₀
    · simp [hs, hs₀]
    · simp [hs]
  rw [h4, smul_zero, add_zero, inner_smul_right, h3, mul_zero, Complex.zero_re,
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := n)).1 s₀, one_pow, mul_one] at h1
  exact h1

/-- The leading terms of the three correlators are all equal to `‖(T + T†) g‖²`. -/
theorem IsHopModel.leading_values (h : IsHopModel T Y D o par) {g : EuclideanSpace ℂ n}
    (hg : ∀ s, D s ≠ 0 → g s = 0) :
    (⟪euclid (T + Tᴴ) g, euclid (T + Tᴴ + Y) g⟫_ℂ).re = ‖euclid (T + Tᴴ) g‖ ^ 2 ∧
    (⟪euclid (T - Tᴴ) g, euclid (diagonal fun s => (o s : ℂ)) (euclid (T + Tᴴ + Y) g)⟫_ℂ).re =
      ‖euclid (T + Tᴴ) g‖ ^ 2 ∧
    (⟪euclid (T + Tᴴ + Y) g, euclid ((diagonal fun s => (o s : ℂ)) * diagonal fun s => (o s : ℂ))
      (euclid (T + Tᴴ + Y) g)⟫_ℂ).re = ‖euclid (T + Tᴴ) g‖ ^ 2 := by
  obtain ⟨hab, hba, hac, hca, hbc, hcb, hOa, hOb, hOc, -⟩ := h.images hg
  have hZg : euclid (T + Tᴴ) g = euclid T g + euclid Tᴴ g := by
    rw [euclid, map_add]
    rfl
  have hXg : euclid (T + Tᴴ + Y) g = euclid T g + euclid Tᴴ g + euclid Y g := by
    rw [euclid, map_add, map_add]
    rfl
  have hAg : euclid (T - Tᴴ) g = euclid T g - euclid Tᴴ g := by
    rw [euclid, map_sub]
    rfl
  have hOO : ∀ v, euclid ((diagonal fun s => (o s : ℂ)) * diagonal fun s => (o s : ℂ)) v =
      euclid (diagonal fun s => (o s : ℂ)) (euclid (diagonal fun s => (o s : ℂ)) v) := fun v => by
    rw [euclid, map_mul]
    rfl
  rw [hOO, hZg, hXg, hAg]
  generalize euclid (diagonal fun s => (o s : ℂ)) = O at *
  generalize euclid T g = a at *
  generalize euclid Tᴴ g = b at *
  generalize euclid Y g = c at *
  have hN : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [← re_inner_self, inner_add_left, inner_add_right, inner_add_right, hab, hba, add_zero,
      zero_add, Complex.add_re, re_inner_self, re_inner_self]
  have hO1 : O (a + b + c) = a - b := by
    rw [map_add, map_add, hOa, hOb, hOc, add_zero, sub_eq_add_neg]
  have hO2 : O (a - b) = a + b := by rw [map_sub, hOa, hOb, sub_neg_eq_add]
  rw [hO1, hO2, hN]
  refine ⟨?_, ?_, ?_⟩
  · simp only [inner_add_left, inner_add_right, hab, hba, hac, hbc, add_zero, zero_add,
      Complex.add_re, re_inner_self]
  · simp only [inner_sub_left, inner_sub_right, hab, hba, sub_zero, zero_sub, sub_neg_eq_add,
      Complex.add_re, re_inner_self]
  · simp only [inner_add_left, inner_add_right, hab, hba, hca, hcb, add_zero, zero_add,
      Complex.add_re, re_inner_self]

/-- The mean value of `i [J, O]` for `J = i t A` with a skew-Hermitian matrix `A`. -/
theorem mean_lin {A O : Matrix n n ℂ} (hA : Aᴴ = -A) (hO : Oᴴ = O) (t : ℝ)
    (v : EuclideanSpace ℂ n) :
    (⟪v, euclid (Complex.I • ⁅(Complex.I * t) • A, O⁆) v⟫_ℂ).re =
      2 * t * (⟪euclid A v, euclid O v⟫_ℂ).re := by
  have h1 : Complex.I • ⁅(Complex.I * t) • A, O⁆ = -(t : ℂ) • (A * O - O * A) := by
    rw [Ring.lie_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul, ← mul_assoc,
      Complex.I_mul_I, neg_one_mul]
  have h3 : euclid (Complex.I • ⁅(Complex.I * t) • A, O⁆) v =
      -(t : ℂ) • (euclid A (euclid O v) - euclid O (euclid A v)) := by
    rw [h1, euclid, map_smul, map_sub, map_mul, map_mul]
    rfl
  have h4 : euclid Aᴴ v = -euclid A v := by
    rw [hA, euclid, map_neg]
    rfl
  rw [h3, inner_smul_right, inner_sub_right, inner_euclid A, inner_euclid O v, h4, hO,
    inner_neg_left, ← Complex.ofReal_neg, Complex.re_ofReal_mul, Complex.sub_re, Complex.neg_re,
    re_inner_symm (euclid O v)]
  ring

/-- The mean value of `[O, [H, O]]`, where `O` is the dipole. -/
theorem mean_form {X O : Matrix n n ℂ} (hX : Xᴴ = X) (hO : Oᴴ = O) (t : ℝ)
    (v : EuclideanSpace ℂ n) :
    (⟪v, euclid (-(t : ℂ) • ((2 : ℂ) • (O * (X * O)) - O * (O * X) - X * (O * O))) v⟫_ℂ).re =
      2 * t * (⟪euclid X v, euclid (O * O) v⟫_ℂ).re -
        2 * t * (⟪euclid O v, euclid X (euclid O v)⟫_ℂ).re := by
  have h3 : euclid (-(t : ℂ) • ((2 : ℂ) • (O * (X * O)) - O * (O * X) - X * (O * O))) v =
      -(t : ℂ) • ((2 : ℂ) • euclid O (euclid X (euclid O v)) -
        euclid O (euclid O (euclid X v)) - euclid X (euclid (O * O) v)) := by
    simp only [euclid, map_smul, map_sub, map_mul]
    rfl
  have hOO : euclid (O * O) v = euclid O (euclid O v) := by
    rw [euclid, map_mul]
    rfl
  have h4 : ⟪v, euclid O (euclid O (euclid X v))⟫_ℂ = ⟪euclid (O * O) v, euclid X v⟫_ℂ := by
    rw [inner_euclid, inner_euclid, hO, hOO]
  rw [h3, inner_smul_right, inner_sub_right, inner_sub_right, inner_smul_right, h4,
    inner_euclid O, inner_euclid X v, hO, hX, ← Complex.ofReal_neg,
    Complex.re_ofReal_mul, Complex.sub_re, Complex.sub_re, re_inner_symm (euclid (O * O) v),
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  ring

section Estimates

variable {B r t N : ℝ} {g w q : EuclideanSpace ℂ n}

/-- The kinetic term up to third order. -/
theorem kinetic_estimate {X Z : Matrix n n ℂ} (hB : 1 ≤ B) (hr : 0 < r) (ht : 0 < t)
    (hZ : ‖euclid Z‖ ≤ B) (hZH : Z.IsHermitian) (hflip : FlipsParity par Z)
    (hg : HasParity par 0 g) (hw : HasParity par 0 w) (hq : HasParity par 1 q) (hg1 : ‖g‖ ≤ 1)
    (hw1 : ‖w‖ ≤ r ^ 2 * B ^ 2) (hq1 : ‖q‖ ≤ r * B)
    (hδ : ‖q - (r : ℂ) • euclid X g‖ ≤ 3 * r ^ 3 * B ^ 3)
    (hN : (⟪euclid Z g, euclid X g⟫_ℂ).re = N) :
    |t * (⟪g + w + q, euclid Z (g + w + q)⟫_ℂ).re - 2 * (t * r) * N| ≤
      14 * B ^ 6 * (t * r ^ 3) := by
  have h1B : ‖euclid (1 : Matrix n n ℂ)‖ ≤ B := by
    rw [euclid, map_one]
    exact ContinuousLinearMap.norm_id_le.trans hB
  have h1 := re_inner_flip hZH hflip (hg.add hw) hq
  have h2 := leading_term (R := 1) hB hr hZ h1B hg1 hw1 hq1 hδ
  have h0 : ∀ v, euclid (1 : Matrix n n ℂ) v = v := fun v => by
    rw [euclid, map_one]
    rfl
  rw [h0, h0, hN] at h2
  rw [h1]
  have h3 : t * (2 * (⟪euclid Z (g + w), q⟫_ℂ).re) - 2 * (t * r) * N =
      2 * t * ((⟪euclid Z (g + w), q⟫_ℂ).re - r * N) := by ring
  have hB56 : B ^ 5 ≤ B ^ 6 := pow_le_pow_right₀ hB (by norm_num)
  rw [h3, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ 2 * t * (4 * r ^ 3 * B ^ 5) := by gcongr
    _ = 8 * B ^ 5 * (t * r ^ 3) := by ring
    _ ≤ 14 * B ^ 6 * (t * r ^ 3) := by gcongr; norm_num

/-- The correlator `b` up to third order. -/
theorem lin_estimate {X A O : Matrix n n ℂ} {d : n → ℂ} (hB : 1 ≤ B) (hr : 0 < r) (ht : 0 < t)
    (hA : ‖euclid A‖ ≤ B) (hO : ‖euclid O‖ ≤ B) (hflip : FlipsParity par A) (hd : O = diagonal d)
    (hg : HasParity par 0 g) (hw : HasParity par 0 w) (hq : HasParity par 1 q) (hg1 : ‖g‖ ≤ 1)
    (hw1 : ‖w‖ ≤ r ^ 2 * B ^ 2) (hq1 : ‖q‖ ≤ r * B)
    (hδ : ‖q - (r : ℂ) • euclid X g‖ ≤ 3 * r ^ 3 * B ^ 3) (hOg : euclid O g = 0)
    (hN : (⟪euclid A g, euclid O (euclid X g)⟫_ℂ).re = N) :
    |2 * t * (⟪euclid A (g + w + q), euclid O (g + w + q)⟫_ℂ).re - 2 * (t * r) * N| ≤
      10 * B ^ 6 * (t * r ^ 3) := by
  have h5 := mixed_terms hflip hd hg hw hq hOg
  have h6 := leading_term hB hr hA hO hg1 hw1 hq1 hδ
  rw [hN] at h6
  have h7 := abs_re_inner_le (norm_euclid_le hA hq1) (norm_euclid_le hO hw1)
  have hB56 : B ^ 5 ≤ B ^ 6 := pow_le_pow_right₀ hB (by norm_num)
  rw [h5]
  generalize (⟪euclid A (g + w), euclid O q⟫_ℂ).re = x at h6 ⊢
  generalize (⟪euclid A q, euclid O w⟫_ℂ).re = y at h7 ⊢
  have h8 : 2 * t * (x + y) - 2 * (t * r) * N = 2 * t * ((x - r * N) + y) := by ring
  rw [h8, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ 2 * t * (4 * r ^ 3 * B ^ 5 + B * (r * B) * (B * (r ^ 2 * B ^ 2))) := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add h6 h7)
    _ = 10 * B ^ 5 * (t * r ^ 3) := by ring
    _ ≤ 10 * B ^ 6 * (t * r ^ 3) := by gcongr

/-- The second part of the correlator `M` is small. -/
theorem form_rest {X O : Matrix n n ℂ} {d : n → ℂ} (ht : 0 < t)
    (hX : ‖euclid X‖ ≤ B) (hO : ‖euclid O‖ ≤ B) (hXH : X.IsHermitian) (hflip : FlipsParity par X)
    (hd : O = diagonal d) (hw : HasParity par 0 w) (hq : HasParity par 1 q)
    (hw1 : ‖w‖ ≤ r ^ 2 * B ^ 2) (hq1 : ‖q‖ ≤ r * B) (hOg : euclid O g = 0) :
    |2 * t * (⟪euclid O (g + w + q), euclid X (euclid O (g + w + q))⟫_ℂ).re| ≤
      4 * B ^ 6 * (t * r ^ 3) := by
  have hw' : HasParity par 0 (euclid O w) := hd ▸ hw.diagonal
  have hq' : HasParity par 1 (euclid O q) := hd ▸ hq.diagonal
  have h8 := re_inner_flip hXH hflip hw' hq'
  have h10 := abs_re_inner_le (norm_euclid_le hX (norm_euclid_le hO hw1)) (norm_euclid_le hO hq1)
  rw [map_add (euclid O), map_add (euclid O), hOg, zero_add, h8, abs_mul,
    abs_of_pos (show 0 < 2 * t by positivity), abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  calc _ ≤ 2 * t * (2 * (B * (B * (r ^ 2 * B ^ 2)) * (B * (r * B)))) := by gcongr
    _ = 4 * B ^ 6 * (t * r ^ 3) := by ring

/-- The norm of the part without excitations is one up to second order. -/
theorem ground_norm_estimate (hB : 1 ≤ B) (hr : 0 < r) (hr1 : r ≤ 1)
    (hw1 : ‖w‖ ≤ r ^ 2 * B ^ 2) (hq1 : ‖q‖ ≤ r * B) (hnorm : ‖g‖ ^ 2 + ‖w‖ ^ 2 + ‖q‖ ^ 2 = 1) :
    |‖g‖ ^ 2 - 1| ≤ 14 * B ^ 6 * r ^ 2 := by
  have h2 : ‖w‖ ^ 2 ≤ (r ^ 2 * B ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw1 2
  have h3 : ‖q‖ ^ 2 ≤ (r * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq1 2
  have h4 : r ^ 4 ≤ r ^ 2 := pow_le_pow_of_le_one hr.le hr1 (by norm_num)
  have h5 : B ^ 4 ≤ B ^ 6 := pow_le_pow_right₀ hB (by norm_num)
  have h6 : B ^ 2 ≤ B ^ 6 := pow_le_pow_right₀ hB (by norm_num)
  have h7 : (r ^ 2 * B ^ 2) ^ 2 ≤ r ^ 2 * B ^ 6 := by
    calc (r ^ 2 * B ^ 2) ^ 2 = r ^ 4 * B ^ 4 := by ring
      _ ≤ r ^ 2 * B ^ 6 := by gcongr
  have h8 : (r * B) ^ 2 ≤ r ^ 2 * B ^ 6 := by
    calc (r * B) ^ 2 = r ^ 2 * B ^ 2 := by ring
      _ ≤ r ^ 2 * B ^ 6 := by gcongr
  have h9 : 0 ≤ r ^ 2 * B ^ 6 := by positivity
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ‖w‖, sq_nonneg ‖q‖]

end Estimates

/-- **The strong-coupling expansion.** For a normalized ground state `ψ` and `t ≤ U`, the kinetic
term, the correlator `b` and the correlator `M` of the dipole agree with `2 (t² / U) ‖(T + T†) ψ₀‖²`
up to `C t⁴ / U³`, where `ψ₀` is the part of `ψ` without excitations. The norm of `ψ₀` differs from
one by at most `C (t / U)²`, and `ψ₀` nearly maximizes the norm of `(T + T† + Y) χ` among all
normalized `χ` without excitations. -/
theorem strong_coupling (h : IsHopModel T Y D o par) :
    ∃ C : ℝ, 0 < C ∧ ∀ t U E : ℝ, 0 < t → t ≤ U → ∀ ψ : n → ℂ,
      ∑ s, ‖ψ s‖ ^ 2 = 1 → strongHam T Y D t U *ᵥ ψ = (E : ℂ) • ψ →
      (∀ φ : n → ℂ, E * ∑ s, ‖φ s‖ ^ 2 ≤ (star φ ⬝ᵥ strongHam T Y D t U *ᵥ φ).re) →
      |∑ s, ‖groundPart D ψ s‖ ^ 2 - 1| ≤ C * (t / U) ^ 2 ∧
      |t * (star ψ ⬝ᵥ (T + Tᴴ) *ᵥ ψ).re -
        2 * (t ^ 2 / U) * ∑ s, ‖((T + Tᴴ) *ᵥ groundPart D ψ) s‖ ^ 2| ≤ C * (t ^ 4 / U ^ 3) ∧
      |(star ψ ⬝ᵥ (Complex.I • ⁅(Complex.I * t) • (T - Tᴴ), diagonal fun s => (o s : ℂ)⁆) *ᵥ ψ).re -
        2 * (t ^ 2 / U) * ∑ s, ‖((T + Tᴴ) *ᵥ groundPart D ψ) s‖ ^ 2| ≤ C * (t ^ 4 / U ^ 3) ∧
      |(star ψ ⬝ᵥ ⁅diagonal fun s => (o s : ℂ),
          ⁅strongHam T Y D t U, diagonal fun s => (o s : ℂ)⁆⁆ *ᵥ ψ).re -
        2 * (t ^ 2 / U) * ∑ s, ‖((T + Tᴴ) *ᵥ groundPart D ψ) s‖ ^ 2| ≤ C * (t ^ 4 / U ^ 3) ∧
      ∀ χ : n → ℂ, (∀ s, D s ≠ 0 → χ s = 0) → ∑ s, ‖χ s‖ ^ 2 = 1 →
        ∑ s, ‖((T + Tᴴ + Y) *ᵥ χ) s‖ ^ 2 ≤
          ∑ s, ‖((T + Tᴴ + Y) *ᵥ groundPart D ψ) s‖ ^ 2 + C * (t / U) ^ 2 := by
  obtain ⟨O, hO⟩ : ∃ O : Matrix n n ℂ, O = diagonal fun s => (o s : ℂ) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 1 + ‖euclid (T + Tᴴ + Y)‖ + ‖euclid (T + Tᴴ)‖ +
    ‖euclid (T - Tᴴ)‖ + ‖euclid O‖ + ‖euclid (O * O)‖ := ⟨_, rfl⟩
  have n1 := norm_nonneg (euclid (T + Tᴴ + Y))
  have n2 := norm_nonneg (euclid (T + Tᴴ))
  have n3 := norm_nonneg (euclid (T - Tᴴ))
  have n4 := norm_nonneg (euclid O)
  have n5 := norm_nonneg (euclid (O * O))
  have hB : 1 ≤ B := by linarith
  have hX : ‖euclid (T + Tᴴ + Y)‖ ≤ B := by linarith
  have hZ : ‖euclid (T + Tᴴ)‖ ≤ B := by linarith
  have hA : ‖euclid (T - Tᴴ)‖ ≤ B := by linarith
  have hOB : ‖euclid O‖ ≤ B := by linarith
  have hOO : ‖euclid (O * O)‖ ≤ B := by linarith
  clear hBdef n1 n2 n3 n4 n5
  refine ⟨14 * B ^ 6, by positivity, ?_⟩
  intro t U E ht htU ψ hψ heig hvar
  have hU : 0 < U := ht.trans_le htU
  have hΨ : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ n)‖ = 1 := by
    have : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ n)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact hψ
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have heig' : -(t : ℂ) • euclid (T + Tᴴ + Y) (WithLp.toLp 2 ψ) +
      (U : ℂ) • euclid (diagonal fun s => ((D s : ℝ) : ℂ)) (WithLp.toLp 2 ψ) =
        (E : ℂ) • WithLp.toLp 2 ψ := by
    rw [← euclid_strongHam, toEuclideanCLM_toLp, heig]
    rfl
  have hvar' : ∀ φ : EuclideanSpace ℂ n, E * ‖φ‖ ^ 2 ≤ (⟪φ, -(t : ℂ) • euclid (T + Tᴴ + Y) φ +
      (U : ℂ) • euclid (diagonal fun s => ((D s : ℝ) : ℂ)) φ⟫_ℂ).re := by
    intro φ
    have := hvar φ.ofLp
    rwa [star_dotProduct_euclid, euclid_strongHam, ← EuclideanSpace.norm_sq_eq] at this
  obtain ⟨g, w, q, hsum, hgs, hg, hw, hq, hg1, hw1, hq1, hδ, hnorm, hElow⟩ :=
    ground_split h hB hX ht htU hΨ heig' (ground_nonpos h hvar')
  have hg0 : ∀ s, D s ≠ 0 → g s = 0 := fun s hs => by rw [hgs, ite_eq_right hs]
  have hgp : WithLp.toLp 2 (groundPart D ψ) = g := by
    ext s
    rw [hgs]
    rfl
  have hr0 : 0 < t / U := div_pos ht hU
  have hr1 : t / U ≤ 1 := (div_le_one hU).2 htU
  have htr : t ^ 2 / U = t * (t / U) := by ring
  have htr3 : t ^ 4 / U ^ 3 = t * (t / U) ^ 3 := by ring
  have hOg : euclid O g = 0 := by
    ext s
    rw [hO, euclid_diagonal, PiLp.zero_apply]
    by_cases h0 : D s = 0
    · rw [h.dipole_ground s h0, Complex.ofReal_zero, zero_mul]
    · rw [hg0 s h0, mul_zero]
  have hOOg : euclid (O * O) g = 0 := by
    have : euclid (O * O) g = euclid O (euclid O g) := by
      rw [euclid, map_mul]
      rfl
    rw [this, hOg, map_zero]
  have hOOd : O * O = diagonal fun s => (o s : ℂ) * (o s : ℂ) := by
    rw [hO, diagonal_mul_diagonal]
  have hOH : Oᴴ = O := by
    rw [hO, diagonal_conjTranspose]
    congr 1
    funext s
    simp
  obtain ⟨hNK, hNb, hNM⟩ := h.leading_values hg0
  have hflipZ : FlipsParity par (T + Tᴴ) :=
    FlipsParity.add h.parity_T (FlipsParity.conjTranspose h.parity_T)
  have hflipA : FlipsParity par (T - Tᴴ) :=
    FlipsParity.sub h.parity_T (FlipsParity.conjTranspose h.parity_T)
  have hAH : (T - Tᴴ)ᴴ = -(T - Tᴴ) := by
    rw [conjTranspose_sub, conjTranspose_conjTranspose, neg_sub]
  rw [lie_strongHam]
  rw [← hO] at hNb hNM ⊢
  rw [sum_norm_sq_mulVec, hgp, htr, htr3, star_dotProduct_euclid, star_dotProduct_euclid,
    star_dotProduct_euclid, mean_lin hAH hOH, mean_form h.isHermitian.eq hOH, hsum]
  have hpos : 0 ≤ t * (t / U) ^ 3 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ∑ s, ‖groundPart D ψ s‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [← hgp, EuclideanSpace.norm_sq_eq]
    rw [h1]
    exact ground_norm_estimate hB hr0 hr1 hw1 hq1 hnorm
  · exact kinetic_estimate hB hr0 ht hZ (isHermitian_add_transpose_self T) hflipZ hg hw hq hg1 hw1
      hq1 hδ hNK
  · refine (lin_estimate hB hr0 ht hA hOB hflipA hO hg hw hq hg1 hw1 hq1 hδ hOg hNb).trans ?_
    gcongr
    norm_num
  · have h1 := lin_estimate hB hr0 ht hX hOO h.flips hOOd hg hw hq hg1 hw1 hq1 hδ hOOg hNM
    have h2 := form_rest (g := g) ht hX hOB h.isHermitian h.flips hO hw hq hw1 hq1 hOg
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · intro χ hχ hχ1
    have hχ2 : ‖(WithLp.toLp 2 χ : EuclideanSpace ℂ n)‖ = 1 := by
      have : ‖(WithLp.toLp 2 χ : EuclideanSpace ℂ n)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact hχ1
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    have h1 := max_ground h hB hX ht htU hg1 hElow hvar' (χ := WithLp.toLp 2 χ) hχ hχ2
    rw [sum_norm_sq_mulVec, sum_norm_sq_mulVec, hgp]
    refine h1.trans ?_
    gcongr
    norm_num

private theorem residual_estimate_of_common_leading_term
    {a d K b M : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (hda : d ≤ a / 2)
    (hK : |K - a| ≤ d) (hb : |b - a| ≤ d) (hM : |M - a| ≤ d) :
    0 < M ∧ |K - b ^ 2 * M⁻¹| ≤ 8 * d := by
  rcases abs_le.mp hK with ⟨hKlo, hKhi⟩
  rcases abs_le.mp hb with ⟨hblo, hbhi⟩
  rcases abs_le.mp hM with ⟨hMlo, hMhi⟩
  have hMpos : 0 < M := by
    linarith
  have hbnonneg : 0 ≤ b := by
    linarith
  have hbM : b ≤ 3 * M := by
    linarith
  have hKb : |K - b| ≤ 2 * d := by
    apply abs_le.mpr
    constructor <;> linarith
  have hMb : |M - b| ≤ 2 * d := by
    apply abs_le.mpr
    constructor <;> linarith
  have hprod : b * |M - b| ≤ (3 * M) * (2 * d) := by
    calc
      b * |M - b| ≤ b * (2 * d) :=
        mul_le_mul_of_nonneg_left hMb hbnonneg
      _ ≤ (3 * M) * (2 * d) :=
        mul_le_mul_of_nonneg_right hbM (by positivity)
  have hdet : |K * M - b ^ 2| ≤ 8 * d * M := by
    calc
      |K * M - b ^ 2| = |(K - b) * M + b * (M - b)| := by
        congr 1
        ring
      _ ≤ |(K - b) * M| + |b * (M - b)| := abs_add_le _ _
      _ = |K - b| * M + b * |M - b| := by
        rw [abs_mul, abs_mul, abs_of_pos hMpos, abs_of_nonneg hbnonneg]
      _ ≤ (2 * d) * M + (3 * M) * (2 * d) :=
        add_le_add (mul_le_mul_of_nonneg_right hKb hMpos.le) hprod
      _ = 8 * d * M := by ring
  refine ⟨hMpos, ?_⟩
  have hscaled : |K - b ^ 2 * M⁻¹| * M ≤ 8 * d * M := by
    calc
      |K - b ^ 2 * M⁻¹| * M = |(K - b ^ 2 * M⁻¹) * M| := by
        rw [abs_mul, abs_of_pos hMpos]
      _ = |K * M - b ^ 2| := by
        rw [sub_mul, mul_assoc, inv_mul_cancel₀ (ne_of_gt hMpos), mul_one]
      _ ≤ 8 * d * M := hdet
  by_contra hbad
  have hstrict := mul_lt_mul_of_pos_right (lt_of_not_ge hbad) hMpos
  exact (not_lt_of_ge hscaled) hstrict

/-- If the leading term is bounded below, the residual `K - b² / M` is of the order of the error,
from both sides. -/
theorem residual_bound {C c : ℝ} (hC : 0 < C) (hc : 0 < c) : ∃ C' r : ℝ, 0 < C' ∧ 0 < r ∧ r ≤ 1 ∧
    ∀ t U K b M A : ℝ, 0 < t → 0 < U → t ≤ r * U → c ≤ A →
      |K - 2 * (t ^ 2 / U) * A| ≤ C * (t ^ 4 / U ^ 3) →
      |b - 2 * (t ^ 2 / U) * A| ≤ C * (t ^ 4 / U ^ 3) →
      |M - 2 * (t ^ 2 / U) * A| ≤ C * (t ^ 4 / U ^ 3) →
      0 < M ∧ |K - b ^ 2 * M⁻¹| ≤ C' * (t ^ 4 / U ^ 3) := by
  let r : ℝ := min 1 (c / C)
  have hrpos : 0 < r := by
    dsimp [r]
    positivity
  have hrone : r ≤ 1 := min_le_left _ _
  have hrc : r ≤ c / C := min_le_right _ _
  have hCr : C * r ≤ c := by
    have hh : r * C ≤ c := (le_div_iff₀ hC).mp hrc
    nlinarith only [hh]
  refine ⟨8 * C, r, by positivity, hrpos, hrone, ?_⟩
  intro t U K b M A ht hU htU hcA hK hb hM
  have hApos : 0 < A := lt_of_lt_of_le hc hcA
  have hqpos : 0 < t ^ 2 / U := by positivity
  have hxnonneg : 0 ≤ t / U := (div_pos ht hU).le
  have hxr : t / U ≤ r := (div_le_iff₀ hU).mpr htU
  have hxone : t / U ≤ 1 := hxr.trans hrone
  have hxsq : (t / U) ^ 2 ≤ r := by
    have hp : 0 ≤ (t / U) * (1 - t / U) :=
      mul_nonneg hxnonneg (sub_nonneg.mpr hxone)
    nlinarith only [hp, hxr]
  have hCxsq : C * (t / U) ^ 2 ≤ c :=
    (mul_le_mul_of_nonneg_left hxsq hC.le).trans hCr
  have heps : t ^ 4 / U ^ 3 = (t / U) ^ 2 * (t ^ 2 / U) := by
    field_simp [ne_of_gt hU] <;> ring
  have hsmall :
      C * (t ^ 4 / U ^ 3) ≤ (2 * (t ^ 2 / U) * A) / 2 := by
    rw [heps]
    have h₁ := mul_le_mul_of_nonneg_right hCxsq hqpos.le
    have h₂ := mul_le_mul_of_nonneg_left hcA hqpos.le
    nlinarith only [h₁, h₂]
  have hapos : 0 < 2 * (t ^ 2 / U) * A := by positivity
  have hdnonneg : 0 ≤ C * (t ^ 4 / U ^ 3) := by positivity
  obtain ⟨hMpos, hres⟩ :=
    residual_estimate_of_common_leading_term hapos hdnonneg hsmall hK hb hM
  refine ⟨hMpos, ?_⟩
  simpa only [mul_assoc] using hres

end MazurDual
