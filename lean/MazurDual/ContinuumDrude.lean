/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.ContinuumCurvature

/-!
# The spectral weight of the current of a family of forms

The spectral weight is a convergent sum, and it is bounded below by the correlators of every bounded
symmetric operator that maps the form domain to itself.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace MazurDual

namespace TwistForm

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] {F : TwistForm 𝓗} {κ : Type*}
  (e : F.Basis 0 κ)

theorem Basis.form_self (n : κ) : (F.q ⟨e.vec n, e.mem n⟩ ⟨e.vec n, e.mem n⟩).re = e.E n := by
  rw [e.q_eig, inner_self_eq_norm_sq_to_K, e.vec.orthonormal.1 n]
  simp

theorem Basis.E_add_nonneg (n : κ) : 0 ≤ e.E n + F.c := by
  have h := F.lower ⟨e.vec n, e.mem n⟩
  rw [e.form_self, e.vec.orthonormal.1 n] at h
  simpa using h

theorem Basis.norm_J_le (n : κ) : ‖F.J ⟨e.vec n, e.mem n⟩‖ ^ 2 ≤ F.C * (e.E n + F.c) := by
  have h := F.J_bound ⟨e.vec n, e.mem n⟩
  rw [e.form_self, e.vec.orthonormal.1 n] at h
  simpa using h

/-- A weight on pairs of levels, summed over the second one by Parseval's identity. -/
theorem Basis.hasSum_pairs (u : κ → 𝓗) {r : κ → ℝ} (hr : ∀ n, 0 ≤ r n)
    (hsum : Summable fun n => r n * ‖u n‖ ^ 2) :
    (Summable fun x : κ × κ => r x.1 * ‖⟪e.vec x.2, u x.1⟫_ℂ‖ ^ 2) ∧
      ∑' x : κ × κ, r x.1 * ‖⟪e.vec x.2, u x.1⟫_ℂ‖ ^ 2 = ∑' n, r n * ‖u n‖ ^ 2 := by
  have h1 : ∀ n, HasSum (fun m => r n * ‖⟪e.vec m, u n⟫_ℂ‖ ^ 2) (r n * ‖u n‖ ^ 2) := fun n =>
    (FormCore.hasSum_weight e.vec (u n)).mul_left _
  have h2 : Summable fun x : κ × κ => r x.1 * ‖⟪e.vec x.2, u x.1⟫_ℂ‖ ^ 2 := by
    refine (summable_prod_of_nonneg fun x => mul_nonneg (hr x.1) (sq_nonneg _)).2
      ⟨fun n => (h1 n).summable, ?_⟩
    simpa only [(h1 _).tsum_eq] using hsum
  refine ⟨h2, ?_⟩
  rw [h2.tsum_prod]
  exact tsum_congr fun n => (h1 n).tsum_eq

variable {p : κ → ℝ} (hp0 : ∀ n, 0 ≤ p n) (hpE : ∀ n m, e.E n ≤ e.E m → p m ≤ p n)

include hpE in
theorem Basis.p_congr {n m : κ} (h : e.E n = e.E m) : p n = p m :=
  le_antisymm (hpE m n h.ge) (hpE n m h.le)

include hpE in
theorem Basis.weight_nonneg (n m : κ) : 0 ≤ (p n - p m) / (e.E m - e.E n) := by
  rcases le_total (e.E n) (e.E m) with h | h
  · exact div_nonneg (sub_nonneg.2 (hpE n m h)) (sub_nonneg.2 h)
  · exact div_nonneg_of_nonpos (sub_nonpos.2 (hpE m n h)) (sub_nonpos.2 h)

include hpE in
theorem Basis.term_nonneg (x : κ × κ) : 0 ≤ e.term p x := by
  rw [term]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (e.weight_nonneg hpE _ _) (sq_nonneg _)

theorem Basis.norm_cur_symm (n m : κ) : ‖e.cur n m‖ = ‖e.cur m n‖ := by
  rw [← e.cur_symm m n, RCLike.norm_conj]

include hp0 hpE in
/-- **The spectral weight converges.** -/
theorem Basis.summable_term (hE : Summable fun n => p n * (e.E n + F.c)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ n m, e.E n < e.E m → (p n - p m) / (e.E m - e.E n) ≤ K * p n) :
    Summable (e.term p) := by
  have h1 : Summable fun n => p n * ‖F.J ⟨e.vec n, e.mem n⟩‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hp0 n) (sq_nonneg _)) (fun n => ?_)
      (hE.mul_left F.C)
    refine (mul_le_mul_of_nonneg_left (e.norm_J_le n) (hp0 n)).trans_eq ?_
    ring
  have h2 := (e.hasSum_pairs (fun n => F.J ⟨e.vec n, e.mem n⟩) hp0 h1).1
  have h3 : Summable fun x : κ × κ => K * (p x.1 * ‖e.cur x.2 x.1‖ ^ 2) := h2.mul_left K
  have h4 : Summable fun x : κ × κ => K * (p x.2 * ‖e.cur x.1 x.2‖ ^ 2) :=
    (Equiv.prodComm κ κ).summable_iff.2 h3
  refine Summable.of_nonneg_of_le (e.term_nonneg hpE) (fun x => ?_) (h3.add h4)
  obtain ⟨n, m⟩ := x
  simp only [e.norm_cur_symm m n]
  have h5 : 0 ≤ K * (p n * ‖e.cur n m‖ ^ 2) := mul_nonneg hK0 (mul_nonneg (hp0 n) (sq_nonneg _))
  have h6 : 0 ≤ K * (p m * ‖e.cur n m‖ ^ 2) := mul_nonneg hK0 (mul_nonneg (hp0 m) (sq_nonneg _))
  rw [term]
  split_ifs with h
  · exact add_nonneg h5 h6
  · rcases lt_or_gt_of_ne h with h7 | h7
    · refine le_add_of_le_of_nonneg ?_ h6
      refine (mul_le_mul_of_nonneg_right (hK n m h7) (sq_nonneg _)).trans_eq (by ring)
    · refine le_add_of_nonneg_of_le h5 ?_
      have h8 : (p n - p m) / (e.E m - e.E n) = (p m - p n) / (e.E n - e.E m) := by
        rw [← neg_sub (p m), ← neg_sub (e.E n), neg_div_neg_eq]
      simp only
      rw [h8]
      refine (mul_le_mul_of_nonneg_right (hK m n h7) (sq_nonneg _)).trans_eq (by ring)

/-- The sums over pairs of levels in the quadratic correlator, for real sequences. -/
theorem formPair_real {κ : Type*} {p E N W T : κ → ℝ} {c R : ℝ} {Y : κ × κ → ℝ}
    (hp0 : ∀ n, 0 ≤ p n) (hEc : ∀ n, 0 ≤ E n + c) (hY0 : ∀ x, 0 ≤ Y x)
    (hN : ∀ n, HasSum (fun m => Y (n, m)) (N n)) (hNR : ∀ n, N n ≤ R)
    (hW : ∀ n, (Summable fun m => Y (n, m) * E m) ∧ ∑' m, Y (n, m) * E m ≤ W n)
    (hT : ∀ n, T n = 2 * (W n - E n * N n)) (hE : Summable fun n => p n * (E n + c))
    (hG : Summable fun n => p n * T n) :
    (Summable fun x : κ × κ => p x.1 * ((E x.2 + c) * Y x) - p x.1 * (E x.1 + c) * Y x) ∧
      ∑' x : κ × κ, (p x.1 * ((E x.2 + c) * Y x) - p x.1 * (E x.1 + c) * Y x) ≤
        (∑' n, p n * T n) / 2 := by
  have hpE : ∀ n, 0 ≤ p n * (E n + c) := fun n => mul_nonneg (hp0 n) (hEc n)
  have hN0 : ∀ n, 0 ≤ N n := fun n => (hN n).nonneg fun m => hY0 _
  have h3 : Summable fun n => p n * (E n + c) * N n :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hpE n) (hN0 n))
      (fun n => mul_le_mul_of_nonneg_left (hNR n) (hpE n)) (hE.mul_right R)
  have hsnd : ∀ n, HasSum (fun m => p n * (E n + c) * Y (n, m)) (p n * (E n + c) * N n) := fun n =>
    (hN n).mul_left _
  have hf₂ : Summable fun x : κ × κ => p x.1 * (E x.1 + c) * Y x :=
    (summable_prod_of_nonneg fun x => mul_nonneg (hpE x.1) (hY0 x)).2
      ⟨fun n => (hsnd n).summable, by simpa only [(hsnd _).tsum_eq] using h3⟩
  obtain ⟨S, hS⟩ : ∃ S : κ → ℝ, ∀ n, ∑' m, Y (n, m) * E m = S n := ⟨_, fun _ => rfl⟩
  have hSle : ∀ n, S n ≤ W n := fun n => hS n ▸ (hW n).2
  have hin : ∀ n, HasSum (fun m => p n * ((E m + c) * Y (n, m))) (p n * (S n + c * N n)) := by
    intro n
    have h1 := (hW n).1.hasSum
    rw [hS] at h1
    refine ((h1.add ((hN n).mul_left c)).mul_left (p n)).congr_fun fun m => ?_
    ring
  have houter : Summable fun n => p n * (S n + c * N n) := by
    refine Summable.of_nonneg_of_le (fun n => (hin n).nonneg fun m =>
      mul_nonneg (hp0 n) (mul_nonneg (hEc m) (hY0 _))) (fun n => ?_)
      ((hG.mul_left (1 / 2)).add h3)
    have h1 := mul_le_mul_of_nonneg_left (hSle n) (hp0 n)
    rw [hT]
    linarith
  have hf₁ : Summable fun x : κ × κ => p x.1 * ((E x.2 + c) * Y x) :=
    (summable_prod_of_nonneg fun x => mul_nonneg (hp0 x.1) (mul_nonneg (hEc x.2) (hY0 x))).2
      ⟨fun n => (hin n).summable, by simpa only [(hin _).tsum_eq] using houter⟩
  have h4 : ∑' x : κ × κ, p x.1 * ((E x.2 + c) * Y x) = ∑' n, p n * (S n + c * N n) := by
    rw [hf₁.tsum_prod]
    exact tsum_congr fun n => (hin n).tsum_eq
  have h5 : ∑' x : κ × κ, p x.1 * (E x.1 + c) * Y x = ∑' n, p n * (E n + c) * N n := by
    rw [hf₂.tsum_prod]
    exact tsum_congr fun n => (hsnd n).tsum_eq
  refine ⟨hf₁.sub hf₂, ?_⟩
  rw [hf₁.tsum_sub hf₂, h4, h5, ← houter.tsum_sub h3, ← tsum_div_const]
  refine (houter.sub h3).tsum_le_tsum (fun n => ?_) (hG.div_const 2)
  have h6 := mul_le_mul_of_nonneg_left (hSle n) (hp0 n)
  rw [hT]
  linarith

section Bound

variable (Φ : F.Q →ₗ[ℂ] F.Q) (hΦ : ∀ u v : F.Q, ⟪(Φ u : 𝓗), (v : 𝓗)⟫_ℂ = ⟪(u : 𝓗), (Φ v : 𝓗)⟫_ℂ)
  {R : ℝ} (hR : ∀ u : F.Q, ‖(Φ u : 𝓗)‖ ^ 2 ≤ R * ‖(u : 𝓗)‖ ^ 2)

/-- The commutator `i [J, Φ]` in the state `n`. -/
noncomputable def Basis.linTerm (n : κ) : ℝ :=
  (Complex.I * (⟪F.J ⟨e.vec n, e.mem n⟩, (Φ ⟨e.vec n, e.mem n⟩ : 𝓗)⟫_ℂ -
    ⟪(Φ ⟨e.vec n, e.mem n⟩ : 𝓗), F.J ⟨e.vec n, e.mem n⟩⟫_ℂ)).re

/-- The double commutator `[Φ, [H, Φ]]` in the state `n`. -/
noncomputable def Basis.formTerm (n : κ) : ℝ :=
  2 * ((F.q (Φ ⟨e.vec n, e.mem n⟩) (Φ ⟨e.vec n, e.mem n⟩)).re -
    e.E n * ‖(Φ ⟨e.vec n, e.mem n⟩ : 𝓗)‖ ^ 2)

/-- The matrix elements `⟨m| Φ |n⟩`, for the pair `(n, m)`. -/
noncomputable def Basis.phaseElem (x : κ × κ) : ℂ :=
  ⟪e.vec x.2, (Φ ⟨e.vec x.1, e.mem x.1⟩ : 𝓗)⟫_ℂ

/-- The part of a pair of levels in the linear correlator. -/
noncomputable def Basis.linPair (p : κ → ℝ) (x : κ × κ) : ℝ :=
  -(p x.1 * (starRingEnd ℂ (e.cur x.2 x.1) * e.phaseElem Φ x).im)

/-- The part of a pair of levels in the quadratic correlator. -/
noncomputable def Basis.formPair (p : κ → ℝ) (x : κ × κ) : ℝ :=
  p x.1 * ((e.E x.2 + F.c) * ‖e.phaseElem Φ x‖ ^ 2) -
    p x.1 * (e.E x.1 + F.c) * ‖e.phaseElem Φ x‖ ^ 2

include hΦ in
theorem Basis.phaseElem_symm (n m : κ) :
    e.phaseElem Φ (m, n) = starRingEnd ℂ (e.phaseElem Φ (n, m)) := by
  rw [phaseElem, phaseElem, inner_conj_symm]
  exact (hΦ ⟨e.vec n, e.mem n⟩ ⟨e.vec m, e.mem m⟩).symm

include hR in
theorem Basis.norm_phase_le (n : κ) : ‖(Φ ⟨e.vec n, e.mem n⟩ : 𝓗)‖ ^ 2 ≤ R := by
  have h := hR ⟨e.vec n, e.mem n⟩
  rwa [e.vec.orthonormal.1 n, one_pow, mul_one] at h

include hp0 hR in
theorem Basis.linPair_sum (hp : Summable p) (hE : Summable fun n => p n * (e.E n + F.c)) :
    Summable (e.linPair Φ p) ∧ ∑' x, e.linPair Φ p x = (∑' n, p n * e.linTerm Φ n) / 2 := by
  have hx := (e.hasSum_pairs (fun n => F.J ⟨e.vec n, e.mem n⟩) hp0 (by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hp0 n) (sq_nonneg _)) (fun n => ?_)
      (hE.mul_left F.C)
    refine (mul_le_mul_of_nonneg_left (e.norm_J_le n) (hp0 n)).trans_eq ?_
    ring)).1
  have hy := (e.hasSum_pairs (fun n => (Φ ⟨e.vec n, e.mem n⟩ : 𝓗)) hp0 (by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hp0 n) (sq_nonneg _)) (fun n => ?_)
      (hp.mul_right R)
    exact mul_le_mul_of_nonneg_left (e.norm_phase_le Φ hR n) (hp0 n))).1
  have h1 : Summable (e.linPair Φ p) := by
    refine Summable.of_norm_bounded ((hx.add hy).mul_left (1 / 2)) fun x => ?_
    change ‖e.linPair Φ p x‖ ≤ 1 / 2 * (p x.1 * ‖e.cur x.2 x.1‖ ^ 2 +
      p x.1 * ‖e.phaseElem Φ x‖ ^ 2)
    rw [linPair, norm_neg, norm_mul, Real.norm_of_nonneg (hp0 x.1), Real.norm_eq_abs]
    have h2 : |(starRingEnd ℂ (e.cur x.2 x.1) * e.phaseElem Φ x).im| ≤
        ‖e.cur x.2 x.1‖ * ‖e.phaseElem Φ x‖ := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
    have h3 : ‖e.cur x.2 x.1‖ * ‖e.phaseElem Φ x‖ ≤
        1 / 2 * (‖e.cur x.2 x.1‖ ^ 2 + ‖e.phaseElem Φ x‖ ^ 2) := by
      nlinarith [sq_nonneg (‖e.cur x.2 x.1‖ - ‖e.phaseElem Φ x‖)]
    refine (mul_le_mul_of_nonneg_left (h2.trans h3) (hp0 x.1)).trans_eq ?_
    ring
  have h2 : ∀ n, HasSum (fun m => e.linPair Φ p (n, m)) (p n * e.linTerm Φ n / 2) := by
    intro n
    have h3 := e.vec.hasSum_inner_mul_inner (F.J ⟨e.vec n, e.mem n⟩)
      (Φ ⟨e.vec n, e.mem n⟩ : 𝓗)
    have h4 := (Complex.hasSum_im h3).mul_left (-p n)
    have h5 : p n * e.linTerm Φ n / 2 =
        -p n * (⟪F.J ⟨e.vec n, e.mem n⟩, (Φ ⟨e.vec n, e.mem n⟩ : 𝓗)⟫_ℂ).im := by
      rw [linTerm, ← inner_conj_symm (Φ ⟨e.vec n, e.mem n⟩ : 𝓗) (F.J ⟨e.vec n, e.mem n⟩)]
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [h5]
    refine h4.congr_fun fun m => ?_
    rw [linPair, phaseElem, cur, inner_conj_symm]
    ring
  refine ⟨h1, ?_⟩
  rw [h1.tsum_prod, ← tsum_div_const]
  exact tsum_congr fun n => (h2 n).tsum_eq

theorem Basis.phase_expansion (n : κ) :
    (Summable fun m => ‖e.phaseElem Φ (n, m)‖ ^ 2 * e.E m) ∧
      ∑' m, ‖e.phaseElem Φ (n, m)‖ ^ 2 * e.E m ≤
        (F.q (Φ ⟨e.vec n, e.mem n⟩) (Φ ⟨e.vec n, e.mem n⟩)).re := by
  have h := FormCore.expansion_le F.q F.symm F.lower e.vec e.mem e.q_eig (Φ ⟨e.vec n, e.mem n⟩)
  simp only [phaseElem]
  exact h

theorem Basis.phase_weight (n : κ) : HasSum (fun m => ‖e.phaseElem Φ (n, m)‖ ^ 2)
    (‖(Φ ⟨e.vec n, e.mem n⟩ : 𝓗)‖ ^ 2) := by
  simp only [phaseElem]
  exact FormCore.hasSum_weight e.vec (Φ ⟨e.vec n, e.mem n⟩ : 𝓗)

include hp0 hR in
theorem Basis.formPair_sum (hE : Summable fun n => p n * (e.E n + F.c))
    (hG : Summable fun n => p n * e.formTerm Φ n) :
    Summable (e.formPair Φ p) ∧ ∑' x, e.formPair Φ p x ≤ (∑' n, p n * e.formTerm Φ n) / 2 := by
  obtain ⟨N, hN⟩ : ∃ N : κ → ℝ, ∀ n, ‖(Φ ⟨e.vec n, e.mem n⟩ : 𝓗)‖ ^ 2 = N n := ⟨_, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : κ → ℝ, ∀ n,
      (F.q (Φ ⟨e.vec n, e.mem n⟩) (Φ ⟨e.vec n, e.mem n⟩)).re = W n := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : κ × κ → ℝ, ∀ x, ‖e.phaseElem Φ x‖ ^ 2 = Y x := ⟨_, fun _ => rfl⟩
  have h1 := e.phase_expansion Φ
  have h2 := e.phase_weight Φ
  have h3 := e.norm_phase_le Φ hR
  have h4 : ∀ n, e.formTerm Φ n = 2 * (W n - e.E n * N n) := fun n => by
    rw [formTerm, hN, hW]
  have h5 : ∀ x, 0 ≤ Y x := fun x => hY x ▸ sq_nonneg _
  simp only [hN, hW, hY] at h1 h2 h3
  have h6 := formPair_real hp0 e.E_add_nonneg h5 h2 h3 h1 h4 hE hG
  have h7 : e.formPair Φ p = fun x => p x.1 * ((e.E x.2 + F.c) * Y x) -
      p x.1 * (e.E x.1 + F.c) * Y x := by
    funext x
    rw [formPair, hY]
  rw [h7]
  exact h6

theorem pair_inequality {w D r q z t : ℝ} (hw : 0 ≤ w) (hz : |z| ≤ r * q) :
    -(2 * t * (w * D) * z) - t ^ 2 * (w * D * D * q ^ 2) ≤ w * r ^ 2 := by
  have h6 : 0 ≤ r ^ 2 + 2 * (t * D) * z + (t * D) ^ 2 * q ^ 2 := by
    have h7 : -(|t * D| * (r * q)) ≤ t * D * z := by
      have h8 : |t * D * z| ≤ |t * D| * (r * q) := by
        rw [abs_mul]
        gcongr
      exact (abs_le.1 h8).1
    have h9 := sq_nonneg (r - |t * D| * q)
    have h10 := sq_abs (t * D)
    nlinarith
  have h7 := mul_nonneg hw h6
  linarith

include hpE hΦ in
theorem Basis.pair_le (t : ℝ) (x : κ × κ) :
    2 * t * (e.linPair Φ p x + e.linPair Φ p x.swap) -
      t ^ 2 * (e.formPair Φ p x + e.formPair Φ p x.swap) ≤ e.term p x := by
  obtain ⟨n, m⟩ := x
  have h1 : ‖e.phaseElem Φ (m, n)‖ = ‖e.phaseElem Φ (n, m)‖ := by
    rw [e.phaseElem_symm Φ hΦ n m, RCLike.norm_conj]
  have h2 : (starRingEnd ℂ (e.cur n m) * e.phaseElem Φ (m, n)).im =
      -(starRingEnd ℂ (e.cur m n) * e.phaseElem Φ (n, m)).im := by
    rw [e.phaseElem_symm Φ hΦ n m, ← e.cur_symm n m, ← map_mul, Complex.conj_im]
    simp
  have h4 : |(starRingEnd ℂ (e.cur m n) * e.phaseElem Φ (n, m)).im| ≤
      ‖e.cur n m‖ * ‖e.phaseElem Φ (n, m)‖ := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj, e.norm_cur_symm m n]
  rw [Prod.swap_prod_mk, linPair, linPair, formPair, formPair, term]
  simp only [h1, h2]
  by_cases h : e.E n = e.E m
  · rw [ite_eq_left h, e.p_congr hpE h, h]
    apply le_of_eq
    ring
  · rw [ite_eq_right h]
    have hw0 := e.weight_nonneg hpE n m
    have hD : e.E m - e.E n ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have h3 : p n - p m = (p n - p m) / (e.E m - e.E n) * (e.E m - e.E n) := by
      rw [div_mul_cancel₀ _ hD]
    have h5 := pair_inequality (D := e.E m - e.E n) (t := t) hw0 h4
    rw [← h3] at h5
    refine le_trans (le_of_eq ?_) h5
    ring

include hp0 hpE hΦ hR in
/-- **The Drude bound for a family of forms.** The spectral weight of the current is at least
`2 t b - t² M` for every real `t`, where `b` and `M` are the correlators of `Φ`. -/
theorem Basis.le_spectral_weight (hp : Summable p)
    (hE : Summable fun n => p n * (e.E n + F.c)) (hterm : Summable (e.term p))
    (hG : Summable fun n => p n * e.formTerm Φ n) (t : ℝ) :
    2 * t * ∑' n, p n * e.linTerm Φ n - t ^ 2 * ∑' n, p n * e.formTerm Φ n ≤
      ∑' x, e.term p x := by
  obtain ⟨hb1, hb2⟩ := e.linPair_sum hp0 Φ hR hp hE
  obtain ⟨hg1, hg2⟩ := e.formPair_sum hp0 Φ hR hE hG
  have hb1' : Summable fun x : κ × κ => e.linPair Φ p x.swap :=
    (Equiv.prodComm κ κ).summable_iff.2 hb1
  have hg1' : Summable fun x : κ × κ => e.formPair Φ p x.swap :=
    (Equiv.prodComm κ κ).summable_iff.2 hg1
  have hb2' : ∑' x : κ × κ, e.linPair Φ p x.swap = ∑' x, e.linPair Φ p x :=
    (Equiv.prodComm κ κ).tsum_eq _
  have hg2' : ∑' x : κ × κ, e.formPair Φ p x.swap = ∑' x, e.formPair Φ p x :=
    (Equiv.prodComm κ κ).tsum_eq _
  have h1 := (hb1.add hb1').mul_left (2 * t)
  have h2 := (hg1.add hg1').mul_left (t ^ 2)
  have h3 := (h1.sub h2).tsum_le_tsum (e.pair_le hpE Φ hΦ t) hterm
  rw [h1.tsum_sub h2, tsum_mul_left, tsum_mul_left, hb1.tsum_add hb1', hg1.tsum_add hg1', hb2',
    hg2', hb2] at h3
  have h4 := mul_le_mul_of_nonneg_left hg2 (sq_nonneg t)
  linarith

end Bound

end TwistForm

end MazurDual
