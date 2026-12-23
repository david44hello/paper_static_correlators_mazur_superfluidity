/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MazurDual.Theorem2
public import MazurDual.Bands
public import MazurDual.Fock.Quadratic

/-!
# Theorem 7: the multiband bound with the interband generator
-/

@[expose] public section

open Matrix Filter Topology

namespace MazurDual

/-! ## Reading off the current and the diamagnetic operator -/

section Read

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem current_eq_of_hasDerivAt {H : ℝ → Matrix n n ℂ} {J : Matrix n n ℂ}
    (h : HasDerivAt H J 0) : current H = J := by
  ext i j
  exact (hasDerivAt_matrix.1 h i j).deriv

theorem diamagnetic_eq_of_hasDerivAt {H H' : ℝ → Matrix n n ℂ} {K : Matrix n n ℂ}
    (h : ∀ᶠ s in 𝓝 0, HasDerivAt H (H' s) s) (h' : HasDerivAt H' K 0) : diamagnetic H = K := by
  ext i j
  have h1 : (deriv fun θ => H θ i j) =ᶠ[𝓝 0] fun s => H' s i j :=
    h.mono fun s hs => (hasDerivAt_matrix.1 hs i j).deriv
  rw [diamagnetic, of_apply, h1.deriv_eq]
  exact (hasDerivAt_matrix.1 h' i j).deriv

/-- Commutators with `H` have mean value zero in every mixture of eigenstates. -/
theorem EigenBasis.expect_lie_self {H : Matrix n n ℂ} (e : EigenBasis H) {ρ : Matrix n n ℂ}
    {p : n → ℝ} (hρ : e.elem ρ = diagonal fun i => (p i : ℂ)) (X : Matrix n n ℂ) :
    expect ρ ⁅H, X⁆ = 0 := by
  rw [e.expect_eq hρ]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [e.elem_lie_self, sub_self, zero_mul, mul_zero]

end Read

/-! ## Algebra of band operators -/

section BandOp

variable {𝕂 𝕆 : Type*} [Fintype 𝕂] [LinearOrder 𝕂] [Fintype 𝕆] [LinearOrder 𝕆]

/-- The one-body matrix of a band operator. -/
def blocks (A : 𝕂 → Matrix 𝕆 𝕆 ℂ) : Matrix (𝕂 ×ₗ 𝕆) (𝕂 ×ₗ 𝕆) ℂ :=
  of fun p q => if (ofLex p).1 = (ofLex q).1 then A (ofLex p).1 (ofLex p).2 (ofLex q).2 else 0

theorem bandOp_eq_quadratic (A : 𝕂 → Matrix 𝕆 𝕆 ℂ) : bandOp A = quadratic (blocks A) := rfl

theorem blocks_mul (A B : 𝕂 → Matrix 𝕆 𝕆 ℂ) :
    blocks A * blocks B = blocks fun i => A i * B i := by
  ext p q
  rw [Matrix.mul_apply, ← Equiv.sum_comp toLex, Fintype.sum_prod_type]
  simp only [blocks, of_apply, ofLex_toLex]
  rw [Finset.sum_eq_single (ofLex p).1]
  · by_cases h : (ofLex p).1 = (ofLex q).1
    · simp [h, Matrix.mul_apply]
    · simp [h]
  · intro b _ hb
    exact Finset.sum_eq_zero fun c _ => by simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem bandOp_lie (A B : 𝕂 → Matrix 𝕆 𝕆 ℂ) :
    ⁅bandOp A, bandOp B⁆ = bandOp fun i => ⁅A i, B i⁆ := by
  rw [bandOp_eq_quadratic, bandOp_eq_quadratic, quadratic_lie, bandOp_eq_quadratic, Ring.lie_def,
    blocks_mul, blocks_mul]
  congr 1
  ext p q
  simp only [blocks, Matrix.sub_apply, of_apply, Ring.lie_def]
  split_ifs <;> simp

theorem bandOp_add (A B : 𝕂 → Matrix 𝕆 𝕆 ℂ) :
    bandOp A + bandOp B = bandOp fun i => A i + B i := by
  rw [bandOp_eq_quadratic, bandOp_eq_quadratic, ← quadratic_add, bandOp_eq_quadratic]
  congr 1
  ext p q
  simp only [blocks, Matrix.add_apply, of_apply]
  split_ifs <;> simp

theorem bandOp_sub (A B : 𝕂 → Matrix 𝕆 𝕆 ℂ) :
    bandOp A - bandOp B = bandOp fun i => A i - B i := by
  rw [bandOp_eq_quadratic, bandOp_eq_quadratic, ← quadratic_sub, bandOp_eq_quadratic]
  congr 1
  ext p q
  simp only [blocks, Matrix.sub_apply, of_apply]
  split_ifs <;> simp

theorem bandOp_smul (c : ℂ) (A : 𝕂 → Matrix 𝕆 𝕆 ℂ) :
    c • bandOp A = bandOp fun i => c • A i := by
  rw [bandOp_eq_quadratic, ← quadratic_smul, bandOp_eq_quadratic]
  congr 1
  ext p q
  simp only [blocks, Matrix.smul_apply, of_apply]
  split_ifs <;> simp

theorem bandOp_sum {κ : Type*} (s : Finset κ) (A : κ → 𝕂 → Matrix 𝕆 𝕆 ℂ) :
    ∑ k ∈ s, bandOp (A k) = bandOp fun i => ∑ k ∈ s, A k i := by
  simp only [bandOp_eq_quadratic]
  rw [← quadratic_sum]
  congr 1
  ext p q
  simp only [blocks, Matrix.sum_apply, of_apply]
  split_ifs <;> simp

theorem bandOp_isHermitian {A : 𝕂 → Matrix 𝕆 𝕆 ℂ} (hA : ∀ i, (A i).IsHermitian) :
    (bandOp A).IsHermitian := by
  rw [IsHermitian, bandOp_eq_quadratic, quadratic_conjTranspose]
  congr 1
  ext p q
  simp only [blocks, conjTranspose_apply, of_apply]
  by_cases h : (ofLex p).1 = (ofLex q).1
  · rw [ite_eq_left h, ite_eq_left h.symm, h, (hA _).apply]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

/-- A band operator is a finite sum of entries times fixed operators. -/
theorem bandOp_apply (A : 𝕂 → Matrix 𝕆 𝕆 ℂ) (s t : Config (𝕂 ×ₗ 𝕆)) : bandOp A s t =
    ∑ p, ∑ q, blocks A p q * (create p * annihilate q) s t := by
  rw [bandOp_eq_quadratic, quadratic, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun q _ => by rw [Matrix.smul_apply, smul_eq_mul]

theorem hasDerivAt_bandOp {A : ℝ → 𝕂 → Matrix 𝕆 𝕆 ℂ} {A' : 𝕂 → Matrix 𝕆 𝕆 ℂ} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => A s i) (A' i) t) :
    HasDerivAt (fun s => bandOp (A s)) (bandOp A') t := by
  rw [hasDerivAt_matrix]
  intro s s'
  simp only [bandOp_apply]
  refine HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => HasDerivAt.mul_const ?_ _
  simp only [blocks, of_apply]
  split_ifs
  · exact hasDerivAt_matrix.1 (h _) _ _
  · exact hasDerivAt_const _ _

end BandOp

/-! ## The twisted band Hamiltonian -/

section Bands

variable {𝕂 𝕆 𝔹 : Type*} [Fintype 𝕂] [LinearOrder 𝕂] [Fintype 𝕆] [LinearOrder 𝕆] [Fintype 𝔹]
  {d : ℕ} {ε : 𝔹 → (Fin d → ℝ) → ℝ} {P : 𝔹 → (Fin d → ℝ) → Matrix 𝕆 𝕆 ℂ}

theorem contDiff_line (x : Fin d) (k : Fin d → ℝ) :
    ContDiff ℝ 2 fun s : ℝ => k + Pi.single x s :=
  contDiff_const.add (ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) x).contDiff

theorem bloch_isHermitian (hdec : IsBandDecomposition ε P) (k : Fin d → ℝ) :
    (bloch ε P k).IsHermitian := by
  rw [IsHermitian, bloch, conjTranspose_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [conjTranspose_smul, (hdec.2.2.1 n k).eq, RCLike.star_def, Complex.conj_ofReal]

theorem isTwist_bandHam (hdec : IsBandDecomposition ε P) (x : Fin d) (q : 𝕂 → Fin d → ℝ)
    {W : Op (𝕂 ×ₗ 𝕆)} (hW : W.IsHermitian) : IsTwist (bandHam x q ε P W) := by
  refine ⟨fun θ => (bandOp_isHermitian fun i => bloch_isHermitian hdec _).add hW, fun s t => ?_⟩
  refine ContDiff.contDiffAt ?_
  simp only [bandHam, Matrix.add_apply, bandOp_apply]
  refine ContDiff.add (ContDiff.sum fun p _ => ContDiff.sum fun p' _ => ?_) contDiff_const
  refine ContDiff.mul ?_ contDiff_const
  simp only [blocks, of_apply]
  split_ifs
  · simp only [bloch, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hline : ContDiff ℝ 2 fun θ : ℝ => q (ofLex p).1 - Pi.single x θ :=
      contDiff_const.sub (ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) x).contDiff
    refine ContDiff.sum fun n _ => ContDiff.mul ?_ ((hdec.2.1 n _ _).comp hline)
    exact Complex.ofRealCLM.contDiff.comp ((hdec.1 n).comp hline)
  · exact contDiff_const

/-- The derivative along a line, for a twice continuously differentiable function. -/
theorem line_derivatives {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (hf : ContDiff ℝ 2 f) :
    (∀ s, HasDerivAt f (deriv f s) s) ∧ HasDerivAt (deriv f) (deriv (deriv f) 0) 0 := by
  have h1 : ContDiff ℝ 1 (deriv f) := by
    have h : ContDiff ℝ (1 + 1) f := by norm_num; exact hf
    exact (contDiff_succ_iff_deriv.1 h).2.2
  exact ⟨fun s => (hf.differentiable (by simp) s).hasDerivAt,
    (h1.differentiable (by simp) 0).hasDerivAt⟩

/-- **The first and second derivative of the twisted band Hamiltonian**, with the exact intraband
identity as an identity of operators. -/
theorem bandHam_identity (hdec : IsBandDecomposition ε P) (x : Fin d) (q : 𝕂 → Fin d → ℝ)
    (W : Op (𝕂 ×ₗ 𝕆)) :
    ∃ X : Op (𝕂 ×ₗ 𝕆),
      diamagnetic (bandHam x q ε P W)
        - (2 * Complex.I) • ⁅current (bandHam x q ε P W), bandOp fun i => berry x P (q i)⁆
        + ⁅bandOp fun i => berry x P (q i),
            ⁅bandOp fun i => bloch ε P (q i), bandOp fun i => berry x P (q i)⁆⁆ =
      ∑ i, ∑ n, ((deriv (deriv fun s : ℝ => ε n (q i + Pi.single x s)) 0 : ℝ) : ℂ) •
          bandOp (Pi.single i (P n (q i)))
        + ⁅bandOp fun i => bloch ε P (q i), X⁆ := by
  have hPd : ∀ i n α β, ContDiff ℝ 2 fun s : ℝ => P n (q i + Pi.single x s) α β :=
    fun i n α β => (hdec.2.1 n α β).comp (contDiff_line x (q i))
  have hεd : ∀ i n, ContDiff ℝ 2 fun s : ℝ => ε n (q i + Pi.single x s) :=
    fun i n => (hdec.1 n).comp (contDiff_line x (q i))
  have key := fun i : 𝕂 => band_identity
    (P := fun n s => P n (q i + Pi.single x s))
    (P' := fun n s => of fun α β => deriv (fun s : ℝ => P n (q i + Pi.single x s) α β) s)
    (P'' := fun n => of fun α β =>
      deriv (deriv fun s : ℝ => P n (q i + Pi.single x s) α β) 0)
    (ε := fun n s => ε n (q i + Pi.single x s))
    (ε' := fun n => deriv fun s : ℝ => ε n (q i + Pi.single x s))
    (ε'' := fun n => deriv (deriv fun s : ℝ => ε n (q i + Pi.single x s)) 0)
    (fun n => Eventually.of_forall fun s =>
      hasDerivAt_matrix.2 fun α β => (line_derivatives (hPd i n α β)).1 s)
    (by
      intro n
      rw [hasDerivAt_matrix]
      intro α β
      exact (line_derivatives (hPd i n α β)).2)
    (fun n => Eventually.of_forall fun s => (line_derivatives (hεd i n)).1 s)
    (fun n => (line_derivatives (hεd i n)).2)
    (fun n s => hdec.2.2.2.1 n _) (fun n m s hnm => hdec.2.2.2.2.1 n m _ hnm)
    (fun s => hdec.2.2.2.2.2 _)
  choose h' h'' X h1 h2 h3 using key
  have hzero : ∀ i, q i + Pi.single x (0 : ℝ) = q i := fun i => by simp
  have hneg : ∀ (i : 𝕂) (θ : ℝ), q i - Pi.single x θ = q i + Pi.single x (-θ) := fun i θ => by
    rw [Pi.single_neg, sub_eq_add_neg]
  have hberry : ∀ i, berry x P (q i) = Complex.I • ∑ n, P n (q i + Pi.single x (0 : ℝ)) *
      of fun α β => deriv (fun s : ℝ => P n (q i + Pi.single x s) α β) 0 := by
    intro i
    simp only [hzero]
    rfl
  have hbloch : ∀ i, bloch ε P (q i) =
      ∑ n, (ε n (q i + Pi.single x (0 : ℝ)) : ℂ) • P n (q i + Pi.single x (0 : ℝ)) := by
    intro i
    simp only [hzero]
    rfl
  -- derivatives with respect to the twist
  have hd1 : ∀ᶠ θ in 𝓝 (0 : ℝ), HasDerivAt (bandHam x q ε P W)
      (bandOp fun i => -(h' i (-θ))) θ := by
    have hneg0 : Tendsto (fun θ : ℝ => -θ) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := ℝ)).tendsto 0
    have hev := hneg0.eventually (eventually_all.2 h1)
    filter_upwards [hev] with θ hθ
    have h4 : ∀ i, HasDerivAt (fun θ => bloch ε P (q i - Pi.single x θ)) (-(h' i (-θ))) θ := by
      intro i
      simp only [hneg]
      have h5 := hasDerivAt_matrix.1 (hθ i)
      refine hasDerivAt_matrix.2 fun α β => ?_
      have h6 := (h5 α β).scomp θ (hasDerivAt_neg θ)
      rw [neg_one_smul] at h6
      exact h6
    have h7 := hasDerivAt_bandOp h4
    rw [hasDerivAt_matrix] at h7 ⊢
    intro s t
    exact (h7 s t).add_const _
  have hd2 : HasDerivAt (fun θ => bandOp fun i => -(h' i (-θ))) (bandOp h'') 0 := by
    refine hasDerivAt_bandOp fun i => hasDerivAt_matrix.2 fun α β => ?_
    have h5 := hasDerivAt_matrix.1 (h2 i) α β
    rw [← neg_zero] at h5
    have h6 := (h5.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).neg
    rw [neg_one_smul, neg_neg] at h6
    exact h6
  have hJ : current (bandHam x q ε P W) = bandOp fun i => -(h' i 0) := by
    have h := current_eq_of_hasDerivAt hd1.self_of_nhds
    simpa only [neg_zero] using h
  have hK : diamagnetic (bandHam x q ε P W) = bandOp h'' := diamagnetic_eq_of_hasDerivAt hd1 hd2
  refine ⟨bandOp X, ?_⟩
  have hsingle : ∀ i n, bandOp (Pi.single i (P n (q i))) =
      bandOp fun i' => if i' = i then P n (q i') else 0 := by
    intro i n
    congr 1
    funext i'
    by_cases h : i' = i
    · subst h; rw [Pi.single_eq_same, ite_eq_left rfl]
    · rw [Pi.single_eq_of_ne h, ite_eq_right h]
  simp only [hJ, hK, hsingle, bandOp_lie, bandOp_smul, bandOp_sum, bandOp_add, bandOp_sub]
  congr 1
  funext i
  have h4 := h3 i
  rw [← hberry, ← hbloch] at h4
  have h5 : ∑ i', ∑ n, ((deriv (deriv fun s : ℝ => ε n (q i' + Pi.single x s)) 0 : ℝ) : ℂ) •
      (if i = i' then P n (q i) else 0) =
      ∑ n, ((deriv (deriv fun s : ℝ => ε n (q i + Pi.single x s)) 0 : ℝ) : ℂ) • P n (q i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      exact Finset.sum_eq_zero fun n _ => by rw [ite_eq_right (Ne.symm hi'), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [h5]
  simp only [hzero] at h4
  rw [← h4]
  congr 1
  simp only [Ring.lie_def, Matrix.neg_mul, Matrix.mul_neg, smul_sub, smul_neg]
  abel

/-- The interband generator is Hermitian. -/
theorem berry_isHermitian (hdec : IsBandDecomposition ε P) (x : Fin d) (k : Fin d → ℝ) :
    (berry x P k).IsHermitian := by
  have hline : ∀ n α β, ContDiff ℝ 2 fun s : ℝ => P n (k + Pi.single x s) α β :=
    fun n α β => (hdec.2.1 n α β).comp (contDiff_line x k)
  have hd : ∀ n, HasDerivAt (fun s : ℝ => P n (k + Pi.single x s)) (partialK x (P n) k) 0 := by
    intro n
    rw [hasDerivAt_matrix]
    intro α β
    exact (line_derivatives (hline n α β)).1 0
  have hzero : k + Pi.single x (0 : ℝ) = k := by simp
  have hherm : ∀ n, (partialK x (P n) k)ᴴ = partialK x (P n) k := by
    intro n
    ext α β
    have h : (fun s : ℝ => P n (k + Pi.single x s) α β) =
        fun s => star (P n (k + Pi.single x s) β α) := by
      funext s
      exact ((hdec.2.2.1 n _).apply α β).symm
    rw [conjTranspose_apply, partialK, of_apply, of_apply, h, deriv.star]
  have hprod : ∀ n, partialK x (P n) k = partialK x (P n) k * P n k + P n k * partialK x (P n)
      k := by
    intro n
    have h1 := hasDerivAt_mul (hd n) (hd n)
    simp only [hdec.2.2.2.1 n, hzero] at h1
    exact hasDerivAt_matrix_unique (hd n) h1
  have hsum : ∑ n, partialK x (P n) k = 0 := by
    have h1 := hasDerivAt_matrix_sum hd
    simp only [hdec.2.2.2.2.2] at h1
    exact hasDerivAt_matrix_unique h1 (hasDerivAt_matrix.2 fun i j => hasDerivAt_const _ _)
  have h2 : ∑ n, P n k * partialK x (P n) k = -∑ n, partialK x (P n) k * P n k := by
    have h3 : ∑ n, partialK x (P n) k =
        ∑ n, partialK x (P n) k * P n k + ∑ n, P n k * partialK x (P n) k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => hprod n
    rw [hsum] at h3
    exact (neg_eq_of_add_eq_zero_right h3.symm).symm
  rw [IsHermitian, berry, conjTranspose_smul, conjTranspose_sum, RCLike.star_def, Complex.conj_I]
  simp only [conjTranspose_mul, hherm, (hdec.2.2.1 _ _).eq]
  rw [h2, smul_neg, neg_smul]

/-- **Theorem 7, the bound with interactions.** For an arbitrary Hermitian interaction `W` the
interband generator `B` is a Hermitian test operator. Together with any further Hermitian test
operators it bounds the stiffness and the Drude weight at every positive temperature and at
temperature zero, and the bound is at least as good as the trial value of the generator alone. -/
theorem theorem_7_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hdec : IsBandDecomposition ε P) (x : Fin d) (q : 𝕂 → Fin d → ℝ) {W : Op (𝕂 ×ₗ 𝕆)}
    (hW : W.IsHermitian) {H : ℝ → Op (𝕂 ×ₗ 𝕆)} (hH : H = bandHam x q ε P W) (e : EigenBasis (H 0))
    {B : Op (𝕂 ×ₗ 𝕆)} (hB : B = bandOp fun i => berry x P (q i)) {O : κ → Op (𝕂 ×ₗ 𝕆)}
    (hO : ∀ μ, (O μ).IsHermitian) {V : ℝ} (hV : 0 < V) :
    B.IsHermitian ∧
    (∀ β, 0 < β → stiffness V β H ≤ e.drude V β (current H) (diamagnetic H) ∧
      e.drude V β (current H) (diamagnetic H) ≤ schurBound V (gibbs β (H 0)) (H 0) (current H)
        (diamagnetic H) (fun μ : Option κ => μ.elim B O) ∧
      schurBound V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H)
          (fun μ : Option κ => μ.elim B O) ≤
        trialOne V (gibbs β (H 0)) (H 0) (current H) (diamagnetic H) B) ∧
    stiffnessZero V H ≤ (e.drudeZero V (current H) (diamagnetic H) : EReal) ∧
    e.drudeZero V (current H) (diamagnetic H) ≤ schurBound V e.groundState (H 0) (current H)
      (diamagnetic H) (fun μ : Option κ => μ.elim B O) ∧
    schurBound V e.groundState (H 0) (current H) (diamagnetic H) (fun μ : Option κ => μ.elim B O) ≤
      trialOne V e.groundState (H 0) (current H) (diamagnetic H) B := by
  subst hH hB
  simp only [← trialBound_unit]
  have hH := isTwist_bandHam hdec x q hW
  have hB : (bandOp fun i => berry x P (q i)).IsHermitian :=
    bandOp_isHermitian fun i => berry_isHermitian hdec x (q i)
  have hall : ∀ μ : Option κ, (μ.elim (bandOp fun i => berry x P (q i)) O).IsHermitian := by
    rintro (_ | μ)
    · exact hB
    · exact hO μ
  have hmono := theorem_1_mono (J := current (bandHam x q ε P W))
    (K := diamagnetic (bandHam x q ε P W)) e
    (O := fun _ : Unit => bandOp fun i => berry x P (q i)) hall (by
      rintro _ ⟨u, rfl⟩
      exact ⟨none, rfl⟩) hV
  refine ⟨hB, fun β hβ => ?_, ?_⟩
  · have h1 := theorem_1 hH e hall hV hβ
    have h2 := theorem_1 hH e (O := fun _ : Unit => bandOp fun i => berry x P (q i))
      (fun _ => hB) hV hβ
    exact ⟨h1.1, h1.2.1, (hmono.1 β hβ).trans (h2.2.2.2 ⟨fun _ => 1, rfl⟩)⟩
  · have h1 := theorem_1_zero hH e hall hV
    have h2 := theorem_1_zero hH e (O := fun _ : Unit => bandOp fun i => berry x P (q i))
      (fun _ => hB) hV
    exact ⟨h1.2.2.1, h1.2.2.2.1, hmono.2.trans (h2.2.2.2.2.2 ⟨fun _ => 1, rfl⟩)⟩

/-- **The exact intraband identity.** Without interaction the trial value of the interband generator
at coefficient one is `V⁻¹` times the sum of the band curvatures times the occupations, as an
identity of complex numbers and for the real parts, in every state `ρ` that commutes with the
Hamiltonian. The occupation of band `n` at the wavevector `k` is `c_k† P n(k) c_k`. For flat bands
the value is zero. -/
theorem intraband_identity (hdec : IsBandDecomposition ε P) (x : Fin d) (q : 𝕂 → Fin d → ℝ)
    (e : EigenBasis (bandHam x q ε P 0 0)) {V : ℝ} (hV : 0 < V) :
    (∀ ρ, Commute ρ (bandHam x q ε P 0 0) →
      (V : ℂ)⁻¹ * expect ρ (diamagnetic (bandHam x q ε P 0)
          - (2 * Complex.I) • ⁅current (bandHam x q ε P 0), bandOp fun i => berry x P (q i)⁆
          + ⁅bandOp fun i => berry x P (q i),
              ⁅bandHam x q ε P 0 0, bandOp fun i => berry x P (q i)⁆⁆) =
        (V : ℂ)⁻¹ * ∑ i, ∑ n,
          ((deriv (deriv fun s : ℝ => ε n (q i + Pi.single x s)) 0 : ℝ) : ℂ) *
            expect ρ (bandOp (Pi.single i (P n (q i)))) ∧
      trialBound V ρ (bandHam x q ε P 0 0) (current (bandHam x q ε P 0))
          (diamagnetic (bandHam x q ε P 0)) (fun _ : Unit => bandOp fun i => berry x P (q i))
          (fun _ => 1) =
        V⁻¹ * ∑ i, ∑ n, deriv (deriv fun s : ℝ => ε n (q i + Pi.single x s)) 0 *
            (expect ρ (bandOp (Pi.single i (P n (q i))))).re) ∧
    Commute e.groundState (bandHam x q ε P 0 0) ∧
    (∀ β, Commute (gibbs β (bandHam x q ε P 0 0)) (bandHam x q ε P 0 0)) ∧
    ((∀ i n, deriv (deriv fun s : ℝ => ε n (q i + Pi.single x s)) 0 = 0) →
      (∀ β, 0 < β → e.drude V β (current (bandHam x q ε P 0)) (diamagnetic (bandHam x q ε P 0)) ≤
        0) ∧
      e.drudeZero V (current (bandHam x q ε P 0)) (diamagnetic (bandHam x q ε P 0)) ≤ 0) := by
  obtain ⟨X, hX⟩ := bandHam_identity hdec x q (0 : Op (𝕂 ×ₗ 𝕆))
  have h0 : bandHam x q ε P 0 0 = bandOp fun i => bloch ε P (q i) := by
    simp only [bandHam, Pi.single_zero, sub_zero, add_zero]
  rw [← h0] at hX
  have hB : (bandOp fun i => berry x P (q i)).IsHermitian :=
    bandOp_isHermitian fun i => berry_isHermitian hdec x (q i)
  have hcomm : ∀ (ρ : Op (𝕂 ×ₗ 𝕆)) (p : _ → ℝ), (e.elem ρ = diagonal fun i => (p i : ℂ)) →
      Commute ρ (bandHam x q ε P 0 0) := by
    intro ρ p hp
    rw [commute_iff_lie_eq, ← e.conj_elem ⁅ρ, _⁆, e.elem_lie, hp, e.elem_self, Ring.lie_def,
      diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_sub]
    simp [mul_comm]
  have key : ∀ ρ, Commute ρ (bandHam x q ε P 0 0) →
      expect ρ (diamagnetic (bandHam x q ε P 0)
          - (2 * Complex.I) • ⁅current (bandHam x q ε P 0), bandOp fun i => berry x P (q i)⁆
          + ⁅bandOp fun i => berry x P (q i),
              ⁅bandHam x q ε P 0 0, bandOp fun i => berry x P (q i)⁆⁆) =
        ∑ i, ∑ n, ((deriv (deriv fun s : ℝ => ε n (q i + Pi.single x s)) 0 : ℝ) : ℂ) *
            expect ρ (bandOp (Pi.single i (P n (q i)))) := by
    intro ρ hρ
    have hzero : ∀ Z, expect ρ ⁅bandHam x q ε P 0 0, Z⁆ = 0 := by
      intro Z
      rw [expect, Ring.lie_def, mul_sub, trace_sub, ← mul_assoc, hρ.eq, mul_assoc, trace_mul_comm,
        ← mul_assoc, sub_self]
    rw [hX, expect_add, hzero, add_zero, expect_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [expect_sum]
    exact Finset.sum_congr rfl fun n _ => expect_smul _ _ _
  have htrial : ∀ ρ, Commute ρ (bandHam x q ε P 0 0) →
      trialBound V ρ (bandHam x q ε P 0 0) (current (bandHam x q ε P 0))
          (diamagnetic (bandHam x q ε P 0)) (fun _ : Unit => bandOp fun i => berry x P (q i))
          (fun _ => 1) =
        V⁻¹ * ∑ i, ∑ n, deriv (deriv fun s : ℝ => ε n (q i + Pi.single x s)) 0 *
            (expect ρ (bandOp (Pi.single i (P n (q i))))).re := by
    intro ρ hρ
    have h1 := congrArg Complex.re (key ρ hρ)
    simp only [Complex.re_sum, Complex.re_ofReal_mul] at h1
    rw [← h1, expect_add, expect_sub, mul_smul, expect_smul, Complex.add_re, Complex.sub_re]
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2, Complex.re_ofReal_mul]
    simp only [trialBound, dotProduct, mulVec, Finset.univ_unique, Finset.sum_singleton,
      staticVec, staticGram, staticLin, staticForm, of_apply]
    ring
  have hground := hcomm _ _ e.elem_groundState
  have hgibbs := fun β => hcomm _ _ (e.elem_gibbs β)
  refine ⟨fun ρ hρ => ⟨by rw [key ρ hρ], htrial ρ hρ⟩, hground, hgibbs, fun hflat => ?_⟩
  have hval : ∀ ρ, Commute ρ (bandHam x q ε P 0 0) →
      trialBound V ρ (bandHam x q ε P 0 0) (current (bandHam x q ε P 0))
        (diamagnetic (bandHam x q ε P 0)) (fun _ : Unit => bandOp fun i => berry x P (q i))
        (fun _ => 1) = 0 := by
    intro ρ hρ
    rw [htrial ρ hρ]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun n _ => ?_)
    rw [hflat, zero_mul]
  have hH := isTwist_bandHam hdec x q (W := 0) isHermitian_zero
  refine ⟨fun β hβ => ?_, ?_⟩
  · have h1 := theorem_1 hH e (O := fun _ : Unit => bandOp fun i => berry x P (q i))
      (fun _ => hB) hV hβ
    exact (h1.2.1.trans (h1.2.2.2 ⟨fun _ => 1, rfl⟩)).trans (hval _ (hgibbs β)).le
  · have h1 := theorem_1_zero hH e (O := fun _ : Unit => bandOp fun i => berry x P (q i))
      (fun _ => hB) hV
    exact (h1.2.2.2.1.trans (h1.2.2.2.2.2 ⟨fun _ => 1, rfl⟩)).trans (hval _ hground).le

/-- **Theorem 7, the exact intraband identity.** Without interaction the trial value of the
interband generator `B` is `V⁻¹` times the sum of the band curvatures times the occupations, in
every state `ρ` that commutes with the Hamiltonian: the Gibbs state, also with a fixed particle
number, and the mixture of all ground states. The occupation of band `n` at the wavevector `k` is
`c_k† P n(k) c_k`. For flat bands the value is zero, so the Drude weight is at most zero at every
temperature. -/
theorem theorem_7_intraband (hdec : IsBandDecomposition ε P) (x : Fin d) (q : 𝕂 → Fin d → ℝ)
    {H : ℝ → Op (𝕂 ×ₗ 𝕆)} (hH : H = bandHam x q ε P 0) (e : EigenBasis (H 0)) {V : ℝ} (hV : 0 < V) :
    (∀ ρ, Commute ρ (H 0) →
      trialOne V ρ (H 0) (current H) (diamagnetic H) (bandOp fun i => berry x P (q i)) =
        V⁻¹ * ∑ i, ∑ n, deriv (deriv fun s : ℝ => ε n (q i + Pi.single x s)) 0 *
          (expect ρ (bandOp (Pi.single i (P n (q i))))).re) ∧
    Commute e.groundState (H 0) ∧ (∀ β, Commute (gibbs β (H 0)) (H 0)) ∧
    ((∀ i n, deriv (deriv fun s : ℝ => ε n (q i + Pi.single x s)) 0 = 0) →
      (∀ β, 0 < β → e.drude V β (current H) (diamagnetic H) ≤ 0) ∧
      e.drudeZero V (current H) (diamagnetic H) ≤ 0) := by
  subst hH
  simp only [← trialBound_unit]
  obtain ⟨h1, h2⟩ := intraband_identity hdec x q e hV
  exact ⟨fun ρ hρ => (h1 ρ hρ).2, h2⟩

end Bands

end MazurDual
