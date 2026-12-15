import OMAStatements.S_mo_188524

open Matrix Polynomial OMA.S_mo_188524

namespace OMA.P_mo_188524

private theorem largeTranscendental : ∃ t : ℝ, 1 < t ∧ Transcendental ℚ t := by
  by_contra h
  have hc := (Algebraic.countable ℚ ℝ).preimage
    (show Function.Injective (fun x : ℝ => Real.exp x + 1) from
      fun _ _ e => Real.exp_injective (add_right_cancel e))
  have hu : (Set.univ : Set ℝ).Countable := hc.mono (fun x _ => by
    change IsAlgebraic ℚ (Real.exp x + 1)
    by_contra hx
    exact h ⟨Real.exp x + 1, by linarith [Real.exp_pos x], hx⟩)
  exact not_countable (Set.countable_univ_iff.mp hu)

private noncomputable def denominator (t : ℝ) : ℝ := t ^ 3 - 1

private noncomputable def surface (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, -t ^ 2 / denominator t, 1 / denominator t;
     0, 0, 1 / denominator t, -t / denominator t;
     t, 1, 0, 0;
     1, t ^ 2, 0, 0]

private def polarization : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     -1, 0, 0, 0;
     0, -1, 0, 0]

private noncomputable def integralReal {m n : Type} (A : Matrix m n ℤ) : Matrix m n ℝ :=
  A.map fun z => (z : ℝ)

private noncomputable def rationalReal {m n : Type} (A : Matrix m n ℚ) : Matrix m n ℝ :=
  A.map fun z => (z : ℝ)

private theorem den_pos {t : ℝ} (ht : 1 < t) : 0 < denominator t := by
  unfold denominator
  linarith [one_lt_pow₀ ht (by decide : (3 : ℕ) ≠ 0)]

private theorem surface_square (t : ℝ) (hd : denominator t ≠ 0) :
    surface t * surface t = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [surface, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
    field_simp [hd] <;> simp [denominator] <;> ring

private theorem polarization_square : polarization * polarization = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [polarization, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private theorem polarization_intertwines (t : ℝ) :
    integralReal polarization * surface t = (- (surface t).transpose) * integralReal polarization := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [integralReal, polarization, surface, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem positiveQuadratic {a b x y : ℝ} (ha : 1 < a) (hb : 1 < b) :
    0 ≤ a * x^2 + 2*x*y + b*y^2 ∧
      (x ≠ 0 ∨ y ≠ 0 → 0 < a * x^2 + 2*x*y + b*y^2) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr ha.le) (sq_nonneg x)
  have h₂ := mul_nonneg (sub_nonneg.mpr hb.le) (sq_nonneg y)
  refine ⟨by nlinarith [sq_nonneg (x+y)], ?_⟩
  rintro (hx | hy)
  · nlinarith [sq_nonneg (x+y), mul_pos (sub_pos.mpr ha) (sq_pos_of_ne_zero hx)]
  · nlinarith [sq_nonneg (x+y), mul_pos (sub_pos.mpr hb) (sq_pos_of_ne_zero hy)]

private theorem surface_polarizable (t : ℝ) (ht : 1 < t) :
    polarizable (surface t) := by
  refine ⟨polarization, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [polarization]
  · change (surface t).transpose * integralReal polarization * surface t =
      integralReal polarization
    have h := polarization_intertwines t
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, Matrix.mul_neg,
      ← Matrix.transpose_mul, surface_square t (den_pos ht).ne']
    simp
  · intro x hx
    change 0 < dotProduct x ((integralReal polarization * surface t) *ᵥ x)
    have ht₂ : 1 < t ^ 2 := one_lt_pow₀ ht (by decide)
    obtain ⟨hx₁, hx₂⟩ := positiveQuadratic (x := x 0) (y := x 1) ht ht₂
    obtain ⟨hy₁, hy₂⟩ := positiveQuadratic (x := x 2) (y := -x 3) ht₂ ht
    have hvalue : dotProduct x ((integralReal polarization * surface t) *ᵥ x) =
        (t * (x 0)^2 + 2*(x 0)*(x 1) + t^2*(x 1)^2) +
        (t^2*(x 2)^2 + 2*(x 2)*(-x 3) + t*(-x 3)^2) / denominator t := by
      norm_num [dotProduct, Matrix.mulVec, integralReal, surface, polarization, Matrix.mul_apply,
        Fin.sum_univ_succ]
      rw [show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
      ring
    rw [hvalue]
    have hne : (x 0 ≠ 0 ∨ x 1 ≠ 0) ∨ (x 2 ≠ 0 ∨ -x 3 ≠ 0) := by
      by_contra hn
      push Not at hn
      apply hx
      funext i
      fin_cases i
      · exact hn.1.1
      · exact hn.1.2
      · exact hn.2.1
      · simpa using hn.2.2
    rcases hne with ha | hb
    · exact add_pos_of_pos_of_nonneg (hx₂ ha) (div_nonneg hy₁ (den_pos ht).le)
    · exact add_pos_of_nonneg_of_pos hx₁ (div_pos (hy₂ hb) (den_pos ht))

private def constantVector (v : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![v 3, v 2, -v 1, -v 0]

private def linearVector (v : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![0, -v 3, -v 0, 0]

private def quadraticVector (v : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![-v 2, 0, 0, -v 1]

private def cubicVector (v : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![0, 0, v 1, v 0]

private def quarticVector (v : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![0, 0, v 0, 0]

private def quinticVector (v : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![0, 0, 0, v 1]

private theorem invariantCoefficients (t : ℝ) (ht : Transcendental ℚ t)
    (hd : denominator t ≠ 0) (F : Matrix (Fin 2) (Fin 4) ℚ)
    (K : Matrix (Fin 2) (Fin 2) ℝ)
    (hF : rationalReal F * surface t = K * rationalReal F)
    (v : Fin 4 → ℚ) (hv : F *ᵥ v = 0) :
    F *ᵥ constantVector v = 0 ∧ F *ᵥ quarticVector v = 0 ∧ F *ᵥ quinticVector v = 0 := by
  let r : Fin 4 → ℝ := fun i => (v i : ℝ)
  have hr : rationalReal F *ᵥ r = 0 := by
    funext i
    have h := congrArg (fun q : ℚ => (q : ℝ)) (congrFun hv i)
    simpa [rationalReal, r, Matrix.mulVec, dotProduct] using h
  have hz : rationalReal F *ᵥ (surface t *ᵥ r) = 0 := by
    rw [mulVec_mulVec, hF, ← mulVec_mulVec, hr, mulVec_zero]
  have hpoly (i : Fin 2) :
      monomial 0 ((F *ᵥ constantVector v) i) +
      monomial 1 ((F *ᵥ linearVector v) i) +
      monomial 2 ((F *ᵥ quadraticVector v) i) +
      monomial 3 ((F *ᵥ cubicVector v) i) +
      monomial 4 ((F *ᵥ quarticVector v) i) +
      monomial 5 ((F *ᵥ quinticVector v) i) = 0 := by
    apply (transcendental_iff.mp ht)
    have heval :
        aeval t (monomial 0 ((F *ᵥ constantVector v) i) +
          monomial 1 ((F *ᵥ linearVector v) i) +
          monomial 2 ((F *ᵥ quadraticVector v) i) +
          monomial 3 ((F *ᵥ cubicVector v) i) +
          monomial 4 ((F *ᵥ quarticVector v) i) +
          monomial 5 ((F *ᵥ quinticVector v) i)) =
          denominator t * (rationalReal F *ᵥ (surface t *ᵥ r)) i := by
      simp [aeval_monomial, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        rationalReal, surface, r, constantVector, linearVector, quadraticVector,
        cubicVector, quarticVector, quinticVector]
      field_simp [hd]
      unfold denominator
      ring
    rw [heval, hz]
    simp
  refine ⟨?_, ?_, ?_⟩ <;> funext i
  · have h := congrArg (fun p : ℚ[X] => p.coeff 0) (hpoly i)
    norm_num [coeff_monomial] at h
    exact h
  · have h := congrArg (fun p : ℚ[X] => p.coeff 4) (hpoly i)
    norm_num [coeff_monomial] at h
    exact h
  · have h := congrArg (fun p : ℚ[X] => p.coeff 5) (hpoly i)
    norm_num [coeff_monomial] at h
    exact h

private theorem noRationalMap (t : ℝ) (ht : Transcendental ℚ t) (hd : denominator t ≠ 0)
    (F : Matrix (Fin 2) (Fin 4) ℚ) (K : Matrix (Fin 2) (Fin 2) ℝ)
    (hF : rationalReal F * surface t = K * rationalReal F) : F = 0 := by
  let W := LinearMap.ker F.mulVecLin
  have hW : W ≠ ⊥ := by
    intro he
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    simp [Module.finrank_pi] at hle
  have hc {v} (hv : v ∈ W) := invariantCoefficients t ht hd F K hF v
    (show F *ᵥ v = 0 from hv)
  have hzero {v} (hv : v ∈ W) : constantVector v ∈ W := (hc hv).1
  have hfour {v} (hv : v ∈ W) : quarticVector v ∈ W := (hc hv).2.1
  have hfive {v} (hv : v ∈ W) : quinticVector v ∈ W := (hc hv).2.2
  let e (i : Fin 4) : Fin 4 → ℚ := Pi.single i 1
  have e2 {v} (hv : v ∈ W) (hn : v 0 ≠ 0) : e 2 ∈ W := by
    have h := W.smul_mem (v 0)⁻¹ (hfour hv)
    convert h using 1
    funext i
    fin_cases i <;> simp [e, quarticVector, hn]
  have e3 {v} (hv : v ∈ W) (hn : v 1 ≠ 0) : e 3 ∈ W := by
    have h := W.smul_mem (v 1)⁻¹ (hfive hv)
    convert h using 1
    funext i
    fin_cases i <;> simp [e, quinticVector, hn]
  have cycle0 (h : e 3 ∈ W) : e 0 ∈ W := by
    convert hzero h using 1
    funext i
    fin_cases i <;> simp [e, constantVector]
  have cycle1 (h : e 2 ∈ W) : e 1 ∈ W := by
    convert hzero h using 1
    funext i
    fin_cases i <;> simp [e, constantVector]
  have cycle2 (h : e 0 ∈ W) : e 2 ∈ W := e2 h (by simp [e])
  have cycle3 (h : e 1 ∈ W) : e 3 ∈ W := e3 h (by simp [e])
  obtain ⟨v, hv, hn⟩ : ∃ v ∈ W, v ≠ 0 := by
    by_contra h
    push Not at h
    exact hW (W.eq_bot_iff.mpr h)
  have he₂ : e 2 ∈ W := by
    by_cases h0 : v 0 = 0
    · by_cases h1 : v 1 = 0
      · by_cases h2 : v 2 = 0
        · have h3 : v 3 ≠ 0 := by
            intro h3
            apply hn
            funext i
            fin_cases i <;> assumption
          exact e2 (hzero hv) (by simpa [constantVector] using h3)
        · exact cycle2 (cycle0 (e3 (hzero hv) (by simpa [constantVector] using h2)))
      · exact cycle2 (cycle0 (e3 hv h1))
    · exact e2 hv h0
  have hall (j : Fin 4) : e j ∈ W := by
    fin_cases j
    · exact cycle0 (cycle3 (cycle1 he₂))
    · exact cycle1 he₂
    · exact he₂
    · exact cycle3 (cycle1 he₂)
  ext i j
  have hh : F *ᵥ Pi.single j 1 = 0 := hall j
  simpa [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hh i

private theorem integralReal_mul {m n p : Type} [Fintype n]
    (A : Matrix m n ℤ) (B : Matrix n p ℤ) :
    integralReal (A * B) = integralReal A * integralReal B :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem noIntegralMap (t : ℝ) (ht : Transcendental ℚ t) (hd : denominator t ≠ 0)
    (F : Matrix (Fin 2) (Fin 4) ℤ) (K : Matrix (Fin 2) (Fin 2) ℝ)
    (hF : integralReal F * surface t = K * integralReal F) : F = 0 := by
  let Fq := F.map (fun z => (z : ℚ))
  have hc : rationalReal Fq = integralReal F := by
    ext i j
    simp [Fq, rationalReal, integralReal]
  have hq := noRationalMap t ht hd Fq K (hc ▸ hF)
  ext i j
  have h := congrFun (congrFun hq i) j
  simpa [Fq] using h

private theorem noDualMap (t : ℝ) (ht : Transcendental ℚ t) (hd : denominator t ≠ 0)
    (F : Matrix (Fin 2) (Fin 4) ℤ) (K : Matrix (Fin 2) (Fin 2) ℝ)
    (hF : integralReal F * (-(surface t).transpose) = K * integralReal F) : F = 0 := by
  have h : integralReal (F * polarization) * surface t = K * integralReal (F * polarization) := by
    rw [integralReal_mul, Matrix.mul_assoc, polarization_intertwines, ← Matrix.mul_assoc, hF,
      Matrix.mul_assoc]
  have hzero := noIntegralMap t ht hd (F * polarization) K h
  have hneg : -F = 0 := by
    simpa [Matrix.mul_assoc, polarization_square] using
      congrArg (fun M : Matrix (Fin 2) (Fin 4) ℤ => M * polarization) hzero
  exact neg_eq_zero.mp hneg

private theorem componentMaps {ι κ : Type} [Fintype ι] [Fintype κ]
    (J D : Matrix ι ι ℝ) (K L : Matrix κ κ ℝ)
    (S : Matrix (κ ⊕ κ) (ι ⊕ ι) ℝ)
    (h : S * fromBlocks J 0 0 D = fromBlocks K 0 0 L * S) :
    S.toBlocks₁₁ * J = K * S.toBlocks₁₁ ∧ S.toBlocks₁₂ * D = K * S.toBlocks₁₂ := by
  rw [← S.fromBlocks_toBlocks, fromBlocks_multiply, fromBlocks_multiply] at h
  exact ⟨by simpa using congrArg Matrix.toBlocks₁₁ h,
    by simpa using congrArg Matrix.toBlocks₁₂ h⟩

private theorem firstComponent {ι : Type} [Fintype ι]
    (J : Matrix ι ι ℝ) (K L : Matrix (Fin 2) (Fin 2) ℝ)
    (F : Matrix (Fin 2 ⊕ Fin 2) ι ℝ)
    (h : F * J = fromBlocks K 0 0 L * F) :
    F.submatrix Sum.inl id * J = K * F.submatrix Sum.inl id := by
  ext i j
  have hh := congrFun (congrFun h (Sum.inl i)) j
  simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hh

theorem counterexample : ¬ (type_of% @OMA.S_mo_188524.main) := by
  intro h
  obtain ⟨t, ht, htrans⟩ := largeTranscendental
  have hd := (den_pos ht).ne'
  obtain ⟨K, L, _, _, S, T, hST, _, hS, _⟩ :=
    h (surface t) (surface_square t hd) (surface_polarizable t ht)
  obtain ⟨hleft, hright⟩ := componentMaps (surface t) (-(surface t).transpose)
    (fromBlocks K 0 0 L) (-(fromBlocks K 0 0 L).transpose) (integralReal S) hS
  have hl : (S.toBlocks₁₁.submatrix Sum.inl id) = 0 := by
    apply noIntegralMap t htrans hd _ K
    exact firstComponent _ K L _ hleft
  have hr : (S.toBlocks₁₂.submatrix Sum.inl id) = 0 := by
    apply noDualMap t htrans hd _ K
    exact firstComponent _ K L _ hright
  let i : (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2) := Sum.inl (Sum.inl 0)
  have hrow (j : Fin 4 ⊕ Fin 4) : S i j = 0 := by
    rcases j with j | j
    · exact congrFun (congrFun hl 0) j
    · exact congrFun (congrFun hr 0) j
  have he := congrFun (congrFun hST i) i
  simp [Matrix.mul_apply, hrow] at he

end OMA.P_mo_188524

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188524.main) :=
  OMA.P_mo_188524.counterexample
