import OMAStatements.S_mo_506951
import Mathlib.Data.Matrix.Block
import Mathlib.Topology.Instances.Matrix

open OMA.S_mo_506951 Matrix ComplexConjugate

namespace OMA.P_mo_506951

def conjF : (ℝ → ℂ) →+* (ℝ → ℂ) where
  toFun f x := conj (f x)
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem conj_mem (b : LaurentC) : (fun x => conj (b.val x)) ∈ laurentSubring := by
  change conjF b.val ∈ laurentSubring
  rcases b with ⟨b, hb⟩
  induction hb using Subring.closure_induction with
  | mem f hf =>
    rcases hf with ⟨c, rfl⟩ | (rfl | hf)
    · exact Subring.subset_closure (Or.inl ⟨conj c, rfl⟩)
    · have h : conjF tFunc = tInvFunc := by
        funext x
        apply Complex.ext <;> simp [conjF, tFunc, tInvFunc]
      change conjF tFunc ∈ laurentSubring
      rw [h]
      exact Subring.subset_closure (Or.inr (Or.inr rfl))
    · rw [Set.mem_singleton_iff] at hf
      subst f
      have h : conjF tInvFunc = tFunc := by
        funext x
        apply Complex.ext <;> rfl
      change conjF tInvFunc ∈ laurentSubring
      rw [h]
      exact Subring.subset_closure (Or.inr (Or.inl rfl))
  | zero => change conjF 0 ∈ laurentSubring; rw [map_zero]; exact laurentSubring.zero_mem
  | one => change conjF 1 ∈ laurentSubring; rw [map_one]; exact laurentSubring.one_mem
  | add x y _ _ hx hy =>
    change conjF (x + y) ∈ laurentSubring
    rw [map_add]
    exact laurentSubring.add_mem hx hy
  | neg x _ hx =>
    change conjF (-x) ∈ laurentSubring
    rw [map_neg]
    exact laurentSubring.neg_mem hx
  | mul x y _ _ hx hy =>
    change conjF (x * y) ∈ laurentSubring
    rw [map_mul]
    exact laurentSubring.mul_mem hx hy

theorem parts (b : LaurentC) :
    ∃! p : RealCircleRing × RealCircleRing, b = p.1.val + iConst * p.2.val := by
  let c : LaurentC := ⟨_, conj_mem b⟩
  let a : RealCircleRing := ⟨halfA.val * (b + c), fun x => by
    change ((1 / 2 : ℂ) * (b.val x + conj (b.val x))).im = 0
    simp⟩
  let d : RealCircleRing := ⟨-(halfA.val * iConst) * (b - c), fun x => by
    change (-((1 / 2 : ℂ) * Complex.I) * (b.val x - conj (b.val x))).im = 0
    simp [Complex.mul_im]⟩
  have ha (x : ℝ) : a.val.val x = (b.val x).re := by
    change (1 / 2 : ℂ) * (b.val x + conj (b.val x)) = _
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im] <;> ring
  have hd (x : ℝ) : d.val.val x = (b.val x).im := by
    change -((1 / 2 : ℂ) * Complex.I) * (b.val x - conj (b.val x)) = _
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im] <;> ring
  refine ⟨(a,d), ?_, ?_⟩
  · apply Subtype.ext
    funext x
    change b.val x = a.val.val x + Complex.I * d.val.val x
    rw [ha, hd]
    apply Complex.ext <;> simp
  · rintro ⟨p,q⟩ h
    have he (x : ℝ) : b.val x = p.val.val x + Complex.I * q.val.val x :=
      congrArg (fun z : LaurentC => z.val x) h
    apply Prod.ext
    · apply Subtype.ext; apply Subtype.ext
      funext x
      rw [ha]
      apply Complex.ext <;> simp [he x, Complex.mul_re, q.property x, p.property x]
    · apply Subtype.ext; apply Subtype.ext
      funext x
      rw [hd]
      apply Complex.ext <;> simp [he x, Complex.mul_im, p.property x, q.property x]

def evalC (x : ℝ) : LaurentC →+* ℂ where
  toFun z := z.val x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def evalR (x : ℝ) : RealCircleRing →+* ℝ where
  toFun z := (z.val.val x).re
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' a b := by
    change (a.val.val x * b.val.val x).re = _
    simp [Complex.mul_re, a.property x, b.property x]

theorem regular (z : LaurentC) : Continuous z.val ∧ z.val (2 * Real.pi) = z.val 0 := by
  rcases z with ⟨z, hz⟩
  induction hz using Subring.closure_induction with
  | mem f hf =>
    rcases hf with ⟨c, rfl⟩ | (rfl | hf)
    · exact ⟨continuous_const, rfl⟩
    · refine ⟨?_, by simp [tFunc, Real.cos_two_pi, Real.sin_two_pi]⟩
      exact Complex.equivRealProdCLM.symm.continuous.comp
        (Real.continuous_cos.prodMk Real.continuous_sin.neg)
    · rw [Set.mem_singleton_iff] at hf
      subst f
      refine ⟨?_, by simp [tInvFunc, Real.cos_two_pi, Real.sin_two_pi]⟩
      exact Complex.equivRealProdCLM.symm.continuous.comp
        (Real.continuous_cos.prodMk Real.continuous_sin)
  | zero => exact ⟨continuous_const, rfl⟩
  | one => exact ⟨continuous_const, rfl⟩
  | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, congrArg₂ (· + ·) hx.2 hy.2⟩
  | neg x _ hx => exact ⟨hx.1.neg, congrArg Neg.neg hx.2⟩
  | mul x y _ _ hx hy => exact ⟨hx.1.mul hy.1, congrArg₂ (· * ·) hx.2 hy.2⟩

theorem eval_inj {m n : Type*} {A B : Matrix m n LaurentC}
    (h : ∀ x, A.map (evalC x) = B.map (evalC x)) : A = B := by
  ext i j : 1
  apply Subtype.ext
  funext x
  exact congrArg (fun M : Matrix m n ℂ => M i j) (h x)

theorem factors : ∃ (U : Matrix (Fin 2) (Fin 1) LaurentC)
    (W : Matrix (Fin 1) (Fin 2) LaurentC),
    U * W = mobiusIdem.map Subtype.val ∧ W * U = 1 := by
  let a := halfA.val * (1 + xGen.val)
  let b := halfA.val * yGen.val
  let d := halfA.val * (1 - xGen.val)
  refine ⟨!![a + iConst * b; b + iConst * d], !![a - iConst * b, b - iConst * d], ?_, ?_⟩
  all_goals
    apply eval_inj
    intro x
    rw [Matrix.map_mul]
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mobiusIdem, a, b, d,
        show evalC x halfA.val = 1 / 2 from rfl, show evalC x iConst = Complex.I from rfl,
        show evalC x xGen.val = (Real.cos x : ℂ) from rfl,
        show evalC x yGen.val = (Real.sin x : ℂ) from rfl, -Complex.ofReal_sin, -Complex.ofReal_cos] <;>
      apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;>
      nlinarith [Real.sin_sq_add_cos_sq x]

theorem zero_blocks {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) :
    (blockDiagIdem A (1 : Matrix (Fin 0) (Fin 0) R)) = A := by
  ext i j : 1
  simp [blockDiagIdem, i.isLt, j.isLt]

theorem blocks {R : Type*} [CommRing R] {m k : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    (blockDiagIdem A (1 : Matrix (Fin k) (Fin k) R)).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks A 0 0 1 := by
  ext (i | i) (j | j) : 1 <;>
    simp [blockDiagIdem, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd, Fin.eta, Fin.isLt]
  have h (a : Fin k) : (⟨(finSumFinEquiv (Sum.inr a) : Fin (m+k)).val - m,
      by have := a.isLt; simp [finSumFinEquiv_apply_right, Fin.val_natAdd, this]⟩ : Fin k) = a := by
    apply Fin.ext
    simp [finSumFinEquiv_apply_right, Fin.val_natAdd]
  rw [h i, h j]

theorem eval_mobius (x : ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ)
    (hV : V = !![Real.cos x; Real.sin x]) :
    mobiusIdem.map (evalR (2*x)) = V * V.transpose := by
  subst V
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [mobiusIdem, Matrix.mul_apply,
      show evalR (2*x) halfA = 1 / 2 by norm_num [evalR, halfA],
      show evalR (2*x) xGen = Real.cos (2*x) from rfl,
      show evalR (2*x) yGen = Real.sin (2*x) from rfl,
      Real.cos_two_mul, Real.sin_two_mul] <;>
    nlinarith [Real.sin_sq_add_cos_sq x]

theorem nontrivial_class : ¬ SameK0Class mobiusIdem trivialRank1Idem := by
  rintro ⟨k,U,W,hU,hW⟩
  let u (x : ℝ) := (U.map (evalR (2*x))).submatrix finSumFinEquiv finSumFinEquiv
  let w (x : ℝ) := (W.map (evalR (2*x))).submatrix finSumFinEquiv finSumFinEquiv
  let v (x : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := !![Real.cos x; Real.sin x]
  let s (x : ℝ) : Matrix (Fin 2 ⊕ Fin k) (Fin 1 ⊕ Fin k) ℝ :=
    fromBlocks (v x) 0 0 1
  have hv (x : ℝ) : (v x).transpose * v x = 1 := by
    ext i j : 1
    fin_cases i; fin_cases j
    simpa [v, Matrix.mul_apply, Fin.sum_univ_two, pow_two, add_comm] using Real.sin_sq_add_cos_sq x
  have hs (x : ℝ) : (s x).transpose * s x = 1 := by
    simp [s, fromBlocks_transpose, fromBlocks_multiply, hv, fromBlocks_one]
  have hu (x : ℝ) : u x * w x = s x * (s x).transpose := by
    simp only [u, w, submatrix_mul_equiv, ← Matrix.map_mul, hU]
    rw [Matrix.submatrix_map, blocks, fromBlocks_map]
    simp [s, fromBlocks_transpose, fromBlocks_multiply, ← eval_mobius x (v x) rfl]
  have hw (x : ℝ) : w x * u x = 1 := by
    simp only [u, w, submatrix_mul_equiv, ← Matrix.map_mul, hW]
    rw [Matrix.submatrix_map, blocks, trivialRank1Idem, fromBlocks_one]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  let f (x : ℝ) := ((s x).transpose * u x).det
  have hn (x : ℝ) : f x ≠ 0 := by
    have h : ((s x).transpose * u x) * (w x * s x) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (u x), hu, Matrix.mul_assoc (s x),
        hs, Matrix.mul_one, hs]
    have hd := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at hd
    change f x * (w x * s x).det = 1 at hd
    intro hz
    rw [hz, zero_mul] at hd
    exact zero_ne_one hd
  have hc : Continuous f := by
    apply Continuous.matrix_det
    apply Continuous.matrix_mul
    · apply continuous_matrix
      rintro (i | i) (j | j)
      · have hi : i = 0 := Subsingleton.elim _ _
        subst i
        fin_cases j <;> first | exact Real.continuous_cos | exact Real.continuous_sin
      all_goals exact continuous_const
    · apply continuous_matrix
      intro i j
      exact (Complex.continuous_re.comp (regular (U (finSumFinEquiv i) (finSumFinEquiv j)).val).1).comp
        (continuous_const.mul continuous_id)
  have he : u Real.pi = u 0 := by
    ext i j : 1
    change ((U _ _).val.val (2 * Real.pi)).re = ((U _ _).val.val (2 * 0)).re
    rw [mul_zero, (regular (U (finSumFinEquiv i) (finSumFinEquiv j)).val).2]
  let D : Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) ℝ := fromBlocks (-1) 0 0 1
  have hD : (s Real.pi).transpose = D * (s 0).transpose := by
    simp only [D, s, fromBlocks_transpose, transpose_zero, transpose_one, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.neg_mul]
    congr 1
    ext i l : 1
    fin_cases i; fin_cases l <;> norm_num [v]
  have hd : D.det = -1 := by simp [D, det_fromBlocks_zero₂₁]
  have hf : f Real.pi = -f 0 := by
    change ((s Real.pi).transpose * u Real.pi).det = -((s 0).transpose * u 0).det
    rw [he, hD, Matrix.mul_assoc, Matrix.det_mul, hd, neg_one_mul]
  rcases le_total (f 0) 0 with h | h
  · obtain ⟨x, -, hx⟩ := intermediate_value_Icc Real.pi_pos.le hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f 0) (f Real.pi) from ⟨h, by linarith⟩)
    exact hn x hx
  · obtain ⟨x, -, hx⟩ := intermediate_value_Icc' Real.pi_pos.le hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f Real.pi) (f 0) from ⟨by linarith, h⟩)
    exact hn x hx

end OMA.P_mo_506951

open OMA.P_mo_506951 in
theorem OMA.solution : type_of% @OMA.S_mo_506951.main := by
  obtain ⟨U,W,hu,hw⟩ := factors
  have ht : trivialRank1Idem.map (Subtype.val : RealCircleRing → LaurentC) = 1 :=
    Matrix.map_one _ rfl rfl
  refine ⟨parts, ?_, ⟨0,U,W, ?_, ?_⟩, nontrivial_class⟩
  · apply Matrix.ext
    intro i j
    apply Subtype.ext
    have h : mobiusIdem.map (Subtype.val : RealCircleRing → LaurentC) *
        mobiusIdem.map (Subtype.val : RealCircleRing → LaurentC) = mobiusIdem.map Subtype.val := by
      rw [← hu, Matrix.mul_assoc, ← Matrix.mul_assoc W, hw, Matrix.one_mul]
    have hm := Matrix.map_mul (L := mobiusIdem) (M := mobiusIdem) (f := realCircleSubring.subtype)
    exact congrArg (fun A : Matrix (Fin 2) (Fin 2) LaurentC => A i j) (hm.trans h)
  · rw [zero_blocks]
    exact hu
  · rw [zero_blocks, ht]
    exact hw
