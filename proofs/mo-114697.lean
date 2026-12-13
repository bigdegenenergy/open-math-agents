import OMAStatements.S_mo_114697
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open OMA.S_mo_114697

theorem OMA.solution : type_of% @OMA.S_mo_114697.main := by
  intro V _ _ k m u H v b b' C A hH hb hA
  let T : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
    Matrix.fromBlocks 1 0 C A
  let f := Fintype.linearCombination ℝ (Sum.elim v b)
  let e := Pi.basisFun ℝ (Fin k ⊕ Fin m)
  have he (i : Fin k ⊕ Fin m) : f (e i) = Sum.elim v b i := by
    simp [e, f]
  have hT (i : Fin k ⊕ Fin m) : f (T i) = Sum.elim v b' i := by
    cases i with
    | inl i =>
      simp only [f, Fintype.linearCombination_apply, Fintype.sum_sum_type, T,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, add_zero,
        Matrix.one_apply, ite_smul, one_smul]
      simp
    | inr i =>
      simpa only [f, Fintype.linearCombination_apply, Fintype.sum_sum_type, T,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr]
        using (hb i).symm
  have hdetT : T.det = A.det := by
    simp [T, Matrix.det_fromBlocks_zero₁₂]
  have hu : u (Sum.elim v b') = u (Sum.elim v b) * A.det := by
    have h := congrArg (fun g : AlternatingMap ℝ ((Fin k ⊕ Fin m) → ℝ) ℝ
        (Fin k ⊕ Fin m) => g T) ((u.compLinearMap f).eq_smul_basis_det e)
    change u (fun i => f (T i)) = u (fun i => f (e i)) * e.det T at h
    have hdet : e.det T = T.det := Pi.basisFun_det_apply T
    simpa only [he, hT, hdet, hdetT] using h
  have hright (x : V) (j : Fin m) :
      H x (b' j) = ∑ t, A j t * H x (b t) := by
    rw [hb j, map_add, map_sum, map_sum]
    simp [map_smul, smul_eq_mul, fun r => (hH r x).2]
  have hleft (i : Fin m) (x : V) :
      H (b' i) x = ∑ s, A i s * H (b s) x := by
    rw [hb i, map_add, map_sum, map_sum]
    simp [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_smul,
      smul_eq_mul, fun r => (hH r x).1]
  let G : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => H (b i) (b j)
  have hG : (Matrix.of fun i j => H (b' i) (b' j)) = A * (G * A.transpose) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, hleft, hright, Matrix.mul_apply, Matrix.transpose_apply, G]
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    exact mul_comm _ _
  have hs : Real.sqrt |(A * (G * A.transpose)).det| = |A.det| * Real.sqrt |G.det| := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    rw [show A.det * (G.det * A.det) = (A.det * A.det) * G.det by ac_rfl]
    simp only [abs_mul]
    rw [Real.sqrt_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
      Real.sqrt_mul_self (abs_nonneg _)]
  change |u (Sum.elim v b')| / Real.sqrt |(Matrix.of fun i j => H (b' i) (b' j)).det| =
    |u (Sum.elim v b)| / Real.sqrt |G.det|
  rw [hu, hG, hs, abs_mul, mul_comm |u (Sum.elim v b)|]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr hA)
