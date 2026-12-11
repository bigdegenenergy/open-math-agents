import OMAStatements.S_arxiv_2412_04890

open OMA.S_arxiv_2412_04890

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_04890.main := by
  intro κ κ' τ v v' v'' hκ hv
  let T : Vec := ![1, 0, 0]
  let A : Vec := ![0, κ, 0]
  let B : Vec := ![-κ ^ 2, κ', κ * τ]
  let u := v • T
  let a := v ^ 2 • A + v' • T
  let b := v ^ 3 • B + (3 * v * v') • A + v'' • T
  change areaSq T A = κ ^ 2 ∧ volume T A B = κ ^ 2 * τ ∧
    volume u a b / areaSq u a = τ ∧
    Real.sqrt (∑ i, u i ^ 2) * (volume u a b / areaSq u a) = v * τ
  have ht : areaSq T A = κ ^ 2 := by
    simp [areaSq, T, A, Fin.sum_univ_three, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
  have htab : volume T A B = κ ^ 2 * τ := by
    simp [volume, T, A, B, Matrix.det_fin_three, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail] <;> ring
  have ha : areaSq u a = v ^ 6 * κ ^ 2 := by
    simp [areaSq, u, a, T, A, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> ring
  have hb : volume u a b = τ * (v ^ 6 * κ ^ 2) := by
    simp [volume, u, a, b, T, A, B, Matrix.det_fin_three, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> ring
  have hs : (∑ i, u i ^ 2) = v ^ 2 := by
    simp [u, T, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  have hden : v ^ 6 * κ ^ 2 ≠ 0 := by positivity
  have hratio : volume u a b / areaSq u a = τ := by
    rw [ha, hb]
    exact (div_eq_iff hden).2 rfl
  exact ⟨ht, htab, hratio, by rw [hratio, hs, Real.sqrt_sq hv.le]⟩
