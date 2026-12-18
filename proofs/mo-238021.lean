import OMAStatements.S_mo_238021

open Matrix OMA.S_mo_238021
open scoped ComplexConjugate

namespace OMA.P_mo_238021

lemma det_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (h : Aᴴ * A = 1) :
    star A.det * A.det = 1 := by
  simpa only [det_mul, det_conjTranspose, det_one] using congrArg Matrix.det h

lemma det_conjugate {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    (A.map (starRingEnd ℂ)).det = star A.det :=
  ((starRingEnd ℂ).map_det A).symm

lemma det_doubledTransition {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (h : Gᴴ * G = 1) : (doubledTransition G).det = 1 := by
  rw [doubledTransition, det_fromBlocks_zero₂₁, det_conjugate, mul_comm]
  exact det_unitary G h

lemma frame_phase {n : ℕ} (A : Matrix (DoubleIndex n) (DoubleIndex n) ℂ)
    (h : IsDiagonalFrame A) :
    A.det ^ 2 = (Equiv.Perm.sign (Equiv.sumComm (Fin n) (Fin n)) : ℂ) := by
  let swap : Equiv.Perm (DoubleIndex n) := Equiv.sumComm (Fin n) (Fin n)
  have hswap : A = (A.map (starRingEnd ℂ)).submatrix swap id := by
    ext i j
    cases i with
    | inl i =>
      change A (Sum.inl i) j = conj (A (Sum.inr i) j)
      rw [h.2 i j, starRingEnd_apply, starRingEnd_apply, star_star]
    | inr i =>
      exact h.2 i j
  have hdet : A.det = (Equiv.Perm.sign swap : ℂ) * star A.det := by
    calc
      A.det = ((A.map (starRingEnd ℂ)).submatrix swap id).det :=
        congrArg Matrix.det hswap
      _ = (Equiv.Perm.sign swap : ℂ) * star A.det := by
        rw [det_permute, det_conjugate]
  calc
    A.det ^ 2 = ((Equiv.Perm.sign swap : ℂ) * star A.det) * A.det := by
      rw [pow_two, ← hdet]
    _ = (Equiv.Perm.sign swap : ℂ) := by
      rw [mul_assoc, det_unitary A h.1, mul_one]

lemma frame_exists (n : ℕ) :
    ∃ A : Matrix (DoubleIndex n) (DoubleIndex n) ℂ, IsDiagonalFrame A := by
  let a : ℂ := ⟨1 / 2, 1 / 2⟩
  let b : ℂ := star a
  let Id : Matrix (Fin n) (Fin n) ℂ := 1
  have hba : star b = a := star_star a
  have hdiag : b * a + a * b = 1 := by
    apply Complex.ext <;>
      norm_num [a, b, Complex.star_def, Complex.mul_re, Complex.mul_im]
  have hoff : b * b + a * a = 0 := by
    apply Complex.ext <;>
      norm_num [a, b, Complex.star_def, Complex.mul_re, Complex.mul_im]
  have hdiag' : a * b + b * a = 1 := by rw [add_comm, hdiag]
  have hoff' : a * a + b * b = 0 := by rw [add_comm, hoff]
  refine ⟨fromBlocks (a • Id) (b • Id) (b • Id) (a • Id), ?_, ?_⟩
  · change (fromBlocks (a • Id) (b • Id) (b • Id) (a • Id))ᴴ *
        fromBlocks (a • Id) (b • Id) (b • Id) (a • Id) = 1
    rw [fromBlocks_conjTranspose]
    simp only [conjTranspose_smul, show star a = b from rfl, hba,
      show Idᴴ = Id from conjTranspose_one, fromBlocks_multiply, smul_mul_smul_comm,
      show Id * Id = Id from Matrix.one_mul _, ← add_smul, hdiag, hdiag', hoff, hoff',
      one_smul, zero_smul, Id, fromBlocks_one]
  · intro i j
    cases j <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Id, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
        mul_zero, mul_one, apply_ite conj, map_zero, ← Complex.star_def,
        show star a = b from rfl, hba]

lemma det_mem_circle {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (h : Aᴴ * A = 1) :
    A.det ∈ Metric.sphere (0 : ℂ) 1 := by
  have hsq : (Complex.normSq A.det : ℂ) = 1 := by
    rw [Complex.normSq_eq_conj_mul_self]
    exact det_unitary A h
  have hn : Complex.normSq A.det = 1 := by
    simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re hsq
  rw [Complex.normSq_eq_norm_sq] at hn
  exact mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg A.det])

end OMA.P_mo_238021

theorem OMA.solution : type_of% @OMA.S_mo_238021.main := by
  intro n M _ E
  obtain ⟨A₀, h₀⟩ := OMA.P_mo_238021.frame_exists n
  refine ⟨⟨A₀, h₀⟩, ?_, ?_⟩
  · intro i j x hx
    exact OMA.P_mo_238021.det_doubledTransition _ (E.unitary_transition i j x hx)
  · let phase : Circle := ⟨A₀.det, OMA.P_mo_238021.det_mem_circle A₀ h₀.1⟩
    obtain ⟨t, ht⟩ := Circle.exp_surjective (phase ^ 2)
    refine ⟨ContinuousMap.const M t, ?_⟩
    intro i x hx A hA
    change (Circle.exp t : ℂ) = A.det ^ 2
    calc
      (Circle.exp t : ℂ) = A₀.det ^ 2 := by
        rw [ht]
        simp only [pow_two, Circle.coe_mul]
        rfl
      _ = A.det ^ 2 :=
        (OMA.P_mo_238021.frame_phase A₀ h₀).trans (OMA.P_mo_238021.frame_phase A hA).symm
