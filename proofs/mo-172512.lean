import OMAStatements.S_mo_172512

open OMA.S_mo_172512

namespace OMA.P_mo_172512

lemma strict_example {R : Type*} [CommRing R] (x y : R)
    (hx : x * x = 0) (hy : y * y = 0) (hxy : x * y ≠ 0) :
    ∃ A : Matrix (Fin 2) (Fin 2) R, cokerAnn A < bigAnn A := by
  let A : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of fun i j => if i = 0 then 0 else if j = 0 then x else y
  refine ⟨A, ?_⟩
  have hc : cokerAnn A = ⊥ := by
    apply le_antisymm _ bot_le
    intro r hr
    have h := Module.mem_annihilator.mp hr
      (Submodule.Quotient.mk (fun _ : Fin 2 => (1 : R)) :
        (Fin 2 → R) ⧸ LinearMap.range A.mulVecLin)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨v, hv⟩ := h
    have hz := congrFun hv (0 : Fin 2)
    simpa [A, Matrix.mulVecLin_apply, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two] using hz.symm
  have hb : x * y ∈ bigAnn A := by
    apply Module.mem_annihilator.mpr
    intro q
    obtain ⟨B, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    apply Submodule.subset_span
    let Y : Matrix (Fin 2) (Fin 2) R :=
      Matrix.of fun i j => if j = 0 then 0 else y * B i 0 + x * B i 1
    refine ⟨0, Y, ?_⟩
    ext i j
    fin_cases j
    · simp [A, Y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, add_mul]
      rw [show x * B i 1 * x = x * x * B i 1 by ring, hx]
      ring
    · simp [A, Y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, add_mul]
      rw [show y * B i 0 * y = y * y * B i 0 by ring, hy]
      ring
  rw [hc]
  apply lt_of_le_of_ne bot_le
  intro h
  rw [← h] at hb
  exact hxy (by simpa using hb)

end OMA.P_mo_172512

theorem OMA.solution : type_of% @OMA.S_mo_172512.main := by
  intro K _
  constructor
  · constructor
    intro a b h
    simp only [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    apply IsLocalRing.isUnit_or_isUnit_of_add_one
    simpa using congrArg (fun z : DualNumber (DualNumber K) => z.fst.fst) h
  · let x : DualNumber (DualNumber K) := TrivSqZeroExt.inl DualNumber.eps
    let y : DualNumber (DualNumber K) := DualNumber.eps
    apply OMA.P_mo_172512.strict_example x y
    · simp [x, TrivSqZeroExt.inl_mul_inl]
    · simp [y]
    · intro h
      have hh := congrArg (fun z : DualNumber (DualNumber K) => z.snd.snd) h
      simpa [x, y] using hh
