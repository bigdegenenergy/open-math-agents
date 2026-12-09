import OMAStatements.S_mo_253421

open OMA.S_mo_253421
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_253421.main := by
  intro R _ h A B
  letI : Fact (Even (Fintype.card (Fin 2))) := ⟨by simp⟩
  let g : SpecialLinearGroup (Fin 2) R := -1
  have hg : g ≠ 1 := by
    intro he
    have he' := congrArg (fun x : SpecialLinearGroup (Fin 2) R =>
      (x : Matrix (Fin 2) (Fin 2) R) 0 0) he
    have hn : -(1 : R) = 1 := by
      simpa [g, SpecialLinearGroup.coe_one] using he'
    apply h
    linear_combination -hn
  have hc (X : SpecialLinearGroup (Fin 2) R) : g * X * g⁻¹ = X := by
    have hh : g * X = X * g := by simp [g]
    rw [hh, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨⟨g, hg, hc A, hc B⟩, ⟨SpecialLinearGroup.toGL g, ?_, ?_, ?_⟩⟩
  · intro he
    apply hg
    apply SpecialLinearGroup.toGL_injective
    simpa using he
  · rw [← map_inv]
    exact congrArg (fun x : SpecialLinearGroup (Fin 2) R =>
      (x : Matrix (Fin 2) (Fin 2) R)) (hc A)
  · rw [← map_inv]
    exact congrArg (fun x : SpecialLinearGroup (Fin 2) R =>
      (x : Matrix (Fin 2) (Fin 2) R)) (hc B)
