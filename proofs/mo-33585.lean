import OMAStatements.S_mo_33585

open OMA.S_mo_33585

theorem OMA.solution : type_of% @OMA.S_mo_33585.main := by
  intro k _ O H _ _ T A
  refine ⟨⟨fun a b n => A.piece a b (n : ZMod 2), ?_, ?_, ?_, ?_⟩, fun _ _ _ => rfl⟩
  · intro a
    show T.id a ∈ A.piece a a ((0 : ℤ) : ZMod 2)
    rw [Int.cast_zero]
    exact A.unit_mem a
  · intro a b c i j y x hy hx
    show T.comp y x ∈ A.piece a c ((i + j : ℤ) : ZMod 2)
    rw [Int.cast_add]
    exact A.mul_mem hy hx
  · intro a b i x hx
    show T.d x ∈ A.piece a b ((i + 1 : ℤ) : ZMod 2)
    rw [Int.cast_add, Int.cast_one]
    exact A.d_mem hx
  · intro a b c i y x hy
    exact A.leib x hy
