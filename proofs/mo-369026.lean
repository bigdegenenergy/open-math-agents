import OMAStatements.S_mo_369026
import Mathlib.Data.Int.Interval

theorem OMA.solution : type_of% @OMA.S_mo_369026.main := by
  intro L _
  constructor
  · intro u
    constructor
    · let s : L ×ₗ ℤ := toLex ((ofLex u).1, (ofLex u).2 + 1)
      refine ⟨s, Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, ?_⟩), ?_⟩
      · change (ofLex u).2 < (ofLex u).2 + 1
        omega
      · intro w hw
        apply Prod.Lex.le_iff.mpr
        rcases Prod.Lex.lt_iff.mp hw with h | ⟨h, hn⟩
        · exact Or.inl h
        · refine Or.inr ⟨h, ?_⟩
          change (ofLex u).2 + 1 ≤ (ofLex w).2
          omega
    · let p : L ×ₗ ℤ := toLex ((ofLex u).1, (ofLex u).2 - 1)
      refine ⟨p, Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, ?_⟩), ?_⟩
      · change (ofLex u).2 - 1 < (ofLex u).2
        omega
      · intro w hw
        apply Prod.Lex.le_iff.mpr
        rcases Prod.Lex.lt_iff.mp hw with h | ⟨h, hn⟩
        · exact Or.inl h
        · refine Or.inr ⟨h, ?_⟩
          change (ofLex w).2 ≤ (ofLex u).2 - 1
          omega
  · have interval (u v : L ×ₗ ℤ) (huv : u ≤ v) :
        (Set.Icc u v).Finite ↔ (ofLex u).1 = (ofLex v).1 := by
      constructor
      · intro hfin
        by_contra hne
        have hlt : (ofLex u).1 < (ofLex v).1 :=
          lt_of_le_of_ne (Prod.Lex.le_iff'.mp huv).1 hne
        let f (n : ℕ) : L ×ₗ ℤ := toLex ((ofLex u).1, (ofLex u).2 + (n : ℤ))
        have hf : Function.Injective f := by
          intro m n hmn
          have he := congrArg (fun x : L ×ₗ ℤ => (ofLex x).2) hmn
          change (ofLex u).2 + (m : ℤ) = (ofLex u).2 + (n : ℤ) at he
          omega
        refine (Set.infinite_range_of_injective hf) (hfin.subset ?_)
        rintro _ ⟨n, rfl⟩
        refine ⟨Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, ?_⟩), Prod.Lex.le_iff.mpr (Or.inl hlt)⟩
        change (ofLex u).2 ≤ (ofLex u).2 + (n : ℤ)
        omega
      · intro he
        refine ((Set.finite_Icc (ofLex u).2 (ofLex v).2).image
          (fun z => toLex ((ofLex u).1, z))).subset ?_
        intro w hw
        obtain ⟨huw, huz⟩ := Prod.Lex.le_iff'.mp hw.1
        obtain ⟨hwv, hzv⟩ := Prod.Lex.le_iff'.mp hw.2
        have hfirst : (ofLex u).1 = (ofLex w).1 := le_antisymm huw (he ▸ hwv)
        refine ⟨(ofLex w).2, ⟨huz hfirst, hzv (hfirst.symm.trans he)⟩, ?_⟩
        change ((ofLex u).1, (ofLex w).2) = ofLex w
        exact Prod.ext hfirst rfl
    intro u v
    rcases le_total u v with huv | hvu
    · simpa only [min_eq_left huv, max_eq_right huv] using interval u v huv
    · simpa only [min_eq_right hvu, max_eq_left hvu, eq_comm] using interval v u hvu
