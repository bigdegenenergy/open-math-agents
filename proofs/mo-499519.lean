import OMAStatements.S_mo_499519

open OMA.S_mo_499519
open CategoryTheory CategoryTheory.Limits
open WalkingParallelPair WalkingParallelPairHom

theorem OMA.solution : type_of% @OMA.S_mo_499519.main := by
  intro C D _ _ X Y e i p hi hp F
  have hsplit : F.map i ≫ F.map p = 𝟙 (F.obj Y) := by
    rw [← F.map_comp, hi, F.map_id]
  have he : F.map p ≫ F.map i = F.map e := by
    rw [← F.map_comp, hp]
  constructor
  · refine ⟨{ lift := fun s => s.π.app zero ≫ F.map p, fac := ?_, uniq := ?_ }⟩
    · intro s j
      have hl := s.w left
      change s.π.app zero ≫ F.map e = s.π.app one at hl
      have hr := s.w right
      change s.π.app zero ≫ F.map (𝟙 X) = s.π.app one at hr
      have hr' : s.π.app zero = s.π.app one := by
        calc
          s.π.app zero = s.π.app zero ≫ 𝟙 (F.obj X) :=
            (Category.comp_id (s.π.app zero)).symm
          _ = s.π.app zero ≫ F.map (𝟙 X) :=
            congrArg (fun f : F.obj X ⟶ F.obj X => s.π.app zero ≫ f) (F.map_id X).symm
          _ = s.π.app one := hr
      have h : (s.π.app zero ≫ F.map p) ≫ F.map i = s.π.app zero := by
        rw [Category.assoc, he, hl, ← hr']
      cases j
      · exact h
      · change (s.π.app zero ≫ F.map p) ≫ F.map (i ≫ e) = s.π.app one
        rw [F.map_comp, ← Category.assoc, h, hl]
    · intro s m hm
      have h := hm zero
      change m ≫ F.map i = s.π.app zero at h
      change m = s.π.app zero ≫ F.map p
      calc
        m = (m ≫ F.map i) ≫ F.map p := by
          simp only [Category.assoc, hsplit]
          exact (Category.comp_id m).symm
        _ = s.π.app zero ≫ F.map p := congrArg (fun f => f ≫ F.map p) h
  · refine ⟨{ desc := fun s => F.map i ≫ s.ι.app one, fac := ?_, uniq := ?_ }⟩
    · intro s j
      have hl := s.w left
      change F.map e ≫ s.ι.app one = s.ι.app zero at hl
      have hr := s.w right
      change F.map (𝟙 X) ≫ s.ι.app one = s.ι.app zero at hr
      rw [F.map_id, Category.id_comp] at hr
      have h : F.map p ≫ (F.map i ≫ s.ι.app one) = s.ι.app one := by
        rw [← Category.assoc, he, hl, ← hr]
      cases j
      · change F.map (e ≫ p) ≫ (F.map i ≫ s.ι.app one) = s.ι.app zero
        rw [F.map_comp, Category.assoc, h, hl]
      · exact h
    · intro s m hm
      have h := hm one
      change F.map p ≫ m = s.ι.app one at h
      change m = F.map i ≫ s.ι.app one
      calc
        m = F.map i ≫ (F.map p ≫ m) := by
          simp only [← Category.assoc, hsplit, Category.id_comp]
        _ = F.map i ≫ s.ι.app one := congrArg (fun f => F.map i ≫ f) h
