import OMAStatements.S_mo_464544

open OMA.S_mo_464544

theorem OMA.solution : type_of% @OMA.S_mo_464544.main := by
  classical
  constructor
  · intro U mem hc hs a φ hf
    obtain ⟨b, hb⟩ := hc a φ (fun x hx => (hf x hx).exists)
    obtain ⟨c, hc'⟩ := hs b (fun y => ∃ x, mem x a ∧ φ x y)
    refine ⟨c, fun y => ⟨fun hy => ((hc' y).mp hy).2, ?_⟩⟩
    rintro ⟨x, hx, hxy⟩
    obtain ⟨z, hzb, hxz⟩ := hb x hx
    obtain ⟨w, _, hw⟩ := hf x hx
    have heq : y = z := (hw y hxy).trans (hw z hxz).symm
    exact (hc' y).mpr ⟨heq.symm ▸ hzb, ⟨x, hx, hxy⟩⟩
  · constructor
    · intro U mem hr he a P
      by_cases h : ∃ x, mem x a ∧ P x
      · obtain ⟨w, hwa, hwP⟩ := h
        let f : U → U := fun x => if P x then x else w
        obtain ⟨b, hb⟩ := hr a (fun x y => y = f x)
          (fun x _ => ⟨f x, rfl, fun _ hy => hy⟩)
        refine ⟨b, fun y => (hb y).trans ?_⟩
        constructor
        · rintro ⟨x, hx, rfl⟩
          by_cases hPx : P x
          · simpa [f, hPx] using And.intro hx hPx
          · simpa [f, hPx] using And.intro hwa hwP
        · rintro ⟨hy, hPy⟩
          exact ⟨y, hy, by simp [f, hPy]⟩
      · obtain ⟨e, he'⟩ := he
        exact ⟨e, fun x => ⟨fun hx => (he' x hx).elim, fun hx => (h ⟨x, hx⟩).elim⟩⟩
    · let mem : Bool → Bool → Prop := fun _ b => b = true
      have he : HasEmpty mem := ⟨false, fun _ h => Bool.noConfusion h⟩
      have hs : ¬ Separation mem := by
        intro hs
        obtain ⟨b, hb⟩ := hs true (fun x => x = true)
        have ht : mem true b := (hb true).mpr ⟨rfl, rfl⟩
        have hf : mem false b := ht
        exact Bool.noConfusion ((hb false).mp hf).2
      refine ⟨Bool, mem, he, ?_, hs, ?_⟩
      · intro a φ h
        refine ⟨true, fun x hx => ?_⟩
        obtain ⟨y, hy⟩ := h x hx
        exact ⟨y, rfl, hy⟩
      · intro hr
        obtain ⟨b, hb⟩ := hr true (fun _ y => y = true)
          (fun _ _ => ⟨true, rfl, fun _ hy => hy⟩)
        have ht : mem true b := (hb true).mpr ⟨true, rfl, rfl⟩
        have hf : mem false b := ht
        obtain ⟨_, _, hfalse⟩ := (hb false).mp hf
        exact Bool.noConfusion hfalse
