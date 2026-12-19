import OMAStatements.S_mo_355916

open OMA.S_mo_355916

theorem OMA.solution : type_of% @OMA.S_mo_355916.main := by
  intro A B D _ _ _ π l hl hd
  have shift (a : A) (e : D) : π (a +ᵥ e) = π e + polar π l a := by
    have h := hd a e l
    rw [hl, sub_zero] at h
    exact sub_eq_iff_eq_add.mp h
  have addPolar (a b : A) : polar π l (a + b) = polar π l a + polar π l b := by
    unfold polar
    rw [add_vadd, shift]
    exact add_comm _ _
  have zeroPolar : polar π l (0 : A) = 0 := by
    simpa [polar] using hl
  have shiftBack (a : A) (e : D) : π (back e a) = 0 ↔ π e = polar π l a := by
    have h := shift a (back e a)
    have hc : a +ᵥ back e a = e := by
      simp [back, ← add_vadd]
    rw [hc] at h
    rw [h]
    simp
  have proj (p : LinearSystem π × A) : π (OMA.S_mo_355916.translate π p) = polar π l p.2 := by
    rw [OMA.S_mo_355916.translate, shift, p.1.property, zero_add]
  have cancelLeft (a : A) (e : D) : back (a +ᵥ e) a = e := by
    simp [back, ← add_vadd]
  have composeBack (e : D) (a k : A) : (a + k) +ᵥ back e k = a +ᵥ e := by
    rw [back, ← add_vadd, add_neg_cancel_right]
  have act (p : LinearSystem π × A) (k : A) (hk : polar π l k = 0) :
      ∃ q : LinearSystem π × A, q.1.val = back p.1.val k ∧ q.2 = p.2 + k ∧
        OMA.S_mo_355916.translate π q = OMA.S_mo_355916.translate π p ∧ (q = p ↔ k = 0) := by
    let q : LinearSystem π × A :=
      (⟨back p.1.val k, (shiftBack k _).2 (p.1.property.trans hk.symm)⟩, p.2 + k)
    refine ⟨q, rfl, rfl, composeBack _ _ _, ?_⟩
    constructor
    · intro h
      have h₂ : p.2 + k = p.2 := congrArg Prod.snd h
      exact add_left_cancel (h₂.trans (add_zero _).symm)
    · rintro rfl
      exact Prod.ext (Subtype.ext (by simp [q, back])) (add_zero _)
  have relation (p q : LinearSystem π × A) : OMA.S_mo_355916.translate π p = OMA.S_mo_355916.translate π q ↔
      ∃! k : A, polar π l k = 0 ∧ q.1.val = back p.1.val k ∧ q.2 = p.2 + k := by
    constructor
    · intro h
      let k := q.2 - p.2
      have hs : q.2 = p.2 + k := by dsimp [k]; abel
      have hp := congrArg π h
      rw [proj, proj, hs, addPolar] at hp
      have hk : polar π l k = 0 :=
        add_left_cancel (hp.symm.trans (add_zero _).symm)
      have he : q.1.val = back p.1.val k := by
        have ht : q.2 +ᵥ q.1.val = q.2 +ᵥ back p.1.val k := by
          change OMA.S_mo_355916.translate π q = _
          rw [hs, composeBack]
          exact h.symm
        simpa only [cancelLeft] using congrArg (fun e => back e q.2) ht
      exact ⟨k, ⟨hk, he, hs⟩, fun j hj => add_left_cancel (hj.2.2.symm.trans hs)⟩
    · rintro ⟨k, ⟨_, he, hs⟩, _⟩
      simpa only [OMA.S_mo_355916.translate, he, hs] using (composeBack p.1.val p.2 k).symm
  refine ⟨addPolar, ?_, relation, act, ?_, ?_⟩
  · let F : (LinearSystem π × A) ≃ {q : D × A // π q.1 = polar π l q.2} :=
      { toFun := fun p => ⟨(OMA.S_mo_355916.translate π p, p.2), proj p⟩
        invFun := fun q => (⟨back q.val.1 q.val.2, (shiftBack _ _).2 q.property⟩, q.val.2)
        left_inv := fun p => Prod.ext (Subtype.ext (cancelLeft _ _)) rfl
        right_inv := fun q => Subtype.ext (Prod.ext (by simp [OMA.S_mo_355916.translate, back, ← add_vadd]) rfl) }
    exact ⟨F, fun _ => rfl, fun _ => rfl⟩
  · constructor
    · rintro ⟨hi, hs⟩
      constructor
      · intro a b hab
        let k := b - a
        have he : b = a + k := by dsimp [k]; abel
        rw [he, addPolar] at hab
        have hk : polar π l k = 0 :=
          add_left_cancel (hab.symm.trans (add_zero _).symm)
        let p : LinearSystem π × A := (⟨l, hl⟩, a)
        obtain ⟨q, _, _, ht, hq⟩ := act p k hk
        rw [he, (hq.mp (hi ht)), add_zero]
      · rintro _ ⟨e, rfl⟩
        obtain ⟨p, rfl⟩ := hs e
        exact ⟨p.2, (proj p).symm⟩
    · rintro ⟨hi, hs⟩
      constructor
      · intro p q h
        obtain ⟨k, ⟨hk, he, ha⟩, _⟩ := (relation p q).mp h
        have hz : k = 0 := hi (hk.trans zeroPolar.symm)
        subst k
        exact (Prod.ext (Subtype.ext (by simpa [back] using he)) (by simpa using ha)).symm
      · intro e
        obtain ⟨a, ha⟩ := hs (Set.mem_range_self e)
        refine ⟨(⟨back e a, (shiftBack a e).2 ha.symm⟩, a), ?_⟩
        simp [OMA.S_mo_355916.translate, back, ← add_vadd]
  · intro A' B' D' _ _ _ π' u v r hr hp
    refine ⟨?_, ?_, ?_⟩
    · intro a
      rw [polar, ← hr, hp, polar]
    · intro p
      refine ⟨(⟨r p.1.val, ?_⟩, u p.2), rfl, rfl, ?_⟩
      · rw [hp, p.1.property, map_zero]
      · exact (hr p.2 p.1.val).symm
    · intro e a
      rw [back, back, hr, map_neg]
