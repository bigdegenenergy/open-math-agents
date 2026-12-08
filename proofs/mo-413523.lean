import OMAStatements.S_mo_413523

open OMA.S_mo_413523

theorem OMA.solution : type_of% @OMA.S_mo_413523.main := by
  intro n i j hij
  classical
  have hij' : i.val ≤ j.val := hij
  let e : Fin (j.val - i.val - 1) → Fin (n + 1) :=
    fun a => ⟨i.val + 1 + a.val, by have := a.isLt; have := j.isLt; omega⟩
  have he (a : Fin (j.val - i.val - 1)) : i < e a ∧ e a < j := by
    have := a.isLt
    change i.val < i.val + 1 + a.val ∧ i.val + 1 + a.val < j.val
    omega
  have einj : Function.Injective e := by
    intro a b h
    apply Fin.ext
    have h' := congrArg Fin.val h
    change i.val + 1 + a.val = i.val + 1 + b.val at h'
    omega
  have esurj (k : Fin (n + 1)) (hi : i < k) (hj : k < j) : ∃ a, e a = k := by
    change i.val < k.val at hi
    change k.val < j.val at hj
    let a : Fin (j.val - i.val - 1) := ⟨k.val - i.val - 1, by omega⟩
    refine ⟨a, Fin.ext ?_⟩
    change i.val + 1 + (k.val - i.val - 1) = k.val
    omega
  let F : P n i j → (Fin (j.val - i.val - 1) → Bool) :=
    fun A a => decide (e a ∈ A.val)
  let S (f : Fin (j.val - i.val - 1) → Bool) : Finset (Fin (n + 1)) :=
    insert i (insert j ((Finset.univ.filter fun a => f a = true).image e))
  have memS (f : Fin (j.val - i.val - 1) → Bool) (k : Fin (n + 1)) :
      k ∈ S f ↔ k = i ∨ k = j ∨ ∃ a, f a = true ∧ e a = k := by
    simp [S]
  let G (f : Fin (j.val - i.val - 1) → Bool) : P n i j :=
    ⟨S f, by
      refine ⟨(memS f i).mpr (Or.inl rfl), (memS f j).mpr (Or.inr (Or.inl rfl)), ?_⟩
      intro k hk
      rcases (memS f k).mp hk with rfl | rfl | ⟨a, _, rfl⟩
      · exact ⟨le_rfl, hij⟩
      · exact ⟨hij, le_rfl⟩
      · exact ⟨(he a).1.le, (he a).2.le⟩⟩
  refine ⟨{ toFun := F, invFun := G, left_inv := ?_, right_inv := ?_, map_rel_iff' := ?_ }⟩
  · intro A
    apply Subtype.ext
    apply Finset.ext
    intro k
    change k ∈ S (F A) ↔ k ∈ A.val
    rw [memS]
    constructor
    · rintro (rfl | rfl | ⟨a, ha, rfl⟩)
      · exact A.property.1
      · exact A.property.2.1
      · exact of_decide_eq_true ha
    · intro hk
      by_cases hki : k = i
      · exact Or.inl hki
      by_cases hkj : k = j
      · exact Or.inr (Or.inl hkj)
      have h := A.property.2.2 k hk
      obtain ⟨a, ha⟩ := esurj k (lt_of_le_of_ne h.1 (Ne.symm hki))
        (lt_of_le_of_ne h.2 hkj)
      exact Or.inr (Or.inr ⟨a, decide_eq_true (ha ▸ hk), ha⟩)
  · intro f
    funext a
    change decide (e a ∈ S f) = f a
    have hm : e a ∈ S f ↔ f a = true := by
      rw [memS]
      constructor
      · rintro (h | h | ⟨b, hb, h⟩)
        · exact False.elim ((ne_of_gt (he a).1) h)
        · exact False.elim ((ne_of_lt (he a).2) h)
        · rwa [einj h] at hb
      · intro h
        exact Or.inr (Or.inr ⟨a, h, rfl⟩)
    cases h : f a <;> simp [hm, h]
  · intro A B
    change (∀ a, F A a ≤ F B a) ↔ A.val ⊆ B.val
    simp only [F, Bool.le_iff_imp, decide_eq_true_eq]
    constructor
    · intro h k hk
      by_cases hki : k = i
      · exact hki ▸ B.property.1
      by_cases hkj : k = j
      · exact hkj ▸ B.property.2.1
      have bounds := A.property.2.2 k hk
      obtain ⟨a, rfl⟩ := esurj k (lt_of_le_of_ne bounds.1 (Ne.symm hki))
        (lt_of_le_of_ne bounds.2 hkj)
      exact h a hk
    · intro h a ha
      exact h ha
