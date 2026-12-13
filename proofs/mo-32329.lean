import OMAStatements.S_mo_32329

open OMA.S_mo_32329

theorem OMA.solution : type_of% @OMA.S_mo_32329.main := by
  intro S
  dsimp only
  let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  have cover : Finset.univ.image (fun i => e i) = S :=
    S.image_orderEmbOfFin_univ rfl
  rw [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro hEven
    let part (r : ℕ) : Finset ℕ :=
      (Finset.univ.filter fun i : Fin S.card => i.val % 2 = r).image fun i => e i
    have memPart (r : ℕ) (i : Fin S.card) : e i ∈ part r ↔ i.val % 2 = r := by
      simp only [part, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, he⟩
        have hij : j = i := e.injective he
        simpa only [hij] using hj
      · intro hi
        exact ⟨i, hi, rfl⟩
    refine ⟨part 0, part 1, Finset.disjoint_left.mpr ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx hy
      change x ∈ (Finset.univ.filter fun i : Fin S.card => i.val % 2 = 0).image
        (fun i => e i) at hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have h₀ := (memPart 0 i).mp hx
      have h₁ := (memPart 1 i).mp hy
      omega
    · ext x
      rw [Finset.mem_union]
      constructor
      · rintro (hx | hx) <;>
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx <;>
          exact S.orderEmbOfFin_mem rfl i
      · intro hx
        rw [← cover] at hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        rw [memPart, memPart]
        omega
    · intro h
      exact (memPart 0 ⟨0, h⟩).mpr rfl
    · intro h
      apply (memPart 1 ⟨S.card - 1, _⟩).mpr
      change (S.card - 1) % 2 = 1
      omega
    · intro i h
      rw [memPart, memPart]
      change i % 2 = 0 ↔ (i + 1) % 2 = 1
      omega
  · rintro ⟨S₁, S₂, hd, hu, first, last, alt⟩
    have mem₂ (i : Fin S.card) : e i ∈ S₂ ↔ e i ∉ S₁ := by
      have hi : e i ∈ S₁ ∪ S₂ := by
        rw [hu]
        exact S.orderEmbOfFin_mem rfl i
      constructor
      · exact fun h₂ h₁ => Finset.disjoint_left.mp hd h₁ h₂
      · intro h₁
        exact (Finset.mem_union.mp hi).resolve_left h₁
    have mem₁ (i : ℕ) (hi : i < S.card) :
        e ⟨i, hi⟩ ∈ S₁ ↔ i % 2 = 0 := by
      induction i with
      | zero =>
          exact iff_of_true (first hi) rfl
      | succ i ih =>
          have h := (alt i hi).trans (mem₂ ⟨i + 1, hi⟩)
          rw [ih (Nat.lt_of_succ_lt hi)] at h
          change i % 2 = 0 ↔ e ⟨i + 1, hi⟩ ∉ S₁ at h
          change e ⟨i + 1, hi⟩ ∈ S₁ ↔ (i + 1) % 2 = 0
          by_cases hm : e ⟨i + 1, hi⟩ ∈ S₁
          · have hp : i % 2 ≠ 0 := fun hp => h.mp hp hm
            exact iff_of_true hm (by omega)
          · have hp := h.mpr hm
            exact iff_of_false hm (by omega)
    by_cases h : 0 < S.card
    · have hi := Nat.sub_lt h Nat.one_pos
      have hn := (mem₂ ⟨S.card - 1, hi⟩).mp (last h)
      have hp : (S.card - 1) % 2 ≠ 0 :=
        fun hp => hn ((mem₁ (S.card - 1) hi).mpr hp)
      omega
    · omega
