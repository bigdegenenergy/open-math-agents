import OMAStatements.S_mo_398032

open OMA.S_mo_398032

namespace OMA.P_mo_398032

lemma gap (p : ℕ → Prop) (a b : ℕ) (hab : a ≤ b)
    (hd : ¬ (p a ↔ p b)) : ∃ t, a ≤ t ∧ t < b ∧ ¬ (p t ↔ p (t+1)) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact (hd Iff.rfl).elim
  | succ b ih =>
    by_cases heq : a = b+1
    · subst a
      exact (hd Iff.rfl).elim
    have hab' : a ≤ b := by omega
    by_cases h : p b ↔ p (b+1)
    · obtain ⟨t, ht, ht', hf⟩ := ih hab' (fun hh => hd (hh.trans h))
      exact ⟨t, ht, by omega, hf⟩
    · exact ⟨b, hab', by omega, h⟩

lemma no_middle (orders : ℕ → Equiv.Perm (Fin 16)) (T : ℕ)
    (h0 : orders 0 = 1)
    (i j : Fin 16) (hij : i < j)
    (hc : swapCount orders T i j ≤ 2)
    (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hcT : c ≤ T)
    (ha : reversed orders a i j) (hb : ¬ reversed orders b i j)
    (hc' : reversed orders c i j) : False := by
  classical
  have hz : ¬ reversed orders 0 i j := by
    simpa [reversed, h0] using (not_lt_of_ge (le_of_lt hij))
  obtain ⟨r, _, hr, hrf⟩ := gap (fun t => reversed orders t i j) 0 a (by omega)
    (fun h => hz (h.mpr ha))
  obtain ⟨s, hs, hs', hsf⟩ := gap (fun t => reversed orders t i j) a b hab
    (fun h => hb (h.mp ha))
  obtain ⟨u, hu, hu', huf⟩ := gap (fun t => reversed orders t i j) b c hbc
    (fun h => hb (h.mpr hc'))
  have hrs : r ≠ s := by omega
  have hru : r ≠ u := by omega
  have hsu : s ≠ u := by omega
  have hsub : ({r,s,u} : Finset ℕ) ⊆
      (Finset.range T).filter (fun t => flipped orders t i j) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hrf⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsf⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), huf⟩
  have hh := Finset.card_le_card hsub
  have hcard : ({r,s,u} : Finset ℕ).card = 3 := by
    simp [Finset.card_insert_of_notMem, hrs, hru, hsu]
  rw [hcard] at hh
  change ((Finset.range T).filter (fun t => flipped orders t i j)).card ≤ 2 at hc
  omega

end OMA.P_mo_398032

open OMA.P_mo_398032

theorem OMA.solution : type_of% @OMA.S_mo_398032.main := by
  letI : DecidableRel bitSubset := fun i j =>
    inferInstanceAs (Decidable (i.val ||| j.val = j.val))
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨T, orders, _, h0, _, _, hcount, hpos⟩
  have witness (i j : Fin 16) (h : ¬ bitSubset i j) :
      ∃ t ≤ T, reversed orders t i j := by
    have hn : ¬ ∀ t ≤ T, orders t i ≤ orders t j := fun h' => h ((hpos i j).mpr h')
    push_neg at hn
    exact hn
  obtain ⟨a, ha, hA⟩ := witness 1 14 (by decide)
  obtain ⟨b, hb, hB⟩ := witness 2 13 (by decide)
  obtain ⟨c, hc, hC⟩ := witness 4 11 (by decide)
  have force (t : ℕ) (ht : t ≤ T) (i j x y : Fin 16)
      (hh : reversed orders t i j) (hx : bitSubset i x) (hy : bitSubset y j) :
      reversed orders t x y := by
    exact lt_of_le_of_lt ((hpos y j).mp hy t ht)
      (lt_of_lt_of_le hh ((hpos i x).mp hx t ht))
  have h3a : reversed orders a 3 12 := force a ha 1 14 3 12 hA (by decide) (by decide)
  have h3b : reversed orders b 3 12 := force b hb 2 13 3 12 hB (by decide) (by decide)
  have h3c : ¬ reversed orders c 3 12 :=
    not_lt_of_ge (le_of_lt (force c hc 4 11 12 3 hC (by decide) (by decide)))
  have h5a : reversed orders a 5 10 := force a ha 1 14 5 10 hA (by decide) (by decide)
  have h5c : reversed orders c 5 10 := force c hc 4 11 5 10 hC (by decide) (by decide)
  have h5b : ¬ reversed orders b 5 10 :=
    not_lt_of_ge (le_of_lt (force b hb 2 13 10 5 hB (by decide) (by decide)))
  have h6b : reversed orders b 6 9 := force b hb 2 13 6 9 hB (by decide) (by decide)
  have h6c : reversed orders c 6 9 := force c hc 4 11 6 9 hC (by decide) (by decide)
  have h6a : ¬ reversed orders a 6 9 :=
    not_lt_of_ge (le_of_lt (force a ha 1 14 9 6 hA (by decide) (by decide)))
  have h3 := no_middle orders T h0 3 12 (by decide) (hcount 3 12 (by decide))
  have h5 := no_middle orders T h0 5 10 (by decide) (hcount 5 10 (by decide))
  have h6 := no_middle orders T h0 6 9 (by decide) (hcount 6 9 (by decide))
  have h1 : ¬ (a ≤ c ∧ c ≤ b) := fun ⟨h, h'⟩ => h3 a c b h h' hb h3a h3c h3b
  have h2 : ¬ (b ≤ c ∧ c ≤ a) := fun ⟨h, h'⟩ => h3 b c a h h' ha h3b h3c h3a
  have h3' : ¬ (a ≤ b ∧ b ≤ c) := fun ⟨h, h'⟩ => h5 a b c h h' hc h5a h5b h5c
  have h4' : ¬ (c ≤ b ∧ b ≤ a) := fun ⟨h, h'⟩ => h5 c b a h h' ha h5c h5b h5a
  have h5' : ¬ (b ≤ a ∧ a ≤ c) := fun ⟨h, h'⟩ => h6 b a c h h' hc h6b h6a h6c
  have h6' : ¬ (c ≤ a ∧ a ≤ b) := fun ⟨h, h'⟩ => h6 c a b h h' hb h6c h6a h6b
  omega
