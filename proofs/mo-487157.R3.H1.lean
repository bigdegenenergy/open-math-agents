import OMAReductions.R_mo_487157_R3

-- Credit: @bigdegenenergy

open OMA.S_mo_487157 (Cell SideConnected Congruent Straight)

private lemma first_step {s : Finset Cell} (hs : SideConnected s)
    {a b : Cell} (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) :
    ∃ c ∈ s, |a.1 - c.1| + |a.2 - c.2| = 1 := by
  rcases (hs.2 a ha b hb).cases_head with e | ⟨c, ⟨_, hc, h⟩, _⟩
  · exact (hne e).elim
  · exact ⟨c, hc, h⟩

private lemma step_info {a b : Cell} (h : |a.1 - b.1| + |a.2 - b.2| = 1) :
    -1 ≤ a.1 - b.1 ∧ a.1 - b.1 ≤ 1 ∧
    -1 ≤ a.2 - b.2 ∧ a.2 - b.2 ≤ 1 ∧ (a.1 = b.1 ∨ a.2 = b.2) := by
  rcases le_or_gt 0 (a.1 - b.1) with hx | hx <;>
    rcases le_or_gt 0 (a.2 - b.2) with hy | hy <;>
    simp only [abs_of_nonneg, abs_of_neg, hx, hy] at h <;> omega

private lemma bar_of_two {s : Finset Cell} (hcard : s.card = 2)
    (hs : SideConnected s) : Straight s := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨c, hc, hac⟩ := first_step hs (by simp : a ∈ ({a, b} : Finset Cell))
    (by simp : b ∈ ({a, b} : Finset Cell)) hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with e | e <;> subst c
  · simp at hac
  · rcases (step_info hac).2.2.2.2 with h | h
    · exact Or.inl ⟨b.1, fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h
        · rfl⟩
    · exact Or.inr ⟨b.2, fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h
        · rfl⟩

-- Between distinct points with both coordinates even, a two-step path
-- must take both steps in the same coordinate direction.
private lemma bar_of_even_endpoints {s : Finset Cell} (hcard : s.card = 3)
    (hs : SideConnected s) {a b : Cell} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (ha₁ : a.1 % 2 = 0) (ha₂ : a.2 % 2 = 0)
    (hb₁ : b.1 % 2 = 0) (hb₂ : b.2 % 2 = 0) : Straight s := by
  have hfar : ¬ (|a.1 - b.1| + |a.2 - b.2| = 1) := by
    intro h
    obtain ⟨hx, hx', hy, hy', _⟩ := step_info h
    exact hab (Prod.ext (by omega) (by omega))
  obtain ⟨c, hc, hac⟩ := first_step hs ha hb hab
  have hca : c ≠ a := by
    intro e
    subst c
    simp at hac
  have hcb : c ≠ b := by
    intro e
    subst c
    exact hfar hac
  have heq : ({a, b, c} : Finset Cell) = s := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · have h₁ : a ∉ ({b, c} : Finset Cell) := by simp [hab, hca.symm]
      have h₂ : b ∉ ({c} : Finset Cell) := by simpa using hcb.symm
      rw [hcard, Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂,
        Finset.card_singleton]
  obtain ⟨d, hd, hbd⟩ := first_step hs hb ha hab.symm
  rw [← heq] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  have hbc : |b.1 - c.1| + |b.2 - c.2| = 1 := by
    rcases hd with e | e | e <;> subst d
    · exact (hfar (by simpa only [abs_sub_comm b.1 a.1, abs_sub_comm b.2 a.2] using hbd)).elim
    · simp at hbd
    · exact hbd
  obtain ⟨hax, hax', hay, hay', ha_dir⟩ := step_info hac
  obtain ⟨hbx, hbx', hby, hby', hb_dir⟩ := step_info hbc
  have hne : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
    by_cases h : a.1 = b.1
    · exact Or.inr (fun h' => hab (Prod.ext h h'))
    · exact Or.inl h
  have hline : (a.1 = c.1 ∧ b.1 = c.1) ∨ (a.2 = c.2 ∧ b.2 = c.2) := by
    omega
  rw [← heq]
  rcases hline with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨c.1, by simp [h₁, h₂]⟩
  · exact Or.inr ⟨c.2, by simp [h₁, h₂]⟩

private lemma congruent_bar {s t : Finset Cell} (h : Congruent s t)
    (hs : Straight s) : Straight t := by
  obtain ⟨v, sx, sy, swap, _, _, hm⟩ := h
  cases swap <;> rcases hs with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine Or.inl ⟨v.1 + sx * k, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (hm y).mp hy
    simp [hk x hx]
  · refine Or.inr ⟨v.2 + sy * k, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (hm y).mp hy
    simp [hk x hx]
  · refine Or.inr ⟨v.2 + sy * k, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (hm y).mp hy
    simp [hk x hx]
  · refine Or.inl ⟨v.1 + sx * k, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (hm y).mp hy
    simp [hk x hx]

theorem OMA.solution : OMA.R_mo_487157_R3.H1 := by
  classical
  intro p tiles hp hsmall htile hcong hcover
  have hp' := hp.two_le
  have hcases : p = 2 ∨ p = 3 := by omega
  rcases hcases with rfl | rfl
  · intro i
    exact bar_of_two (htile i).1 (htile i).2
  · let corner (u : Bool × Bool) : Cell := (if u.1 then 2 else 0, if u.2 then 2 else 0)
    have hinj : Function.Injective corner := by
      intro u v e
      rcases u with ⟨_ | _, _ | _⟩ <;> rcases v with ⟨_ | _, _ | _⟩ <;>
        norm_num [corner, Prod.mk.injEq] at e <;> rfl
    have hmem (u : Bool × Bool) : ∃ i, corner u ∈ tiles i := by
      apply hcover
      rcases u with ⟨_ | _, _ | _⟩ <;> norm_num [corner]
    have heven (u : Bool × Bool) : (corner u).1 % 2 = 0 ∧ (corner u).2 % 2 = 0 := by
      rcases u with ⟨_ | _, _ | _⟩ <;> decide
    choose f hf using hmem
    obtain ⟨u, v, huv, hfv⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by decide)
    have hv : corner v ∈ tiles (f u) := hfv.symm ▸ hf v
    have hbar := bar_of_even_endpoints (htile (f u)).1 (htile (f u)).2
      (hf u) hv (fun e => huv (hinj e)) (heven u).1 (heven u).2 (heven v).1 (heven v).2
    intro i
    exact congruent_bar (hcong (f u) i) hbar
