import OMAStatements.S_mo_433157
import Mathlib.Order.Zorn

open OMA.S_mo_433157 Set

theorem OMA.solution : type_of% @OMA.S_mo_433157.main := by
  classical
  intro A _ htop
  let C := {s : Set A // IsChain (· ≤ ·) s ∧ s.IsWF}
  let r (s t : C) : Prop :=
    s.val ⊆ t.val ∧ ∀ ⦃x y : A⦄, x ∈ t.val → y ∈ s.val → x < y → x ∈ s.val
  have hr {s t u : C} (hst : r s t) (htu : r t u) : r s u :=
    ⟨fun _ hx => htu.1 (hst.1 hx),
      fun {x y} hx hy hxy => hst.2 (htu.2 hx (hst.1 hy) hxy) hy hxy⟩
  have hubs (c : Set C) (hc : IsChain r c) : ∃ u : C, ∀ s ∈ c, r s u := by
    let S : Set A := {x | ∃ s ∈ c, x ∈ (s : Set A)}
    have hin {s : C} (hs : s ∈ c) {x : A} (hx : x ∈ s.val) : x ∈ S := ⟨s, hs, hx⟩
    have hdown {s : C} (hs : s ∈ c) {x y : A} (hx : x ∈ S)
        (hy : y ∈ s.val) (hxy : x < y) : x ∈ s.val := by
      obtain ⟨t, ht, hxt⟩ := hx
      by_cases hst : s = t
      · exact hst ▸ hxt
      · rcases hc hs ht hst with h | h
        · exact h.2 hxt hy hxy
        · exact h.1 hxt
    have hchain : IsChain (· ≤ ·) S := by
      intro x hx y hy hxy
      obtain ⟨s, hs, hxs⟩ := hx
      obtain ⟨t, ht, hyt⟩ := hy
      by_cases hst : s = t
      · exact s.property.1 hxs (hst ▸ hyt) hxy
      · rcases hc hs ht hst with h | h
        · exact t.property.1 (h.1 hxs) hyt hxy
        · exact s.property.1 hxs (h.1 hyt) hxy
    have hwf : S.IsWF := by
      rw [isWF_iff_no_descending_seq]
      intro f hf hmem
      obtain ⟨s, hs, hz⟩ := hmem 0
      refine (isWF_iff_no_descending_seq.mp s.property.2) f hf ?_
      intro n
      cases n with
      | zero => exact hz
      | succ n => exact hdown hs (hmem _) hz (hf (Nat.zero_lt_succ n))
    exact ⟨⟨S, hchain, hwf⟩, fun s hs => ⟨fun _ hx => hin hs hx, fun {x y} hx hy hxy => hdown hs hx hy hxy⟩⟩
  obtain ⟨s, hs⟩ := exists_maximal_of_chains_bounded hubs hr
  refine ⟨s.val, s.property.1, s.property.2, ?_⟩
  intro a ha
  have hb : ∃ b : A, ¬ b ≤ a := by
    by_contra hn
    push_neg at hn
    exact htop ⟨a, hn⟩
  obtain ⟨b, hb⟩ := hb
  have hab : a < a ⊔ b := lt_of_le_not_ge le_sup_left (fun h => hb (le_sup_right.trans h))
  have hlt (x : A) (hx : x ∈ s.val) : x < a ⊔ b := (ha x hx).trans_lt hab
  let t : C := ⟨insert (a ⊔ b) s.val,
    s.property.1.insert (fun x hx _ => Or.inr (hlt x hx).le),
    s.property.2.insert _⟩
  have hst : r s t := by
    refine ⟨subset_insert _ _, ?_⟩
    intro x y hx hy hxy
    rcases mem_insert_iff.mp hx with rfl | hx
    · exact ((hlt y hy).not_gt hxy).elim
    · exact hx
  exact (lt_irrefl (a ⊔ b)) (hlt _ ((hs t hst).1 (mem_insert _ _)))
