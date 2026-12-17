import OMAStatements.S_mo_324003

namespace OMA.P_mo_324003

open OMA.S_mo_324003

variable {G : Type} [Group G] [DecidableEq G]

lemma mem_reached (S : Finset G) (n : ℕ) (g : G) :
    g ∈ reached S n ↔
      ∃ w : List G, w.length ≤ n ∧ (∀ s ∈ w, s ∈ S) ∧ w.prod = g := by
  induction n generalizing g with
  | zero =>
    change g ∈ ({1} : Finset G) ↔ _
    constructor
    · intro hg
      have heq : g = 1 := Finset.mem_singleton.mp hg
      subst g
      exact ⟨[], by simp⟩
    · rintro ⟨w, hw, _, hp⟩
      have heq : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      subst w
      exact Finset.mem_singleton.mpr (by simpa using hp.symm)
  | succ n ih =>
    simp only [reached, extend, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro (hg | ⟨s, hs, x, hx, rfl⟩)
      · obtain ⟨w, hw, hS, hp⟩ := (ih g).mp hg
        exact ⟨w, Nat.le.step hw, hS, hp⟩
      · obtain ⟨w, hw, hS, hp⟩ := (ih x).mp hx
        refine ⟨s :: w, Nat.succ_le_succ hw, ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact hs
          · exact hS a ha
        · simp [hp]
    · rintro ⟨w, hw, hS, hp⟩
      cases w with
      | nil =>
        exact Or.inl ((ih g).mpr ⟨[], by simp, hS, hp⟩)
      | cons s w =>
        right
        refine ⟨s, hS s (by simp), w.prod, (ih w.prod).mpr ⟨w, ?_, ?_, rfl⟩, ?_⟩
        · exact Nat.le_of_succ_le_succ hw
        · exact fun a ha => hS a (List.mem_cons_of_mem _ ha)
        · exact hp

lemma countNew_eq_growth [Fintype G] (S : Finset G) (n : ℕ) :
    countNew S n = growth S n := by
  classical
  cases n with
  | zero =>
    simp only [countNew, growth]
    congr 1
    ext g
    simp [mem_reached, HasWord]
  | succ n =>
    simp only [countNew, growth]
    congr 1
    ext g
    simp only [Finset.mem_sdiff, mem_reached, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨w, hw, hS, hp⟩, h⟩
      have hlen : w.length = n + 1 := by
        by_contra hne
        exact h ⟨w, by omega, hS, hp⟩
      refine ⟨⟨w, hlen, hS, hp⟩, ?_⟩
      rintro m hm ⟨v, hv, hvS, hgp⟩
      exact h ⟨v, by omega, hvS, hgp⟩
    · rintro ⟨⟨w, hw, hS, hp⟩, h⟩
      refine ⟨⟨w, hw.le, hS, hp⟩, ?_⟩
      rintro ⟨v, hv, hvS, hgp⟩
      exact h v.length (by omega) ⟨v, rfl, hvS, hgp⟩

lemma card_reached_lt (S : Finset G) (n : ℕ)
    (h : reached S n ≠ reached S (n + 1)) :
    (reached S n).card < (reached S (n + 1)).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, h⟩
  exact Finset.subset_union_left

lemma card_reached_of_changes (S : Finset G) (n : ℕ)
    (h : reached S n ≠ reached S (n + 1)) : n + 1 ≤ (reached S n).card := by
  induction n with
  | zero => simp [reached]
  | succ n ih =>
    have hn : reached S n ≠ reached S (n + 1) := by
      intro he
      exact h (congrArg (extend S) he)
    have hlt := card_reached_lt S n hn
    have hi := ih hn
    omega

lemma countNew_eq_zero [Fintype G] (S : Finset G) (n : ℕ)
    (hn : Fintype.card G ≤ n) : countNew S n = 0 := by
  cases n with
  | zero =>
    have hpos : 0 < Fintype.card G := Fintype.card_pos
    omega
  | succ n =>
    have he : reached S n = reached S (n + 1) := by
      by_contra hne
      have hl := card_reached_of_changes S n hne
      have hlt := card_reached_lt S n hne
      have hu : (reached S (n + 1)).card ≤ Fintype.card G := Finset.card_le_univ _
      omega
    change ((reached S (n + 1)) \ reached S n).card = 0
    rw [← he]
    simp

end OMA.P_mo_324003

theorem OMA.solution : type_of% @OMA.S_mo_324003.main := by
  intro G _ _ _ S n
  exact ⟨OMA.P_mo_324003.countNew_eq_growth S n, OMA.P_mo_324003.countNew_eq_zero S n⟩
