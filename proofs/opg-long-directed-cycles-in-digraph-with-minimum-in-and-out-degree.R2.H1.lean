import OMAReductions.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Camion's theorem: a strongly connected tournament on at least three vertices has a Hamiltonian
directed cycle.

A cycle is a duplicate-free list `L` with head `h` such that `L ++ [h]` is a chain of arcs.
A cycle that misses a vertex is made longer:
* if a missed vertex `v` has an in-neighbour and a non-in-neighbour on the cycle, then two
  consecutive cycle vertices `x`, `y` have `x → v → y`, and `v` goes between them;
* otherwise each missed vertex dominates the cycle or is dominated by the cycle, and strong
  connectivity gives an arc `b → a` from a dominated vertex to a dominating vertex; then
  `h → b → a →` (rest of the cycle) is a cycle.
A triangle is the start. The longest cycle is Hamiltonian.
-/

namespace OMA.CamionAux

variable {V : Type}

/-- Strong connectivity: an arc leaves each set that has a point inside and a point outside. -/
theorem cut (R : V → V → Prop) (hs : ∀ u v, Relation.ReflTransGen R u v) (S : Set V)
    {a b : V} (ha : a ∈ S) (hb : b ∉ S) : ∃ x, x ∈ S ∧ ∃ y, y ∉ S ∧ R x y := by
  have h := hs a b
  revert hb
  induction h with
  | refl => intro hb; exact absurd ha hb
  | @tail c d _ hcd ih =>
    intro hb
    by_cases hc : c ∈ S
    · exact ⟨c, hc, d, hb, hcd⟩
    · exact ih hc

/-- A list whose head has `p` and that has an element without `p` has two consecutive
elements `x`, `y` with `p x` and `¬ p y`. -/
theorem splitA (p : V → Prop) : ∀ (l : List V) (a : V), p a → (∃ y, y ∈ a :: l ∧ ¬ p y) →
    ∃ l₁ x y l₂, a :: l = l₁ ++ x :: y :: l₂ ∧ p x ∧ ¬ p y := by
  intro l
  induction l with
  | nil =>
    intro a ha hy
    obtain ⟨y, hy1, hy2⟩ := hy
    rw [List.mem_singleton] at hy1
    rw [hy1] at hy2
    exact absurd ha hy2
  | cons b l ih =>
    intro a ha hy
    by_cases hb : p b
    · obtain ⟨y, hy1, hy2⟩ := hy
      have hy3 : y ∈ b :: l := by
        rcases List.mem_cons.mp hy1 with h1 | h1
        · rw [h1] at hy2; exact absurd ha hy2
        · exact h1
      obtain ⟨l₁, x, y', l₂, he, hx, hy'⟩ := ih b hb ⟨y, hy3, hy2⟩
      exact ⟨a :: l₁, x, y', l₂, by rw [he, List.cons_append], hx, hy'⟩
    · exact ⟨[], a, b, l, rfl, ha, hb⟩

/-- A list with an element that has `p`, followed by `z` without `p`, has two consecutive
elements `x`, `y` with `p x` and `¬ p y`. -/
theorem splitB (p : V → Prop) (z : V) (hz : ¬ p z) : ∀ (l : List V), (∃ x, x ∈ l ∧ p x) →
    ∃ l₁ x y l₂, l ++ [z] = l₁ ++ x :: y :: l₂ ∧ p x ∧ ¬ p y := by
  intro l
  induction l with
  | nil =>
    intro hx
    obtain ⟨x, hx1, _⟩ := hx
    exact absurd hx1 List.not_mem_nil
  | cons a l ih =>
    intro hx
    by_cases hl : ∃ x, x ∈ l ∧ p x
    · obtain ⟨l₁, x, y, l₂, he, hx', hy'⟩ := ih hl
      exact ⟨a :: l₁, x, y, l₂, by rw [List.cons_append, he, List.cons_append], hx', hy'⟩
    · have ha : p a := by
        obtain ⟨x, hx1, hx2⟩ := hx
        rcases List.mem_cons.mp hx1 with h1 | h1
        · rw [h1] at hx2; exact hx2
        · exact absurd ⟨x, h1, hx2⟩ hl
      cases l with
      | nil => exact ⟨[], a, z, [], rfl, ha, hz⟩
      | cons b l' =>
        have hb : ¬ p b := fun hb => hl ⟨b, List.mem_cons_self, hb⟩
        exact ⟨[], a, b, l' ++ [z], rfl, ha, hb⟩

/-- Put a missed vertex `v` between two consecutive cycle vertices. -/
theorem insert_one (R : V → V → Prop) (L : List V) (h v : V) (hn : L.Nodup)
    (hh : L.head? = some h) (hc : List.IsChain R (L ++ [h])) (hv : v ∉ L)
    (ht : ∀ x, x ∈ L → ¬ R x v → R v x)
    (hin : ∃ x, x ∈ L ∧ R x v) (hout : ∃ y, y ∈ L ∧ ¬ R y v) :
    ∃ L' : List V, L'.Nodup ∧ L'.head? = some h ∧ List.IsChain R (L' ++ [h]) ∧
      L'.length = L.length + 1 := by
  have hhL : h ∈ L := List.mem_of_mem_head? (by rw [hh]; exact rfl)
  -- two consecutive vertices of the closed walk
  have hsplit : ∃ l₁ x y l₂, L ++ [h] = l₁ ++ x :: y :: l₂ ∧ R x v ∧ ¬ R y v := by
    by_cases hph : R h v
    · cases L with
      | nil => exact absurd hhL List.not_mem_nil
      | cons a t =>
        have hah : a = h := by simpa using hh
        rw [hah] at hout ⊢
        obtain ⟨l₁, x, y, l₂, he, hx, hy⟩ := splitA (fun u => R u v) t h hph hout
        exact ⟨l₁, x, y, l₂ ++ [h], by rw [he]; simp, hx, hy⟩
    · exact splitB (fun u => R u v) h hph L hin
  obtain ⟨l₁, x, y, l₂, he, hx, hy⟩ := hsplit
  -- the tail `y :: l₂` ends with `h`
  obtain ⟨l₂', hl₂⟩ : ∃ l₂', y :: l₂ = l₂' ++ [h] := by
    have hne : y :: l₂ ≠ [] := List.cons_ne_nil _ _
    have h1 : y :: l₂ = (y :: l₂).dropLast ++ [(y :: l₂).getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    have h2 : L ++ [h] = (l₁ ++ x :: (y :: l₂).dropLast) ++ [(y :: l₂).getLast hne] := by
      rw [he, List.append_assoc, List.cons_append, ← h1]
    have h3 := List.append_inj' h2 rfl
    have h4 : h = (y :: l₂).getLast hne := by simpa using h3.2
    exact ⟨(y :: l₂).dropLast, by rw [h4]; exact h1⟩
  have hL : L = l₁ ++ x :: l₂' := by
    have h2 : L ++ [h] = (l₁ ++ x :: l₂') ++ [h] := by
      rw [he, hl₂, List.append_assoc, List.cons_append]
    exact (List.append_inj' h2 rfl).1
  have hyL : y ∈ L := by
    have h1 : y ∈ l₂' ++ [h] := by rw [← hl₂]; exact List.mem_cons_self
    rcases List.mem_append.mp h1 with h2 | h2
    · rw [hL]; simp [h2]
    · rw [List.mem_singleton] at h2; rw [h2]; exact hhL
  have hvy : R v y := ht y hyL hy
  refine ⟨l₁ ++ x :: v :: l₂', ?_, ?_, ?_, ?_⟩
  · have e1 : l₁ ++ x :: v :: l₂' = (l₁ ++ [x]) ++ v :: l₂' := by simp
    have e2 : L = (l₁ ++ [x]) ++ l₂' := by rw [hL]; simp
    rw [e1]
    refine (List.perm_middle.nodup_iff).mpr (List.nodup_cons.mpr ⟨?_, ?_⟩)
    · rw [← e2]; exact hv
    · rw [← e2]; exact hn
  · rw [hL] at hh
    cases l₁ with
    | nil => simpa using hh
    | cons c l₁' => simpa using hh
  · rw [he, List.isChain_append_cons_cons] at hc
    obtain ⟨c1, _, c2⟩ := hc
    have e3 : l₁ ++ x :: v :: l₂' ++ [h] = l₁ ++ x :: v :: y :: l₂ := by
      rw [List.append_assoc, List.cons_append, List.cons_append, ← hl₂]
    rw [e3, List.isChain_append_cons_cons]
    exact ⟨c1, hx, List.isChain_cons_cons.mpr ⟨hvy, c2⟩⟩
  · rw [hL]
    simp only [List.length_append, List.length_cons]
    omega

/-- Put an arc `b → a` after the head of the cycle, when the cycle dominates `b` and `a`
dominates the cycle. -/
theorem insert_two (R : V → V → Prop) (L : List V) (h a b : V) (hn : L.Nodup)
    (hh : L.head? = some h) (hc : List.IsChain R (L ++ [h])) (ha : a ∉ L) (hb : b ∉ L)
    (hab : a ≠ b) (hLb : ∀ x, x ∈ L → R x b) (haL : ∀ x, x ∈ L → R a x) (hba : R b a) :
    ∃ L' : List V, L'.Nodup ∧ L'.head? = some h ∧ List.IsChain R (L' ++ [h]) ∧
      L'.length = L.length + 2 := by
  cases L with
  | nil => simp at hh
  | cons c t =>
    have hch : c = h := by simpa using hh
    subst hch
    have hcb : R c b := hLb c List.mem_cons_self
    have hnc : c ∉ t := (List.nodup_cons.mp hn).1
    have hnt : t.Nodup := (List.nodup_cons.mp hn).2
    have hat : a ∉ t := fun h1 => ha (List.mem_cons_of_mem _ h1)
    have hbt : b ∉ t := fun h1 => hb (List.mem_cons_of_mem _ h1)
    have hac : a ≠ c := fun h1 => ha (by rw [h1]; exact List.mem_cons_self)
    have hbc : b ≠ c := fun h1 => hb (by rw [h1]; exact List.mem_cons_self)
    refine ⟨c :: b :: a :: t, ?_, rfl, ?_, by simp only [List.length_cons]⟩
    · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hat, hnt⟩⟩⟩
      · intro h1
        rcases List.mem_cons.mp h1 with h2 | h2
        · exact hbc h2.symm
        · rcases List.mem_cons.mp h2 with h3 | h3
          · exact hac h3.symm
          · exact hnc h3
      · intro h1
        rcases List.mem_cons.mp h1 with h2 | h2
        · exact hab h2.symm
        · exact hbt h2
    · have hc' : List.IsChain R (c :: (t ++ [c])) := hc
      show List.IsChain R (c :: b :: a :: (t ++ [c]))
      refine List.isChain_cons_cons.mpr ⟨hcb, List.isChain_cons_cons.mpr ⟨hba, ?_⟩⟩
      cases t with
      | nil =>
        exact List.isChain_cons_cons.mpr ⟨haL c List.mem_cons_self, List.isChain_singleton c⟩
      | cons e t' =>
        have h1 : List.IsChain R (c :: e :: (t' ++ [c])) := hc'
        have h2 := (List.isChain_cons_cons.mp h1).2
        exact List.isChain_cons_cons.mpr
          ⟨haL e (List.mem_cons_of_mem _ List.mem_cons_self), h2⟩

/-- A cycle that misses a vertex is not the longest cycle. -/
theorem extend [Fintype V] (R : V → V → Prop) (hor : ∀ u v, R u v → ¬ R v u)
    (hs : ∀ u v, Relation.ReflTransGen R u v) (htour : ∀ u v, u ≠ v → R u v ∨ R v u)
    (L : List V) (h : V) (hn : L.Nodup) (hh : L.head? = some h)
    (hc : List.IsChain R (L ++ [h])) (hlt : L.length < Fintype.card V) :
    ∃ (L' : List V) (h' : V), L'.Nodup ∧ L'.head? = some h' ∧ List.IsChain R (L' ++ [h']) ∧
      L.length < L'.length := by
  have hhL : h ∈ L := List.mem_of_mem_head? (by rw [hh]; exact rfl)
  obtain ⟨v0, hv0⟩ : ∃ v, v ∉ L := by
    classical
    by_contra hcon0
    have hcon : ∀ u, u ∈ L := fun u => by
      by_contra hu
      exact hcon0 ⟨u, hu⟩
    have h1 : (Finset.univ : Finset V) ⊆ L.toFinset := fun u _ => List.mem_toFinset.mpr (hcon u)
    have h2 := Finset.card_le_card h1
    have h3 := List.toFinset_card_le L
    rw [Finset.card_univ] at h2
    omega
  have hne : ∀ x v, x ∈ L → v ∉ L → x ≠ v := fun x v hx hv hxv => hv (hxv ▸ hx)
  by_cases hmix : ∃ v, v ∉ L ∧ (∃ x, x ∈ L ∧ R x v) ∧ (∃ y, y ∈ L ∧ ¬ R y v)
  · obtain ⟨v, hv, hin, hout⟩ := hmix
    have ht : ∀ x, x ∈ L → ¬ R x v → R v x := by
      intro x hx hxv
      rcases htour x v (hne x v hx hv) with h1 | h1
      · exact absurd h1 hxv
      · exact h1
    obtain ⟨L', h1, h2, h3, h4⟩ := insert_one R L h v hn hh hc hv ht hin hout
    exact ⟨L', h, h1, h2, h3, by omega⟩
  · have hpure : ∀ v, v ∉ L → (∃ x, x ∈ L ∧ R x v) → ∀ y, y ∈ L → R y v := by
      intro v hv hin y hy
      by_contra hyv
      exact hmix ⟨v, hv, hin, y, hy, hyv⟩
    -- a vertex that the cycle dominates
    obtain ⟨x, hx, y, hy, hxy⟩ := cut R hs {u | u ∈ L} (a := h) (b := v0) hhL hv0
    have hyB : y ∈ {u : V | u ∉ L ∧ ∀ z, z ∈ L → R z u} := ⟨hy, hpure y hy ⟨x, hx, hxy⟩⟩
    have hhB : h ∉ {u : V | u ∉ L ∧ ∀ z, z ∈ L → R z u} := fun h1 => h1.1 hhL
    obtain ⟨b, hb, a, ha, hba⟩ := cut R hs {u : V | u ∉ L ∧ ∀ z, z ∈ L → R z u} hyB hhB
    have haL : a ∉ L := fun h1 => hor b a hba (hb.2 a h1)
    have hadom : ∀ z, z ∈ L → R a z := by
      intro z hz
      rcases htour z a (hne z a hz haL) with h1 | h1
      · exact absurd ⟨haL, hpure a haL ⟨z, hz, h1⟩⟩ ha
      · exact h1
    have hab : a ≠ b := fun h1 => hor b a hba (by rw [h1] at hba ⊢; exact hba)
    obtain ⟨L', h1, h2, h3, h4⟩ := insert_two R L h a b hn hh hc haL hb.1 hab hb.2 hadom hba
    exact ⟨L', h, h1, h2, h3, by omega⟩

/-- A strong tournament on at least two vertices has a triangle. -/
theorem triangle [Fintype V] [Nonempty V] (R : V → V → Prop) (hor : ∀ u v, R u v → ¬ R v u)
    (hs : ∀ u v, Relation.ReflTransGen R u v) (htour : ∀ u v, u ≠ v → R u v ∨ R v u)
    (hcard : 2 ≤ Fintype.card V) :
    ∃ (L : List V) (h : V), L.Nodup ∧ L.head? = some h ∧ List.IsChain R (L ++ [h]) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w, hw⟩ : ∃ w, w ≠ v := by
    by_contra hcon0
    have hcon : ∀ u, u = v := fun u => by
      by_contra hu
      exact hcon0 ⟨u, hu⟩
    have h1 : Fintype.card V ≤ 1 :=
      Fintype.card_le_one_iff.mpr (fun a b => by rw [hcon a, hcon b])
    omega
  -- an arc that leaves `v`
  obtain ⟨x0, hx0, y0, hy0, hxy0⟩ := cut R hs {u | u = v} (a := v) (b := w) rfl hw
  have hx0v : x0 = v := hx0
  rw [hx0v] at hxy0
  have hvv : ¬ R v v := fun h1 => hor v v h1 h1
  -- an arc that leaves the out-neighbourhood of `v`
  obtain ⟨x, hx, y, hy, hxy⟩ := cut R hs {u | R v u} (a := y0) (b := v) hxy0 hvv
  have hvx : R v x := hx
  have hnvy : ¬ R v y := hy
  have hyv : y ≠ v := fun h1 => hor v x hvx (by rw [h1] at hxy; exact hxy)
  have hRyv : R y v := by
    rcases htour y v hyv with h1 | h1
    · exact h1
    · exact absurd h1 hnvy
  have hvx' : v ≠ x := fun h1 => hvv (by rw [← h1] at hvx; exact hvx)
  have hxy' : x ≠ y := fun h1 => hor x y hxy (by rw [h1] at hxy ⊢; exact hxy)
  refine ⟨[v, x, y], v, ?_, rfl, ?_⟩
  · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton y⟩⟩
    · intro h1
      rcases List.mem_cons.mp h1 with h2 | h2
      · exact hvx' h2
      · rw [List.mem_singleton] at h2; exact hyv h2.symm
    · intro h1
      rw [List.mem_singleton] at h1
      exact hxy' h1
  · show List.IsChain R [v, x, y, v]
    exact List.isChain_cons_cons.mpr ⟨hvx, List.isChain_cons_cons.mpr
      ⟨hxy, List.isChain_cons_cons.mpr ⟨hRyv, List.isChain_singleton v⟩⟩⟩

/-- The longest cycle has all vertices. -/
theorem hamilton [Fintype V] [Nonempty V] (R : V → V → Prop) (hor : ∀ u v, R u v → ¬ R v u)
    (hs : ∀ u v, Relation.ReflTransGen R u v) (htour : ∀ u v, u ≠ v → R u v ∨ R v u)
    (hcard : 2 ≤ Fintype.card V) :
    ∃ (L : List V) (h : V), L.Nodup ∧ L.head? = some h ∧ List.IsChain R (L ++ [h]) ∧
      L.length = Fintype.card V := by
  have key : ∀ (d : ℕ) (L : List V) (h : V), L.Nodup → L.head? = some h →
      List.IsChain R (L ++ [h]) → Fintype.card V - L.length = d →
      ∃ (L' : List V) (h' : V), L'.Nodup ∧ L'.head? = some h' ∧ List.IsChain R (L' ++ [h']) ∧
        L'.length = Fintype.card V := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro L h hn hh hc hd
      have hle : L.length ≤ Fintype.card V := List.Nodup.length_le_card hn
      by_cases heq : L.length = Fintype.card V
      · exact ⟨L, h, hn, hh, hc, heq⟩
      · have hlt : L.length < Fintype.card V := lt_of_le_of_ne hle heq
        obtain ⟨L', h', h1, h2, h3, h4⟩ := extend R hor hs htour L h hn hh hc hlt
        exact ih (Fintype.card V - L'.length) (by omega) L' h' h1 h2 h3 rfl
  obtain ⟨L, h, hn, hh, hc⟩ := triangle R hor hs htour hcard
  exact key _ L h hn hh hc rfl

/-- A list cycle of length `k` is a cycle `Fin k → V` for `finRotate`. -/
theorem to_fin (R : V → V → Prop) (L : List V) (h : V) (hn : L.Nodup)
    (hh : L.head? = some h) (hc : List.IsChain R (L ++ [h])) :
    ∀ k, L.length = k →
      ∃ c : Fin k → V, Function.Injective c ∧ ∀ i : Fin k, R (c i) (c (finRotate k i)) := by
  intro k hk
  cases L with
  | nil => simp at hh
  | cons a t =>
    have hah : a = h := by simpa using hh
    subst hah
    obtain rfl : k = t.length + 1 := hk.symm
    have key : ∀ (j j' : ℕ) (hj : j < (a :: t).length) (hj' : j' < (a :: t).length),
        (j' = if j = t.length then 0 else j + 1) → R ((a :: t)[j]) ((a :: t)[j']) := by
      intro j j' hj hj' hjj'
      have hjlen : j < t.length + 1 := hj
      have hlen : (a :: t ++ [a]).length = t.length + 2 := by
        simp only [List.length_append, List.length_cons, List.length_nil]
      have hc' := List.isChain_iff_getElem.mp hc j (by rw [hlen]; omega)
      have h1 : (a :: t ++ [a])[j]'(by rw [hlen]; omega) = (a :: t)[j] :=
        List.getElem_append_left hj
      rw [h1] at hc'
      by_cases hjl : j = t.length
      · rw [if_pos hjl] at hjj'
        subst hjj'
        subst hjl
        have h2 : (a :: t ++ [a])[t.length + 1]'(by rw [hlen]; omega) = a := by simp
        rw [h2] at hc'
        exact hc'
      · rw [if_neg hjl] at hjj'
        subst hjj'
        have h2 : (a :: t ++ [a])[j + 1]'(by rw [hlen]; omega) = (a :: t)[j + 1] :=
          List.getElem_append_left hj'
        rw [h2] at hc'
        exact hc'
    refine ⟨fun i => (a :: t)[i.val]'i.isLt, ?_, ?_⟩
    · intro i j hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hn).mp hij)
    · intro i
      rw [finRotate_apply]
      refine key i.val (i + 1).val i.isLt (i + 1).isLt ?_
      rw [Fin.val_add_one]
      by_cases hl : i = Fin.last t.length
      · rw [if_pos hl, hl, if_pos (Fin.val_last _)]
      · have hl' : i.val ≠ t.length := fun h1 => hl (Fin.ext h1)
        rw [if_neg hl, if_neg hl']

end OMA.CamionAux

open OMA.S_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree in
theorem OMA.solution :
    OMA.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R2.H1 := by
  intro V _ _ G _ hcard hor hs htour
  obtain ⟨L, h, hn, hh, hc, hlen⟩ :=
    OMA.CamionAux.hamilton G.Adj hor hs htour (by omega)
  exact OMA.CamionAux.to_fin G.Adj L h hn hh hc (Fintype.card V) hlen
