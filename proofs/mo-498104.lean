import OMAStatements.S_mo_498104

open OMA.S_mo_498104 Filter Topology
open scoped ENNReal BigOperators Classical

namespace OMA.P_mo_498104

def Walks (P : ℕ → Prop) (u n : ℕ) : Set (List ℕ) :=
  {l : List ℕ | l.length = n + 1 ∧ l.head? = some u ∧ l.IsChain Edge ∧ ∀ x ∈ l, 1 ≤ x ∧ P x}

def WalksEnd (P : ℕ → Prop) (u v n : ℕ) : Set (List ℕ) :=
  {l : List ℕ | l ∈ Walks P u n ∧ l.getLast? = some v}

noncomputable def wEnd (k v n : ℕ) : ℕ :=
  (WalksEnd (· ≤ k) 1 v n).ncard

noncomputable def wStart (k u n : ℕ) : ℕ :=
  (Walks (· ≤ k) u n).ncard

noncomputable def rate (P : ℕ → Prop) : ℝ≥0∞ :=
  limsup (fun n : ℕ => ((walkCount P n : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop

lemma edge_le_add_one {a b : ℕ} (h : Edge a b) : b ≤ a + 1 := by
  rcases h with rfl | rfl | ⟨_, rfl⟩
  · omega
  · omega
  · omega

lemma mem_walks_le {P : ℕ → Prop} {u n : ℕ} {l : List ℕ} (hl : l ∈ Walks P u n) :
    ∀ x ∈ l, x ≤ u + n := by
  induction n generalizing u l with
  | zero =>
    rcases hl with ⟨hlen, hhead, _, _⟩
    cases l with
    | nil => simp at hlen
    | cons a t =>
      simp only [List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hlen
      subst hlen
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      intro x hx
      simp only [List.mem_singleton] at hx
      omega
  | succ n ih =>
    rcases hl with ⟨hlen, hhead, hchain, hmem⟩
    cases l with
    | nil => simp at hlen
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst a
      cases t with
      | nil => simp at hlen
      | cons b t' =>
        rw [List.isChain_cons_cons] at hchain
        have hb : b ≤ u + 1 := edge_le_add_one hchain.1
        have ht : b :: t' ∈ Walks P b n := by
          refine ⟨by simpa using hlen, rfl, hchain.2, ?_⟩
          intro x hx
          exact hmem x (List.mem_cons_of_mem u hx)
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · have := ih ht x hx'
          omega

lemma finite_lists_bound (M m : ℕ) :
    {l : List ℕ | l.length = m ∧ ∀ x ∈ l, x ≤ M}.Finite := by
  induction m with
  | zero =>
    refine (Set.finite_singleton ([] : List ℕ)).subset ?_
    intro l hl
    simp only [Set.mem_setOf_eq, List.length_eq_zero_iff] at hl
    exact hl.1
  | succ m ih =>
    have hsub : {l : List ℕ | l.length = m + 1 ∧ ∀ x ∈ l, x ≤ M} ⊆
        Set.image2 List.cons {x : ℕ | x ≤ M} {l : List ℕ | l.length = m ∧ ∀ x ∈ l, x ≤ M} := by
      intro l hl
      rcases hl with ⟨hlen, hmem⟩
      cases l with
      | nil => simp at hlen
      | cons a t =>
        exact ⟨a, hmem a List.mem_cons_self, t,
          ⟨by simpa using hlen, fun x hx => hmem x (List.mem_cons_of_mem a hx)⟩, rfl⟩
    exact ((Set.finite_le_nat M).image2 List.cons ih).subset hsub

lemma walks_finite (P : ℕ → Prop) (u n : ℕ) : (Walks P u n).Finite := by
  refine (finite_lists_bound (u + n) (n + 1)).subset ?_
  intro l hl
  exact ⟨hl.1, mem_walks_le hl⟩

lemma walksEnd_finite (P : ℕ → Prop) (u v n : ℕ) : (WalksEnd P u v n).Finite :=
  (walks_finite P u n).subset (fun _ hl => hl.1)

lemma walkCount_eq_wStart (k n : ℕ) : walkCount (· ≤ k) n = wStart k 1 n := rfl

lemma walkCount_mono {k₁ k₂ n : ℕ} (h : k₁ ≤ k₂) :
    walkCount (· ≤ k₁) n ≤ walkCount (· ≤ k₂) n := by
  apply Set.ncard_le_ncard _ (walks_finite (· ≤ k₂) 1 n)
  intro l hl
  exact ⟨hl.1, hl.2.1, hl.2.2.1, fun x hx => ⟨(hl.2.2.2 x hx).1, (hl.2.2.2 x hx).2.trans h⟩⟩

lemma walkCount_le_all (k n : ℕ) :
    walkCount (· ≤ k) n ≤ walkCount (fun _ => True) n := by
  apply Set.ncard_le_ncard _ (walks_finite (fun _ => True) 1 n)
  intro l hl
  exact ⟨hl.1, hl.2.1, hl.2.2.1, fun x hx => ⟨(hl.2.2.2 x hx).1, trivial⟩⟩

lemma walkCount_eq_all_of_le {k n : ℕ} (h : n + 1 ≤ k) :
    walkCount (· ≤ k) n = walkCount (fun _ => True) n := by
  change (Walks (· ≤ k) 1 n).ncard = (Walks (fun _ => True) 1 n).ncard
  congr 1
  ext l
  constructor
  · intro hl
    exact ⟨hl.1, hl.2.1, hl.2.2.1, fun x hx => ⟨(hl.2.2.2 x hx).1, trivial⟩⟩
  · intro hl
    refine ⟨hl.1, hl.2.1, hl.2.2.1, fun x hx => ⟨(hl.2.2.2 x hx).1, ?_⟩⟩
    have := mem_walks_le hl x hx
    omega

lemma wEnd_zero_left (k n : ℕ) : wEnd k 0 n = 0 := by
  unfold wEnd
  have hemp : WalksEnd (· ≤ k) 1 0 n = ∅ := by
    ext l
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hl
    have hmem : 0 ∈ l := List.mem_of_getLast? hl.2
    have h1 := (hl.1.2.2.2 0 hmem).1
    omega
  rw [hemp, Set.ncard_empty]

lemma wEnd_of_gt {k v n : ℕ} (hv : k < v) : wEnd k v n = 0 := by
  unfold wEnd
  have hemp : WalksEnd (· ≤ k) 1 v n = ∅ := by
    ext l
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hl
    have hmem : v ∈ l := List.mem_of_getLast? hl.2
    have hle := (hl.1.2.2.2 v hmem).2
    omega
  rw [hemp, Set.ncard_empty]

lemma wEnd_zero_step (k v : ℕ) (hk : 1 ≤ k) :
    wEnd k v 0 = if v = 1 then 1 else 0 := by
  unfold wEnd
  split_ifs with hv
  · subst hv
    have heq : WalksEnd (· ≤ k) 1 1 0 = {[1]} := by
      ext l
      simp only [WalksEnd, Walks, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hlen, hhead, _, _⟩, _⟩
        cases l with
        | nil => simp at hlen
        | cons a t =>
          simp only [List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hlen
          subst hlen
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          rfl
      · rintro rfl
        refine ⟨⟨rfl, rfl, List.isChain_singleton _, ?_⟩, rfl⟩
        intro x hx
        simp only [List.mem_singleton] at hx
        omega
    rw [heq, Set.ncard_singleton]
  · have hemp : WalksEnd (· ≤ k) 1 v 0 = ∅ := by
      ext l
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hlen, hhead, _, _⟩, hlast⟩
      cases l with
      | nil => simp at hlen
      | cons a t =>
        simp only [List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hlen
        subst hlen
        simp only [List.head?_cons, Option.some.injEq] at hhead
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        omega
    rw [hemp, Set.ncard_empty]

lemma ncard_biUnion_finset {α β : Type*} (s : Finset α) (f : α → Set β)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (f a) (f b))
    (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ (s : Set α), f a).ncard = ∑ a ∈ s, (f a).ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
    have hdisj' : Disjoint (f a) (⋃ b ∈ (s : Set α), f b) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      exact hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    have hfin' : (⋃ b ∈ (s : Set α), f b).Finite :=
      s.finite_toSet.biUnion fun b hb => hfin b (Finset.mem_insert_of_mem hb)
    rw [Set.ncard_union_eq hdisj' (hfin a (Finset.mem_insert_self a s)) hfin']
    congr 1
    exact ih (fun x hx y hy hne => hdisj x (Finset.mem_insert_of_mem hx) y
      (Finset.mem_insert_of_mem hy) hne)
      (fun x hx => hfin x (Finset.mem_insert_of_mem hx))

lemma walkCount_eq_sum_wEnd (k n : ℕ) :
    walkCount (· ≤ k) n = ∑ v ∈ Finset.Icc 1 k, wEnd k v n := by
  have hunion : Walks (· ≤ k) 1 n =
      ⋃ v ∈ (Finset.Icc 1 k : Set ℕ), WalksEnd (· ≤ k) 1 v n := by
    ext l
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_Icc]
    constructor
    · intro hl
      have hne : l ≠ [] := by
        intro h
        have := hl.1
        simp [h] at this
      refine ⟨l.getLast hne, ?_, hl, List.getLast?_eq_some_getLast hne⟩
      exact hl.2.2.2 (l.getLast hne) (List.getLast_mem hne)
    · rintro ⟨_, _, hl, _⟩
      exact hl
  have hdisj : ∀ v₁ ∈ Finset.Icc 1 k, ∀ v₂ ∈ Finset.Icc 1 k, v₁ ≠ v₂ →
      Disjoint (WalksEnd (· ≤ k) 1 v₁ n) (WalksEnd (· ≤ k) 1 v₂ n) := by
    intro v₁ _ v₂ _ hne
    rw [Set.disjoint_left]
    intro l h1 h2
    have : some v₁ = some v₂ := h1.2.symm.trans h2.2
    exact hne (Option.some.inj this)
  change (Walks (· ≤ k) 1 n).ncard = ∑ v ∈ Finset.Icc 1 k, (WalksEnd (· ≤ k) 1 v n).ncard
  rw [hunion]
  exact ncard_biUnion_finset (Finset.Icc 1 k) _ hdisj (fun v _ => walksEnd_finite (· ≤ k) 1 v n)

lemma edge_iff_pred {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    Edge u v ↔ u = v ∨ u = v - 1 ∨ u = 2 * v := by
  unfold Edge
  constructor
  · rintro (h | h | ⟨⟨m, rfl⟩, h⟩)
    · left; omega
    · right; left; omega
    · right; right; omega
  · rintro (rfl | rfl | rfl)
    · left; rfl
    · right; left; omega
    · right; right; exact ⟨⟨v, by omega⟩, by omega⟩

lemma wEnd_succ {k v n : ℕ} (hv1 : 1 ≤ v) (hvk : v ≤ k) :
    wEnd k v (n + 1) = wEnd k v n + wEnd k (v - 1) n + wEnd k (2 * v) n := by
  let S : Finset ℕ := {v, v - 1, 2 * v}
  have hunion : WalksEnd (· ≤ k) 1 v (n + 1) =
      ⋃ u ∈ (S : Set ℕ), (fun l => l ++ [v]) '' WalksEnd (· ≤ k) 1 u n := by
    ext l
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_image]
    constructor
    · intro hl
      rcases hl with ⟨⟨hlen, hhead, hchain, hmem⟩, hlast⟩
      have hne : l ≠ [] := by intro h; simp [h] at hlen
      have hdrop : l.dropLast ++ [v] = l := by
        have := List.dropLast_append_getLast hne
        rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
        rw [hlast] at this
        exact this
      have hlen' : l.dropLast.length = n + 1 := by
        rw [List.length_dropLast, hlen]
        omega
      have hne' : l.dropLast ≠ [] := by intro h; simp [h] at hlen'
      let u := l.dropLast.getLast hne'
      have hu_last : l.dropLast.getLast? = some u := List.getLast?_eq_some_getLast hne'
      have hmem' : ∀ x ∈ l.dropLast, 1 ≤ x ∧ x ≤ k := fun x hx =>
        hmem x (by rw [← hdrop]; exact List.mem_append_left _ hx)
      have hchain' : l.dropLast.IsChain Edge ∧ Edge u v := by
        rw [← hdrop, List.isChain_append] at hchain
        exact ⟨hchain.1, hchain.2.2 u hu_last v rfl⟩
      have hhead' : l.dropLast.head? = some 1 := by
        rw [← hdrop, List.head?_append_of_ne_nil _ hne'] at hhead
        exact hhead
      have hu1 : 1 ≤ u := (hmem' u (List.getLast_mem hne')).1
      have huS : u ∈ S := by
        have := (edge_iff_pred hu1 hv1).mp hchain'.2
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        exact this
      exact ⟨u, huS, l.dropLast, ⟨⟨hlen', hhead', hchain'.1, hmem'⟩, hu_last⟩, hdrop⟩
    · rintro ⟨u, huS, l', ⟨⟨hlen', hhead', hchain', hmem'⟩, hu_last⟩, rfl⟩
      have hne' : l' ≠ [] := by intro h; simp [h] at hlen'
      have hu1 : 1 ≤ u := (hmem' u (List.mem_of_getLast? hu_last)).1
      have hedge : Edge u v := by
        rw [edge_iff_pred hu1 hv1]
        simpa [S] using huS
      refine ⟨⟨by simp [hlen'], by rw [List.head?_append_of_ne_nil _ hne']; exact hhead',
        ?_, ?_⟩, by simp⟩
      · rw [List.isChain_append]
        refine ⟨hchain', List.isChain_singleton _, ?_⟩
        intro x hx y hy
        rw [hu_last, Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx; subst hy
        exact hedge
      · intro x hx
        rcases List.mem_append.mp hx with hx' | hx'
        · exact hmem' x hx'
        · simp only [List.mem_singleton] at hx'
          subst hx'
          exact ⟨hv1, hvk⟩
  have hdisj : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ →
      Disjoint ((fun l => l ++ [v]) '' WalksEnd (· ≤ k) 1 u₁ n)
        ((fun l => l ++ [v]) '' WalksEnd (· ≤ k) 1 u₂ n) := by
    intro u₁ _ u₂ _ hne
    rw [Set.disjoint_left]
    rintro l ⟨l₁, hl₁, rfl⟩ ⟨l₂, hl₂, heq⟩
    have hll : l₂ = l₁ := List.append_inj_left' heq rfl
    subst hll
    have : some u₁ = some u₂ := hl₁.2.symm.trans hl₂.2
    exact hne (Option.some.inj this)
  have hinj : Function.Injective (fun l : List ℕ => l ++ [v]) := fun _ _ h =>
    List.append_inj_left' h rfl
  unfold wEnd
  rw [hunion, ncard_biUnion_finset S _ hdisj
    (fun u _ => (walksEnd_finite (· ≤ k) 1 u n).image _)]
  have hcard : ∀ u ∈ S, ((fun l => l ++ [v]) '' WalksEnd (· ≤ k) 1 u n).ncard =
      (WalksEnd (· ≤ k) 1 u n).ncard := fun u _ => Set.ncard_image_of_injective _ hinj
  rw [Finset.sum_congr rfl hcard]
  have h1 : v ≠ v - 1 := by omega
  have h2 : v ≠ 2 * v := by omega
  have h3 : v - 1 ≠ 2 * v := by omega
  simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h1, h2, h3,
    or_self, not_false_eq_true, Finset.sum_singleton]
  omega

lemma wStart_zero (k u : ℕ) (hu1 : 1 ≤ u) (huk : u ≤ k) : wStart k u 0 = 1 := by
  unfold wStart
  have heq : Walks (· ≤ k) u 0 = {[u]} := by
    ext l
    simp only [Walks, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hlen, hhead, _, _⟩
      cases l with
      | nil => simp at hlen
      | cons a t =>
        simp only [List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hlen
        subst hlen
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        rfl
    · rintro rfl
      refine ⟨rfl, rfl, List.isChain_singleton _, ?_⟩
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨hu1, huk⟩
  rw [heq, Set.ncard_singleton]

lemma wStart_succ {k u n : ℕ} (hu1 : 1 ≤ u) (huk : u ≤ k) :
    wStart k u (n + 1) = ∑ v ∈ (Finset.Icc 1 k).filter (Edge u), wStart k v n := by
  let S := (Finset.Icc 1 k).filter (Edge u)
  have hunion : Walks (· ≤ k) u (n + 1) =
      ⋃ v ∈ (S : Set ℕ), (List.cons u) '' Walks (· ≤ k) v n := by
    ext l
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_image, S, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hlen, hhead, hchain, hmem⟩
      cases l with
      | nil => simp at hlen
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst a
        cases t with
        | nil => simp at hlen
        | cons b t' =>
          rw [List.isChain_cons_cons] at hchain
          have hb := hmem b (List.mem_cons_of_mem u List.mem_cons_self)
          refine ⟨b, ⟨hb, hchain.1⟩, b :: t', ⟨by simpa using hlen, rfl, hchain.2, ?_⟩, rfl⟩
          intro x hx
          exact hmem x (List.mem_cons_of_mem u hx)
    · rintro ⟨v, ⟨⟨hv1, hvk⟩, hedge⟩, l', ⟨hlen', hhead', hchain', hmem'⟩, rfl⟩
      refine ⟨by simp [hlen'], rfl, ?_, ?_⟩
      · rw [List.isChain_cons]
        refine ⟨?_, hchain'⟩
        intro y hy
        rw [hhead', Option.mem_def, Option.some.injEq] at hy
        subst hy
        exact hedge
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hu1, huk⟩
        · exact hmem' x hx'
  have hdisj : ∀ v₁ ∈ S, ∀ v₂ ∈ S, v₁ ≠ v₂ →
      Disjoint ((List.cons u) '' Walks (· ≤ k) v₁ n) ((List.cons u) '' Walks (· ≤ k) v₂ n) := by
    intro v₁ _ v₂ _ hne
    rw [Set.disjoint_left]
    rintro l ⟨l₁, hl₁, rfl⟩ ⟨l₂, hl₂, heq⟩
    have hll : l₂ = l₁ := (List.cons.inj heq).2
    subst hll
    have : some v₁ = some v₂ := hl₁.2.1.symm.trans hl₂.2.1
    exact hne (Option.some.inj this)
  unfold wStart
  rw [hunion, ncard_biUnion_finset S _ hdisj (fun v _ => (walks_finite (· ≤ k) v n).image _)]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact Set.ncard_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)

lemma two_pow_le_wStart_two (n : ℕ) : ∀ u ∈ Finset.Icc 1 2, 2 ^ n ≤ wStart 2 u n := by
  induction n with
  | zero =>
    intro u hu
    rw [Finset.mem_Icc] at hu
    rw [wStart_zero 2 u hu.1 hu.2]
    norm_num
  | succ n ih =>
    intro u hu
    rw [Finset.mem_Icc] at hu
    rw [wStart_succ hu.1 hu.2]
    have hsub : Finset.Icc 1 2 ⊆ (Finset.Icc 1 2).filter (Edge u) := by
      intro v hv
      rw [Finset.mem_filter]
      refine ⟨hv, ?_⟩
      rw [Finset.mem_Icc] at hv
      have hu_cases : u = 1 ∨ u = 2 := by omega
      have hv_cases : v = 1 ∨ v = 2 := by omega
      rcases hu_cases with rfl | rfl <;> rcases hv_cases with rfl | rfl
      · left; rfl
      · right; left; rfl
      · right; right; exact ⟨⟨1, rfl⟩, rfl⟩
      · left; rfl
    calc 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      _ = ∑ _v ∈ Finset.Icc 1 2, 2 ^ n := by simp [Finset.sum_const, Nat.card_Icc]; ring
      _ ≤ ∑ v ∈ Finset.Icc 1 2, wStart 2 v n := Finset.sum_le_sum ih
      _ ≤ ∑ v ∈ (Finset.Icc 1 2).filter (Edge u), wStart 2 v n :=
          Finset.sum_le_sum_of_subset hsub

lemma two_pow_le_walkCount_two (n : ℕ) : 2 ^ n ≤ walkCount (· ≤ 2) n :=
  two_pow_le_wStart_two n 1 (by simp)

lemma wStart_le_three_pow (k n : ℕ) : ∀ u, wStart k u n ≤ 3 ^ n := by
  induction n with
  | zero =>
    intro u
    by_cases hu : 1 ≤ u ∧ u ≤ k
    · rw [wStart_zero k u hu.1 hu.2]
      norm_num
    · unfold wStart
      have hemp : Walks (· ≤ k) u 0 = ∅ := by
        ext l
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨hlen, hhead, _, hmem⟩
        have : u ∈ l := List.mem_of_head? hhead
        exact hu (hmem u this)
      rw [hemp, Set.ncard_empty]
      exact Nat.zero_le _
  | succ n ih =>
    intro u
    by_cases hu : 1 ≤ u ∧ u ≤ k
    · rw [wStart_succ hu.1 hu.2]
      have hsub : (Finset.Icc 1 k).filter (Edge u) ⊆ {u, u + 1, u / 2} := by
        intro v hv
        rw [Finset.mem_filter] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hv.2 with rfl | rfl | ⟨_, rfl⟩
        · left; rfl
        · right; left; rfl
        · right; right; rfl
      have hcard : ((Finset.Icc 1 k).filter (Edge u)).card ≤ 3 :=
        (Finset.card_le_card hsub).trans (by
          calc ({u, u + 1, u / 2} : Finset ℕ).card ≤ ({u + 1, u / 2} : Finset ℕ).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ ({u / 2} : Finset ℕ).card + 1 + 1 := by
                gcongr; exact Finset.card_insert_le _ _
            _ = 3 := by simp)
      calc ∑ v ∈ (Finset.Icc 1 k).filter (Edge u), wStart k v n
          ≤ ∑ _v ∈ (Finset.Icc 1 k).filter (Edge u), 3 ^ n := Finset.sum_le_sum (fun v _ => ih v)
        _ = ((Finset.Icc 1 k).filter (Edge u)).card * 3 ^ n := by simp
        _ ≤ 3 * 3 ^ n := Nat.mul_le_mul_right _ hcard
        _ = 3 ^ (n + 1) := by ring
    · unfold wStart
      have hemp : Walks (· ≤ k) u (n + 1) = ∅ := by
        ext l
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hhead, _, hmem⟩
        exact hu (hmem u (List.mem_of_head? hhead))
      rw [hemp, Set.ncard_empty]
      exact Nat.zero_le _

lemma walkCount_all_le_three_pow (n : ℕ) : walkCount (fun _ => True) n ≤ 3 ^ n := by
  rw [← walkCount_eq_all_of_le (le_refl (n + 1))]
  exact wStart_le_three_pow (n + 1) n 1

def prefixWalk (K u : ℕ) : List ℕ :=
  List.replicate (K - u) 1 ++ List.range' 1 (u - 1)

lemma prefixWalk_length {K u : ℕ} (hu1 : 1 ≤ u) (huK : u ≤ K) :
    (prefixWalk K u).length = K - 1 := by
  unfold prefixWalk
  simp only [List.length_append, List.length_replicate, List.length_range']
  omega

lemma isChain_range' (a m : ℕ) : (List.range' a m).IsChain Edge := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [List.range'_succ]
    cases m with
    | zero => simp
    | succ m' =>
      rw [List.range'_succ, List.isChain_cons_cons]
      refine ⟨Or.inr (Or.inl rfl), ?_⟩
      simpa [List.range'_succ] using ih (a + 1)

lemma isChain_replicate_one (m : ℕ) : (List.replicate m 1).IsChain Edge := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ]
    cases m with
    | zero => simp
    | succ m' =>
      rw [List.replicate_succ, List.isChain_cons_cons]
      exact ⟨Or.inl rfl, ih⟩

lemma wStart_le_walkCount_shift {K u n : ℕ} (hu1 : 1 ≤ u) (huK : u ≤ K) :
    wStart K u n ≤ walkCount (· ≤ K) (n + (K - 1)) := by
  unfold wStart
  rw [walkCount_eq_wStart]
  unfold wStart
  have hsub : (fun l => prefixWalk K u ++ l) '' Walks (· ≤ K) u n ⊆
      Walks (· ≤ K) 1 (n + (K - 1)) := by
    rintro _ ⟨l, ⟨hlen, hhead, hchain, hmem⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.length_append, prefixWalk_length hu1 huK, hlen]; omega
    · by_cases hp : prefixWalk K u = []
      · have hKu : K = 1 ∧ u = 1 := by
          have := prefixWalk_length hu1 huK
          rw [hp, List.length_nil] at this
          omega
        dsimp only
        rw [hp, List.nil_append, hhead, hKu.2]
      · dsimp only
        rw [List.head?_append_of_ne_nil _ hp]
        unfold prefixWalk at hp ⊢
        by_cases h1 : K - u = 0
        · rw [h1, List.replicate_zero, List.nil_append] at hp ⊢
          cases h : u - 1 with
          | zero => simp [h] at hp
          | succ m => simp [List.range'_succ]
        · cases h : K - u with
          | zero => exact absurd h h1
          | succ m => simp [List.replicate_succ]
    · rw [List.isChain_append]
      refine ⟨?_, hchain, ?_⟩
      · unfold prefixWalk
        rw [List.isChain_append]
        refine ⟨isChain_replicate_one _, isChain_range' _ _, ?_⟩
        intro x hx y hy
        have hx1 : x = 1 := by
          have := List.mem_of_getLast? hx
          exact List.eq_of_mem_replicate this
        have hy1 : y = 1 := by
          cases h : u - 1 with
          | zero => simp [h] at hy
          | succ m => simp [h, List.range'_succ] at hy; exact hy.symm
        subst hx1; subst hy1
        left; rfl
      · intro x hx y hy
        rw [hhead, Option.mem_def, Option.some.injEq] at hy
        subst hy
        unfold prefixWalk at hx
        by_cases hu2 : u - 1 = 0
        · rw [hu2, List.range'_zero, List.append_nil] at hx
          have hx1 : x = 1 := List.eq_of_mem_replicate (List.mem_of_getLast? hx)
          subst hx1
          have : u = 1 := by omega
          subst this
          left; rfl
        · have hne_r : List.range' 1 (u - 1) ≠ [] := by
            intro h
            have := congrArg List.length h
            simp at this
            omega
          rw [List.getLast?_append_of_ne_nil _ hne_r] at hx
          have hlast_r : (List.range' 1 (u - 1)).getLast? = some (u - 1) := by
            rw [List.getLast?_eq_some_getLast hne_r]
            congr 1
            rw [List.getLast_eq_getElem]
            simp only [List.length_range', List.getElem_range']
            omega
          rw [hlast_r, Option.mem_def, Option.some.injEq] at hx
          subst hx
          right; left; omega
    · intro x hx
      rcases List.mem_append.mp hx with hx' | hx'
      · unfold prefixWalk at hx'
        rcases List.mem_append.mp hx' with hx1 | hx2
        · have := List.eq_of_mem_replicate hx1
          subst this
          omega
        · rw [List.mem_range'] at hx2
          omega
      · exact hmem x hx'
  have hinj : Function.Injective (fun l : List ℕ => prefixWalk K u ++ l) :=
    fun _ _ h => List.append_cancel_left h
  calc (Walks (· ≤ K) u n).ncard
      = ((fun l => prefixWalk K u ++ l) '' Walks (· ≤ K) u n).ncard :=
        (Set.ncard_image_of_injective _ hinj).symm
    _ ≤ (Walks (· ≤ K) 1 (n + (K - 1))).ncard :=
        Set.ncard_le_ncard hsub (walks_finite (· ≤ K) 1 (n + (K - 1)))

lemma limsup_rpow_le_of_eventually_le {g : ℕ → ℕ} {r B : ℝ} (hr : 0 < r) (hB : 0 < B)
    (h : ∀ᶠ n in atTop, (g n : ℝ) ≤ B * r ^ n) :
    limsup (fun n : ℕ => ((g n : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop ≤ ENNReal.ofReal r := by
  have h_ev : ∀ᶠ n : ℕ in atTop,
      ((g n : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ)) ≤
        (ENNReal.ofReal B) ^ (1 / (n : ℝ)) * ENNReal.ofReal r := by
    filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h1 : ((g n : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal B * (ENNReal.ofReal r) ^ n := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul hB.le]
      exact ENNReal.ofReal_le_ofReal hn
    calc ((g n : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ))
        ≤ (ENNReal.ofReal B * (ENNReal.ofReal r) ^ n) ^ (1 / (n : ℝ)) :=
          ENNReal.rpow_le_rpow h1 (by positivity)
      _ = (ENNReal.ofReal B) ^ (1 / (n : ℝ)) * ((ENNReal.ofReal r) ^ n) ^ (1 / (n : ℝ)) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = (ENNReal.ofReal B) ^ (1 / (n : ℝ)) * ENNReal.ofReal r := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hn_pos.ne',
            ENNReal.rpow_one]
  have h_tendsto : Tendsto (fun n : ℕ => (ENNReal.ofReal B) ^ (1 / (n : ℝ)) * ENNReal.ofReal r)
      atTop (𝓝 (ENNReal.ofReal r)) := by
    have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hpow : Tendsto (fun n : ℕ => B ^ (1 / (n : ℝ))) atTop (𝓝 (B ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hB.ne').tendsto.comp h0
    rw [Real.rpow_zero] at hpow
    have h_real : Tendsto (fun n : ℕ => B ^ (1 / (n : ℝ)) * r) atTop (𝓝 r) := by
      simpa [one_mul] using hpow.mul_const r
    have h_enn := (ENNReal.continuous_ofReal.tendsto r).comp h_real
    refine h_enn.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hB.le _), ENNReal.ofReal_rpow_of_pos hB]
  calc limsup (fun n : ℕ => ((g n : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop
      ≤ limsup (fun n : ℕ => (ENNReal.ofReal B) ^ (1 / (n : ℝ)) * ENNReal.ofReal r) atTop :=
        limsup_le_limsup h_ev
    _ = ENNReal.ofReal r := h_tendsto.limsup_eq

lemma le_limsup_rpow_of_eventually_ge {g : ℕ → ℕ} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (h : ∀ᶠ n in atTop, c * r ^ n ≤ (g n : ℝ)) :
    ENNReal.ofReal r ≤ limsup (fun n : ℕ => ((g n : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop := by
  have h_ev : ∀ᶠ n : ℕ in atTop,
      (ENNReal.ofReal c) ^ (1 / (n : ℝ)) * ENNReal.ofReal r ≤
        ((g n : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ)) := by
    filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h1 : ENNReal.ofReal c * (ENNReal.ofReal r) ^ n ≤ ((g n : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul hc.le]
      exact ENNReal.ofReal_le_ofReal hn
    calc (ENNReal.ofReal c) ^ (1 / (n : ℝ)) * ENNReal.ofReal r
        = (ENNReal.ofReal c) ^ (1 / (n : ℝ)) * ((ENNReal.ofReal r) ^ n) ^ (1 / (n : ℝ)) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hn_pos.ne',
            ENNReal.rpow_one]
      _ = (ENNReal.ofReal c * (ENNReal.ofReal r) ^ n) ^ (1 / (n : ℝ)) :=
          (ENNReal.mul_rpow_of_nonneg _ _ (by positivity)).symm
      _ ≤ ((g n : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ)) := ENNReal.rpow_le_rpow h1 (by positivity)
  have h_tendsto : Tendsto (fun n : ℕ => (ENNReal.ofReal c) ^ (1 / (n : ℝ)) * ENNReal.ofReal r)
      atTop (𝓝 (ENNReal.ofReal r)) := by
    have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hpow : Tendsto (fun n : ℕ => c ^ (1 / (n : ℝ))) atTop (𝓝 (c ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hc.ne').tendsto.comp h0
    rw [Real.rpow_zero] at hpow
    have h_real : Tendsto (fun n : ℕ => c ^ (1 / (n : ℝ)) * r) atTop (𝓝 r) := by
      simpa [one_mul] using hpow.mul_const r
    have h_enn := (ENNReal.continuous_ofReal.tendsto r).comp h_real
    refine h_enn.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _), ENNReal.ofReal_rpow_of_pos hc]
  calc ENNReal.ofReal r
      = limsup (fun n : ℕ => (ENNReal.ofReal c) ^ (1 / (n : ℝ)) * ENNReal.ofReal r) atTop :=
        h_tendsto.limsup_eq.symm
    _ ≤ limsup (fun n : ℕ => ((g n : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop :=
        limsup_le_limsup h_ev

lemma rate_mono : Monotone (fun k => rate (· ≤ k)) := by
  intro k₁ k₂ h
  exact limsup_le_limsup (Eventually.of_forall fun n =>
    ENNReal.rpow_le_rpow (Nat.cast_le.mpr (walkCount_mono h)) (by positivity))

lemma rate_le_all (k : ℕ) : rate (· ≤ k) ≤ rate (fun _ => True) :=
  limsup_le_limsup (Eventually.of_forall fun n =>
    ENNReal.rpow_le_rpow (Nat.cast_le.mpr (walkCount_le_all k n)) (by positivity))

lemma two_le_rate_two : (2 : ℝ≥0∞) ≤ rate (· ≤ 2) := by
  have h := le_limsup_rpow_of_eventually_ge (g := walkCount (· ≤ 2)) (r := 2) (c := 1)
    (by norm_num) (by norm_num) (Eventually.of_forall fun n => by
      simp only [one_mul]
      exact_mod_cast two_pow_le_walkCount_two n)
  unfold rate
  simpa only [ENNReal.ofReal_ofNat] using h

lemma rate_all_le_three : rate (fun _ => True) ≤ (3 : ℝ≥0∞) := by
  have h := limsup_rpow_le_of_eventually_le (g := walkCount (fun _ => True)) (r := 3) (B := 1)
    (by norm_num) (by norm_num) (Eventually.of_forall fun n => by
      simp only [one_mul]
      exact_mod_cast walkCount_all_le_three_pow n)
  unfold rate
  simpa only [ENNReal.ofReal_ofNat] using h

lemma summable_walkCount_of_rate_lt {k : ℕ} {r : ℝ} (hr : 0 < r)
    (hlt : rate (· ≤ k) < ENNReal.ofReal r) :
    Summable (fun n : ℕ => (walkCount (· ≤ k) n : ℝ) * (1 / r) ^ n) := by
  have htop : rate (· ≤ k) ≠ ⊤ := ne_top_of_lt hlt
  have hr_gt : (rate (· ≤ k)).toReal < r := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
    rwa [ENNReal.toReal_ofReal hr.le] at this
  set r₁ := ((rate (· ≤ k)).toReal + r) / 2 with hr₁_def
  have hr₁_pos : 0 < r₁ := by
    have : 0 ≤ (rate (· ≤ k)).toReal := ENNReal.toReal_nonneg
    linarith
  have hr₁_lt : r₁ < r := by linarith
  have hlt1 : rate (· ≤ k) < ENNReal.ofReal r₁ := by
    rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_lt_ofReal_iff hr₁_pos |>.mpr (by linarith)
  have hev := eventually_lt_of_limsup_lt hlt1
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  have hgeom : Summable (fun n : ℕ => (r₁ / r) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by rw [div_lt_one hr]; exact hr₁_lt)
  rw [← summable_nat_add_iff (max N 1)]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_nat_add_iff (max N 1)).mpr hgeom)
  set m := n + max N 1
  have hmN : N ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hltm := hN m hmN
  have hle_enn : ((walkCount (· ≤ k) m : ℕ) : ℝ≥0∞) ≤ (ENNReal.ofReal r₁) ^ m := by
    have hpow := ENNReal.rpow_le_rpow hltm.le (show (0 : ℝ) ≤ m by positivity)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hm_pos.ne', ENNReal.rpow_one,
      ENNReal.rpow_natCast] at hpow
    exact hpow
  have hle_real : (walkCount (· ≤ k) m : ℝ) ≤ r₁ ^ m := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hr₁_pos.le] at hle_enn
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  calc (walkCount (· ≤ k) m : ℝ) * (1 / r) ^ m
      ≤ r₁ ^ m * (1 / r) ^ m := mul_le_mul_of_nonneg_right hle_real (by positivity)
    _ = (r₁ / r) ^ m := by rw [← mul_pow]; ring_nf

noncomputable def gf (k : ℕ) (z : ℝ) (v : ℕ) : ℝ :=
  ∑' n : ℕ, (wEnd k v n : ℝ) * z ^ n

lemma wEnd_le_walkCount (k v n : ℕ) : wEnd k v n ≤ walkCount (· ≤ k) n := by
  apply Set.ncard_le_ncard _ (walks_finite (· ≤ k) 1 n)
  intro l hl
  exact hl.1

lemma summable_gf {k : ℕ} {r : ℝ} (hr : 0 < r)
    (hlt : rate (· ≤ k) < ENNReal.ofReal r) (v : ℕ) :
    Summable (fun n : ℕ => (wEnd k v n : ℝ) * (1 / r) ^ n) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (summable_walkCount_of_rate_lt hr hlt)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (wEnd_le_walkCount k v n)) (by positivity)

lemma gf_nonneg {k : ℕ} {z : ℝ} (hz : 0 ≤ z) (v : ℕ) : 0 ≤ gf k z v :=
  tsum_nonneg (fun n => by positivity)

lemma gf_zero_left (k : ℕ) (z : ℝ) : gf k z 0 = 0 := by
  unfold gf
  simp [wEnd_zero_left]

lemma gf_of_gt {k v : ℕ} (z : ℝ) (hv : k < v) : gf k z v = 0 := by
  unfold gf
  simp [wEnd_of_gt hv]

lemma gf_rec {k v : ℕ} {r : ℝ} (hr : 0 < r) (hlt : rate (· ≤ k) < ENNReal.ofReal r)
    (hv1 : 1 ≤ v) (hvk : v ≤ k) :
    gf k (1 / r) v - (if v = 1 then (1 : ℝ) else 0) =
      (1 / r) * (gf k (1 / r) v + gf k (1 / r) (v - 1) + gf k (1 / r) (2 * v)) := by
  set z := 1 / r
  have hs : ∀ u, Summable (fun n : ℕ => (wEnd k u n : ℝ) * z ^ n) := summable_gf hr hlt
  have hk1 : 1 ≤ k := hv1.trans hvk
  have h1 : gf k z v = (if v = 1 then (1 : ℝ) else 0) +
      ∑' n : ℕ, (wEnd k v (n + 1) : ℝ) * z ^ (n + 1) := by
    unfold gf
    rw [(hs v).tsum_eq_zero_add]
    simp only [pow_zero, mul_one, wEnd_zero_step k v hk1]
    split_ifs <;> simp
  have h2 : ∑' n : ℕ, (wEnd k v (n + 1) : ℝ) * z ^ (n + 1) =
      z * (gf k z v + gf k z (v - 1) + gf k z (2 * v)) := by
    have hterm : ∀ n : ℕ, (wEnd k v (n + 1) : ℝ) * z ^ (n + 1) =
        z * ((wEnd k v n : ℝ) * z ^ n + (wEnd k (v - 1) n : ℝ) * z ^ n +
          (wEnd k (2 * v) n : ℝ) * z ^ n) := by
      intro n
      rw [wEnd_succ hv1 hvk]
      push_cast
      rw [pow_succ']
      ring
    simp_rw [hterm]
    rw [tsum_mul_left]
    congr 1
    have hsum1 := (hs v).add (hs (v - 1))
    rw [hsum1.tsum_add (hs (2 * v)), (hs v).tsum_add (hs (v - 1))]
    rfl
  linarith

lemma gf_eq_alpha {k v : ℕ} {r : ℝ} (hr : 2 < r) (hlt : rate (· ≤ k) < ENNReal.ofReal r)
    (hv1 : 1 ≤ v) (hvk : v ≤ k) :
    gf k (1 / r) v =
      (if v = 1 then 1 / (1 - 1 / r) else 0) +
        ((1 / r) / (1 - 1 / r)) * (gf k (1 / r) (v - 1) + gf k (1 / r) (2 * v)) := by
  have hr0 : 0 < r := by linarith
  have h1z : 0 < 1 - 1 / r := by
    have : 1 / r < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hr
    linarith
  have hrec := gf_rec hr0 hlt hv1 hvk
  have hne : 1 - 1 / r ≠ 0 := h1z.ne'
  have hr1 : r - 1 ≠ 0 := by linarith
  split_ifs at hrec ⊢
  · field_simp [hne, hr0.ne', hr1] at hrec ⊢; linarith
  · field_simp [hne, hr0.ne', hr1] at hrec ⊢; linarith

lemma gf_step_ge {k v : ℕ} {r : ℝ} (hr : 2 < r) (hlt : rate (· ≤ k) < ENNReal.ofReal r)
    (hv2 : 2 ≤ v) (hvk : v ≤ k) :
    ((1 / r) / (1 - 1 / r)) * gf k (1 / r) (v - 1) ≤ gf k (1 / r) v := by
  have h := gf_eq_alpha hr hlt (by omega) hvk
  have hvne : v ≠ 1 := by omega
  simp only [hvne, ↓reduceIte, zero_add] at h
  rw [h]
  have hα : 0 ≤ (1 / r) / (1 - 1 / r) := by
    have : 1 / r < 1 := by rw [div_lt_one (by linarith)]; linarith
    positivity
  have hnn := gf_nonneg (k := k) (z := 1 / r) (by positivity) (2 * v)
  nlinarith

lemma gf_chain_up {k : ℕ} {r : ℝ} (hr : 2 < r) (hlt : rate (· ≤ k) < ENNReal.ofReal r) :
    ∀ d u, 1 ≤ u → u + d ≤ k →
      ((1 / r) / (1 - 1 / r)) ^ d * gf k (1 / r) u ≤ gf k (1 / r) (u + d) := by
  intro d
  induction d with
  | zero => intro u _ _; simp
  | succ d ih =>
    intro u hu1 hud
    have h1 := ih u hu1 (by omega)
    have h2 := gf_step_ge hr hlt (v := u + d + 1) (by omega) (by omega)
    have hα : 0 ≤ (1 / r) / (1 - 1 / r) := by
      have : 1 / r < 1 := by rw [div_lt_one (by linarith)]; linarith
      positivity
    calc ((1 / r) / (1 - 1 / r)) ^ (d + 1) * gf k (1 / r) u
        = ((1 / r) / (1 - 1 / r)) * (((1 / r) / (1 - 1 / r)) ^ d * gf k (1 / r) u) := by
          rw [pow_succ']; ring
      _ ≤ ((1 / r) / (1 - 1 / r)) * gf k (1 / r) (u + d) :=
          mul_le_mul_of_nonneg_left h1 hα
      _ ≤ gf k (1 / r) (u + d + 1) := by simpa [Nat.add_sub_cancel] using h2

lemma gf_halve_ge {k v : ℕ} {r : ℝ} (hr : 2 < r) (hlt : rate (· ≤ k) < ENNReal.ofReal r)
    (hv1 : 1 ≤ v) (hvk : v ≤ k) :
    ((1 / r) / (1 - 1 / r)) * gf k (1 / r) (2 * v) ≤ gf k (1 / r) v := by
  have h := gf_eq_alpha hr hlt hv1 hvk
  rw [h]
  have h1z : 0 < 1 - 1 / r := by
    have : 1 / r < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hr
    linarith
  have hα : 0 ≤ (1 / r) / (1 - 1 / r) := by positivity
  have hnn := gf_nonneg (k := k) (z := 1 / r) (by positivity) (v - 1)
  have hite : 0 ≤ (if v = 1 then 1 / (1 - 1 / r) else (0 : ℝ)) := by
    split_ifs <;> positivity
  nlinarith

lemma gf_pow_two_ge {k : ℕ} {r : ℝ} (hr : 2 < r) (hlt : rate (· ≤ k) < ENNReal.ofReal r) :
    ∀ m, 2 ^ m ≤ k →
      ((1 / r) / (1 - 1 / r)) ^ m * gf k (1 / r) (2 ^ m) ≤ gf k (1 / r) 1 := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have h1 := ih (by have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m); omega)
    have h2 := gf_halve_ge hr hlt (v := 2 ^ m) Nat.one_le_two_pow
      (by have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m); omega)
    have hα : 0 ≤ (1 / r) / (1 - 1 / r) := by
      have : 1 / r < 1 := by rw [div_lt_one (by linarith)]; linarith
      positivity
    calc ((1 / r) / (1 - 1 / r)) ^ (m + 1) * gf k (1 / r) (2 ^ (m + 1))
        = ((1 / r) / (1 - 1 / r)) ^ m * (((1 / r) / (1 - 1 / r)) * gf k (1 / r) (2 * 2 ^ m)) := by
          rw [pow_succ, pow_succ']; ring
      _ ≤ ((1 / r) / (1 - 1 / r)) ^ m * gf k (1 / r) (2 ^ m) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hα m)
      _ ≤ gf k (1 / r) 1 := h1

lemma gf_exp_decay {k M : ℕ} {r β : ℝ} (hr : 2 < r)
    (hlt : rate (· ≤ k) < ENNReal.ofReal r)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hM2 : 2 ≤ M) (hMk : M ≤ k)
    (hcontr : ((1 / r) / (1 - 1 / r)) / β + ((1 / r) / (1 - 1 / r)) * β ^ M < 1) :
    ∀ v, M ≤ v → gf k (1 / r) v ≤ (gf k (1 / r) (M - 1) / β ^ (M - 1)) * β ^ v := by
  set α := (1 / r) / (1 - 1 / r)
  have hα0 : 0 < α := by
    have : 1 / r < 1 := by rw [div_lt_one (by linarith)]; linarith
    positivity
  let S : Finset ℕ := Finset.Icc (M - 1) k
  have hSne : S.Nonempty := ⟨M - 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let g : ℕ → ℝ := fun v => gf k (1 / r) v / β ^ v
  obtain ⟨vstar, hvstar_mem, hvstar_max⟩ := Finset.exists_max_image S g hSne
  have hvstar_eq : g vstar ≤ g (M - 1) := by
    by_cases h0 : g vstar ≤ 0
    · exact h0.trans (div_nonneg (gf_nonneg (by positivity) _) (pow_nonneg hβ0.le _))
    · push_neg at h0
      by_cases hvM : M ≤ vstar
      · exfalso
        have hvstar_le_k : vstar ≤ k := (Finset.mem_Icc.mp hvstar_mem).2
        have hrec := gf_eq_alpha hr hlt (v := vstar) (by omega) hvstar_le_k
        have hvne : vstar ≠ 1 := by omega
        simp only [hvne, ↓reduceIte, zero_add] at hrec
        have hprev : gf k (1 / r) (vstar - 1) ≤ g vstar * β ^ (vstar - 1) := by
          have hmem_prev : vstar - 1 ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have := hvstar_max (vstar - 1) hmem_prev
          exact (div_le_iff₀ (pow_pos hβ0 _)).mp this
        have hdouble : gf k (1 / r) (2 * vstar) ≤ g vstar * β ^ (2 * vstar) := by
          by_cases h2k : 2 * vstar ≤ k
          · have hmem_2 : 2 * vstar ∈ S := Finset.mem_Icc.mpr ⟨by omega, h2k⟩
            have := hvstar_max (2 * vstar) hmem_2
            exact (div_le_iff₀ (pow_pos hβ0 _)).mp this
          · rw [gf_of_gt _ (by omega)]
            exact mul_nonneg h0.le (pow_nonneg hβ0.le _)
        have hpow_le : β ^ vstar ≤ β ^ M := pow_le_pow_of_le_one hβ0.le hβ1.le hvM
        have hcontr_v : α / β + α * β ^ vstar < 1 := by nlinarith
        have hval : gf k (1 / r) vstar = g vstar * β ^ vstar := by
          dsimp [g]
          exact (div_mul_cancel₀ _ (pow_pos hβ0 _).ne').symm
        have hpow1 : β ^ (vstar - 1) = β ^ vstar / β := by
          have : vstar = (vstar - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ]
          field_simp [hβ0.ne']
        have hpow2 : β ^ (2 * vstar) = β ^ vstar * β ^ vstar := by
          rw [two_mul, pow_add]
        have hbound : g vstar * β ^ vstar ≤ g vstar * β ^ vstar * (α / β + α * β ^ vstar) := by
          calc g vstar * β ^ vstar
              = gf k (1 / r) vstar := hval.symm
            _ = α * (gf k (1 / r) (vstar - 1) + gf k (1 / r) (2 * vstar)) := hrec
            _ ≤ α * (g vstar * β ^ (vstar - 1) + g vstar * β ^ (2 * vstar)) :=
                mul_le_mul_of_nonneg_left (add_le_add hprev hdouble) hα0.le
            _ = g vstar * β ^ vstar * (α / β + α * β ^ vstar) := by
                rw [hpow1, hpow2]; ring
        have hpos : 0 < g vstar * β ^ vstar := mul_pos h0 (pow_pos hβ0 _)
        nlinarith
      · have : vstar = M - 1 := by
          have := (Finset.mem_Icc.mp hvstar_mem).1
          omega
        rw [this]
  intro v hvM
  by_cases hvk : v ≤ k
  · have hmem_v : v ∈ S := Finset.mem_Icc.mpr ⟨by omega, hvk⟩
    have hle : g v ≤ g (M - 1) := (hvstar_max v hmem_v).trans hvstar_eq
    exact (div_le_iff₀ (pow_pos hβ0 _)).mp hle
  · rw [gf_of_gt _ (by omega)]
    exact mul_nonneg (div_nonneg (gf_nonneg (by positivity) _) (pow_nonneg hβ0.le _))
      (pow_nonneg hβ0.le _)

lemma gf_one_uniform_bound {r ε : ℝ} (hr : 2 < r) (hε : 0 < ε)
    (hL : ∀ k, rate (· ≤ k) < ENNReal.ofReal (r - ε))
    (hL_pos : 0 < r - ε) :
    ∃ K M m : ℕ, ∃ β : ℝ,
      0 < β ∧ β < 1 ∧ 2 ≤ M ∧ M ≤ 2 ^ m ∧ 2 ^ m ≤ K ∧
      ((1 / r) / (1 - 1 / r)) / β + ((1 / r) / (1 - 1 / r)) * β ^ M < 1 ∧
      ∀ k, K ≤ k → gf k (1 / r) 1 < r / ε := by
  classical
  have hr_lt : ∀ k, rate (· ≤ k) < ENNReal.ofReal r := fun k =>
    (hL k).trans (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith))
  set z := 1 / r
  set α := z / (1 - z)
  have hz0 : 0 < z := by positivity
  have hz_half : z < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hr
  have h1z : 0 < 1 - z := by linarith
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by
    rw [div_lt_one h1z]
    linarith
  set β := (α + Real.sqrt α) / 2 with hβ_def
  have hα_lt_sqrt : α < Real.sqrt α := by
    have hsq : α ^ 2 < α := by nlinarith
    have := Real.sqrt_lt_sqrt (sq_nonneg α) hsq
    rwa [Real.sqrt_sq hα0.le] at this
  have hsqrt_lt_1 : Real.sqrt α < 1 := by
    have := Real.sqrt_lt_sqrt hα0.le hα1
    simpa using this
  have hα_lt_β : α < β := by linarith
  have hβ_lt_sqrt : β < Real.sqrt α := by linarith
  have hβ0 : 0 < β := by linarith
  have hβ1 : β < 1 := by linarith
  have hα_div_β : α / β < 1 := (div_lt_one hβ0).mpr hα_lt_β
  have hβ2_div_α : β ^ 2 / α < 1 := by
    rw [div_lt_one hα0]
    have hsq : β ^ 2 < (Real.sqrt α) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt hα0.le] at hsq
  have htend_M : Tendsto (fun n : ℕ => α / β + α * β ^ n) atTop (𝓝 (α / β + 0)) := by
    refine tendsto_const_nhds.add ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).const_mul α
  rw [add_zero] at htend_M
  have hev_M : ∀ᶠ n : ℕ in atTop, α / β + α * β ^ n < 1 :=
    htend_M.eventually (gt_mem_nhds hα_div_β)
  rw [Filter.eventually_atTop] at hev_M
  rcases hev_M with ⟨M₀, hM₀⟩
  set M := max M₀ 2
  have hM2 : 2 ≤ M := le_max_right _ _
  have hcontr : α / β + α * β ^ M < 1 := hM₀ M (le_max_left _ _)
  set m := M
  have hM_le_2m : M ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self)
  set δ := α ^ (m + (2 ^ m - (M - 1)))
  have hδ0 : 0 < δ := pow_pos hα0 _
  set C := α / (δ * β ^ (M - 1))
  have hC0 : 0 < C := by positivity
  have htend_K : Tendsto (fun v : ℕ => C * (β ^ 2 / α) ^ v) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hβ2_div_α).const_mul C
  have hev_K : ∀ᶠ v : ℕ in atTop, C * (β ^ 2 / α) ^ v < ε :=
    htend_K.eventually (gt_mem_nhds hε)
  rw [Filter.eventually_atTop] at hev_K
  rcases hev_K with ⟨V₀, hV₀⟩
  set K := max (2 ^ m) (2 * V₀)
  have h2m_le_K : 2 ^ m ≤ K := le_max_left _ _
  refine ⟨K, M, m, β, hβ0, hβ1, hM2, hM_le_2m, h2m_le_K, hcontr, ?_⟩
  intro k hkK
  by_contra hge
  push_neg at hge
  have hk_2m : 2 ^ m ≤ k := h2m_le_K.trans hkK
  have hk_M : M ≤ k := hM_le_2m.trans hk_2m
  have hK2 : 2 ≤ K := by
    have : 2 ≤ M := hM2
    omega
  -- Step A: lower bound gf k z 1 ≥ δ * gf k z (M - 1)
  have h_delta : δ * gf k z (M - 1) ≤ gf k z 1 := by
    have hup := gf_chain_up hr (hr_lt k) (2 ^ m - (M - 1)) (M - 1) (by omega) (by omega)
    have hadd : (M - 1) + (2 ^ m - (M - 1)) = 2 ^ m := by omega
    rw [hadd] at hup
    have hdown := gf_pow_two_ge hr (hr_lt k) m hk_2m
    calc δ * gf k z (M - 1)
        = α ^ m * (α ^ (2 ^ m - (M - 1)) * gf k z (M - 1)) := by
          dsimp [δ]; rw [pow_add]; ring
      _ ≤ α ^ m * gf k z (2 ^ m) := mul_le_mul_of_nonneg_left hup (pow_nonneg hα0.le _)
      _ ≤ gf k z 1 := hdown
  -- Step B: for all v ∈ [1, K], sum of predecessors in [1, K] is ≥ (r - ε) * gf k z v
  have hpred_bound : ∀ v ∈ Finset.Icc 1 K,
      (r - ε) * gf k z v ≤ ∑ u ∈ (Finset.Icc 1 K).filter (fun u => Edge u v), gf k z u := by
    intro v hv
    rw [Finset.mem_Icc] at hv
    have hvk : v ≤ k := hv.2.trans hkK
    have hrec := gf_rec (by linarith) (hr_lt k) hv.1 hvk
    have hfilt : (Finset.Icc 1 K).filter (fun u => Edge u v) =
        ({v, v - 1, 2 * v} : Finset ℕ).filter (fun u => 1 ≤ u ∧ u ≤ K) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hu1, huK⟩, hedge⟩
        exact ⟨(edge_iff_pred hu1 hv.1).mp hedge, hu1, huK⟩
      · rintro ⟨hmem, hu1, huK⟩
        exact ⟨⟨hu1, huK⟩, (edge_iff_pred hu1 hv.1).mpr hmem⟩
    have hsum_eq : ∑ u ∈ (Finset.Icc 1 K).filter (fun u => Edge u v), gf k z u =
        gf k z v + gf k z (v - 1) + (if 2 * v ≤ K then gf k z (2 * v) else 0) := by
      rw [hfilt]
      have h1 : v ≠ v - 1 := by omega
      have h2 : v ≠ 2 * v := by omega
      have h3 : v - 1 ≠ 2 * v := by omega
      rw [Finset.sum_filter]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h1, h2, h3,
        or_self, not_false_eq_true, Finset.sum_singleton]
      have hcond1 : 1 ≤ v ∧ v ≤ K := hv
      have hcond2 : (if 1 ≤ v - 1 ∧ v - 1 ≤ K then gf k z (v - 1) else 0) = gf k z (v - 1) := by
        by_cases hv1' : v = 1
        · subst hv1'; simp [gf_zero_left]
        · have : 1 ≤ v - 1 ∧ v - 1 ≤ K := by omega
          simp [this]
      have hcond3 : (if 1 ≤ 2 * v ∧ 2 * v ≤ K then gf k z (2 * v) else 0) =
          if 2 * v ≤ K then gf k z (2 * v) else 0 := by
        have : 1 ≤ 2 * v := by omega
        simp [this]
      rw [if_pos hcond1, hcond2, hcond3]
      ring
    rw [hsum_eq]
    have hsum_full : gf k z v + gf k z (v - 1) + gf k z (2 * v) =
        r * gf k z v - (if v = 1 then r else 0) := by
      have hr0 : r ≠ 0 := by linarith
      split_ifs at hrec ⊢
      · field_simp [hr0] at hrec ⊢; linarith
      · field_simp [hr0] at hrec ⊢; linarith
    by_cases hv1 : v = 1
    · subst hv1
      have h2K : 2 * 1 ≤ K := by omega
      rw [if_pos h2K, hsum_full, if_pos rfl]
      have : r ≤ ε * gf k z 1 := by
        have := (div_le_iff₀ hε).mp hge
        linarith
      linarith
    · rw [if_neg hv1] at hsum_full
      by_cases h2K : 2 * v ≤ K
      · rw [if_pos h2K, hsum_full]
        have hnn := gf_nonneg (k := k) (z := z) hz0.le v
        nlinarith
      · rw [if_neg h2K]
        have h2v_M : M ≤ 2 * v := by omega
        have hdecay := gf_exp_decay hr (hr_lt k) hβ0 hβ1 hM2 hk_M hcontr (2 * v) h2v_M
        have hlow := gf_chain_up hr (hr_lt k) (v - 1) 1 (le_refl 1) (by omega)
        have h1v : 1 + (v - 1) = v := by omega
        rw [h1v] at hlow
        have h2v_eps : gf k z (2 * v) ≤ ε * gf k z v := by
          have hvV0 : V₀ ≤ v := by omega
          have hC_lt : C * (β ^ 2 / α) ^ v < ε := hV₀ v hvV0
          have hstep1 : gf k z (M - 1) ≤ gf k z 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
          have hstep2 : gf k z (2 * v) ≤ (gf k z 1 / (δ * β ^ (M - 1))) * β ^ (2 * v) := by
            calc gf k z (2 * v)
                ≤ (gf k z (M - 1) / β ^ (M - 1)) * β ^ (2 * v) := hdecay
              _ ≤ ((gf k z 1 / δ) / β ^ (M - 1)) * β ^ (2 * v) :=
                  mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_right hstep1 (pow_nonneg hβ0.le _))
                    (pow_nonneg hβ0.le _)
              _ = (gf k z 1 / (δ * β ^ (M - 1))) * β ^ (2 * v) := by rw [div_div]
          have hpow_alg : (gf k z 1 / (δ * β ^ (M - 1))) * β ^ (2 * v) =
              (C * (β ^ 2 / α) ^ v) * (α ^ (v - 1) * gf k z 1) := by
            dsimp [C]
            have hpow_α : α ^ (v - 1) = α ^ v / α := by
              have : v = (v - 1) + 1 := by omega
              conv_rhs => rw [this, pow_succ]
              field_simp [hα0.ne']
            have hdiv : (β ^ 2 / α) ^ v = (β ^ 2) ^ v / α ^ v := div_pow _ _ _
            rw [hpow_α, pow_mul, hdiv]
            field_simp [hα0.ne', hδ0.ne', (pow_pos hβ0 (M - 1)).ne', (pow_pos hα0 v).ne']
          have hnn_low : 0 ≤ α ^ (v - 1) * gf k z 1 :=
            mul_nonneg (pow_nonneg hα0.le _) (gf_nonneg hz0.le 1)
          calc gf k z (2 * v)
              ≤ (C * (β ^ 2 / α) ^ v) * (α ^ (v - 1) * gf k z 1) := by
                rw [← hpow_alg]; exact hstep2
            _ ≤ ε * (α ^ (v - 1) * gf k z 1) := mul_le_mul_of_nonneg_right hC_lt.le hnn_low
            _ ≤ ε * gf k z v := mul_le_mul_of_nonneg_left hlow hε.le
        linarith
  -- Step C: induction on n for S(n) = ∑ u ∈ Icc 1 K, gf k z u * wStart K u n
  let Ssum : ℕ → ℝ := fun n => ∑ u ∈ Finset.Icc 1 K, gf k z u * (wStart K u n : ℝ)
  have hS0 : Ssum 0 = ∑ u ∈ Finset.Icc 1 K, gf k z u := by
    dsimp [Ssum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_Icc] at hu
    rw [wStart_zero K u hu.1 hu.2]
    simp
  have hS0_pos : 0 < Ssum 0 := by
    rw [hS0]
    have h1mem : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hle : gf k z 1 ≤ ∑ u ∈ Finset.Icc 1 K, gf k z u :=
      Finset.single_le_sum (fun u _ => gf_nonneg hz0.le u) h1mem
    have h1pos : 0 < gf k z 1 := lt_of_lt_of_le (by positivity) hge
    linarith
  have hS_ind : ∀ n, (r - ε) ^ n * Ssum 0 ≤ Ssum n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : (r - ε) * Ssum n ≤ Ssum (n + 1) := by
        calc (r - ε) * Ssum n
            = ∑ v ∈ Finset.Icc 1 K, ((r - ε) * gf k z v) * (wStart K v n : ℝ) := by
              dsimp [Ssum]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => by ring
          _ ≤ ∑ v ∈ Finset.Icc 1 K,
                (∑ u ∈ (Finset.Icc 1 K).filter (fun u => Edge u v), gf k z u) *
                  (wStart K v n : ℝ) := by
              refine Finset.sum_le_sum fun v hv => ?_
              exact mul_le_mul_of_nonneg_right (hpred_bound v hv) (Nat.cast_nonneg _)
          _ = ∑ v ∈ Finset.Icc 1 K, ∑ u ∈ Finset.Icc 1 K,
                if Edge u v then gf k z u * (wStart K v n : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_filter, Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
          _ = ∑ u ∈ Finset.Icc 1 K, ∑ v ∈ Finset.Icc 1 K,
                if Edge u v then gf k z u * (wStart K v n : ℝ) else 0 :=
              Finset.sum_comm
          _ = Ssum (n + 1) := by
              dsimp [Ssum]
              refine Finset.sum_congr rfl fun u hu => ?_
              rw [Finset.mem_Icc] at hu
              rw [wStart_succ hu.1 hu.2, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
      calc (r - ε) ^ (n + 1) * Ssum 0
          = (r - ε) * ((r - ε) ^ n * Ssum 0) := by rw [pow_succ']; ring
        _ ≤ (r - ε) * Ssum n := mul_le_mul_of_nonneg_left ih hL_pos.le
        _ ≤ Ssum (n + 1) := hstep
  have hS_upper : ∀ n, Ssum n ≤ (walkCount (· ≤ K) (n + (K - 1)) : ℝ) * Ssum 0 := by
    intro n
    rw [hS0, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [Finset.mem_Icc] at hu
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (wStart_le_walkCount_shift hu.1 hu.2)) (gf_nonneg hz0.le u)
  have hwalk_ge : ∀ n, (r - ε) ^ n ≤ (walkCount (· ≤ K) (n + (K - 1)) : ℝ) := by
    intro n
    have h1 := (hS_ind n).trans (hS_upper n)
    exact le_of_mul_le_mul_right h1 hS0_pos
  have hev_ge : ∀ᶠ m : ℕ in atTop,
      ((r - ε) ^ (K - 1))⁻¹ * (r - ε) ^ m ≤ (walkCount (· ≤ K) m : ℝ) := by
    filter_upwards [eventually_ge_atTop (K - 1)] with m hm
    have h1 := hwalk_ge (m - (K - 1))
    have hm_eq : m - (K - 1) + (K - 1) = m := by omega
    rw [hm_eq] at h1
    have hpow : ((r - ε) ^ (K - 1))⁻¹ * (r - ε) ^ m = (r - ε) ^ (m - (K - 1)) := by
      have : (r - ε) ^ m = (r - ε) ^ (K - 1) * (r - ε) ^ (m - (K - 1)) := by
        rw [← pow_add, Nat.add_sub_of_le hm]
      rw [this, inv_mul_cancel_left₀ (pow_pos hL_pos _).ne']
    rw [hpow]
    exact h1
  have hrate_ge := le_limsup_rpow_of_eventually_ge hL_pos
    (inv_pos.mpr (pow_pos hL_pos (K - 1))) hev_ge
  exact not_lt_of_ge hrate_ge (hL K)

lemma rate_all_le_iSup : rate (fun _ => True) ≤ ⨆ k, rate (· ≤ k) := by
  set L := ⨆ k, rate (· ≤ k)
  have hL_ge2 : (2 : ℝ≥0∞) ≤ L := two_le_rate_two.trans (le_iSup (fun k => rate (· ≤ k)) 2)
  have hL_le3 : L ≤ 3 := iSup_le (fun k => (rate_le_all k).trans rate_all_le_three)
  have hL_top : L ≠ ⊤ := ne_top_of_le_ne_top (by simp) hL_le3
  have hL_real_ge2 : 2 ≤ L.toReal := by
    have := ENNReal.toReal_mono hL_top hL_ge2
    simpa using this
  -- Suffices to show rate (fun _ => True) ≤ ENNReal.ofReal r for every r > L.toReal
  have h_all_r : ∀ r : ℝ, L.toReal < r → rate (fun _ => True) ≤ ENNReal.ofReal r := by
    intro r hrL
    have hr2 : 2 < r := by linarith
    set ε := (r - L.toReal) / 2 with hε_def
    have hε : 0 < ε := by linarith
    have hL_pos : 0 < r - ε := by linarith
    have hL_lt : ∀ k, rate (· ≤ k) < ENNReal.ofReal (r - ε) := by
      intro k
      calc rate (· ≤ k) ≤ L := le_iSup (fun j => rate (· ≤ j)) k
        _ = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hL_top).symm
        _ < ENNReal.ofReal (r - ε) := ENNReal.ofReal_lt_ofReal_iff hL_pos |>.mpr (by linarith)
    have hr_lt : ∀ k, rate (· ≤ k) < ENNReal.ofReal r := fun k =>
      (hL_lt k).trans (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith))
    obtain ⟨K, M, m, β, hβ0, hβ1, hM2, hM_le_2m, h2m_le_K, hcontr, hgf1⟩ :=
      gf_one_uniform_bound hr2 hε hL_lt hL_pos
    set z := 1 / r
    set α := z / (1 - z)
    have hz0 : 0 < z := by positivity
    have h1z : 0 < 1 - z := by
      have : z < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hr2
      linarith
    have hα0 : 0 < α := by positivity
    have hα1 : α < 1 := by
      rw [div_lt_one h1z]
      have : z < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hr2
      linarith
    -- Uniform bound on ∑_{v=1}^k gf k z v for all k ≥ K
    set A₁ : ℝ := (M - 1 : ℕ) * (1 / α ^ (m + 2 ^ m))
    set A₂ : ℝ := (1 / (α ^ (m + (2 ^ m - (M - 1))) * β ^ (M - 1))) * (1 / (1 - β))
    set B : ℝ := (r / ε) * (A₁ + A₂) + 1
    have hB0 : 0 < B := by positivity
    have hG_bound : ∀ k, K ≤ k →
        ∑ v ∈ Finset.Icc 1 k, gf k z v ≤ B := by
      intro k hkK
      have hk_2m : 2 ^ m ≤ k := h2m_le_K.trans hkK
      have hk_M : M ≤ k := hM_le_2m.trans hk_2m
      have hf1 : gf k z 1 ≤ r / ε := (hgf1 k hkK).le
      have hsplit : Finset.Icc 1 k = Finset.Icc 1 (M - 1) ∪ Finset.Icc M k := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (M - 1)) (Finset.Icc M k) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        rw [Finset.mem_Icc] at h1 h2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hsum1 : ∑ v ∈ Finset.Icc 1 (M - 1), gf k z v ≤ (r / ε) * A₁ := by
        have hle_each : ∀ v ∈ Finset.Icc 1 (M - 1),
            gf k z v ≤ (r / ε) * (1 / α ^ (m + 2 ^ m)) := by
          intro v hv
          rw [Finset.mem_Icc] at hv
          have hup := gf_chain_up hr2 (hr_lt k) (2 ^ m - v) v hv.1 (by omega)
          have hadd : v + (2 ^ m - v) = 2 ^ m := by omega
          rw [hadd] at hup
          have hdown := gf_pow_two_ge hr2 (hr_lt k) m hk_2m
          have hpow_le : α ^ (m + 2 ^ m) ≤ α ^ (m + (2 ^ m - v)) :=
            pow_le_pow_of_le_one hα0.le hα1.le (by omega)
          have hprod : α ^ (m + 2 ^ m) * gf k z v ≤ gf k z 1 := by
            calc α ^ (m + 2 ^ m) * gf k z v
                ≤ α ^ (m + (2 ^ m - v)) * gf k z v :=
                  mul_le_mul_of_nonneg_right hpow_le (gf_nonneg hz0.le v)
              _ = α ^ m * (α ^ (2 ^ m - v) * gf k z v) := by rw [pow_add]; ring
              _ ≤ α ^ m * gf k z (2 ^ m) :=
                  mul_le_mul_of_nonneg_left hup (pow_nonneg hα0.le _)
              _ ≤ gf k z 1 := hdown
          have hpos_p : 0 < α ^ (m + 2 ^ m) := pow_pos hα0 _
          calc gf k z v
              ≤ gf k z 1 / α ^ (m + 2 ^ m) := (le_div_iff₀ hpos_p).mpr (by linarith)
            _ ≤ (r / ε) / α ^ (m + 2 ^ m) := div_le_div_of_nonneg_right hf1 hpos_p.le
            _ = (r / ε) * (1 / α ^ (m + 2 ^ m)) := by ring
        calc ∑ v ∈ Finset.Icc 1 (M - 1), gf k z v
            ≤ ∑ _v ∈ Finset.Icc 1 (M - 1), (r / ε) * (1 / α ^ (m + 2 ^ m)) :=
              Finset.sum_le_sum hle_each
          _ = (M - 1 : ℕ) * ((r / ε) * (1 / α ^ (m + 2 ^ m))) := by
              simp [Nat.card_Icc]
          _ = (r / ε) * A₁ := by dsimp [A₁]; ring
      have hsum2 : ∑ v ∈ Finset.Icc M k, gf k z v ≤ (r / ε) * A₂ := by
        have hup := gf_chain_up hr2 (hr_lt k) (2 ^ m - (M - 1)) (M - 1) (by omega) (by omega)
        have hadd : (M - 1) + (2 ^ m - (M - 1)) = 2 ^ m := by omega
        rw [hadd] at hup
        have hdown := gf_pow_two_ge hr2 (hr_lt k) m hk_2m
        set δ := α ^ (m + (2 ^ m - (M - 1)))
        have hδ0 : 0 < δ := pow_pos hα0 _
        have hM1 : gf k z (M - 1) ≤ (r / ε) / δ := by
          have : δ * gf k z (M - 1) ≤ gf k z 1 := by
            calc δ * gf k z (M - 1)
                = α ^ m * (α ^ (2 ^ m - (M - 1)) * gf k z (M - 1)) := by
                  dsimp [δ]; rw [pow_add]; ring
              _ ≤ α ^ m * gf k z (2 ^ m) :=
                  mul_le_mul_of_nonneg_left hup (pow_nonneg hα0.le _)
              _ ≤ gf k z 1 := hdown
          exact (le_div_iff₀ hδ0).mpr (by linarith)
        have hle_each : ∀ v ∈ Finset.Icc M k,
            gf k z v ≤ ((r / ε) / (δ * β ^ (M - 1))) * β ^ v := by
          intro v hv
          rw [Finset.mem_Icc] at hv
          have hdec := gf_exp_decay hr2 (hr_lt k) hβ0 hβ1 hM2 hk_M hcontr v hv.1
          calc gf k z v
              ≤ (gf k z (M - 1) / β ^ (M - 1)) * β ^ v := hdec
            _ ≤ (((r / ε) / δ) / β ^ (M - 1)) * β ^ v :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right hM1 (pow_nonneg hβ0.le _))
                  (pow_nonneg hβ0.le _)
            _ = ((r / ε) / (δ * β ^ (M - 1))) * β ^ v := by rw [div_div]
        have hgeom_sum : ∑ v ∈ Finset.Icc M k, β ^ v ≤ 1 / (1 - β) := by
          have hsub : Finset.Icc M k ⊆ Finset.range (k + 1) := by
            intro v hv
            rw [Finset.mem_Icc] at hv
            rw [Finset.mem_range]
            omega
          calc ∑ v ∈ Finset.Icc M k, β ^ v
              ≤ ∑ v ∈ Finset.range (k + 1), β ^ v :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hβ0.le _)
            _ = (1 - β ^ (k + 1)) / (1 - β) := by
                rw [geom_sum_eq hβ1.ne]
                have hne1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1.ne
                have hne2 : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
                field_simp [hne1, hne2]
                ring
            _ ≤ 1 / (1 - β) := by
                apply div_le_div_of_nonneg_right _ (by linarith)
                have := pow_nonneg hβ0.le (k + 1)
                linarith
        calc ∑ v ∈ Finset.Icc M k, gf k z v
            ≤ ∑ v ∈ Finset.Icc M k, ((r / ε) / (δ * β ^ (M - 1))) * β ^ v :=
              Finset.sum_le_sum hle_each
          _ = ((r / ε) / (δ * β ^ (M - 1))) * ∑ v ∈ Finset.Icc M k, β ^ v := by
              rw [Finset.mul_sum]
          _ ≤ ((r / ε) / (δ * β ^ (M - 1))) * (1 / (1 - β)) :=
              mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
          _ = (r / ε) * A₂ := by dsimp [A₂, δ]; ring
      dsimp [B]
      linarith
    have hev_le : ∀ᶠ n : ℕ in atTop, (walkCount (fun _ => True) n : ℝ) ≤ B * r ^ n := by
      filter_upwards [eventually_ge_atTop K] with n hn
      have hk : K ≤ n + 1 := by omega
      have htsum_eq : ∑ v ∈ Finset.Icc 1 (n + 1), gf (n + 1) z v =
          ∑' m : ℕ, (walkCount (· ≤ n + 1) m : ℝ) * z ^ m := by
        unfold gf
        rw [← Summable.tsum_finsetSum (fun v _ => summable_gf (by linarith) (hr_lt (n + 1)) v)]
        congr 1
        ext m
        rw [walkCount_eq_sum_wEnd (n + 1) m, Nat.cast_sum, Finset.sum_mul]
      have hterm_le : (walkCount (· ≤ n + 1) n : ℝ) * z ^ n ≤
          ∑' m : ℕ, (walkCount (· ≤ n + 1) m : ℝ) * z ^ m :=
        Summable.le_tsum (summable_walkCount_of_rate_lt (by linarith) (hr_lt (n + 1))) n
          (fun _ _ => by positivity)
      have hbound_n : (walkCount (fun _ => True) n : ℝ) * z ^ n ≤ B := by
        rw [← walkCount_eq_all_of_le (le_refl (n + 1))]
        exact hterm_le.trans (htsum_eq ▸ hG_bound (n + 1) hk)
      have hrn : 0 < r ^ n := pow_pos (by linarith) n
      have hzn : z ^ n = (r ^ n)⁻¹ := by
        dsimp [z]
        rw [one_div, inv_pow]
      rw [hzn] at hbound_n
      calc (walkCount (fun _ => True) n : ℝ)
          = (walkCount (fun _ => True) n : ℝ) * (r ^ n)⁻¹ * r ^ n := by
            rw [mul_assoc, inv_mul_cancel₀ hrn.ne', mul_one]
        _ ≤ B * r ^ n := mul_le_mul_of_nonneg_right hbound_n hrn.le
    exact limsup_rpow_le_of_eventually_le (by linarith) hB0 hev_le
  by_contra hnot
  push_neg at hnot
  have htop_all : rate (fun _ => True) ≠ ⊤ := ne_top_of_le_ne_top (by simp) rate_all_le_three
  have hlt_real : L.toReal < (rate (fun _ => True)).toReal :=
    ENNReal.toReal_strict_mono htop_all hnot
  set r := (L.toReal + (rate (fun _ => True)).toReal) / 2 with hr_def
  have hle := h_all_r r (by linarith)
  have hle_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (by linarith)] at hle_real
  linarith

end OMA.P_mo_498104

theorem OMA.solution : type_of% @OMA.S_mo_498104.main := by
  have h_eq : (⨆ k : ℕ, OMA.P_mo_498104.rate (· ≤ k)) = OMA.P_mo_498104.rate (fun _ => True) :=
    le_antisymm (iSup_le OMA.P_mo_498104.rate_le_all) OMA.P_mo_498104.rate_all_le_iSup
  change Tendsto (fun k => OMA.P_mo_498104.rate (· ≤ k)) atTop
    (𝓝 (OMA.P_mo_498104.rate (fun _ => True)))
  rw [← h_eq]
  exact tendsto_atTop_iSup OMA.P_mo_498104.rate_mono
