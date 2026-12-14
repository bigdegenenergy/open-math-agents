import OMAStatements.S_mo_304564

open OMA.S_mo_304564

namespace OMA.P_mo_304564

lemma lang (l : List Segment) :
    IsLanglandsOrdered l ↔ l.Pairwise (fun a b => ¬ Precedes a b) := by
  induction l <;> simp [IsLanglandsOrdered, List.pairwise_cons, *]

lemma zel (l : List Segment) :
    IsZelevinskyOrdered l ↔ l.Pairwise (fun a b => ¬ Precedes b a) := by
  induction l <;> simp [IsZelevinskyOrdered, List.pairwise_cons, *]

@[simp] lemma insert_mem (x a : Segment) (l : List Segment) :
    x ∈ insertSeg a l ↔ x = a ∨ x ∈ l := by
  induction l with
  | nil => simp [insertSeg]
  | cons b l ih => by_cases h : segGe a b <;> simp [insertSeg, h, ih, or_left_comm]

lemma insert_order (a : Segment) (l : List Segment)
    (h : l.Pairwise (fun x y : Segment => y.stop ≤ x.stop)) :
    (insertSeg a l).Pairwise (fun x y : Segment => y.stop ≤ x.stop) := by
  induction l with
  | nil => simp [insertSeg]
  | cons b l ih =>
    rw [List.pairwise_cons] at h
    by_cases hab : segGe a b
    · rw [insertSeg, if_pos hab, List.pairwise_cons]
      simp only [List.mem_cons]
      have hs : b.stop ≤ a.stop := by
        unfold segGe at hab
        have hh := of_decide_eq_true hab
        omega
      exact ⟨fun x hx => hx.elim (fun he => he ▸ hs) (fun hm => Int.le_trans (h.1 x hm) hs), List.pairwise_cons.mpr h⟩
    · rw [insertSeg, if_neg hab, List.pairwise_cons]
      simp only [insert_mem]
      have hs : a.stop ≤ b.stop := by
        apply Classical.byContradiction
        intro hh
        exact hab (decide_eq_true (Or.inl (by omega)))
      exact ⟨fun x hx => hx.elim (fun he => he ▸ hs) (h.1 x), ih h.2⟩

lemma insert_content (a : Segment) (l : List Segment) (x : Int) :
    msegContent (insertSeg a l) x = segCount a x + msegContent l x := by
  induction l with
  | nil => rfl
  | cons b l ih => by_cases h : segGe a b <;> simp [insertSeg, h, msegContent, ih] <;> omega

lemma sort_facts (l : List Segment) :
    (sortLanglands l).Pairwise (fun x y : Segment => y.stop ≤ x.stop) ∧
      ∀ x, msegContent (sortLanglands l) x = msegContent l x := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ => rfl⟩
  | cons a l ih =>
    exact ⟨insert_order a _ ih.1, fun x => by simp [sortLanglands, insert_content, ih.2, msegContent]⟩

lemma pick_facts (e : Int) (b : Option Int) (l : List Segment) :
    match pickMaxStart e b l with
    | none => ∀ a ∈ l, isEligible e b a = false
    | some (a, r) => a.stop = e ∧
      msegWeight l = segLen a + msegWeight r ∧
      ∀ x, msegContent l x = segCount a x + msegContent r x := by
  induction l with
  | nil => simp [pickMaxStart]
  | cons a l ih =>
    cases hp : pickMaxStart e b l with
    | none =>
      cases ha : isEligible e b a <;> simp_all [pickMaxStart, msegWeight, msegContent]
      exact (Bool.and_eq_true_iff.mp ha).1 |> of_decide_eq_true
    | some p =>
      obtain ⟨c, r⟩ := p
      simp only [hp] at ih
      cases ha : isEligible e b a <;> simp only [pickMaxStart, hp, ha, Bool.false_eq_true, if_false, if_true]
      · exact ⟨ih.1, by simp [msegWeight, ih.2.1]; omega,
          fun x => by simp [msegContent, ih.2.2]; omega⟩
      · by_cases hc : c.start < a.start <;> simp only [hc, if_true, if_false]
        · exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp ha).1, rfl, fun _ => rfl⟩
        · exact ⟨ih.1, by simp [msegWeight, ih.2.1]; omega,
            fun x => by simp [msegContent, ih.2.2]; omega⟩

lemma max_mem (acc : Int) (l : List Segment) :
    maxStopAux acc l = acc ∨ ∃ a ∈ l, a.stop = maxStopAux acc l := by
  induction l generalizing acc with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    unfold maxStopAux
    split
    · rcases ih a.stop with h | ⟨c, hc, he⟩
      · exact Or.inr ⟨a, by simp, h.symm⟩
      · exact Or.inr ⟨c, by simp [hc], he⟩
    · rcases ih acc with h | ⟨c, hc, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨c, by simp [hc], he⟩

lemma max_pick (l : List Segment) (h : l ≠ []) :
    pickMaxStart (maxStop l h) none l ≠ none := by
  cases l with
  | nil => contradiction
  | cons a l =>
    intro hp
    have hf := pick_facts (maxStop (a :: l) h) none (a :: l)
    rw [hp] at hf
    change ∀ c ∈ a :: l, isEligible (maxStopAux a.stop l) none c = false at hf
    rcases max_mem a.stop l with he | ⟨c, hc, he⟩
    · simpa [isEligible, he] using hf a (by simp)
    · simpa [isEligible, he] using hf c (by simp [hc])

lemma trunc_facts (a : Segment) (l : List Segment) :
    msegWeight (truncateRight a l) + 1 = segLen a + msegWeight l ∧
    ∀ x, msegContent (truncateRight a l) x + (if x = a.stop then 1 else 0) =
      segCount a x + msegContent l x := by
  have ha := a.le
  unfold truncateRight
  split <;> constructor
  · simp [msegWeight, segLen]; omega
  · intro x
    simp only [msegContent, segCount]
    split <;> split <;> split <;> omega
  · simp [segLen]; omega
  · intro x
    unfold segCount
    split <;> split <;> omega

lemma chain_facts (f : Nat) (e : Int) (b : Option Int) (l : List Segment) :
    let r := mwChainAux f e b l
    msegWeight l = r.1 + msegWeight r.2 ∧
      ∀ x, msegContent l x =
        (if e - (r.1 : Int) < x ∧ x ≤ e then 1 else 0) + msegContent r.2 x := by
  induction f generalizing e b l with
  | zero => simp [mwChainAux]
  | succ f ih =>
    cases hp : pickMaxStart e b l with
    | none => simp [mwChainAux, hp]
    | some p =>
      obtain ⟨a, t⟩ := p
      have h := pick_facts e b l
      simp only [hp] at h
      have ht := trunc_facts a t
      have hr := ih (e - 1) (some a.start) (truncateRight a t)
      dsimp only at hr
      simp only [mwChainAux, hp]
      refine ⟨by omega, fun x => ?_⟩
      have hc := h.2.2 x
      have ht' := ht.2 x
      have hr' := hr.2 x
      rw [h.1] at ht'
      split at hr' <;> split at ht' <;> split <;> omega

lemma chain_pos (e : Int) (l : List Segment) (n : Nat)
    (h : pickMaxStart e none l ≠ none) : (mwChainAux (n + 1) e none l).1 ≠ 0 := by
  cases hp : pickMaxStart e none l with
  | none => contradiction
  | some p => obtain ⟨a, r⟩ := p; simp [mwChainAux, hp]

lemma dual_step (f k : Nat) (l t : List Segment) (hl : l ≠ [])
    (hc : mwChainAux (msegWeight l) (maxStop l hl) none l = (k + 1, t)) :
    mwDualAux (f + 1) l =
      ⟨maxStop l hl - (k : Int), maxStop l hl, by omega⟩ :: mwDualAux f t := by
  have hf := congrArg Prod.fst hc
  have ht := congrArg Prod.snd hc
  simp only [Prod.fst, Prod.snd] at hf ht
  simp only [mwDualAux, hl, dite_false]
  split
  · rename_i hz
    rw [hf] at hz
    omega
  · rename_i j hj
    rw [hf] at hj
    cases Nat.succ.inj hj
    rw [ht]

lemma dual_facts (f : Nat) (l : List Segment) (hf : msegWeight l ≤ f) :
    (∀ x, msegContent (mwDualAux f l) x = msegContent l x) ∧
      msegWeight (mwDualAux f l) = msegWeight l := by
  induction f generalizing l with
  | zero =>
    cases l with
    | nil => exact ⟨fun _ => rfl, rfl⟩
    | cons a l => simp [msegWeight, segLen] at hf
  | succ f ih =>
    by_cases hl : l = []
    · subst l; simp [mwDualAux]
    · have hw : 0 < msegWeight l := by cases l <;> simp_all [msegWeight, segLen] <;> omega
      let e := maxStop l hl
      let r := mwChainAux (msegWeight l) e none l
      have hr := chain_facts (msegWeight l) e none l
      change msegWeight l = r.1 + msegWeight r.2 ∧ _ at hr
      have hp : r.1 ≠ 0 := by
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
        dsimp [r]; rw [hn]; exact chain_pos e l n (max_pick l hl)
      have hi := ih r.2 (by omega)
      have ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp
      have hpair : mwChainAux (msegWeight l) (maxStop l hl) none l = (k + 1, r.2) :=
        Prod.ext hk rfl
      rw [dual_step f k l r.2 hl hpair]
      refine ⟨fun x => ?_, ?_⟩
      · rw [msegContent, hi.1]
        have hx := hr.2 x
        change msegContent l x = (if e - (r.1 : Int) < x ∧ x ≤ e then 1 else 0) + msegContent r.2 x at hx
        rw [hk] at hx
        simp only [segCount]
        split at hx <;> split <;> omega
      · rw [msegWeight, hi.2]
        simp only [segLen]
        omega

def point (b : Int) : Segment := ⟨b, b, Int.le_refl b⟩

lemma single_aux (d f : Nat) (b : Int) (hf : d < f) :
    mwDualAux f [⟨b - (d : Int), b, by omega⟩] = singletonChainAux b d := by
  induction d generalizing f b with
  | zero =>
    cases f with
    | zero => omega
    | succ f =>
      have hh : mwDualAux f [] = [] := by cases f <;> simp [mwDualAux]
      have hn : [point b] ≠ [] := List.cons_ne_nil _ _
      have hw : msegWeight [point b] = 1 := by simp [point, msegWeight, segLen]
      have hc : mwChainAux (msegWeight [point b]) (maxStop [point b] hn) none [point b] =
          (0 + 1, []) := by
        rw [hw]
        change mwChainAux 1 b none [point b] = _
        simp [mwChainAux, pickMaxStart, isEligible, truncateRight, point]
      have he : b - (0 : Int) = b := by omega
      simpa [point, singletonChainAux, maxStop, maxStopAux, hh, he] using
        dual_step f 0 [point b] [] hn hc
  | succ d ih =>
    cases f with
    | zero => omega
    | succ f =>
      let a : Segment := ⟨b - ((d + 1 : Nat) : Int), b, by omega⟩
      let t : Segment := ⟨a.start, b - 1, by dsimp [a]; omega⟩
      have hs : a.start < a.stop := by dsimp [a]; omega
      have ht : truncateRight a [] = [t] := by unfold truncateRight; rw [dif_pos hs]
      have hw : msegWeight [a] = d + 2 := by simp [msegWeight, segLen, a]; omega
      have hc : mwChainAux (d + 2) b none [a] = (1, [t]) := by
        have hp : pickMaxStart b none [a] = some (a, []) := by
          simp [pickMaxStart, isEligible, a]
        have hn : pickMaxStart (b - 1) (some a.start) [t] = none := by
          simp [pickMaxStart, isEligible, t]
        rw [mwChainAux, hp]
        simp only [ht, mwChainAux, hn]
      change mwDualAux (f + 1) [a] = _
      have hn : [a] ≠ [] := List.cons_ne_nil _ _
      have hc' : mwChainAux (msegWeight [a]) (maxStop [a] hn) none [a] = (0 + 1, [t]) := by
        rw [hw]
        exact hc
      rw [dual_step f 0 [a] [t] hn hc']
      have hs' : a.start = b - 1 - (d : Int) := by dsimp [a]; omega
      have he : t = ⟨b - 1 - (d : Int), b - 1, by omega⟩ := by
        simp [t, hs']
      have hd : d < f := Nat.lt_of_succ_lt_succ hf
      simp [he, ih f (b - 1) hd, singletonChainAux, maxStop, maxStopAux, a]

lemma chain_max (d : Nat) (b acc : Int) (h : b ≤ acc) :
    maxStopAux acc (singletonChainAux b d) = acc := by
  induction d generalizing b with
  | zero => simp [singletonChainAux, maxStopAux, show ¬ acc < b by omega]
  | succ d ih =>
    simp [singletonChainAux, maxStopAux, show ¬ acc < b by omega, ih (b - 1) (by omega)]

lemma chain_weight (d : Nat) (b : Int) : msegWeight (singletonChainAux b d) = d + 1 := by
  induction d generalizing b <;> simp [singletonChainAux, msegWeight, segLen, *] <;> omega

lemma chain_pick_none (d : Nat) (b e : Int) (h : b < e) (bound : Option Int) :
    pickMaxStart e bound (singletonChainAux b d) = none := by
  induction d generalizing b with
  | zero => simp [singletonChainAux, pickMaxStart, isEligible, show b ≠ e by omega]
  | succ d ih =>
    simp [singletonChainAux, pickMaxStart, isEligible, show b ≠ e by omega, ih (b - 1) (by omega)]

lemma chain_run (d : Nat) (b : Int) (bound : Option Int)
    (h : bound = none ∨ bound = some (b + 1)) :
    mwChainAux (d + 1) b bound (singletonChainAux b d) = (d + 1, []) := by
  have hlt (x : Int) : x < x + 1 := by omega
  induction d generalizing b bound with
  | zero =>
    rcases h with h | h <;> subst bound <;>
      simp [singletonChainAux, mwChainAux, pickMaxStart, isEligible, truncateRight, hlt]
  | succ d ih =>
    have ht := ih (b - 1) (some b) (Or.inr (by congr 1; omega))
    have hn := chain_pick_none d (b - 1) b (by omega) bound
    change mwChainAux (d + 2) b bound (point b :: singletonChainAux (b - 1) d) = _
    have hp : pickMaxStart b bound
        (point b :: singletonChainAux (b - 1) d) =
          some (point b, singletonChainAux (b - 1) d) := by
      rw [pickMaxStart, hn]
      rcases h with h | h <;> subst bound <;> simp [isEligible, point, hlt]
    rw [mwChainAux, hp]
    simpa [truncateRight, point] using congrArg (fun r : Nat × List Segment => (r.1 + 1, r.2)) ht

lemma chain_dual (d : Nat) (b : Int) :
    mwDual (singletonChainAux b d) = [⟨b - (d : Int), b, by omega⟩] := by
  have hn : singletonChainAux b d ≠ [] := by cases d <;> simp [singletonChainAux]
  have he : maxStop (singletonChainAux b d) hn = b := by
    cases d with
    | zero => rfl
    | succ d => exact chain_max d (b - 1) b (by omega)
  have hnil : mwDualAux d [] = [] := by cases d <;> simp [mwDualAux]
  unfold mwDual
  conv => lhs; arg 1; rw [chain_weight]
  have hc : mwChainAux (msegWeight (singletonChainAux b d))
      (maxStop (singletonChainAux b d) hn) none (singletonChainAux b d) = (d + 1, []) := by
    rw [chain_weight, he]
    exact chain_run d b none (Or.inl rfl)
  rw [dual_step d d _ [] hn hc, hnil]
  exact congrArg (fun x : Int => [Segment.mk (x - (d : Int)) x (by omega)]) he

end OMA.P_mo_304564

open OMA.P_mo_304564

theorem OMA.solution : type_of% @OMA.S_mo_304564.main := by
  refine ⟨⟨fun a h => Int.lt_irrefl _ h.1, fun a b h h' => ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have h₁ := h.1
    have h₂ := h'.1
    omega
  · intro l
    rw [lang, zel, List.pairwise_reverse]
  · intro l
    exact ⟨(lang _).2 ((sort_facts l).1.imp (fun h hp => by have hh := hp.2.2; omega)),
      (sort_facts l).2⟩
  · intro l
    exact dual_facts _ l (Nat.le_refl _)
  · intro a
    let d := (a.stop - a.start).toNat
    have ha := a.le
    have he : a = ⟨a.stop - (d : Int), a.stop, by omega⟩ := by
      cases a
      congr 1
      dsimp [d]
      omega
    have hw : msegWeight [a] = d + 1 := rfl
    have h₁ : mwDual [a] = singletonChain a.start a.stop a.le := by
      change mwDualAux (msegWeight [a]) [a] = singletonChainAux a.stop d
      rw [hw]
      exact (congrArg (fun s => mwDualAux (d + 1) [s]) he).trans
        (single_aux d (d + 1) a.stop (by omega))
    have h₂ : mwDual (singletonChain a.start a.stop a.le) = [a] :=
      (chain_dual d a.stop).trans (congrArg List.singleton he.symm)
    exact ⟨h₁, h₂, h₁ ▸ h₂⟩
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | decide +kernel | (simp [Precedes, IsLanglandsOrdered, IsZelevinskyOrdered] <;> omega)
