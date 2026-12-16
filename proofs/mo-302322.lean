import OMAStatements.S_mo_302322

open OMA.S_mo_302322

namespace OMA.P_mo_302322

lemma neg_add {E : Type} (S : ExpSpec E) (a : E) : S.add (S.neg a) a = S.zero := by
  rw [S.add_comm, S.add_neg]

lemma add_neg_cancel_right {E : Type} (S : ExpSpec E) (a b : E) :
    S.add (S.add a b) (S.neg b) = a := by
  rw [S.add_assoc, S.add_neg, S.add_zero]

lemma neg_add_cancel_right {E : Type} (S : ExpSpec E) (a b : E) :
    S.add (S.add a (S.neg b)) b = a := by
  rw [S.add_assoc, neg_add S b, S.add_zero]

lemma scaleNat_add {E : Type} (S : ExpSpec E) (m n : Nat) (e : E) :
    S.scaleNat (m + n) e = S.add (S.scaleNat m e) (S.scaleNat n e) := by
  induction m with
  | zero => rw [Nat.zero_add, ExpSpec.scaleNat, S.zero_add]
  | succ m ih => rw [Nat.succ_add, ExpSpec.scaleNat, ExpSpec.scaleNat, ih, S.add_assoc]

lemma lt_ne {E : Type} (S : ExpSpec E) {a b : E} (h : S.lt a b) : a ≠ b := by
  intro heq
  subst heq
  exact S.lt_irrefl a h

lemma lt_asymm {E : Type} (S : ExpSpec E) {a b : E} (h : S.lt a b) : ¬ S.lt b a := by
  intro hba
  exact S.lt_irrefl a (S.lt_trans a b a h hba)

lemma perm_refl {α : Type} (l : List α) : Perm l l := by
  induction l with
  | nil => exact Perm.nil
  | cons x _ ih => exact Perm.cons x ih

lemma perm_symm {α : Type} {l₁ l₂ : List α} (h : Perm l₁ l₂) : Perm l₂ l₁ := by
  induction h with
  | nil => exact Perm.nil
  | cons x _ ih => exact Perm.cons x ih
  | swap x y l => exact Perm.swap y x l
  | trans _ _ ih₁ ih₂ => exact Perm.trans ih₂ ih₁

lemma perm_append_left {α : Type} (l : List α) {l₁ l₂ : List α} (h : Perm l₁ l₂) :
    Perm (l ++ l₁) (l ++ l₂) := by
  induction l with
  | nil => exact h
  | cons x _ ih => exact Perm.cons x ih

lemma perm_cons_append_middle {α : Type} (a : α) (l₁ l₂ : List α) :
    Perm (a :: (l₁ ++ l₂)) (l₁ ++ a :: l₂) := by
  induction l₁ with
  | nil => exact perm_refl (a :: l₂)
  | cons x xs ih =>
      exact Perm.trans (Perm.swap x a (xs ++ l₂)) (Perm.cons x ih)

lemma perm_filter {α : Type} (p : α → Bool) {l₁ l₂ : List α} (h : Perm l₁ l₂) :
    Perm (l₁.filter p) (l₂.filter p) := by
  induction h with
  | nil => exact Perm.nil
  | cons x _ ih =>
      simp only [List.filter_cons]
      cases p x
      · exact ih
      · exact Perm.cons x ih
  | swap x y l =>
      simp only [List.filter_cons]
      cases p x <;> cases p y
      · exact perm_refl _
      · exact perm_refl _
      · exact perm_refl _
      · exact Perm.swap x y (l.filter p)
  | trans _ _ ih₁ ih₂ => exact Perm.trans ih₁ ih₂

lemma perm_map {α β : Type} (f : α → β) {l₁ l₂ : List α} (h : Perm l₁ l₂) :
    Perm (l₁.map f) (l₂.map f) := by
  induction h with
  | nil => exact Perm.nil
  | cons x _ ih => exact Perm.cons (f x) ih
  | swap x y l => exact Perm.swap (f x) (f y) (l.map f)
  | trans _ _ ih₁ ih₂ => exact Perm.trans ih₁ ih₂

lemma mset_append_nil_right {α : Type} (m : MSet α) :
    MSet.append m (MSet.ofList []) = m := by
  induction m using Quot.ind with
  | _ l =>
      change MSet.ofList (l ++ []) = MSet.ofList l
      rw [List.append_nil]

lemma listSumExp_append {α E : Type} (S : ExpSpec E) (f : α → E) (l₁ l₂ : List α) :
    listSumExp S f (l₁ ++ l₂) = S.add (listSumExp S f l₁) (listSumExp S f l₂) := by
  induction l₁ with
  | nil => rw [List.nil_append, listSumExp, S.zero_add]
  | cons x xs ih => rw [List.cons_append, listSumExp, listSumExp, ih, S.add_assoc]

lemma mset_sumExp_append {α E : Type} (S : ExpSpec E) (f : α → E) (m₁ m₂ : MSet α) :
    MSet.sumExp S f (MSet.append m₁ m₂) = S.add (MSet.sumExp S f m₁) (MSet.sumExp S f m₂) := by
  induction m₁ using Quot.ind with
  | _ l₁ =>
      induction m₂ using Quot.ind with
      | _ l₂ =>
          exact listSumExp_append S f l₁ l₂

lemma mset_sumExp_concat {α E : Type} (S : ExpSpec E) (f : α → E) (ms : List (MSet α)) :
    MSet.sumExp S f (MSet.concat ms) = listSumExp S (MSet.sumExp S f) ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
      simp only [MSet.concat, listSumExp, mset_sumExp_append, ih]

lemma listSumExp_map {α β E : Type} (S : ExpSpec E) (f : β → E) (g : α → β) (l : List α) :
    listSumExp S f (l.map g) = listSumExp S (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, listSumExp, ih]

lemma mset_sumExp_map {α β E : Type} (S : ExpSpec E) (f : β → E) (g : α → β) (m : MSet α) :
    MSet.sumExp S f (MSet.map g m) = MSet.sumExp S (fun x => f (g x)) m := by
  induction m using Quot.ind with
  | _ l => exact listSumExp_map S f g l

lemma scaleNat_listSumNat {α E : Type} (S : ExpSpec E) (f : α → Nat) (e : E) (l : List α) :
    S.scaleNat (listSumNat f l) e = listSumExp S (fun x => S.scaleNat (f x) e) l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [listSumNat, listSumExp, scaleNat_add, ih]

lemma scaleNat_msetSumNat {α E : Type} (S : ExpSpec E) (f : α → Nat) (e : E) (m : MSet α) :
    S.scaleNat (MSet.sumNat f m) e = MSet.sumExp S (fun x => S.scaleNat (f x) e) m := by
  induction m using Quot.ind with
  | _ l => exact scaleNat_listSumNat S f e l

lemma mset_map_append {α β : Type} (f : α → β) (m₁ m₂ : MSet α) :
    MSet.map f (MSet.append m₁ m₂) = MSet.append (MSet.map f m₁) (MSet.map f m₂) := by
  induction m₁ using Quot.ind with
  | _ l₁ =>
      induction m₂ using Quot.ind with
      | _ l₂ =>
          change MSet.ofList ((l₁ ++ l₂).map f) = MSet.ofList (l₁.map f ++ l₂.map f)
          rw [List.map_append]

lemma mset_map_concat {α β : Type} (f : α → β) (ms : List (MSet α)) :
    MSet.map f (MSet.concat ms) = MSet.concat (ms.map (MSet.map f)) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
      simp only [MSet.concat, List.map_cons, mset_map_append, ih]

lemma mset_map_map {α β γ : Type} (f : β → γ) (g : α → β) (m : MSet α) :
    MSet.map f (MSet.map g m) = MSet.map (fun x => f (g x)) m := by
  induction m using Quot.ind with
  | _ l =>
      change MSet.ofList ((l.map g).map f) = MSet.ofList (l.map (fun x => f (g x)))
      rw [List.map_map]
      rfl

def listConcat {α : Type} : List (List α) → List α
  | [] => []
  | l :: ls => l ++ listConcat ls

lemma mset_concat_ofList {α : Type} (ls : List (List α)) :
    MSet.concat (ls.map MSet.ofList) = MSet.ofList (listConcat ls) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.map_cons, MSet.concat, listConcat, ih]
      rfl

lemma listSumNat_append {α : Type} (f : α → Nat) (l₁ l₂ : List α) :
    listSumNat f (l₁ ++ l₂) = listSumNat f l₁ + listSumNat f l₂ := by
  induction l₁ with
  | nil => simp [listSumNat]
  | cons x xs ih =>
      simp only [List.cons_append, listSumNat, ih]
      omega

lemma listSumNat_concat {α : Type} (f : α → Nat) (ls : List (List α)) :
    listSumNat f (listConcat ls) = listSumNat (listSumNat f) ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
      simp only [listConcat, listSumNat, listSumNat_append, ih]

lemma listSumNat_map {α β : Type} (f : β → Nat) (g : α → β) (l : List α) :
    listSumNat f (l.map g) = listSumNat (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, listSumNat, ih]

lemma mem_listSumNat_pos {α : Type} {f : α → Nat} {x : α} {l : List α}
    (hx : x ∈ l) (hpos : 0 < f x) : 0 < listSumNat f l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
      simp only [listSumNat]
      cases hx with
      | head _ => omega
      | tail _ hmem =>
          have h := ih hmem
          omega

lemma strictlyDesc_tail {E : Type} (S : ExpSpec E) {y : E} {ys : List E}
    (h : StrictlyDesc S (y :: ys)) : StrictlyDesc S ys := by
  cases ys with
  | nil => trivial
  | cons z zs => exact h.2

lemma strictlyDesc_mem_lt {E : Type} (S : ExpSpec E) {y : E} {ys : List E}
    (h : StrictlyDesc S (y :: ys)) : ∀ w ∈ ys, S.lt w y := by
  induction ys generalizing y with
  | nil => intro w hw; cases hw
  | cons z zs ih =>
      intro w hw
      have hzy : S.lt z y := h.1
      have hrest : StrictlyDesc S (z :: zs) := h.2
      cases hw with
      | head _ => exact hzy
      | tail _ hm => exact S.lt_trans w z y (ih hrest w hm) hzy

lemma strictlyDesc_not_mem {E : Type} (S : ExpSpec E) {y : E} {ys : List E}
    (h : StrictlyDesc S (y :: ys)) : y ∉ ys := by
  intro hm
  exact S.lt_irrefl y (strictlyDesc_mem_lt S h y hm)

lemma strictlyDesc_cons {E : Type} (S : ExpSpec E) {y : E} {ys : List E}
    (hy : StrictlyDesc S ys) (hlt : ∀ w ∈ ys, S.lt w y) : StrictlyDesc S (y :: ys) := by
  cases ys with
  | nil => trivial
  | cons z zs => exact ⟨hlt z (List.Mem.head zs), hy⟩

lemma mem_insertDescUnique {E : Type} (S : ExpSpec E) (x w : E) (l : List E) :
    w ∈ insertDescUnique S x l ↔ w = x ∨ w ∈ l := by
  induction l with
  | nil =>
      simp only [insertDescUnique, List.mem_singleton, List.not_mem_nil, or_false]
  | cons y ys ih =>
      simp only [insertDescUnique]
      split
      · rename_i hxy
        subst hxy
        constructor
        · intro h
          exact Or.inr h
        · intro h
          rcases h with rfl | h
          · exact List.Mem.head ys
          · exact h
      · split
        · simp only [List.mem_cons]
        · simp only [List.mem_cons, ih]
          constructor
          · intro h
            rcases h with rfl | rfl | h
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr h)
          · intro h
            rcases h with rfl | rfl | h
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr h)

lemma strictlyDesc_insertDescUnique {E : Type} (S : ExpSpec E) (x : E) {l : List E}
    (h : StrictlyDesc S l) : StrictlyDesc S (insertDescUnique S x l) := by
  induction l with
  | nil => trivial
  | cons y ys ih =>
      simp only [insertDescUnique]
      split
      · exact h
      · split
        · rename_i hyx
          exact ⟨hyx, h⟩
        · rename_i hne hnlt
          have hxy : S.lt x y := by
            rcases S.lt_total x y with hlt | heq | hgt
            · exact hlt
            · exact False.elim (hne heq)
            · exact False.elim (hnlt hgt)
          have hys : StrictlyDesc S ys := strictlyDesc_tail S h
          have hmem : ∀ w ∈ ys, S.lt w y := strictlyDesc_mem_lt S h
          apply strictlyDesc_cons S (ih hys)
          intro w hw
          rw [mem_insertDescUnique] at hw
          rcases hw with rfl | hw
          · exact hxy
          · exact hmem w hw

lemma insertDescUnique_comm {E : Type} (S : ExpSpec E) (a b : E) (l : List E) :
    insertDescUnique S a (insertDescUnique S b l) =
      insertDescUnique S b (insertDescUnique S a l) := by
  induction l with
  | nil =>
      simp only [insertDescUnique]
      rcases S.lt_total a b with hab | rfl | hba
      · have hne1 : a ≠ b := lt_ne S hab
        have hne2 : b ≠ a := Ne.symm hne1
        have hnlt : ¬ S.lt b a := lt_asymm S hab
        simp [hne1, hne2, hab, hnlt]
      · simp
      · have hne1 : b ≠ a := lt_ne S hba
        have hne2 : a ≠ b := Ne.symm hne1
        have hnlt : ¬ S.lt a b := lt_asymm S hba
        simp [hne1, hne2, hba, hnlt]
  | cons y ys ih =>
      simp only [insertDescUnique]
      split
      · rename_i hby
        subst hby
        split
        · rename_i hay
          subst hay
          simp [insertDescUnique]
        · split
          · rename_i hne hlt
            simp [insertDescUnique, hne, Ne.symm hne, hlt, lt_asymm S hlt]
          · rename_i hne hnlt
            simp [insertDescUnique, hne, hnlt]
      · split
        · rename_i hne_by hlt_yb
          split
          · rename_i hay
            subst hay
            simp [insertDescUnique, hne_by, Ne.symm hne_by, hlt_yb, lt_asymm S hlt_yb]
          · split
            · rename_i hne_ay hlt_ya
              rcases S.lt_total a b with hab | rfl | hba
              · have hne_ab : a ≠ b := lt_ne S hab
                have hne_ba : b ≠ a := Ne.symm hne_ab
                have hnlt_ba : ¬ S.lt b a := lt_asymm S hab
                simp [insertDescUnique, hne_ab, hne_ba, hab, hnlt_ba, hne_ay, hlt_ya]
              · simp [insertDescUnique, hne_by, hlt_yb]
              · have hne_ba : b ≠ a := lt_ne S hba
                have hne_ab : a ≠ b := Ne.symm hne_ba
                have hnlt_ab : ¬ S.lt a b := lt_asymm S hba
                simp [insertDescUnique, hne_ab, hne_ba, hba, hnlt_ab, hne_by, hlt_yb]
            · rename_i hne_ay hnlt_ya
              have hlt_ay : S.lt a y := by
                rcases S.lt_total a y with h | h | h
                · exact h
                · exact False.elim (hne_ay h)
                · exact False.elim (hnlt_ya h)
              have hlt_ab : S.lt a b := S.lt_trans a y b hlt_ay hlt_yb
              have hne_ab : a ≠ b := lt_ne S hlt_ab
              have hne_ba : b ≠ a := Ne.symm hne_ab
              have hnlt_ba : ¬ S.lt b a := lt_asymm S hlt_ab
              simp [insertDescUnique, hne_ab, hne_ba, hlt_ab, hnlt_ba, hne_by, hlt_yb, hne_ay, hnlt_ya]
        · rename_i hne_by hnlt_yb
          have hlt_by : S.lt b y := by
            rcases S.lt_total b y with h | h | h
            · exact h
            · exact False.elim (hne_by h)
            · exact False.elim (hnlt_yb h)
          split
          · rename_i hay
            subst hay
            simp [insertDescUnique, hne_by, hnlt_yb]
          · split
            · rename_i hne_ay hlt_ya
              have hlt_ba : S.lt b a := S.lt_trans b y a hlt_by hlt_ya
              have hne_ba : b ≠ a := lt_ne S hlt_ba
              have hnlt_ab : ¬ S.lt a b := lt_asymm S hlt_ba
              simp [insertDescUnique, hne_ba, hnlt_ab, hne_by, hnlt_yb, hne_ay, hlt_ya]
            · rename_i hne_ay hnlt_ya
              simp [insertDescUnique, hne_by, hnlt_yb, hne_ay, hnlt_ya, ih]

lemma insertDescUnique_head_lt {E : Type} (S : ExpSpec E) (a : E) (l : List E)
    (hlt : ∀ w ∈ l, S.lt w a) : insertDescUnique S a l = a :: l := by
  cases l with
  | nil => rfl
  | cons y ys =>
      have hya : S.lt y a := hlt y (List.Mem.head ys)
      have hne : a ≠ y := Ne.symm (lt_ne S hya)
      simp [insertDescUnique, hne, hya]

lemma insertDescUnique_self_cons {E : Type} (S : ExpSpec E) (a : E) (l : List E) :
    insertDescUnique S a (a :: l) = a :: l := by
  simp [insertDescUnique]

lemma distinctExpsDesc_strictlyDesc {C E : Type} (S : ExpSpec E) (xs : List (Segment C E)) :
    StrictlyDesc S (distinctExpsDesc S xs) := by
  induction xs with
  | nil => trivial
  | cons s ss ih => exact strictlyDesc_insertDescUnique S s.center ih

lemma mem_distinctExpsDesc {C E : Type} (S : ExpSpec E) (a : E) (xs : List (Segment C E)) :
    a ∈ distinctExpsDesc S xs ↔ ∃ s ∈ xs, s.center = a := by
  induction xs with
  | nil =>
      simp only [distinctExpsDesc, List.not_mem_nil, false_iff]
      rintro ⟨s, hs, _⟩
      cases hs
  | cons s ss ih =>
      simp only [distinctExpsDesc, mem_insertDescUnique, ih, List.mem_cons]
      constructor
      · intro h
        rcases h with rfl | ⟨t, ht, htc⟩
        · exact ⟨s, Or.inl rfl, rfl⟩
        · exact ⟨t, Or.inr ht, htc⟩
      · rintro ⟨t, ht, htc⟩
        rcases ht with rfl | ht
        · exact Or.inl htc.symm
        · exact Or.inr ⟨t, ht, htc⟩

lemma distinctExpsDesc_perm {C E : Type} (S : ExpSpec E) {xs₁ xs₂ : List (Segment C E)}
    (h : Perm xs₁ xs₂) : distinctExpsDesc S xs₁ = distinctExpsDesc S xs₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [distinctExpsDesc, ih]
  | swap x y l => exact insertDescUnique_comm S y.center x.center (distinctExpsDesc S l)
  | trans _ _ ih₁ ih₂ => exact Eq.trans ih₁ ih₂

lemma levelSetTemperedList_perm {C E : Type} (S : ExpSpec E) (a : E)
    {xs₁ xs₂ : List (Segment C E)} (h : Perm xs₁ xs₂) :
    Perm (levelSetTemperedList S a xs₁) (levelSetTemperedList S a xs₂) := by
  exact perm_map Segment.core (perm_filter _ h)

lemma mset_sumNat_perm {α : Type} (f : α → Nat) {l₁ l₂ : List α} (h : Perm l₁ l₂) :
    listSumNat f l₁ = listSumNat f l₂ := by
  have hq : MSet.ofList l₁ = MSet.ofList l₂ := Quot.sound h
  exact congrArg (MSet.sumNat f) hq

lemma bzListToLanglandsBlocks_perm {C E : Type} (CS : CuspSpec C) (S : ExpSpec E)
    {xs₁ xs₂ : List (Segment C E)} (h : Perm xs₁ xs₂) :
    bzListToLanglandsBlocks CS S xs₁ = bzListToLanglandsBlocks CS S xs₂ := by
  simp only [bzListToLanglandsBlocks]
  rw [distinctExpsDesc_perm S h]
  induction (distinctExpsDesc S xs₂) with
  | nil => rfl
  | cons a as ih =>
      simp only [List.map_cons] at ih ⊢
      have hp : Perm (levelSetTemperedList S a xs₁) (levelSetTemperedList S a xs₂) :=
        levelSetTemperedList_perm S a h
      have hdeg : listSumNat (CenteredSeg.segDeg CS) (levelSetTemperedList S a xs₁) =
          listSumNat (CenteredSeg.segDeg CS) (levelSetTemperedList S a xs₂) :=
        mset_sumNat_perm (CenteredSeg.segDeg CS) hp
      have hmset : MSet.ofList (levelSetTemperedList S a xs₁) =
          MSet.ofList (levelSetTemperedList S a xs₂) :=
        Quot.sound hp
      rw [hdeg, hmset, ih]

lemma levelSet_map_self {C E : Type} (S : ExpSpec E) (a : E) (xs : List (Segment C E)) :
    (levelSetTemperedList S a xs).map (fun c => ({ core := c, center := a } : Segment C E)) =
      letI := S.decEq
      xs.filter (fun s => decide (s.center = a)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [levelSetTemperedList, List.filter_cons] at ih ⊢
      by_cases h : x.center = a
      · have hd : @decide (x.center = a) (S.decEq x.center a) = true :=
          @decide_eq_true (x.center = a) (S.decEq x.center a) h
        simp only [hd, if_true, List.map_cons]
        have hx : ({ core := x.core, center := a } : Segment C E) = x := by
          cases x
          simp only at h
          subst h
          rfl
        rw [hx, ih]
      · have hd : @decide (x.center = a) (S.decEq x.center a) = false :=
          @decide_eq_false (x.center = a) (S.decEq x.center a) h
        simp only [hd]
        rw [if_neg Bool.false_ne_true]
        exact ih

lemma perm_partition_by_keys_step {C E : Type} (S : ExpSpec E) (x : Segment C E)
    (xs : List (Segment C E)) (keys : List E) (hnd : StrictlyDesc S keys)
    (hmem : x.center ∈ keys) :
    letI := S.decEq
    Perm
      (listConcat (keys.map (fun a => (x :: xs).filter (fun s => decide (s.center = a)))))
      (x :: listConcat (keys.map (fun a => xs.filter (fun s => decide (s.center = a))))) := by
  induction keys with
  | nil => cases hmem
  | cons k ks ih =>
      simp only [List.map_cons, listConcat, List.filter_cons]
      by_cases hxk : x.center = k
      · have hd : @decide (x.center = k) (S.decEq x.center k) = true :=
          @decide_eq_true (x.center = k) (S.decEq x.center k) hxk
        have hnot : k ∉ ks := strictlyDesc_not_mem S hnd
        have hmap : ks.map (fun a => (if @decide (x.center = a) (S.decEq x.center a) = true then
              x :: xs.filter (fun s => @decide (s.center = a) (S.decEq s.center a))
            else xs.filter (fun s => @decide (s.center = a) (S.decEq s.center a)))) =
            ks.map (fun a => xs.filter (fun s => @decide (s.center = a) (S.decEq s.center a))) := by
          clear hnd hmem ih
          induction ks with
          | nil => rfl
          | cons b bs ihb =>
              have hkb : k ≠ b := fun h => hnot (h ▸ List.Mem.head bs)
              have hxb : x.center ≠ b := hxk ▸ hkb
              have hdb : @decide (x.center = b) (S.decEq x.center b) = false :=
                @decide_eq_false (x.center = b) (S.decEq x.center b) hxb
              simp only [List.map_cons, hdb]
              rw [if_neg Bool.false_ne_true]
              congr 1
              exact ihb (fun hm => hnot (List.Mem.tail b hm))
        simp only [hd]
        rw [if_pos trivial, hmap]
        exact perm_refl _
      · have hd : @decide (x.center = k) (S.decEq x.center k) = false :=
          @decide_eq_false (x.center = k) (S.decEq x.center k) hxk
        have hmem_ks : x.center ∈ ks := by
          cases hmem with
          | head _ => exact False.elim (hxk rfl)
          | tail _ hm => exact hm
        have hih := ih (strictlyDesc_tail S hnd) hmem_ks
        simp only [List.filter_cons] at hih
        simp only [hd]
        rw [if_neg Bool.false_ne_true]
        exact Perm.trans
          (perm_append_left (xs.filter (fun s => @decide (s.center = k) (S.decEq s.center k))) hih)
          (perm_symm (perm_cons_append_middle x _ _))

lemma perm_partition_by_keys {C E : Type} (S : ExpSpec E) (keys : List E)
    (hnd : StrictlyDesc S keys) (xs : List (Segment C E))
    (hmem : ∀ s ∈ xs, s.center ∈ keys) :
    letI := S.decEq
    Perm (listConcat (keys.map (fun a => xs.filter (fun s => decide (s.center = a))))) xs := by
  induction xs with
  | nil =>
      have hnil : listConcat (keys.map (fun _ => ([] : List (Segment C E)))) = [] := by
        clear hnd hmem
        induction keys with
        | nil => rfl
        | cons _ _ ih => simp only [List.map_cons, listConcat, List.nil_append, ih]
      simp only [List.filter_nil]
      rw [hnil]
      exact Perm.nil
  | cons x xs ih =>
      have hx : x.center ∈ keys := hmem x (List.Mem.head xs)
      have hxs : ∀ s ∈ xs, s.center ∈ keys := fun s hs => hmem s (List.Mem.tail x hs)
      exact Perm.trans
        (perm_partition_by_keys_step S x xs keys hnd hx)
        (Perm.cons x (ih hxs))

lemma langlandsToBZRaw_left_inv_bz {C E : Type} (CS : CuspSpec C) (S : ExpSpec E)
    (b : LanglandsBlock C E) (bs : List (LanglandsBlock C E))
    (hdeg_b : temperedDeg CS b.tempered = b.blockDeg)
    (hstr : StrictlyDesc S ((b :: bs).map LanglandsBlock.exp))
    (xs' : List (Segment C E)) (hbz' : bzListToLanglandsBlocks CS S xs' = bs)
    (hmem' : ∀ s ∈ xs', ∃ b' ∈ bs, s.center = b'.exp)
    (cs : List (CenteredSeg C)) (hbt' : MSet.ofList cs = b.tempered) (hcs_ne : cs ≠ []) :
    bzListToLanglandsBlocks CS S (cs.map (fun c => ({ core := c, center := b.exp } : Segment C E)) ++ xs') =
      b :: bs := by
  let front : List (Segment C E) := cs.map (fun c => { core := c, center := b.exp })
  have hlt_xs' : ∀ s ∈ xs', S.lt s.center b.exp := by
    intro s hs
    rcases hmem' s hs with ⟨b', hb', hcb'⟩
    rw [hcb']
    exact strictlyDesc_mem_lt S hstr b'.exp (List.mem_map_of_mem hb')
  have hlt_exps' : ∀ w ∈ distinctExpsDesc S xs', S.lt w b.exp := by
    intro w hw
    rw [mem_distinctExpsDesc] at hw
    rcases hw with ⟨s, hs, rfl⟩
    exact hlt_xs' s hs
  have hdistinct_front : ∀ cs_nonempty : List (CenteredSeg C), cs_nonempty ≠ [] →
      distinctExpsDesc S (cs_nonempty.map (fun c => ({ core := c, center := b.exp } : Segment C E)) ++ xs') =
        b.exp :: distinctExpsDesc S xs' := by
    intro cs0 hne0
    induction cs0 with
    | nil => exact False.elim (hne0 rfl)
    | cons c0 cs1 ihc =>
        cases cs1 with
        | nil =>
            simp only [List.map_cons, List.map_nil, List.singleton_append, distinctExpsDesc]
            exact insertDescUnique_head_lt S b.exp (distinctExpsDesc S xs') hlt_exps'
        | cons c1 cs2 =>
            have hne1 : (c1 :: cs2) ≠ [] := by intro h; cases h
            have ih1 := ihc hne1
            simp only [List.map_cons, List.cons_append, distinctExpsDesc] at ih1 ⊢
            rw [ih1]
            exact insertDescUnique_self_cons S b.exp (distinctExpsDesc S xs')
  have hdistinct : distinctExpsDesc S (front ++ xs') = b.exp :: distinctExpsDesc S xs' :=
    hdistinct_front cs hcs_ne
  have hfilt_head : levelSetTemperedList S b.exp (front ++ xs') = cs := by
    have hfront : (front.filter (fun s => @decide (s.center = b.exp) (S.decEq s.center b.exp))).map Segment.core = cs := by
      clear hbt' hcs_ne hlt_xs' hlt_exps' hdistinct_front hdistinct hdeg_b
      induction cs with
      | nil => rfl
      | cons c cs1 ihc =>
          have hd : @decide (({ core := c, center := b.exp } : Segment C E).center = b.exp)
              (S.decEq b.exp b.exp) = true :=
            @decide_eq_true (({ core := c, center := b.exp } : Segment C E).center = b.exp)
              (S.decEq b.exp b.exp) rfl
          dsimp only [front] at ihc ⊢
          rw [List.map_cons, List.filter_cons, hd, if_pos rfl, List.map_cons]
          exact congrArg (c :: ·) ihc
    have hback : xs'.filter (fun s => @decide (s.center = b.exp) (S.decEq s.center b.exp)) = [] := by
      have hgen : ∀ l : List (Segment C E), (∀ s ∈ l, S.lt s.center b.exp) →
          l.filter (fun s => @decide (s.center = b.exp) (S.decEq s.center b.exp)) = [] := by
        intro l hl
        induction l with
        | nil => rfl
        | cons s ss ihs =>
            have hne : s.center ≠ b.exp := lt_ne S (hl s (List.Mem.head ss))
            have hd : @decide (s.center = b.exp) (S.decEq s.center b.exp) = false :=
              @decide_eq_false (s.center = b.exp) (S.decEq s.center b.exp) hne
            simp only [List.filter_cons, hd]
            rw [if_neg Bool.false_ne_true]
            exact ihs (fun t ht => hl t (List.Mem.tail s ht))
      exact hgen xs' hlt_xs'
    simp only [levelSetTemperedList, List.filter_append, hback, List.append_nil]
    exact hfront
  have hfilt_tail : ∀ a ∈ distinctExpsDesc S xs',
      levelSetTemperedList S a (front ++ xs') = levelSetTemperedList S a xs' := by
    intro a ha
    have hlt_a : S.lt a b.exp := hlt_exps' a ha
    have hfront_nil : front.filter (fun s => @decide (s.center = a) (S.decEq s.center a)) = [] := by
      have hba : b.exp ≠ a := Ne.symm (lt_ne S hlt_a)
      have hgen : ∀ l : List (CenteredSeg C),
          (l.map (fun c => ({ core := c, center := b.exp } : Segment C E))).filter
            (fun s => @decide (s.center = a) (S.decEq s.center a)) = [] := by
        intro l
        induction l with
        | nil => rfl
        | cons c cs1 ihc =>
            have hd : @decide (({ core := c, center := b.exp } : Segment C E).center = a)
                (S.decEq b.exp a) = false :=
              @decide_eq_false (({ core := c, center := b.exp } : Segment C E).center = a)
                (S.decEq b.exp a) hba
            simp only [List.map_cons, List.filter_cons, hd]
            rw [if_neg Bool.false_ne_true]
            exact ihc
      exact hgen cs
    simp only [levelSetTemperedList, List.filter_append, hfront_nil, List.nil_append]
  have htail_map : (distinctExpsDesc S xs').map (fun a =>
      let cs1 := levelSetTemperedList S a (front ++ xs')
      LanglandsBlock.mk (listSumNat (CenteredSeg.segDeg CS) cs1) (MSet.ofList cs1) a) =
      bzListToLanglandsBlocks CS S xs' := by
    simp only [bzListToLanglandsBlocks]
    have hgen : ∀ keys : List E,
        (∀ a ∈ keys, levelSetTemperedList S a (front ++ xs') = levelSetTemperedList S a xs') →
        keys.map (fun a =>
          let cs1 := levelSetTemperedList S a (front ++ xs')
          LanglandsBlock.mk (listSumNat (CenteredSeg.segDeg CS) cs1) (MSet.ofList cs1) a) =
        keys.map (fun a =>
          let cs1 := levelSetTemperedList S a xs'
          LanglandsBlock.mk (listSumNat (CenteredSeg.segDeg CS) cs1) (MSet.ofList cs1) a) := by
      intro keys hkeys
      induction keys with
      | nil => rfl
      | cons a as iha =>
          simp only [List.map_cons]
          rw [hkeys a (List.Mem.head as), iha (fun w hw => hkeys w (List.Mem.tail a hw))]
    exact hgen (distinctExpsDesc S xs') hfilt_tail
  have hhead_block :
      LanglandsBlock.mk
        (listSumNat (CenteredSeg.segDeg CS) (levelSetTemperedList S b.exp (front ++ xs')))
        (MSet.ofList (levelSetTemperedList S b.exp (front ++ xs')))
        b.exp = b := by
    rw [hfilt_head]
    have hbdeg : listSumNat (CenteredSeg.segDeg CS) cs = b.blockDeg := by
      change temperedDeg CS (MSet.ofList cs) = b.blockDeg
      rw [hbt']
      exact hdeg_b
    cases b
    simp only at hbdeg hbt' ⊢
    rw [hbdeg, hbt']
  simp only [bzListToLanglandsBlocks]
  rw [hdistinct, List.map_cons, hhead_block]
  have hbz_eq : (distinctExpsDesc S xs').map (fun a =>
      let cs1 := levelSetTemperedList S a (front ++ xs')
      LanglandsBlock.mk (listSumNat (CenteredSeg.segDeg CS) cs1) (MSet.ofList cs1) a) = bs := by
    rw [← hbz']
    exact htail_map
  rw [hbz_eq]

lemma langlandsToBZRaw_left_inv {C E : Type} (CS : CuspSpec C) (S : ExpSpec E)
    (blocks : List (LanglandsBlock C E))
    (hpos : ∀ b ∈ blocks, 0 < b.blockDeg)
    (hdeg : ∀ b ∈ blocks, temperedDeg CS b.tempered = b.blockDeg)
    (hstr : StrictlyDesc S (blocks.map LanglandsBlock.exp)) :
    ∃ xs : List (Segment C E),
      langlandsToBZRaw blocks = MSet.ofList xs ∧
      bzListToLanglandsBlocks CS S xs = blocks ∧
      (∀ s ∈ xs, ∃ b ∈ blocks, s.center = b.exp) := by
  induction blocks with
  | nil =>
      exact ⟨[], rfl, rfl, fun s hs => by cases hs⟩
  | cons b bs ih =>
      have hpos_b : 0 < b.blockDeg := hpos b (List.Mem.head bs)
      have hdeg_b : temperedDeg CS b.tempered = b.blockDeg := hdeg b (List.Mem.head bs)
      have hpos_bs : ∀ b' ∈ bs, 0 < b'.blockDeg := fun b' hm => hpos b' (List.Mem.tail b hm)
      have hdeg_bs : ∀ b' ∈ bs, temperedDeg CS b'.tempered = b'.blockDeg :=
        fun b' hm => hdeg b' (List.Mem.tail b hm)
      have hstr_bs : StrictlyDesc S (bs.map LanglandsBlock.exp) :=
        strictlyDesc_tail S hstr
      rcases ih hpos_bs hdeg_bs hstr_bs with ⟨xs', hraw', hbz', hmem'⟩
      rcases Quot.exists_rep b.tempered with ⟨cs, hbt⟩
      have hbt' : MSet.ofList cs = b.tempered := hbt
      have hcs_ne : cs ≠ [] := by
        intro hnil
        subst hnil
        have h0 : temperedDeg CS (MSet.ofList ([] : List (CenteredSeg C))) = 0 := rfl
        rw [hbt'] at h0
        rw [hdeg_b] at h0
        omega
      let front : List (Segment C E) := cs.map (fun c => { core := c, center := b.exp })
      have h_raw : langlandsToBZRaw (b :: bs) = MSet.ofList (front ++ xs') := by
        simp only [langlandsToBZRaw, List.map_cons, MSet.concat]
        rw [← hbt']
        change MSet.append (MSet.ofList front) (langlandsToBZRaw bs) = MSet.ofList (front ++ xs')
        rw [hraw']
        rfl
      have h_bz : bzListToLanglandsBlocks CS S (front ++ xs') = b :: bs :=
        langlandsToBZRaw_left_inv_bz CS S b bs hdeg_b hstr xs' hbz' hmem' cs hbt' hcs_ne
      have h_mem : ∀ s ∈ front ++ xs', ∃ b' ∈ b :: bs, s.center = b'.exp := by
        intro s hs
        rw [List.mem_append] at hs
        rcases hs with hs | hs
        · rw [List.mem_map] at hs
          rcases hs with ⟨c, _, rfl⟩
          exact ⟨b, List.Mem.head bs, rfl⟩
        · rcases hmem' s hs with ⟨b', hb', hcb'⟩
          exact ⟨b', List.Mem.tail b hb', hcb'⟩
      exact ⟨front ++ xs', h_raw, h_bz, h_mem⟩

lemma bzListToLanglandsBlocks_valid {C E : Type} (CS : CuspSpec C) (S : ExpSpec E) (n : Nat)
    (xs : List (Segment C E)) (hdeg : bzDeg CS (MSet.ofList xs) = n) :
    ValidLanglands CS S n (bzListToLanglandsBlocks CS S xs) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    simp only [bzListToLanglandsBlocks, List.mem_map] at hb
    rcases hb with ⟨a, ha, rfl⟩
    rw [mem_distinctExpsDesc] at ha
    rcases ha with ⟨s, hs, hsa⟩
    have hs_mem : s.core ∈ levelSetTemperedList S a xs := by
      simp only [levelSetTemperedList, List.mem_map, List.mem_filter]
      exact ⟨s, ⟨hs, @decide_eq_true (s.center = a) (S.decEq s.center a) hsa⟩, rfl⟩
    have hpos_s : 0 < CenteredSeg.segDeg CS s.core :=
      Nat.mul_pos (CS.deg_pos s.core.cusp) (Nat.succ_pos s.core.steps)
    exact mem_listSumNat_pos hs_mem hpos_s
  · intro b hb
    simp only [bzListToLanglandsBlocks, List.mem_map] at hb
    rcases hb with ⟨a, _, rfl⟩
    rfl
  · have hkeys := distinctExpsDesc_strictlyDesc S xs
    have hmem : ∀ s ∈ xs, s.center ∈ distinctExpsDesc S xs := by
      intro s hs
      rw [mem_distinctExpsDesc]
      exact ⟨s, hs, rfl⟩
    have hperm := perm_partition_by_keys S (distinctExpsDesc S xs) hkeys xs hmem
    have hsum := mset_sumNat_perm (Segment.segDeg CS) hperm
    rw [listSumNat_concat] at hsum
    rw [listSumNat_map] at hsum
    have hstep : listSumNat LanglandsBlock.blockDeg (bzListToLanglandsBlocks CS S xs) =
        letI := S.decEq
        listSumNat (fun a => listSumNat (Segment.segDeg CS) (xs.filter (fun s => decide (s.center = a))))
          (distinctExpsDesc S xs) := by
      simp only [bzListToLanglandsBlocks, listSumNat_map]
      clear hkeys hmem hperm hsum hdeg
      induction (distinctExpsDesc S xs) with
      | nil => rfl
      | cons a as ih =>
          simp only [listSumNat]
          rw [ih]
          have h1 : listSumNat (CenteredSeg.segDeg CS) (levelSetTemperedList S a xs) =
              listSumNat (Segment.segDeg CS) (xs.filter (fun s => @decide (s.center = a) (S.decEq s.center a))) := by
            simp only [levelSetTemperedList, listSumNat_map]
            rfl
          rw [h1]
    rw [hstep, hsum]
    exact hdeg
  · have hmap : (bzListToLanglandsBlocks CS S xs).map LanglandsBlock.exp = distinctExpsDesc S xs := by
      simp only [bzListToLanglandsBlocks, List.map_map]
      clear hdeg
      induction (distinctExpsDesc S xs) with
      | nil => rfl
      | cons a as ih =>
          simp only [List.map_cons, Function.comp_apply] at ih ⊢
          exact congrArg (a :: ·) ih
    rw [hmap]
    exact distinctExpsDesc_strictlyDesc S xs

lemma part1 {C E : Type} (S : ExpSpec E) (s : EndpointSeg C E S) :
    segmentToEndpoint S (endpointToSegment S s) = s ∧
    S.add (endpointToSegment S s).center (endpointToSegment S s).center =
      S.add s.startExp s.endExp := by
  cases s with
  | mk c x y k h =>
      have hstart : S.add (S.add x (S.half (k : Int))) (S.neg (S.half (k : Int))) = x :=
        add_neg_cancel_right S x (S.half (k : Int))
      have hend : S.add (S.add x (S.half (k : Int))) (S.half (k : Int)) = y := by
        have h2 : (2 * (k : Int)) = (k : Int) + (k : Int) := by omega
        rw [S.add_assoc, ← S.half_add, ← h2, ← h]
      have hmk : ∀ (x' y' : E) (h' : y' = S.add x' (S.half (2 * (k : Int)))),
          x' = x → y' = y →
          (⟨c, x', y', k, h'⟩ : EndpointSeg C E S) = ⟨c, x, y, k, h⟩ := by
        rintro x' y' h' rfl rfl
        rfl
      refine ⟨?_, ?_⟩
      · exact hmk _ _ _ hstart hend
      · simp only [endpointToSegment]
        have h2 : (2 * (k : Int)) = (k : Int) + (k : Int) := by omega
        rw [S.add_assoc, S.add_comm (S.half (k : Int)) (S.add x (S.half (k : Int))),
          S.add_assoc, ← S.half_add, ← h2, ← h]

lemma part2 {C E : Type} (S : ExpSpec E) (s : Segment C E) :
    endpointToSegment S (segmentToEndpoint S s) = s := by
  cases s with
  | mk core center =>
      simp only [endpointToSegment, segmentToEndpoint]
      rw [neg_add_cancel_right]

lemma part3 (C E : Type) (CS : CuspSpec C) (S : ExpSpec E) (n : Nat) :
    ∃ (toBZ : LanglandsDatum CS S n → BZMultisegment CS E n)
      (toL : BZMultisegment CS E n → LanglandsDatum CS S n),
      (∀ L, (toBZ L).1 = langlandsToBZRaw L.1) ∧
      (∀ xs (h : bzDeg CS (MSet.ofList xs) = n),
        (toL ⟨MSet.ofList xs, h⟩).1 = bzListToLanglandsBlocks CS S xs) ∧
      (∀ L, toL (toBZ L) = L) ∧
      (∀ M, toBZ (toL M) = M) ∧
      (∀ L, langlandsCentralExp L = bzCentralExp CS S (toBZ L).1) ∧
      (∀ L, langlandsRefinedPartition L = bzSegmentDegrees CS (toBZ L).1) := by
  let toBZ : LanglandsDatum CS S n → BZMultisegment CS E n := fun L =>
    ⟨langlandsToBZRaw L.1, by
      rcases L with ⟨blocks, hValid⟩
      have hdeg := hValid.deg_match
      have htot := hValid.total_deg
      dsimp only
      clear hValid
      induction blocks generalizing n with
      | nil => exact htot
      | cons b bs ih =>
          have hdeg_b : temperedDeg CS b.tempered = b.blockDeg := hdeg b (List.Mem.head bs)
          have hdeg_bs : ∀ b' ∈ bs, temperedDeg CS b'.tempered = b'.blockDeg :=
            fun b' hm => hdeg b' (List.Mem.tail b hm)
          simp only [langlandsToBZRaw, List.map_cons, MSet.concat, bzDeg] at ih ⊢
          have hsum_app : ∀ m₁ m₂ : MSet (Segment C E),
              MSet.sumNat (Segment.segDeg CS) (MSet.append m₁ m₂) =
                MSet.sumNat (Segment.segDeg CS) m₁ + MSet.sumNat (Segment.segDeg CS) m₂ := by
            intro m₁ m₂
            induction m₁ using Quot.ind with
            | _ l₁ =>
                induction m₂ using Quot.ind with
                | _ l₂ => exact listSumNat_append (Segment.segDeg CS) l₁ l₂
          rw [hsum_app]
          have h1 : MSet.sumNat (Segment.segDeg CS)
              (MSet.map (fun c => ({ core := c, center := b.exp } : Segment C E)) b.tempered) =
              b.blockDeg := by
            rw [← hdeg_b, temperedDeg]
            induction b.tempered using Quot.ind with
            | _ cs =>
                change listSumNat (Segment.segDeg CS) (cs.map (fun c => ({ core := c, center := b.exp } : Segment C E))) =
                  listSumNat (CenteredSeg.segDeg CS) cs
                rw [listSumNat_map]
                rfl
          have h2 := ih (listSumNat LanglandsBlock.blockDeg bs) hdeg_bs rfl
          rw [h1, h2]
          exact htot⟩
  let toBlocks : MSet (Segment C E) → List (LanglandsBlock C E) :=
    Quot.lift (bzListToLanglandsBlocks CS S) (fun _ _ h => bzListToLanglandsBlocks_perm CS S h)
  let toL : BZMultisegment CS E n → LanglandsDatum CS S n := fun M =>
    ⟨toBlocks M.1, by
      rcases M with ⟨m, hm⟩
      induction m using Quot.ind with
      | _ xs => exact bzListToLanglandsBlocks_valid CS S n xs hm⟩
  refine ⟨toBZ, toL, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L
    rfl
  · intro xs h
    rfl
  · intro L
    apply Subtype.ext
    rcases L with ⟨blocks, hValid⟩
    rcases langlandsToBZRaw_left_inv CS S blocks hValid.pos_deg hValid.deg_match hValid.strict_exp with
      ⟨xs, hraw, hbz, _⟩
    change toBlocks (langlandsToBZRaw blocks) = blocks
    rw [hraw]
    exact hbz
  · intro M
    apply Subtype.ext
    rcases M with ⟨m, hm⟩
    induction m using Quot.ind with
    | _ xs =>
        change langlandsToBZRaw (bzListToLanglandsBlocks CS S xs) = MSet.ofList xs
        have hmap : (bzListToLanglandsBlocks CS S xs).map
            (fun b => MSet.map (fun c => ({ core := c, center := b.exp } : Segment C E)) b.tempered) =
            (distinctExpsDesc S xs).map (fun a => MSet.ofList (xs.filter (fun s => @decide (s.center = a) (S.decEq s.center a)))) := by
          simp only [bzListToLanglandsBlocks, List.map_map]
          induction (distinctExpsDesc S xs) with
          | nil => rfl
          | cons a as ih =>
              simp only [List.map_cons, Function.comp_apply] at ih ⊢
              have hhead : MSet.map (fun c => ({ core := c, center := a } : Segment C E))
                  (MSet.ofList (levelSetTemperedList S a xs)) =
                  MSet.ofList (xs.filter (fun s => @decide (s.center = a) (S.decEq s.center a))) := by
                change MSet.ofList ((levelSetTemperedList S a xs).map (fun c => ({ core := c, center := a } : Segment C E))) =
                  MSet.ofList (xs.filter (fun s => @decide (s.center = a) (S.decEq s.center a)))
                rw [levelSet_map_self]
              rw [hhead, ih]
        have hconcat : MSet.concat ((distinctExpsDesc S xs).map
            (fun a => MSet.ofList (xs.filter (fun s => @decide (s.center = a) (S.decEq s.center a))))) =
            MSet.ofList (listConcat ((distinctExpsDesc S xs).map
              (fun a => xs.filter (fun s => @decide (s.center = a) (S.decEq s.center a))))) := by
          induction (distinctExpsDesc S xs) with
          | nil => rfl
          | cons a as iha =>
              simp only [List.map_cons, MSet.concat, listConcat, iha]
              rfl
        simp only [langlandsToBZRaw]
        rw [hmap, hconcat]
        apply Quot.sound
        apply perm_partition_by_keys S (distinctExpsDesc S xs) (distinctExpsDesc_strictlyDesc S xs) xs
        intro s hs
        rw [mem_distinctExpsDesc]
        exact ⟨s, hs, rfl⟩
  · intro L
    rcases L with ⟨blocks, hValid⟩
    have hdeg := hValid.deg_match
    simp only [langlandsCentralExp, bzCentralExp, toBZ, langlandsToBZRaw]
    clear hValid
    rw [mset_sumExp_concat, listSumExp_map]
    induction blocks with
    | nil => rfl
    | cons b bs ih =>
        have hdeg_b : temperedDeg CS b.tempered = b.blockDeg := hdeg b (List.Mem.head bs)
        have hdeg_bs : ∀ b' ∈ bs, temperedDeg CS b'.tempered = b'.blockDeg :=
          fun b' hm => hdeg b' (List.Mem.tail b hm)
        simp only [listSumExp, mset_sumExp_map] at ih ⊢
        rw [← hdeg_b, temperedDeg, scaleNat_msetSumNat]
        exact congrArg (S.add _) (ih hdeg_bs)
  · intro L
    simp only [langlandsRefinedPartition, bzSegmentDegrees, toBZ, langlandsToBZRaw, innerPartition]
    rw [mset_map_concat, List.map_map]
    congr 1
    induction L.1 with
    | nil => rfl
    | cons b bs ih =>
        simp only [List.map_cons, Function.comp_apply, mset_map_map] at ih ⊢
        exact congrArg (_ :: ·) ih

lemma coarsenByExp_head {E : Type} (S : ExpSpec E) (m : Nat) (a : E) (rest : List (Nat × E)) :
    ∃ (m' : Nat) (tail : List (Nat × E)), coarsenByExp S ((m, a) :: rest) = (m', a) :: tail := by
  simp only [coarsenByExp]
  cases coarsenByExp S rest with
  | nil => exact ⟨m, [], rfl⟩
  | cons p tail =>
      rcases p with ⟨n, b⟩
      by_cases h : a = b
      · subst h
        simp only [if_true]
        exact ⟨m + n, tail, rfl⟩
      · simp only [if_false, h]
        exact ⟨m, (n, b) :: tail, rfl⟩

lemma coarsenByExp_cons {E : Type} (S : ExpSpec E) (m : Nat) (a : E) (rest : List (Nat × E)) :
    coarsenByExp S ((m, a) :: rest) =
      letI := S.decEq
      match coarsenByExp S rest with
      | [] => [(m, a)]
      | (n, b) :: tail => if a = b then (m + n, b) :: tail else (m, a) :: (n, b) :: tail := rfl

lemma part4 (E : Type) (S : ExpSpec E) (xs : List (Nat × E))
    (hpos : ∀ p ∈ xs, 0 < p.1)
    (hw : WeaklyDesc S (xs.map Prod.snd)) :
    (∀ p ∈ coarsenByExp S xs, 0 < p.1) ∧
    listSumNat Prod.fst (coarsenByExp S xs) = listSumNat Prod.fst xs ∧
    StrictlyDesc S ((coarsenByExp S xs).map Prod.snd) ∧
    (coarsenByExp S xs).length ≤ xs.length := by
  induction xs with
  | nil =>
      refine ⟨(fun p hp => by cases hp), rfl, trivial, Nat.le_refl 0⟩
  | cons p0 rest ih =>
      rcases p0 with ⟨m, a⟩
      have hm_pos : 0 < m := hpos (m, a) (List.Mem.head rest)
      have hpos_rest : ∀ p ∈ rest, 0 < p.1 := fun p hp => hpos p (List.Mem.tail (m, a) hp)
      have hw_rest : WeaklyDesc S (rest.map Prod.snd) := by
        cases rest with
        | nil => trivial
        | cons p1 rest1 => exact hw.2
      rcases ih hpos_rest hw_rest with ⟨ih_pos, ih_sum, ih_str, ih_len⟩
      cases rest with
      | nil =>
          refine ⟨?_, rfl, trivial, Nat.le_refl 1⟩
          intro p hp
          cases hp with
          | head _ => exact hm_pos
          | tail _ hp' => cases hp'
      | cons p1 rest1 =>
          rcases p1 with ⟨m0, b0⟩
          rcases coarsenByExp_head S m0 b0 rest1 with ⟨n, tail, htail⟩
          have hw0 : S.lt b0 a ∨ b0 = a := hw.1
          have hn_pos : 0 < n := by
            apply ih_pos (n, b0)
            rw [htail]
            exact List.Mem.head tail
          have htail_pos : ∀ p ∈ tail, 0 < p.1 := by
            intro p hp
            apply ih_pos p
            rw [htail]
            exact List.Mem.tail (n, b0) hp
          rw [coarsenByExp_cons, htail]
          by_cases hab : a = b0
          · simp only [hab, if_true]
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro p hp
              cases hp with
              | head _ => omega
              | tail _ hp' => exact htail_pos p hp'
            · rw [htail] at ih_sum
              simp only [listSumNat] at ih_sum ⊢
              omega
            · rw [htail] at ih_str
              simp only [List.map_cons] at ih_str ⊢
              exact ih_str
            · rw [htail] at ih_len
              simp only [List.length_cons] at ih_len ⊢
              omega
          · simp only [hab, if_false]
            have hlt : S.lt b0 a := by
              rcases hw0 with h | h
              · exact h
              · exact False.elim (hab h.symm)
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro p hp
              cases hp with
              | head _ => exact hm_pos
              | tail _ hp' =>
                  cases hp' with
                  | head _ => exact hn_pos
                  | tail _ hp'' => exact htail_pos p hp''
            · rw [htail] at ih_sum
              simp only [listSumNat] at ih_sum ⊢
              omega
            · rw [htail] at ih_str
              simp only [List.map_cons] at ih_str ⊢
              exact ⟨hlt, ih_str⟩
            · rw [htail] at ih_len
              simp only [List.length_cons] at ih_len ⊢
              omega

lemma listSumNat_replicate_one (n : Nat) :
    listSumNat (CenteredSeg.segDeg unitCuspSpec)
      (List.replicate n ({ cusp := (), steps := 0 } : CenteredSeg Unit)) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, listSumNat]
      rw [ih]
      simp only [CenteredSeg.segDeg, unitCuspSpec]
      omega

lemma list_map_replicate {α β : Type} (f : α → β) (n : Nat) (x : α) :
    (List.replicate n x).map f = List.replicate n (f x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.map_cons, ih]

lemma part5 (n : Nat) (hn : 2 ≤ n) :
    ∃ (L_st L_ps : LanglandsDatum unitCuspSpec halfIntExpSpec n),
      langlandsToBZRaw L_st.1 = steinbergBZRaw n ∧
      langlandsToBZRaw L_ps.1 = principalBZRaw n ∧
      langlandsParabolic L_st = [n] ∧
      langlandsParabolic L_ps = [n] ∧
      langlandsExps L_st = [0] ∧
      langlandsExps L_ps = [0] ∧
      MSet.card (langlandsRefinedPartition L_st) = 1 ∧
      MSet.card (langlandsRefinedPartition L_ps) = n ∧
      L_st ≠ L_ps := by
  let b_st : LanglandsBlock Unit Int :=
    { blockDeg := n
      tempered := MSet.ofList [{ cusp := (), steps := n - 1 }]
      exp := 0 }
  let b_ps : LanglandsBlock Unit Int :=
    { blockDeg := n
      tempered := MSet.ofList (List.replicate n { cusp := (), steps := 0 })
      exp := 0 }
  let L_st : LanglandsDatum unitCuspSpec halfIntExpSpec n :=
    ⟨[b_st],
      { pos_deg := fun b hb => by
          cases hb with
          | head _ => dsimp only [b_st]; omega
          | tail _ hb' => cases hb'
        deg_match := fun b hb => by
          cases hb with
          | head _ =>
              change listSumNat (CenteredSeg.segDeg unitCuspSpec) [{ cusp := (), steps := n - 1 }] = n
              simp only [listSumNat, CenteredSeg.segDeg, unitCuspSpec]
              omega
          | tail _ hb' => cases hb'
        total_deg := by simp [listSumNat, b_st]
        strict_exp := trivial }⟩
  let L_ps : LanglandsDatum unitCuspSpec halfIntExpSpec n :=
    ⟨[b_ps],
      { pos_deg := fun b hb => by
          cases hb with
          | head _ => dsimp only [b_ps]; omega
          | tail _ hb' => cases hb'
        deg_match := fun b hb => by
          cases hb with
          | head _ =>
              change listSumNat (CenteredSeg.segDeg unitCuspSpec)
                (List.replicate n { cusp := (), steps := 0 }) = n
              exact listSumNat_replicate_one n
          | tail _ hb' => cases hb'
        total_deg := by simp [listSumNat, b_ps]
        strict_exp := trivial }⟩
  have hcard_st : MSet.card (langlandsRefinedPartition L_st) = 1 := by
    change MSet.card (MSet.append (MSet.ofList [CenteredSeg.segDeg unitCuspSpec { cusp := (), steps := n - 1 }]) (MSet.ofList [])) = 1
    rw [mset_append_nil_right]
    rfl
  have hcard_ps : MSet.card (langlandsRefinedPartition L_ps) = n := by
    change MSet.card (MSet.append (MSet.map (CenteredSeg.segDeg unitCuspSpec)
      (MSet.ofList (List.replicate n { cusp := (), steps := 0 }))) (MSet.ofList [])) = n
    rw [mset_append_nil_right]
    change List.length ((List.replicate n ({ cusp := (), steps := 0 } : CenteredSeg Unit)).map
      (CenteredSeg.segDeg unitCuspSpec)) = n
    rw [List.length_map, List.length_replicate]
  refine ⟨L_st, L_ps, ?_, ?_, rfl, rfl, rfl, rfl, hcard_st, hcard_ps, ?_⟩
  · change MSet.append (MSet.ofList [{ core := { cusp := (), steps := n - 1 }, center := 0 }]) (MSet.ofList []) =
      steinbergBZRaw n
    rw [mset_append_nil_right]
    rfl
  · change MSet.append (MSet.map (fun c => ({ core := c, center := 0 } : Segment Unit Int))
      (MSet.ofList (List.replicate n { cusp := (), steps := 0 }))) (MSet.ofList []) = principalBZRaw n
    rw [mset_append_nil_right]
    change MSet.ofList ((List.replicate n ({ cusp := (), steps := 0 } : CenteredSeg Unit)).map
      (fun c => ({ core := c, center := 0 } : Segment Unit Int))) =
      MSet.ofList (List.replicate n { core := { cusp := (), steps := 0 }, center := 0 })
    rw [list_map_replicate]
  · intro heq
    have hc : MSet.card (langlandsRefinedPartition L_st) = MSet.card (langlandsRefinedPartition L_ps) := by
      rw [heq]
    rw [hcard_st, hcard_ps] at hc
    omega

end OMA.P_mo_302322

theorem OMA.solution : type_of% @OMA.S_mo_302322.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C E S s
    exact OMA.P_mo_302322.part1 S s
  · intro C E S s
    exact OMA.P_mo_302322.part2 S s
  · exact OMA.P_mo_302322.part3
  · exact OMA.P_mo_302322.part4
  · exact OMA.P_mo_302322.part5
