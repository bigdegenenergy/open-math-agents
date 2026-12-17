import OMAStatements.S_mo_336749
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

open OMA.S_mo_336749

namespace OMA.P_mo_336749

section BasicLemmas

variable {K : Type} [CommRing K]

lemma list_len_pos {α : Type} {l : List α} (h : l ≠ []) : l.length ≥ 1 := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => simp

lemma sgn_zero : sgn K 0 = 1 := by
  unfold sgn
  simp

lemma sgn_one : sgn K 1 = -1 := by
  unfold sgn
  simp

lemma sgn_mod_two (a : Int) : sgn K (a % 2) = sgn K a := by
  unfold sgn
  have h : (a % 2) % 2 = a % 2 := Int.emod_emod a 2
  rw [h]

lemma sgn_eq_of_mod_eq {a b : Int} (h : a % 2 = b % 2) : sgn K a = sgn K b := by
  unfold sgn
  rw [h]

lemma emod2_eq_of_sub_even {a b k : Int} (h : a - b = 2 * k) : a % 2 = b % 2 := by
  omega

lemma sgn_add (a b : Int) : sgn K (a + b) = sgn K a * sgn K b := by
  unfold sgn
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := Int.add_emod a b 2 <;>
    simp [ha, hb, hab]

lemma sgn_neg (a : Int) : sgn K (-a) = sgn K a := by
  apply sgn_eq_of_mod_eq
  omega

lemma sgn_sub (a b : Int) : sgn K (a - b) = sgn K a * sgn K b := by
  rw [sub_eq_add_neg, sgn_add, sgn_neg]

lemma sgn_mul_self (a : Int) : sgn K a * sgn K a = 1 := by
  rw [← sgn_add]
  have h : (a + a) % 2 = 0 := by omega
  unfold sgn
  rw [if_pos h]

lemma sgn_two_mul (a : Int) : sgn K (2 * a) = 1 := by
  unfold sgn
  have h : (2 * a) % 2 = 0 := by omega
  rw [if_pos h]

lemma sgn_smul_sgn {M : Type} [AddCommGroup M] [Module K M] (a : Int) (x : M) :
    sgn K a • (sgn K a • x) = x := by
  rw [smul_smul, sgn_mul_self, one_smul]

lemma listDeg_append {α : Type} (l1 l2 : List (Int × α)) :
    listDeg (l1 ++ l2) = listDeg l1 + listDeg l2 := by
  induction l1 with
  | nil => simp [listDeg]
  | cons hd tl ih =>
    rcases hd with ⟨d, x⟩
    simp [listDeg, ih, add_assoc]

lemma listDeg_map_snd {α β : Type} (g : α → β) (xs : List (Int × α)) :
    listDeg (xs.map fun (d, x) => (d, g x)) = listDeg xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨d, x⟩
    simp [listDeg, ih]

lemma listSum_append {M : Type} [AddCommGroup M] (l1 l2 : List M) :
    listSum (l1 ++ l2) = listSum l1 + listSum l2 := by
  induction l1 with
  | nil => simp [listSum]
  | cons hd tl ih =>
    simp [listSum, ih, add_assoc]

lemma listSum_map_zero {α M : Type} [AddCommGroup M] (l : List α) :
    listSum (l.map fun _ => (0 : M)) = 0 := by
  induction l with
  | nil => rfl
  | cons _ tl ih => simp only [List.map_cons, listSum, zero_add, ih]

lemma listSum_map_add {α M : Type} [AddCommGroup M] (l : List α) (f g : α → M) :
    listSum (l.map fun x => f x + g x) = listSum (l.map f) + listSum (l.map g) := by
  induction l with
  | nil => simp [listSum]
  | cons hd tl ih =>
    simp only [List.map_cons, listSum, ih]
    abel

lemma listSum_map_neg {α M : Type} [AddCommGroup M] (l : List α) (f : α → M) :
    listSum (l.map fun x => -f x) = -listSum (l.map f) := by
  induction l with
  | nil => simp [listSum]
  | cons hd tl ih =>
    simp only [List.map_cons, listSum, ih]
    abel

lemma listSum_map_smul {α M : Type} [AddCommGroup M] [Module K M]
    (c : K) (l : List α) (f : α → M) :
    listSum (l.map fun x => c • f x) = c • listSum (l.map f) := by
  induction l with
  | nil => simp [listSum]
  | cons hd tl ih =>
    simp only [List.map_cons, listSum, ih, smul_add]

lemma listSum_map_mul_left {α : Type} (c : K) (l : List α) (f : α → K) :
    listSum (l.map fun x => c * f x) = c * listSum (l.map f) := by
  induction l with
  | nil => simp [listSum]
  | cons hd tl ih =>
    simp only [List.map_cons, listSum, ih, mul_add]

lemma listSum_map_linear {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (f : M → N) (h0 : f 0 = 0) (hadd : ∀ x y, f (x + y) = f x + f y) (l : List M) :
    f (listSum l) = listSum (l.map f) := by
  induction l with
  | nil => simpa [listSum] using h0
  | cons hd tl ih =>
    simp only [listSum, List.map_cons, hadd, ih]

lemma listSum_flatMap {α β M : Type} [AddCommGroup M]
    (l : List α) (f : α → List β) (g : β → M) :
    listSum ((l.flatMap f).map g) = listSum (l.map fun x => listSum ((f x).map g)) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.map_append, listSum_append, List.map_cons, listSum, ih]

lemma listSum_flatMap_id {α M : Type} [AddCommGroup M] (l : List α) (f : α → List M) :
    listSum (l.flatMap f) = listSum (l.map fun x => listSum (f x)) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.flatMap_cons, listSum_append, List.map_cons, listSum, ih]

lemma perm_of_eq {α : Type} {l1 l2 : List α} (h : l1 = l2) : l1.Perm l2 :=
  h ▸ List.Perm.refl _

lemma listSum_perm {M : Type} [AddCommGroup M] {l1 l2 : List M} (h : l1.Perm l2) :
    listSum l1 = listSum l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [listSum, ih]
  | swap x y l =>
    simp only [listSum]
    abel
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma listSum_filter_add {α M : Type} [AddCommGroup M]
    (l : List α) (p : α → Bool) (f : α → M) :
    listSum (l.map f) =
      listSum ((l.filter p).map f) + listSum ((l.filter fun x => !p x).map f) := by
  induction l with
  | nil => simp [listSum]
  | cons hd tl ih =>
    cases hp : p hd with
    | true =>
      simp only [List.filter_cons, hp, Bool.not_true, ↓reduceIte, List.map_cons, listSum, ih]
      abel
    | false =>
      simp only [List.filter_cons, hp, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, listSum, ih]
      abel

lemma listSum_map_ite_zero {α M : Type} [AddCommGroup M]
    (l : List α) (p : α → Bool) (f : α → M) :
    listSum (l.map fun x => if p x then f x else 0) = listSum ((l.filter p).map f) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    cases hp : p hd with
    | true => simp [listSum, List.filter_cons, hp, ih]
    | false => simp [listSum, List.filter_cons, hp, ih]

lemma allHomog_append {M : Type} [AddCommGroup M] [Module K M]
    (G : Grading K M) (l1 l2 : List (Int × M)) :
    AllHomog G (l1 ++ l2) ↔ AllHomog G l1 ∧ AllHomog G l2 := by
  induction l1 with
  | nil => simp [AllHomog]
  | cons hd tl ih =>
    rcases hd with ⟨d, x⟩
    simp [AllHomog, ih, and_assoc]

lemma homog_listSum {M : Type} [AddCommGroup M] [Module K M]
    (G : Grading K M) (d : Int) (l : List M) (h : ∀ x ∈ l, G.isHomog d x) :
    G.isHomog d (listSum l) := by
  induction l with
  | nil => exact G.homog_zero d
  | cons hd tl ih =>
    exact G.homog_add d hd (listSum tl)
      (h hd (List.mem_cons_self ..))
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma add_zero_of_add {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (f : M → N) (hadd : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h := hadd 0 0
  simp only [add_zero] at h
  have h2 : f 0 + f 0 - f 0 = f 0 - f 0 := by rw [← h]
  simpa using h2

lemma add_neg_of_add {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (f : M → N) (hadd : ∀ x y, f (x + y) = f x + f y) (x : M) : f (-x) = -f x := by
  have h0 : f 0 = 0 := add_zero_of_add f hadd
  have h := hadd x (-x)
  rw [add_neg_cancel, h0] at h
  exact eq_neg_of_add_eq_zero_right h.symm

end BasicLemmas

section Combinatorics

def tagBlocks {α : Type} (bs : List (List (Int × α))) : List (Int × List (Int × α)) :=
  bs.map fun blk => (listDeg blk, blk)

def splitsProper {α : Type} (xs : List (Int × α)) :
    List (Int × List (Int × α) × List (Int × α)) :=
  (splits xs).filter fun (_, l, r) => !l.isEmpty && !r.isEmpty

def partitionsGe2 {α : Type} (xs : List (Int × α)) :
    List (Int × List (List (Int × α))) :=
  (partitions xs).filter fun (_, bs) => decide (bs.length ≥ 2)

lemma splits_map_snd {α β : Type} (g : α → β) (xs : List (Int × α)) :
    splits (xs.map fun (d, x) => (d, g x)) =
      (splits xs).map fun (e, l, r) =>
        (e, l.map fun (d, x) => (d, g x), r.map fun (d, x) => (d, g x)) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨d, x⟩
    simp only [List.map_cons, splits, ih, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro ⟨e, l, r⟩ _
    simp [listDeg_map_snd]

lemma splits_deg {α : Type} {xs : List (Int × α)} {e : Int} {l r : List (Int × α)}
    (h : (e, l, r) ∈ splits xs) : listDeg l + listDeg r = listDeg xs := by
  induction xs generalizing e l r with
  | nil =>
    simp only [splits, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩
    simp [listDeg]
  | cons hd tl ih =>
    rcases hd with ⟨d, x⟩
    simp only [splits, List.mem_append, List.mem_map] at h
    rcases h with ⟨⟨e0, l0, r0⟩, hmem, hEq⟩ | ⟨⟨e0, l0, r0⟩, hmem, hEq⟩
    · injection hEq with _ h2
      injection h2 with hl hr
      subst hl; subst hr
      have := ih hmem
      simp only [listDeg]
      omega
    · injection hEq with _ h2
      injection h2 with hl hr
      subst hl; subst hr
      have := ih hmem
      simp only [listDeg]
      omega

lemma splits_length {α : Type} {xs : List (Int × α)} {e : Int} {l r : List (Int × α)}
    (h : (e, l, r) ∈ splits xs) : l.length + r.length = xs.length := by
  induction xs generalizing e l r with
  | nil =>
    simp only [splits, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩
    rfl
  | cons hd tl ih =>
    rcases hd with ⟨d, x⟩
    simp only [splits, List.mem_append, List.mem_map] at h
    rcases h with ⟨⟨e0, l0, r0⟩, hmem, hEq⟩ | ⟨⟨e0, l0, r0⟩, hmem, hEq⟩
    · injection hEq with _ h2
      injection h2 with hl hr
      subst hl; subst hr
      have := ih hmem
      simp only [List.length_cons]
      omega
    · injection hEq with _ h2
      injection h2 with hl hr
      subst hl; subst hr
      have := ih hmem
      simp only [List.length_cons]
      omega

lemma splits_allHomog {K M : Type} [CommRing K] [AddCommGroup M] [Module K M]
    {G : Grading K M} {xs : List (Int × M)} {e : Int} {l r : List (Int × M)}
    (hG : AllHomog G xs) (h : (e, l, r) ∈ splits xs) :
    AllHomog G l ∧ AllHomog G r := by
  induction xs generalizing e l r with
  | nil =>
    simp only [splits, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩
    exact ⟨trivial, trivial⟩
  | cons hd tl ih =>
    rcases hd with ⟨d, x⟩
    rcases hG with ⟨hdx, htl⟩
    simp only [splits, List.mem_append, List.mem_map] at h
    rcases h with ⟨⟨e0, l0, r0⟩, hmem, hEq⟩ | ⟨⟨e0, l0, r0⟩, hmem, hEq⟩
    · injection hEq with _ h2
      injection h2 with hl hr
      subst hl; subst hr
      rcases ih htl hmem with ⟨hl0, hr0⟩
      exact ⟨⟨hdx, hl0⟩, hr0⟩
    · injection hEq with _ h2
      injection h2 with hl hr
      subst hl; subst hr
      rcases ih htl hmem with ⟨hl0, hr0⟩
      exact ⟨hl0, ⟨hdx, hr0⟩⟩

lemma splits_perm_decomp {α : Type} {xs : List (Int × α)} (hne : xs ≠ []) :
    (splits xs).Perm ((0, xs, []) :: (0, [], xs) :: splitsProper xs) := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons hd tl ih =>
    rcases hd with ⟨d, x⟩
    cases tl with
    | nil =>
      simp [splits, splitsProper, listDeg]
    | cons hd2 tl2 =>
      have htl : hd2 :: tl2 ≠ [] := List.cons_ne_nil _ _
      have ihp := ih htl
      have hmap1 := ihp.map (fun (e, l, r) => (e, (d, x) :: l, r))
      have hmap2 := ihp.map (fun (e, l, r) => (e + d * listDeg l, l, (d, x) :: r))
      have hsp : splits ((d, x) :: hd2 :: tl2) =
          (splits (hd2 :: tl2)).map (fun (e, l, r) => (e, (d, x) :: l, r)) ++
          (splits (hd2 :: tl2)).map (fun (e, l, r) => (e + d * listDeg l, l, (d, x) :: r)) := rfl
      have hprop : splitsProper ((d, x) :: hd2 :: tl2) =
          ((splits (hd2 :: tl2)).map (fun (e, l, r) => (e, (d, x) :: l, r))).filter
            (fun (_, l, r) => !l.isEmpty && !r.isEmpty) ++
          ((splits (hd2 :: tl2)).map (fun (e, l, r) => (e + d * listDeg l, l, (d, x) :: r))).filter
            (fun (_, l, r) => !l.isEmpty && !r.isEmpty) := by
        simp [splitsProper, hsp, List.filter_append]
      have hf1 : ((splits (hd2 :: tl2)).map (fun (e, l, r) => (e, (d, x) :: l, r))).filter
            (fun (_, l, r) => !l.isEmpty && !r.isEmpty) |>.Perm
            ((0, [(d, x)], hd2 :: tl2) ::
              (splitsProper (hd2 :: tl2)).map (fun (e, l, r) => (e, (d, x) :: l, r))) := by
        have h1 := hmap1.filter (fun (_, l, r) => !l.isEmpty && !r.isEmpty)
        simp only [List.map_cons, List.filter_cons, List.isEmpty_cons, List.isEmpty_nil,
          Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true] at h1
        have h2 : ((splitsProper (hd2 :: tl2)).map (fun (e, l, r) => (e, (d, x) :: l, r))).filter
            (fun (_, l, r) => !l.isEmpty && !r.isEmpty) =
            (splitsProper (hd2 :: tl2)).map (fun (e, l, r) => (e, (d, x) :: l, r)) := by
          rw [List.filter_eq_self]
          intro ⟨e, l, r⟩ hm
          simp only [List.mem_map] at hm
          rcases hm with ⟨⟨e0, l0, r0⟩, hm0, hEq⟩
          injection hEq with _ h2'
          injection h2' with hl hr
          subst hl; subst hr
          simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm0
          simp [hm0.2.2]
        rw [h2] at h1
        exact h1
      have hf2 : ((splits (hd2 :: tl2)).map (fun (e, l, r) => (e + d * listDeg l, l, (d, x) :: r))).filter
            (fun (_, l, r) => !l.isEmpty && !r.isEmpty) |>.Perm
            ((0 + d * listDeg (hd2 :: tl2), hd2 :: tl2, [(d, x)]) ::
              (splitsProper (hd2 :: tl2)).map (fun (e, l, r) => (e + d * listDeg l, l, (d, x) :: r))) := by
        have h1 := hmap2.filter (fun (_, l, r) => !l.isEmpty && !r.isEmpty)
        simp only [List.map_cons, List.filter_cons, List.isEmpty_cons, List.isEmpty_nil,
          Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_and] at h1
        have h2 : ((splitsProper (hd2 :: tl2)).map
            (fun (e, l, r) => (e + d * listDeg l, l, (d, x) :: r))).filter
            (fun (_, l, r) => !l.isEmpty && !r.isEmpty) =
            (splitsProper (hd2 :: tl2)).map
              (fun (e, l, r) => (e + d * listDeg l, l, (d, x) :: r)) := by
          rw [List.filter_eq_self]
          intro ⟨e, l, r⟩ hm
          simp only [List.mem_map] at hm
          rcases hm with ⟨⟨e0, l0, r0⟩, hm0, hEq⟩
          injection hEq with _ h2'
          injection h2' with hl hr
          subst hl; subst hr
          simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm0
          simp [hm0.2.1]
        rw [h2] at h1
        exact h1
      rw [hsp]
      have hcomb := hmap1.append hmap2
      simp only [List.map_cons, listDeg, mul_zero, add_zero] at hcomb
      have hperm_prop : splitsProper ((d, x) :: hd2 :: tl2) |>.Perm
          (((0, [(d, x)], hd2 :: tl2) ::
            (splitsProper (hd2 :: tl2)).map (fun (e, l, r) => (e, (d, x) :: l, r))) ++
          ((0 + d * listDeg (hd2 :: tl2), hd2 :: tl2, [(d, x)]) ::
            (splitsProper (hd2 :: tl2)).map (fun (e, l, r) => (e + d * listDeg l, l, (d, x) :: r)))) := by
        rw [hprop]
        exact hf1.append hf2
      refine hcomb.trans ?_
      refine List.Perm.trans ?_ ((hperm_prop.symm.cons _).cons _)
      simp only [List.cons_append]
      apply List.Perm.cons
      have hmove : ∀ {γ : Type} (l1 : List γ) (b2 a1 : γ) (l2 : List γ),
          (l1 ++ b2 :: a1 :: l2).Perm (a1 :: (l1 ++ b2 :: l2)) := by
        intro γ l1 b2 a1 l2
        simpa only [List.append_assoc, List.singleton_append] using
          (List.perm_middle (l₁ := l1 ++ [b2]) (a := a1) (l₂ := l2))
      exact (List.Perm.cons _ (hmove _ _ _ _)).trans (List.Perm.swap ..)

lemma splits_symm_perm {α : Type} (xs : List (Int × α)) :
    ((splits xs).map fun (e, l, r) => ((e + listDeg l * listDeg r) % 2, r, l)).Perm
    ((splits xs).map fun (e, l, r) => (e % 2, l, r)) := by
  induction xs with
  | nil => simp [splits, listDeg]
  | cons hd tl ih =>
    rcases hd with ⟨d, x⟩
    simp only [splits, List.map_append, List.map_map, Function.comp_def]
    have h1 : ((splits tl).map (fun (e, l, r) =>
        ((e + listDeg ((d, x) :: l) * listDeg r) % 2, r, (d, x) :: l))) =
        ((splits tl).map (fun (e, l, r) => ((e + listDeg l * listDeg r) % 2, r, l))).map
          (fun (e, l, r) => ((e + d * listDeg l) % 2, l, (d, x) :: r)) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro ⟨e, l, r⟩ _
      simp only [Function.comp_apply, listDeg, Prod.mk.injEq, and_true]
      have hmul : (d + listDeg l) * listDeg r = d * listDeg r + listDeg l * listDeg r := by ring
      rw [hmul]; omega
    have h2 : ((splits tl).map (fun (e, l, r) =>
        ((e + d * listDeg l + listDeg l * listDeg ((d, x) :: r)) % 2, (d, x) :: r, l))) =
        ((splits tl).map (fun (e, l, r) => ((e + listDeg l * listDeg r) % 2, r, l))).map
          (fun (e, l, r) => (e % 2, (d, x) :: l, r)) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro ⟨e, l, r⟩ _
      simp only [Function.comp_apply, listDeg, Prod.mk.injEq, and_true, true_and]
      have hmod : (e + d * listDeg l + listDeg l * (d + listDeg r)) % 2 =
          (e + listDeg l * listDeg r) % 2 := by
        have : e + d * listDeg l + listDeg l * (d + listDeg r) =
            (e + listDeg l * listDeg r) + 2 * (d * listDeg l) := by ring
        rw [this]; omega
      rw [hmod, Int.emod_emod]
    have hr1 : ((splits tl).map (fun (e, l, r) => (e % 2, (d, x) :: l, r))) =
        ((splits tl).map (fun (e, l, r) => (e % 2, l, r))).map
          (fun (e, l, r) => (e % 2, (d, x) :: l, r)) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro ⟨e, l, r⟩ _
      simp [Int.emod_emod]
    have hr2 : ((splits tl).map (fun (e, l, r) => ((e + d * listDeg l) % 2, l, (d, x) :: r))) =
        ((splits tl).map (fun (e, l, r) => (e % 2, l, r))).map
          (fun (e, l, r) => ((e + d * listDeg l) % 2, l, (d, x) :: r)) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro ⟨e, l, r⟩ _
      simp only [Function.comp_apply, Prod.mk.injEq, and_true]
      omega
    rw [h1, h2, hr1, hr2]
    exact (List.perm_append_comm).trans ((ih.map _).append (ih.map _))

lemma splitsProper_symm_perm {α : Type} (xs : List (Int × α)) :
    ((splitsProper xs).map fun (e, l, r) => ((e + listDeg l * listDeg r) % 2, r, l)).Perm
    ((splitsProper xs).map fun (e, l, r) => (e % 2, l, r)) := by
  have h := (splits_symm_perm xs).filter (fun (_, l, r) => !l.isEmpty && !r.isEmpty)
  have hl : (((splits xs).map fun (e, l, r) => ((e + listDeg l * listDeg r) % 2, r, l)).filter
      fun (_, l, r) => !l.isEmpty && !r.isEmpty) =
      (splitsProper xs).map fun (e, l, r) => ((e + listDeg l * listDeg r) % 2, r, l) := by
    simp only [splitsProper, List.filter_map, Function.comp_def]
    congr 1
    apply List.filter_congr
    intro ⟨e, l, r⟩ _
    simp [Bool.and_comm]
  have hr : (((splits xs).map fun (e, l, r) => (e % 2, l, r)).filter
      fun (_, l, r) => !l.isEmpty && !r.isEmpty) =
      (splitsProper xs).map fun (e, l, r) => (e % 2, l, r) := by
    simp only [splitsProper, List.filter_map, Function.comp_def]
  rw [hl, hr] at h
  exact h

lemma splits_coassoc_perm {α : Type} (xs : List (Int × α)) :
    ((splits xs).flatMap fun (e1, l, r) =>
      (splits l).map fun (e2, l1, l2) => (e1 + e2, l1, l2, r)).Perm
    ((splits xs).flatMap fun (e1, l1, r1) =>
      (splits r1).map fun (e2, l2, r) => (e1 + e2, l1, l2, r)) := by
  induction xs with
  | nil => simp [splits]
  | cons hd tl ih =>
    rcases hd with ⟨d, x⟩
    simp only [splits, List.flatMap_append, List.flatMap_map]
    have hL1 : ((splits tl).flatMap fun (e1, l, r) =>
        ((splits l).map (fun ((e2 : Int), (l1 : List (Int × α)), (l2 : List (Int × α))) => (e2, (d, x) :: l1, l2)) ++
         (splits l).map (fun ((e2 : Int), (l1 : List (Int × α)), (l2 : List (Int × α))) => (e2 + d * listDeg l1, l1, (d, x) :: l2))).map
          fun ((e2 : Int), (l1 : List (Int × α)), (l2 : List (Int × α))) => (e1 + e2, l1, l2, r)).Perm
        (((splits tl).flatMap fun (e1, l, r) =>
          (splits l).map fun (e2, l1, l2) => (e1 + e2, (d, x) :: l1, l2, r)) ++
         ((splits tl).flatMap fun (e1, l, r) =>
          (splits l).map fun (e2, l1, l2) => (e1 + e2 + d * listDeg l1, l1, (d, x) :: l2, r))) := by
      clear ih
      induction splits tl with
      | nil => simp
      | cons a as iha =>
        rcases a with ⟨e1, l, r⟩
        rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons]
        conv_lhs => arg 1; simp only [List.map_append, List.map_map, Function.comp_def]
        have h1 : (splits l).map (fun x_1 =>
            (e1 + x_1.1, (d, x) :: x_1.2.1, x_1.2.2, r)) =
            (splits l).map (fun (e2, l1, l2) => (e1 + e2, (d, x) :: l1, l2, r)) := rfl
        have h2 : (splits l).map (fun x_1 =>
            (e1 + (x_1.1 + d * listDeg x_1.2.1), x_1.2.1, (d, x) :: x_1.2.2, r)) =
            (splits l).map (fun (e2, l1, l2) => (e1 + e2 + d * listDeg l1, l1, (d, x) :: l2, r)) := by
          apply List.map_congr_left
          intro ⟨e2, l1, l2⟩ _
          simp [add_assoc]
        rw [h1, h2]
        refine (List.Perm.append_left _ iha).trans ?_
        rw [List.append_assoc, List.append_assoc]
        apply List.Perm.append_left
        rw [← List.append_assoc, ← List.append_assoc]
        apply List.Perm.append_right
        exact List.perm_append_comm
    have hL2 : ((splits tl).flatMap fun (e1, l, r) =>
        (splits l).map fun (e2, l1, l2) => (e1 + d * listDeg l + e2, l1, l2, (d, x) :: r)) =
        ((splits tl).flatMap fun (e1, l, r) =>
          (splits l).map fun (e2, l1, l2) => (e1 + e2, l1, l2, r)).map
          fun (e, l1, l2, r) => (e + d * (listDeg l1 + listDeg l2), l1, l2, (d, x) :: r) := by
      rw [List.map_flatMap]
      apply List.flatMap_congr
      intro ⟨e1, l, r⟩ _
      rw [List.map_map]
      apply List.map_congr_left
      intro ⟨e2, l1, l2⟩ hmem
      simp only [Function.comp_apply, splits_deg hmem, Prod.mk.injEq, and_true, true_and]
      ring
    have hR2 : ((splits tl).flatMap fun (e1, l1, r1) =>
        ((splits r1).map (fun ((e2 : Int), (l2 : List (Int × α)), (r : List (Int × α))) => (e2, (d, x) :: l2, r)) ++
         (splits r1).map (fun ((e2 : Int), (l2 : List (Int × α)), (r : List (Int × α))) => (e2 + d * listDeg l2, l2, (d, x) :: r))).map
          fun ((e2 : Int), (l2 : List (Int × α)), (r : List (Int × α))) => (e1 + d * listDeg l1 + e2, l1, l2, r)).Perm
        (((splits tl).flatMap fun (e1, l1, r1) =>
          (splits r1).map fun (e2, l2, r) => (e1 + e2 + d * listDeg l1, l1, (d, x) :: l2, r)) ++
         ((splits tl).flatMap fun (e1, l1, r1) =>
          (splits r1).map fun (e2, l2, r) =>
            (e1 + e2 + d * (listDeg l1 + listDeg l2), l1, l2, (d, x) :: r))) := by
      clear ih
      induction splits tl with
      | nil => simp
      | cons a as iha =>
        rcases a with ⟨e1, l1, r1⟩
        rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons]
        conv_lhs => arg 1; simp only [List.map_append, List.map_map, Function.comp_def]
        have ha1 : (splits r1).map (fun x_1 =>
            (e1 + d * listDeg l1 + x_1.1, l1, (d, x) :: x_1.2.1, x_1.2.2)) =
            (splits r1).map (fun (e2, l2, r) => (e1 + e2 + d * listDeg l1, l1, (d, x) :: l2, r)) := by
          apply List.map_congr_left
          intro ⟨e2, l2, r⟩ _
          simp only [Prod.mk.injEq, and_true, true_and]
          ring
        have ha2 : (splits r1).map (fun x_1 =>
            (e1 + d * listDeg l1 + (x_1.1 + d * listDeg x_1.2.1), l1, x_1.2.1, (d, x) :: x_1.2.2)) =
            (splits r1).map (fun (e2, l2, r) =>
              (e1 + e2 + d * (listDeg l1 + listDeg l2), l1, l2, (d, x) :: r)) := by
          apply List.map_congr_left
          intro ⟨e2, l2, r⟩ _
          simp only [Prod.mk.injEq, and_true, true_and]
          ring
        rw [ha1, ha2]
        refine (List.Perm.append_left _ iha).trans ?_
        rw [List.append_assoc, List.append_assoc]
        apply List.Perm.append_left
        rw [← List.append_assoc, ← List.append_assoc]
        apply List.Perm.append_right
        exact List.perm_append_comm
    have hL1a : ((splits tl).flatMap fun (e1, l, r) =>
        (splits l).map fun (e2, l1, l2) => (e1 + e2, (d, x) :: l1, l2, r)) =
        ((splits tl).flatMap fun (e1, l, r) =>
          (splits l).map fun (e2, l1, l2) => (e1 + e2, l1, l2, r)).map
          fun (e, l1, l2, r) => (e, (d, x) :: l1, l2, r) := by
      simp [List.map_flatMap, List.map_map, Function.comp_def]
    have hL1b : ((splits tl).flatMap fun (e1, l, r) =>
        (splits l).map fun (e2, l1, l2) => (e1 + e2 + d * listDeg l1, l1, (d, x) :: l2, r)) =
        ((splits tl).flatMap fun (e1, l, r) =>
          (splits l).map fun (e2, l1, l2) => (e1 + e2, l1, l2, r)).map
          fun (e, l1, l2, r) => (e + d * listDeg l1, l1, (d, x) :: l2, r) := by
      simp [List.map_flatMap, List.map_map, Function.comp_def]
    have hR1 : ((splits tl).flatMap fun (e1, l1, r1) =>
        (splits r1).map fun (e2, l2, r) => (e1 + e2, (d, x) :: l1, l2, r)) =
        ((splits tl).flatMap fun (e1, l1, r1) =>
          (splits r1).map fun (e2, l2, r) => (e1 + e2, l1, l2, r)).map
          fun (e, l1, l2, r) => (e, (d, x) :: l1, l2, r) := by
      simp [List.map_flatMap, List.map_map, Function.comp_def]
    have hR2a : ((splits tl).flatMap fun (e1, l1, r1) =>
        (splits r1).map fun (e2, l2, r) => (e1 + e2 + d * listDeg l1, l1, (d, x) :: l2, r)) =
        ((splits tl).flatMap fun (e1, l1, r1) =>
          (splits r1).map fun (e2, l2, r) => (e1 + e2, l1, l2, r)).map
          fun (e, l1, l2, r) => (e + d * listDeg l1, l1, (d, x) :: l2, r) := by
      simp [List.map_flatMap, List.map_map, Function.comp_def]
    have hR2b : ((splits tl).flatMap fun (e1, l1, r1) =>
        (splits r1).map fun (e2, l2, r) =>
          (e1 + e2 + d * (listDeg l1 + listDeg l2), l1, l2, (d, x) :: r)) =
        ((splits tl).flatMap fun (e1, l1, r1) =>
          (splits r1).map fun (e2, l2, r) => (e1 + e2, l1, l2, r)).map
          fun (e, l1, l2, r) => (e + d * (listDeg l1 + listDeg l2), l1, l2, (d, x) :: r) := by
      simp [List.map_flatMap, List.map_map, Function.comp_def]
    refine (hL1.append_right _).trans ?_
    rw [hL1a, hL1b, hL2]
    refine List.Perm.trans ?_ (List.Perm.append_left _ hR2.symm)
    rw [hR1, hR2a, hR2b, List.append_assoc]
    exact (ih.map _).append ((ih.map _).append (ih.map _))

lemma insertIntoBlocks_mem_nonempty {α : Type} {d : Int} {x : α}
    {bs : List (List (Int × α))} {e : Int} {bs' : List (List (Int × α))}
    (h : (e, bs') ∈ insertIntoBlocks d x bs)
    (hne : ∀ blk ∈ bs, blk ≠ []) :
    (∀ blk ∈ bs', blk ≠ []) ∧ bs'.length = bs.length := by
  induction bs generalizing e bs' with
  | nil => simp [insertIntoBlocks] at h
  | cons b rest ih =>
    simp only [insertIntoBlocks, List.mem_cons, List.mem_map] at h
    rcases h with hEq | ⟨⟨e0, rest'⟩, hmem, hEq⟩
    · injection hEq with _ hbs
      subst hbs
      refine ⟨?_, rfl⟩
      intro blk hblk
      simp only [List.mem_cons] at hblk
      rcases hblk with rfl | hblk
      · exact List.cons_ne_nil _ _
      · exact hne blk (List.mem_cons_of_mem _ hblk)
    · injection hEq with _ hbs
      subst hbs
      rcases ih hmem (fun blk hblk => hne blk (List.mem_cons_of_mem _ hblk)) with ⟨hne', hlen'⟩
      refine ⟨?_, by simp [hlen']⟩
      intro blk hblk
      simp only [List.mem_cons] at hblk
      rcases hblk with rfl | hblk
      · exact hne blk (List.mem_cons_self ..)
      · exact hne' blk hblk

lemma insertIntoBlocks_sum_length {α : Type} {d : Int} {x : α}
    {bs : List (List (Int × α))} {e : Int} {bs' : List (List (Int × α))}
    (h : (e, bs') ∈ insertIntoBlocks d x bs) :
    (bs'.map List.length).sum = (bs.map List.length).sum + 1 := by
  induction bs generalizing e bs' with
  | nil => simp [insertIntoBlocks] at h
  | cons b rest ih =>
    simp only [insertIntoBlocks, List.mem_cons, List.mem_map] at h
    rcases h with hEq | ⟨⟨e0, rest'⟩, hmem, hEq⟩
    · injection hEq with _ hbs
      subst hbs
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
    · injection hEq with _ hbs
      subst hbs
      have := ih hmem
      simp only [List.map_cons, List.sum_cons]
      omega

lemma insertIntoBlocks_deg {α : Type} {d : Int} {x : α}
    {bs : List (List (Int × α))} {e : Int} {bs' : List (List (Int × α))}
    (h : (e, bs') ∈ insertIntoBlocks d x bs) :
    listDeg (tagBlocks bs') = d + listDeg (tagBlocks bs) := by
  induction bs generalizing e bs' with
  | nil => simp [insertIntoBlocks] at h
  | cons b rest ih =>
    simp only [insertIntoBlocks, List.mem_cons, List.mem_map] at h
    rcases h with hEq | ⟨⟨e0, rest'⟩, hmem, hEq⟩
    · injection hEq with _ hbs
      subst hbs
      simp only [tagBlocks, List.map_cons, listDeg]
      ring
    · injection hEq with _ hbs
      subst hbs
      have := ih hmem
      simp only [tagBlocks, List.map_cons, listDeg] at this ⊢
      omega

lemma insertIntoBlocks_allHomog {K M : Type} [CommRing K] [AddCommGroup M] [Module K M]
    {G : Grading K M} {d : Int} {x : M} {bs : List (List (Int × M))}
    {e : Int} {bs' : List (List (Int × M))}
    (hdx : G.isHomog d x) (hbs : ∀ blk ∈ bs, AllHomog G blk)
    (h : (e, bs') ∈ insertIntoBlocks d x bs) :
    ∀ blk ∈ bs', AllHomog G blk := by
  induction bs generalizing e bs' with
  | nil => simp [insertIntoBlocks] at h
  | cons b rest ih =>
    simp only [insertIntoBlocks, List.mem_cons, List.mem_map] at h
    rcases h with hEq | ⟨⟨e0, rest'⟩, hmem, hEq⟩
    · injection hEq with _ hbs'
      subst hbs'
      intro blk hblk
      simp only [List.mem_cons] at hblk
      rcases hblk with rfl | hblk
      · exact ⟨hdx, hbs b (List.mem_cons_self ..)⟩
      · exact hbs blk (List.mem_cons_of_mem _ hblk)
    · injection hEq with _ hbs'
      subst hbs'
      intro blk hblk
      simp only [List.mem_cons] at hblk
      rcases hblk with rfl | hblk
      · exact hbs blk (List.mem_cons_self ..)
      · exact ih (fun b0 hb0 => hbs b0 (List.mem_cons_of_mem _ hb0)) hmem blk hblk

lemma partitions_props {α : Type} {xs : List (Int × α)} {e : Int} {bs : List (List (Int × α))}
    (h : (e, bs) ∈ partitions xs) :
    (∀ blk ∈ bs, blk ≠ []) ∧
    (bs.map List.length).sum = xs.length ∧
    listDeg (tagBlocks bs) = listDeg xs := by
  induction xs generalizing e bs with
  | nil =>
    simp only [partitions, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    simp [tagBlocks, listDeg]
  | cons hd tl ih =>
    rcases hd with ⟨d, x⟩
    simp only [partitions, List.mem_flatMap, List.mem_cons, List.mem_map] at h
    rcases h with ⟨⟨e0, bs0⟩, hmem0, hEq | ⟨⟨e1, bs1⟩, hins, hEq⟩⟩
    · injection hEq with _ hbs
      subst hbs
      rcases ih hmem0 with ⟨hne, hsum, hdeg⟩
      refine ⟨?_, ?_, ?_⟩
      · intro blk hblk
        simp only [List.mem_cons] at hblk
        rcases hblk with rfl | hblk
        · exact List.cons_ne_nil _ _
        · exact hne blk hblk
      · simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil, hsum]
        omega
      · simp only [tagBlocks, List.map_cons, listDeg, add_zero] at hdeg ⊢
        omega
    · injection hEq with _ hbs
      subst hbs
      rcases ih hmem0 with ⟨hne, hsum, hdeg⟩
      rcases insertIntoBlocks_mem_nonempty hins hne with ⟨hne', _⟩
      have hsum' := insertIntoBlocks_sum_length hins
      have hdeg' := insertIntoBlocks_deg hins
      dsimp only at hsum' hdeg'
      refine ⟨hne', ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · simp only [listDeg]
        omega

lemma partitions_allHomog {K M : Type} [CommRing K] [AddCommGroup M] [Module K M]
    {G : Grading K M} {xs : List (Int × M)} {e : Int} {bs : List (List (Int × M))}
    (hG : AllHomog G xs) (h : (e, bs) ∈ partitions xs) :
    ∀ blk ∈ bs, AllHomog G blk := by
  induction xs generalizing e bs with
  | nil =>
    simp only [partitions, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    intro blk hblk
    cases hblk
  | cons hd tl ih =>
    rcases hd with ⟨d, x⟩
    rcases hG with ⟨hdx, htl⟩
    simp only [partitions, List.mem_flatMap, List.mem_cons, List.mem_map] at h
    rcases h with ⟨⟨e0, bs0⟩, hmem0, hEq | ⟨⟨e1, bs1⟩, hins, hEq⟩⟩
    · injection hEq with _ hbs
      subst hbs
      intro blk hblk
      simp only [List.mem_cons] at hblk
      rcases hblk with rfl | hblk
      · exact ⟨hdx, trivial⟩
      · exact ih htl hmem0 blk hblk
    · injection hEq with _ hbs
      subst hbs
      exact insertIntoBlocks_allHomog hdx (ih htl hmem0) hins

lemma mem_partitions_blk_length_lt {α : Type} {xs : List (Int × α)} {e : Int}
    {bs : List (List (Int × α))} {blk : List (Int × α)}
    (h1 : (e, bs) ∈ partitions xs) (h2 : bs.length ≥ 2) (h3 : blk ∈ bs) :
    blk.length < xs.length := by
  rcases partitions_props h1 with ⟨hne, hsum, _⟩
  rw [← hsum]
  clear h1 hsum
  induction bs with
  | nil => simp at h2
  | cons b rest ih =>
    simp only [List.mem_cons] at h3
    simp only [List.map_cons, List.sum_cons]
    rcases h3 with rfl | h3
    · cases rest with
      | nil => simp at h2
      | cons b2 rest2 =>
        have hb2 : b2 ≠ [] := hne b2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hpos : b2.length ≥ 1 := list_len_pos hb2
        simp only [List.map_cons, List.sum_cons]
        omega
    · have hb : b ≠ [] := hne b (List.mem_cons_self ..)
      have hpos : b.length ≥ 1 := list_len_pos hb
      have hle : blk.length ≤ (rest.map List.length).sum := by
        have haux : ∀ (cs : List (List (Int × α))), blk ∈ cs → blk.length ≤ (cs.map List.length).sum := by
          intro cs hmem_cs
          induction cs with
          | nil => cases hmem_cs
          | cons r rs ihr =>
            simp only [List.mem_cons] at hmem_cs
            simp only [List.map_cons, List.sum_cons]
            rcases hmem_cs with rfl | hmem_cs
            · omega
            · have := ihr hmem_cs
              omega
        exact haux rest h3
      omega

lemma partitions_perm_decomp {α : Type} {xs : List (Int × α)} (hne : xs ≠ []) :
    (partitions xs).Perm ((0, [xs]) :: partitionsGe2 xs) := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons hd tl ih =>
    rcases hd with ⟨d, x⟩
    cases tl with
    | nil =>
      simp [partitions, partitionsGe2, insertIntoBlocks]
    | cons hd2 tl2 =>
      have htl : hd2 :: tl2 ≠ [] := List.cons_ne_nil _ _
      have ihp := ih htl
      have hstep : ∀ (p : Int × List (List (Int × α))),
          (p.1, [(d, x)] :: p.2) ::
          (insertIntoBlocks d x p.2).map (fun (e', bs') => (p.1 + e', bs')) =
          (fun (e, bs) => (e, [(d, x)] :: bs) ::
            (insertIntoBlocks d x bs).map (fun (e', bs') => (e + e', bs'))) p := fun _ => rfl
      have hflat := ihp.flatMap_right (fun (e, bs) =>
        (e, [(d, x)] :: bs) ::
        (insertIntoBlocks d x bs).map (fun (e', bs') => (e + e', bs')))
      change (partitions ((d, x) :: hd2 :: tl2)).Perm _
      have hfilt : partitionsGe2 ((d, x) :: hd2 :: tl2) |>.Perm
          ((0, [[(d, x)], hd2 :: tl2]) ::
            (partitionsGe2 (hd2 :: tl2)).flatMap (fun (e, bs) =>
              (e, [(d, x)] :: bs) ::
              (insertIntoBlocks d x bs).map (fun (e', bs') => (e + e', bs')))) := by
        have hf := hflat.filter (fun (_, bs) => decide (bs.length ≥ 2))
        simp only [List.flatMap_cons, insertIntoBlocks, List.map_nil, List.map_cons,
          add_zero, List.cons_append, List.nil_append, List.filter_cons, List.length_cons,
          List.length_nil, ge_iff_le, Nat.reduceLeDiff, decide_true, decide_false] at hf
        have hall : ((partitionsGe2 (hd2 :: tl2)).flatMap (fun (e, bs) =>
            (e, [(d, x)] :: bs) ::
            (insertIntoBlocks d x bs).map (fun (e', bs') => (e + e', bs')))).filter
            (fun (_, bs) => decide (bs.length ≥ 2)) =
            (partitionsGe2 (hd2 :: tl2)).flatMap (fun (e, bs) =>
              (e, [(d, x)] :: bs) ::
              (insertIntoBlocks d x bs).map (fun (e', bs') => (e + e', bs'))) := by
          rw [List.filter_eq_self]
          intro ⟨e, bs⟩ hmem
          simp only [List.mem_flatMap, List.mem_cons, List.mem_map] at hmem
          rcases hmem with ⟨⟨e0, bs0⟩, hm0, hEq | ⟨⟨e1, bs1⟩, hins, hEq⟩⟩
          · injection hEq with _ hbs
            subst hbs
            simp only [partitionsGe2, List.mem_filter, decide_eq_true_eq] at hm0
            simp only [List.length_cons, decide_eq_true_eq]
            omega
          · injection hEq with _ hbs
            subst hbs
            simp only [partitionsGe2, List.mem_filter, decide_eq_true_eq] at hm0
            rcases partitions_props hm0.1 with ⟨hne0, _, _⟩
            rcases insertIntoBlocks_mem_nonempty hins hne0 with ⟨_, hlen⟩
            have hlen0 : bs0.length ≥ 2 := hm0.2
            simp only [decide_eq_true_eq]
            exact hlen.symm ▸ hlen0
        rw [hall] at hf
        exact hf
      refine hflat.trans ?_
      simp only [List.flatMap_cons, insertIntoBlocks, List.map_nil, List.map_cons,
        add_zero, List.cons_append, List.nil_append]
      exact (List.Perm.swap ..).trans (List.Perm.cons _ hfilt.symm)

lemma insertIntoBlocks_splitsProper_perm {α : Type} (d : Int) (x : α)
    (bs : List (List (Int × α))) :
    ((insertIntoBlocks d x bs).flatMap fun (ei, bs') =>
      (splitsProper (tagBlocks bs')).map fun (es, l', r') =>
        ((ei + es) % 2, l'.map Prod.snd, r'.map Prod.snd)).Perm
    ((splitsProper (tagBlocks bs)).flatMap fun (es, l', r') =>
      ((insertIntoBlocks d x (l'.map Prod.snd)).map fun (el, l'') =>
        ((es + el) % 2, l'', r'.map Prod.snd)) ++
      ((insertIntoBlocks d x (r'.map Prod.snd)).map fun (er, r'') =>
        ((es + d * listDeg l' + er) % 2, l'.map Prod.snd, r''))) := by
  induction bs with
  | nil => simp [insertIntoBlocks, tagBlocks, splitsProper, splits]
  | cons b rest ih =>
    cases rest with
    | nil =>
      simp [insertIntoBlocks, tagBlocks, splitsProper, splits]
    | cons b2 rest2 =>
      set rest := b2 :: rest2
      have hrest_ne : tagBlocks rest ≠ [] := List.cons_ne_nil _ _
      have hdecomp := splits_perm_decomp hrest_ne
      have hdecomp_b : ∀ (b0 : List (Int × α)),
          (splitsProper (tagBlocks (b0 :: rest))).Perm
          (((0, [(listDeg b0, b0)], tagBlocks rest) ::
            (splitsProper (tagBlocks rest)).map (fun (e, l, r) => (e, (listDeg b0, b0) :: l, r))) ++
           ((listDeg b0 * listDeg (tagBlocks rest), tagBlocks rest, [(listDeg b0, b0)]) ::
            (splitsProper (tagBlocks rest)).map (fun (e, l, r) =>
              (e + listDeg b0 * listDeg l, l, (listDeg b0, b0) :: r)))) := by
        intro b0
        have hm1 := hdecomp.map (fun (e, l, r) => (e, (listDeg b0, b0) :: l, r))
        have hm2 := hdecomp.map (fun (e, l, r) => (e + listDeg b0 * listDeg l, l, (listDeg b0, b0) :: r))
        have hsp : splitsProper (tagBlocks (b0 :: rest)) =
            ((splits (tagBlocks rest)).map (fun (e, l, r) => (e, (listDeg b0, b0) :: l, r))).filter
              (fun (_, l, r) => !l.isEmpty && !r.isEmpty) ++
            ((splits (tagBlocks rest)).map (fun (e, l, r) =>
              (e + listDeg b0 * listDeg l, l, (listDeg b0, b0) :: r))).filter
              (fun (_, l, r) => !l.isEmpty && !r.isEmpty) := by
          simp [splitsProper, tagBlocks, splits, List.filter_append]
        rw [hsp]
        have hne_tag : (tagBlocks rest).isEmpty = false := rfl
        apply List.Perm.append
        · have hf1 := hm1.filter (fun (_, l, r) => !l.isEmpty && !r.isEmpty)
          simp only [List.map_cons, List.filter_cons, List.isEmpty_cons, List.isEmpty_nil,
            hne_tag, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true] at hf1
          have hkeep : ((splitsProper (tagBlocks rest)).map
              (fun (e, l, r) => (e, (listDeg b0, b0) :: l, r))).filter
              (fun (_, l, r) => !l.isEmpty && !r.isEmpty) =
              (splitsProper (tagBlocks rest)).map
                (fun (e, l, r) => (e, (listDeg b0, b0) :: l, r)) := by
            rw [List.filter_eq_self]
            intro ⟨e, l, r⟩ hm
            simp only [List.mem_map] at hm
            rcases hm with ⟨⟨e0, l0, r0⟩, hm0, hEq⟩
            injection hEq with _ h2'
            injection h2' with hl hr
            subst hl; subst hr
            simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm0
            simp [hm0.2.2]
          rw [hkeep] at hf1
          exact hf1
        · have hf2 := hm2.filter (fun (_, l, r) => !l.isEmpty && !r.isEmpty)
          simp only [List.map_cons, List.filter_cons, List.isEmpty_cons, List.isEmpty_nil,
            hne_tag, Bool.not_false, Bool.not_true, Bool.and_true, Bool.false_and,
            zero_add] at hf2
          have hkeep : ((splitsProper (tagBlocks rest)).map
              (fun (e, l, r) => (e + listDeg b0 * listDeg l, l, (listDeg b0, b0) :: r))).filter
              (fun (_, l, r) => !l.isEmpty && !r.isEmpty) =
              (splitsProper (tagBlocks rest)).map
                (fun (e, l, r) => (e + listDeg b0 * listDeg l, l, (listDeg b0, b0) :: r)) := by
            rw [List.filter_eq_self]
            intro ⟨e, l, r⟩ hm
            simp only [List.mem_map] at hm
            rcases hm with ⟨⟨e0, l0, r0⟩, hm0, hEq⟩
            injection hEq with _ h2'
            injection h2' with hl hr
            subst hl; subst hr
            simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm0
            simp [hm0.2.1]
          rw [hkeep] at hf2
          exact hf2
      have hmap_snd_tag : ∀ (cs : List (List (Int × α))), (tagBlocks cs).map Prod.snd = cs := by
        intro cs; simp [tagBlocks, List.map_map, Function.comp_def]
      -- LHS splits into inserting into b, and inserting into rest
      simp only [insertIntoBlocks, List.flatMap_cons, List.flatMap_map]
      have hL1 := (hdecomp_b ((d, x) :: b)).map (fun (es, l', r') =>
        ((0 + es) % 2, l'.map Prod.snd, r'.map Prod.snd))
      have hL2 : ((insertIntoBlocks d x rest).flatMap fun (ei, rest') =>
          (splitsProper (tagBlocks (b :: rest'))).map fun (es, l', r') =>
            ((ei + d * listDeg b + es) % 2, l'.map Prod.snd, r'.map Prod.snd)).Perm
          (((insertIntoBlocks d x rest).map fun (ei, rest') =>
              ((ei + d * listDeg b) % 2, [b], rest')) ++
           ((insertIntoBlocks d x rest).flatMap fun (ei, rest') =>
              (splitsProper (tagBlocks rest')).map fun (es, l', r') =>
                ((ei + d * listDeg b + es) % 2, b :: l'.map Prod.snd, r'.map Prod.snd)) ++
           ((insertIntoBlocks d x rest).map fun (ei, rest') =>
              ((ei + listDeg b * listDeg (tagBlocks rest)) % 2, rest', [b])) ++
           ((insertIntoBlocks d x rest).flatMap fun (ei, rest') =>
              (splitsProper (tagBlocks rest')).map fun (es, l', r') =>
                ((ei + d * listDeg b + es + listDeg b * listDeg l') % 2,
                  l'.map Prod.snd, b :: r'.map Prod.snd))) := by
        have hstep : ∀ (p : Int × List (List (Int × α))),
            p ∈ insertIntoBlocks d x rest →
            ((splitsProper (tagBlocks (b :: p.2))).map fun (es, l', r') =>
              ((p.1 + d * listDeg b + es) % 2, l'.map Prod.snd, r'.map Prod.snd)).Perm
            ((((p.1 + d * listDeg b) % 2, [b], p.2) ::
              (splitsProper (tagBlocks p.2)).map fun (es, l', r') =>
                ((p.1 + d * listDeg b + es) % 2, b :: l'.map Prod.snd, r'.map Prod.snd)) ++
             (((p.1 + listDeg b * listDeg (tagBlocks rest)) % 2, p.2, [b]) ::
              (splitsProper (tagBlocks p.2)).map fun (es, l', r') =>
                ((p.1 + d * listDeg b + es + listDeg b * listDeg l') % 2,
                  l'.map Prod.snd, b :: r'.map Prod.snd))) := by
          intro ⟨ei, rest'⟩ hmem
          have hne_rest' : tagBlocks rest' ≠ [] := by
            cases rest' with
            | nil =>
              have hlen := insertIntoBlocks_sum_length hmem
              have h1 := list_len_pos (show b2 :: rest2 ≠ [] from List.cons_ne_nil _ _)
              simp only [List.map_nil, List.sum_nil] at hlen
              omega
            | cons _ _ => exact List.cons_ne_nil _ _
          have hd' := splits_perm_decomp hne_rest'
          have hdb' : (splitsProper (tagBlocks (b :: rest'))).Perm
              (((0, [(listDeg b, b)], tagBlocks rest') ::
                (splitsProper (tagBlocks rest')).map (fun (e, l, r) => (e, (listDeg b, b) :: l, r))) ++
               ((listDeg b * listDeg (tagBlocks rest'), tagBlocks rest', [(listDeg b, b)]) ::
                (splitsProper (tagBlocks rest')).map (fun (e, l, r) =>
                  (e + listDeg b * listDeg l, l, (listDeg b, b) :: r)))) := by
            have hm1 := hd'.map (fun (e, l, r) => (e, (listDeg b, b) :: l, r))
            have hm2 := hd'.map (fun (e, l, r) => (e + listDeg b * listDeg l, l, (listDeg b, b) :: r))
            have hsp : splitsProper (tagBlocks (b :: rest')) =
                ((splits (tagBlocks rest')).map (fun (e, l, r) => (e, (listDeg b, b) :: l, r))).filter
                  (fun (_, l, r) => !l.isEmpty && !r.isEmpty) ++
                ((splits (tagBlocks rest')).map (fun (e, l, r) =>
                  (e + listDeg b * listDeg l, l, (listDeg b, b) :: r))).filter
                  (fun (_, l, r) => !l.isEmpty && !r.isEmpty) := by
              simp [splitsProper, tagBlocks, splits, List.filter_append]
            rw [hsp]
            apply List.Perm.append
            · have hf1 := hm1.filter (fun (_, l, r) => !l.isEmpty && !r.isEmpty)
              simp only [List.map_cons, List.filter_cons, List.isEmpty_cons, List.isEmpty_nil,
                Bool.not_false, Bool.not_true, Bool.and_false] at hf1
              have hne_tag : (tagBlocks rest').isEmpty = false := by
                cases h : tagBlocks rest' with
                | nil => exact absurd h hne_rest'
                | cons _ _ => rfl
              simp only [hne_tag, Bool.not_false, Bool.and_true] at hf1
              have hkeep : ((splitsProper (tagBlocks rest')).map
                  (fun (e, l, r) => (e, (listDeg b, b) :: l, r))).filter
                  (fun (_, l, r) => !l.isEmpty && !r.isEmpty) =
                  (splitsProper (tagBlocks rest')).map
                    (fun (e, l, r) => (e, (listDeg b, b) :: l, r)) := by
                rw [List.filter_eq_self]
                intro ⟨e, l, r⟩ hm
                simp only [List.mem_map] at hm
                rcases hm with ⟨⟨e0, l0, r0⟩, hm0, hEq⟩
                injection hEq with _ h2'
                injection h2' with hl hr
                subst hl; subst hr
                simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm0
                simp [hm0.2.2]
              rw [hkeep] at hf1
              exact hf1
            · have hf2 := hm2.filter (fun (_, l, r) => !l.isEmpty && !r.isEmpty)
              simp only [List.map_cons, List.filter_cons, List.isEmpty_cons, List.isEmpty_nil,
                Bool.not_false, Bool.not_true, Bool.and_true,
                zero_add] at hf2
              have hne_tag : (tagBlocks rest').isEmpty = false := by
                cases h : tagBlocks rest' with
                | nil => exact absurd h hne_rest'
                | cons _ _ => rfl
              simp only [hne_tag, Bool.not_false] at hf2
              have hkeep : ((splitsProper (tagBlocks rest')).map
                  (fun (e, l, r) => (e + listDeg b * listDeg l, l, (listDeg b, b) :: r))).filter
                  (fun (_, l, r) => !l.isEmpty && !r.isEmpty) =
                  (splitsProper (tagBlocks rest')).map
                    (fun (e, l, r) => (e + listDeg b * listDeg l, l, (listDeg b, b) :: r)) := by
                rw [List.filter_eq_self]
                intro ⟨e, l, r⟩ hm
                simp only [List.mem_map] at hm
                rcases hm with ⟨⟨e0, l0, r0⟩, hm0, hEq⟩
                injection hEq with _ h2'
                injection h2' with hl hr
                subst hl; subst hr
                simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm0
                simp [hm0.2.1]
              rw [hkeep] at hf2
              exact hf2
          have hmp := hdb'.map (fun (es, l', r') =>
            ((ei + d * listDeg b + es) % 2, l'.map Prod.snd, r'.map Prod.snd))
          simp only [List.map_append, List.map_cons, List.map_nil, List.map_map,
            Function.comp_def, add_zero, hmap_snd_tag] at hmp
          have hdeg_r : listDeg (tagBlocks rest') = d + listDeg (tagBlocks rest) :=
            insertIntoBlocks_deg hmem
          have hmod3 : (ei + d * listDeg b + listDeg b * listDeg (tagBlocks rest')) % 2 =
              (ei + listDeg b * listDeg (tagBlocks rest)) % 2 := by
            rw [hdeg_r]
            have : ei + d * listDeg b + listDeg b * (d + listDeg (tagBlocks rest)) =
                (ei + listDeg b * listDeg (tagBlocks rest)) + 2 * (d * listDeg b) := by ring
            rw [this]; omega
          rw [hmod3] at hmp
          refine hmp.trans ?_
          apply List.Perm.append
          · apply List.Perm.cons
            have : (splitsProper (tagBlocks rest')).map
                (fun x_1 => ((ei + d * listDeg b + x_1.1) % 2, b :: x_1.2.1.map Prod.snd,
                  x_1.2.2.map Prod.snd)) =
                (splitsProper (tagBlocks rest')).map
                  (fun (es, l', r') => ((ei + d * listDeg b + es) % 2,
                    b :: l'.map Prod.snd, r'.map Prod.snd)) := rfl
            rw [this]
          · apply List.Perm.cons
            have : (splitsProper (tagBlocks rest')).map
                (fun x_1 => ((ei + d * listDeg b + (x_1.1 + listDeg b * listDeg x_1.2.1)) % 2,
                  x_1.2.1.map Prod.snd, b :: x_1.2.2.map Prod.snd)) =
                (splitsProper (tagBlocks rest')).map
                  (fun (es, l', r') => ((ei + d * listDeg b + es + listDeg b * listDeg l') % 2,
                    l'.map Prod.snd, b :: r'.map Prod.snd)) := by
              apply List.map_congr_left
              intro ⟨es, l', r'⟩ _
              simp [add_assoc]
            rw [this]
        -- Combine hstep over insertIntoBlocks d x rest
        have hflat_split : ∀ (ps : List (Int × List (List (Int × α))))
            (f1 f2 f3 f4 : Int × List (List (Int × α)) →
              List (Int × List (List (Int × α)) × List (List (Int × α))))
            (F : Int × List (List (Int × α)) →
              List (Int × List (List (Int × α)) × List (List (Int × α)))),
            (∀ p ∈ ps, (F p).Perm (f1 p ++ f2 p ++ f3 p ++ f4 p)) →
            (ps.flatMap F).Perm
              (ps.flatMap f1 ++ ps.flatMap f2 ++ ps.flatMap f3 ++ ps.flatMap f4) := by
          intro ps f1 f2 f3 f4 F
          induction ps with
          | nil => intro _; simp
          | cons q qs ihq =>
            intro hF
            simp only [List.flatMap_cons]
            have h1 := hF q (List.mem_cons_self ..)
            have h2 := ihq (fun p hp => hF p (List.mem_cons_of_mem _ hp))
            refine (h1.append h2).trans ?_
            -- Rearrange (a1++a2++a3++a4) ++ (b1++b2++b3++b4) to (a1++b1)++(a2++b2)++(a3++b3)++(a4++b4)
            have rearrange : ∀ {γ : Type} (a1 a2 a3 a4 b1 b2 b3 b4 : List γ),
                ((a1 ++ a2 ++ a3 ++ a4) ++ (b1 ++ b2 ++ b3 ++ b4)).Perm
                ((a1 ++ b1) ++ (a2 ++ b2) ++ (a3 ++ b3) ++ (a4 ++ b4)) := by
              intro γ a1 a2 a3 a4 b1 b2 b3 b4
              simp only [List.append_assoc]
              apply List.Perm.append_left
              have p1 : (a2 ++ (a3 ++ (a4 ++ (b1 ++ (b2 ++ (b3 ++ b4)))))).Perm
                  (b1 ++ (a2 ++ (a3 ++ (a4 ++ (b2 ++ (b3 ++ b4)))))) := by
                have := @List.perm_append_comm γ (a2 ++ a3 ++ a4) b1
                simpa only [List.append_assoc] using
                  (List.Perm.append_right (b2 ++ b3 ++ b4) this)
              refine p1.trans ?_
              apply List.Perm.append_left
              apply List.Perm.append_left
              have p2 : (a3 ++ (a4 ++ (b2 ++ (b3 ++ b4)))).Perm
                  (b2 ++ (a3 ++ (a4 ++ (b3 ++ b4)))) := by
                have := @List.perm_append_comm γ (a3 ++ a4) b2
                simpa only [List.append_assoc] using
                  (List.Perm.append_right (b3 ++ b4) this)
              refine p2.trans ?_
              apply List.Perm.append_left
              apply List.Perm.append_left
              have p3 : (a4 ++ (b3 ++ b4)).Perm (b3 ++ (a4 ++ b4)) := by
                have := @List.perm_append_comm γ a4 b3
                simpa only [List.append_assoc] using (List.Perm.append_right b4 this)
              exact p3
            exact rearrange _ _ _ _ _ _ _ _
        have hf := hflat_split (insertIntoBlocks d x rest)
          (fun p => [((p.1 + d * listDeg b) % 2, [b], p.2)])
          (fun p => (splitsProper (tagBlocks p.2)).map fun (es, l', r') =>
            ((p.1 + d * listDeg b + es) % 2, b :: l'.map Prod.snd, r'.map Prod.snd))
          (fun p => [((p.1 + listDeg b * listDeg (tagBlocks rest)) % 2, p.2, [b])])
          (fun p => (splitsProper (tagBlocks p.2)).map fun (es, l', r') =>
            ((p.1 + d * listDeg b + es + listDeg b * listDeg l') % 2,
              l'.map Prod.snd, b :: r'.map Prod.snd))
          (fun p => (splitsProper (tagBlocks (b :: p.2))).map fun (es, l', r') =>
            ((p.1 + d * listDeg b + es) % 2, l'.map Prod.snd, r'.map Prod.snd))
          (fun p hp => by
            simpa only [List.cons_append, List.nil_append, List.append_assoc] using hstep p hp)
        have hsing1 : ((insertIntoBlocks d x rest).flatMap fun p =>
            [((p.1 + d * listDeg b) % 2, [b], p.2)]) =
            (insertIntoBlocks d x rest).map fun (ei, rest') =>
              ((ei + d * listDeg b) % 2, [b], rest') := by
          clear hf hstep ih
          induction insertIntoBlocks d x rest with
          | nil => rfl
          | cons q qs ihq => simp [ihq]
        have hsing3 : ((insertIntoBlocks d x rest).flatMap fun p =>
            [((p.1 + listDeg b * listDeg (tagBlocks rest)) % 2, p.2, [b])]) =
            (insertIntoBlocks d x rest).map fun (ei, rest') =>
              ((ei + listDeg b * listDeg (tagBlocks rest)) % 2, rest', [b]) := by
          clear hf hstep ih
          induction insertIntoBlocks d x rest with
          | nil => rfl
          | cons q qs ihq => simp [ihq]
        rw [hsing1, hsing3] at hf
        exact hf
      -- Now use IH on the two flatMap pieces of hL2!
      have hL2b : ((insertIntoBlocks d x rest).flatMap fun (ei, rest') =>
          (splitsProper (tagBlocks rest')).map fun (es, l', r') =>
            ((ei + d * listDeg b + es) % 2, b :: l'.map Prod.snd, r'.map Prod.snd)).Perm
          ((splitsProper (tagBlocks rest)).flatMap fun (es, l', r') =>
            ((insertIntoBlocks d x (l'.map Prod.snd)).map fun (el, l'') =>
              ((es + (el + d * listDeg b)) % 2, b :: l'', r'.map Prod.snd)) ++
            ((insertIntoBlocks d x (r'.map Prod.snd)).map fun (er, r'') =>
              ((es + d * (listDeg b + listDeg l') + er) % 2, b :: l'.map Prod.snd, r''))) := by
        have h1 := ih.map (fun (e, l, r) => ((e + d * listDeg b) % (2 : Int), b :: l, r))
        refine (perm_of_eq ?_).trans (h1.trans (perm_of_eq ?_))
        · rw [List.map_flatMap]
          apply List.flatMap_congr
          intro ⟨ei, rest'⟩ _
          rw [List.map_map]
          apply List.map_congr_left
          intro ⟨es, l', r'⟩ _
          simp only [Function.comp_apply, Prod.mk.injEq, and_true]
          omega
        · rw [List.map_flatMap]
          apply List.flatMap_congr
          intro ⟨es, l', r'⟩ _
          rw [List.map_append, List.map_map, List.map_map]
          congr 1
          · apply List.map_congr_left
            intro ⟨el, l''⟩ _
            simp only [Function.comp_apply, Prod.mk.injEq, and_true]
            omega
          · apply List.map_congr_left
            intro ⟨er, r''⟩ _
            simp only [Function.comp_apply, Prod.mk.injEq, and_true]
            have : d * (listDeg b + listDeg l') = d * listDeg b + d * listDeg l' := by ring
            rw [this]; omega
      have hL2d : ((insertIntoBlocks d x rest).flatMap fun (ei, rest') =>
          (splitsProper (tagBlocks rest')).map fun (es, l', r') =>
            ((ei + d * listDeg b + es + listDeg b * listDeg l') % 2,
              l'.map Prod.snd, b :: r'.map Prod.snd)).Perm
          ((splitsProper (tagBlocks rest)).flatMap fun (es, l', r') =>
            ((insertIntoBlocks d x (l'.map Prod.snd)).map fun (el, l'') =>
              ((es + listDeg b * listDeg l' + el) % 2, l'', b :: r'.map Prod.snd)) ++
            ((insertIntoBlocks d x (r'.map Prod.snd)).map fun (er, r'') =>
              ((es + listDeg b * listDeg l' + d * listDeg l' + (er + d * listDeg b)) % 2,
                l'.map Prod.snd, b :: r''))) := by
        have h1 := ih.map (fun (e, l, r) =>
          ((e + d * listDeg b + listDeg b * listDeg (tagBlocks l)) % 2, l, b :: r))
        have hdeg_map : ∀ (l' : List (Int × List (Int × α))),
            (∀ p ∈ l', p.1 = listDeg p.2) →
            listDeg (tagBlocks (l'.map Prod.snd)) = listDeg l' := by
          intro l' hl'
          induction l' with
          | nil => rfl
          | cons hd tl ihtl =>
            rcases hd with ⟨d0, b0⟩
            have hd0 : d0 = listDeg b0 := hl' (d0, b0) (List.mem_cons_self ..)
            have htail := ihtl (fun p hp => hl' p (List.mem_cons_of_mem _ hp))
            simp only [List.map_cons, tagBlocks, listDeg] at htail ⊢
            rw [← hd0, htail]
        have htag_sub : ∀ (cs : List (List (Int × α))) (e : Int)
            (l' r' : List (Int × List (Int × α))),
            (e, l', r') ∈ splits (tagBlocks cs) →
            (∀ p ∈ l', p.1 = listDeg p.2) ∧ (∀ p ∈ r', p.1 = listDeg p.2) := by
          intro cs
          induction cs with
          | nil =>
            intro e l' r' h
            simp only [tagBlocks, List.map_nil, splits, List.mem_singleton, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, rfl⟩
            constructor <;> (intro _ h; cases h)
          | cons c cs ihcs =>
            intro e l' r' h
            simp only [tagBlocks, List.map_cons, splits, List.mem_append, List.mem_map] at h
            rcases h with ⟨⟨e0, l0, r0⟩, hm, hEq⟩ | ⟨⟨e0, l0, r0⟩, hm, hEq⟩
            · injection hEq with _ h2'
              injection h2' with hl hr
              subst hl; subst hr
              rcases ihcs _ _ _ hm with ⟨hl0, hr0⟩
              refine ⟨?_, hr0⟩
              intro p hp
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hp
              · rfl
              · exact hl0 p hp
            · injection hEq with _ h2'
              injection h2' with hl hr
              subst hl; subst hr
              rcases ihcs _ _ _ hm with ⟨hl0, hr0⟩
              refine ⟨hl0, ?_⟩
              intro p hp
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hp
              · rfl
              · exact hr0 p hp
        refine (perm_of_eq ?_).trans (h1.trans (perm_of_eq ?_))
        · rw [List.map_flatMap]
          apply List.flatMap_congr
          intro ⟨ei, rest'⟩ _
          rw [List.map_map]
          apply List.map_congr_left
          intro ⟨es, l', r'⟩ hm
          simp only [splitsProper, List.mem_filter] at hm
          have hd_eq := hdeg_map l' (htag_sub rest' es l' r' hm.1).1
          simp only [Function.comp_apply, hd_eq, Prod.mk.injEq, and_true]
          omega
        · rw [List.map_flatMap]
          apply List.flatMap_congr
          intro ⟨es, l', r'⟩ hm
          simp only [splitsProper, List.mem_filter] at hm
          have hd_eq := hdeg_map l' (htag_sub rest es l' r' hm.1).1
          rw [List.map_append, List.map_map, List.map_map]
          congr 1
          · apply List.map_congr_left
            intro ⟨el, l''⟩ hml
            have hd_l'' : listDeg (tagBlocks l'') = d + listDeg l' := by
              rw [insertIntoBlocks_deg hml, hd_eq]
            simp only [Function.comp_apply, hd_l'', Prod.mk.injEq, and_true]
            have : listDeg b * (d + listDeg l') = d * listDeg b + listDeg b * listDeg l' := by ring
            rw [this]; omega
          · apply List.map_congr_left
            intro ⟨er, r''⟩ _
            simp only [Function.comp_apply, hd_eq, Prod.mk.injEq, and_true]
            omega
      -- Now expand RHS using hdecomp_b b!
      have hR := (hdecomp_b b).flatMap_right (fun (es, l', r') =>
        ((insertIntoBlocks d x (l'.map Prod.snd)).map fun (el, l'') =>
          ((es + el) % 2, l'', r'.map Prod.snd)) ++
        ((insertIntoBlocks d x (r'.map Prod.snd)).map fun (er, r'') =>
          ((es + d * listDeg l' + er) % 2, l'.map Prod.snd, r'')))
      refine (hL1.append hL2).trans ?_
      refine List.Perm.trans ?_ hR.symm
      -- Now match each piece of LHS with RHS!
      simp only [List.map_append, List.map_cons, List.map_map, List.flatMap_append,
        List.flatMap_cons, List.flatMap_map, Function.comp_def, hmap_snd_tag, insertIntoBlocks,
        List.map_nil, List.nil_append, List.cons_append, List.singleton_append, listDeg,
        zero_add, add_zero, Int.zero_emod]
      -- Simplify hL1 pieces
      have h1b : (splitsProper (tagBlocks rest)).map
          (fun x_1 => ((x_1.1 + (d + listDeg b) * listDeg x_1.2.1) % 2,
            x_1.2.1.map Prod.snd, ((d, x) :: b) :: x_1.2.2.map Prod.snd)) =
          (splitsProper (tagBlocks rest)).map
            (fun (es, l', r') => ((es + listDeg b * listDeg l' + d * listDeg l') % 2,
              l'.map Prod.snd, ((d, x) :: b) :: r'.map Prod.snd)) := by
        apply List.map_congr_left
        intro ⟨es, l', r'⟩ _
        simp only [Prod.mk.injEq, and_true]
        congr 1; ring
      have h1c : ((d + listDeg b) * listDeg (tagBlocks rest)) % 2 =
          (listDeg b * listDeg (tagBlocks rest) + d * listDeg (tagBlocks rest)) % 2 := by
        congr 1; ring
      -- Split RHS flatMaps of (a :: b ++ c)
      have hRsplit1 : ((splitsProper (tagBlocks rest)).flatMap fun (es, l', r') =>
          (es % 2, ((d, x) :: b) :: l'.map Prod.snd, r'.map Prod.snd) ::
          (((insertIntoBlocks d x (l'.map Prod.snd)).map fun (el, l'') =>
              ((es + (el + d * listDeg b)) % 2, b :: l'', r'.map Prod.snd)) ++
           ((insertIntoBlocks d x (r'.map Prod.snd)).map fun (er, r'') =>
              ((es + d * (listDeg b + listDeg l') + er) % 2, b :: l'.map Prod.snd, r'')))).Perm
          (((splitsProper (tagBlocks rest)).map fun (es, l', r') =>
              (es % 2, ((d, x) :: b) :: l'.map Prod.snd, r'.map Prod.snd)) ++
           ((splitsProper (tagBlocks rest)).flatMap fun (es, l', r') =>
              ((insertIntoBlocks d x (l'.map Prod.snd)).map fun (el, l'') =>
                ((es + (el + d * listDeg b)) % 2, b :: l'', r'.map Prod.snd)) ++
              ((insertIntoBlocks d x (r'.map Prod.snd)).map fun (er, r'') =>
                ((es + d * (listDeg b + listDeg l') + er) % 2, b :: l'.map Prod.snd, r'')))) := by
        clear hL1 hL2 hL2b hL2d hR ih
        induction splitsProper (tagBlocks rest) with
        | nil => simp
        | cons q qs ihq =>
          rcases q with ⟨es, l', r'⟩
          simp only [List.flatMap_cons, List.map_cons, List.cons_append]
          apply List.Perm.cons
          refine (List.Perm.append_left _ ihq).trans ?_
          rw [← List.append_assoc, ← List.append_assoc]
          apply List.Perm.append_right
          exact List.perm_append_comm
      have hRsplit2 : ((splitsProper (tagBlocks rest)).flatMap fun (es, l', r') =>
          (((insertIntoBlocks d x (l'.map Prod.snd)).map fun (el, l'') =>
              ((es + listDeg b * listDeg l' + el) % 2, l'', b :: r'.map Prod.snd)) ++
           (((es + listDeg b * listDeg l' + d * listDeg l') % 2,
              l'.map Prod.snd, ((d, x) :: b) :: r'.map Prod.snd) ::
            ((insertIntoBlocks d x (r'.map Prod.snd)).map fun (er, r'') =>
              ((es + listDeg b * listDeg l' + d * listDeg l' + (er + d * listDeg b)) % 2,
                l'.map Prod.snd, b :: r''))))).Perm
          (((splitsProper (tagBlocks rest)).map fun (es, l', r') =>
              ((es + listDeg b * listDeg l' + d * listDeg l') % 2,
                l'.map Prod.snd, ((d, x) :: b) :: r'.map Prod.snd)) ++
           ((splitsProper (tagBlocks rest)).flatMap fun (es, l', r') =>
              ((insertIntoBlocks d x (l'.map Prod.snd)).map fun (el, l'') =>
                ((es + listDeg b * listDeg l' + el) % 2, l'', b :: r'.map Prod.snd)) ++
              ((insertIntoBlocks d x (r'.map Prod.snd)).map fun (er, r'') =>
                ((es + listDeg b * listDeg l' + d * listDeg l' + (er + d * listDeg b)) % 2,
                  l'.map Prod.snd, b :: r'')))) := by
        clear hL1 hL2 hL2b hL2d hR ih
        induction splitsProper (tagBlocks rest) with
        | nil => simp
        | cons q qs ihq =>
          rcases q with ⟨es, l', r'⟩
          simp only [List.flatMap_cons, List.map_cons, List.cons_append]
          refine (List.perm_middle.append ihq).trans ?_
          simp only [List.cons_append]
          apply List.Perm.cons
          rw [← List.append_assoc, ← List.append_assoc]
          apply List.Perm.append_right
          exact List.perm_append_comm
      have hsing1_eq : ((insertIntoBlocks d x rest).map fun (ei, rest') =>
          ((ei + d * listDeg b) % 2, [b], rest')) =
          ((insertIntoBlocks d x rest).map fun (er, r'') =>
            ((d * listDeg b + er) % 2, [b], r'')) := by
        apply List.map_congr_left; intro ⟨ei, r''⟩ _; simp [add_comm]
      have hsing3_eq : ((insertIntoBlocks d x rest).map fun (ei, rest') =>
          ((ei + listDeg b * listDeg (tagBlocks rest)) % 2, rest', [b])) =
          ((insertIntoBlocks d x rest).map fun (el, l'') =>
            ((listDeg b * listDeg (tagBlocks rest) + el) % 2, l'', [b])) := by
        apply List.map_congr_left; intro ⟨ei, l''⟩ _; simp [add_comm]
      -- Assemble all 8 pieces!
      rw [h1b, h1c, hsing1_eq, hsing3_eq]
      -- Apply hL2b and hL2d on LHS, hRsplit1 and hRsplit2 on RHS
      have hRHS_norm :
          ((0, [(d, x) :: b], rest) ::
            (((insertIntoBlocks d x rest).map fun (er, r'') => ((d * listDeg b + er) % 2, [b], r'')) ++
             (((splitsProper (tagBlocks rest)).flatMap fun (es, l', r') =>
                (es % 2, ((d, x) :: b) :: l'.map Prod.snd, r'.map Prod.snd) ::
                ((insertIntoBlocks d x (l'.map Prod.snd)).map fun (el, l'') =>
                    ((es + (el + d * listDeg b)) % 2, b :: l'', r'.map Prod.snd)) ++
                 (insertIntoBlocks d x (r'.map Prod.snd)).map fun (er, r'') =>
                    ((es + d * (listDeg b + listDeg l') + er) % 2,
                      b :: l'.map Prod.snd, r'')) ++
              (((insertIntoBlocks d x rest).map fun (el, l'') =>
                  ((listDeg b * listDeg (tagBlocks rest) + el) % 2, l'', [b])) ++
               ((listDeg b * listDeg (tagBlocks rest) + d * listDeg (tagBlocks rest)) % 2,
                  rest, [(d, x) :: b]) ::
               ((splitsProper (tagBlocks rest)).flatMap fun (es, l', r') =>
                  ((insertIntoBlocks d x (l'.map Prod.snd)).map fun (el, l'') =>
                      ((es + listDeg b * listDeg l' + el) % 2,
                        l'', b :: r'.map Prod.snd)) ++
                  ((es + listDeg b * listDeg l' + d * listDeg l') % 2,
                    l'.map Prod.snd, ((d, x) :: b) :: r'.map Prod.snd) ::
                  (insertIntoBlocks d x (r'.map Prod.snd)).map fun (er, r'') =>
                    ((es + listDeg b * listDeg l' + d * listDeg l' +
                      (er + d * listDeg b)) % 2,
                      l'.map Prod.snd, b :: r'')))))).Perm
          (((0, [(d, x) :: b], rest) ::
            ((splitsProper (tagBlocks rest)).map fun (es, l', r') =>
                (es % 2, ((d, x) :: b) :: l'.map Prod.snd, r'.map Prod.snd)) ++
            ((listDeg b * listDeg (tagBlocks rest) + d * listDeg (tagBlocks rest)) % 2,
                rest, [(d, x) :: b]) ::
            ((splitsProper (tagBlocks rest)).map fun (es, l', r') =>
                ((es + listDeg b * listDeg l' + d * listDeg l') % 2,
                  l'.map Prod.snd, ((d, x) :: b) :: r'.map Prod.snd))) ++
           (((insertIntoBlocks d x rest).map fun (er, r'') => ((d * listDeg b + er) % 2, [b], r'')) ++
            ((splitsProper (tagBlocks rest)).flatMap fun (es, l', r') =>
              ((insertIntoBlocks d x (l'.map Prod.snd)).map fun (el, l'') =>
                ((es + (el + d * listDeg b)) % 2, b :: l'', r'.map Prod.snd)) ++
              ((insertIntoBlocks d x (r'.map Prod.snd)).map fun (er, r'') =>
                ((es + d * (listDeg b + listDeg l') + er) % 2, b :: l'.map Prod.snd, r''))) ++
            (((insertIntoBlocks d x rest).map fun (el, l'') =>
                ((listDeg b * listDeg (tagBlocks rest) + el) % 2, l'', [b])) ++
             ((splitsProper (tagBlocks rest)).flatMap fun (es, l', r') =>
                ((insertIntoBlocks d x (l'.map Prod.snd)).map fun (el, l'') =>
                  ((es + listDeg b * listDeg l' + el) % 2, l'', b :: r'.map Prod.snd)) ++
                ((insertIntoBlocks d x (r'.map Prod.snd)).map fun (er, r'') =>
                  ((es + listDeg b * listDeg l' + d * listDeg l' + (er + d * listDeg b)) % 2,
                    l'.map Prod.snd, b :: r'')))))) := by
        have hstep1 :
            ((0, [(d, x) :: b], rest) ::
              (((insertIntoBlocks d x rest).map fun (er, r'') => ((d * listDeg b + er) % 2, [b], r'')) ++
               (((splitsProper (tagBlocks rest)).flatMap fun (es, l', r') =>
                  (es % 2, ((d, x) :: b) :: l'.map Prod.snd, r'.map Prod.snd) ::
                  ((insertIntoBlocks d x (l'.map Prod.snd)).map fun (el, l'') =>
                      ((es + (el + d * listDeg b)) % 2, b :: l'', r'.map Prod.snd)) ++
                   (insertIntoBlocks d x (r'.map Prod.snd)).map fun (er, r'') =>
                      ((es + d * (listDeg b + listDeg l') + er) % 2,
                        b :: l'.map Prod.snd, r'')) ++
                (((insertIntoBlocks d x rest).map fun (el, l'') =>
                    ((listDeg b * listDeg (tagBlocks rest) + el) % 2, l'', [b])) ++
                 ((listDeg b * listDeg (tagBlocks rest) + d * listDeg (tagBlocks rest)) % 2,
                    rest, [(d, x) :: b]) ::
                 ((splitsProper (tagBlocks rest)).flatMap fun (es, l', r') =>
                    ((insertIntoBlocks d x (l'.map Prod.snd)).map fun (el, l'') =>
                        ((es + listDeg b * listDeg l' + el) % 2,
                          l'', b :: r'.map Prod.snd)) ++
                    ((es + listDeg b * listDeg l' + d * listDeg l') % 2,
                      l'.map Prod.snd, ((d, x) :: b) :: r'.map Prod.snd) ::
                    (insertIntoBlocks d x (r'.map Prod.snd)).map fun (er, r'') =>
                      ((es + listDeg b * listDeg l' + d * listDeg l' +
                        (er + d * listDeg b)) % 2,
                        l'.map Prod.snd, b :: r'')))))).Perm
            ((0, [(d, x) :: b], rest) ::
              (((insertIntoBlocks d x rest).map fun (er, r'') => ((d * listDeg b + er) % 2, [b], r'')) ++
               ((((splitsProper (tagBlocks rest)).map fun (es, l', r') =>
                    (es % 2, ((d, x) :: b) :: l'.map Prod.snd, r'.map Prod.snd)) ++
                 ((splitsProper (tagBlocks rest)).flatMap fun (es, l', r') =>
                    ((insertIntoBlocks d x (l'.map Prod.snd)).map fun (el, l'') =>
                      ((es + (el + d * listDeg b)) % 2, b :: l'', r'.map Prod.snd)) ++
                    ((insertIntoBlocks d x (r'.map Prod.snd)).map fun (er, r'') =>
                      ((es + d * (listDeg b + listDeg l') + er) % 2, b :: l'.map Prod.snd, r'')))) ++
                (((insertIntoBlocks d x rest).map fun (el, l'') =>
                    ((listDeg b * listDeg (tagBlocks rest) + el) % 2, l'', [b])) ++
                 ((listDeg b * listDeg (tagBlocks rest) + d * listDeg (tagBlocks rest)) % 2,
                    rest, [(d, x) :: b]) ::
                 (((splitsProper (tagBlocks rest)).map fun (es, l', r') =>
                    ((es + listDeg b * listDeg l' + d * listDeg l') % 2,
                      l'.map Prod.snd, ((d, x) :: b) :: r'.map Prod.snd)) ++
                  ((splitsProper (tagBlocks rest)).flatMap fun (es, l', r') =>
                    ((insertIntoBlocks d x (l'.map Prod.snd)).map fun (el, l'') =>
                      ((es + listDeg b * listDeg l' + el) % 2, l'', b :: r'.map Prod.snd)) ++
                    ((insertIntoBlocks d x (r'.map Prod.snd)).map fun (er, r'') =>
                      ((es + listDeg b * listDeg l' + d * listDeg l' + (er + d * listDeg b)) % 2,
                        l'.map Prod.snd, b :: r'')))))))) := by
          apply List.Perm.cons
          apply List.Perm.append_left
          apply List.Perm.append
          · exact hRsplit1
          · exact List.Perm.append_left _ (List.Perm.cons _ hRsplit2)
        refine hstep1.trans ?_
        -- Now just permute the 8 blocks!
        have perm8 : ∀ {γ : Type} (a0 : γ) (b1 a1 b2 b3 : List γ) (a2 : γ) (a3 b4 : List γ),
            (a0 :: (b1 ++ ((a1 ++ b2) ++ (b3 ++ a2 :: (a3 ++ b4))))).Perm
            ((a0 :: a1 ++ a2 :: a3) ++ ((b1 ++ b2) ++ (b3 ++ b4))) := by
          intro γ a0 b1 a1 b2 b3 a2 a3 b4
          simp only [List.cons_append, List.append_assoc]
          apply List.Perm.cons
          have p1 : (b1 ++ (a1 ++ (b2 ++ (b3 ++ a2 :: (a3 ++ b4))))).Perm
              (a1 ++ (b1 ++ (b2 ++ (b3 ++ a2 :: (a3 ++ b4))))) := by
            simpa only [List.cons_append, List.append_assoc] using
              (List.Perm.append_right (b2 ++ b3 ++ a2 :: a3 ++ b4) (@List.perm_append_comm γ b1 a1))
          refine p1.trans ?_
          apply List.Perm.append_left
          have p2 : (b1 ++ (b2 ++ (b3 ++ a2 :: (a3 ++ b4)))).Perm
              (a2 :: (a3 ++ (b1 ++ (b2 ++ (b3 ++ b4))))) := by
            have := @List.perm_append_comm γ (b1 ++ b2 ++ b3) (a2 :: a3)
            simpa only [List.cons_append, List.append_assoc] using
              (List.Perm.append_right b4 this)
          exact p2
        exact perm8 _ _ _ _ _ _ _ _
      conv_rhs => simp only [List.append_assoc, List.singleton_append]
      refine List.Perm.trans ?_ hRHS_norm.symm
      simp only [List.cons_append, List.append_assoc]
      apply List.Perm.cons
      apply List.Perm.append_left
      apply List.Perm.cons
      apply List.Perm.append_left
      apply List.Perm.append_left
      exact hL2b.append (List.Perm.append_left _ hL2d)

lemma partitionsGe2_splitsProper_perm {α : Type} (xs : List (Int × α)) :
    ((partitionsGe2 xs).flatMap fun (e, bs) =>
      (splitsProper (tagBlocks bs)).map fun (e', l', r') =>
        ((e + e') % 2, l'.map Prod.snd, r'.map Prod.snd)).Perm
    ((splitsProper xs).flatMap fun (e0, l, r) =>
      (partitions l).flatMap fun (e1, l') =>
        (partitions r).map fun (e2, r') =>
          ((e0 + e1 + e2) % 2, l', r')) := by
  induction xs with
  | nil => simp [partitionsGe2, partitions, splitsProper, splits]
  | cons hd tl ih =>
    rcases hd with ⟨d, x⟩
    cases tl with
    | nil =>
      simp [partitionsGe2, partitions, splitsProper, splits, insertIntoBlocks]
    | cons hd2 tl2 =>
      set rest := hd2 :: tl2
      have hrest_ne : rest ≠ [] := List.cons_ne_nil _ _
      have hp_rest := partitions_perm_decomp hrest_ne
      have hs_rest := splits_perm_decomp hrest_ne
      -- Express partitionsGe2 ((d, x) :: rest) via partitions rest
      have hpg : (partitionsGe2 ((d, x) :: rest)).Perm
          (((partitions rest).map fun (e, bs) => (e, [(d, x)] :: bs)) ++
           ((partitionsGe2 rest).flatMap fun (e, bs) =>
              (insertIntoBlocks d x bs).map fun (ei, bs') => (e + ei, bs'))) := by
        have h1 : partitions ((d, x) :: rest) =
            (partitions rest).flatMap (fun (e, bs) =>
              (e, [(d, x)] :: bs) ::
              (insertIntoBlocks d x bs).map fun (ei, bs') => (e + ei, bs')) := rfl
        have h2 : (partitions ((d, x) :: rest)).Perm
            (((partitions rest).map fun (e, bs) => (e, [(d, x)] :: bs)) ++
             ((partitions rest).flatMap fun (e, bs) =>
                (insertIntoBlocks d x bs).map fun (ei, bs') => (e + ei, bs'))) := by
          rw [h1]
          clear ih hp_rest hs_rest
          induction partitions rest with
          | nil => simp
          | cons q qs ihq =>
            rcases q with ⟨e, bs⟩
            simp only [List.flatMap_cons, List.map_cons, List.cons_append]
            apply List.Perm.cons
            refine (List.Perm.append_left _ ihq).trans ?_
            rw [← List.append_assoc, ← List.append_assoc]
            apply List.Perm.append_right
            exact List.perm_append_comm
        have hf := h2.filter (fun (_, bs) => decide (bs.length ≥ 2))
        rw [List.filter_append] at hf
        have hfa : (((partitions rest).map fun (e, bs) => (e, [(d, x)] :: bs)).filter
            fun (_, bs) => decide (bs.length ≥ 2)) =
            (partitions rest).map fun (e, bs) => (e, [(d, x)] :: bs) := by
          rw [List.filter_eq_self]
          intro ⟨e, bs⟩ hm
          simp only [List.mem_map] at hm
          rcases hm with ⟨⟨e0, bs0⟩, hm0, hEq⟩
          injection hEq with _ hbs
          subst hbs
          rcases partitions_props hm0 with ⟨_, hsum, _⟩
          have hpos : bs0.length ≥ 1 := by
            cases bs0 with
            | nil => simp [rest] at hsum
            | cons _ _ => simp
          simp only [List.length_cons, decide_eq_true_eq]
          omega
        have hfb : (((partitions rest).flatMap fun (e, bs) =>
            (insertIntoBlocks d x bs).map fun (ei, bs') => (e + ei, bs')).filter
            fun (_, bs) => decide (bs.length ≥ 2)).Perm
            ((partitionsGe2 rest).flatMap fun (e, bs) =>
              (insertIntoBlocks d x bs).map fun (ei, bs') => (e + ei, bs')) := by
          have hfp := (hp_rest.flatMap_right (fun (e, bs) =>
            (insertIntoBlocks d x bs).map fun (ei, bs') => (e + ei, bs'))).filter
            (fun (_, bs) => decide (bs.length ≥ 2))
          simp only [List.flatMap_cons, insertIntoBlocks, List.map_nil, List.map_cons,
            add_zero, List.cons_append, List.nil_append, List.filter_cons, List.length_cons,
            List.length_nil, ge_iff_le, Nat.reduceLeDiff, decide_false] at hfp
          have hall : (((partitionsGe2 rest).flatMap fun (e, bs) =>
              (insertIntoBlocks d x bs).map fun (ei, bs') => (e + ei, bs')).filter
              fun (_, bs) => decide (bs.length ≥ 2)) =
              (partitionsGe2 rest).flatMap fun (e, bs) =>
                (insertIntoBlocks d x bs).map fun (ei, bs') => (e + ei, bs') := by
            rw [List.filter_eq_self]
            intro ⟨e, bs⟩ hm
            simp only [List.mem_flatMap, List.mem_map] at hm
            rcases hm with ⟨⟨e0, bs0⟩, hm0, ⟨e1, bs1⟩, hins, hEq⟩
            injection hEq with _ hbs
            subst hbs
            simp only [partitionsGe2, List.mem_filter, decide_eq_true_eq] at hm0
            rcases partitions_props hm0.1 with ⟨hne0, _, _⟩
            rcases insertIntoBlocks_mem_nonempty hins hne0 with ⟨_, hlen⟩
            have hlen0 : bs0.length ≥ 2 := hm0.2
            simp only [decide_eq_true_eq]
            exact hlen.symm ▸ hlen0
          rw [hall] at hfp
          exact hfp
        rw [hfa] at hf
        exact hf.trans (List.Perm.append_left _ hfb)
      -- Express splitsProper ((d, x) :: rest) via splitsProper rest
      have hsp_rec : (splitsProper ((d, x) :: rest)).Perm
          (((0, [(d, x)], rest) ::
            (splitsProper rest).map (fun (e, l, r) => (e, (d, x) :: l, r))) ++
           ((d * listDeg rest, rest, [(d, x)]) ::
            (splitsProper rest).map (fun (e, l, r) => (e + d * listDeg l, l, (d, x) :: r)))) := by
        have hm1 := hs_rest.map (fun (e, l, r) => (e, (d, x) :: l, r))
        have hm2 := hs_rest.map (fun (e, l, r) => (e + d * listDeg l, l, (d, x) :: r))
        have hsp : splitsProper ((d, x) :: rest) =
            ((splits rest).map (fun (e, l, r) => (e, (d, x) :: l, r))).filter
              (fun (_, l, r) => !l.isEmpty && !r.isEmpty) ++
            ((splits rest).map (fun (e, l, r) => (e + d * listDeg l, l, (d, x) :: r))).filter
              (fun (_, l, r) => !l.isEmpty && !r.isEmpty) := by
          simp [splitsProper, splits, List.filter_append]
        rw [hsp]
        apply List.Perm.append
        · have hf1 := hm1.filter (fun (_, l, r) => !l.isEmpty && !r.isEmpty)
          simp only [List.map_cons, List.filter_cons, List.isEmpty_cons, List.isEmpty_nil,
            Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true, rest] at hf1
          have hkeep : ((splitsProper (hd2 :: tl2)).map
              (fun (e, l, r) => (e, (d, x) :: l, r))).filter
              (fun (_, l, r) => !l.isEmpty && !r.isEmpty) =
              (splitsProper (hd2 :: tl2)).map (fun (e, l, r) => (e, (d, x) :: l, r)) := by
            rw [List.filter_eq_self]
            intro ⟨e, l, r⟩ hm
            simp only [List.mem_map] at hm
            rcases hm with ⟨⟨e0, l0, r0⟩, hm0, hEq⟩
            injection hEq with _ h2'
            injection h2' with hl hr
            subst hl; subst hr
            simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm0
            simp [hm0.2.2]
          rw [hkeep] at hf1
          exact hf1
        · have hf2 := hm2.filter (fun (_, l, r) => !l.isEmpty && !r.isEmpty)
          simp only [List.map_cons, List.filter_cons, List.isEmpty_cons, List.isEmpty_nil,
            Bool.not_false, Bool.not_true, Bool.and_true,
            zero_add, rest] at hf2
          have hkeep : ((splitsProper (hd2 :: tl2)).map
              (fun (e, l, r) => (e + d * listDeg l, l, (d, x) :: r))).filter
              (fun (_, l, r) => !l.isEmpty && !r.isEmpty) =
              (splitsProper (hd2 :: tl2)).map (fun (e, l, r) => (e + d * listDeg l, l, (d, x) :: r)) := by
            rw [List.filter_eq_self]
            intro ⟨e, l, r⟩ hm
            simp only [List.mem_map] at hm
            rcases hm with ⟨⟨e0, l0, r0⟩, hm0, hEq⟩
            injection hEq with _ h2'
            injection h2' with hl hr
            subst hl; subst hr
            simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm0
            simp [hm0.2.1]
          rw [hkeep] at hf2
          exact hf2
      -- Apply hpg on LHS!
      have hLHS1 := hpg.flatMap_right (fun (e, bs) =>
        (splitsProper (tagBlocks bs)).map fun (e', l', r') =>
          ((e + e') % 2, l'.map Prod.snd, r'.map Prod.snd))
      rw [List.flatMap_append] at hLHS1
      -- Part A of LHS: (e, [(d, x)] :: bs) for (e, bs) ∈ partitions rest
      have hmap_snd_tag : ∀ (cs : List (List (Int × α))), (tagBlocks cs).map Prod.snd = cs := by
        intro cs; simp [tagBlocks, List.map_map, Function.comp_def]
      have hPartA : (((partitions rest).map fun (e, bs) => (e, [(d, x)] :: bs)).flatMap fun (e, bs) =>
          (splitsProper (tagBlocks bs)).map fun (e', l', r') =>
            ((e + e') % 2, l'.map Prod.snd, r'.map Prod.snd)).Perm
          (((partitions rest).map fun (e, bs) => (e % 2, [[(d, x)]], bs)) ++
           ((partitions rest).map fun (e, bs) => ((e + d * listDeg rest) % 2, bs, [[(d, x)]])) ++
           ((partitionsGe2 rest).flatMap fun (e, bs) =>
              (splitsProper (tagBlocks bs)).map fun (e', l', r') =>
                ((e + e') % 2, [(d, x)] :: l'.map Prod.snd, r'.map Prod.snd)) ++
           ((partitionsGe2 rest).flatMap fun (e, bs) =>
              (splitsProper (tagBlocks bs)).map fun (e', l', r') =>
                ((e + e' + d * listDeg l') % 2, l'.map Prod.snd, [(d, x)] :: r'.map Prod.snd))) := by
        rw [List.flatMap_map]
        have hstepA : ∀ (p : Int × List (List (Int × α))),
            p ∈ partitions rest →
            ((splitsProper (tagBlocks ([(d, x)] :: p.2))).map fun (e', l', r') =>
              ((p.1 + e') % 2, l'.map Prod.snd, r'.map Prod.snd)).Perm
            ([((p.1 % 2), [[(d, x)]], p.2)] ++
             [((p.1 + d * listDeg rest) % 2, p.2, [[(d, x)]])] ++
             ((splitsProper (tagBlocks p.2)).map fun (e', l', r') =>
                ((p.1 + e') % 2, [(d, x)] :: l'.map Prod.snd, r'.map Prod.snd)) ++
             ((splitsProper (tagBlocks p.2)).map fun (e', l', r') =>
                ((p.1 + e' + d * listDeg l') % 2, l'.map Prod.snd, [(d, x)] :: r'.map Prod.snd))) := by
          intro ⟨e, bs⟩ hmem
          rcases partitions_props hmem with ⟨_, hsum, hdeg⟩
          have hne_bs : tagBlocks bs ≠ [] := by
            cases bs with
            | nil => simp [rest] at hsum
            | cons _ _ => exact List.cons_ne_nil _ _
          have hd_bs := splits_perm_decomp hne_bs
          have hsp_dx : (splitsProper (tagBlocks ([(d, x)] :: bs))).Perm
              (((0, [(d, [(d, x)])], tagBlocks bs) ::
                (splitsProper (tagBlocks bs)).map (fun (e', l', r') => (e', (d, [(d, x)]) :: l', r'))) ++
               ((d * listDeg (tagBlocks bs), tagBlocks bs, [(d, [(d, x)])]) ::
                (splitsProper (tagBlocks bs)).map (fun (e', l', r') =>
                  (e' + d * listDeg l', l', (d, [(d, x)]) :: r')))) := by
            have hm1 := hd_bs.map (fun (e', l', r') => (e', (d, [(d, x)]) :: l', r'))
            have hm2 := hd_bs.map (fun (e', l', r') => (e' + d * listDeg l', l', (d, [(d, x)]) :: r'))
            have hsp : splitsProper (tagBlocks ([(d, x)] :: bs)) =
                ((splits (tagBlocks bs)).map (fun (e', l', r') => (e', (d, [(d, x)]) :: l', r'))).filter
                  (fun (_, l', r') => !l'.isEmpty && !r'.isEmpty) ++
                ((splits (tagBlocks bs)).map (fun (e', l', r') =>
                  (e' + d * listDeg l', l', (d, [(d, x)]) :: r'))).filter
                  (fun (_, l', r') => !l'.isEmpty && !r'.isEmpty) := by
              simp [splitsProper, tagBlocks, splits, listDeg, List.filter_append]
            rw [hsp]
            apply List.Perm.append
            · have hf1 := hm1.filter (fun (_, l', r') => !l'.isEmpty && !r'.isEmpty)
              have hne_tag : (tagBlocks bs).isEmpty = false := by
                cases h : tagBlocks bs with
                | nil => exact absurd h hne_bs
                | cons _ _ => rfl
              simp only [List.map_cons, List.filter_cons, List.isEmpty_cons, List.isEmpty_nil,
                Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true, hne_tag] at hf1
              have hkeep : ((splitsProper (tagBlocks bs)).map
                  (fun (e', l', r') => (e', (d, [(d, x)]) :: l', r'))).filter
                  (fun (_, l', r') => !l'.isEmpty && !r'.isEmpty) =
                  (splitsProper (tagBlocks bs)).map
                    (fun (e', l', r') => (e', (d, [(d, x)]) :: l', r')) := by
                rw [List.filter_eq_self]
                intro ⟨e', l', r'⟩ hm
                simp only [List.mem_map] at hm
                rcases hm with ⟨⟨e0, l0, r0⟩, hm0, hEq⟩
                injection hEq with _ h2'
                injection h2' with hl hr
                subst hl; subst hr
                simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm0
                simp [hm0.2.2]
              rw [hkeep] at hf1
              exact hf1
            · have hf2 := hm2.filter (fun (_, l', r') => !l'.isEmpty && !r'.isEmpty)
              have hne_tag : (tagBlocks bs).isEmpty = false := by
                cases h : tagBlocks bs with
                | nil => exact absurd h hne_bs
                | cons _ _ => rfl
              simp only [List.map_cons, List.filter_cons, List.isEmpty_cons, List.isEmpty_nil,
                Bool.not_false, Bool.not_true, Bool.and_true,
                zero_add, hne_tag] at hf2
              have hkeep : ((splitsProper (tagBlocks bs)).map
                  (fun (e', l', r') => (e' + d * listDeg l', l', (d, [(d, x)]) :: r'))).filter
                  (fun (_, l', r') => !l'.isEmpty && !r'.isEmpty) =
                  (splitsProper (tagBlocks bs)).map
                    (fun (e', l', r') => (e' + d * listDeg l', l', (d, [(d, x)]) :: r')) := by
                rw [List.filter_eq_self]
                intro ⟨e', l', r'⟩ hm
                simp only [List.mem_map] at hm
                rcases hm with ⟨⟨e0, l0, r0⟩, hm0, hEq⟩
                injection hEq with _ h2'
                injection h2' with hl hr
                subst hl; subst hr
                simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm0
                simp [hm0.2.1]
              rw [hkeep] at hf2
              exact hf2
          have hmp := hsp_dx.map (fun (e', l', r') =>
            ((e + e') % 2, l'.map Prod.snd, r'.map Prod.snd))
          simp only [List.map_append, List.map_cons, List.map_nil, List.map_map,
            Function.comp_def, add_zero, hmap_snd_tag, hdeg] at hmp
          refine hmp.trans ?_
          simp only [List.cons_append, List.nil_append]
          apply List.Perm.cons
          have hadd : (splitsProper (tagBlocks bs)).map
              (fun x_1 => ((e + (x_1.1 + d * listDeg x_1.2.1)) % 2,
                x_1.2.1.map Prod.snd, [(d, x)] :: x_1.2.2.map Prod.snd)) =
              (splitsProper (tagBlocks bs)).map
                (fun (e', l', r') => ((e + e' + d * listDeg l') % 2,
                  l'.map Prod.snd, [(d, x)] :: r'.map Prod.snd)) := by
            apply List.map_congr_left; intro ⟨e', l', r'⟩ _; simp [add_assoc]
          rw [hadd]
          exact List.perm_middle
        -- Combine hstepA over partitions rest, and note splitsProper [rest] = []!
        have hflat4 : ∀ (ps : List (Int × List (List (Int × α))))
            (f1 f2 f3 f4 F : Int × List (List (Int × α)) →
              List (Int × List (List (Int × α)) × List (List (Int × α)))),
            (∀ p ∈ ps, (F p).Perm (f1 p ++ f2 p ++ f3 p ++ f4 p)) →
            (ps.flatMap F).Perm
              (ps.flatMap f1 ++ ps.flatMap f2 ++ ps.flatMap f3 ++ ps.flatMap f4) := by
          intro ps f1 f2 f3 f4 F hF
          induction ps with
          | nil => simp
          | cons q qs ihq =>
            simp only [List.flatMap_cons]
            have h1 := hF q (List.mem_cons_self ..)
            have h2 := ihq (fun p hp => hF p (List.mem_cons_of_mem _ hp))
            refine (h1.append h2).trans ?_
            have rearrange : ∀ {γ : Type} (a1 a2 a3 a4 b1 b2 b3 b4 : List γ),
                ((a1 ++ a2 ++ a3 ++ a4) ++ (b1 ++ b2 ++ b3 ++ b4)).Perm
                ((a1 ++ b1) ++ (a2 ++ b2) ++ (a3 ++ b3) ++ (a4 ++ b4)) := by
              intro γ a1 a2 a3 a4 b1 b2 b3 b4
              simp only [List.append_assoc]
              apply List.Perm.append_left
              have p1 : (a2 ++ (a3 ++ (a4 ++ (b1 ++ (b2 ++ (b3 ++ b4)))))).Perm
                  (b1 ++ (a2 ++ (a3 ++ (a4 ++ (b2 ++ (b3 ++ b4)))))) := by
                simpa only [List.append_assoc] using
                  (List.Perm.append_right (b2 ++ b3 ++ b4) (@List.perm_append_comm γ (a2 ++ a3 ++ a4) b1))
              refine p1.trans ?_
              apply List.Perm.append_left
              apply List.Perm.append_left
              have p2 : (a3 ++ (a4 ++ (b2 ++ (b3 ++ b4)))).Perm
                  (b2 ++ (a3 ++ (a4 ++ (b3 ++ b4)))) := by
                simpa only [List.append_assoc] using
                  (List.Perm.append_right (b3 ++ b4) (@List.perm_append_comm γ (a3 ++ a4) b2))
              refine p2.trans ?_
              apply List.Perm.append_left
              apply List.Perm.append_left
              simpa only [List.append_assoc] using
                (List.Perm.append_right b4 (@List.perm_append_comm γ a4 b3))
            exact rearrange _ _ _ _ _ _ _ _
        have hcomb := hflat4 (partitions rest)
          (fun p => [(p.1 % 2, [[(d, x)]], p.2)])
          (fun p => [((p.1 + d * listDeg rest) % 2, p.2, [[(d, x)]])])
          (fun p => (splitsProper (tagBlocks p.2)).map fun (e', l', r') =>
            ((p.1 + e') % 2, [(d, x)] :: l'.map Prod.snd, r'.map Prod.snd))
          (fun p => (splitsProper (tagBlocks p.2)).map fun (e', l', r') =>
            ((p.1 + e' + d * listDeg l') % 2, l'.map Prod.snd, [(d, x)] :: r'.map Prod.snd))
          (fun p => (splitsProper (tagBlocks ([(d, x)] :: p.2))).map fun (e', l', r') =>
            ((p.1 + e') % 2, l'.map Prod.snd, r'.map Prod.snd))
          hstepA
        have hs1 : ((partitions rest).flatMap fun p => [(p.1 % 2, [[(d, x)]], p.2)]) =
            (partitions rest).map fun (e, bs) => (e % 2, [[(d, x)]], bs) := by
          clear hcomb hstepA ih; induction partitions rest with | nil => rfl | cons q qs ihq => simp [ihq]
        have hs2 : ((partitions rest).flatMap fun p => [((p.1 + d * listDeg rest) % 2, p.2, [[(d, x)]])]) =
            (partitions rest).map fun (e, bs) => ((e + d * listDeg rest) % 2, bs, [[(d, x)]]) := by
          clear hcomb hstepA ih; induction partitions rest with | nil => rfl | cons q qs ihq => simp [ihq]
        have hs3 : ((partitions rest).flatMap fun (e, bs) =>
            (splitsProper (tagBlocks bs)).map fun (e', l', r') =>
              ((e + e') % 2, [(d, x)] :: l'.map Prod.snd, r'.map Prod.snd)).Perm
            ((partitionsGe2 rest).flatMap fun (e, bs) =>
              (splitsProper (tagBlocks bs)).map fun (e', l', r') =>
                ((e + e') % 2, [(d, x)] :: l'.map Prod.snd, r'.map Prod.snd)) := by
          have hp := hp_rest.flatMap_right (fun (e, bs) =>
            (splitsProper (tagBlocks bs)).map fun (e', l', r') =>
              ((e + e') % 2, [(d, x)] :: l'.map Prod.snd, r'.map Prod.snd))
          simpa [tagBlocks, splitsProper, splits] using hp
        have hs4 : ((partitions rest).flatMap fun (e, bs) =>
            (splitsProper (tagBlocks bs)).map fun (e', l', r') =>
              ((e + e' + d * listDeg l') % 2, l'.map Prod.snd, [(d, x)] :: r'.map Prod.snd)).Perm
            ((partitionsGe2 rest).flatMap fun (e, bs) =>
              (splitsProper (tagBlocks bs)).map fun (e', l', r') =>
                ((e + e' + d * listDeg l') % 2, l'.map Prod.snd, [(d, x)] :: r'.map Prod.snd)) := by
          have hp := hp_rest.flatMap_right (fun (e, bs) =>
            (splitsProper (tagBlocks bs)).map fun (e', l', r') =>
              ((e + e' + d * listDeg l') % 2, l'.map Prod.snd, [(d, x)] :: r'.map Prod.snd))
          simpa [tagBlocks, splitsProper, splits] using hp
        rw [hs1, hs2] at hcomb
        exact hcomb.trans ((((List.Perm.refl _).append (List.Perm.refl _)).append hs3).append hs4)
      -- Part B of LHS: insertIntoBlocks on partitionsGe2 rest, using insertIntoBlocks_splitsProper_perm!
      have hPartB : (((partitionsGe2 rest).flatMap fun (e, bs) =>
          (insertIntoBlocks d x bs).map fun (ei, bs') => (e + ei, bs')).flatMap fun (e, bs) =>
            (splitsProper (tagBlocks bs)).map fun (e', l', r') =>
              ((e + e') % 2, l'.map Prod.snd, r'.map Prod.snd)).Perm
          ((partitionsGe2 rest).flatMap fun (e, bs) =>
            (splitsProper (tagBlocks bs)).flatMap fun (es, l', r') =>
              ((insertIntoBlocks d x (l'.map Prod.snd)).map fun (el, l'') =>
                ((e + es + el) % 2, l'', r'.map Prod.snd)) ++
              ((insertIntoBlocks d x (r'.map Prod.snd)).map fun (er, r'') =>
                ((e + es + d * listDeg l' + er) % 2, l'.map Prod.snd, r''))) := by
        rw [List.flatMap_assoc]
        apply List.Perm.flatMap_left
        intro ⟨e, bs⟩ _
        dsimp only
        rw [List.flatMap_map]
        have h1 := (insertIntoBlocks_splitsProper_perm d x bs).map
          (fun (e0, l, r) => ((e + e0) % (2 : Int), l, r))
        refine (perm_of_eq ?_).trans (h1.trans (perm_of_eq ?_))
        · rw [List.map_flatMap]
          apply List.flatMap_congr
          intro ⟨ei, bs'⟩ _
          rw [List.map_map]
          apply List.map_congr_left
          intro ⟨es, l', r'⟩ _
          simp only [Function.comp_apply, Prod.mk.injEq, and_true]
          omega
        · rw [List.map_flatMap]
          apply List.flatMap_congr
          intro ⟨es, l', r'⟩ _
          rw [List.map_append, List.map_map, List.map_map]
          congr 1
          · apply List.map_congr_left
            intro ⟨el, l''⟩ _
            simp only [Function.comp_apply, Prod.mk.injEq, and_true]
            omega
          · apply List.map_congr_left
            intro ⟨er, r''⟩ _
            simp only [Function.comp_apply, Prod.mk.injEq, and_true]
            omega
      -- Combine the two pieces of Part A (with splitsProper) and Part B using ih!
      have hdeg_map : ∀ (l' : List (Int × List (Int × α))),
          (∀ p ∈ l', p.1 = listDeg p.2) →
          listDeg (tagBlocks (l'.map Prod.snd)) = listDeg l' := by
        intro l' hl'
        induction l' with
        | nil => rfl
        | cons h0 t0 iht0 =>
          rcases h0 with ⟨d0, b0⟩
          have hd0 : d0 = listDeg b0 := hl' (d0, b0) (List.mem_cons_self ..)
          have htail := iht0 (fun p hp => hl' p (List.mem_cons_of_mem _ hp))
          simp only [List.map_cons, tagBlocks, listDeg] at htail ⊢
          rw [← hd0, htail]
      have htag_sub : ∀ (cs : List (List (Int × α))) (e : Int)
          (l' r' : List (Int × List (Int × α))),
          (e, l', r') ∈ splits (tagBlocks cs) →
          (∀ p ∈ l', p.1 = listDeg p.2) ∧ (∀ p ∈ r', p.1 = listDeg p.2) := by
        intro cs
        induction cs with
        | nil =>
          intro e l' r' h
          simp only [tagBlocks, List.map_nil, splits, List.mem_singleton, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, rfl⟩
          constructor <;> (intro _ h; cases h)
        | cons c cs ihcs =>
          intro e l' r' h
          simp only [tagBlocks, List.map_cons, splits, List.mem_append, List.mem_map] at h
          rcases h with ⟨⟨e0, l0, r0⟩, hm, hEq⟩ | ⟨⟨e0, l0, r0⟩, hm, hEq⟩
          · injection hEq with _ h2'
            injection h2' with hl hr
            subst hl; subst hr
            rcases ihcs _ _ _ hm with ⟨hl0, hr0⟩
            refine ⟨?_, hr0⟩
            intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · rfl
            · exact hl0 p hp
          · injection hEq with _ h2'
            injection h2' with hl hr
            subst hl; subst hr
            rcases ihcs _ _ _ hm with ⟨hl0, hr0⟩
            refine ⟨hl0, ?_⟩
            intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · rfl
            · exact hr0 p hp
      let stepL : List (Int × List (List (Int × α)) × List (List (Int × α))) :=
          ((partitionsGe2 rest).flatMap fun ((e : Int), (bs : List (List (Int × α)))) =>
              (splitsProper (tagBlocks bs)).map
                fun ((e' : Int), (l' : List (Int × List (Int × α))), (r' : List (Int × List (Int × α)))) =>
                ((e + e') % (2 : Int), [(d, x)] :: l'.map Prod.snd, r'.map Prod.snd)) ++
           ((partitionsGe2 rest).flatMap fun ((e : Int), (bs : List (List (Int × α)))) =>
              (splitsProper (tagBlocks bs)).map
                fun ((e' : Int), (l' : List (Int × List (Int × α))), (r' : List (Int × List (Int × α)))) =>
                ((e + e' + d * listDeg l') % (2 : Int), l'.map Prod.snd, [(d, x)] :: r'.map Prod.snd)) ++
           ((partitionsGe2 rest).flatMap fun ((e : Int), (bs : List (List (Int × α)))) =>
              (splitsProper (tagBlocks bs)).flatMap
                fun ((es : Int), (l' : List (Int × List (Int × α))), (r' : List (Int × List (Int × α)))) =>
                ((insertIntoBlocks d x (l'.map Prod.snd)).map fun ((el : Int), l'') =>
                  ((e + es + el) % (2 : Int), l'', r'.map Prod.snd)) ++
                ((insertIntoBlocks d x (r'.map Prod.snd)).map fun ((er : Int), r'') =>
                  ((e + es + d * listDeg l' + er) % (2 : Int), l'.map Prod.snd, r'')))
      let stepR : List (Int × List (List (Int × α)) × List (List (Int × α))) :=
          ((splitsProper rest).flatMap fun (e0, l, r) =>
              (partitions ((d, x) :: l)).flatMap fun (e1, l') =>
                (partitions r).map fun (e2, r') =>
                  ((e0 + e1 + e2) % 2, l', r')) ++
           ((splitsProper rest).flatMap fun (e0, l, r) =>
              (partitions l).flatMap fun (e1, l') =>
                (partitions ((d, x) :: r)).map fun (e2, r') =>
                  ((e0 + d * listDeg l + e1 + e2) % 2, l', r'))
      have hIH_step : stepL.Perm stepR := by
        -- Apply ih.flatMap with the step function!
        let stepFn : Int × List (List (Int × α)) × List (List (Int × α)) →
            List (Int × List (List (Int × α)) × List (List (Int × α))) :=
          fun (e, l', r') =>
            ((e % 2, [(d, x)] :: l', r') ::
              (insertIntoBlocks d x l').map fun (el, l'') => ((e + el) % 2, l'', r')) ++
            (((e + d * listDeg (tagBlocks l')) % 2, l', [(d, x)] :: r') ::
              (insertIntoBlocks d x r').map fun (er, r'') =>
                ((e + d * listDeg (tagBlocks l') + er) % 2, l', r''))
        have hih_fm := ih.flatMap_right stepFn
        -- Show LHS permutes to (LHS_ih).flatMap stepFn
        have hL_match :
            stepL.Perm
            (((partitionsGe2 rest).flatMap fun ((e : Int), (bs : List (List (Int × α)))) =>
                (splitsProper (tagBlocks bs)).map
                  fun ((e' : Int), (l' : List (Int × List (Int × α))), (r' : List (Int × List (Int × α)))) =>
                  ((e + e') % (2 : Int), l'.map Prod.snd, r'.map Prod.snd)).flatMap stepFn) := by
          dsimp only [stepL]
          rw [List.flatMap_assoc]
          have hflat3 : ∀ {β γ : Type} (l : List β) (f1 f2 f3 : β → List γ),
              (l.flatMap f1 ++ l.flatMap f2 ++ l.flatMap f3).Perm
              (l.flatMap fun x => f1 x ++ f2 x ++ f3 x) := by
            intro β γ l f1 f2 f3
            induction l with
            | nil => simp
            | cons q qs ihq =>
              simp only [List.flatMap_cons]
              have rearrange : ∀ (a1 a2 a3 b1 b2 b3 : List γ),
                  ((a1 ++ b1) ++ (a2 ++ b2) ++ (a3 ++ b3)).Perm
                  ((a1 ++ a2 ++ a3) ++ (b1 ++ b2 ++ b3)) := by
                intro a1 a2 a3 b1 b2 b3
                simp only [List.append_assoc]
                apply List.Perm.append_left
                have p1 : (b1 ++ (a2 ++ (b2 ++ (a3 ++ b3)))).Perm
                    (a2 ++ (b1 ++ (b2 ++ (a3 ++ b3)))) := by
                  simpa only [List.append_assoc] using
                    (List.Perm.append_right (b2 ++ a3 ++ b3) (@List.perm_append_comm γ b1 a2))
                refine p1.trans ?_
                apply List.Perm.append_left
                have p2 : (b1 ++ (b2 ++ (a3 ++ b3))).Perm (a3 ++ (b1 ++ (b2 ++ b3))) := by
                  simpa only [List.append_assoc] using
                    (List.Perm.append_right b3 (@List.perm_append_comm γ (b1 ++ b2) a3))
                exact p2
              exact (rearrange _ _ _ _ _ _).trans (List.Perm.append_left _ ihq)
          refine (hflat3 (partitionsGe2 rest) _ _ _).trans ?_
          apply List.Perm.flatMap_left
          intro ⟨e, bs⟩ _
          rw [List.flatMap_map]
          have hmap_fm : ∀ {β γ : Type} (l : List β) (f1 f2 : β → γ) (f3 f4 : β → List γ),
              (l.map f1 ++ l.map f2 ++ l.flatMap (fun x => f3 x ++ f4 x)).Perm
              (l.flatMap fun x => (f1 x :: f3 x) ++ (f2 x :: f4 x)) := by
            intro β γ l f1 f2 f3 f4
            induction l with
            | nil => simp
            | cons q qs ihq =>
              simp only [List.map_cons, List.flatMap_cons, List.cons_append]
              apply List.Perm.cons
              have p1 : (qs.map f1 ++ f2 q :: qs.map f2 ++ (f3 q ++ f4 q ++
                  qs.flatMap fun x => f3 x ++ f4 x)).Perm
                  ((f3 q ++ f2 q :: f4 q) ++
                    (qs.map f1 ++ qs.map f2 ++ qs.flatMap fun x => f3 x ++ f4 x)) := by
                have s1 : (qs.map f1 ++ f2 q :: qs.map f2).Perm
                    (f2 q :: (qs.map f1 ++ qs.map f2)) := List.perm_middle
                refine (s1.append_right _).trans ?_
                simp only [List.cons_append, List.append_assoc]
                have s2 : (qs.map f1 ++ (qs.map f2 ++ (f3 q ++ (f4 q ++
                    qs.flatMap fun x => f3 x ++ f4 x)))).Perm
                    ((f3 q ++ f4 q) ++ (qs.map f1 ++ (qs.map f2 ++
                      qs.flatMap fun x => f3 x ++ f4 x))) := by
                  simpa only [List.append_assoc] using
                    (List.Perm.append_right (qs.flatMap fun x => f3 x ++ f4 x)
                      (@List.perm_append_comm γ (qs.map f1 ++ qs.map f2) (f3 q ++ f4 q)))
                refine (List.Perm.cons _ s2).trans ?_
                simpa only [List.cons_append, List.nil_append, List.append_assoc] using
                  (List.Perm.append_right (f4 q ++ qs.map f1 ++ qs.map f2 ++
                    qs.flatMap fun x => f3 x ++ f4 x)
                    (List.perm_middle (l₁ := f3 q) (a := f2 q) (l₂ := []))).symm
              simpa only [List.cons_append, List.append_assoc] using
                p1.trans (List.Perm.append_left _ ihq)
          refine (hmap_fm (splitsProper (tagBlocks bs)) _ _ _ _).trans ?_
          have hcongr : ∀ p ∈ splitsProper (tagBlocks bs),
              ((((e + p.1) % 2, [(d, x)] :: p.2.1.map Prod.snd, p.2.2.map Prod.snd) ::
                (insertIntoBlocks d x (p.2.1.map Prod.snd)).map fun (el, l'') =>
                  ((e + p.1 + el) % 2, l'', p.2.2.map Prod.snd)) ++
               (((e + p.1 + d * listDeg p.2.1) % 2, p.2.1.map Prod.snd,
                  [(d, x)] :: p.2.2.map Prod.snd) ::
                (insertIntoBlocks d x (p.2.2.map Prod.snd)).map fun (er, r'') =>
                  ((e + p.1 + d * listDeg p.2.1 + er) % 2, p.2.1.map Prod.snd, r''))) =
              stepFn ((e + p.1) % 2, p.2.1.map Prod.snd, p.2.2.map Prod.snd) := by
            intro ⟨es, l', r'⟩ hm
            simp only [splitsProper, List.mem_filter] at hm
            have hd_eq := hdeg_map l' (htag_sub bs es l' r' hm.1).1
            simp only [stepFn, hd_eq, Int.emod_emod]
            congr 1
            · congr 1
              apply List.map_congr_left; intro ⟨el, l''⟩ _
              simp only [Prod.mk.injEq, and_true]
              omega
            · congr 1
              · simp only [Prod.mk.injEq, and_true]
                omega
              · apply List.map_congr_left; intro ⟨er, r''⟩ _
                simp only [Prod.mk.injEq, and_true]
                omega
          rw [List.flatMap_congr hcongr]
        -- Show (RHS_ih).flatMap stepFn permutes to RHS
        have hR_match :
            (((splitsProper rest).flatMap fun (e0, l, r) =>
                (partitions l).flatMap fun (e1, l') =>
                  (partitions r).map fun (e2, r') =>
                    ((e0 + e1 + e2) % 2, l', r')).flatMap stepFn).Perm
            (((splitsProper rest).flatMap fun (e0, l, r) =>
                (partitions ((d, x) :: l)).flatMap fun (e1, l') =>
                  (partitions r).map fun (e2, r') =>
                    ((e0 + e1 + e2) % 2, l', r')) ++
             ((splitsProper rest).flatMap fun (e0, l, r) =>
                (partitions l).flatMap fun (e1, l') =>
                  (partitions ((d, x) :: r)).map fun (e2, r') =>
                    ((e0 + d * listDeg l + e1 + e2) % 2, l', r'))) := by
          have hflat2 : ∀ {β γ : Type} (l : List β) (f1 f2 : β → List γ),
              (l.flatMap fun x => f1 x ++ f2 x).Perm (l.flatMap f1 ++ l.flatMap f2) := by
            intro β γ l f1 f2
            induction l with
            | nil => simp
            | cons q qs ihq =>
              simp only [List.flatMap_cons]
              refine (List.Perm.append_left _ ihq).trans ?_
              rw [List.append_assoc, List.append_assoc]
              apply List.Perm.append_left
              rw [← List.append_assoc, ← List.append_assoc]
              apply List.Perm.append_right
              exact List.perm_append_comm
          rw [List.flatMap_assoc]
          refine List.Perm.trans ?_ (hflat2 (splitsProper rest) _ _)
          apply List.Perm.flatMap_left
          intro ⟨e0, l, r⟩ _
          dsimp only
          rw [List.flatMap_assoc]
          -- Actually for each l', r', stepFn splits into L-part and R-part!
          have hstep_l : ∀ p ∈ partitions l,
              (((partitions r).map fun (e2, r') =>
                  ((e0 + p.1 + e2) % 2, p.2, r')).flatMap stepFn).Perm
              ((((p.1, [(d, x)] :: p.2) ::
                  (insertIntoBlocks d x p.2).map fun (el, l'') => (p.1 + el, l'')).flatMap
                fun (e1, l') => (partitions r).map fun (e2, r') =>
                  ((e0 + e1 + e2) % 2, l', r')) ++
               (((partitions r).flatMap fun (e2, r') =>
                  (e2, [(d, x)] :: r') ::
                  (insertIntoBlocks d x r').map fun (er, r'') => (e2 + er, r'')).map
                fun (e2, r') => ((e0 + d * listDeg l + p.1 + e2) % 2, p.2, r'))) := by
            intro ⟨e1, l'⟩ hml
            have hdeg_l' : listDeg (tagBlocks l') = listDeg l := (partitions_props hml).2.2
            rw [List.flatMap_map]
            have hsp := hflat2 (partitions r)
              (fun (e2, r') =>
                (((e0 + e1 + e2) % 2 % 2, [(d, x)] :: l', r') ::
                  (insertIntoBlocks d x l').map fun (el, l'') =>
                    (((e0 + e1 + e2) % 2 + el) % 2, l'', r')))
              (fun (e2, r') =>
                ((((e0 + e1 + e2) % 2 + d * listDeg (tagBlocks l')) % 2, l', [(d, x)] :: r') ::
                  (insertIntoBlocks d x r').map fun (er, r'') =>
                    (((e0 + e1 + e2) % 2 + d * listDeg (tagBlocks l') + er) % 2, l', r'')))
            refine hsp.trans ?_
            apply List.Perm.append
            · -- Swap flatMap over partitions r and insertIntoBlocks d x l'
              have hswap : ∀ {β γ δ : Type} (as : List β) (bs : List γ) (g : β → γ → δ),
                  (as.flatMap fun a => bs.map fun b => g a b).Perm
                  (bs.flatMap fun b => as.map fun a => g a b) := by
                intro β γ δ as bs g
                induction as with
                | nil =>
                  simp only [List.flatMap_nil]
                  induction bs with
                  | nil => rfl
                  | cons b bs ihb => simp
                | cons a as iha =>
                  simp only [List.flatMap_cons]
                  refine (List.Perm.append_left _ iha).trans ?_
                  clear iha
                  induction bs with
                  | nil => simp
                  | cons b bs ihb =>
                    simp only [List.map_cons, List.flatMap_cons, List.cons_append]
                    apply List.Perm.cons
                    refine List.Perm.trans ?_ (List.Perm.append_left _ ihb)
                    rw [← List.append_assoc, ← List.append_assoc]
                    exact List.Perm.append_right _ List.perm_append_comm
              have h1 : ((partitions r).flatMap fun (e2, r') =>
                  (((e0 + e1 + e2) % 2 % 2, [(d, x)] :: l', r') ::
                    (insertIntoBlocks d x l').map fun (el, l'') =>
                      (((e0 + e1 + e2) % 2 + el) % 2, l'', r'))) =
                  ((partitions r).flatMap fun (e2, r') =>
                    ((e1, [(d, x)] :: l') ::
                      (insertIntoBlocks d x l').map fun (el, l'') => (e1 + el, l'')).map
                      fun (e1', l'') => ((e0 + e1' + e2) % 2, l'', r')) := by
                apply List.flatMap_congr
                intro ⟨e2, r'⟩ _
                simp only [List.map_cons, List.map_map, Int.emod_emod]
                congr 1
                apply List.map_congr_left; intro ⟨el, l''⟩ _
                simp only [Function.comp_apply, Prod.mk.injEq, and_true]
                rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
                congr 1; ring
              rw [h1]
              exact hswap (partitions r) _
                (fun (p1 : Int × List (List (Int × α))) (p2 : Int × List (List (Int × α))) =>
                  ((e0 + p2.1 + p1.1) % 2, p2.2, p1.2))
            · rw [List.map_flatMap]
              apply perm_of_eq
              apply List.flatMap_congr
              intro ⟨e2, r'⟩ _
              simp only [List.map_cons, List.map_map, hdeg_l']
              congr 1
              · simp only [Prod.mk.injEq, and_true]
                rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
                congr 1; ring
              · apply List.map_congr_left; intro ⟨er, r''⟩ _
                simp only [Function.comp_apply, Prod.mk.injEq, and_true]
                omega
          -- Apply hstep_l across partitions l!
          have hflat_l : ∀ (ps : List (Int × List (List (Int × α))))
              (f1 f2 F : Int × List (List (Int × α)) →
                List (Int × List (List (Int × α)) × List (List (Int × α)))),
              (∀ p ∈ ps, (F p).Perm (f1 p ++ f2 p)) →
              (ps.flatMap F).Perm (ps.flatMap f1 ++ ps.flatMap f2) := by
            intro ps f1 f2 F hF
            induction ps with
            | nil => simp
            | cons q qs ihq =>
              simp only [List.flatMap_cons]
              refine ((hF q (List.mem_cons_self ..)).append
                (ihq (fun p hp => hF p (List.mem_cons_of_mem _ hp)))).trans ?_
              rw [List.append_assoc, List.append_assoc]
              apply List.Perm.append_left
              rw [← List.append_assoc, ← List.append_assoc]
              apply List.Perm.append_right
              exact List.perm_append_comm
          have hres := hflat_l (partitions l)
            (fun (e1, l') =>
              (((e1, [(d, x)] :: l') ::
                (insertIntoBlocks d x l').map fun (el, l'') => (e1 + el, l'')).flatMap
                fun (e1', l'') => (partitions r).map fun (e2, r') =>
                  ((e0 + e1' + e2) % 2, l'', r')))
            (fun (e1, l') =>
              ((partitions r).flatMap fun (e2, r') =>
                (e2, [(d, x)] :: r') ::
                (insertIntoBlocks d x r').map fun (er, r'') => (e2 + er, r'')).map
                fun (e2', r'') => ((e0 + d * listDeg l + e1 + e2') % 2, l', r''))
            (fun (e1, l') =>
              ((partitions r).map fun (e2, r') => ((e0 + e1 + e2) % 2, l', r')).flatMap stepFn)
            hstep_l
          refine hres.trans ?_
          apply perm_of_eq
          congr 1
          rw [← List.flatMap_assoc]; rfl
        exact hL_match.trans (hih_fm.trans hR_match)
      -- Now match with RHS using hsp_rec!
      have hRHS := hsp_rec.flatMap_right (fun (e0, l, r) =>
        (partitions l).flatMap fun (e1, l') =>
          (partitions r).map fun (e2, r') =>
            ((e0 + e1 + e2) % 2, l', r'))
      refine hLHS1.trans ?_
      refine (hPartA.append hPartB).trans ?_
      refine List.Perm.trans ?_ hRHS.symm
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.flatMap_map,
        partitions, insertIntoBlocks, List.map_nil, List.map_cons,
        List.append_nil, List.cons_append, zero_add, add_zero]
      -- Normalize the two singleton-block sums on RHS
      have hr_sing1 : ((partitions rest).map fun (e2, r') => (e2 % 2, [[(d, x)]], r')) =
          ((partitions rest).map fun (e, bs) => (e % 2, [[(d, x)]], bs)) := rfl
      have hr_sing2 : ((partitions rest).flatMap fun (e1, l') =>
          [((d * listDeg rest + e1) % 2, l', [[(d, x)]])]) =
          ((partitions rest).map fun (e, bs) => ((e + d * listDeg rest) % 2, bs, [[(d, x)]])) := by
        clear hIH_step hPartA hPartB hLHS1 hRHS ih
        induction partitions rest with
        | nil => rfl
        | cons q qs ihq =>
          rcases q with ⟨e, bs⟩
          simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ihq]
          rw [add_comm]
      have hr_rec2 : ((splitsProper rest).flatMap fun (e0, l, r) =>
          (partitions l).flatMap fun (e1, l') =>
            (partitions ((d, x) :: r)).map fun (e2, r') =>
              ((e0 + d * listDeg l + e1 + e2) % 2, l', r')) =
          ((splitsProper rest).flatMap fun (e0, l, r) =>
            (partitions l).flatMap fun (e1, l') =>
              ((partitions r).flatMap fun (e, bs) =>
                (e, [(d, x)] :: bs) ::
                (insertIntoBlocks d x bs).map fun (e', bs') => (e + e', bs')).map
                fun (e2, r') => ((e0 + d * listDeg l + e1 + e2) % 2, l', r')) := rfl
      rw [hr_sing2]
      -- Now LHS has (A1 ++ A2 ++ A3 ++ A4) ++ B, and RHS has (A1 ++ R1) ++ (A2 ++ R2)
      -- where (A3 ++ A4 ++ B).Perm (R1 ++ R2) by hIH_step!
      have hrearr : ∀ {γ : Type} (a1 a2 a3 a4 b r1 r2 : List γ),
          (a3 ++ a4 ++ b).Perm (r1 ++ r2) →
          ((a1 ++ a2 ++ a3 ++ a4) ++ b).Perm (a1 ++ (r1 ++ (a2 ++ r2))) := by
        intro γ a1 a2 a3 a4 b r1 r2 h
        have h1 : ((a1 ++ a2 ++ a3 ++ a4) ++ b).Perm ((a1 ++ a2) ++ (a3 ++ a4 ++ b)) := by
          simp only [List.append_assoc]; exact List.Perm.refl _
        refine h1.trans ?_
        refine (List.Perm.append_left (a1 ++ a2) h).trans ?_
        simp only [List.append_assoc]
        apply List.Perm.append_left
        rw [← List.append_assoc, ← List.append_assoc]
        apply List.Perm.append_right
        exact List.perm_append_comm
      exact hrearr _ _ _ _ _ _ _ hIH_step

/-- Corollary of Key Bijection 1: filtering by l'.length = 1 gives the exact
relation between inserting a head element into partitionsGe2 and splitsProper! -/
lemma partitionsGe2_head_insert_perm {α : Type} (xs : List (Int × α)) :
    ((partitionsGe2 xs).flatMap fun (e, bs) =>
      ((splitsProper (tagBlocks bs)).filter fun (_, l', _) => decide (l'.length = 1)).map
        fun (e', l', r') =>
          ((e + e') % 2, l'.map Prod.snd, r'.map Prod.snd)).Perm
    ((splitsProper xs).flatMap fun (e0, l, r) =>
      (partitions r).map fun (e2, r') =>
        ((e0 + e2) % 2, [l], r')) := by
  have hf := (partitionsGe2_splitsProper_perm xs).filter (fun (_, l', _) => decide (l'.length = 1))
  have hL : (((partitionsGe2 xs).flatMap fun (e, bs) =>
      (splitsProper (tagBlocks bs)).map fun (e', l', r') =>
        ((e + e') % 2, l'.map Prod.snd, r'.map Prod.snd)).filter
      fun (_, l', _) => decide (l'.length = 1)) =
      (partitionsGe2 xs).flatMap fun (e, bs) =>
        ((splitsProper (tagBlocks bs)).filter fun (_, l', _) => decide (l'.length = 1)).map
          fun (e', l', r') => ((e + e') % 2, l'.map Prod.snd, r'.map Prod.snd) := by
    rw [List.filter_flatMap]
    apply List.flatMap_congr
    intro ⟨e, bs⟩ _
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro ⟨e', l', r'⟩ _
    simp
  have hR_step : ∀ p ∈ splitsProper xs,
      (((partitions p.2.1).flatMap fun (e1, l') =>
        (partitions p.2.2).map fun (e2, r') =>
          ((p.1 + e1 + e2) % 2, l', r')).filter
        fun (_, l', _) => decide (l'.length = 1)).Perm
      ((partitions p.2.2).map fun (e2, r') =>
        ((p.1 + e2) % 2, [p.2.1], r')) := by
    intro ⟨e0, l, r⟩ hmem
    simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hmem
    have hne : l ≠ [] := by
      cases l with
      | nil => simp at hmem
      | cons _ _ => exact List.cons_ne_nil _ _
    have hp := (partitions_perm_decomp hne).flatMap_right (fun (e1, l') =>
      (partitions r).map fun (e2, r') => ((e0 + e1 + e2) % 2, l', r'))
    have hpf := hp.filter (fun (_, l', _) => decide (l'.length = 1))
    rw [List.flatMap_cons, List.filter_append] at hpf
    have h1 : (((partitions r).map fun (e2, r') => ((e0 + 0 + e2) % 2, [l], r')).filter
        fun (_, l', _) => decide (l'.length = 1)) =
        (partitions r).map fun (e2, r') => ((e0 + e2) % 2, [l], r') := by
      rw [List.filter_map]
      have htr : ((partitions r).filter fun _ => true) = partitions r := by
        rw [List.filter_eq_self]; intro _ _; rfl
      simp only [Function.comp_def, List.length_singleton, decide_true, add_zero]
      rw [htr]
    have h2 : (((partitionsGe2 l).flatMap fun (e1, l') =>
        (partitions r).map fun (e2, r') => ((e0 + e1 + e2) % 2, l', r')).filter
        fun (_, l', _) => decide (l'.length = 1)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro ⟨e, l', r'⟩ hm
      simp only [List.mem_flatMap, List.mem_map] at hm
      rcases hm with ⟨⟨e1, l1⟩, hm1, ⟨e2, r2⟩, _, hEq⟩
      injection hEq with _ h2'
      injection h2' with hl _
      subst hl
      simp only [partitionsGe2, List.mem_filter, decide_eq_true_eq] at hm1
      have hlen1 : l1.length ≥ 2 := hm1.2
      simp only [decide_eq_true_eq]
      omega
    rw [h1, h2, List.append_nil] at hpf
    exact hpf
  have hR : (((splitsProper xs).flatMap fun (e0, l, r) =>
      (partitions l).flatMap fun (e1, l') =>
        (partitions r).map fun (e2, r') =>
          ((e0 + e1 + e2) % 2, l', r')).filter
      fun (_, l', _) => decide (l'.length = 1)).Perm
      ((splitsProper xs).flatMap fun (e0, l, r) =>
        (partitions r).map fun (e2, r') =>
          ((e0 + e2) % 2, [l], r')) := by
    rw [List.filter_flatMap]
    let fL : Int × List (Int × α) × List (Int × α) → List (Int × List (List (Int × α)) × List (List (Int × α))) :=
      fun (e0, l, r) =>
        ((partitions l).flatMap fun (e1, l') =>
          (partitions r).map fun (e2, r') =>
            ((e0 + e1 + e2) % 2, l', r')).filter
          fun (_, l', _) => decide (l'.length = 1)
    let fR : Int × List (Int × α) × List (Int × α) → List (Int × List (List (Int × α)) × List (List (Int × α))) :=
      fun (e0, l, r) =>
        (partitions r).map fun (e2, r') => ((e0 + e2) % 2, [l], r')
    have haux : ∀ (L : List (Int × List (Int × α) × List (Int × α))),
        (∀ p ∈ L, (fL p).Perm (fR p)) → (L.flatMap fL).Perm (L.flatMap fR) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons q qs ihq =>
        intro hq
        simp only [List.flatMap_cons]
        exact (hq q (List.mem_cons_self ..)).append
          (ihq fun p hp => hq p (List.mem_cons_of_mem _ hp))
    exact haux (splitsProper xs) hR_step
  rw [hL] at hf
  exact hf.trans hR

end Combinatorics

section Algebra

variable {K W V : Type} [CommRing K]
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  {GW : Grading K W} {GV : Grading K V}
  (CW : CyclicLInfAlg K W GW) (dV : CochainDiff K V GV)
  (sdr : CyclicSDR K W V CW dV)

lemma bW_zero (pre : List (Int × W)) (d : Int) (post : List (Int × W))
    (hpre : AllHomog GW pre) (hpost : AllHomog GW post) :
    CW.alg.b (pre ++ (d, 0) :: post) = 0 := by
  have h := CW.alg.b_smul pre d (0 : K) 0 post hpre (GW.homog_zero d) hpost
  simpa using h

lemma bW_neg (pre : List (Int × W)) (d : Int) (x : W) (post : List (Int × W))
    (hpre : AllHomog GW pre) (hx : GW.isHomog d x) (hpost : AllHomog GW post) :
    CW.alg.b (pre ++ (d, -x) :: post) = -CW.alg.b (pre ++ (d, x) :: post) := by
  have h := CW.alg.b_smul pre d (-1 : K) x post hpre hx hpost
  simpa using h

lemma bW_listSum (pre : List (Int × W)) (d : Int) (ms : List W) (post : List (Int × W))
    (hpre : AllHomog GW pre) (hms : ∀ m ∈ ms, GW.isHomog d m) (hpost : AllHomog GW post) :
    CW.alg.b (pre ++ (d, listSum ms) :: post) =
      listSum (ms.map fun m => CW.alg.b (pre ++ (d, m) :: post)) := by
  induction ms with
  | nil =>
    simp only [listSum, List.map_nil]
    exact bW_zero CW pre d post hpre hpost
  | cons m ms ih =>
    have hm : GW.isHomog d m := hms m (List.mem_cons_self ..)
    have hms' : ∀ m' ∈ ms, GW.isHomog d m' := fun m' hm' => hms m' (List.mem_cons_of_mem _ hm')
    have hsum : GW.isHomog d (listSum ms) := homog_listSum GW d ms hms'
    simp only [listSum, List.map_cons]
    rw [CW.alg.b_add pre d m (listSum ms) post hpre hm hsum hpost, ih hms']

lemma bW_add_head (d : Int) (x y : W) (post : List (Int × W))
    (hx : GW.isHomog d x) (hy : GW.isHomog d y) (hpost : AllHomog GW post) :
    CW.alg.b ((d, x + y) :: post) = CW.alg.b ((d, x) :: post) + CW.alg.b ((d, y) :: post) :=
  CW.alg.b_add [] d x y post trivial hx hy hpost

lemma bW_smul_head (d : Int) (c : K) (x : W) (post : List (Int × W))
    (hx : GW.isHomog d x) (hpost : AllHomog GW post) :
    CW.alg.b ((d, c • x) :: post) = c • CW.alg.b ((d, x) :: post) :=
  CW.alg.b_smul [] d c x post trivial hx hpost

lemma bW_zero_head (d : Int) (post : List (Int × W)) (hpost : AllHomog GW post) :
    CW.alg.b ((d, 0) :: post) = 0 :=
  bW_zero CW [] d post trivial hpost

lemma bW_neg_head (d : Int) (x : W) (post : List (Int × W))
    (hx : GW.isHomog d x) (hpost : AllHomog GW post) :
    CW.alg.b ((d, -x) :: post) = -CW.alg.b ((d, x) :: post) :=
  bW_neg CW [] d x post trivial hx hpost

lemma bW_listSum_head (d : Int) (ms : List W) (post : List (Int × W))
    (hms : ∀ m ∈ ms, GW.isHomog d m) (hpost : AllHomog GW post) :
    CW.alg.b ((d, listSum ms) :: post) =
      listSum (ms.map fun m => CW.alg.b ((d, m) :: post)) :=
  bW_listSum CW [] d ms post trivial hms hpost

lemma bW_move_left (pre mid : List (Int × W)) (d : Int) (x : W) (post : List (Int × W))
    (hpre : AllHomog GW pre) (hmid : AllHomog GW mid) (hx : GW.isHomog d x)
    (hpost : AllHomog GW post) :
    CW.alg.b (pre ++ mid ++ (d, x) :: post) =
      sgn K (d * listDeg mid) • CW.alg.b (pre ++ (d, x) :: mid ++ post) := by
  induction mid generalizing pre with
  | nil =>
    simp [listDeg, sgn_zero]
  | cons hd tl ih =>
    rcases hd with ⟨dm, m⟩
    rcases hmid with ⟨hm, htl⟩
    have hpre' : AllHomog GW (pre ++ [(dm, m)]) :=
      (allHomog_append GW pre [(dm, m)]).2 ⟨hpre, hm, trivial⟩
    have h1 := ih (pre ++ [(dm, m)]) hpre' htl
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 ⊢
    rw [h1]
    have htl_post : AllHomog GW (tl ++ post) := (allHomog_append GW tl post).2 ⟨htl, hpost⟩
    have h2 := CW.alg.b_symm pre d x dm m (tl ++ post) hpre hx hm htl_post
    rw [h2, smul_smul, ← sgn_add]
    congr 1
    apply sgn_eq_of_mod_eq
    simp only [listDeg]
    have : d * listDeg tl + d * dm = d * (dm + listDeg tl) := by ring
    rw [this]

lemma bW_move_to_front (pre : List (Int × W)) (d : Int) (x : W) (post : List (Int × W))
    (hpre : AllHomog GW pre) (hx : GW.isHomog d x) (hpost : AllHomog GW post) :
    CW.alg.b (pre ++ (d, x) :: post) =
      sgn K (d * listDeg pre) • CW.alg.b ((d, x) :: pre ++ post) := by
  simpa using bW_move_left CW [] pre d x post trivial hpre hx hpost

lemma bW_move_to_end (xs : List (Int × W)) (d : Int) (x : W)
    (hxs : AllHomog GW xs) (hx : GW.isHomog d x) :
    CW.alg.b ((d, x) :: xs) =
      sgn K (d * listDeg xs) • CW.alg.b (xs ++ [(d, x)]) := by
  have h := bW_move_to_front CW xs d x [] hxs hx trivial
  simp only [List.append_nil] at h
  rw [h, sgn_smul_sgn]

lemma omega_zero_left (y : W) : CW.omega 0 y = 0 :=
  add_zero_of_add (fun x => CW.omega x y) (fun a b => CW.isCyclic.add_left a b y)

lemma omega_zero_right (x : W) : CW.omega x 0 = 0 :=
  add_zero_of_add (fun y => CW.omega x y) (fun a b => CW.isCyclic.add_right x a b)

lemma omega_neg_left (x y : W) : CW.omega (-x) y = -CW.omega x y :=
  add_neg_of_add (fun z => CW.omega z y) (fun a b => CW.isCyclic.add_left a b y) x

lemma omega_neg_right (x y : W) : CW.omega x (-y) = -CW.omega x y :=
  add_neg_of_add (fun z => CW.omega x z) (fun a b => CW.isCyclic.add_right x a b) y

lemma omega_sub_left (x y z : W) : CW.omega (x - y) z = CW.omega x z - CW.omega y z := by
  rw [sub_eq_add_neg, CW.isCyclic.add_left, omega_neg_left, sub_eq_add_neg]

lemma omega_listSum_left (ms : List W) (y : W) :
    CW.omega (listSum ms) y = listSum (ms.map fun m => CW.omega m y) :=
  listSum_map_linear (fun m => CW.omega m y) (omega_zero_left CW y)
    (fun a b => CW.isCyclic.add_left a b y) ms

lemma omega_listSum_right (x : W) (ms : List W) :
    CW.omega x (listSum ms) = listSum (ms.map fun m => CW.omega x m) :=
  listSum_map_linear (fun m => CW.omega x m) (omega_zero_right CW x)
    (fun a b => CW.isCyclic.add_right x a b) ms

lemma omega_bW_swap_head (dx : Int) (x : W) (xs : List (Int × W)) (dy : Int) (y : W)
    (hx : GW.isHomog dx x) (hxs : AllHomog GW xs) (hy : GW.isHomog dy y) :
    CW.omega (CW.alg.b ((dx, x) :: xs)) y =
      sgn K (dx * listDeg xs + dx * dy + dy * listDeg xs) *
        CW.omega (CW.alg.b ((dy, y) :: xs)) x := by
  rw [bW_move_to_end CW xs dx x hxs hx, CW.isCyclic.smul_left,
    CW.isCyclic.cyclic xs dx x dy y hxs hx hy,
    bW_move_to_end CW xs dy y hxs hy, CW.isCyclic.smul_left]
  calc
    sgn K (dx * listDeg xs) * (sgn K (dx * dy) * CW.omega (CW.alg.b (xs ++ [(dy, y)])) x)
      = (sgn K (dx * listDeg xs) * sgn K (dx * dy)) * CW.omega (CW.alg.b (xs ++ [(dy, y)])) x := by
          ring
    _ = sgn K (dx * listDeg xs + dx * dy) *
          (1 * CW.omega (CW.alg.b (xs ++ [(dy, y)])) x) := by
          rw [← sgn_add, one_mul]
    _ = sgn K (dx * listDeg xs + dx * dy) *
          ((sgn K (dy * listDeg xs) * sgn K (dy * listDeg xs)) *
            CW.omega (CW.alg.b (xs ++ [(dy, y)])) x) := by
          rw [sgn_mul_self]
    _ = (sgn K (dx * listDeg xs + dx * dy) * sgn K (dy * listDeg xs)) *
          (sgn K (dy * listDeg xs) * CW.omega (CW.alg.b (xs ++ [(dy, y)])) x) := by
          ring
    _ = sgn K (dx * listDeg xs + dx * dy + dy * listDeg xs) *
          (sgn K (dy * listDeg xs) * CW.omega (CW.alg.b (xs ++ [(dy, y)])) x) := by
          rw [← sgn_add]

lemma h_zero : sdr.h 0 = 0 := add_zero_of_add sdr.h sdr.h_add
lemma h_neg (w : W) : sdr.h (-w) = -sdr.h w := add_neg_of_add sdr.h sdr.h_add w
lemma p_zero : sdr.p 0 = 0 := add_zero_of_add sdr.p sdr.p_add
lemma p_neg (w : W) : sdr.p (-w) = -sdr.p w := add_neg_of_add sdr.p sdr.p_add w
lemma i_zero : sdr.i 0 = 0 := add_zero_of_add sdr.i sdr.i_add
lemma i_neg (v : V) : sdr.i (-v) = -sdr.i v := add_neg_of_add sdr.i sdr.i_add v

lemma h_listSum (ms : List W) : sdr.h (listSum ms) = listSum (ms.map sdr.h) :=
  listSum_map_linear sdr.h (h_zero CW dV sdr) sdr.h_add ms

lemma p_listSum (ms : List W) : sdr.p (listSum ms) = listSum (ms.map sdr.p) :=
  listSum_map_linear sdr.p (p_zero CW dV sdr) sdr.p_add ms

lemma i_listSum (ms : List V) : sdr.i (listSum ms) = listSum (ms.map sdr.i) :=
  listSum_map_linear sdr.i (i_zero CW dV sdr) sdr.i_add ms

/-- The transferred L-infinity[1] morphism F : V -> W, defined by strong recursion on length. -/
def F (xs : List (Int × V)) : W :=
  match xs with
  | [] => 0
  | [(_, v)] => sdr.i v
  | a :: b :: rest =>
    -sdr.h (listSum ((partitions (a :: b :: rest)).attach.map fun ⟨(e, bs), hmem⟩ =>
      if hlen : bs.length ≥ 2 then
        sgn K e • CW.alg.b (bs.attach.map fun ⟨blk, hblk⟩ =>
          have _ : blk.length < (a :: b :: rest).length :=
            mem_partitions_blk_length_lt hmem hlen hblk
          (listDeg blk, F blk))
      else 0))
termination_by xs.length

/-- The higher-arity sum S(xs) over partitions of xs into >= 2 blocks. -/
def S (xs : List (Int × V)) : W :=
  listSum ((partitionsGe2 xs).map fun (e, bs) =>
    sgn K e • CW.alg.b (bs.map fun blk => (listDeg blk, F CW dV sdr blk)))

/-- The transferred L-infinity[1] operations b_V on V. -/
def bV (xs : List (Int × V)) : V :=
  match xs with
  | [] => 0
  | [(_, v)] => dV.d v
  | a :: b :: rest => sdr.p (S CW dV sdr (a :: b :: rest))

lemma F_nil : F CW dV sdr [] = 0 := by
  rw [F]

lemma F_singleton (d : Int) (v : V) : F CW dV sdr [(d, v)] = sdr.i v := by
  rw [F]

lemma bV_nil : bV CW dV sdr [] = 0 := rfl

lemma bV_singleton (d : Int) (v : V) : bV CW dV sdr [(d, v)] = dV.d v := rfl

lemma F_ge2 (xs : List (Int × V)) (h : xs.length ≥ 2) :
    F CW dV sdr xs = -sdr.h (S CW dV sdr xs) := by
  cases xs with
  | nil => simp at h
  | cons a tl =>
    cases tl with
    | nil => simp at h
    | cons b rest =>
      conv_lhs => rw [F]
      congr 2
      unfold S partitionsGe2
      rw [← listSum_map_ite_zero]
      congr 1
      have heq : ∀ (l : List (Int × List (List (Int × V))))
          (f1 : {x // x ∈ l} → W) (f2 : Int × List (List (Int × V)) → W),
          (∀ x, f1 x = f2 x.1) → l.attach.map f1 = l.map f2 := by
        intro l f1 f2 hf
        induction l with
        | nil => rfl
        | cons hd tl ih =>
          simp only [List.attach_cons, List.map_cons, List.map_map, hf]
          congr 1
          exact ih (fun x => f1 ⟨x.1, List.mem_cons_of_mem _ x.2⟩) (fun x => hf _)
      apply heq
      intro ⟨⟨e, bs⟩, hmem⟩
      by_cases hlen : bs.length ≥ 2
      · simp only [hlen, ↓reduceDIte, decide_true, ↓reduceIte]
        congr 2
        have heq2 : ∀ (cs : List (List (Int × V)))
            (g1 : {x // x ∈ cs} → Int × W) (g2 : List (Int × V) → Int × W),
            (∀ x, g1 x = g2 x.1) → cs.attach.map g1 = cs.map g2 := by
          intro cs g1 g2 hg
          induction cs with
          | nil => rfl
          | cons hd tl ih =>
            simp only [List.attach_cons, List.map_cons, List.map_map, hg]
            congr 1
            exact ih (fun x => g1 ⟨x.1, List.mem_cons_of_mem _ x.2⟩) (fun x => hg _)
        exact heq2 bs _ _ (fun _ => rfl)
      · simp [hlen]

lemma bV_ge2 (xs : List (Int × V)) (h : xs.length ≥ 2) :
    bV CW dV sdr xs = sdr.p (S CW dV sdr xs) := by
  cases xs with
  | nil => simp at h
  | cons a tl =>
    cases tl with
    | nil => simp at h
    | cons b rest => rfl

lemma F_homog_aux : ∀ n (xs : List (Int × V)), xs.length ≤ n →
    AllHomog GV xs → xs ≠ [] → GW.isHomog (listDeg xs) (F CW dV sdr xs) := by
  intro n
  induction n with
  | zero =>
    intro xs hlen _ hne
    cases xs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro xs hlen hG hne
    by_cases h2 : xs.length ≥ 2
    · rw [F_ge2 CW dV sdr xs h2]
      apply GW.homog_neg
      have hdeg : listDeg xs = (listDeg xs + 1) - 1 := by omega
      rw [hdeg]
      apply sdr.h_homog
      unfold S
      apply homog_listSum GW (listDeg xs + 1)
      intro w hw
      simp only [List.mem_map] at hw
      rcases hw with ⟨⟨e, bs⟩, hmem, rfl⟩
      simp only [partitionsGe2, List.mem_filter, decide_eq_true_eq] at hmem
      apply GW.homog_smul
      rcases partitions_props hmem.1 with ⟨hbne, _, hbdeg⟩
      have hall := partitions_allHomog hG hmem.1
      have hmap_homog : AllHomog GW (bs.map fun blk => (listDeg blk, F CW dV sdr blk)) := by
        have haux : ∀ cs : List (List (Int × V)),
            (∀ blk ∈ cs, blk ∈ bs) →
            AllHomog GW (cs.map fun blk => (listDeg blk, F CW dV sdr blk)) := by
          intro cs hcs
          induction cs with
          | nil => trivial
          | cons c cs' ihc =>
            have hc_mem : c ∈ bs := hcs c (List.mem_cons_self ..)
            have hc_lt : c.length < xs.length :=
              mem_partitions_blk_length_lt hmem.1 hmem.2 hc_mem
            exact ⟨ih c (by omega) (hall c hc_mem) (hbne c hc_mem),
              ihc (fun blk hblk => hcs blk (List.mem_cons_of_mem _ hblk))⟩
        exact haux bs (fun _ h => h)
      have hbs_ne : (bs.map fun blk => (listDeg blk, F CW dV sdr blk)) ≠ [] := by
        cases bs with
        | nil => simp at hmem
        | cons _ _ => exact List.cons_ne_nil _ _
      have hdeg_eq : listDeg (bs.map fun blk => (listDeg blk, F CW dV sdr blk)) = listDeg xs := by
        rw [← hbdeg]
        unfold tagBlocks
        have haux : ∀ (bs' : List (List (Int × V))),
            listDeg (bs'.map fun blk => (listDeg blk, F CW dV sdr blk)) =
            listDeg (bs'.map fun blk => (listDeg blk, blk)) := by
          intro bs'
          induction bs' with
          | nil => rfl
          | cons c cs ihc => simp [listDeg, ihc]
        exact haux bs
      rw [← hdeg_eq]
      exact CW.alg.b_homog _ hmap_homog hbs_ne
    · cases xs with
      | nil => exact absurd rfl hne
      | cons hd tl =>
        cases tl with
        | nil =>
          rcases hd with ⟨d, v⟩
          rcases hG with ⟨hv, _⟩
          rw [F_singleton]
          simp only [listDeg, add_zero]
          exact sdr.i_homog d v hv
        | cons _ _ =>
          simp at h2

lemma F_homog (xs : List (Int × V)) (hG : AllHomog GV xs) (hne : xs ≠ []) :
    GW.isHomog (listDeg xs) (F CW dV sdr xs) :=
  F_homog_aux CW dV sdr xs.length xs le_rfl hG hne

lemma map_F_allHomog (bs : List (List (Int × V)))
    (hG : ∀ blk ∈ bs, AllHomog GV blk) (hne : ∀ blk ∈ bs, blk ≠ []) :
    AllHomog GW (bs.map fun blk => (listDeg blk, F CW dV sdr blk)) := by
  induction bs with
  | nil => trivial
  | cons b rest ih =>
    exact ⟨F_homog CW dV sdr b (hG b (List.mem_cons_self ..)) (hne b (List.mem_cons_self ..)),
      ih (fun blk hblk => hG blk (List.mem_cons_of_mem _ hblk))
         (fun blk hblk => hne blk (List.mem_cons_of_mem _ hblk))⟩

lemma listDeg_map_F (bs : List (List (Int × V))) :
    listDeg (bs.map fun blk => (listDeg blk, F CW dV sdr blk)) = listDeg (tagBlocks bs) := by
  induction bs with
  | nil => rfl
  | cons b rest ih => simp [tagBlocks, listDeg, ih]

lemma S_homog (xs : List (Int × V)) (hG : AllHomog GV xs) :
    GW.isHomog (listDeg xs + 1) (S CW dV sdr xs) := by
  unfold S
  apply homog_listSum GW (listDeg xs + 1)
  intro w hw
  simp only [List.mem_map] at hw
  rcases hw with ⟨⟨e, bs⟩, hmem, rfl⟩
  simp only [partitionsGe2, List.mem_filter, decide_eq_true_eq] at hmem
  apply GW.homog_smul
  rcases partitions_props hmem.1 with ⟨hbne, _, hbdeg⟩
  have hall := partitions_allHomog hG hmem.1
  have hmap := map_F_allHomog CW dV sdr bs hall hbne
  have hbs_ne : (bs.map fun blk => (listDeg blk, F CW dV sdr blk)) ≠ [] := by
    cases bs with
    | nil => simp at hmem
    | cons _ _ => exact List.cons_ne_nil _ _
  have hdeg_eq : listDeg (bs.map fun blk => (listDeg blk, F CW dV sdr blk)) = listDeg xs := by
    rw [listDeg_map_F, hbdeg]
  rw [← hdeg_eq]
  exact CW.alg.b_homog _ hmap hbs_ne

lemma bV_homog (xs : List (Int × V)) (hG : AllHomog GV xs) (hne : xs ≠ []) :
    GV.isHomog (listDeg xs + 1) (bV CW dV sdr xs) := by
  by_cases h2 : xs.length ≥ 2
  · rw [bV_ge2 CW dV sdr xs h2]
    exact sdr.p_homog _ _ (S_homog CW dV sdr xs hG)
  · cases xs with
    | nil => exact absurd rfl hne
    | cons hd tl =>
      cases tl with
      | nil =>
        rcases hd with ⟨d, v⟩
        rcases hG with ⟨hv, _⟩
        rw [bV_singleton]
        simp only [listDeg, add_zero]
        exact dV.d_homog d v hv
      | cons _ _ => simp at h2

lemma insertIntoBlocks_bW_eq (pre : List (Int × W)) (hpre : AllHomog GW pre)
    (d : Int) (x : V) (hx : GV.isHomog d x)
    (bs : List (List (Int × V))) (hG : ∀ blk ∈ bs, AllHomog GV blk)
    (hne : ∀ blk ∈ bs, blk ≠ []) :
    listSum ((insertIntoBlocks d x bs).map fun (ei, bs') =>
      sgn K ei • CW.alg.b (pre ++ bs'.map fun blk => (listDeg blk, F CW dV sdr blk))) =
    listSum (((splits (tagBlocks bs)).filter fun (_, l', _) => decide (l'.length = 1)).map
      fun (e', l', r') =>
        match l' with
        | [(_, blk)] =>
          sgn K e' • CW.alg.b (pre ++ (d + listDeg blk, F CW dV sdr ((d, x) :: blk)) ::
            r'.map fun (_, br) => (listDeg br, F CW dV sdr br))
        | _ => 0) := by
  induction bs generalizing pre with
  | nil => simp [insertIntoBlocks, tagBlocks, splits, listSum]
  | cons b rest ih =>
    have hbG : AllHomog GV b := hG b (List.mem_cons_self ..)
    have hbne : b ≠ [] := hne b (List.mem_cons_self ..)
    have hrestG : ∀ blk ∈ rest, AllHomog GV blk := fun blk h => hG blk (List.mem_cons_of_mem _ h)
    have hrestne : ∀ blk ∈ rest, blk ≠ [] := fun blk h => hne blk (List.mem_cons_of_mem _ h)
    -- Decompose RHS filter on splits (tagBlocks (b :: rest))
    have hsp_filt : ((splits (tagBlocks (b :: rest))).filter
        fun (_, l', _) => decide (l'.length = 1)) =
        (0, [(listDeg b, b)], tagBlocks rest) ::
        (((splits (tagBlocks rest)).filter fun (_, l', _) => decide (l'.length = 1)).map
          fun (e', l', r') => (e' + listDeg b * listDeg l', l', (listDeg b, b) :: r')) := by
      simp only [tagBlocks, List.map_cons, splits, List.filter_append]
      have h1 : (((splits (rest.map fun blk => (listDeg blk, blk))).map
          fun (e, l, r) => (e, (listDeg b, b) :: l, r)).filter
          fun (_, l', _) => decide (l'.length = 1)) =
          [(0, [(listDeg b, b)], rest.map fun blk => (listDeg blk, blk))] := by
        rw [List.filter_map]
        have hnil : ∀ (ys : List (Int × List (Int × V))),
            ((splits ys).filter fun (_, l, _) => l.isEmpty) = [(0, [], ys)] := by
          intro ys
          induction ys with
          | nil => simp [splits]
          | cons hd tl ihtl =>
            rcases hd with ⟨d0, b0⟩
            simp only [splits, List.filter_append, List.filter_map, Function.comp_def,
              List.isEmpty_cons]
            have ha : ((splits tl).filter fun _ => false) = [] := by
              rw [List.filter_eq_nil_iff]; intro _ _; simp
            have hfeq : ((splits tl).filter
                fun (x : Int × List (Int × List (Int × V)) × List (Int × List (Int × V))) =>
                  x.2.1.isEmpty) =
                ((splits tl).filter fun (_, l, _) => l.isEmpty) :=
              List.filter_congr (fun ⟨_, _, _⟩ _ => rfl)
            rw [ha, List.map_nil, List.nil_append, hfeq, ihtl]
            simp [listDeg]
        have hpred : (fun x : Int × List (Int × List (Int × V)) × List (Int × List (Int × V)) =>
            decide (((listDeg b, b) :: x.2.1).length = 1)) =
            (fun (_, l, _) => l.isEmpty) := by
          funext ⟨e, l, r⟩
          cases l <;> simp
        simp only [Function.comp_def]
        rw [hpred, hnil]
        rfl
      have h2 : (((splits (rest.map fun blk => (listDeg blk, blk))).map
          fun (e, l, r) => (e + listDeg b * listDeg l, l, (listDeg b, b) :: r)).filter
          fun (_, l', _) => decide (l'.length = 1)) =
          (((splits (rest.map fun blk => (listDeg blk, blk))).filter
            fun (_, l', _) => decide (l'.length = 1)).map
            fun (e', l', r') => (e' + listDeg b * listDeg l', l', (listDeg b, b) :: r')) := by
        rw [List.filter_map]
        congr 1
      rw [h1, h2]
      rfl
    rw [hsp_filt]
    simp only [insertIntoBlocks, List.map_cons, listSum, List.map_map, sgn_zero, one_smul]
    congr 1
    · simp only [listDeg, tagBlocks, List.map_map]
      rfl
    · have hFb : GW.isHomog (listDeg b) (F CW dV sdr b) := F_homog CW dV sdr b hbG hbne
      have hpre' : AllHomog GW (pre ++ [(listDeg b, F CW dV sdr b)]) :=
        (allHomog_append GW pre _).2 ⟨hpre, hFb, trivial⟩
      have hL : listSum ((insertIntoBlocks d x rest).map fun x_1 =>
          sgn K (x_1.1 + d * listDeg b) •
            CW.alg.b (pre ++ (listDeg b, F CW dV sdr b) ::
              x_1.2.map fun blk => (listDeg blk, F CW dV sdr blk))) =
          sgn K (d * listDeg b) •
            listSum ((insertIntoBlocks d x rest).map fun (ei, rest') =>
              sgn K ei • CW.alg.b ((pre ++ [(listDeg b, F CW dV sdr b)]) ++
                rest'.map fun blk => (listDeg blk, F CW dV sdr blk))) := by
        rw [← listSum_map_smul]
        congr 1
        apply List.map_congr_left
        intro ⟨ei, rest'⟩ _
        simp only [List.append_assoc, List.singleton_append,
          smul_smul, sgn_add, mul_comm]
      simp only [Function.comp_def, List.map_cons]
      rw [hL, ih (pre ++ [(listDeg b, F CW dV sdr b)]) hpre' hrestG hrestne,
        ← listSum_map_smul]
      have hfilt_eq2 : ((splits (tagBlocks rest)).filter fun (_, l', _) => decide (l'.length = 1)) =
          ((splits (tagBlocks rest)).filter
            fun (x : Int × List (Int × List (Int × V)) × List (Int × List (Int × V))) =>
              decide (x.2.1.length = 1)) := by
        apply List.filter_congr
        intro ⟨_, _, _⟩ _
        rfl
      rw [hfilt_eq2]
      congr 1
      apply List.map_congr_left
      intro ⟨e', l', r'⟩ hmem
      simp only [List.mem_filter, decide_eq_true_eq] at hmem
      rcases hmem with ⟨hsp, hlen1⟩
      cases l' with
      | nil => simp at hlen1
      | cons p pt =>
        cases pt with
        | cons _ _ => simp at hlen1
        | nil =>
          rcases p with ⟨dp, blk⟩
          -- blk ∈ rest and dp = listDeg blk, and r' entries are in rest
          have hsub : ∀ (cs : List (List (Int × V))) (e : Int)
              (l1 r1 : List (Int × List (Int × V))),
              (e, l1, r1) ∈ splits (tagBlocks cs) →
              (∀ q ∈ l1, q.2 ∈ cs ∧ q.1 = listDeg q.2) ∧
              (∀ q ∈ r1, q.2 ∈ cs ∧ q.1 = listDeg q.2) := by
            intro cs
            induction cs with
            | nil =>
              intro e l1 r1 h
              simp only [tagBlocks, List.map_nil, splits, List.mem_singleton, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl, rfl⟩
              constructor <;> (intro _ h; cases h)
            | cons c cs ihcs =>
              intro e l1 r1 h
              simp only [tagBlocks, List.map_cons, splits, List.mem_append, List.mem_map] at h
              rcases h with ⟨⟨e0, l0, r0⟩, hm, hEq⟩ | ⟨⟨e0, l0, r0⟩, hm, hEq⟩
              · injection hEq with _ h2'
                injection h2' with hl hr
                subst hl; subst hr
                rcases ihcs _ _ _ hm with ⟨hl0, hr0⟩
                refine ⟨?_, fun q hq => ⟨List.mem_cons_of_mem _ (hr0 q hq).1, (hr0 q hq).2⟩⟩
                intro q hq
                simp only [List.mem_cons] at hq
                rcases hq with rfl | hq
                · exact ⟨List.mem_cons_self .., rfl⟩
                · exact ⟨List.mem_cons_of_mem _ (hl0 q hq).1, (hl0 q hq).2⟩
              · injection hEq with _ h2'
                injection h2' with hl hr
                subst hl; subst hr
                rcases ihcs _ _ _ hm with ⟨hl0, hr0⟩
                refine ⟨fun q hq => ⟨List.mem_cons_of_mem _ (hl0 q hq).1, (hl0 q hq).2⟩, ?_⟩
                intro q hq
                simp only [List.mem_cons] at hq
                rcases hq with rfl | hq
                · exact ⟨List.mem_cons_self .., rfl⟩
                · exact ⟨List.mem_cons_of_mem _ (hr0 q hq).1, (hr0 q hq).2⟩
          rcases hsub rest e' [(dp, blk)] r' hsp with ⟨hl1, hr1⟩
          rcases hl1 (dp, blk) (List.mem_cons_self ..) with ⟨hblk_mem, hdp_eq⟩
          have hFblk : GW.isHomog (d + listDeg blk) (F CW dV sdr ((d, x) :: blk)) := by
            have := F_homog CW dV sdr ((d, x) :: blk) ⟨hx, hrestG blk hblk_mem⟩ (List.cons_ne_nil _ _)
            simpa [listDeg] using this
          have hr'_homog : AllHomog GW (r'.map fun (_, br) => (listDeg br, F CW dV sdr br)) := by
            clear hsp ih hL hpre' hpre
            induction r' with
            | nil => trivial
            | cons q qs ihq =>
              have hq_mem : q.2 ∈ rest := (hr1 q (List.mem_cons_self ..)).1
              exact ⟨F_homog CW dV sdr q.2 (hrestG q.2 hq_mem) (hrestne q.2 hq_mem),
                ihq (fun q' hq' => hr1 q' (List.mem_cons_of_mem _ hq'))⟩
          simp only [List.append_assoc, List.singleton_append,
            listDeg, add_zero]
          rw [CW.alg.b_symm pre (d + listDeg blk) (F CW dV sdr ((d, x) :: blk))
            (listDeg b) (F CW dV sdr b) _ hpre hFblk hFb hr'_homog]
          rw [smul_smul, smul_smul, ← sgn_add, ← sgn_add]
          congr 1
          apply sgn_eq_of_mod_eq
          have hdp : dp = listDeg blk := hdp_eq
          rw [hdp]
          have : d * listDeg b + e' + (d + listDeg blk) * listDeg b =
              (e' + listDeg b * listDeg blk) + 2 * (d * listDeg b) := by ring
          rw [this]; omega

/-- Master Expansion Lemma for S((d, x) :: rest) when rest ≠ []. -/
lemma S_cons_eq (d : Int) (x : V) (rest : List (Int × V))
    (hx : GV.isHomog d x) (hrest : AllHomog GV rest) (hne : rest ≠ []) :
    S CW dV sdr ((d, x) :: rest) =
      listSum ((partitions rest).map fun (e, bs) =>
        sgn K e • CW.alg.b ((d, sdr.i x) :: bs.map fun blk => (listDeg blk, F CW dV sdr blk))) +
      listSum ((splitsProper rest).map fun (e0, l, r) =>
        listSum ((partitions r).map fun (e2, r') =>
          sgn K (e0 + e2) • CW.alg.b ((d + listDeg l, F CW dV sdr ((d, x) :: l)) ::
            r'.map fun blk => (listDeg blk, F CW dV sdr blk)))) := by
  have hp_rest := partitions_perm_decomp hne
  have hpg : (partitionsGe2 ((d, x) :: rest)).Perm
      (((partitions rest).map fun (e, bs) => (e, [(d, x)] :: bs)) ++
       ((partitionsGe2 rest).flatMap fun (e, bs) =>
          (insertIntoBlocks d x bs).map fun (ei, bs') => (e + ei, bs'))) := by
    have h2 : (partitions ((d, x) :: rest)).Perm
        (((partitions rest).map fun (e, bs) => (e, [(d, x)] :: bs)) ++
         ((partitions rest).flatMap fun (e, bs) =>
            (insertIntoBlocks d x bs).map fun (ei, bs') => (e + ei, bs'))) := by
      change ((partitions rest).flatMap fun (e, bs) =>
        (e, [(d, x)] :: bs) ::
        (insertIntoBlocks d x bs).map fun (ei, bs') => (e + ei, bs')).Perm _
      clear hp_rest
      induction partitions rest with
      | nil => simp
      | cons q qs ihq =>
        rcases q with ⟨e, bs⟩
        simp only [List.flatMap_cons, List.map_cons, List.cons_append]
        apply List.Perm.cons
        refine (List.Perm.append_left _ ihq).trans ?_
        rw [← List.append_assoc, ← List.append_assoc]
        apply List.Perm.append_right
        exact List.perm_append_comm
    have hf := h2.filter (fun (_, bs) => decide (bs.length ≥ 2))
    rw [List.filter_append] at hf
    have hfa : (((partitions rest).map fun (e, bs) => (e, [(d, x)] :: bs)).filter
        fun (_, bs) => decide (bs.length ≥ 2)) =
        (partitions rest).map fun (e, bs) => (e, [(d, x)] :: bs) := by
      rw [List.filter_eq_self]
      intro ⟨e, bs⟩ hm
      simp only [List.mem_map] at hm
      rcases hm with ⟨⟨e0, bs0⟩, hm0, hEq⟩
      injection hEq with _ hbs
      subst hbs
      rcases partitions_props hm0 with ⟨_, hsum, _⟩
      have hpos : bs0.length ≥ 1 := by
        cases bs0 with
        | nil =>
          have := list_len_pos hne
          simp at hsum; omega
        | cons _ _ => simp
      simp only [List.length_cons, decide_eq_true_eq]
      omega
    have hfb : (((partitions rest).flatMap fun (e, bs) =>
        (insertIntoBlocks d x bs).map fun (ei, bs') => (e + ei, bs')).filter
        fun (_, bs) => decide (bs.length ≥ 2)).Perm
        ((partitionsGe2 rest).flatMap fun (e, bs) =>
          (insertIntoBlocks d x bs).map fun (ei, bs') => (e + ei, bs')) := by
      have hfp := (hp_rest.flatMap_right (fun (e, bs) =>
        (insertIntoBlocks d x bs).map fun (ei, bs') => (e + ei, bs'))).filter
        (fun (_, bs) => decide (bs.length ≥ 2))
      simp only [List.flatMap_cons, insertIntoBlocks, List.map_nil, List.map_cons,
        add_zero, List.cons_append, List.nil_append, List.filter_cons, List.length_cons,
        List.length_nil, ge_iff_le, Nat.reduceLeDiff, decide_false] at hfp
      have hall : (((partitionsGe2 rest).flatMap fun (e, bs) =>
          (insertIntoBlocks d x bs).map fun (ei, bs') => (e + ei, bs')).filter
          fun (_, bs) => decide (bs.length ≥ 2)) =
          (partitionsGe2 rest).flatMap fun (e, bs) =>
            (insertIntoBlocks d x bs).map fun (ei, bs') => (e + ei, bs') := by
        rw [List.filter_eq_self]
        intro ⟨e, bs⟩ hm
        simp only [List.mem_flatMap, List.mem_map] at hm
        rcases hm with ⟨⟨e0, bs0⟩, hm0, ⟨e1, bs1⟩, hins, hEq⟩
        injection hEq with _ hbs
        subst hbs
        simp only [partitionsGe2, List.mem_filter, decide_eq_true_eq] at hm0
        have hlen0 : bs0.length ≥ 2 := hm0.2
        rcases partitions_props hm0.1 with ⟨hne0, _, _⟩
        rcases insertIntoBlocks_mem_nonempty hins hne0 with ⟨_, hlen⟩
        simp only [decide_eq_true_eq]
        exact hlen.symm ▸ hlen0
      rw [hall] at hfp
      exact hfp
    rw [hfa] at hf
    exact hf.trans (List.Perm.append_left _ hfb)
  unfold S
  rw [listSum_perm (hpg.map _), List.map_append, listSum_append]
  congr 1
  · rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro ⟨e, bs⟩ _
    simp only [Function.comp_apply, List.map_cons, listDeg, add_zero, F_singleton]
  · rw [listSum_flatMap]
    let rhsFn : Int × List (List (Int × V)) × List (List (Int × V)) → W :=
      fun (e0, l', r') =>
        match l' with
        | [blk] => sgn K e0 • CW.alg.b ((d + listDeg blk, F CW dV sdr ((d, x) :: blk)) ::
            r'.map fun br => (listDeg br, F CW dV sdr br))
        | _ => 0
    have hpart2 : listSum ((partitionsGe2 rest).map fun (e, bs) =>
        listSum (((insertIntoBlocks d x bs).map fun (ei, bs') => (e + ei, bs')).map
          fun (e', bs') => sgn K e' • CW.alg.b (bs'.map fun blk => (listDeg blk, F CW dV sdr blk)))) =
        listSum (((partitionsGe2 rest).flatMap fun (e, bs) =>
          ((splitsProper (tagBlocks bs)).filter fun (_, l', _) => decide (l'.length = 1)).map
            fun (e', l', r') => ((e + e') % 2, l'.map Prod.snd, r'.map Prod.snd)).map rhsFn) := by
      rw [listSum_flatMap]
      congr 1
      apply List.map_congr_left
      intro ⟨e, bs⟩ hm
      simp only [partitionsGe2, List.mem_filter, decide_eq_true_eq] at hm
      have hlen_bs : bs.length ≥ 2 := hm.2
      rcases partitions_props hm.1 with ⟨hbne, _, _⟩
      have hall := partitions_allHomog hrest hm.1
      have h1 : listSum (((insertIntoBlocks d x bs).map fun (ei, bs') => (e + ei, bs')).map
          fun (e', bs') => sgn K e' • CW.alg.b (bs'.map fun blk => (listDeg blk, F CW dV sdr blk))) =
          sgn K e • listSum ((insertIntoBlocks d x bs).map fun (ei, bs') =>
            sgn K ei • CW.alg.b ([] ++ bs'.map fun blk => (listDeg blk, F CW dV sdr blk))) := by
        rw [List.map_map, ← listSum_map_smul]
        congr 1
        apply List.map_congr_left
        intro ⟨ei, bs'⟩ _
        simp [sgn_add, smul_smul]
      dsimp only
      rw [h1, insertIntoBlocks_bW_eq CW dV sdr [] trivial d x hx bs hall hbne]
      -- Since bs.length ≥ 2, filtering splits by l'.length = 1 equals filtering splitsProper by l'.length = 1!
      have hfilt_eq : ((splits (tagBlocks bs)).filter fun (_, l', _) => decide (l'.length = 1)) =
          ((splitsProper (tagBlocks bs)).filter fun (_, l', _) => decide (l'.length = 1)) := by
        unfold splitsProper
        rw [List.filter_filter]
        apply List.filter_congr
        intro ⟨e', l', r'⟩ hsp
        have hlen_sum := splits_length hsp
        have htag_len : (tagBlocks bs).length = bs.length := List.length_map _
        by_cases h1' : l'.length = 1
        · have hr_pos : r'.length ≥ 1 := by omega
          have hl_ne : l'.isEmpty = false := by cases l' <;> simp_all
          have hr_ne : r'.isEmpty = false := by cases r' <;> simp_all
          simp [h1', hl_ne, hr_ne]
        · simp [h1']
      rw [hfilt_eq, ← listSum_map_smul, List.map_map]
      have hfilt_eq2 : ((splitsProper (tagBlocks bs)).filter fun (_, l', _) => decide (l'.length = 1)) =
          ((splitsProper (tagBlocks bs)).filter
            fun (x : Int × List (Int × List (Int × V)) × List (Int × List (Int × V))) =>
              decide (x.2.1.length = 1)) := by
        apply List.filter_congr
        intro ⟨_, _, _⟩ _
        rfl
      rw [hfilt_eq2]
      congr 1
      apply List.map_congr_left
      intro ⟨e', l', r'⟩ _
      cases l' with
      | nil => simp [rhsFn]
      | cons p pt =>
        cases pt with
        | cons _ _ => simp [rhsFn]
        | nil =>
          rcases p with ⟨dp, blk⟩
          simp only [Function.comp_apply, rhsFn, List.map_cons, List.map_nil, List.nil_append,
            smul_smul, ← sgn_add, sgn_mod_two, List.map_map]
          rfl
    rw [hpart2, listSum_perm ((partitionsGe2_head_insert_perm rest).map _), listSum_flatMap]
    congr 1
    apply List.map_congr_left
    intro ⟨e0, l, r⟩ _
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro ⟨e2, r'⟩ _
    simp [rhsFn, sgn_mod_two]

/-- Relation on weighted partitions preserved by prepending elements via partitions. -/
inductive PartRel (dx dy : Int) (x y : V) :
    Int × List (List (Int × V)) → Int × List (List (Int × V)) → Prop where
  | eq (e1 e2 : Int) (bs : List (List (Int × V))) :
      e1 % 2 = e2 % 2 → PartRel dx dy x y (e1, bs) (e2, bs)
  | swapBlocks (e1 e2 : Int) (u : List (List (Int × V))) (b1 b2 : List (Int × V))
      (v : List (List (Int × V))) :
      (e1 + listDeg b1 * listDeg b2) % 2 = e2 % 2 →
      PartRel dx dy x y (e1, u ++ b1 :: b2 :: v) (e2, u ++ b2 :: b1 :: v)
  | swapInBlock (e1 e2 : Int) (u : List (List (Int × V)))
      (p q : List (Int × V)) (v : List (List (Int × V))) :
      (e1 + dx * dy) % 2 = e2 % 2 →
      PartRel dx dy x y
        (e1, u ++ (p ++ (dy, y) :: (dx, x) :: q) :: v)
        (e2, u ++ (p ++ (dx, x) :: (dy, y) :: q) :: v)

/-- Symmetric list-level lifting of PartRel up to permutation. -/
def PartListRel (dx dy : Int) (x y : V)
    (L1 L2 : List (Int × List (List (Int × V)))) : Prop :=
  ∃ L1' : List (Int × List (List (Int × V))),
    L1.Perm L1' ∧ List.Forall₂ (PartRel dx dy x y) L1' L2

lemma forall2_append {α β : Type} {R : α → β → Prop} {a1 a2 : List α} {b1 b2 : List β}
    (h1 : List.Forall₂ R a1 b1) (h2 : List.Forall₂ R a2 b2) :
    List.Forall₂ R (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact List.Forall₂.cons ha ih

lemma forall2_partRel_cons_block {dx dy : Int} {x y : V} (b : List (Int × V))
    {L1 L2 : List (Int × List (List (Int × V)))}
    (h : List.Forall₂ (PartRel dx dy x y) L1 L2) :
    List.Forall₂ (PartRel dx dy x y)
      (L1.map fun (e', bs') => (e', b :: bs'))
      (L2.map fun (e', bs') => (e', b :: bs')) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hr _ ihf =>
    apply List.Forall₂.cons _ ihf
    cases hr with
    | eq a1 a2 bs' hm => exact PartRel.eq a1 a2 (b :: bs') hm
    | swapBlocks a1 a2 u b1 b2 v hm => exact PartRel.swapBlocks a1 a2 (b :: u) b1 b2 v hm
    | swapInBlock a1 a2 u p q v hm => exact PartRel.swapInBlock a1 a2 (b :: u) p q v hm

lemma partListRel_append {dx dy : Int} {x y : V}
    {A1 A2 B1 B2 : List (Int × List (List (Int × V)))}
    (hA : PartListRel dx dy x y A1 A2) (hB : PartListRel dx dy x y B1 B2) :
    PartListRel dx dy x y (A1 ++ B1) (A2 ++ B2) := by
  rcases hA with ⟨A1', hAp, hAf⟩
  rcases hB with ⟨B1', hBp, hBf⟩
  exact ⟨A1' ++ B1', hAp.append hBp, forall2_append hAf hBf⟩

lemma partListRel_cons {dx dy : Int} {x y : V}
    {a1 a2 : Int × List (List (Int × V))} {L1 L2 : List (Int × List (List (Int × V)))}
    (ha : PartRel dx dy x y a1 a2) (hL : PartListRel dx dy x y L1 L2) :
    PartListRel dx dy x y (a1 :: L1) (a2 :: L2) := by
  rcases hL with ⟨L1', hLp, hLf⟩
  exact ⟨a1 :: L1', hLp.cons a1, List.Forall₂.cons ha hLf⟩

lemma partRel_insertIntoBlocks {dx dy : Int} {x y : V} (d : Int) (z : V)
    {p1 p2 : Int × List (List (Int × V))} (h : PartRel dx dy x y p1 p2) :
    PartListRel dx dy x y
      ((insertIntoBlocks d z p1.2).map fun (e', bs') => (p1.1 + e', bs'))
      ((insertIntoBlocks d z p2.2).map fun (e', bs') => (p2.1 + e', bs')) := by
  cases h with
  | eq e1 e2 bs hmod =>
    refine ⟨_, List.Perm.refl _, ?_⟩
    induction bs generalizing e1 e2 with
    | nil => simp [insertIntoBlocks]
    | cons b rest ih =>
      simp only [insertIntoBlocks, List.map_cons, List.map_map, Function.comp_def]
      apply List.Forall₂.cons
      · exact PartRel.eq _ _ _ (by omega)
      · have h1 := ih (e1 + d * listDeg b) (e2 + d * listDeg b) (by omega)
        clear ih
        have hmap : ∀ (cs : List (Int × List (List (Int × V)))) (c : Int),
            (cs.map fun x_1 => (c + (x_1.1 + d * listDeg b), b :: x_1.2)) =
            ((cs.map fun (e', bs') => (c + d * listDeg b + e', bs')).map
              fun (e', bs') => (e', b :: bs')) := by
          intro cs c
          rw [List.map_map]
          apply List.map_congr_left
          intro ⟨e', bs'⟩ _
          simp only [Function.comp_apply, Prod.mk.injEq, and_true]
          ring
        rw [hmap, hmap]
        have hlift : ∀ {L1 L2 : List (Int × List (List (Int × V)))},
            List.Forall₂ (PartRel dx dy x y) L1 L2 →
            List.Forall₂ (PartRel dx dy x y)
              (L1.map fun (e', bs') => (e', b :: bs'))
              (L2.map fun (e', bs') => (e', b :: bs')) := by
          intro L1 L2 hf
          induction hf with
          | nil => exact List.Forall₂.nil
          | cons hr _ ihf =>
            apply List.Forall₂.cons _ ihf
            cases hr with
            | eq a1 a2 bs' hm => exact PartRel.eq a1 a2 (b :: bs') hm
            | swapBlocks a1 a2 u b1 b2 v hm =>
              exact PartRel.swapBlocks a1 a2 (b :: u) b1 b2 v hm
            | swapInBlock a1 a2 u p q v hm =>
              exact PartRel.swapInBlock a1 a2 (b :: u) p q v hm
        exact hlift h1
  | swapBlocks e1 e2 u b1 b2 v hmod =>
    induction u generalizing e1 e2 with
    | nil =>
      simp only [List.nil_append, insertIntoBlocks, List.map_cons, List.map_map, Function.comp_def]
      -- Swap the first two elements of LHS so ((d, z) :: b1) matches ((d, z) :: b1)
      -- Wait: LHS has:
      --   0: (e1, ((d, z) :: b1) :: b2 :: v)
      --   1: (e1 + d * |b1|, b1 :: ((d, z) :: b2) :: v)
      --   rest: insert into v, sign e1 + d * |b1| + d * |b2| + ei
      -- RHS has:
      --   0: (e2, ((d, z) :: b2) :: b1 :: v)
      --   1: (e2 + d * |b2|, b2 :: ((d, z) :: b1) :: v)
      --   rest: insert into v, sign e2 + d * |b2| + d * |b1| + ei
      refine ⟨(e1 + (0 + d * listDeg b1), b1 :: ((d, z) :: b2) :: v) ::
              (e1 + 0, ((d, z) :: b1) :: b2 :: v) ::
              ((insertIntoBlocks d z v).map fun x_1 =>
                (e1 + (x_1.1 + d * listDeg b2 + d * listDeg b1), b1 :: b2 :: x_1.2)),
              List.Perm.swap _ _ _, ?_⟩
      apply List.Forall₂.cons
      · apply PartRel.swapBlocks (u := [])
        simp only [listDeg]
        have : e1 + (0 + d * listDeg b1) + listDeg b1 * (d + listDeg b2) =
            (e1 + listDeg b1 * listDeg b2) + 2 * (d * listDeg b1) := by ring
        rw [this]; omega
      · apply List.Forall₂.cons
        · apply PartRel.swapBlocks (u := [])
          simp only [listDeg]
          have : e1 + 0 + (d + listDeg b1) * listDeg b2 =
              (e1 + listDeg b1 * listDeg b2) + d * listDeg b2 := by ring
          rw [this]; omega
        · have haux : ∀ (cs : List (Int × List (List (Int × V)))),
              List.Forall₂ (PartRel dx dy x y)
                (cs.map fun x_1 => (e1 + (x_1.1 + d * listDeg b2 + d * listDeg b1), b1 :: b2 :: x_1.2))
                (cs.map fun x_1 => (e2 + (x_1.1 + d * listDeg b1 + d * listDeg b2), b2 :: b1 :: x_1.2)) := by
            intro cs
            induction cs with
            | nil => exact List.Forall₂.nil
            | cons c cs' ihc =>
              rcases c with ⟨ei, v'⟩
              simp only [List.map_cons]
              apply List.Forall₂.cons _ ihc
              apply PartRel.swapBlocks (u := [])
              have : e1 + (ei + d * listDeg b2 + d * listDeg b1) + listDeg b1 * listDeg b2 =
                  (e1 + listDeg b1 * listDeg b2) + (ei + d * listDeg b1 + d * listDeg b2) := by ring
              rw [this]; omega
          exact haux (insertIntoBlocks d z v)
    | cons hd tl ih =>
      simp only [List.cons_append, insertIntoBlocks, List.map_cons, List.map_map, Function.comp_def]
      apply partListRel_cons
      · exact PartRel.swapBlocks _ _ (((d, z) :: hd) :: tl) b1 b2 v (by omega)
      · rcases ih (e1 + d * listDeg hd) (e2 + d * listDeg hd) (by omega) with ⟨L1', hLp, hLf⟩
        have hmap : ∀ (cs : List (Int × List (List (Int × V)))) (c : Int),
            (cs.map fun x_1 => (c + (x_1.1 + d * listDeg hd), hd :: x_1.2)) =
            ((cs.map fun (e', bs') => (c + d * listDeg hd + e', bs')).map
              fun (e', bs') => (e', hd :: bs')) := by
          intro cs c; rw [List.map_map]
          apply List.map_congr_left; intro ⟨e', bs'⟩ _
          simp only [Function.comp_apply, Prod.mk.injEq, and_true]; ring
        rw [hmap, hmap]
        refine ⟨L1'.map fun (e', bs') => (e', hd :: bs'), hLp.map _, ?_⟩
        clear hLp ih hmod
        have hlift : ∀ {L1 L2 : List (Int × List (List (Int × V)))},
            List.Forall₂ (PartRel dx dy x y) L1 L2 →
            List.Forall₂ (PartRel dx dy x y)
              (L1.map fun (e', bs') => (e', hd :: bs'))
              (L2.map fun (e', bs') => (e', hd :: bs')) := by
          intro L1 L2 hf
          induction hf with
          | nil => exact List.Forall₂.nil
          | cons hr _ ihf =>
            apply List.Forall₂.cons _ ihf
            cases hr with
            | eq a1 a2 bs' hm => exact PartRel.eq a1 a2 (hd :: bs') hm
            | swapBlocks a1 a2 u' b1' b2' v' hm =>
              exact PartRel.swapBlocks a1 a2 (hd :: u') b1' b2' v' hm
            | swapInBlock a1 a2 u' p' q' v' hm =>
              exact PartRel.swapInBlock a1 a2 (hd :: u') p' q' v' hm
        exact hlift hLf
  | swapInBlock e1 e2 u p q v hmod =>
    have hdeg_eq : listDeg (p ++ (dy, y) :: (dx, x) :: q) =
        listDeg (p ++ (dx, x) :: (dy, y) :: q) := by
      simp only [listDeg_append, listDeg]; ring
    induction u generalizing e1 e2 with
    | nil =>
      simp only [List.nil_append, insertIntoBlocks, List.map_cons, List.map_map, Function.comp_def]
      refine ⟨_, List.Perm.refl _, ?_⟩
      apply List.Forall₂.cons
      · exact PartRel.swapInBlock _ _ [] ((d, z) :: p) q v (by omega)
      · have haux : ∀ (cs : List (Int × List (List (Int × V)))),
            List.Forall₂ (PartRel dx dy x y)
              (cs.map fun x_1 => (e1 + (x_1.1 + d * listDeg (p ++ (dy, y) :: (dx, x) :: q)),
                (p ++ (dy, y) :: (dx, x) :: q) :: x_1.2))
              (cs.map fun x_1 => (e2 + (x_1.1 + d * listDeg (p ++ (dx, x) :: (dy, y) :: q)),
                (p ++ (dx, x) :: (dy, y) :: q) :: x_1.2)) := by
          intro cs
          induction cs with
          | nil => exact List.Forall₂.nil
          | cons c cs' ihc =>
            rcases c with ⟨ei, v'⟩
            simp only [List.map_cons]
            apply List.Forall₂.cons _ ihc
            rw [hdeg_eq]
            exact PartRel.swapInBlock _ _ [] p q v' (by omega)
        exact haux (insertIntoBlocks d z v)
    | cons hd tl ih =>
      simp only [List.cons_append, insertIntoBlocks, List.map_cons, List.map_map, Function.comp_def]
      apply partListRel_cons
      · exact PartRel.swapInBlock _ _ (((d, z) :: hd) :: tl) p q v (by omega)
      · rcases ih (e1 + d * listDeg hd) (e2 + d * listDeg hd) (by omega) with ⟨L1', hLp, hLf⟩
        have hmap : ∀ (cs : List (Int × List (List (Int × V)))) (c : Int),
            (cs.map fun x_1 => (c + (x_1.1 + d * listDeg hd), hd :: x_1.2)) =
            ((cs.map fun (e', bs') => (c + d * listDeg hd + e', bs')).map
              fun (e', bs') => (e', hd :: bs')) := by
          intro cs c; rw [List.map_map]
          apply List.map_congr_left; intro ⟨e', bs'⟩ _
          simp only [Function.comp_apply, Prod.mk.injEq, and_true]; ring
        rw [hmap, hmap]
        refine ⟨L1'.map fun (e', bs') => (e', hd :: bs'), hLp.map _, ?_⟩
        clear hLp ih hmod
        have hlift : ∀ {L1 L2 : List (Int × List (List (Int × V)))},
            List.Forall₂ (PartRel dx dy x y) L1 L2 →
            List.Forall₂ (PartRel dx dy x y)
              (L1.map fun (e', bs') => (e', hd :: bs'))
              (L2.map fun (e', bs') => (e', hd :: bs')) := by
          intro L1 L2 hf
          induction hf with
          | nil => exact List.Forall₂.nil
          | cons hr _ ihf =>
            apply List.Forall₂.cons _ ihf
            cases hr with
            | eq a1 a2 bs' hm => exact PartRel.eq a1 a2 (hd :: bs') hm
            | swapBlocks a1 a2 u' b1' b2' v' hm =>
              exact PartRel.swapBlocks a1 a2 (hd :: u') b1' b2' v' hm
            | swapInBlock a1 a2 u' p' q' v' hm =>
              exact PartRel.swapInBlock a1 a2 (hd :: u') p' q' v' hm
        exact hlift hLf

lemma partListRel_step {dx dy : Int} {x y : V} (d : Int) (z : V)
    {L1 L2 : List (Int × List (List (Int × V)))}
    (h : PartListRel dx dy x y L1 L2) :
    PartListRel dx dy x y
      (L1.flatMap fun (e, bs) =>
        (e, [(d, z)] :: bs) ::
        (insertIntoBlocks d z bs).map fun (e', bs') => (e + e', bs'))
      (L2.flatMap fun (e, bs) =>
        (e, [(d, z)] :: bs) ::
        (insertIntoBlocks d z bs).map fun (e', bs') => (e + e', bs')) := by
  rcases h with ⟨L1', hLp, hLf⟩
  have hfm : PartListRel dx dy x y
      (L1'.flatMap fun (e, bs) =>
        (e, [(d, z)] :: bs) ::
        (insertIntoBlocks d z bs).map fun (e', bs') => (e + e', bs'))
      (L2.flatMap fun (e, bs) =>
        (e, [(d, z)] :: bs) ::
        (insertIntoBlocks d z bs).map fun (e', bs') => (e + e', bs')) := by
    clear hLp
    induction hLf with
    | nil => exact ⟨[], List.Perm.refl _, List.Forall₂.nil⟩
    | cons hr _ ihf =>
      simp only [List.flatMap_cons]
      apply partListRel_append _ ihf
      apply partListRel_cons
      · cases hr with
        | eq a1 a2 bs hm => exact PartRel.eq a1 a2 ([(d, z)] :: bs) hm
        | swapBlocks a1 a2 u b1 b2 v hm =>
          exact PartRel.swapBlocks a1 a2 ([(d, z)] :: u) b1 b2 v hm
        | swapInBlock a1 a2 u p q v hm =>
          exact PartRel.swapInBlock a1 a2 ([(d, z)] :: u) p q v hm
      · exact partRel_insertIntoBlocks d z hr
  rcases hfm with ⟨M, hMp, hMf⟩
  exact ⟨M, (hLp.flatMap_right _).trans hMp, hMf⟩

lemma insertIntoBlocks_swap_two {dx dy : Int} {x y : V}
    (e : Int) (bs : List (List (Int × V))) :
    PartListRel dx dy x y
      ((insertIntoBlocks dx x bs).flatMap fun (e1, bs1) =>
        (insertIntoBlocks dy y bs1).map fun (e2, bs2) => (e + e1 + e2, bs2))
      ((insertIntoBlocks dy y bs).flatMap fun (e1, bs1) =>
        (insertIntoBlocks dx x bs1).map fun (e2, bs2) => (e + dx * dy + e1 + e2, bs2)) := by
  induction bs generalizing e with
  | nil => exact ⟨[], List.Perm.refl _, List.Forall₂.nil⟩
  | cons b rest ih =>
    simp only [insertIntoBlocks, List.flatMap_cons, List.map_cons, List.map_map,
      List.flatMap_map, List.cons_append, add_zero]
    -- Head of both: both inserted into b -> swapInBlock!
    -- Cross terms: x into b and y into rest vs y into b and x into rest -> eq!
    -- Tail: both into rest -> ih!
    have hL_split :
        ((e, ((dy, y) :: (dx, x) :: b) :: rest) ::
          ((insertIntoBlocks dy y rest).map fun x_1 =>
              (e + (x_1.1 + dy * listDeg ((dx, x) :: b)), ((dx, x) :: b) :: x_1.2)) ++
          ((insertIntoBlocks dx x rest).flatMap fun x_1 =>
            (e + (x_1.1 + dx * listDeg b), ((dy, y) :: b) :: x_1.2) ::
            ((insertIntoBlocks dy y x_1.2).map fun x_2 =>
              (e + (x_1.1 + dx * listDeg b) + (x_2.1 + dy * listDeg b), b :: x_2.2)))).Perm
        ((e, ((dy, y) :: (dx, x) :: b) :: rest) ::
          (((insertIntoBlocks dy y rest).map fun x_1 =>
              (e + (x_1.1 + dy * listDeg ((dx, x) :: b)), ((dx, x) :: b) :: x_1.2)) ++
           ((insertIntoBlocks dx x rest).map fun x_1 =>
              (e + (x_1.1 + dx * listDeg b), ((dy, y) :: b) :: x_1.2)) ++
           ((insertIntoBlocks dx x rest).flatMap fun x_1 =>
              (insertIntoBlocks dy y x_1.2).map fun x_2 =>
                (e + (x_1.1 + dx * listDeg b) + (x_2.1 + dy * listDeg b), b :: x_2.2)))) := by
      apply List.Perm.cons
      simp only [List.append_assoc]
      apply List.Perm.append_left
      clear ih
      induction insertIntoBlocks dx x rest with
      | nil => simp
      | cons q qs ihq =>
        simp only [List.flatMap_cons, List.map_cons, List.cons_append]
        apply List.Perm.cons
        refine (List.Perm.append_left _ ihq).trans ?_
        rw [← List.append_assoc, ← List.append_assoc]
        apply List.Perm.append_right
        exact List.perm_append_comm
    have hR_split :
        ((e + dx * dy, ((dx, x) :: (dy, y) :: b) :: rest) ::
          ((insertIntoBlocks dx x rest).map fun x_1 =>
              (e + dx * dy + (x_1.1 + dx * listDeg ((dy, y) :: b)), ((dy, y) :: b) :: x_1.2)) ++
          ((insertIntoBlocks dy y rest).flatMap fun x_1 =>
            (e + dx * dy + (x_1.1 + dy * listDeg b), ((dx, x) :: b) :: x_1.2) ::
            ((insertIntoBlocks dx x x_1.2).map fun x_2 =>
              (e + dx * dy + (x_1.1 + dy * listDeg b) + (x_2.1 + dx * listDeg b), b :: x_2.2)))).Perm
        ((e + dx * dy, ((dx, x) :: (dy, y) :: b) :: rest) ::
          (((insertIntoBlocks dx x rest).map fun x_1 =>
              (e + dx * dy + (x_1.1 + dx * listDeg ((dy, y) :: b)), ((dy, y) :: b) :: x_1.2)) ++
           ((insertIntoBlocks dy y rest).map fun x_1 =>
              (e + dx * dy + (x_1.1 + dy * listDeg b), ((dx, x) :: b) :: x_1.2)) ++
           ((insertIntoBlocks dy y rest).flatMap fun x_1 =>
              (insertIntoBlocks dx x x_1.2).map fun x_2 =>
                (e + dx * dy + (x_1.1 + dy * listDeg b) + (x_2.1 + dx * listDeg b), b :: x_2.2)))) := by
      apply List.Perm.cons
      simp only [List.append_assoc]
      apply List.Perm.append_left
      clear ih
      induction insertIntoBlocks dy y rest with
      | nil => simp
      | cons q qs ihq =>
        simp only [List.flatMap_cons, List.map_cons, List.cons_append]
        apply List.Perm.cons
        refine (List.Perm.append_left _ ihq).trans ?_
        rw [← List.append_assoc, ← List.append_assoc]
        apply List.Perm.append_right
        exact List.perm_append_comm
    -- Match each of the 4 pieces!
    have h1 : PartRel dx dy x y
        (e, ((dy, y) :: (dx, x) :: b) :: rest)
        (e + dx * dy, ((dx, x) :: (dy, y) :: b) :: rest) :=
      PartRel.swapInBlock e (e + dx * dy) [] [] b rest rfl
    have h2 : List.Forall₂ (PartRel dx dy x y)
        ((insertIntoBlocks dy y rest).map fun x_1 =>
          (e + (x_1.1 + dy * listDeg ((dx, x) :: b)), ((dx, x) :: b) :: x_1.2))
        ((insertIntoBlocks dy y rest).map fun x_1 =>
          (e + dx * dy + (x_1.1 + dy * listDeg b), ((dx, x) :: b) :: x_1.2)) := by
      clear ih hL_split hR_split
      induction insertIntoBlocks dy y rest with
      | nil => exact List.Forall₂.nil
      | cons q qs ihq =>
        rcases q with ⟨e1, rest'⟩
        simp only [List.map_cons]
        apply List.Forall₂.cons _ ihq
        apply PartRel.eq
        simp only [listDeg]
        have : e + (e1 + dy * (dx + listDeg b)) = e + dx * dy + (e1 + dy * listDeg b) := by ring
        rw [this]
    have h3 : List.Forall₂ (PartRel dx dy x y)
        ((insertIntoBlocks dx x rest).map fun x_1 =>
          (e + (x_1.1 + dx * listDeg b), ((dy, y) :: b) :: x_1.2))
        ((insertIntoBlocks dx x rest).map fun x_1 =>
          (e + dx * dy + (x_1.1 + dx * listDeg ((dy, y) :: b)), ((dy, y) :: b) :: x_1.2)) := by
      clear ih hL_split hR_split
      induction insertIntoBlocks dx x rest with
      | nil => exact List.Forall₂.nil
      | cons q qs ihq =>
        rcases q with ⟨e1, rest'⟩
        simp only [List.map_cons]
        apply List.Forall₂.cons _ ihq
        apply PartRel.eq
        simp only [listDeg]
        have : e + dx * dy + (e1 + dx * (dy + listDeg b)) =
            (e + (e1 + dx * listDeg b)) + 2 * (dx * dy) := by ring
        rw [this]; omega
    rcases ih (e + dx * listDeg b + dy * listDeg b) with ⟨M, hMp, hMf⟩
    have h4L : ((insertIntoBlocks dx x rest).flatMap fun x_1 =>
        (insertIntoBlocks dy y x_1.2).map fun x_2 =>
          (e + (x_1.1 + dx * listDeg b) + (x_2.1 + dy * listDeg b), b :: x_2.2)) =
        (((insertIntoBlocks dx x rest).flatMap fun (e1, bs1) =>
          (insertIntoBlocks dy y bs1).map fun (e2, bs2) =>
            (e + dx * listDeg b + dy * listDeg b + e1 + e2, bs2)).map
          fun (e', bs') => (e', b :: bs')) := by
      rw [List.map_flatMap]
      apply List.flatMap_congr; intro ⟨e1, bs1⟩ _
      rw [List.map_map]
      apply List.map_congr_left; intro ⟨e2, bs2⟩ _
      simp only [Function.comp_apply, Prod.mk.injEq, and_true]; ring
    have h4R : ((insertIntoBlocks dy y rest).flatMap fun x_1 =>
        (insertIntoBlocks dx x x_1.2).map fun x_2 =>
          (e + dx * dy + (x_1.1 + dy * listDeg b) + (x_2.1 + dx * listDeg b), b :: x_2.2)) =
        (((insertIntoBlocks dy y rest).flatMap fun (e1, bs1) =>
          (insertIntoBlocks dx x bs1).map fun (e2, bs2) =>
            (e + dx * listDeg b + dy * listDeg b + dx * dy + e1 + e2, bs2)).map
          fun (e', bs') => (e', b :: bs')) := by
      rw [List.map_flatMap]
      apply List.flatMap_congr; intro ⟨e1, bs1⟩ _
      rw [List.map_map]
      apply List.map_congr_left; intro ⟨e2, bs2⟩ _
      simp only [Function.comp_apply, Prod.mk.injEq, and_true]; ring
    have h4f : List.Forall₂ (PartRel dx dy x y)
        (M.map fun (e', bs') => (e', b :: bs'))
        ((insertIntoBlocks dy y rest).flatMap fun x_1 =>
          (insertIntoBlocks dx x x_1.2).map fun x_2 =>
            (e + dx * dy + (x_1.1 + dy * listDeg b) + (x_2.1 + dx * listDeg b), b :: x_2.2)) := by
      rw [h4R]
      exact forall2_partRel_cons_block b hMf
    -- Combine h1, h3, h2, h4f with a permutation matching hR_split!
    have hcomb_rel : List.Forall₂ (PartRel dx dy x y)
        ((e, ((dy, y) :: (dx, x) :: b) :: rest) ::
          (((insertIntoBlocks dx x rest).map fun x_1 =>
              (e + (x_1.1 + dx * listDeg b), ((dy, y) :: b) :: x_1.2)) ++
           ((insertIntoBlocks dy y rest).map fun x_1 =>
              (e + (x_1.1 + dy * listDeg ((dx, x) :: b)), ((dx, x) :: b) :: x_1.2)) ++
           (M.map fun (e', bs') => (e', b :: bs'))))
        ((e + dx * dy, ((dx, x) :: (dy, y) :: b) :: rest) ::
          (((insertIntoBlocks dx x rest).map fun x_1 =>
              (e + dx * dy + (x_1.1 + dx * listDeg ((dy, y) :: b)), ((dy, y) :: b) :: x_1.2)) ++
           ((insertIntoBlocks dy y rest).map fun x_1 =>
              (e + dx * dy + (x_1.1 + dy * listDeg b), ((dx, x) :: b) :: x_1.2)) ++
           ((insertIntoBlocks dy y rest).flatMap fun x_1 =>
              (insertIntoBlocks dx x x_1.2).map fun x_2 =>
                (e + dx * dy + (x_1.1 + dy * listDeg b) + (x_2.1 + dx * listDeg b), b :: x_2.2)))) :=
      List.Forall₂.cons h1 (forall2_append (forall2_append h3 h2) h4f)
    -- Transfer across hR_split.symm!
    have hperm_back : ∀ {γ : Type} {R : γ → γ → Prop} {A B B' : List γ},
        List.Forall₂ R A B' → B.Perm B' → ∃ A', A.Perm A' ∧ List.Forall₂ R A' B := by
      intro γ R A B B' hAB hBB'
      induction hBB' generalizing A with
      | nil =>
        cases hAB
        exact ⟨[], List.Perm.refl _, List.Forall₂.nil⟩
      | cons x _ ihp =>
        cases hAB with
        | cons ha htl =>
          rcases ihp htl with ⟨A', hAp, hAf⟩
          exact ⟨_ :: A', hAp.cons _, List.Forall₂.cons ha hAf⟩
      | swap x y l =>
        cases hAB with
        | cons ha h1 =>
          cases h1 with
          | cons hb h2 =>
            exact ⟨_ :: _ :: _, List.Perm.swap _ _ _, List.Forall₂.cons hb (List.Forall₂.cons ha h2)⟩
      | trans _ _ ih1 ih2 =>
        rcases ih2 hAB with ⟨A1, hA1p, hA1f⟩
        rcases ih1 hA1f with ⟨A2, hA2p, hA2f⟩
        exact ⟨A2, hA1p.trans hA2p, hA2f⟩
    rcases hperm_back hcomb_rel hR_split with ⟨A', hA'p, hA'f⟩
    refine ⟨A', ?_, hA'f⟩
    refine hL_split.trans ?_
    refine (List.Perm.cons _ ?_).trans hA'p
    rw [h4L]
    exact (List.Perm.append_right _ List.perm_append_comm).trans (List.Perm.append_left _ (hMp.map _))

lemma partitions_swap_rel (pre : List (Int × V)) (dx : Int) (x : V) (dy : Int) (y : V)
    (post : List (Int × V)) :
    PartListRel dx dy x y
      (partitions (pre ++ (dy, y) :: (dx, x) :: post))
      ((partitions (pre ++ (dx, x) :: (dy, y) :: post)).map fun (e, bs) => (e + dx * dy, bs)) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, partitions]
    rw [List.map_flatMap]
    -- Show for each (e, bs) in partitions post, the two step-2 expansions are PartListRel!
    have hstep2 : ∀ (p : Int × List (List (Int × V))),
        PartListRel dx dy x y
          (((p.1, [(dx, x)] :: p.2) ::
            (insertIntoBlocks dx x p.2).map fun (e', bs') => (p.1 + e', bs')).flatMap
            fun (e, bs) =>
              (e, [(dy, y)] :: bs) ::
              (insertIntoBlocks dy y bs).map fun (e', bs') => (e + e', bs'))
          ((((p.1, [(dy, y)] :: p.2) ::
            (insertIntoBlocks dy y p.2).map fun (e', bs') => (p.1 + e', bs')).flatMap
            fun (e, bs) =>
              (e, [(dx, x)] :: bs) ::
              (insertIntoBlocks dx x bs).map fun (e', bs') => (e + e', bs')).map
            fun (e, bs) => (e + dx * dy, bs)) := by
      intro ⟨e, bs⟩
      simp only [List.flatMap_cons, insertIntoBlocks, List.map_cons, List.map_map,
        List.flatMap_map, List.cons_append, List.map_append, add_zero, listDeg]
      -- LHS has:
      --   0: (e, [(dy, y)] :: [(dx, x)] :: bs)
      --   1: (e, [(dy, y), (dx, x)] :: bs)
      --   A: insert y into bs after [(dx, x)]: (e + e1 + dy * dx, [(dx, x)] :: bs')
      --   B: insert x into bs then [(dy, y)] at front: (e + e1, [(dy, y)] :: bs')
      --   C: insert x into bs then insert y into bs': (e + e1 + e2, bs'')
      -- RHS has:
      --   0: (e + dx * dy, [(dx, x)] :: [(dy, y)] :: bs)
      --   1: (e + dx * dy, [(dx, x), (dy, y)] :: bs)
      --   B': insert x into bs after [(dy, y)]: (e + e1 + dx * dy + dx * dy, [(dy, y)] :: bs')
      --   A': insert y into bs then [(dx, x)] at front: (e + e1 + dx * dy, [(dx, x)] :: bs')
      --   C': insert y into bs then insert x into bs': (e + e1 + e2 + dx * dy, bs'')
      have h0 : PartRel dx dy x y
          (e, [(dy, y)] :: [(dx, x)] :: bs)
          (e + dx * dy, [(dx, x)] :: [(dy, y)] :: bs) := by
        apply PartRel.swapBlocks (u := [])
        simp only [listDeg, add_zero]
        have : e + dy * dx = e + dx * dy := by ring
        rw [this]
      have h1 : PartRel dx dy x y
          (e, [(dy, y), (dx, x)] :: bs)
          (e + dx * dy, [(dx, x), (dy, y)] :: bs) :=
        PartRel.swapInBlock e (e + dx * dy) [] [] [] bs rfl
      have hA : List.Forall₂ (PartRel dx dy x y)
          ((insertIntoBlocks dy y bs).map fun x_1 => (e + (x_1.1 + dy * dx), [(dx, x)] :: x_1.2))
          ((insertIntoBlocks dy y bs).map fun x_1 => (e + x_1.1 + dx * dy, [(dx, x)] :: x_1.2)) := by
        induction insertIntoBlocks dy y bs with
        | nil => exact List.Forall₂.nil
        | cons q qs ihq =>
          rcases q with ⟨e1, bs1⟩
          simp only [List.map_cons]
          apply List.Forall₂.cons _ ihq
          apply PartRel.eq
          have : e + (e1 + dy * dx) = e + e1 + dx * dy := by ring
          rw [this]
      have hB : List.Forall₂ (PartRel dx dy x y)
          ((insertIntoBlocks dx x bs).map fun x_1 => (e + x_1.1, [(dy, y)] :: x_1.2))
          ((insertIntoBlocks dx x bs).map fun x_1 =>
            (e + (x_1.1 + dx * dy) + dx * dy, [(dy, y)] :: x_1.2)) := by
        induction insertIntoBlocks dx x bs with
        | nil => exact List.Forall₂.nil
        | cons q qs ihq =>
          rcases q with ⟨e1, bs1⟩
          simp only [List.map_cons]
          apply List.Forall₂.cons _ ihq
          apply PartRel.eq
          have : e + (e1 + dx * dy) + dx * dy = (e + e1) + 2 * (dx * dy) := by ring
          rw [this]; omega
      rcases insertIntoBlocks_swap_two (dx := dx) (dy := dy) (x := x) (y := y) e bs with ⟨M, hMp, hMf⟩
      -- Split LHS flatMap and RHS flatMap
      have hL_sp :
          ((insertIntoBlocks dx x bs).flatMap fun x_1 =>
            (e + x_1.1, [(dy, y)] :: x_1.2) ::
            ((insertIntoBlocks dy y x_1.2).map fun x_2 => (e + x_1.1 + x_2.1, x_2.2))).Perm
          (((insertIntoBlocks dx x bs).map fun x_1 => (e + x_1.1, [(dy, y)] :: x_1.2)) ++
           ((insertIntoBlocks dx x bs).flatMap fun (e1, bs1) =>
              (insertIntoBlocks dy y bs1).map fun (e2, bs2) => (e + e1 + e2, bs2))) := by
        induction insertIntoBlocks dx x bs with
        | nil => simp
        | cons q qs ihq =>
          rcases q with ⟨e1, bs1⟩
          simp only [List.flatMap_cons, List.map_cons, List.cons_append]
          apply List.Perm.cons
          refine (List.Perm.append_left _ ihq).trans ?_
          rw [← List.append_assoc, ← List.append_assoc]
          apply List.Perm.append_right
          exact List.perm_append_comm
      have hR_sp :
          (((insertIntoBlocks dy y bs).flatMap fun x_1 =>
            (e + x_1.1, [(dx, x)] :: x_1.2) ::
            ((insertIntoBlocks dx x x_1.2).map fun x_2 => (e + x_1.1 + x_2.1, x_2.2))).map
            fun (e', bs') => (e' + dx * dy, bs')).Perm
          (((insertIntoBlocks dy y bs).map fun x_1 => (e + x_1.1 + dx * dy, [(dx, x)] :: x_1.2)) ++
           ((insertIntoBlocks dy y bs).flatMap fun (e1, bs1) =>
              (insertIntoBlocks dx x bs1).map fun (e2, bs2) => (e + dx * dy + e1 + e2, bs2))) := by
        rw [List.map_flatMap]
        have hR1 :
            ((insertIntoBlocks dy y bs).flatMap fun x_1 =>
              (e + x_1.1 + dx * dy, [(dx, x)] :: x_1.2) ::
              ((insertIntoBlocks dx x x_1.2).map fun x_2 => (e + x_1.1 + x_2.1 + dx * dy, x_2.2))).Perm
            (((insertIntoBlocks dy y bs).map fun x_1 => (e + x_1.1 + dx * dy, [(dx, x)] :: x_1.2)) ++
             ((insertIntoBlocks dy y bs).flatMap fun (e1, bs1) =>
                (insertIntoBlocks dx x bs1).map fun (e2, bs2) => (e + e1 + e2 + dx * dy, bs2))) := by
          induction insertIntoBlocks dy y bs with
          | nil => simp
          | cons q qs ihq =>
            rcases q with ⟨e1, bs1⟩
            simp only [List.flatMap_cons, List.map_cons, List.cons_append]
            apply List.Perm.cons
            refine (List.Perm.append_left _ ihq).trans ?_
            rw [← List.append_assoc, ← List.append_assoc]
            apply List.Perm.append_right
            exact List.perm_append_comm
        have hR2 : ((insertIntoBlocks dy y bs).flatMap fun (e1, bs1) =>
            (insertIntoBlocks dx x bs1).map fun (e2, bs2) => (e + e1 + e2 + dx * dy, bs2)) =
            ((insertIntoBlocks dy y bs).flatMap fun (e1, bs1) =>
              (insertIntoBlocks dx x bs1).map fun (e2, bs2) => (e + dx * dy + e1 + e2, bs2)) := by
          apply List.flatMap_congr; intro ⟨e1, bs1⟩ _
          apply List.map_congr_left; intro ⟨e2, bs2⟩ _
          simp only [Prod.mk.injEq, and_true]; ring
        rw [← hR2]
        simpa [List.map_cons, List.map_map, Function.comp_def] using hR1
      have hcomb_rel : List.Forall₂ (PartRel dx dy x y)
          ((e, [(dy, y)] :: [(dx, x)] :: bs) ::
           (e, [(dy, y), (dx, x)] :: bs) ::
           (((insertIntoBlocks dx x bs).map fun x_1 => (e + x_1.1, [(dy, y)] :: x_1.2)) ++
            ((insertIntoBlocks dy y bs).map fun x_1 => (e + (x_1.1 + dy * dx), [(dx, x)] :: x_1.2)) ++
            M))
          ((e + dx * dy, [(dx, x)] :: [(dy, y)] :: bs) ::
           (e + dx * dy, [(dx, x), (dy, y)] :: bs) ::
           (((insertIntoBlocks dx x bs).map fun x_1 =>
              (e + (x_1.1 + dx * dy) + dx * dy, [(dy, y)] :: x_1.2)) ++
            ((insertIntoBlocks dy y bs).map fun x_1 => (e + x_1.1 + dx * dy, [(dx, x)] :: x_1.2)) ++
            ((insertIntoBlocks dy y bs).flatMap fun (e1, bs1) =>
              (insertIntoBlocks dx x bs1).map fun (e2, bs2) => (e + dx * dy + e1 + e2, bs2)))) :=
        List.Forall₂.cons h0 (List.Forall₂.cons h1 (forall2_append (forall2_append hB hA) hMf))
      have hperm_back : ∀ {γ : Type} {R : γ → γ → Prop} {A B B' : List γ},
          List.Forall₂ R A B' → B.Perm B' → ∃ A', A.Perm A' ∧ List.Forall₂ R A' B := by
        intro γ R A B B' hAB hBB'
        induction hBB' generalizing A with
        | nil => cases hAB; exact ⟨[], List.Perm.refl _, List.Forall₂.nil⟩
        | cons x _ ihp =>
          cases hAB with
          | cons ha htl =>
            rcases ihp htl with ⟨A', hAp, hAf⟩
            exact ⟨_ :: A', hAp.cons _, List.Forall₂.cons ha hAf⟩
        | swap x y l =>
          cases hAB with
          | cons ha h1 =>
            cases h1 with
            | cons hb h2 =>
              exact ⟨_ :: _ :: _, List.Perm.swap _ _ _, List.Forall₂.cons hb (List.Forall₂.cons ha h2)⟩
        | trans _ _ ih1 ih2 =>
          rcases ih2 hAB with ⟨A1, hA1p, hA1f⟩
          rcases ih1 hA1f with ⟨A2, hA2p, hA2f⟩
          exact ⟨A2, hA1p.trans hA2p, hA2f⟩
      have hR_total :
          ((e + dx * dy, [(dx, x)] :: [(dy, y)] :: bs) ::
           (e + dx * dy, [(dx, x), (dy, y)] :: bs) ::
           ((insertIntoBlocks dx x bs).map fun (e1, bs1) =>
              (e + (e1 + dx * dy) + dx * dy, [(dy, y)] :: bs1)) ++
           (((insertIntoBlocks dy y bs).flatMap fun (e1, bs1) =>
              (e + e1, [(dx, x)] :: bs1) ::
              ((insertIntoBlocks dx x bs1).map fun (e2, bs2) => (e + e1 + e2, bs2))).map
              fun ((e' : Int), (bs' : List (List (Int × V)))) => (e' + dx * dy, bs'))).Perm
          ((e + dx * dy, [(dx, x)] :: [(dy, y)] :: bs) ::
           (e + dx * dy, [(dx, x), (dy, y)] :: bs) ::
           (((insertIntoBlocks dx x bs).map fun (e1, bs1) =>
              (e + (e1 + dx * dy) + dx * dy, [(dy, y)] :: bs1)) ++
            ((insertIntoBlocks dy y bs).map fun (e1, bs1) => (e + e1 + dx * dy, [(dx, x)] :: bs1)) ++
            ((insertIntoBlocks dy y bs).flatMap fun (e1, bs1) =>
              (insertIntoBlocks dx x bs1).map fun ((e2 : Int), (bs2 : List (List (Int × V)))) => (e + dx * dy + e1 + e2, bs2)))) := by
        simp only [List.cons_append, List.append_assoc]
        exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.append_left _ hR_sp))
      rcases hperm_back hcomb_rel hR_total with ⟨A', hA'p, hA'f⟩
      refine ⟨A', ?_, hA'f⟩
      have hL_tot :
          (((insertIntoBlocks dy y bs).map fun (e1, bs1) => (e + (e1 + dy * dx), [(dx, x)] :: bs1)) ++
           ((insertIntoBlocks dx x bs).flatMap fun (e1, bs1) =>
              (e + e1, [(dy, y)] :: bs1) ::
              ((insertIntoBlocks dy y bs1).map fun (e2, bs2) => (e + e1 + e2, bs2)))).Perm
          (((insertIntoBlocks dx x bs).map fun (e1, bs1) => (e + e1, [(dy, y)] :: bs1)) ++
           ((insertIntoBlocks dy y bs).map fun (e1, bs1) => (e + (e1 + dy * dx), [(dx, x)] :: bs1)) ++
           M) := by
        refine (List.Perm.append_left _ hL_sp).trans ?_
        rw [← List.append_assoc]
        exact (List.Perm.append_right _ List.perm_append_comm).trans (List.Perm.append_left _ hMp)
      exact (List.Perm.cons _ (List.Perm.cons _ hL_tot)).trans hA'p
    -- Cleanly combine hstep2 over partitions post
    rw [List.flatMap_assoc, List.flatMap_assoc]
    have hstep2' : ∀ (p : Int × List (List (Int × V))),
        PartListRel dx dy x y
          (List.flatMap
            (fun x_1 => (x_1.1, [(dy, y)] :: x_1.2) ::
              List.map (fun x_2 => (x_1.1 + x_2.1, x_2.2)) (insertIntoBlocks dy y x_1.2))
            ((p.1, [(dx, x)] :: p.2) ::
              List.map (fun x_1 => (p.1 + x_1.1, x_1.2)) (insertIntoBlocks dx x p.2)))
          (List.flatMap
            (fun a => List.map (fun x_1 => (x_1.1 + dx * dy, x_1.2))
              ((a.1, [(dx, x)] :: a.2) ::
                List.map (fun x_1 => (a.1 + x_1.1, x_1.2)) (insertIntoBlocks dx x a.2)))
            ((p.1, [(dy, y)] :: p.2) ::
              List.map (fun x_1 => (p.1 + x_1.1, x_1.2)) (insertIntoBlocks dy y p.2))) := by
      intro p
      have h := hstep2 p
      rw [List.map_flatMap] at h
      exact h
    induction partitions post with
    | nil => exact ⟨[], List.Perm.refl _, List.Forall₂.nil⟩
    | cons q qs ihq =>
      simp only [List.flatMap_cons]
      exact partListRel_append (hstep2' q) ihq
  | cons hd tl ih =>
    rcases hd with ⟨d, z⟩
    simp only [List.cons_append, partitions]
    have hst := partListRel_step d z ih
    have hR_eq : (((partitions (tl ++ (dx, x) :: (dy, y) :: post)).map fun (e, bs) =>
        (e + dx * dy, bs)).flatMap fun (e, bs) =>
          (e, [(d, z)] :: bs) ::
          (insertIntoBlocks d z bs).map fun (e', bs') => (e + e', bs')) =
        (((partitions (tl ++ (dx, x) :: (dy, y) :: post)).flatMap fun (e, bs) =>
          (e, [(d, z)] :: bs) ::
          (insertIntoBlocks d z bs).map fun (e', bs') => (e + e', bs')).map
          fun (e, bs) => (e + dx * dy, bs)) := by
      rw [List.flatMap_map, List.map_flatMap]
      apply List.flatMap_congr; intro ⟨e, bs⟩ _
      simp only [List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left; intro ⟨e', bs'⟩ _
      simp only [Function.comp_apply, Prod.mk.injEq, and_true]; ring
    rw [hR_eq] at hst
    exact hst

lemma F_symm_aux : ∀ n (pre : List (Int × V)) (dx : Int) (x : V) (dy : Int) (y : V)
    (post : List (Int × V)),
    (pre ++ (dy, y) :: (dx, x) :: post).length ≤ n →
    AllHomog GV pre → GV.isHomog dx x → GV.isHomog dy y → AllHomog GV post →
    F CW dV sdr (pre ++ (dy, y) :: (dx, x) :: post) =
      sgn K (dx * dy) • F CW dV sdr (pre ++ (dx, x) :: (dy, y) :: post) := by
  intro n
  induction n with
  | zero =>
    intro pre dx x dy y post hlen
    simp at hlen
  | succ n ih =>
    intro pre dx x dy y post hlen hpre hx hy hpost
    have hlen1 : (pre ++ (dy, y) :: (dx, x) :: post).length ≥ 2 := by simp; omega
    have hlen2 : (pre ++ (dx, x) :: (dy, y) :: post).length ≥ 2 := by simp; omega
    rw [F_ge2 CW dV sdr _ hlen1, F_ge2 CW dV sdr _ hlen2, smul_neg, ← sdr.h_smul]
    congr 2
    -- Show S (pre ++ (dy, y) :: (dx, x) :: post) = sgn (dx * dy) • S (pre ++ (dx, x) :: (dy, y) :: post)
    have hG1 : AllHomog GV (pre ++ (dy, y) :: (dx, x) :: post) :=
      (allHomog_append GV pre _).2 ⟨hpre, hy, hx, hpost⟩
    have hG2 : AllHomog GV (pre ++ (dx, x) :: (dy, y) :: post) :=
      (allHomog_append GV pre _).2 ⟨hpre, hx, hy, hpost⟩
    rcases partitions_swap_rel pre dx x dy y post with ⟨L1', hLp, hLf⟩
    -- Use evalGe2 on partitions instead of partitionsGe2!
    let evalGe2 : Int × List (List (Int × V)) → W := fun (e, bs) =>
      if bs.length ≥ 2 then
        sgn K e • CW.alg.b (bs.map fun blk => (listDeg blk, F CW dV sdr blk))
      else 0
    have hS_eq : ∀ xs : List (Int × V),
        S CW dV sdr xs = listSum ((partitions xs).map evalGe2) := by
      intro xs
      unfold S partitionsGe2 evalGe2
      rw [← listSum_map_ite_zero]
      congr 1; apply List.map_congr_left; intro ⟨e, bs⟩ _; simp
    rw [hS_eq, hS_eq, listSum_perm (hLp.map evalGe2), ← listSum_map_smul]
    -- Show every pair in hLf has equal evalGe2!
    have hmem_L1' : ∀ p ∈ L1', p ∈ partitions (pre ++ (dy, y) :: (dx, x) :: post) :=
      fun p hp => hLp.mem_iff.2 hp
    have hmem_L2 : ∀ q ∈ (partitions (pre ++ (dx, x) :: (dy, y) :: post)).map
        (fun (e, bs) => (e + dx * dy, bs)),
        ∃ e0, (e0, q.2) ∈ partitions (pre ++ (dx, x) :: (dy, y) :: post) := by
      intro q hq
      simp only [List.mem_map] at hq
      rcases hq with ⟨⟨e0, bs0⟩, hm0, rfl⟩
      exact ⟨e0, hm0⟩
    have hsum_eq : ∀ (A B : List (Int × List (List (Int × V)))),
        List.Forall₂ (PartRel dx dy x y) A B →
        (∀ p ∈ A, p ∈ partitions (pre ++ (dy, y) :: (dx, x) :: post)) →
        (∀ q ∈ B, ∃ e0, (e0, q.2) ∈ partitions (pre ++ (dx, x) :: (dy, y) :: post)) →
        listSum (A.map evalGe2) = listSum (B.map evalGe2) := by
      intro A B hf hA hB
      induction hf with
      | nil => rfl
      | cons hr _ ihf =>
        simp only [List.map_cons, listSum]
        congr 1
        · have hp1 := hA _ (List.mem_cons_self ..)
          rcases hB _ (List.mem_cons_self ..) with ⟨e0, hp2⟩
          rcases partitions_props hp1 with ⟨hne1, _, _⟩
          have hall1 := partitions_allHomog hG1 hp1
          rcases partitions_props hp2 with ⟨hne2, _, _⟩
          have hall2 := partitions_allHomog hG2 hp2
          cases hr with
          | eq e1 e2 bs hmod =>
            simp only [evalGe2]
            split_ifs
            · rw [sgn_eq_of_mod_eq hmod]
            · rfl
          | swapBlocks e1 e2 u b1 b2 v hmod =>
            simp only [evalGe2, List.length_append, List.length_cons]
            have hge2 : u.length + (v.length + 1 + 1) ≥ 2 := by omega
            simp only [hge2, ↓reduceIte, List.map_append, List.map_cons]
            have hu : AllHomog GW (u.map fun blk => (listDeg blk, F CW dV sdr blk)) :=
              map_F_allHomog CW dV sdr u
                (fun blk h => hall1 blk (List.mem_append_left _ h))
                (fun blk h => hne1 blk (List.mem_append_left _ h))
            have hb1 : GW.isHomog (listDeg b1) (F CW dV sdr b1) :=
              F_homog CW dV sdr b1
                (hall1 b1 (List.mem_append_right _ (List.mem_cons_self ..)))
                (hne1 b1 (List.mem_append_right _ (List.mem_cons_self ..)))
            have hb2 : GW.isHomog (listDeg b2) (F CW dV sdr b2) :=
              F_homog CW dV sdr b2
                (hall1 b2 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
                (hne1 b2 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
            have hv : AllHomog GW (v.map fun blk => (listDeg blk, F CW dV sdr blk)) :=
              map_F_allHomog CW dV sdr v
                (fun blk h => hall1 blk (List.mem_append_right _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
                (fun blk h => hne1 blk (List.mem_append_right _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
            rw [CW.alg.b_symm _ (listDeg b2) (F CW dV sdr b2) (listDeg b1) (F CW dV sdr b1) _
              hu hb2 hb1 hv, smul_smul, ← sgn_add]
            congr 1
            apply sgn_eq_of_mod_eq
            have : e1 + listDeg b2 * listDeg b1 = e1 + listDeg b1 * listDeg b2 := by ring
            rw [this]; exact hmod
          | swapInBlock e1 e2 u p q v hmod =>
            simp only [evalGe2, List.length_append, List.length_cons]
            by_cases hge2 : u.length + (v.length + 1) ≥ 2
            · simp only [hge2, ↓reduceIte, List.map_append, List.map_cons]
              have hblk_lt : (p ++ (dy, y) :: (dx, x) :: q).length <
                  (pre ++ (dy, y) :: (dx, x) :: post).length :=
                mem_partitions_blk_length_lt hp1 (by simp; omega)
                  (List.mem_append_right _ (List.mem_cons_self ..))
              have hblk_G : AllHomog GV (p ++ (dy, y) :: (dx, x) :: q) :=
                hall1 _ (List.mem_append_right _ (List.mem_cons_self ..))
              rcases (allHomog_append GV p _).1 hblk_G with ⟨hpG, _, _, hqG⟩
              have hF_eq := ih p dx x dy y q (by omega) hpG hx hy hqG
              have hdeg_eq : listDeg (p ++ (dy, y) :: (dx, x) :: q) =
                  listDeg (p ++ (dx, x) :: (dy, y) :: q) := by
                simp only [listDeg_append, listDeg]; ring
              rw [hdeg_eq, hF_eq]
              have hu : AllHomog GW (u.map fun blk => (listDeg blk, F CW dV sdr blk)) :=
                map_F_allHomog CW dV sdr u
                  (fun blk h => hall1 blk (List.mem_append_left _ h))
                  (fun blk h => hne1 blk (List.mem_append_left _ h))
              have hv : AllHomog GW (v.map fun blk => (listDeg blk, F CW dV sdr blk)) :=
                map_F_allHomog CW dV sdr v
                  (fun blk h => hall1 blk (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
                  (fun blk h => hne1 blk (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
              have hFb : GW.isHomog (listDeg (p ++ (dx, x) :: (dy, y) :: q))
                  (F CW dV sdr (p ++ (dx, x) :: (dy, y) :: q)) :=
                F_homog CW dV sdr _
                  ((allHomog_append GV p _).2 ⟨hpG, hx, hy, hqG⟩)
                  (by simp)
              rw [CW.alg.b_smul _ _ (sgn K (dx * dy)) _ _ hu hFb hv, smul_smul, ← sgn_add]
              congr 1
              exact sgn_eq_of_mod_eq hmod
            · simp [hge2]
        · exact ihf (fun p hp => hA p (List.mem_cons_of_mem _ hp))
            (fun q hq => hB q (List.mem_cons_of_mem _ hq))
    rw [hsum_eq _ _ hLf hmem_L1' hmem_L2, List.map_map]
    congr 1
    apply List.map_congr_left
    intro ⟨e, bs⟩ _
    simp only [Function.comp_apply, evalGe2]
    split_ifs
    · rw [sgn_add, mul_comm, smul_smul]
    · rw [smul_zero]

lemma F_symm (pre : List (Int × V)) (dx : Int) (x : V) (dy : Int) (y : V)
    (post : List (Int × V))
    (hpre : AllHomog GV pre) (hx : GV.isHomog dx x) (hy : GV.isHomog dy y)
    (hpost : AllHomog GV post) :
    F CW dV sdr (pre ++ (dy, y) :: (dx, x) :: post) =
      sgn K (dx * dy) • F CW dV sdr (pre ++ (dx, x) :: (dy, y) :: post) :=
  F_symm_aux CW dV sdr _ pre dx x dy y post le_rfl hpre hx hy hpost

lemma S_symm (pre : List (Int × V)) (dx : Int) (x : V) (dy : Int) (y : V)
    (post : List (Int × V))
    (hpre : AllHomog GV pre) (hx : GV.isHomog dx x) (hy : GV.isHomog dy y)
    (hpost : AllHomog GV post) :
    S CW dV sdr (pre ++ (dy, y) :: (dx, x) :: post) =
      sgn K (dx * dy) • S CW dV sdr (pre ++ (dx, x) :: (dy, y) :: post) := by
  -- Same proof as inside F_symm_aux, now using F_symm directly!
  have hG1 : AllHomog GV (pre ++ (dy, y) :: (dx, x) :: post) :=
    (allHomog_append GV pre _).2 ⟨hpre, hy, hx, hpost⟩
  have hG2 : AllHomog GV (pre ++ (dx, x) :: (dy, y) :: post) :=
    (allHomog_append GV pre _).2 ⟨hpre, hx, hy, hpost⟩
  rcases partitions_swap_rel pre dx x dy y post with ⟨L1', hLp, hLf⟩
  let evalGe2 : Int × List (List (Int × V)) → W := fun (e, bs) =>
    if bs.length ≥ 2 then
      sgn K e • CW.alg.b (bs.map fun blk => (listDeg blk, F CW dV sdr blk))
    else 0
  have hS_eq : ∀ xs : List (Int × V),
      S CW dV sdr xs = listSum ((partitions xs).map evalGe2) := by
    intro xs; unfold S partitionsGe2 evalGe2
    rw [← listSum_map_ite_zero]
    congr 1; apply List.map_congr_left; intro ⟨e, bs⟩ _; simp
  rw [hS_eq, hS_eq, listSum_perm (hLp.map evalGe2), ← listSum_map_smul]
  have hmem_L1' : ∀ p ∈ L1', p ∈ partitions (pre ++ (dy, y) :: (dx, x) :: post) :=
    fun p hp => hLp.mem_iff.2 hp
  have hmem_L2 : ∀ q ∈ (partitions (pre ++ (dx, x) :: (dy, y) :: post)).map
      (fun (e, bs) => (e + dx * dy, bs)),
      ∃ e0, (e0, q.2) ∈ partitions (pre ++ (dx, x) :: (dy, y) :: post) := by
    intro q hq; simp only [List.mem_map] at hq
    rcases hq with ⟨⟨e0, bs0⟩, hm0, rfl⟩; exact ⟨e0, hm0⟩
  have hsum_eq : ∀ (A B : List (Int × List (List (Int × V)))),
      List.Forall₂ (PartRel dx dy x y) A B →
      (∀ p ∈ A, p ∈ partitions (pre ++ (dy, y) :: (dx, x) :: post)) →
      (∀ q ∈ B, ∃ e0, (e0, q.2) ∈ partitions (pre ++ (dx, x) :: (dy, y) :: post)) →
      listSum (A.map evalGe2) = listSum (B.map evalGe2) := by
    intro A B hf hA hB
    induction hf with
    | nil => rfl
    | cons hr _ ihf =>
      simp only [List.map_cons, listSum]
      congr 1
      · have hp1 := hA _ (List.mem_cons_self ..)
        rcases hB _ (List.mem_cons_self ..) with ⟨e0, hp2⟩
        rcases partitions_props hp1 with ⟨hne1, _, _⟩
        have hall1 := partitions_allHomog hG1 hp1
        cases hr with
        | eq e1 e2 bs hmod =>
          simp only [evalGe2]
          split_ifs
          · rw [sgn_eq_of_mod_eq hmod]
          · rfl
        | swapBlocks e1 e2 u b1 b2 v hmod =>
          simp only [evalGe2, List.length_append, List.length_cons]
          have hge2 : u.length + (v.length + 1 + 1) ≥ 2 := by omega
          simp only [hge2, ↓reduceIte, List.map_append, List.map_cons]
          have hu := map_F_allHomog CW dV sdr u
            (fun blk h => hall1 blk (List.mem_append_left _ h))
            (fun blk h => hne1 blk (List.mem_append_left _ h))
          have hb1 := F_homog CW dV sdr b1
            (hall1 b1 (List.mem_append_right _ (List.mem_cons_self ..)))
            (hne1 b1 (List.mem_append_right _ (List.mem_cons_self ..)))
          have hb2 := F_homog CW dV sdr b2
            (hall1 b2 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
            (hne1 b2 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
          have hv := map_F_allHomog CW dV sdr v
            (fun blk h => hall1 blk (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
            (fun blk h => hne1 blk (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
          rw [CW.alg.b_symm _ (listDeg b2) (F CW dV sdr b2) (listDeg b1) (F CW dV sdr b1) _
            hu hb2 hb1 hv, smul_smul, ← sgn_add]
          congr 1; apply sgn_eq_of_mod_eq
          have : e1 + listDeg b2 * listDeg b1 = e1 + listDeg b1 * listDeg b2 := by ring
          rw [this]; exact hmod
        | swapInBlock e1 e2 u p q v hmod =>
          simp only [evalGe2, List.length_append, List.length_cons]
          by_cases hge2 : u.length + (v.length + 1) ≥ 2
          · simp only [hge2, ↓reduceIte, List.map_append, List.map_cons]
            have hblk_G := hall1 _ (List.mem_append_right _ (List.mem_cons_self ..))
            rcases (allHomog_append GV p _).1 hblk_G with ⟨hpG, _, _, hqG⟩
            have hF_eq := F_symm CW dV sdr p dx x dy y q hpG hx hy hqG
            have hdeg_eq : listDeg (p ++ (dy, y) :: (dx, x) :: q) =
                listDeg (p ++ (dx, x) :: (dy, y) :: q) := by
              simp only [listDeg_append, listDeg]; ring
            rw [hdeg_eq, hF_eq]
            have hu := map_F_allHomog CW dV sdr u
              (fun blk h => hall1 blk (List.mem_append_left _ h))
              (fun blk h => hne1 blk (List.mem_append_left _ h))
            have hv := map_F_allHomog CW dV sdr v
              (fun blk h => hall1 blk (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
              (fun blk h => hne1 blk (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
            have hFb := F_homog CW dV sdr (p ++ (dx, x) :: (dy, y) :: q)
              ((allHomog_append GV p _).2 ⟨hpG, hx, hy, hqG⟩) (by simp)
            rw [CW.alg.b_smul _ _ (sgn K (dx * dy)) _ _ hu hFb hv, smul_smul, ← sgn_add]
            congr 1; exact sgn_eq_of_mod_eq hmod
          · simp [hge2]
      · exact ihf (fun p hp => hA p (List.mem_cons_of_mem _ hp))
          (fun q hq => hB q (List.mem_cons_of_mem _ hq))
  rw [hsum_eq _ _ hLf hmem_L1' hmem_L2, List.map_map]
  congr 1; apply List.map_congr_left; intro ⟨e, bs⟩ _
  simp only [Function.comp_apply, evalGe2]
  split_ifs
  · rw [sgn_add, mul_comm, smul_smul]
  · rw [smul_zero]

lemma bV_symm (pre : List (Int × V)) (dx : Int) (x : V) (dy : Int) (y : V)
    (post : List (Int × V))
    (hpre : AllHomog GV pre) (hx : GV.isHomog dx x) (hy : GV.isHomog dy y)
    (hpost : AllHomog GV post) :
    bV CW dV sdr (pre ++ (dy, y) :: (dx, x) :: post) =
      sgn K (dx * dy) • bV CW dV sdr (pre ++ (dx, x) :: (dy, y) :: post) := by
  have h1 : (pre ++ (dy, y) :: (dx, x) :: post).length ≥ 2 := by simp; omega
  have h2 : (pre ++ (dx, x) :: (dy, y) :: post).length ≥ 2 := by simp; omega
  rw [bV_ge2 CW dV sdr _ h1, bV_ge2 CW dV sdr _ h2,
    S_symm CW dV sdr pre dx x dy y post hpre hx hy hpost, sdr.p_smul]

lemma S_move_to_front (pre : List (Int × V)) (d : Int) (x : V) (post : List (Int × V))
    (hpre : AllHomog GV pre) (hx : GV.isHomog d x) (hpost : AllHomog GV post) :
    S CW dV sdr (pre ++ (d, x) :: post) =
      sgn K (d * listDeg pre) • S CW dV sdr ((d, x) :: (pre ++ post)) := by
  have haux : ∀ (p mid : List (Int × V)),
      AllHomog GV p → AllHomog GV mid →
      S CW dV sdr (p ++ mid ++ (d, x) :: post) =
        sgn K (d * listDeg mid) • S CW dV sdr (p ++ (d, x) :: (mid ++ post)) := by
    intro p mid
    induction mid generalizing p with
    | nil => intro _ _; simp [listDeg, sgn_zero]
    | cons hd tl ih =>
      intro hp hmid
      rcases hd with ⟨dm, m⟩
      rcases hmid with ⟨hm, htl⟩
      have hp' : AllHomog GV (p ++ [(dm, m)]) :=
        (allHomog_append GV p [(dm, m)]).2 ⟨hp, hm, trivial⟩
      have h1 := ih (p ++ [(dm, m)]) hp' htl
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 ⊢
      rw [h1]
      have htl_post : AllHomog GV (tl ++ post) := (allHomog_append GV tl post).2 ⟨htl, hpost⟩
      rw [S_symm CW dV sdr p d x dm m (tl ++ post) hp hx hm htl_post, smul_smul, ← sgn_add]
      congr 1; apply sgn_eq_of_mod_eq
      simp only [listDeg]
      have : d * listDeg tl + d * dm = d * (dm + listDeg tl) := by ring
      rw [this]
  simpa using haux [] pre trivial hpre

lemma F_move_to_front (pre : List (Int × V)) (d : Int) (x : V) (post : List (Int × V))
    (hpre : AllHomog GV pre) (hx : GV.isHomog d x) (hpost : AllHomog GV post) :
    F CW dV sdr (pre ++ (d, x) :: post) =
      sgn K (d * listDeg pre) • F CW dV sdr ((d, x) :: (pre ++ post)) := by
  cases pre with
  | nil => simp [listDeg, sgn_zero]
  | cons hd tl =>
    have h1 : ((hd :: tl) ++ (d, x) :: post).length ≥ 2 := by simp; omega
    have h2 : ((d, x) :: ((hd :: tl) ++ post)).length ≥ 2 := by simp
    rw [F_ge2 CW dV sdr _ h1, F_ge2 CW dV sdr _ h2,
      S_move_to_front CW dV sdr (hd :: tl) d x post hpre hx hpost, sdr.h_smul, smul_neg]

lemma F_add_aux : ∀ n (pre : List (Int × V)) (d : Int) (x y : V) (post : List (Int × V)),
    (pre ++ (d, x + y) :: post).length ≤ n →
    AllHomog GV pre → GV.isHomog d x → GV.isHomog d y → AllHomog GV post →
    F CW dV sdr (pre ++ (d, x + y) :: post) =
      F CW dV sdr (pre ++ (d, x) :: post) + F CW dV sdr (pre ++ (d, y) :: post) := by
  intro n
  induction n with
  | zero => intro pre d x y post hlen; simp at hlen
  | succ n ih =>
    intro pre d x y post hlen hpre hx hy hpost
    have hxy := GV.homog_add d x y hx hy
    rw [F_move_to_front CW dV sdr pre d (x + y) post hpre hxy hpost,
      F_move_to_front CW dV sdr pre d x post hpre hx hpost,
      F_move_to_front CW dV sdr pre d y post hpre hy hpost, ← smul_add]
    congr 1
    have hrest : AllHomog GV (pre ++ post) := (allHomog_append GV pre post).2 ⟨hpre, hpost⟩
    have hlen_rest : (pre ++ post).length + 1 ≤ n + 1 := by
      simp only [List.length_append] at hlen ⊢; simp at hlen; omega
    generalize pre ++ post = rest at hrest hlen_rest ⊢
    cases rest with
    | nil =>
      simp only [F_singleton, sdr.i_add]
    | cons r0 rs =>
      have hne : r0 :: rs ≠ [] := List.cons_ne_nil _ _
      have h2 : ((d, x + y) :: r0 :: rs).length ≥ 2 := by simp
      have h2x : ((d, x) :: r0 :: rs).length ≥ 2 := by simp
      have h2y : ((d, y) :: r0 :: rs).length ≥ 2 := by simp
      rw [F_ge2 CW dV sdr _ h2, F_ge2 CW dV sdr _ h2x, F_ge2 CW dV sdr _ h2y,
        ← neg_add, ← sdr.h_add]
      congr 2
      rw [S_cons_eq CW dV sdr d (x + y) (r0 :: rs) hxy hrest hne,
        S_cons_eq CW dV sdr d x (r0 :: rs) hx hrest hne,
        S_cons_eq CW dV sdr d y (r0 :: rs) hy hrest hne]
      have hA : listSum ((partitions (r0 :: rs)).map fun (e, bs) =>
            sgn K e • CW.alg.b ((d, sdr.i (x + y)) :: bs.map fun blk => (listDeg blk, F CW dV sdr blk))) =
          listSum ((partitions (r0 :: rs)).map fun (e, bs) =>
            sgn K e • CW.alg.b ((d, sdr.i x) :: bs.map fun blk => (listDeg blk, F CW dV sdr blk))) +
          listSum ((partitions (r0 :: rs)).map fun (e, bs) =>
            sgn K e • CW.alg.b ((d, sdr.i y) :: bs.map fun blk => (listDeg blk, F CW dV sdr blk))) := by
        rw [← listSum_map_add]
        congr 1; apply List.map_congr_left
        intro ⟨e, bs⟩ hm
        rcases partitions_props hm with ⟨hbne, _, _⟩
        have hall := partitions_allHomog hrest hm
        have hbs_G := map_F_allHomog CW dV sdr bs hall hbne
        dsimp only
        rw [sdr.i_add, bW_add_head CW d (sdr.i x) (sdr.i y) _
          (sdr.i_homog d x hx) (sdr.i_homog d y hy) hbs_G, smul_add]
      have hB : listSum ((splitsProper (r0 :: rs)).map fun (e0, l, r) =>
            listSum ((partitions r).map fun (e2, r') =>
              sgn K (e0 + e2) • CW.alg.b ((d + listDeg l, F CW dV sdr ((d, x + y) :: l)) ::
                r'.map fun blk => (listDeg blk, F CW dV sdr blk)))) =
          listSum ((splitsProper (r0 :: rs)).map fun (e0, l, r) =>
            listSum ((partitions r).map fun (e2, r') =>
              sgn K (e0 + e2) • CW.alg.b ((d + listDeg l, F CW dV sdr ((d, x) :: l)) ::
                r'.map fun blk => (listDeg blk, F CW dV sdr blk)))) +
          listSum ((splitsProper (r0 :: rs)).map fun (e0, l, r) =>
            listSum ((partitions r).map fun (e2, r') =>
              sgn K (e0 + e2) • CW.alg.b ((d + listDeg l, F CW dV sdr ((d, y) :: l)) ::
                List.map (fun blk => (listDeg blk, F CW dV sdr blk)) r'))) := by
        rw [← listSum_map_add]
        congr 1; apply List.map_congr_left
        intro ⟨e0, l, r⟩ hm
        simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
        rcases splits_allHomog hrest hm.1 with ⟨hlG, hrG⟩
        have hr_ne : r ≠ [] := by cases r with | nil => simp at hm | cons _ _ => exact List.cons_ne_nil _ _
        have hlen_l : ((d, x + y) :: l).length ≤ n := by
          have hs := splits_length hm.1
          have hrpos := list_len_pos hr_ne
          simp only [List.length_cons] at hlen_rest hs ⊢; omega
        have hF_add_l := ih [] d x y l hlen_l trivial hx hy hlG
        simp only [List.nil_append] at hF_add_l
        dsimp only
        rw [← listSum_map_add]
        congr 1; apply List.map_congr_left
        intro ⟨e2, r'⟩ hmr
        rcases partitions_props hmr with ⟨hrne, _, _⟩
        have hallr := partitions_allHomog hrG hmr
        have hr'_G := map_F_allHomog CW dV sdr r' hallr hrne
        have hFx : GW.isHomog (d + listDeg l) (F CW dV sdr ((d, x) :: l)) := by
          simpa [listDeg] using F_homog CW dV sdr ((d, x) :: l) ⟨hx, hlG⟩ (List.cons_ne_nil _ _)
        have hFy : GW.isHomog (d + listDeg l) (F CW dV sdr ((d, y) :: l)) := by
          simpa [listDeg] using F_homog CW dV sdr ((d, y) :: l) ⟨hy, hlG⟩ (List.cons_ne_nil _ _)
        dsimp only
        rw [hF_add_l, bW_add_head CW (d + listDeg l) _ _ _ hFx hFy hr'_G, smul_add]
      rw [hA, hB]; abel

lemma F_add (pre : List (Int × V)) (d : Int) (x y : V) (post : List (Int × V))
    (hpre : AllHomog GV pre) (hx : GV.isHomog d x) (hy : GV.isHomog d y)
    (hpost : AllHomog GV post) :
    F CW dV sdr (pre ++ (d, x + y) :: post) =
      F CW dV sdr (pre ++ (d, x) :: post) + F CW dV sdr (pre ++ (d, y) :: post) :=
  F_add_aux CW dV sdr _ pre d x y post le_rfl hpre hx hy hpost

lemma F_smul_aux : ∀ n (pre : List (Int × V)) (d : Int) (c : K) (x : V) (post : List (Int × V)),
    (pre ++ (d, c • x) :: post).length ≤ n →
    AllHomog GV pre → GV.isHomog d x → AllHomog GV post →
    F CW dV sdr (pre ++ (d, c • x) :: post) = c • F CW dV sdr (pre ++ (d, x) :: post) := by
  intro n
  induction n with
  | zero => intro pre d c x post hlen; simp at hlen
  | succ n ih =>
    intro pre d c x post hlen hpre hx hpost
    have hcx := GV.homog_smul d c x hx
    rw [F_move_to_front CW dV sdr pre d (c • x) post hpre hcx hpost,
      F_move_to_front CW dV sdr pre d x post hpre hx hpost, smul_comm c]
    congr 1
    have hrest : AllHomog GV (pre ++ post) := (allHomog_append GV pre post).2 ⟨hpre, hpost⟩
    have hlen_rest : (pre ++ post).length + 1 ≤ n + 1 := by
      simp only [List.length_append] at hlen ⊢; simp at hlen; omega
    generalize pre ++ post = rest at hrest hlen_rest ⊢
    cases rest with
    | nil =>
      simp only [F_singleton, sdr.i_smul]
    | cons r0 rs =>
      have hne : r0 :: rs ≠ [] := List.cons_ne_nil _ _
      have h2 : ((d, c • x) :: r0 :: rs).length ≥ 2 := by simp
      have h2x : ((d, x) :: r0 :: rs).length ≥ 2 := by simp
      rw [F_ge2 CW dV sdr _ h2, F_ge2 CW dV sdr _ h2x, smul_neg, ← sdr.h_smul]
      congr 2
      rw [S_cons_eq CW dV sdr d (c • x) (r0 :: rs) hcx hrest hne,
        S_cons_eq CW dV sdr d x (r0 :: rs) hx hrest hne, smul_add]
      congr 1
      · rw [← listSum_map_smul]
        congr 1; apply List.map_congr_left
        intro ⟨e, bs⟩ hm
        rcases partitions_props hm with ⟨hbne, _, _⟩
        have hall := partitions_allHomog hrest hm
        have hbs_G := map_F_allHomog CW dV sdr bs hall hbne
        dsimp only
        rw [sdr.i_smul, bW_smul_head CW d c (sdr.i x) _ (sdr.i_homog d x hx) hbs_G,
          smul_comm]
      · rw [← listSum_map_smul]
        congr 1; apply List.map_congr_left
        intro ⟨e0, l, r⟩ hm
        simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
        rcases splits_allHomog hrest hm.1 with ⟨hlG, hrG⟩
        have hr_ne : r ≠ [] := by cases r with | nil => simp at hm | cons _ _ => exact List.cons_ne_nil _ _
        have hlen_l : ((d, c • x) :: l).length ≤ n := by
          have hs := splits_length hm.1
          have hrpos := list_len_pos hr_ne
          simp only [List.length_cons] at hlen_rest hs ⊢; omega
        have hF_smul_l := ih [] d c x l hlen_l trivial hx hlG
        simp only [List.nil_append] at hF_smul_l
        dsimp only
        rw [← listSum_map_smul]
        congr 1; apply List.map_congr_left
        intro ⟨e2, r'⟩ hmr
        rcases partitions_props hmr with ⟨hrne, _, _⟩
        have hallr := partitions_allHomog hrG hmr
        have hr'_G := map_F_allHomog CW dV sdr r' hallr hrne
        have hFx : GW.isHomog (d + listDeg l) (F CW dV sdr ((d, x) :: l)) := by
          simpa [listDeg] using F_homog CW dV sdr ((d, x) :: l) ⟨hx, hlG⟩ (List.cons_ne_nil _ _)
        dsimp only
        rw [hF_smul_l, bW_smul_head CW (d + listDeg l) c _ _ hFx hr'_G, smul_comm]

lemma F_smul (pre : List (Int × V)) (d : Int) (c : K) (x : V) (post : List (Int × V))
    (hpre : AllHomog GV pre) (hx : GV.isHomog d x) (hpost : AllHomog GV post) :
    F CW dV sdr (pre ++ (d, c • x) :: post) = c • F CW dV sdr (pre ++ (d, x) :: post) :=
  F_smul_aux CW dV sdr _ pre d c x post le_rfl hpre hx hpost

lemma S_add (pre : List (Int × V)) (d : Int) (x y : V) (post : List (Int × V))
    (hpre : AllHomog GV pre) (hx : GV.isHomog d x) (hy : GV.isHomog d y)
    (hpost : AllHomog GV post) :
    S CW dV sdr (pre ++ (d, x + y) :: post) =
      S CW dV sdr (pre ++ (d, x) :: post) + S CW dV sdr (pre ++ (d, y) :: post) := by
  have hxy := GV.homog_add d x y hx hy
  rw [S_move_to_front CW dV sdr pre d (x + y) post hpre hxy hpost,
    S_move_to_front CW dV sdr pre d x post hpre hx hpost,
    S_move_to_front CW dV sdr pre d y post hpre hy hpost, ← smul_add]
  congr 1
  have hrest : AllHomog GV (pre ++ post) := (allHomog_append GV pre post).2 ⟨hpre, hpost⟩
  generalize pre ++ post = rest at hrest ⊢
  cases rest with
  | nil => simp [S, partitionsGe2, partitions, insertIntoBlocks, listSum]
  | cons r0 rs =>
    have hne : r0 :: rs ≠ [] := List.cons_ne_nil _ _
    rw [S_cons_eq CW dV sdr d (x + y) (r0 :: rs) hxy hrest hne,
      S_cons_eq CW dV sdr d x (r0 :: rs) hx hrest hne,
      S_cons_eq CW dV sdr d y (r0 :: rs) hy hrest hne]
    have hA : listSum ((partitions (r0 :: rs)).map fun (e, bs) =>
          sgn K e • CW.alg.b ((d, sdr.i (x + y)) :: bs.map fun blk => (listDeg blk, F CW dV sdr blk))) =
        listSum ((partitions (r0 :: rs)).map fun (e, bs) =>
          sgn K e • CW.alg.b ((d, sdr.i x) :: bs.map fun blk => (listDeg blk, F CW dV sdr blk))) +
        listSum ((partitions (r0 :: rs)).map fun (e, bs) =>
          sgn K e • CW.alg.b ((d, sdr.i y) :: bs.map fun blk => (listDeg blk, F CW dV sdr blk))) := by
      rw [← listSum_map_add]
      congr 1; apply List.map_congr_left
      intro ⟨e, bs⟩ hm
      rcases partitions_props hm with ⟨hbne, _, _⟩
      have hbs_G := map_F_allHomog CW dV sdr bs (partitions_allHomog hrest hm) hbne
      dsimp only
      rw [sdr.i_add, bW_add_head CW d (sdr.i x) (sdr.i y) _
        (sdr.i_homog d x hx) (sdr.i_homog d y hy) hbs_G, smul_add]
    have hB : listSum ((splitsProper (r0 :: rs)).map fun (e0, l, r) =>
          listSum ((partitions r).map fun (e2, r') =>
            sgn K (e0 + e2) • CW.alg.b ((d + listDeg l, F CW dV sdr ((d, x + y) :: l)) ::
              r'.map fun blk => (listDeg blk, F CW dV sdr blk)))) =
        listSum ((splitsProper (r0 :: rs)).map fun (e0, l, r) =>
          listSum ((partitions r).map fun (e2, r') =>
            sgn K (e0 + e2) • CW.alg.b ((d + listDeg l, F CW dV sdr ((d, x) :: l)) ::
              r'.map fun blk => (listDeg blk, F CW dV sdr blk)))) +
        listSum ((splitsProper (r0 :: rs)).map fun (e0, l, r) =>
          listSum ((partitions r).map fun (e2, r') =>
            sgn K (e0 + e2) • CW.alg.b ((d + listDeg l, F CW dV sdr ((d, y) :: l)) ::
              List.map (fun blk => (listDeg blk, F CW dV sdr blk)) r'))) := by
      rw [← listSum_map_add]
      congr 1; apply List.map_congr_left
      intro ⟨e0, l, r⟩ hm
      simp only [splitsProper, List.mem_filter] at hm
      rcases splits_allHomog hrest hm.1 with ⟨hlG, hrG⟩
      have hF_add_l := F_add CW dV sdr [] d x y l trivial hx hy hlG
      simp only [List.nil_append] at hF_add_l
      dsimp only
      rw [← listSum_map_add]
      congr 1; apply List.map_congr_left
      intro ⟨e2, r'⟩ hmr
      rcases partitions_props hmr with ⟨hrne, _, _⟩
      have hr'_G := map_F_allHomog CW dV sdr r' (partitions_allHomog hrG hmr) hrne
      have hFx : GW.isHomog (d + listDeg l) (F CW dV sdr ((d, x) :: l)) := by
        simpa [listDeg] using F_homog CW dV sdr ((d, x) :: l) ⟨hx, hlG⟩ (List.cons_ne_nil _ _)
      have hFy : GW.isHomog (d + listDeg l) (F CW dV sdr ((d, y) :: l)) := by
        simpa [listDeg] using F_homog CW dV sdr ((d, y) :: l) ⟨hy, hlG⟩ (List.cons_ne_nil _ _)
      dsimp only
      rw [hF_add_l, bW_add_head CW (d + listDeg l) _ _ _ hFx hFy hr'_G, smul_add]
    rw [hA, hB]; abel

lemma S_smul (pre : List (Int × V)) (d : Int) (c : K) (x : V) (post : List (Int × V))
    (hpre : AllHomog GV pre) (hx : GV.isHomog d x) (hpost : AllHomog GV post) :
    S CW dV sdr (pre ++ (d, c • x) :: post) = c • S CW dV sdr (pre ++ (d, x) :: post) := by
  have hcx := GV.homog_smul d c x hx
  rw [S_move_to_front CW dV sdr pre d (c • x) post hpre hcx hpost,
    S_move_to_front CW dV sdr pre d x post hpre hx hpost, smul_comm c]
  congr 1
  have hrest : AllHomog GV (pre ++ post) := (allHomog_append GV pre post).2 ⟨hpre, hpost⟩
  generalize pre ++ post = rest at hrest ⊢
  cases rest with
  | nil => simp [S, partitionsGe2, partitions, insertIntoBlocks, listSum]
  | cons r0 rs =>
    have hne : r0 :: rs ≠ [] := List.cons_ne_nil _ _
    rw [S_cons_eq CW dV sdr d (c • x) (r0 :: rs) hcx hrest hne,
      S_cons_eq CW dV sdr d x (r0 :: rs) hx hrest hne, smul_add]
    congr 1
    · rw [← listSum_map_smul]
      congr 1; apply List.map_congr_left
      intro ⟨e, bs⟩ hm
      rcases partitions_props hm with ⟨hbne, _, _⟩
      have hbs_G := map_F_allHomog CW dV sdr bs (partitions_allHomog hrest hm) hbne
      dsimp only
      rw [sdr.i_smul, bW_smul_head CW d c (sdr.i x) _ (sdr.i_homog d x hx) hbs_G, smul_comm]
    · rw [← listSum_map_smul]
      congr 1; apply List.map_congr_left
      intro ⟨e0, l, r⟩ hm
      simp only [splitsProper, List.mem_filter] at hm
      rcases splits_allHomog hrest hm.1 with ⟨hlG, hrG⟩
      have hF_smul_l := F_smul CW dV sdr [] d c x l trivial hx hlG
      simp only [List.nil_append] at hF_smul_l
      dsimp only
      rw [← listSum_map_smul]
      congr 1; apply List.map_congr_left
      intro ⟨e2, r'⟩ hmr
      rcases partitions_props hmr with ⟨hrne, _, _⟩
      have hr'_G := map_F_allHomog CW dV sdr r' (partitions_allHomog hrG hmr) hrne
      have hFx : GW.isHomog (d + listDeg l) (F CW dV sdr ((d, x) :: l)) := by
        simpa [listDeg] using F_homog CW dV sdr ((d, x) :: l) ⟨hx, hlG⟩ (List.cons_ne_nil _ _)
      dsimp only
      rw [hF_smul_l, bW_smul_head CW (d + listDeg l) c _ _ hFx hr'_G, smul_comm]

lemma bV_add (pre : List (Int × V)) (d : Int) (x y : V) (post : List (Int × V))
    (hpre : AllHomog GV pre) (hx : GV.isHomog d x) (hy : GV.isHomog d y)
    (hpost : AllHomog GV post) :
    bV CW dV sdr (pre ++ (d, x + y) :: post) =
      bV CW dV sdr (pre ++ (d, x) :: post) + bV CW dV sdr (pre ++ (d, y) :: post) := by
  by_cases h2 : (pre ++ (d, x + y) :: post).length ≥ 2
  · have h2x : (pre ++ (d, x) :: post).length ≥ 2 := by simp at h2 ⊢; omega
    have h2y : (pre ++ (d, y) :: post).length ≥ 2 := by simp at h2 ⊢; omega
    rw [bV_ge2 CW dV sdr _ h2, bV_ge2 CW dV sdr _ h2x, bV_ge2 CW dV sdr _ h2y,
      S_add CW dV sdr pre d x y post hpre hx hy hpost, sdr.p_add]
  · cases pre with
    | nil =>
      cases post with
      | nil => simp [bV_singleton, dV.d_add]
      | cons _ _ => simp at h2
    | cons _ _ => simp at h2

lemma bV_smul (pre : List (Int × V)) (d : Int) (c : K) (x : V) (post : List (Int × V))
    (hpre : AllHomog GV pre) (hx : GV.isHomog d x) (hpost : AllHomog GV post) :
    bV CW dV sdr (pre ++ (d, c • x) :: post) = c • bV CW dV sdr (pre ++ (d, x) :: post) := by
  by_cases h2 : (pre ++ (d, c • x) :: post).length ≥ 2
  · have h2x : (pre ++ (d, x) :: post).length ≥ 2 := by simp at h2 ⊢; omega
    rw [bV_ge2 CW dV sdr _ h2, bV_ge2 CW dV sdr _ h2x,
      S_smul CW dV sdr pre d c x post hpre hx hpost, sdr.p_smul]
  · cases pre with
    | nil =>
      cases post with
      | nil => simp [bV_singleton, dV.d_smul]
      | cons _ _ => simp at h2
    | cons _ _ => simp at h2

lemma listSum_splits_filter_l_eq {α M : Type} [AddCommGroup M]
    (xs : List (Int × α))
    (f : Int × List (Int × α) × List (Int × α) × List (Int × α) → M) :
    listSum ((splits xs).map fun ((e0 : Int), (l : List (Int × α)), (r : List (Int × α))) =>
      listSum ((((splits l).map fun ((e1 : Int), (l1 : List (Int × α)), (l2 : List (Int × α))) =>
        (e0 + e1, l1, l2, r)).filter
        fun ((_ : Int), (l1 : List (Int × α)), (_ : List (Int × α)), (r' : List (Int × α))) => !l1.isEmpty && !r'.isEmpty).map f)) =
    listSum ((splitsProper xs).map fun ((e0 : Int), (l : List (Int × α)), (r : List (Int × α))) =>
      listSum ((((splits l).map fun ((e1 : Int), (l1 : List (Int × α)), (l2 : List (Int × α))) =>
        (e0 + e1, l1, l2, r)).filter
        fun ((_ : Int), (l1 : List (Int × α)), (_ : List (Int × α)), (r' : List (Int × α))) => !l1.isEmpty && !r'.isEmpty).map f)) := by
  unfold splitsProper
  rw [← listSum_map_ite_zero]
  congr 1; apply List.map_congr_left
  intro ⟨e0, l, r⟩ _
  dsimp only
  cases l with
  | nil => simp [splits, listSum]
  | cons hd tl =>
    cases r with
    | nil =>
      have hf : (((splits (hd :: tl)).map fun (e1, l1, l2) =>
            (e0 + e1, l1, l2, ([] : List (Int × α)))).filter
          fun (_, l1, _, r') => !l1.isEmpty && !r'.isEmpty) = [] := by
        rw [List.filter_eq_nil_iff]
        intro ⟨_, _, _, _⟩ hm
        simp only [List.mem_map] at hm
        rcases hm with ⟨⟨_, _, _⟩, _, hEq⟩
        injection hEq with _ h2'; injection h2' with _ h3'; injection h3' with _ hr'
        subst hr'; simp
      rw [hf]; simp [listSum]
    | cons _ _ => simp

lemma listSum_splits_filter_r_eq {α M : Type} [AddCommGroup M]
    (xs : List (Int × α))
    (f : Int × List (Int × α) × List (Int × α) × List (Int × α) → M) :
    listSum ((splits xs).map fun ((e1 : Int), (l1 : List (Int × α)), (r1 : List (Int × α))) =>
      listSum ((((splits r1).map fun ((e2 : Int), (l2 : List (Int × α)), (r : List (Int × α))) =>
        (e1 + e2, l1, l2, r)).filter
        fun ((_ : Int), (l1' : List (Int × α)), (_ : List (Int × α)), (r' : List (Int × α))) => !l1'.isEmpty && !r'.isEmpty).map f)) =
    listSum ((splitsProper xs).map fun ((e1 : Int), (l1 : List (Int × α)), (r1 : List (Int × α))) =>
      listSum ((((splits r1).map fun ((e2 : Int), (l2 : List (Int × α)), (r : List (Int × α))) =>
        (e1 + e2, l1, l2, r)).filter
        fun ((_ : Int), (l1' : List (Int × α)), (_ : List (Int × α)), (r' : List (Int × α))) => !l1'.isEmpty && !r'.isEmpty).map f)) := by
  unfold splitsProper
  rw [← listSum_map_ite_zero]
  congr 1; apply List.map_congr_left
  intro ⟨e1, l1, r1⟩ _
  dsimp only
  cases l1 with
  | nil =>
    have hf : (((splits r1).map fun (e2, l2, r) =>
          (e1 + e2, ([] : List (Int × α)), l2, r)).filter
        fun (_, l1', _, r') => !l1'.isEmpty && !r'.isEmpty) = [] := by
      rw [List.filter_eq_nil_iff]
      intro ⟨_, _, _, _⟩ hm
      simp only [List.mem_map] at hm
      rcases hm with ⟨⟨_, _, _⟩, _, hEq⟩
      injection hEq with _ h2'; injection h2' with hl1' _
      subst hl1'; simp
    rw [hf]; simp [listSum]
  | cons _ _ =>
    cases r1 with
    | nil => simp [splits, listSum]
    | cons _ _ => simp

/-- Simultaneous proof of morph (M_L = M_R) and jacobi (J = 0) by strong induction on length. -/
lemma morph_and_jacobi_aux : ∀ n (xs : List (Int × V)), xs.length ≤ n →
    AllHomog GV xs → xs ≠ [] →
    (listSum ((partitions xs).map fun (e, bs) =>
      sgn K e • CW.alg.b (bs.map fun blk => (listDeg blk, F CW dV sdr blk))) =
     listSum ((splits xs).map fun (e, l, r) =>
      if l.isEmpty then (0 : W)
      else sgn K e • F CW dV sdr ((listDeg l + 1, bV CW dV sdr l) :: r))) ∧
    (listSum ((splits xs).map fun (e, l, r) =>
      if l.isEmpty then (0 : V)
      else sgn K e • bV CW dV sdr ((listDeg l + 1, bV CW dV sdr l) :: r)) = 0) := by
  intro n
  induction n with
  | zero =>
    intro xs hlen _ hne
    cases xs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro xs hlen hG hne
    by_cases h2 : xs.length ≥ 2
    · -- Core identity: E(xs) = b_1(S(xs)) + sum_{(e, l, r) ∈ splitsProper xs} sgn e • S((|l|+1, bV l) :: r) = 0
      have hE_zero :
          CW.alg.b [(listDeg xs + 1, S CW dV sdr xs)] +
          listSum ((splitsProper xs).map fun (e, l, r) =>
            sgn K e • S CW dV sdr ((listDeg l + 1, bV CW dV sdr l) :: r)) = (0 : W) := by
        -- Apply CW.alg.jacobi to each (e, bs) ∈ partitionsGe2 xs
        have hjac_sum :
            listSum ((partitionsGe2 xs).map fun (e, bs) =>
              sgn K e • listSum ((splits (bs.map fun blk => (listDeg blk, F CW dV sdr blk))).map
                fun (e', l', r') =>
                  if l'.isEmpty then (0 : W)
                  else sgn K e' • CW.alg.b ((listDeg l' + 1, CW.alg.b l') :: r'))) = (0 : W) := by
          have h0 : ((partitionsGe2 xs).map fun (e, bs) =>
              sgn K e • listSum ((splits (bs.map fun blk => (listDeg blk, F CW dV sdr blk))).map
                fun (e', l', r') =>
                  if l'.isEmpty then (0 : W)
                  else sgn K e' • CW.alg.b ((listDeg l' + 1, CW.alg.b l') :: r'))) =
              ((partitionsGe2 xs).map fun _ => (0 : W)) := by
            apply List.map_congr_left
            intro ⟨e, bs⟩ hm
            simp only [partitionsGe2, List.mem_filter, decide_eq_true_eq] at hm
            rcases partitions_props hm.1 with ⟨hbne, _, _⟩
            have hbs_G := map_F_allHomog CW dV sdr bs (partitions_allHomog hG hm.1) hbne
            have hbs_ne : (bs.map fun blk => (listDeg blk, F CW dV sdr blk)) ≠ [] := by
              cases bs with | nil => simp at hm | cons _ _ => exact List.cons_ne_nil _ _
            dsimp only
            rw [CW.alg.jacobi _ hbs_G hbs_ne, smul_zero]
          rw [h0, listSum_map_zero]
        -- Decompose each splits (bs.map ...) into (0, full, []), (0, [], full), and splitsProper!
        have hjac_decomp :
            CW.alg.b [(listDeg xs + 1, S CW dV sdr xs)] +
            listSum ((partitionsGe2 xs).flatMap fun (e, bs) =>
              (splitsProper (tagBlocks bs)).map fun (e', l', r') =>
                sgn K (e + e') • CW.alg.b
                  ((listDeg (l'.map Prod.snd |> tagBlocks) + 1,
                    CW.alg.b ((l'.map Prod.snd).map fun blk => (listDeg blk, F CW dV sdr blk))) ::
                   (r'.map Prod.snd).map fun blk => (listDeg blk, F CW dV sdr blk))) = 0 := by
          rw [← hjac_sum]
          -- First rewrite b_1(S(xs)) as a listSum over partitionsGe2 xs
          have hb1S : CW.alg.b [(listDeg xs + 1, S CW dV sdr xs)] =
              listSum ((partitionsGe2 xs).map fun (e, bs) =>
                sgn K e • CW.alg.b [(listDeg xs + 1,
                  CW.alg.b (bs.map fun blk => (listDeg blk, F CW dV sdr blk)))]) := by
            unfold S
            have hall_hom : ∀ w ∈ ((partitionsGe2 xs).map fun (e, bs) =>
                sgn K e • CW.alg.b (bs.map fun blk => (listDeg blk, F CW dV sdr blk))),
                GW.isHomog (listDeg xs + 1) w := by
              intro w hw; simp only [List.mem_map] at hw
              rcases hw with ⟨⟨e, bs⟩, hm, rfl⟩
              simp only [partitionsGe2, List.mem_filter, decide_eq_true_eq] at hm
              rcases partitions_props hm.1 with ⟨hbne, _, hbdeg⟩
              have hbs_G := map_F_allHomog CW dV sdr bs (partitions_allHomog hG hm.1) hbne
              have hbs_ne : (bs.map fun blk => (listDeg blk, F CW dV sdr blk)) ≠ [] := by
                cases bs with | nil => simp at hm | cons _ _ => exact List.cons_ne_nil _ _
              have hdeg : listDeg (bs.map fun blk => (listDeg blk, F CW dV sdr blk)) = listDeg xs := by
                rw [listDeg_map_F, hbdeg]
              apply GW.homog_smul; rw [← hdeg]; exact CW.alg.b_homog _ hbs_G hbs_ne
            rw [bW_listSum_head CW (listDeg xs + 1) _ [] hall_hom trivial, List.map_map]
            congr 1; apply List.map_congr_left
            intro ⟨e, bs⟩ hm
            simp only [partitionsGe2, List.mem_filter, decide_eq_true_eq] at hm
            rcases partitions_props hm.1 with ⟨hbne, _, hbdeg⟩
            have hbs_G := map_F_allHomog CW dV sdr bs (partitions_allHomog hG hm.1) hbne
            have hbs_ne : (bs.map fun blk => (listDeg blk, F CW dV sdr blk)) ≠ [] := by
              cases bs with | nil => simp at hm | cons _ _ => exact List.cons_ne_nil _ _
            have hdeg : listDeg (bs.map fun blk => (listDeg blk, F CW dV sdr blk)) = listDeg xs := by
              rw [listDeg_map_F, hbdeg]
            have hbh : GW.isHomog (listDeg xs + 1)
                (CW.alg.b (bs.map fun blk => (listDeg blk, F CW dV sdr blk))) := by
              rw [← hdeg]; exact CW.alg.b_homog _ hbs_G hbs_ne
            simpa using CW.alg.b_smul [] (listDeg xs + 1) (sgn K e) _ [] trivial hbh trivial
          rw [hb1S, listSum_flatMap_id, ← listSum_map_add]
          congr 1; apply List.map_congr_left
          intro ⟨e, bs⟩ hm
          simp only [partitionsGe2, List.mem_filter, decide_eq_true_eq] at hm
          rcases partitions_props hm.1 with ⟨hbne, _, hbdeg⟩
          have hbs_ne : tagBlocks bs ≠ [] := by
            cases bs with | nil => simp at hm | cons _ _ => exact List.cons_ne_nil _ _
          have hmap_eq : (bs.map fun blk => (listDeg blk, F CW dV sdr blk)) =
              (tagBlocks bs).map fun (d, blk) => (d, F CW dV sdr blk) := by
            simp [tagBlocks, List.map_map]
          dsimp only
          rw [hmap_eq, splits_map_snd]
          have hsp := (splits_perm_decomp hbs_ne).map (fun (e', l', r') =>
            (e', l'.map fun ((d : Int), (blk : List (Int × V))) => (d, F CW dV sdr blk),
              r'.map fun ((d : Int), (blk : List (Int × V))) => (d, F CW dV sdr blk)))
          rw [listSum_perm (hsp.map _)]
          simp only [List.map_cons, List.map_nil, listSum, List.isEmpty_nil, ↓reduceIte,
            zero_add, sgn_zero, one_smul, smul_add]
          have hne_l : ((tagBlocks bs).map fun (d, blk) => (d, F CW dV sdr blk)).isEmpty = false := by
            cases h : tagBlocks bs with | nil => exact absurd h hbs_ne | cons _ _ => rfl
          simp only [hne_l, Bool.false_eq_true, ↓reduceIte, listDeg_map_snd, hbdeg]
          congr 1
          · rw [← listSum_map_smul, List.map_map]
            congr 1; apply List.map_congr_left
            intro ⟨e', l', r'⟩ hsp_m
            simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hsp_m
            have hl_ne : (l'.map fun (d, blk) => (d, F CW dV sdr blk)).isEmpty = false := by
              cases l' with | nil => simp at hsp_m | cons _ _ => rfl
            simp only [Function.comp_apply, hl_ne, Bool.false_eq_true, ↓reduceIte,
              listDeg_map_snd, smul_smul, ← sgn_add]
            have htag_sub : ∀ (cs : List (List (Int × V))) (e0 : Int)
                (l0 r0 : List (Int × List (Int × V))),
                (e0, l0, r0) ∈ splits (tagBlocks cs) →
                (∀ q ∈ l0, q.1 = listDeg q.2) ∧ (∀ q ∈ r0, q.1 = listDeg q.2) := by
              intro cs
              induction cs with
              | nil =>
                intro e0 l0 r0 h
                simp only [tagBlocks, List.map_nil, splits, List.mem_singleton, Prod.mk.injEq] at h
                rcases h with ⟨_, rfl, rfl⟩
                constructor <;> (intro _ h; cases h)
              | cons c cs ihcs =>
                intro e0 l0 r0 h
                simp only [tagBlocks, List.map_cons, splits, List.mem_append, List.mem_map] at h
                rcases h with ⟨⟨ea, la, ra⟩, ha, hEq⟩ | ⟨⟨ea, la, ra⟩, ha, hEq⟩
                · injection hEq with _ h2'; injection h2' with hl hr; subst hl; subst hr
                  rcases ihcs _ _ _ ha with ⟨hla, hra⟩
                  refine ⟨?_, hra⟩
                  intro q hq
                  simp only [List.mem_cons] at hq
                  rcases hq with rfl | hq
                  · rfl
                  · exact hla q hq
                · injection hEq with _ h2'; injection h2' with hl hr; subst hl; subst hr
                  rcases ihcs _ _ _ ha with ⟨hla, hra⟩
                  refine ⟨hla, ?_⟩
                  intro q hq
                  simp only [List.mem_cons] at hq
                  rcases hq with rfl | hq
                  · rfl
                  · exact hra q hq
            rcases htag_sub bs e' l' r' hsp_m.1 with ⟨hl_deg, hr_deg⟩
            have hconv : ∀ (us : List (Int × List (Int × V))), (∀ q ∈ us, q.1 = listDeg q.2) →
                (us.map fun (d, blk) => (d, F CW dV sdr blk)) =
                ((us.map Prod.snd).map fun blk => (listDeg blk, F CW dV sdr blk)) := by
              intro us hus
              induction us with
              | nil => rfl
              | cons q qs ihq =>
                simp only [List.map_cons, hus q (List.mem_cons_self ..),
                  ihq (fun q' hq' => hus q' (List.mem_cons_of_mem _ hq'))]
            have hdeg_l' : listDeg (tagBlocks (l'.map Prod.snd)) = listDeg l' := by
              rw [← listDeg_map_F CW dV sdr, ← hconv l' hl_deg, listDeg_map_snd]
            rw [hdeg_l', hconv l' hl_deg, hconv r' hr_deg]
        -- Now apply Key Bijection 1 (partitionsGe2_splitsProper_perm) to the second term of hjac_decomp!
        rw [← hjac_decomp]
        congr 1
        let g : Int × List (List (Int × V)) × List (List (Int × V)) → W :=
          fun (e, l', r') =>
            sgn K e • CW.alg.b
              ((listDeg (tagBlocks l') + 1,
                CW.alg.b (l'.map fun blk => (listDeg blk, F CW dV sdr blk))) ::
               r'.map fun blk => (listDeg blk, F CW dV sdr blk))
        have hLHS_g :
            listSum ((partitionsGe2 xs).flatMap fun (e, bs) =>
              (splitsProper (tagBlocks bs)).map fun (e', l', r') =>
                sgn K (e + e') • CW.alg.b
                  ((listDeg (l'.map Prod.snd |> tagBlocks) + 1,
                    CW.alg.b ((l'.map Prod.snd).map fun blk => (listDeg blk, F CW dV sdr blk))) ::
                   (r'.map Prod.snd).map fun blk => (listDeg blk, F CW dV sdr blk))) =
            listSum (((partitionsGe2 xs).flatMap fun (e, bs) =>
              (splitsProper (tagBlocks bs)).map fun (e', l', r') =>
                ((e + e') % 2, l'.map Prod.snd, r'.map Prod.snd)).map g) := by
          rw [List.map_flatMap]
          congr 1; apply List.flatMap_congr; intro ⟨e, bs⟩ _
          rw [List.map_map]; apply List.map_congr_left; intro ⟨e', l', r'⟩ _
          simp only [Function.comp_apply, g, sgn_mod_two]
        rw [hLHS_g, listSum_perm ((partitionsGe2_splitsProper_perm xs).map g)]
        -- Now simplify RHS using IH morph on l (since l.length < xs.length)!
        rw [listSum_flatMap]
        symm
        trans (listSum ((splitsProper xs).map fun (e0, l, r) =>
              listSum ((partitions r).map fun (e2, r') =>
                listSum ((splits l).map fun (e1, l1, l2) =>
                  if l1.isEmpty then (0 : W)
                  else sgn K (e0 + e1 + e2) • CW.alg.b
                    ((listDeg l + 1, F CW dV sdr ((listDeg l1 + 1, bV CW dV sdr l1) :: l2)) ::
                     List.map (fun blk => (listDeg blk, F CW dV sdr blk)) r')))))
        · congr 1; apply List.map_congr_left
          intro ⟨e0, l, r⟩ hm
          dsimp only
          simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
          rcases splits_allHomog hG hm.1 with ⟨hlG, hrG⟩
          have hl_ne : l ≠ [] := by cases l with | nil => simp at hm | cons _ _ => exact List.cons_ne_nil _ _
          have hr_ne : r ≠ [] := by cases r with | nil => simp at hm | cons _ _ => exact List.cons_ne_nil _ _
          have hl_lt : l.length ≤ n := by
            have hs := splits_length hm.1
            have hrp := list_len_pos hr_ne
            omega
          have hmorph_l := (ih l hl_lt hlG hl_ne).1
          -- Swap flatMap over partitions l and partitions r
          have hswap_fm : ∀ {β γ δ : Type} (as : List β) (bs : List γ) (h : β → γ → δ),
              (as.flatMap fun a => bs.map fun b => h a b).Perm
              (bs.flatMap fun b => as.map fun a => h a b) := by
            intro β γ δ as bs h
            induction as with
            | nil =>
              simp only [List.flatMap_nil]
              induction bs with | nil => rfl | cons b bs ihb => simp
            | cons a as iha =>
              simp only [List.flatMap_cons]
              refine (List.Perm.append_left _ iha).trans ?_
              clear iha
              induction bs with
              | nil => simp
              | cons b bs ihb =>
                simp only [List.map_cons, List.flatMap_cons, List.cons_append]
                apply List.Perm.cons
                refine List.Perm.trans ?_ (List.Perm.append_left _ ihb)
                rw [← List.append_assoc, ← List.append_assoc]
                exact List.Perm.append_right _ List.perm_append_comm
          rw [listSum_perm ((hswap_fm (partitions l) (partitions r) _).map g), listSum_flatMap]
          congr 1; apply List.map_congr_left
          intro ⟨e2, r'⟩ hmr
          dsimp only
          rcases partitions_props hmr with ⟨hrne, _, _⟩
          have hr'_G := map_F_allHomog CW dV sdr r' (partitions_allHomog hrG hmr) hrne
          have hsum_in : listSum (((partitions l).map fun (e1, l') => ((e0 + e1 + e2) % 2, l', r')).map g) =
              sgn K (e0 + e2) • CW.alg.b
                ((listDeg l + 1,
                  listSum ((partitions l).map fun (e1, l') =>
                    sgn K e1 • CW.alg.b (l'.map fun blk => (listDeg blk, F CW dV sdr blk)))) ::
                 r'.map fun blk => (listDeg blk, F CW dV sdr blk)) := by
            have hall_l : ∀ w ∈ ((partitions l).map fun (e1, l') =>
                sgn K e1 • CW.alg.b (l'.map fun blk => (listDeg blk, F CW dV sdr blk))),
                GW.isHomog (listDeg l + 1) w := by
              intro w hw; simp only [List.mem_map] at hw
              rcases hw with ⟨⟨e1, l'⟩, hml, rfl⟩
              rcases partitions_props hml with ⟨hl'ne, hl'sum, hl'deg⟩
              have hl'_G := map_F_allHomog CW dV sdr l' (partitions_allHomog hlG hml) hl'ne
              have hl'_ne : (l'.map fun blk => (listDeg blk, F CW dV sdr blk)) ≠ [] := by
                cases l' with
                | nil => have := list_len_pos hl_ne; simp at hl'sum; omega
                | cons _ _ => exact List.cons_ne_nil _ _
              have hdl : listDeg (l'.map fun blk => (listDeg blk, F CW dV sdr blk)) = listDeg l := by
                rw [listDeg_map_F, hl'deg]
              apply GW.homog_smul; rw [← hdl]; exact CW.alg.b_homog _ hl'_G hl'_ne
            rw [bW_listSum_head CW (listDeg l + 1) _ _ hall_l hr'_G,
              ← listSum_map_smul]
            simp only [List.map_map]
            congr 1; apply List.map_congr_left
            intro ⟨e1, l'⟩ hml
            rcases partitions_props hml with ⟨hl'ne, hl'sum, hl'deg⟩
            have hl'_G := map_F_allHomog CW dV sdr l' (partitions_allHomog hlG hml) hl'ne
            have hl'_ne : (l'.map fun blk => (listDeg blk, F CW dV sdr blk)) ≠ [] := by
              cases l' with
              | nil => have := list_len_pos hl_ne; simp at hl'sum; omega
              | cons _ _ => exact List.cons_ne_nil _ _
            have hdl : listDeg (l'.map fun blk => (listDeg blk, F CW dV sdr blk)) = listDeg l := by
              rw [listDeg_map_F, hl'deg]
            have hbh : GW.isHomog (listDeg l + 1)
                (CW.alg.b (l'.map fun blk => (listDeg blk, F CW dV sdr blk))) := by
              rw [← hdl]; exact CW.alg.b_homog _ hl'_G hl'_ne
            simp only [Function.comp_apply, g, sgn_mod_two, hl'deg]
            rw [bW_smul_head CW (listDeg l + 1) (sgn K e1) _ _ hbh hr'_G,
              smul_smul, ← sgn_add]
            congr 1; apply sgn_eq_of_mod_eq
            have : e0 + e2 + e1 = e0 + e1 + e2 := by ring
            rw [this]
          rw [hsum_in, hmorph_l]
          -- Push b_W inside the splits l sum!
          have hall_r : ∀ w ∈ ((splits l).map fun (e1, l1, l2) =>
              if l1.isEmpty then (0 : W)
              else sgn K e1 • F CW dV sdr ((listDeg l1 + 1, bV CW dV sdr l1) :: l2)),
              GW.isHomog (listDeg l + 1) w := by
            intro w hw; simp only [List.mem_map] at hw
            rcases hw with ⟨⟨e1, l1, l2⟩, hms, rfl⟩
            split_ifs with h1e
            · exact GW.homog_zero _
            · rcases splits_allHomog hlG hms with ⟨hl1G, hl2G⟩
              have hl1_ne : l1 ≠ [] := by cases l1 with | nil => simp at h1e | cons _ _ => exact List.cons_ne_nil _ _
              have hb1 := bV_homog CW dV sdr l1 hl1G hl1_ne
              have hF1 := F_homog CW dV sdr ((listDeg l1 + 1, bV CW dV sdr l1) :: l2)
                ⟨hb1, hl2G⟩ (List.cons_ne_nil _ _)
              have hdl : listDeg ((listDeg l1 + 1, bV CW dV sdr l1) :: l2) = listDeg l + 1 := by
                have hd := splits_deg hms; simp only [listDeg]; omega
              rw [hdl] at hF1
              exact GW.homog_smul _ _ _ hF1
          rw [bW_listSum_head CW (listDeg l + 1) _ _ hall_r hr'_G,
            ← listSum_map_smul]
          simp only [List.map_map]
          congr 1; apply List.map_congr_left
          intro ⟨e1, l1, l2⟩ hms
          simp only [Function.comp_apply]
          split_ifs with h1e
          · rw [bW_zero_head CW (listDeg l + 1) _ hr'_G, smul_zero]
          · rcases splits_allHomog hlG hms with ⟨hl1G, hl2G⟩
            have hl1_ne : l1 ≠ [] := by cases l1 with | nil => simp at h1e | cons _ _ => exact List.cons_ne_nil _ _
            have hb1 := bV_homog CW dV sdr l1 hl1G hl1_ne
            have hF1 := F_homog CW dV sdr ((listDeg l1 + 1, bV CW dV sdr l1) :: l2)
              ⟨hb1, hl2G⟩ (List.cons_ne_nil _ _)
            have hdl : listDeg ((listDeg l1 + 1, bV CW dV sdr l1) :: l2) = listDeg l + 1 := by
              have hd := splits_deg hms; simp only [listDeg]; omega
            rw [hdl] at hF1
            rw [bW_smul_head CW (listDeg l + 1) (sgn K e1) _ _ hF1 hr'_G,
              smul_smul, ← sgn_add]
            congr 1; apply sgn_eq_of_mod_eq
            have : e0 + e2 + e1 = e0 + e1 + e2 := by ring
            rw [this]
        -- Now use coassociativity of splits (splits_coassoc_perm) and S_cons_eq!
        let h_trip : Int × List (Int × V) × List (Int × V) × List (Int × V) → W :=
          fun (e, l1, l2, r) =>
            listSum ((partitions r).map fun (e2, r') =>
              sgn K (e + e2) • CW.alg.b
                ((listDeg l1 + 1 + listDeg l2,
                  F CW dV sdr ((listDeg l1 + 1, bV CW dV sdr l1) :: l2)) ::
                 r'.map fun blk => (listDeg blk, F CW dV sdr blk)))
        have hcoassoc_filt :
            (((splits xs).flatMap fun (e1, l, r) =>
              (splits l).map fun (e2, l1, l2) => (e1 + e2, l1, l2, r)).filter
              fun (_, l1, _, r) => !l1.isEmpty && !r.isEmpty).Perm
            (((splits xs).flatMap fun (e1, l1, r1) =>
              (splits r1).map fun (e2, l2, r) => (e1 + e2, l1, l2, r)).filter
              fun (_, l1, _, r) => !l1.isEmpty && !r.isEmpty) :=
          (splits_coassoc_perm xs).filter _
        -- Match LHS with filtered LHS of hcoassoc_filt
        have hL_match :
            listSum ((splitsProper xs).map fun (e0, l, r) =>
              listSum ((partitions r).map fun (e2, r') =>
                listSum ((splits l).map fun (e1, l1, l2) =>
                  if l1.isEmpty then (0 : W)
                  else sgn K (e0 + e1 + e2) • CW.alg.b
                    ((listDeg l + 1, F CW dV sdr ((listDeg l1 + 1, bV CW dV sdr l1) :: l2)) ::
                     List.map (fun blk => (listDeg blk, F CW dV sdr blk)) r')))) =
            listSum ((((splits xs).flatMap fun (e1, l, r) =>
              (splits l).map fun (e2, l1, l2) => (e1 + e2, l1, l2, r)).filter
              fun (_, l1, _, r) => !l1.isEmpty && !r.isEmpty).map h_trip) := by
          rw [List.filter_flatMap, listSum_flatMap, listSum_splits_filter_l_eq xs h_trip]
          congr 1; apply List.map_congr_left
          intro ⟨e0, l, r⟩ hm
          dsimp only
          simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
          have hr_ne : r.isEmpty = false := hm.2.2
          rw [List.filter_map, List.map_map]
          simp only [Function.comp_def]
          have hfilt_l : ((splits l).filter fun x_1 => !x_1.2.1.isEmpty && !r.isEmpty) =
              ((splits l).filter fun (_, l1, _) => !l1.isEmpty) := by
            apply List.filter_congr; intro ⟨e1, l1, l2⟩ _; simp [hr_ne]
          rw [hfilt_l, ← listSum_map_ite_zero]
          -- Swap the two inner sums: partitions r and splits l!
          have hswap_sum : ∀ {β γ : Type} (as : List β) (bs : List γ) (f : β → γ → W),
              listSum (as.map fun a => listSum (bs.map fun b => f a b)) =
              listSum (bs.map fun b => listSum (as.map fun a => f a b)) := by
            intro β γ as bs f
            induction as with
            | nil =>
              simp only [List.map_nil, listSum]
              symm; exact listSum_map_zero bs
            | cons a as iha =>
              simp only [List.map_cons, listSum, iha, ← listSum_map_add]
          rw [hswap_sum (partitions r) (splits l)]
          congr 1; apply List.map_congr_left
          intro ⟨e1, l1, l2⟩ hms
          cases hl1 : l1.isEmpty with
          | true =>
            simp only [hl1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, listSum_map_zero]
          | false =>
            simp only [hl1, Bool.not_false, Bool.false_eq_true, ↓reduceIte, h_trip]
            congr 1; apply List.map_congr_left
            intro ⟨e2, r'⟩ _
            have hdeg := splits_deg hms
            have hd_eq : listDeg l + 1 = listDeg l1 + 1 + listDeg l2 := by omega
            rw [hd_eq]
        -- Match RHS of hcoassoc_filt with sum over splitsProper xs of sgn e • S((|l1|+1, bV l1) :: r1)
        have hR_match :
            listSum ((((splits xs).flatMap fun (e1, l1, r1) =>
              (splits r1).map fun (e2, l2, r) => (e1 + e2, l1, l2, r)).filter
              fun (_, l1, _, r) => !l1.isEmpty && !r.isEmpty).map h_trip) =
            listSum ((splitsProper xs).map fun (e, l, r) =>
              sgn K e • S CW dV sdr ((listDeg l + 1, bV CW dV sdr l) :: r)) := by
          rw [List.filter_flatMap, listSum_flatMap, listSum_splits_filter_r_eq xs h_trip]
          congr 1; apply List.map_congr_left
          intro ⟨e1, l1, r1⟩ hm
          dsimp only
          simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
          rcases splits_allHomog hG hm.1 with ⟨hl1G, hr1G⟩
          have hl1_ne : l1 ≠ [] := by cases l1 with | nil => simp at hm | cons _ _ => exact List.cons_ne_nil _ _
          have hr1_ne : r1 ≠ [] := by cases r1 with | nil => simp at hm | cons _ _ => exact List.cons_ne_nil _ _
          have hb1 := bV_homog CW dV sdr l1 hl1G hl1_ne
          rw [S_cons_eq CW dV sdr (listDeg l1 + 1) (bV CW dV sdr l1) r1 hb1 hr1G hr1_ne, smul_add]
          -- Decompose splits r1 filtered by !r.isEmpty into (0, [], r1) :: splitsProper r1!
          have hf_r1 : (((splits r1).map fun (e2, l2, r) => (e1 + e2, l1, l2, r)).filter
              fun (_, l1', _, r') => !l1'.isEmpty && !r'.isEmpty).Perm
              ((e1, l1, [], r1) ::
                (splitsProper r1).map fun (e2, l2, r) => (e1 + e2, l1, l2, r)) := by
            have hdec := (splits_perm_decomp hr1_ne).map (fun (e2, l2, r) => (e1 + e2, l1, l2, r))
            have hf := hdec.filter (fun (_, l1', _, r') => !l1'.isEmpty && !r'.isEmpty)
            have hr1_e : r1.isEmpty = false := hm.2.2
            have hl1_e : l1.isEmpty = false := hm.2.1
            simp only [List.map_cons, List.filter_cons, List.isEmpty_nil, Bool.not_true,
              Bool.and_false, hl1_e, hr1_e, Bool.not_false, Bool.and_true, add_zero] at hf
            have hkeep : (((splitsProper r1).map fun (e2, l2, r) => (e1 + e2, l1, l2, r)).filter
                fun (_, l1', _, r') => !l1'.isEmpty && !r'.isEmpty) =
                (splitsProper r1).map fun (e2, l2, r) => (e1 + e2, l1, l2, r) := by
              rw [List.filter_eq_self]
              intro ⟨e', l1', l2', r'⟩ hmem
              simp only [List.mem_map] at hmem
              rcases hmem with ⟨⟨e2, l2, r⟩, hm2, hEq⟩
              injection hEq with _ h2'; injection h2' with hl1' h3'; injection h3' with _ hr'
              subst hl1'; subst hr'
              simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm2
              simp [hl1_e, hm2.2.2]
            rw [hkeep] at hf
            exact hf
          rw [listSum_perm (hf_r1.map h_trip)]
          simp only [List.map_cons, listSum, List.map_map]
          congr 1
          · simp only [h_trip, listDeg, add_zero, F_singleton, ← listSum_map_smul]
            congr 1; apply List.map_congr_left; intro ⟨e2, r'⟩ _
            simp [sgn_add, smul_smul]
          · rw [← listSum_map_smul]
            congr 1; apply List.map_congr_left; intro ⟨e2, l2, r⟩ _
            simp only [Function.comp_apply, h_trip, ← listSum_map_smul]
            congr 1; apply List.map_congr_left; intro ⟨e3, r'⟩ _
            simp only [smul_smul, ← sgn_add]
            congr 1; apply sgn_eq_of_mod_eq
            have : e1 + (e2 + e3) = e1 + e2 + e3 := by ring
            rw [this]
        rw [hL_match, listSum_perm (hcoassoc_filt.map h_trip), hR_match]
      -- Now deduce BOTH morph and jacobi from hE_zero!
      have hS_hom := S_homog CW dV sdr xs hG
      have hhtpy := sdr.homotopy (listDeg xs + 1) (S CW dV sdr xs) hS_hom
      have hp_part := partitions_perm_decomp hne
      have hs_part := splits_perm_decomp hne
      constructor
      · -- morph: M_L = M_R
        rw [listSum_perm (hp_part.map _), listSum_perm (hs_part.map _)]
        simp only [List.map_cons, listSum, List.isEmpty_nil, ↓reduceIte, zero_add,
          sgn_zero, one_smul]
        have hxs_ne : xs.isEmpty = false := by cases xs with | nil => exact absurd rfl hne | cons _ _ => rfl
        simp only [hxs_ne, Bool.false_eq_true, ↓reduceIte, F_singleton]
        have hS_tail : listSum ((partitionsGe2 xs).map fun (e, bs) =>
            sgn K e • CW.alg.b (bs.map fun blk => (listDeg blk, F CW dV sdr blk))) =
            S CW dV sdr xs := rfl
        rw [hS_tail, F_ge2 CW dV sdr xs h2, bV_ge2 CW dV sdr xs h2]
        have hdeg_s : (listDeg xs + 1) - 1 = listDeg xs := by omega
        have hb1_neg : CW.alg.b [(listDeg xs, -sdr.h (S CW dV sdr xs))] =
            -CW.alg.b [((listDeg xs + 1) - 1, sdr.h (S CW dV sdr xs))] := by
          rw [hdeg_s]
          exact bW_neg_head CW (listDeg xs) _ []
            (by rw [← hdeg_s]; exact sdr.h_homog _ _ hS_hom) trivial
        rw [List.map_nil, hb1_neg]
        -- Rewrite splitsProper tail using F_ge2!
        have hR_tail : listSum ((splitsProper xs).map fun (e, l, r) =>
            if l.isEmpty then (0 : W)
            else sgn K e • F CW dV sdr ((listDeg l + 1, bV CW dV sdr l) :: r)) =
            -sdr.h (listSum ((splitsProper xs).map fun (e, l, r) =>
              sgn K e • S CW dV sdr ((listDeg l + 1, bV CW dV sdr l) :: r))) := by
          rw [h_listSum CW dV sdr, ← listSum_map_neg, List.map_map]
          congr 1; apply List.map_congr_left
          intro ⟨e, l, r⟩ hm
          simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
          have hl_e : l.isEmpty = false := hm.2.1
          have hr_ne : r ≠ [] := by cases r with | nil => simp at hm | cons _ _ => exact List.cons_ne_nil _ _
          have hlen_lr : ((listDeg l + 1, bV CW dV sdr l) :: r).length ≥ 2 := by
            have := list_len_pos hr_ne; simp; omega
          simp only [Function.comp_apply, hl_e, Bool.false_eq_true, ↓reduceIte,
            F_ge2 CW dV sdr _ hlen_lr, sdr.h_smul, smul_neg]
        rw [hR_tail]
        have hhE : sdr.h (CW.alg.b [(listDeg xs + 1, S CW dV sdr xs)]) +
            sdr.h (listSum ((splitsProper xs).map fun (e, l, r) =>
              sgn K e • S CW dV sdr ((listDeg l + 1, bV CW dV sdr l) :: r))) = 0 := by
          rw [← sdr.h_add, hE_zero, h_zero CW dV sdr]
        -- From hhtpy: b_1(h S) + h(b_1 S) = S - i(p S)
        -- From hhE: h(b_1 S) + h(sum) = 0
        -- Goal: -b_1(h S) + S = i(p S) + (-h(sum))
        have hstep1 : -CW.alg.b [((listDeg xs + 1) - 1, sdr.h (S CW dV sdr xs))] + S CW dV sdr xs =
            sdr.i (sdr.p (S CW dV sdr xs)) + sdr.h (CW.alg.b [(listDeg xs + 1, S CW dV sdr xs)]) := by
          have h := eq_sub_of_add_eq' hhtpy
          -- h : h(b_1 S) = S - i(p S) - b_1(h S)
          rw [h]; abel
        have hstep2 : sdr.h (CW.alg.b [(listDeg xs + 1, S CW dV sdr xs)]) =
            -sdr.h (listSum ((splitsProper xs).map fun (e, l, r) =>
              sgn K e • S CW dV sdr ((listDeg l + 1, bV CW dV sdr l) :: r))) :=
          eq_neg_of_add_eq_zero_left hhE
        rw [hstep1, hstep2]
      · -- jacobi: J = 0
        rw [listSum_perm (hs_part.map _)]
        simp only [List.map_cons, listSum, List.isEmpty_nil, ↓reduceIte, zero_add,
          sgn_zero, one_smul]
        have hxs_ne : xs.isEmpty = false := by cases xs with | nil => exact absurd rfl hne | cons _ _ => rfl
        simp only [hxs_ne, Bool.false_eq_true, ↓reduceIte, bV_singleton, bV_ge2 CW dV sdr xs h2]
        rw [sdr.p_cochain (listDeg xs + 1) (S CW dV sdr xs) hS_hom]
        have hJ_tail : listSum ((splitsProper xs).map fun (e, l, r) =>
            if l.isEmpty then (0 : V)
            else sgn K e • bV CW dV sdr ((listDeg l + 1, bV CW dV sdr l) :: r)) =
            sdr.p (listSum ((splitsProper xs).map fun (e, l, r) =>
              sgn K e • S CW dV sdr ((listDeg l + 1, bV CW dV sdr l) :: r))) := by
          rw [p_listSum CW dV sdr, List.map_map]
          congr 1; apply List.map_congr_left
          intro ⟨e, l, r⟩ hm
          simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
          have hl_e : l.isEmpty = false := hm.2.1
          have hr_ne : r ≠ [] := by cases r with | nil => simp at hm | cons _ _ => exact List.cons_ne_nil _ _
          have hlen_lr : ((listDeg l + 1, bV CW dV sdr l) :: r).length ≥ 2 := by
            have := list_len_pos hr_ne; simp; omega
          simp only [Function.comp_apply, hl_e, Bool.false_eq_true, ↓reduceIte,
            bV_ge2 CW dV sdr _ hlen_lr, sdr.p_smul]
        rw [hJ_tail, ← sdr.p_add, hE_zero, p_zero CW dV sdr]
    · -- Base case: xs.length = 1
      cases xs with
      | nil => exact absurd rfl hne
      | cons hd tl =>
        cases tl with
        | nil =>
          rcases hd with ⟨d, v⟩
          rcases hG with ⟨hv, _⟩
          constructor
          · simp [partitions, splits, insertIntoBlocks, listSum, listDeg, sgn_zero, F_singleton,
              bV_singleton, sdr.i_cochain d v hv]
          · simp [splits, listSum, listDeg, sgn_zero, bV_singleton, dV.d_sq v]
        | cons _ _ => simp at h2

/-- Cyclicity of the transferred morphism F. -/
lemma isCyclic_F (xs ys : List (Int × V))
    (hxs : AllHomog GV xs) (hys : AllHomog GV ys)
    (hxne : xs ≠ []) (hyne : ys ≠ []) (hlen : xs.length + ys.length ≥ 3) :
    CW.omega (F CW dV sdr xs) (F CW dV sdr ys) = 0 := by
  by_cases hx2 : xs.length ≥ 2
  · by_cases hy2 : ys.length ≥ 2
    · -- Both have length ≥ 2: omega (-h S(xs)) (-h S(ys)) = 0 via h_cyclic + h_sq!
      rw [F_ge2 CW dV sdr xs hx2, F_ge2 CW dV sdr ys hy2,
        omega_neg_left CW, omega_neg_right CW, neg_neg]
      have hSx := S_homog CW dV sdr xs hxs
      have hSy := S_homog CW dV sdr ys hys
      have hhSy : GW.isHomog ((listDeg ys + 1) - 1) (sdr.h (S CW dV sdr ys)) :=
        sdr.h_homog _ _ hSy
      rw [sdr.h_cyclic (listDeg xs + 1) (S CW dV sdr xs) _ _ hSx hhSy,
        sdr.h_sq, omega_zero_right CW, mul_zero]
    · -- xs.length ≥ 2, ys.length = 1: F xs = -h(S xs) ∈ ker p, F ys = i y
      cases ys with
      | nil => exact absurd rfl hyne
      | cons hd tl =>
        cases tl with
        | nil =>
          rcases hd with ⟨dy, y⟩
          rw [F_ge2 CW dV sdr xs hx2, F_singleton, omega_neg_left CW]
          have hker : sdr.p (sdr.h (S CW dV sdr xs)) = 0 := sdr.p_h _
          rw [sdr.ker_p_perp_im_i _ y hker, neg_zero]
        | cons _ _ => simp at hy2
  · -- xs.length = 1, so ys.length ≥ 2!
    have hy2 : ys.length ≥ 2 := by omega
    cases xs with
    | nil => exact absurd rfl hxne
    | cons hd tl =>
      cases tl with
      | nil =>
        rcases hd with ⟨dx, x⟩
        rcases hxs with ⟨hx, _⟩
        rw [F_singleton, F_ge2 CW dV sdr ys hy2, omega_neg_right CW]
        have hSy := S_homog CW dV sdr ys hys
        have hhSy : GW.isHomog ((listDeg ys + 1) - 1) (sdr.h (S CW dV sdr ys)) :=
          sdr.h_homog _ _ hSy
        rw [CW.isCyclic.antisymm _ _ dx (sdr.i x) hhSy (sdr.i_homog dx x hx)]
        have hker : sdr.p (sdr.h (S CW dV sdr ys)) = 0 := sdr.p_h _
        rw [sdr.ker_p_perp_im_i _ x hker, mul_zero, neg_zero, neg_zero]
      | cons _ _ => simp at hx2

/-- Key symmetry of omega_W(S(xs), F(ys)) for xs.length ≥ 2 and ys.length ≥ 2. -/
lemma omega_S_F_symm (xs ys : List (Int × V))
    (hxs : AllHomog GV xs) (hys : AllHomog GV ys)
    (hx2 : xs.length ≥ 2) (hy2 : ys.length ≥ 2) :
    CW.omega (S CW dV sdr xs) (F CW dV sdr ys) =
      sgn K (listDeg xs * listDeg ys) * CW.omega (S CW dV sdr ys) (F CW dV sdr xs) := by
  have hSx := S_homog CW dV sdr xs hxs
  have hSy := S_homog CW dV sdr ys hys
  have hxne : xs ≠ [] := by cases xs with | nil => simp at hx2 | cons _ _ => exact List.cons_ne_nil _ _
  have hFx := F_homog CW dV sdr xs hxs hxne
  rw [F_ge2 CW dV sdr ys hy2, omega_neg_right CW]
  have hhc := sdr.h_cyclic (listDeg xs + 1) (S CW dV sdr xs) (listDeg ys + 1) (S CW dV sdr ys) hSx hSy
  have h1 : CW.omega (S CW dV sdr xs) (sdr.h (S CW dV sdr ys)) =
      sgn K (listDeg xs + 1) * CW.omega (sdr.h (S CW dV sdr xs)) (S CW dV sdr ys) := by
    rw [hhc, ← mul_assoc, sgn_mul_self, one_mul]
  rw [h1]
  have h2 : CW.omega (sdr.h (S CW dV sdr xs)) (S CW dV sdr ys) =
      -CW.omega (F CW dV sdr xs) (S CW dV sdr ys) := by
    rw [F_ge2 CW dV sdr xs hx2, omega_neg_left CW, neg_neg]
  rw [h2, mul_neg, neg_neg,
    CW.isCyclic.antisymm (listDeg ys + 1) (S CW dV sdr ys) (listDeg xs) (F CW dV sdr xs) hSy hFx]
  rw [mul_neg, ← mul_assoc, ← sgn_add]
  have hneg : -(sgn K (listDeg xs + 1 + (listDeg ys + 1) * listDeg xs) *
      CW.omega (S CW dV sdr ys) (F CW dV sdr xs)) =
      (sgn K 1 * sgn K (listDeg xs + 1 + (listDeg ys + 1) * listDeg xs)) *
        CW.omega (S CW dV sdr ys) (F CW dV sdr xs) := by
    rw [sgn_one]; ring
  rw [hneg, ← sgn_add]
  congr 1; apply sgn_eq_of_mod_eq
  have : 1 + (listDeg xs + 1 + (listDeg ys + 1) * listDeg xs) =
      listDeg xs * listDeg ys + 2 * (listDeg xs + 1) := by ring
  rw [this]; omega

lemma listSum_splits_filter3_eq {α M : Type} [AddCommGroup M]
    (xs : List (Int × α))
    (f : Int × List (Int × α) × List (Int × α) × List (Int × α) → M) :
    listSum ((splits xs).map fun ((e0 : Int), (l : List (Int × α)), (r : List (Int × α))) =>
      listSum ((((splits r).map fun ((e1 : Int), (r1 : List (Int × α)), (r2 : List (Int × α))) =>
        (e0 + e1, l, r1, r2)).filter
        fun ((_ : Int), (l' : List (Int × α)), (r1' : List (Int × α)), (r2' : List (Int × α))) =>
          !l'.isEmpty && !r1'.isEmpty && !r2'.isEmpty).map f)) =
    listSum ((splitsProper xs).map fun ((e0 : Int), (l : List (Int × α)), (r : List (Int × α))) =>
      listSum ((((splits r).map fun ((e1 : Int), (r1 : List (Int × α)), (r2 : List (Int × α))) =>
        (e0 + e1, l, r1, r2)).filter
        fun ((_ : Int), (l' : List (Int × α)), (r1' : List (Int × α)), (r2' : List (Int × α))) =>
          !l'.isEmpty && !r1'.isEmpty && !r2'.isEmpty).map f)) := by
  unfold splitsProper
  rw [← listSum_map_ite_zero]
  congr 1; apply List.map_congr_left
  intro ⟨e0, l, r⟩ _
  dsimp only
  cases l with
  | nil =>
    have hf : (((splits r).map fun (e1, r1, r2) => (e0 + e1, ([] : List (Int × α)), r1, r2)).filter
        fun (_, l', r1', r2') => !l'.isEmpty && !r1'.isEmpty && !r2'.isEmpty) = [] := by
      rw [List.filter_eq_nil_iff]
      intro ⟨_, _, _, _⟩ hm
      simp only [List.mem_map] at hm
      rcases hm with ⟨⟨_, _, _⟩, _, hEq⟩
      injection hEq with _ h2'; injection h2' with hl' _
      subst hl'; simp
    rw [hf]; simp [listSum]
  | cons _ _ =>
    cases r with
    | nil => simp [splits, listSum]
    | cons _ _ => simp

lemma splits_swap3_perm {α : Type} (xs : List (Int × α)) :
    ((((splits xs).flatMap fun (e0, l, r) =>
        (splits r).map fun (e1, r1, r2) => (e0 + e1, l, r1, r2)).filter
        fun (_, l, r1, r2) => !l.isEmpty && !r1.isEmpty && !r2.isEmpty).map
        fun (e, l, r1, r2) => (e % 2, l, r1, r2)).Perm
    ((((splits xs).flatMap fun (e0, l, r) =>
        (splits r).map fun (e1, r1, r2) => (e0 + e1, l, r1, r2)).filter
        fun (_, l, r1, r2) => !l.isEmpty && !r1.isEmpty && !r2.isEmpty).map
        fun (e, l, r1, r2) => ((e + listDeg l * listDeg r1) % 2, r1, l, r2)) := by
  have hca := ((splits_coassoc_perm xs).filter
    fun (_, l, r1, r2) => !l.isEmpty && !r1.isEmpty && !r2.isEmpty)
  have hL_ca :
      ((((splits xs).flatMap fun (e1, l12, r2) =>
          (splits l12).map fun (e2, l, r1) => (e1 + e2, l, r1, r2)).filter
          fun (_, l, r1, r2) => !l.isEmpty && !r1.isEmpty && !r2.isEmpty).map
          fun (e, l, r1, r2) => (e % 2, l, r1, r2)).Perm
      ((((splits xs).flatMap fun (e1, l12, r2) =>
          (splits l12).map fun (e2, l, r1) => (e1 + e2, l, r1, r2)).filter
          fun (_, l, r1, r2) => !l.isEmpty && !r1.isEmpty && !r2.isEmpty).map
          fun (e, l, r1, r2) => ((e + listDeg l * listDeg r1) % 2, r1, l, r2)) := by
    rw [List.filter_flatMap, List.map_flatMap, List.map_flatMap]
    apply List.Perm.flatMap_left
    intro ⟨e1, l12, r2⟩ _
    dsimp only
    cases hr2 : r2.isEmpty with
    | true =>
      have hf : (((splits l12).map fun (e2, l, r1) => (e1 + e2, l, r1, r2)).filter
          fun (_, l, r1, r2') => !l.isEmpty && !r1.isEmpty && !r2'.isEmpty) = [] := by
        rw [List.filter_eq_nil_iff]
        intro ⟨_, _, _, _⟩ hm
        simp only [List.mem_map] at hm
        rcases hm with ⟨⟨_, _, _⟩, _, hEq⟩
        injection hEq with _ h2'; injection h2' with _ h3'; injection h3' with _ hr2'
        subst hr2'; simp [hr2]
      rw [hf]; simp
    | false =>
      rw [List.filter_map, List.map_map, List.map_map]
      simp only [Function.comp_def]
      have hfl : ((splits l12).filter fun x =>
          !x.2.1.isEmpty && !x.2.2.isEmpty && !r2.isEmpty) = splitsProper l12 := by
        unfold splitsProper
        apply List.filter_congr; intro ⟨e2, l, r1⟩ _; simp [hr2]
      rw [hfl]
      have hsym := (splitsProper_symm_perm l12).symm.map
        (fun (e2, l, r1) => ((e1 + e2) % 2, l, r1, r2))
      have h1 : (((splitsProper l12).map fun (e, l, r) => (e % 2, l, r)).map
          fun (e2, l, r1) => ((e1 + e2) % 2, l, r1, r2)) =
          ((splitsProper l12).map fun (e2, l, r1) => ((e1 + e2) % 2, l, r1, r2)) := by
        rw [List.map_map]; apply List.map_congr_left; intro ⟨e2, l, r1⟩ _
        simp only [Function.comp_apply, Prod.mk.injEq, and_true]
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      have h2 : (((splitsProper l12).map fun (e, l, r) =>
            ((e + listDeg l * listDeg r) % 2, r, l)).map
          fun (e2, l, r1) => ((e1 + e2) % 2, l, r1, r2)) =
          ((splitsProper l12).map fun (e2, l, r1) =>
            ((e1 + e2 + listDeg l * listDeg r1) % 2, r1, l, r2)) := by
        rw [List.map_map]; apply List.map_congr_left; intro ⟨e2, l, r1⟩ _
        simp only [Function.comp_apply, Prod.mk.injEq, and_true]
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, add_assoc]
      rw [h1, h2] at hsym
      exact hsym
  exact (hca.symm.map _).trans (hL_ca.trans (hca.map _))

/-- Cyclicity of the transferred L-infinity[1] algebra (V, bV, omega_V). -/
lemma bV_cyclic (pre : List (Int × V)) (dx : Int) (x : V) (dy : Int) (y : V)
    (hpre : AllHomog GV pre) (hx : GV.isHomog dx x) (hy : GV.isHomog dy y) :
    CW.omega (sdr.i (bV CW dV sdr (pre ++ [(dx, x)]))) (sdr.i y) =
      sgn K (dx * dy) * CW.omega (sdr.i (bV CW dV sdr (pre ++ [(dy, y)]))) (sdr.i x) := by
  cases pre with
  | nil =>
    simp only [List.nil_append, bV_singleton]
    rw [← sdr.i_cochain dx x hx, ← sdr.i_cochain dy y hy]
    exact CW.isCyclic.cyclic [] dx (sdr.i x) dy (sdr.i y) trivial
      (sdr.i_homog dx x hx) (sdr.i_homog dy y hy)
  | cons p0 ps =>
    set pre' := p0 :: ps
    have hpre_ne : pre' ≠ [] := List.cons_ne_nil _ _
    have hlenx : (pre' ++ [(dx, x)]).length ≥ 2 := by simp [pre']
    have hleny : (pre' ++ [(dy, y)]).length ≥ 2 := by simp [pre']
    rw [bV_ge2 CW dV sdr _ hlenx, bV_ge2 CW dV sdr _ hleny]
    -- Replace i(p(S ...)) with S ... using ker_p_perp_im_i!
    have hi_p_eq : ∀ (w : W) (v : V), CW.omega (sdr.i (sdr.p w)) (sdr.i v) = CW.omega w (sdr.i v) := by
      intro w v
      have hker : sdr.p (w - sdr.i (sdr.p w)) = 0 := by
        rw [sub_eq_add_neg, sdr.p_add, p_neg CW dV sdr, sdr.pi_id, add_neg_cancel]
      have h0 := sdr.ker_p_perp_im_i _ v hker
      rw [omega_sub_left CW] at h0
      exact (sub_eq_zero.1 h0).symm
    rw [hi_p_eq, hi_p_eq]
    -- Move (dx, x) and (dy, y) to the front!
    rw [S_move_to_front CW dV sdr pre' dx x [] hpre hx trivial,
      S_move_to_front CW dV sdr pre' dy y [] hpre hy trivial,
      List.append_nil,
      CW.isCyclic.smul_left, CW.isCyclic.smul_left]
    -- Expand S ((dx, x) :: pre') and S ((dy, y) :: pre') via S_cons_eq!
    rw [S_cons_eq CW dV sdr dx x pre' hx hpre hpre_ne,
      S_cons_eq CW dV sdr dy y pre' hy hpre hpre_ne,
      CW.isCyclic.add_left, CW.isCyclic.add_left, mul_add, mul_add, mul_add]
    -- Part A: x and y are singleton blocks in b_W -> swap head with outer argument!
    have hPartA :
        sgn K (dx * listDeg pre') *
          CW.omega (listSum ((partitions pre').map fun (e, bs) =>
            sgn K e • CW.alg.b ((dx, sdr.i x) :: bs.map fun blk => (listDeg blk, F CW dV sdr blk))))
            (sdr.i y) =
        sgn K (dx * dy) * (sgn K (dy * listDeg pre') *
          CW.omega (listSum ((partitions pre').map fun (e, bs) =>
            sgn K e • CW.alg.b ((dy, sdr.i y) :: bs.map fun blk => (listDeg blk, F CW dV sdr blk))))
            (sdr.i x)) := by
      rw [omega_listSum_left CW, omega_listSum_left CW,
        ← listSum_map_mul_left, ← listSum_map_mul_left, ← listSum_map_mul_left]
      simp only [List.map_map]
      congr 1; apply List.map_congr_left
      intro ⟨e, bs⟩ hm
      rcases partitions_props hm with ⟨hbne, _, hbdeg⟩
      have hbs_G := map_F_allHomog CW dV sdr bs (partitions_allHomog hpre hm) hbne
      have hdeg_bs : listDeg (bs.map fun blk => (listDeg blk, F CW dV sdr blk)) = listDeg pre' := by
        rw [listDeg_map_F, hbdeg]
      simp only [Function.comp_apply, CW.isCyclic.smul_left]
      rw [omega_bW_swap_head CW dx (sdr.i x) _ dy (sdr.i y)
        (sdr.i_homog dx x hx) hbs_G (sdr.i_homog dy y hy), hdeg_bs]
      simp only [← mul_assoc, ← sgn_add]
      congr 1; apply sgn_eq_of_mod_eq
      apply emod2_eq_of_sub_even (k := dx * listDeg pre')
      ring
    -- Part B: define X(a, b) = sum_{(e, l, r) ∈ splitsProper pre'} sgn (e + |l|*|r| + da*|l|) * omega(S((db, b)::r), F((da, a)::l))
    let S_sing (d : Int) (v : V) (rs : List (Int × V)) : W :=
      listSum ((partitions rs).map fun (e, bs) =>
        sgn K e • CW.alg.b ((d, sdr.i v) :: bs.map fun blk => (listDeg blk, F CW dV sdr blk)))
    let S_ge2 (d : Int) (v : V) (rs : List (Int × V)) : W :=
      listSum ((splitsProper rs).map fun (e0, l, r) =>
        listSum ((partitions r).map fun (e2, r') =>
          sgn K (e0 + e2) • CW.alg.b ((d + listDeg l, F CW dV sdr ((d, v) :: l)) ::
            r'.map fun blk => (listDeg blk, F CW dV sdr blk))))
    let X (da : Int) (a : V) (db : Int) (b : V) : K :=
      listSum ((splitsProper pre').map fun (e, l, r) =>
        sgn K (e + listDeg l * listDeg r + da * listDeg l) *
          CW.omega (S CW dV sdr ((db, b) :: r)) (F CW dV sdr ((da, a) :: l)))
    let X_sing (da : Int) (a : V) (db : Int) (b : V) : K :=
      listSum ((splitsProper pre').map fun (e, l, r) =>
        sgn K (e + listDeg l * listDeg r + da * listDeg l) *
          CW.omega (S_sing db b r) (F CW dV sdr ((da, a) :: l)))
    let X_ge2 (da : Int) (a : V) (db : Int) (b : V) : K :=
      listSum ((splitsProper pre').map fun (e, l, r) =>
        sgn K (e + listDeg l * listDeg r + da * listDeg l) *
          CW.omega (S_ge2 db b r) (F CW dV sdr ((da, a) :: l)))
    -- 1. X = X_sing + X_ge2
    have hX_split : ∀ (da : Int) (a : V) (db : Int) (b : V),
        GV.isHomog da a → GV.isHomog db b →
        X da a db b = X_sing da a db b + X_ge2 da a db b := by
      intro da a db b ha hb
      simp only [X, X_sing, X_ge2, ← listSum_map_add]
      congr 1; apply List.map_congr_left
      intro ⟨e, l, r⟩ hm
      simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
      rcases splits_allHomog hpre hm.1 with ⟨_, hrG⟩
      have hr_ne : r ≠ [] := by cases r with | nil => simp at hm | cons _ _ => exact List.cons_ne_nil _ _
      rw [S_cons_eq CW dV sdr db b r hb hrG hr_ne, CW.isCyclic.add_left, mul_add]
    -- 2. X(x, y) = sgn(dx * dy + dx * |pre'| + dy * |pre'|) * X(y, x)
    have hX_symm : X dx x dy y =
        sgn K (dx * dy + dx * listDeg pre' + dy * listDeg pre') * X dy y dx x := by
      unfold X
      let gX : Int × List (Int × V) × List (Int × V) → K := fun (e, l, r) =>
        sgn K (e + listDeg l * listDeg r + dx * listDeg l) *
          CW.omega (S CW dV sdr ((dy, y) :: r)) (F CW dV sdr ((dx, x) :: l))
      have hL_eq : listSum ((splitsProper pre').map fun (e, l, r) =>
            sgn K (e + listDeg l * listDeg r + dx * listDeg l) *
              CW.omega (S CW dV sdr ((dy, y) :: r)) (F CW dV sdr ((dx, x) :: l))) =
          listSum (((splitsProper pre').map fun (e, l, r) => (e % 2, l, r)).map gX) := by
        rw [List.map_map]; congr 1; apply List.map_congr_left
        intro ⟨e, l, r⟩ _
        simp only [Function.comp_apply, gX]
        congr 1; simp only [sgn_add, sgn_mod_two]
      rw [hL_eq, ← listSum_perm ((splitsProper_symm_perm pre').map gX),
        ← listSum_map_mul_left, List.map_map]
      congr 1; apply List.map_congr_left
      intro ⟨e, l, r⟩ hm
      simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
      rcases splits_allHomog hpre hm.1 with ⟨hlG, hrG⟩
      have hdeg_lr := splits_deg hm.1
      have hl_ne : l ≠ [] := by cases l with | nil => simp at hm | cons _ _ => exact List.cons_ne_nil _ _
      have hr_ne : r ≠ [] := by cases r with | nil => simp at hm | cons _ _ => exact List.cons_ne_nil _ _
      have hl2 : ((dx, x) :: r).length ≥ 2 := by have := list_len_pos hr_ne; simp; omega
      have hr2 : ((dy, y) :: l).length ≥ 2 := by have := list_len_pos hl_ne; simp; omega
      simp only [Function.comp_apply, gX]
      rw [omega_S_F_symm CW dV sdr ((dy, y) :: l) ((dx, x) :: r) ⟨hy, hlG⟩ ⟨hx, hrG⟩ hr2 hl2]
      simp only [sgn_add, sgn_mod_two]
      simp only [← mul_assoc, ← sgn_add]
      congr 1; apply sgn_eq_of_mod_eq
      simp only [listDeg]
      rw [← hdeg_lr]
      apply emod2_eq_of_sub_even (k := listDeg l * listDeg r - dy * listDeg l)
      ring
    -- 3. Part B(da, a, db, b) = sgn(da * db + db * |pre'|) * X_sing(da, a, db, b)
    have hPartB_eq_Xsing : ∀ (da : Int) (a : V) (db : Int) (b : V),
        GV.isHomog da a → GV.isHomog db b →
        sgn K (da * listDeg pre') *
          CW.omega (S_ge2 da a pre') (sdr.i b) =
        sgn K (da * db + db * listDeg pre') * X_sing da a db b := by
      intro da a db b ha hb
      simp only [S_ge2, X_sing, S_sing, omega_listSum_left CW,
        ← listSum_map_mul_left, List.map_map]
      congr 1; apply List.map_congr_left
      intro ⟨e0, l, r⟩ hm
      simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
      rcases splits_allHomog hpre hm.1 with ⟨hlG, hrG⟩
      have hdeg_lr := splits_deg hm.1
      have hFal : GW.isHomog (da + listDeg l) (F CW dV sdr ((da, a) :: l)) := by
        simpa [listDeg] using F_homog CW dV sdr ((da, a) :: l) ⟨ha, hlG⟩ (List.cons_ne_nil _ _)
      simp only [Function.comp_apply, omega_listSum_left CW, ← listSum_map_mul_left, List.map_map]
      congr 1; apply List.map_congr_left
      intro ⟨e2, r'⟩ hmr
      rcases partitions_props hmr with ⟨hrne, _, hrdeg⟩
      have hr'_G := map_F_allHomog CW dV sdr r' (partitions_allHomog hrG hmr) hrne
      have hdeg_r' : listDeg (r'.map fun blk => (listDeg blk, F CW dV sdr blk)) = listDeg r := by
        rw [listDeg_map_F, hrdeg]
      simp only [CW.isCyclic.smul_left]
      rw [omega_bW_swap_head CW (da + listDeg l) (F CW dV sdr ((da, a) :: l)) _ db (sdr.i b)
        hFal hr'_G (sdr.i_homog db b hb), hdeg_r']
      simp only [← mul_assoc, ← sgn_add]
      congr 1; apply sgn_eq_of_mod_eq
      rw [← hdeg_lr]
      apply emod2_eq_of_sub_even (k := da * listDeg r)
      ring
    -- 4. X_ge2(x, y) = sgn(dx * dy + dx * |pre'| + dy * |pre'|) * X_ge2(y, x)
    have hX_ge2_symm : X_ge2 dx x dy y =
        sgn K (dx * dy + dx * listDeg pre' + dy * listDeg pre') * X_ge2 dy y dx x := by
      -- Express X_ge2(da, a, db, b) as a sum over 3-way splits of pre' into 3 nonempty parts!
      let term3 (da : Int) (a : V) (db : Int) (b : V) :
          Int × List (Int × V) × List (Int × V) × List (Int × V) → K :=
        fun (e, l, r1, r2) =>
          sgn K (e + listDeg l * (listDeg r1 + listDeg r2) + da * listDeg l) *
            listSum ((partitions r2).map fun (e2, r2') =>
              sgn K e2 * CW.omega
                (CW.alg.b ((db + listDeg r1, F CW dV sdr ((db, b) :: r1)) ::
                  r2'.map fun blk => (listDeg blk, F CW dV sdr blk)))
                (F CW dV sdr ((da, a) :: l)))
      have hXge2_as_3 : ∀ (da : Int) (a : V) (db : Int) (b : V),
          X_ge2 da a db b =
          listSum ((((splits pre').flatMap fun (e0, l, r) =>
            (splits r).map fun (e1, r1, r2) => (e0 + e1, l, r1, r2)).filter
            fun (_, l, r1, r2) => !l.isEmpty && !r1.isEmpty && !r2.isEmpty).map
            (term3 da a db b)) := by
        intro da a db b
        unfold X_ge2
        rw [List.filter_flatMap, listSum_flatMap, listSum_splits_filter3_eq pre' (term3 da a db b)]
        congr 1; apply List.map_congr_left
        intro ⟨e0, l, r⟩ hm
        dsimp only
        simp only [splitsProper, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
        have hl_e : l.isEmpty = false := hm.2.1
        rw [List.filter_map, List.map_map]
        simp only [Function.comp_def]
        have hfilt_r : ((splits r).filter fun x =>
            !l.isEmpty && !x.2.1.isEmpty && !x.2.2.isEmpty) = splitsProper r := by
          unfold splitsProper
          apply List.filter_congr; intro ⟨e1, r1, r2⟩ _; simp [hl_e]
        rw [hfilt_r]
        simp only [S_ge2, omega_listSum_left CW, ← listSum_map_mul_left, List.map_map]
        congr 1; apply List.map_congr_left
        intro ⟨e1, r1, r2⟩ hmr
        simp only [splitsProper, List.mem_filter] at hmr
        have hdeg_r := splits_deg hmr.1
        simp only [Function.comp_apply, term3, hdeg_r, omega_listSum_left CW,
          ← listSum_map_mul_left, List.map_map]
        congr 1; apply List.map_congr_left
        intro ⟨e2, r2'⟩ _
        simp only [CW.isCyclic.smul_left, ← mul_assoc, ← sgn_add]
        congr 1; apply sgn_eq_of_mod_eq
        have : e0 + listDeg l * listDeg r + da * listDeg l + (e1 + e2) =
            e0 + e1 + listDeg l * listDeg r + da * listDeg l + e2 := by ring
        rw [this]
      rw [hXge2_as_3 dx x dy y, hXge2_as_3 dy y dx x]
      have hswap3 := splits_swap3_perm pre'
      have hterm_mod : listSum ((((splits pre').flatMap fun (e0, l, r) =>
            (splits r).map fun (e1, r1, r2) => (e0 + e1, l, r1, r2)).filter
            fun (_, l, r1, r2) => !l.isEmpty && !r1.isEmpty && !r2.isEmpty).map (term3 dx x dy y)) =
          listSum (((((splits pre').flatMap fun (e0, l, r) =>
            (splits r).map fun (e1, r1, r2) => (e0 + e1, l, r1, r2)).filter
            fun (_, l, r1, r2) => !l.isEmpty && !r1.isEmpty && !r2.isEmpty).map
            fun (e, l, r1, r2) => (e % 2, l, r1, r2)).map (term3 dx x dy y)) := by
        rw [List.map_map]; congr 1; apply List.map_congr_left; intro ⟨e, l, r1, r2⟩ _
        simp only [Function.comp_apply, term3]
        congr 1; simp only [sgn_add, sgn_mod_two]
      rw [hterm_mod, listSum_perm (hswap3.map (term3 dx x dy y)),
        ← listSum_map_mul_left, List.map_map]
      congr 1; apply List.map_congr_left
      intro ⟨e, l, r1, r2⟩ hm
      simp only [List.mem_filter, List.mem_flatMap, List.mem_map, Bool.and_eq_true,
        Bool.not_eq_true'] at hm
      rcases hm with ⟨⟨⟨e0, l0, r0⟩, hsp0, ⟨e1, r1', r2'⟩, hsp1, hEq⟩, ⟨_, _⟩, _⟩
      injection hEq with _ h2'; injection h2' with hl h3'; injection h3' with hr1 hr2
      dsimp only at hl hr1 hr2 hsp1
      subst l0; subst r1'; subst r2'
      rcases splits_allHomog hpre hsp0 with ⟨hlG, hr0G⟩
      rcases splits_allHomog hr0G hsp1 with ⟨hr1G, hr2G⟩
      have hdeg_all : listDeg l + listDeg r1 + listDeg r2 = listDeg pre' := by
        have h1 := splits_deg hsp0; have h2 := splits_deg hsp1; omega
      have hFx : GW.isHomog (dx + listDeg r1) (F CW dV sdr ((dx, x) :: r1)) := by
        simpa [listDeg] using F_homog CW dV sdr ((dx, x) :: r1) ⟨hx, hr1G⟩ (List.cons_ne_nil _ _)
      have hFy : GW.isHomog (dy + listDeg l) (F CW dV sdr ((dy, y) :: l)) := by
        simpa [listDeg] using F_homog CW dV sdr ((dy, y) :: l) ⟨hy, hlG⟩ (List.cons_ne_nil _ _)
      simp only [Function.comp_apply, term3, ← listSum_map_mul_left]
      congr 1; apply List.map_congr_left
      intro ⟨e2, r2'⟩ hmr2
      rcases partitions_props hmr2 with ⟨hr2ne, _, hr2deg⟩
      have hr2'_G := map_F_allHomog CW dV sdr r2' (partitions_allHomog hr2G hmr2) hr2ne
      have hdeg_r2' : listDeg (r2'.map fun blk => (listDeg blk, F CW dV sdr blk)) = listDeg r2 := by
        rw [listDeg_map_F, hr2deg]
      rw [omega_bW_swap_head CW (dy + listDeg l) (F CW dV sdr ((dy, y) :: l)) _
        (dx + listDeg r1) (F CW dV sdr ((dx, x) :: r1)) hFy hr2'_G hFx, hdeg_r2']
      simp only [sgn_add, sgn_mod_two]
      simp only [← mul_assoc, ← sgn_add]
      congr 1; apply sgn_eq_of_mod_eq
      rw [← hdeg_all]
      apply emod2_eq_of_sub_even
        (k := listDeg l * listDeg r1 + listDeg r1 * listDeg r2 - dy * listDeg l)
      ring
    -- Now combine Part A and Part B!
    have hX_sing_symm : X_sing dx x dy y =
        sgn K (dx * dy + dx * listDeg pre' + dy * listDeg pre') * X_sing dy y dx x := by
      have h1 := hX_split dx x dy y hx hy
      have h2 := hX_split dy y dx x hy hx
      rw [h1, h2, mul_add] at hX_symm
      rw [hX_ge2_symm] at hX_symm
      exact add_right_cancel hX_symm
    have hPartB :
        sgn K (dx * listDeg pre') * CW.omega (S_ge2 dx x pre') (sdr.i y) =
        sgn K (dx * dy) * (sgn K (dy * listDeg pre') * CW.omega (S_ge2 dy y pre') (sdr.i x)) := by
      rw [hPartB_eq_Xsing dx x dy y hx hy, hPartB_eq_Xsing dy y dx x hy hx, hX_sing_symm]
      simp only [← mul_assoc, ← sgn_add]
      congr 1; apply sgn_eq_of_mod_eq
      apply emod2_eq_of_sub_even (k := dy * listDeg pre')
      ring
    change sgn K (dx * listDeg pre') * CW.omega (S_sing dx x pre') (sdr.i y) +
        sgn K (dx * listDeg pre') * CW.omega (S_ge2 dx x pre') (sdr.i y) =
      sgn K (dx * dy) * (sgn K (dy * listDeg pre') * CW.omega (S_sing dy y pre') (sdr.i x)) +
        sgn K (dx * dy) * (sgn K (dy * listDeg pre') * CW.omega (S_ge2 dy y pre') (sdr.i x))
    rw [hPartA, hPartB]

end Algebra

end OMA.P_mo_336749

theorem OMA.solution : type_of% @OMA.S_mo_336749.main := by
  intro K W V _ _ _ _ _ GW GV CW dV sdr hnondeg
  let LV : LInfAlg K V GV :=
    { b := OMA.P_mo_336749.bV CW dV sdr
      b_nil := OMA.P_mo_336749.bV_nil CW dV sdr
      b_homog := OMA.P_mo_336749.bV_homog CW dV sdr
      b_add := OMA.P_mo_336749.bV_add CW dV sdr
      b_smul := OMA.P_mo_336749.bV_smul CW dV sdr
      b_symm := OMA.P_mo_336749.bV_symm CW dV sdr
      jacobi := fun xs hG hne =>
        (OMA.P_mo_336749.morph_and_jacobi_aux CW dV sdr xs.length xs le_rfl hG hne).2 }
  let F : LInfMorphism K V W LV CW.alg :=
    { f := OMA.P_mo_336749.F CW dV sdr
      f_nil := OMA.P_mo_336749.F_nil CW dV sdr
      f_homog := OMA.P_mo_336749.F_homog CW dV sdr
      f_add := OMA.P_mo_336749.F_add CW dV sdr
      f_smul := OMA.P_mo_336749.F_smul CW dV sdr
      f_symm := OMA.P_mo_336749.F_symm CW dV sdr
      morph := fun xs hG hne =>
        (OMA.P_mo_336749.morph_and_jacobi_aux CW dV sdr xs.length xs le_rfl hG hne).1 }
  refine ⟨LV, F, ?_, ?_, ?_, ?_⟩
  · intro d v _
    exact OMA.P_mo_336749.bV_singleton CW dV sdr d v
  · intro d v _
    exact OMA.P_mo_336749.F_singleton CW dV sdr d v
  · exact
      { add_left := fun x y z => by rw [sdr.i_add, CW.isCyclic.add_left]
        add_right := fun x y z => by rw [sdr.i_add, CW.isCyclic.add_right]
        smul_left := fun c x y => by rw [sdr.i_smul, CW.isCyclic.smul_left]
        smul_right := fun c x y => by rw [sdr.i_smul, CW.isCyclic.smul_right]
        antisymm := fun dx x dy y hx hy =>
          CW.isCyclic.antisymm dx (sdr.i x) dy (sdr.i y) (sdr.i_homog dx x hx) (sdr.i_homog dy y hy)
        nondeg := hnondeg
        cyclic := OMA.P_mo_336749.bV_cyclic CW dV sdr }
  · exact OMA.P_mo_336749.isCyclic_F CW dV sdr




