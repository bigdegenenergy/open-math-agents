import OMAStatements.S_mo_462348
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

open OMA.S_mo_462348

namespace OMA.P_mo_462348

/-! Part 1: Weyl word length, action, and inversion set -/

private lemma ascPrefix_length (n m : ℕ) (h : m ≤ n + 1) :
    (ascPrefix n m h).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ascPrefix, ih]

private lemma weylWord_length (n : ℕ) : (weylWord n).length = 2 * n + 1 := by
  simp [weylWord, ascPrefix_length]
  omega

private lemma applyWord_append {n : ℕ} (xs ys : List (Fin (n + 1))) (v : Fin (n + 1) → ℤ) :
    applyWord (xs ++ ys) v = applyWord xs (applyWord ys v) := by
  induction xs with
  | nil => rfl
  | cons k ks ih => simp [applyWord, ih]

private lemma simpleRefl_swap {n : ℕ} (k : Fin (n + 1)) (hk : k.val < n)
    (v : Fin (n + 1) → ℤ) (a : Fin (n + 1)) :
    simpleRefl k v a =
      if a.val = k.val then v ⟨k.val + 1, by omega⟩
      else if a.val = k.val + 1 then v k
      else v a := by
  simp only [simpleRefl, hk, dite_true]
  by_cases h1 : a = k
  · subst h1; simp
  · have h1v : a.val ≠ k.val := fun h => h1 (Fin.ext h)
    by_cases h2 : a = ⟨k.val + 1, by omega⟩
    · subst h2; simp [h1, h1v]
    · have h2v : a.val ≠ k.val + 1 := fun h => h2 (Fin.ext h)
      simp [h1, h2, h1v, h2v]

private lemma simpleRefl_last {n : ℕ} (v : Fin (n + 1) → ℤ) (a : Fin (n + 1)) :
    simpleRefl (Fin.last n) v a = if a = Fin.last n then -v (Fin.last n) else v a := by
  simp [simpleRefl]

private lemma applyWord_ascPrefix_reverse (n m : ℕ) (hm : m ≤ n) (h : m ≤ n + 1)
    (v : Fin (n + 1) → ℤ) (a : Fin (n + 1)) :
    applyWord (ascPrefix n m h).reverse v a =
      if hlt : a.val < m then v ⟨a.val + 1, by omega⟩
      else if a.val = m then v 0
      else v a := by
  induction m generalizing a with
  | zero =>
    simp only [ascPrefix, List.reverse_nil, applyWord]
    by_cases ha : a.val = 0
    · have ha0 : a = 0 := Fin.ext ha
      subst ha0; simp
    · simp [ha]
  | succ m ih =>
    simp only [ascPrefix, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, applyWord]
    have hm' : m < n := by omega
    rw [simpleRefl_swap ⟨m, h⟩ hm']
    have ihm := fun b => ih (by omega) (by omega) b
    by_cases ha1 : a.val = m
    · rw [if_pos ha1, ihm ⟨m + 1, by omega⟩]
      have h1 : ¬ (m + 1 < m) := by omega
      have h2 : m + 1 ≠ m := by omega
      simp [ha1, h1, h2]
    · by_cases ha2 : a.val = m + 1
      · rw [if_neg ha1, if_pos ha2, ihm ⟨m, h⟩]
        simp [ha2]
      · rw [if_neg ha1, if_neg ha2, ihm a]
        by_cases hlt : a.val < m
        · have hlt' : a.val < m + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ (a.val < m + 1) := by omega
          have hne : a.val ≠ m := ha1
          simp [hlt, hlt', hne, ha2]

private lemma applyWord_ascPrefix (n m : ℕ) (hm : m ≤ n) (h : m ≤ n + 1)
    (v : Fin (n + 1) → ℤ) (a : Fin (n + 1)) :
    applyWord (ascPrefix n m h) v a =
      if a.val = 0 then v ⟨m, by omega⟩
      else if hle : a.val ≤ m then v ⟨a.val - 1, by omega⟩
      else v a := by
  induction m generalizing v a with
  | zero =>
    simp only [ascPrefix, applyWord]
    by_cases ha : a.val = 0
    · have ha0 : a = 0 := Fin.ext ha
      subst ha0; simp
    · simp [ha]
  | succ m ih =>
    simp only [ascPrefix]
    rw [applyWord_append]
    have hm' : m < n := by omega
    have ihv := ih (by omega) (by omega) (applyWord [⟨m, h⟩] v) a
    rw [ihv]
    have hstep : ∀ b : Fin (n + 1),
        applyWord [⟨m, h⟩] v b =
          if b.val = m then v ⟨m + 1, by omega⟩
          else if b.val = m + 1 then v ⟨m, by omega⟩
          else v b := by
      intro b
      simp only [applyWord]
      exact simpleRefl_swap ⟨m, h⟩ hm' v b
    by_cases ha0 : a.val = 0
    · simp only [ha0, ↓reduceIte]
      rw [hstep ⟨m, by omega⟩]
      simp
    · simp only [ha0, ↓reduceIte]
      by_cases hale : a.val ≤ m
      · have hale' : a.val ≤ m + 1 := by omega
        simp only [hale, hale', ↓reduceDIte]
        rw [hstep ⟨a.val - 1, by omega⟩]
        have hne1 : a.val - 1 ≠ m := by omega
        have hne2 : a.val - 1 ≠ m + 1 := by omega
        simp [hne1, hne2]
      · simp only [hale, ↓reduceDIte]
        by_cases ham1 : a.val = m + 1
        · have hale' : a.val ≤ m + 1 := by omega
          simp only [hale', ↓reduceDIte]
          rw [hstep a, if_neg (by omega), if_pos ham1]
          congr 1; apply Fin.ext; simp; omega
        · have hale' : ¬ (a.val ≤ m + 1) := by omega
          simp only [hale', ↓reduceDIte]
          rw [hstep a, if_neg (by omega), if_neg ham1]

private lemma applyWord_weylWord (n : ℕ) (v : Fin (n + 1) → ℤ) :
    applyWord (weylWord n) v 0 = -v 0 ∧
    ∀ a : Fin (n + 1), a ≠ 0 → applyWord (weylWord n) v a = v a := by
  have hrev := applyWord_ascPrefix_reverse n n (le_refl n) (by omega) v
  have hmid : ∀ b : Fin (n + 1),
      applyWord (Fin.last n :: (ascPrefix n n (by omega)).reverse) v b =
        if hb : b = Fin.last n then -v 0
        else v ⟨b.val + 1, by have := b.isLt; have hne : b.val ≠ n := fun h => hb (Fin.ext h); omega⟩ := by
    intro b
    simp only [applyWord]
    rw [simpleRefl_last]
    by_cases hb : b = Fin.last n
    · subst hb
      rw [if_pos rfl, dif_pos rfl, hrev (Fin.last n)]
      simp
    · rw [if_neg hb, dif_neg hb, hrev b]
      have hlt : b.val < n := by
        have := b.isLt
        have : b.val ≠ n := fun h => hb (Fin.ext h)
        omega
      simp [hlt]
  have hweyl : ∀ a : Fin (n + 1),
      applyWord (weylWord n) v a =
        applyWord (ascPrefix n n (by omega))
          (applyWord (Fin.last n :: (ascPrefix n n (by omega)).reverse) v) a := by
    intro a
    simp only [weylWord, List.append_assoc, List.singleton_append]
    rw [applyWord_append]
  constructor
  · rw [hweyl 0, applyWord_ascPrefix n n (le_refl n) (by omega)]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte]
    rw [hmid ⟨n, by omega⟩]
    have hlast : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
    simp [hlast]
  · intro a ha
    rw [hweyl a, applyWord_ascPrefix n n (le_refl n) (by omega)]
    have ha0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
    have hale : a.val ≤ n := Nat.lt_succ_iff.mp a.isLt
    simp only [ha0, ↓reduceIte, hale, ↓reduceDIte]
    rw [hmid ⟨a.val - 1, by omega⟩]
    have hne : (⟨a.val - 1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
      intro h
      have := congrArg Fin.val h
      simp [Fin.last] at this
      omega
    rw [dif_neg hne]
    congr 1; apply Fin.ext; simp; omega

private lemma convexRoot_of_lt {n : ℕ} {x : Fin (2 * n + 1)} (hx : x.val < n) :
    convexRoot n x = fun a => rootBasis 0 a - rootBasis ⟨x.val + 1, by omega⟩ a := by
  unfold convexRoot; simp [hx]

private lemma convexRoot_of_eq {n : ℕ} {x : Fin (2 * n + 1)} (hx : x.val = n) :
    convexRoot n x = rootBasis 0 := by
  have hx1 : ¬ (x.val < n) := by omega
  unfold convexRoot; simp [hx1, hx]

private lemma convexRoot_of_gt {n : ℕ} {x : Fin (2 * n + 1)} (hx : n < x.val) :
    convexRoot n x = fun a => rootBasis 0 a + rootBasis ⟨2 * n + 1 - x.val, by omega⟩ a := by
  have hx1 : ¬ (x.val < n) := by omega
  have hx2 : x.val ≠ n := by omega
  unfold convexRoot; simp [hx1, hx2]

private lemma isPosRootB_convexRoot (n : ℕ) (r : Fin (2 * n + 1)) :
    isPosRootB (convexRoot n r) := by
  unfold isPosRootB
  by_cases h1 : r.val < n
  · rw [convexRoot_of_lt h1]
    right
    refine ⟨0, ⟨r.val + 1, by omega⟩, ?_, Or.inl rfl⟩
    simp [Fin.lt_def]
  · by_cases h2 : r.val = n
    · rw [convexRoot_of_eq h2]
      left
      exact ⟨0, rfl⟩
    · have h3 : n < r.val := by omega
      rw [convexRoot_of_gt h3]
      right
      refine ⟨0, ⟨2 * n + 1 - r.val, by omega⟩, ?_, Or.inr rfl⟩
      simp only [Fin.lt_def, Fin.val_zero]
      have hr_lt : r.val < 2 * n + 1 := r.isLt
      omega

private lemma applyWord_convexRoot (n : ℕ) (r : Fin (2 * n + 1)) :
    applyWord (weylWord n) (convexRoot n r) =
      negRoot (convexRoot n ⟨2 * n - r.val, by omega⟩) := by
  funext a
  have hr_lt : r.val < 2 * n + 1 := r.isLt
  have hact := applyWord_weylWord n (convexRoot n r)
  have h0 : ∀ x : Fin (2 * n + 1), convexRoot n x 0 = 1 := by
    intro x
    have hx_lt : x.val < 2 * n + 1 := x.isLt
    by_cases hx1 : x.val < n
    · rw [convexRoot_of_lt hx1]
      have hne : (0 : Fin (n + 1)) ≠ ⟨x.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [rootBasis, hne]
    · by_cases hx2 : x.val = n
      · rw [convexRoot_of_eq hx2]
        simp [rootBasis]
      · rw [convexRoot_of_gt (by omega)]
        have hne : (0 : Fin (n + 1)) ≠ ⟨2 * n + 1 - x.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [rootBasis, hne]
  by_cases ha : a = 0
  · subst ha
    rw [hact.1, negRoot, h0 r, h0 ⟨2 * n - r.val, by omega⟩]
  · rw [hact.2 a ha, negRoot]
    by_cases h1 : r.val < n
    · have h3' : n < (⟨2 * n - r.val, by omega⟩ : Fin (2 * n + 1)).val := by simp; omega
      rw [convexRoot_of_lt h1, convexRoot_of_gt h3']
      simp only [rootBasis, if_neg ha]
      have heq : (⟨2 * n + 1 - (⟨2 * n - r.val, by omega⟩ : Fin (2 * n + 1)).val, by omega⟩ : Fin (n + 1)) =
          ⟨r.val + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [heq]
      split_ifs <;> abel
    · by_cases h2 : r.val = n
      · have h2' : (⟨2 * n - r.val, by omega⟩ : Fin (2 * n + 1)).val = n := by simp; omega
        rw [convexRoot_of_eq h2, convexRoot_of_eq h2']
        simp [rootBasis, ha]
      · have h3 : n < r.val := by omega
        have h1' : (⟨2 * n - r.val, by omega⟩ : Fin (2 * n + 1)).val < n := by simp; omega
        rw [convexRoot_of_gt h3, convexRoot_of_lt h1']
        simp only [rootBasis, if_neg ha]
        have heq : (⟨(⟨2 * n - r.val, by omega⟩ : Fin (2 * n + 1)).val + 1, by omega⟩ : Fin (n + 1)) =
            ⟨2 * n + 1 - r.val, by omega⟩ := Fin.ext (by simp; omega)
        rw [heq]
        split_ifs <;> abel

private lemma isPosRootB_props {n : ℕ} {v : Fin (n + 1) → ℤ} (hv : isPosRootB v) :
    (∃ c : Fin (n + 1), v c = 1) ∧
    (∀ c : Fin (n + 1), v c = -1 → ∃ d : Fin (n + 1), d < c ∧ v d = 1) := by
  rcases hv with ⟨a, rfl⟩ | ⟨a, b, hab, rfl | rfl⟩
  · constructor
    · exact ⟨a, by simp [rootBasis]⟩
    · intro c hc
      simp only [rootBasis] at hc
      split_ifs at hc <;> omega
  · have hne : a ≠ b := ne_of_lt hab
    constructor
    · exact ⟨a, by simp [rootBasis, hne]⟩
    · intro c hc
      by_cases hca : c = a
      · subst hca; simp [rootBasis, hne] at hc
      · by_cases hcb : c = b
        · subst hcb
          exact ⟨a, hab, by simp [rootBasis, hne]⟩
        · simp [rootBasis, hca, hcb] at hc
  · have hne : a ≠ b := ne_of_lt hab
    constructor
    · exact ⟨a, by simp [rootBasis, hne]⟩
    · intro c hc
      simp only [rootBasis] at hc
      split_ifs at hc <;> omega

private lemma invSet_converse (n : ℕ) (γ : Fin (n + 1) → ℤ)
    (hγ : isPosRootB γ) (hneg : isPosRootB (negRoot (applyWord (weylWord n) γ))) :
    ∃ r : Fin (2 * n + 1), γ = convexRoot n r := by
  have hact := applyWord_weylWord n γ
  have hprops := isPosRootB_props hneg
  have hzero : γ 0 ≠ 0 := by
    intro h0
    have hfix : negRoot (applyWord (weylWord n) γ) = negRoot γ := by
      funext c
      by_cases hc : c = 0
      · subst hc; simp [negRoot, hact.1, h0]
      · simp [negRoot, hact.2 c hc]
    rw [hfix] at hprops
    rcases hγ with ⟨a, rfl⟩ | ⟨a, b, hab, rfl | rfl⟩
    · rcases hprops.1 with ⟨c, hc⟩
      simp only [negRoot, rootBasis] at hc
      split_ifs at hc <;> omega
    · have ha0 : a ≠ 0 := by
        intro ha; subst ha; simp [rootBasis, ne_of_lt hab] at h0
      have hne : a ≠ b := ne_of_lt hab
      have hneg1 : negRoot (fun c => rootBasis a c - rootBasis b c) a = -1 := by
        simp [negRoot, rootBasis, hne]
      rcases hprops.2 a hneg1 with ⟨d, hda, hd1⟩
      have hdb : d ≠ b := ne_of_lt (lt_trans hda hab)
      have hda' : d ≠ a := ne_of_lt hda
      simp [negRoot, rootBasis, hda', hdb] at hd1
    · rcases hprops.1 with ⟨c, hc⟩
      simp only [negRoot, rootBasis] at hc
      split_ifs at hc <;> omega
  rcases hγ with ⟨a, rfl⟩ | ⟨a, b, hab, rfl | rfl⟩
  · have ha0 : a = 0 := by
      by_contra h
      simp [rootBasis, Ne.symm h] at hzero
    subst ha0
    refine ⟨⟨n, by omega⟩, ?_⟩
    simp [convexRoot]
  · have ha0 : a = 0 := by
      by_contra h
      have hb0 : 0 ≠ b := by
        intro hb; rw [← hb] at hab; exact absurd hab (Fin.not_lt_zero _)
      simp [rootBasis, Ne.symm h, hb0] at hzero
    subst ha0
    have hbpos : 0 < b.val := hab
    refine ⟨⟨b.val - 1, by omega⟩, ?_⟩
    have hlt : b.val - 1 < n := by omega
    simp only [convexRoot, hlt, ↓reduceDIte]
    have hb_eq : (⟨b.val - 1 + 1, by omega⟩ : Fin (n + 1)) = b :=
      Fin.ext (by have := b.isLt; simp; omega)
    rw [hb_eq]
  · have ha0 : a = 0 := by
      by_contra h
      have hb0 : 0 ≠ b := by
        intro hb; rw [← hb] at hab; exact absurd hab (Fin.not_lt_zero _)
      simp [rootBasis, Ne.symm h, hb0] at hzero
    subst ha0
    have hbpos : 0 < b.val := hab
    refine ⟨⟨2 * n + 1 - b.val, by omega⟩, ?_⟩
    have h1 : ¬ (2 * n + 1 - b.val < n) := by omega
    have h2 : 2 * n + 1 - b.val ≠ n := by omega
    simp only [convexRoot, h1, ↓reduceDIte, h2]
    have hb_eq : (⟨2 * n + 1 - (2 * n + 1 - b.val), by omega⟩ : Fin (n + 1)) = b :=
      Fin.ext (by have := b.isLt; simp; omega)
    rw [hb_eq]

/-! Part 2: Inner products and Levendorskii-Soibelman support classification -/

private lemma rootInner_rootBasis_left {n : ℕ} (b : Fin (n + 1)) (v : Fin (n + 1) → ℤ) :
    rootInner (rootBasis b) v = v b := by
  simp [rootInner, rootBasis]

private lemma rootInner_rootBasis_right {n : ℕ} (u : Fin (n + 1) → ℤ) (b : Fin (n + 1)) :
    rootInner u (rootBasis b) = u b := by
  simp [rootInner, rootBasis]

private lemma rootInner_add_left {n : ℕ} (u₁ u₂ v : Fin (n + 1) → ℤ) :
    rootInner (fun a => u₁ a + u₂ a) v = rootInner u₁ v + rootInner u₂ v := by
  simp [rootInner, add_mul, Finset.sum_add_distrib]

private lemma rootInner_sub_left {n : ℕ} (u₁ u₂ v : Fin (n + 1) → ℤ) :
    rootInner (fun a => u₁ a - u₂ a) v = rootInner u₁ v - rootInner u₂ v := by
  simp [rootInner, sub_mul, Finset.sum_sub_distrib]

private lemma rootInner_add_right {n : ℕ} (u v₁ v₂ : Fin (n + 1) → ℤ) :
    rootInner u (fun a => v₁ a + v₂ a) = rootInner u v₁ + rootInner u v₂ := by
  simp [rootInner, mul_add, Finset.sum_add_distrib]

private lemma rootInner_sub_right {n : ℕ} (u v₁ v₂ : Fin (n + 1) → ℤ) :
    rootInner u (fun a => v₁ a - v₂ a) = rootInner u v₁ - rootInner u v₂ := by
  simp [rootInner, mul_sub, Finset.sum_sub_distrib]

private lemma rootBasis_apply {n : ℕ} (a b : Fin (n + 1)) :
    rootBasis a b = if b = a then 1 else 0 := rfl

private lemma convexRoot_add_opp (n : ℕ) (r s : Fin (2 * n + 1)) (hrs : r < s)
    (hsum : r.val + s.val = 2 * n) :
    rootInner (convexRoot n r) (convexRoot n s) = 0 ∧
    (fun a => convexRoot n r a + convexRoot n s a) =
      (fun a => 2 * rootBasis (0 : Fin (n + 1)) a) := by
  have hrs_val : r.val < s.val := hrs
  have hr : r.val < n := by omega
  have hs : n < s.val := by omega
  have hidx : (⟨2 * n + 1 - s.val, by omega⟩ : Fin (n + 1)) = ⟨r.val + 1, by omega⟩ :=
    Fin.ext (by simp; omega)
  constructor
  · rw [convexRoot_of_lt hr, convexRoot_of_gt hs, hidx,
      rootInner_sub_left, rootInner_add_right, rootInner_add_right,
      rootInner_rootBasis_left, rootInner_rootBasis_left,
      rootInner_rootBasis_left, rootInner_rootBasis_left]
    simp only [rootBasis]
    have hne : (⟨r.val + 1, by omega⟩ : Fin (n + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this
    simp [hne, hne.symm]
  · funext a
    rw [convexRoot_of_lt hr, convexRoot_of_gt hs, hidx]
    simp only [two_mul]
    abel

private lemma convexRoot_inner_ne (n : ℕ) (r s : Fin (2 * n + 1)) (hrs : r < s)
    (hne : r.val + s.val ≠ 2 * n) :
    rootInner (convexRoot n r) (convexRoot n s) = 1 := by
  have hs_lt : s.val < 2 * n + 1 := s.isLt
  have hr_lt : r.val < 2 * n + 1 := r.isLt
  have hrs_val : r.val < s.val := hrs
  have hne0 : ∀ (m : ℕ) (hm : m < n + 1) (hm0 : m ≠ 0),
      (⟨m, hm⟩ : Fin (n + 1)) ≠ 0 := by
    intro m hm hm0 h
    exact hm0 (congrArg Fin.val h)
  by_cases hr1 : r.val < n
  · rw [convexRoot_of_lt hr1, rootInner_sub_left, rootInner_rootBasis_left,
      rootInner_rootBasis_left]
    by_cases hs1 : s.val < n
    · rw [convexRoot_of_lt hs1]
      simp only [rootBasis]
      have h1 := hne0 (s.val + 1) (by omega) (by omega)
      have h2 := hne0 (r.val + 1) (by omega) (by omega)
      have h12 : (⟨r.val + 1, by omega⟩ : Fin (n + 1)) ≠ ⟨s.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [h1.symm, h2, h12]
    · by_cases hs2 : s.val = n
      · rw [convexRoot_of_eq hs2]
        simp only [rootBasis]
        have h2 := hne0 (r.val + 1) (by omega) (by omega)
        simp [h2]
      · have hs3 : n < s.val := by omega
        rw [convexRoot_of_gt hs3]
        simp only [rootBasis]
        have h1 := hne0 (2 * n + 1 - s.val) (by omega) (by omega)
        have h2 := hne0 (r.val + 1) (by omega) (by omega)
        have h12 : (⟨r.val + 1, by omega⟩ : Fin (n + 1)) ≠
            ⟨2 * n + 1 - s.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [h1.symm, h2, h12]
  · by_cases hr2 : r.val = n
    · have hs3 : n < s.val := by omega
      rw [convexRoot_of_eq hr2, convexRoot_of_gt hs3, rootInner_rootBasis_left]
      simp only [rootBasis]
      have h1 := hne0 (2 * n + 1 - s.val) (by omega) (by omega)
      simp [h1.symm]
    · have hr3 : n < r.val := by omega
      have hs3 : n < s.val := by omega
      rw [convexRoot_of_gt hr3, convexRoot_of_gt hs3, rootInner_add_left,
        rootInner_rootBasis_left, rootInner_rootBasis_left]
      simp only [rootBasis]
      have h1 := hne0 (2 * n + 1 - s.val) (by omega) (by omega)
      have h2 := hne0 (2 * n + 1 - r.val) (by omega) (by omega)
      have h12 : (⟨2 * n + 1 - r.val, by omega⟩ : Fin (n + 1)) ≠
          ⟨2 * n + 1 - s.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [h1.symm, h2, h12]

private lemma convexRoot_lt_ne0 {n : ℕ} {x : Fin (2 * n + 1)} (hx : x.val < n)
    {a : Fin (n + 1)} (ha : a ≠ 0) :
    convexRoot n x a = if a.val = x.val + 1 then -1 else 0 := by
  unfold convexRoot rootBasis
  simp only [hx, ↓reduceDIte, ha, ↓reduceIte]
  by_cases hax : a.val = x.val + 1
  · have ha_eq : a = ⟨x.val + 1, by omega⟩ := Fin.ext hax
    simp [ha_eq]
  · have ha_ne : a ≠ ⟨x.val + 1, by omega⟩ := fun h => hax (congrArg Fin.val h)
    simp [hax, ha_ne]

private lemma convexRoot_eq_ne0 {n : ℕ} {x : Fin (2 * n + 1)} (hx : x.val = n)
    {a : Fin (n + 1)} (ha : a ≠ 0) :
    convexRoot n x a = 0 := by
  have hx1 : ¬ (x.val < n) := by omega
  unfold convexRoot rootBasis
  simp [hx, ha]

private lemma convexRoot_gt_ne0 {n : ℕ} {x : Fin (2 * n + 1)} (hx : n < x.val)
    {a : Fin (n + 1)} (ha : a ≠ 0) :
    convexRoot n x a = if a.val = 2 * n + 1 - x.val then 1 else 0 := by
  have hx1 : ¬ (x.val < n) := by omega
  have hx2 : x.val ≠ n := by omega
  unfold convexRoot rootBasis
  simp only [hx1, ↓reduceDIte, hx2, ha, ↓reduceIte]
  by_cases hax : a.val = 2 * n + 1 - x.val
  · have ha_eq : a = ⟨2 * n + 1 - x.val, by omega⟩ := Fin.ext hax
    simp [ha_eq]
  · have ha_ne : a ≠ ⟨2 * n + 1 - x.val, by omega⟩ := fun h => hax (congrArg Fin.val h)
    simp [hax, ha_ne]

private lemma convexRoot_ge_zero_of_ge {n : ℕ} {x : Fin (2 * n + 1)} (hx : n ≤ x.val)
    {a : Fin (n + 1)} (ha : a ≠ 0) :
    0 ≤ convexRoot n x a := by
  by_cases hx2 : x.val = n
  · rw [convexRoot_eq_ne0 hx2 ha]
  · rw [convexRoot_gt_ne0 (by omega) ha]
    split_ifs <;> omega

private lemma convexRoot_le_zero_of_le {n : ℕ} {x : Fin (2 * n + 1)} (hx : x.val ≤ n)
    {a : Fin (n + 1)} (ha : a ≠ 0) :
    convexRoot n x a ≤ 0 := by
  by_cases hx1 : x.val < n
  · rw [convexRoot_lt_ne0 hx1 ha]
    split_ifs <;> omega
  · rw [convexRoot_eq_ne0 (by omega) ha]

private lemma convexRoot_support (n : ℕ) (r s u v : Fin (2 * n + 1))
    (hrs : r < s) (hru : r < u) (huv : u ≤ v) (hvs : v < s) :
    (fun a => convexRoot n u a + convexRoot n v a) =
      (fun a => convexRoot n r a + convexRoot n s a) ↔
    r.val + s.val = 2 * n ∧ u.val + v.val = 2 * n := by
  constructor
  · intro heq
    by_cases hrs_sum : r.val + s.val = 2 * n
    · refine ⟨hrs_sum, ?_⟩
      have hzero : ∀ a : Fin (n + 1), a ≠ 0 →
          convexRoot n u a + convexRoot n v a = 0 := by
        intro a ha
        have h1 := congrFun heq a
        have h2 := (convexRoot_add_opp n r s hrs hrs_sum).2
        have h3 := congrFun h2 a
        rw [h1, h3, rootBasis_apply, if_neg ha, mul_zero]
      by_cases hu1 : u.val < n
      · let a : Fin (n + 1) := ⟨u.val + 1, by omega⟩
        have ha_val : a.val = u.val + 1 := rfl
        have ha : a ≠ 0 := by intro h; have := congrArg Fin.val h; simp [ha_val] at this
        have hza := hzero a ha
        rw [convexRoot_lt_ne0 hu1 ha, if_pos ha_val] at hza
        by_cases hv1 : v.val < n
        · rw [convexRoot_lt_ne0 hv1 ha] at hza
          split_ifs at hza <;> omega
        · by_cases hv2 : v.val = n
          · rw [convexRoot_eq_ne0 hv2 ha] at hza; omega
          · rw [convexRoot_gt_ne0 (by omega) ha] at hza
            split_ifs at hza with hav
            · omega
            · omega
      · by_cases hu2 : u.val = n
        · by_cases hv1 : v.val < n
          · omega
          · by_cases hv2 : v.val = n
            · omega
            · let a : Fin (n + 1) := ⟨2 * n + 1 - v.val, by omega⟩
              have ha_val : a.val = 2 * n + 1 - v.val := rfl
              have ha : a ≠ 0 := by intro h; have := congrArg Fin.val h; simp [ha_val] at this; omega
              have hza := hzero a ha
              rw [convexRoot_eq_ne0 hu2 ha, convexRoot_gt_ne0 (by omega) ha, if_pos ha_val] at hza
              omega
        · let a : Fin (n + 1) := ⟨2 * n + 1 - u.val, by omega⟩
          have ha_val : a.val = 2 * n + 1 - u.val := rfl
          have ha : a ≠ 0 := by intro h; have := congrArg Fin.val h; simp [ha_val] at this; omega
          have hza := hzero a ha
          have hv_ge : 0 ≤ convexRoot n v a := convexRoot_ge_zero_of_ge (by omega) ha
          rw [convexRoot_gt_ne0 (by omega) ha, if_pos ha_val] at hza
          omega
    · exfalso
      by_cases hr1 : r.val < n
      · let a : Fin (n + 1) := ⟨r.val + 1, by omega⟩
        have ha_val : a.val = r.val + 1 := rfl
        have ha : a ≠ 0 := by intro h; have := congrArg Fin.val h; simp [ha_val] at this
        have heqa := congrFun heq a
        have hra : convexRoot n r a = -1 := by
          rw [convexRoot_lt_ne0 hr1 ha, if_pos ha_val]
        have hsa : convexRoot n s a = 0 := by
          by_cases hs1 : s.val < n
          · rw [convexRoot_lt_ne0 hs1 ha, if_neg (by omega)]
          · by_cases hs2 : s.val = n
            · exact convexRoot_eq_ne0 hs2 ha
            · rw [convexRoot_gt_ne0 (by omega) ha, if_neg (by omega)]
        have hua : 0 ≤ convexRoot n u a := by
          by_cases hu1 : u.val < n
          · rw [convexRoot_lt_ne0 hu1 ha, if_neg (by omega)]
          · exact convexRoot_ge_zero_of_ge (by omega) ha
        have hva : 0 ≤ convexRoot n v a := by
          by_cases hv1 : v.val < n
          · rw [convexRoot_lt_ne0 hv1 ha, if_neg (by omega)]
          · exact convexRoot_ge_zero_of_ge (by omega) ha
        omega
      · have hs_gt : n < s.val := by omega
        let a : Fin (n + 1) := ⟨2 * n + 1 - s.val, by omega⟩
        have ha_val : a.val = 2 * n + 1 - s.val := rfl
        have ha : a ≠ 0 := by intro h; have := congrArg Fin.val h; simp [ha_val] at this; omega
        have heqa := congrFun heq a
        have hra : convexRoot n r a = 0 := by
          by_cases hr2 : r.val = n
          · exact convexRoot_eq_ne0 hr2 ha
          · rw [convexRoot_gt_ne0 (by omega) ha, if_neg (by omega)]
        have hsa : convexRoot n s a = 1 := by
          rw [convexRoot_gt_ne0 hs_gt ha, if_pos ha_val]
        have hua : convexRoot n u a ≤ 0 := by
          by_cases hu1 : u.val ≤ n
          · exact convexRoot_le_zero_of_le hu1 ha
          · rw [convexRoot_gt_ne0 (by omega) ha, if_neg (by omega)]
        have hva : convexRoot n v a ≤ 0 := by
          by_cases hv1 : v.val ≤ n
          · exact convexRoot_le_zero_of_le hv1 ha
          · rw [convexRoot_gt_ne0 (by omega) ha, if_neg (by omega)]
        omega
  · rintro ⟨hrs_sum, huv_sum⟩
    have hrhs := (convexRoot_add_opp n r s hrs hrs_sum).2
    rw [hrhs]
    by_cases huv_lt : u < v
    · exact (convexRoot_add_opp n u v huv_lt huv_sum).2
    · have huv_eq : u = v := le_antisymm huv (not_lt.mp huv_lt)
      subst huv_eq
      have hu_n : u.val = n := by omega
      funext a
      have hu_not_lt : ¬ (u.val < n) := by omega
      simp [convexRoot, hu_n, two_mul]

/-! Part 3: Exact presentation isomorphism -/

private lemma qInv_mul_q_eq_one {A : Type*} [Ring A] {q qInv : A}
    (hq : isCentralScalar q) (hqqInv : q * qInv = 1) : qInv * q = 1 := by
  rw [← hq qInv, hqqInv]

private lemma isCentralScalar_qInv {A : Type*} [Ring A] {q qInv : A}
    (hq : isCentralScalar q) (hqqInv : q * qInv = 1) : isCentralScalar qInv := by
  intro a
  have h1 : qInv * q = 1 := qInv_mul_q_eq_one hq hqqInv
  calc qInv * a = qInv * a * (q * qInv) := by rw [hqqInv, mul_one]
    _ = qInv * (a * q) * qInv := by simp only [mul_assoc]
    _ = qInv * (q * a) * qInv := by rw [hq a]
    _ = (qInv * q) * a * qInv := by simp only [mul_assoc]
    _ = a * qInv := by rw [h1, one_mul]

private lemma mul_qInv_iff_q_mul {A : Type*} [Ring A] {q qInv : A}
    (hq : isCentralScalar q) (hqqInv : q * qInv = 1) (a b : A) :
    a = qInv * b ↔ q * a = b := by
  have h1 : qInv * q = 1 := qInv_mul_q_eq_one hq hqqInv
  constructor
  · intro h
    rw [h, ← mul_assoc, hqqInv, one_mul]
  · intro h
    rw [← h, ← mul_assoc, h1, one_mul]

private lemma eucToSchubert_lt {A : Type*} {n : ℕ} (z0 : A) (x y : Fin n → A)
    (r : Fin (2 * n + 1)) (hr : r.val < n) :
    eucToSchubert z0 x y r = y ⟨n - 1 - r.val, by omega⟩ := by
  simp [eucToSchubert, hr]

private lemma eucToSchubert_eq {A : Type*} {n : ℕ} (z0 : A) (x y : Fin n → A)
    (r : Fin (2 * n + 1)) (hr : r.val = n) :
    eucToSchubert z0 x y r = z0 := by
  have hr1 : ¬ (r.val < n) := by omega
  simp [eucToSchubert, hr]

private lemma eucToSchubert_gt {A : Type*} {n : ℕ} (z0 : A) (x y : Fin n → A)
    (r : Fin (2 * n + 1)) (hr : n < r.val) :
    eucToSchubert z0 x y r = x ⟨r.val - (n + 1), by omega⟩ := by
  have hr1 : ¬ (r.val < n) := by omega
  have hr2 : r.val ≠ n := by omega
  simp [eucToSchubert, hr1, hr2]

private lemma sum_euc_eq_sum_schubert {A : Type*} [Ring A] {n : ℕ}
    (z0 : A) (x y : Fin n → A) (r : Fin (2 * n + 1)) (hr : r.val < n) :
    (∑ l : Fin n, if l < ⟨n - 1 - r.val, by omega⟩ then y l * x l else 0) =
    (∑ u : Fin (2 * n + 1),
      if hu : r.val < u.val ∧ u.val < n then
        eucToSchubert z0 x y u * eucToSchubert z0 x y ⟨2 * n - u.val, by omega⟩
      else 0) := by
  let i : Fin n := ⟨n - 1 - r.val, by omega⟩
  have hi : i.val = n - 1 - r.val := rfl
  rw [← Finset.sum_filter (p := fun l : Fin n => l < i)]
  have hrhs :
      (∑ u : Fin (2 * n + 1),
        if _hu : r.val < u.val ∧ u.val < n then
          eucToSchubert z0 x y u * eucToSchubert z0 x y ⟨2 * n - u.val, by omega⟩
        else 0) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * n + 1) => r.val < u.val ∧ u.val < n),
        eucToSchubert z0 x y u * eucToSchubert z0 x y ⟨2 * n - u.val, by omega⟩ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro u _
    split_ifs <;> rfl
  rw [hrhs]
  refine Finset.sum_nbij'
    (fun l : Fin n => (⟨n - 1 - l.val, by omega⟩ : Fin (2 * n + 1)))
    (fun u : Fin (2 * n + 1) => (⟨n - 1 - u.val, by omega⟩ : Fin n))
    ?_ ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hl ⊢
    rw [hi] at hl
    have hl_lt : l.val < n := l.isLt
    omega
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hu ⊢
    rw [hi]
    omega
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    apply Fin.ext; simp; omega
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    apply Fin.ext; simp; omega
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    have hu1 : (⟨n - 1 - l.val, by omega⟩ : Fin (2 * n + 1)).val < n := by simp; omega
    have hu2 : n < (⟨2 * n - (n - 1 - l.val), by omega⟩ : Fin (2 * n + 1)).val := by
      simp; omega
    rw [eucToSchubert_lt z0 x y _ hu1, eucToSchubert_gt z0 x y _ hu2]
    congr 1
    · congr 1; apply Fin.ext; simp; omega
    · congr 1; apply Fin.ext; simp; omega

private lemma eucToSchubert_left {A : Type*} {n : ℕ} (z0 : A) (x y : Fin n → A)
    (i : Fin n) :
    eucToSchubert z0 x y ⟨n - 1 - i.val, by omega⟩ = y i := by
  rw [eucToSchubert_lt z0 x y _ (by simp; omega)]
  congr 1; apply Fin.ext; simp; omega

private lemma eucToSchubert_mid {A : Type*} {n : ℕ} (z0 : A) (x y : Fin n → A) :
    eucToSchubert z0 x y ⟨n, by omega⟩ = z0 :=
  eucToSchubert_eq z0 x y _ rfl

private lemma eucToSchubert_right {A : Type*} {n : ℕ} (z0 : A) (x y : Fin n → A)
    (i : Fin n) :
    eucToSchubert z0 x y ⟨n + 1 + i.val, by omega⟩ = x i := by
  rw [eucToSchubert_gt z0 x y _ (by simp; omega)]
  congr 1; apply Fin.ext; simp

private lemma euc_iff_schubert {A : Type*} [Ring A] {n : ℕ}
    (q qInv lam : A) (hq : isCentralScalar q) (hqqInv : q * qInv = 1)
    (z0 : A) (x y : Fin n → A) :
    satisfiesOddQuantumEuclidean q qInv lam z0 x y ↔
    satisfiesSchubertCellB qInv lam (eucToSchubert z0 x y) := by
  constructor
  · rintro ⟨hzx, hzy, hyy, hxy, hxx, hcomm⟩
    constructor
    · intro r s hrs hne
      by_cases hs1 : s.val < n
      · have hr1 : r.val < n := by omega
        rw [eucToSchubert_lt z0 x y s hs1, eucToSchubert_lt z0 x y r hr1]
        exact hyy ⟨n - 1 - s.val, by omega⟩ ⟨n - 1 - r.val, by omega⟩
          (by simp only [Fin.lt_def]; omega)
      · by_cases hs2 : s.val = n
        · have hr1 : r.val < n := by omega
          rw [eucToSchubert_eq z0 x y s hs2, eucToSchubert_lt z0 x y r hr1]
          exact hzy ⟨n - 1 - r.val, by omega⟩
        · have hs3 : n < s.val := by omega
          rw [eucToSchubert_gt z0 x y s hs3]
          by_cases hr1 : r.val < n
          · rw [eucToSchubert_lt z0 x y r hr1]
            exact hxy ⟨s.val - (n + 1), by omega⟩ ⟨n - 1 - r.val, by omega⟩
              (by intro h; have := congrArg Fin.val h; simp at this; omega)
          · by_cases hr2 : r.val = n
            · rw [eucToSchubert_eq z0 x y r hr2]
              rw [mul_qInv_iff_q_mul hq hqqInv]
              exact (hzx ⟨s.val - (n + 1), by omega⟩).symm
            · have hr3 : n < r.val := by omega
              rw [eucToSchubert_gt z0 x y r hr3]
              rw [mul_qInv_iff_q_mul hq hqqInv]
              exact (hxx ⟨r.val - (n + 1), by omega⟩ ⟨s.val - (n + 1), by omega⟩
                (by simp only [Fin.lt_def]; omega)).symm
    · intro r hr
      have h2n : n < (⟨2 * n - r.val, by omega⟩ : Fin (2 * n + 1)).val := by simp; omega
      rw [eucToSchubert_gt z0 x y _ h2n, eucToSchubert_lt z0 x y r hr,
        eucToSchubert_eq z0 x y ⟨n, by omega⟩ rfl]
      have hidx : (⟨(⟨2 * n - r.val, by omega⟩ : Fin (2 * n + 1)).val - (n + 1), by omega⟩ : Fin n) =
          ⟨n - 1 - r.val, by omega⟩ := Fin.ext (by simp; omega)
      rw [hidx, ← sum_euc_eq_sum_schubert z0 x y r hr]
      exact hcomm ⟨n - 1 - r.val, by omega⟩
  · rintro ⟨hrel, hcomm⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have h := hrel ⟨n, by omega⟩ ⟨n + 1 + i.val, by omega⟩
        (by simp only [Fin.lt_def]; omega) (by simp; omega)
      rw [eucToSchubert_right z0 x y i, eucToSchubert_mid z0 x y] at h
      exact ((mul_qInv_iff_q_mul hq hqqInv _ _).mp h).symm
    · intro i
      have h := hrel ⟨n - 1 - i.val, by omega⟩ ⟨n, by omega⟩
        (by simp only [Fin.lt_def]; omega) (by simp; omega)
      rw [eucToSchubert_mid z0 x y, eucToSchubert_left z0 x y i] at h
      exact h
    · intro i j hij
      have h := hrel ⟨n - 1 - j.val, by omega⟩ ⟨n - 1 - i.val, by omega⟩
        (by simp only [Fin.lt_def]; omega) (by simp; omega)
      rw [eucToSchubert_left z0 x y i, eucToSchubert_left z0 x y j] at h
      exact h
    · intro i j hij
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have h := hrel ⟨n - 1 - j.val, by omega⟩ ⟨n + 1 + i.val, by omega⟩
        (by simp only [Fin.lt_def]; omega) (by simp; omega)
      rw [eucToSchubert_right z0 x y i, eucToSchubert_left z0 x y j] at h
      exact h
    · intro i j hij
      have h := hrel ⟨n + 1 + i.val, by omega⟩ ⟨n + 1 + j.val, by omega⟩
        (by simp only [Fin.lt_def]; omega) (by simp; omega)
      rw [eucToSchubert_right z0 x y j, eucToSchubert_right z0 x y i] at h
      exact ((mul_qInv_iff_q_mul hq hqqInv _ _).mp h).symm
    · intro i
      let r : Fin (2 * n + 1) := ⟨n - 1 - i.val, by omega⟩
      have hr : r.val < n := by simp [r]; omega
      have h := hcomm r hr
      have hr_eq : (⟨2 * n - r.val, by omega⟩ : Fin (2 * n + 1)) = ⟨n + 1 + i.val, by omega⟩ :=
        Fin.ext (by simp [r]; omega)
      rw [hr_eq, eucToSchubert_right z0 x y i, eucToSchubert_left z0 x y i,
        eucToSchubert_mid z0 x y] at h
      have hsum := sum_euc_eq_sum_schubert z0 x y r hr
      have hi_eq : (⟨n - 1 - r.val, by omega⟩ : Fin n) = i := Fin.ext (by simp [r]; omega)
      rw [hi_eq] at hsum
      rw [← hsum] at h
      exact h

private lemma euc_schubert_left_inv {A : Type*} {n : ℕ} (E : Fin (2 * n + 1) → A) :
    eucToSchubert (schubertToEucZ E) (schubertToEucX E) (schubertToEucY E) = E := by
  funext r
  by_cases h1 : r.val < n
  · rw [eucToSchubert_lt _ _ _ r h1]
    simp only [schubertToEucY]
    congr 1; apply Fin.ext; simp; omega
  · by_cases h2 : r.val = n
    · rw [eucToSchubert_eq _ _ _ r h2]
      simp only [schubertToEucZ]
      congr 1; apply Fin.ext; simp; omega
    · have h3 : n < r.val := by omega
      rw [eucToSchubert_gt _ _ _ r h3]
      simp only [schubertToEucX]
      congr 1; apply Fin.ext; simp; omega

private lemma euc_schubert_right_inv {A : Type*} {n : ℕ} (z0 : A) (x y : Fin n → A) :
    schubertToEucZ (eucToSchubert z0 x y) = z0 ∧
    schubertToEucX (eucToSchubert z0 x y) = x ∧
    schubertToEucY (eucToSchubert z0 x y) = y := by
  refine ⟨?_, ?_, ?_⟩
  · exact eucToSchubert_eq z0 x y _ rfl
  · funext i
    simp only [schubertToEucX]
    rw [eucToSchubert_gt z0 x y _ (by simp; omega)]
    congr 1; apply Fin.ext; simp
  · funext i
    simp only [schubertToEucY]
    rw [eucToSchubert_lt z0 x y _ (by simp; omega)]
    congr 1; apply Fin.ext; simp; omega

/-! Part 4: Centrality of the quantum Euclidean quadratic radius -/

private lemma sum_split_fin {A : Type*} [Ring A] {n : ℕ} (f : Fin n → A) (i : Fin n) :
    (∑ l : Fin n, f l) =
      (∑ l : Fin n, if l < i then f l else 0) + f i +
      (∑ l : Fin n, if i < l then f l else 0) := by
  have hmid : (∑ l : Fin n, if l = i then f l else 0) = f i := by
    simp [Finset.sum_ite_eq']
  rw [← hmid, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro l _
  rcases lt_trichotomy l i with hlt | heq | hgt
  · have h1 : l ≠ i := ne_of_lt hlt
    have h2 : ¬ (i < l) := not_lt.mpr (le_of_lt hlt)
    simp [hlt, h1, h2]
  · subst heq
    simp
  · have h1 : ¬ (l < i) := not_lt.mpr (le_of_lt hgt)
    have h2 : l ≠ i := (ne_of_lt hgt).symm
    simp [h1, h2, hgt]

private lemma isCentralScalar_sub_sq {A : Type*} [Ring A] {qInv : A}
    (hqInv : isCentralScalar qInv) : isCentralScalar (1 - qInv * qInv) := by
  intro a
  calc (1 - qInv * qInv) * a = a - qInv * (qInv * a) := by noncomm_ring
    _ = a - qInv * (a * qInv) := by rw [hqInv a]
    _ = a - (qInv * a) * qInv := by simp only [mul_assoc]
    _ = a - (a * qInv) * qInv := by rw [hqInv a]
    _ = a * (1 - qInv * qInv) := by noncomm_ring

private lemma radius_comm_z0 {A : Type*} [Ring A] {n : ℕ}
    (q qInv lam : A) (z0 : A) (x y : Fin n → A)
    (hq : isCentralScalar q) (hqInv : isCentralScalar qInv) (hlam : isCentralScalar lam)
    (hqqInv : q * qInv = 1)
    (hsat : satisfiesOddQuantumEuclidean q qInv lam z0 x y) :
    z0 * quantumRadius qInv lam z0 x y = quantumRadius qInv lam z0 x y * z0 := by
  rcases hsat with ⟨hzx, hzy, -, -, -, -⟩
  have h1 : qInv * q = 1 := qInv_mul_q_eq_one hq hqqInv
  have h1q : isCentralScalar (1 - qInv * qInv) := isCentralScalar_sub_sq hqInv
  have hterm : ∀ l : Fin n, z0 * (y l * x l) = (y l * x l) * z0 := by
    intro l
    calc z0 * (y l * x l) = (z0 * y l) * x l := by simp only [mul_assoc]
      _ = (qInv * (y l * z0)) * x l := by rw [hzy l]
      _ = qInv * (y l * (z0 * x l)) := by simp only [mul_assoc]
      _ = qInv * (y l * (q * (x l * z0))) := by rw [hzx l]
      _ = qInv * ((y l * q) * (x l * z0)) := by simp only [mul_assoc]
      _ = qInv * ((q * y l) * (x l * z0)) := by rw [← hq (y l)]
      _ = (qInv * q) * (y l * x l) * z0 := by simp only [mul_assoc]
      _ = (y l * x l) * z0 := by rw [h1, one_mul]
  have hsum : z0 * (∑ l : Fin n, y l * x l) = (∑ l : Fin n, y l * x l) * z0 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun l _ => hterm l)
  unfold quantumRadius
  calc z0 * (lam * (z0 * z0) + (1 - qInv * qInv) * (∑ l : Fin n, y l * x l))
      = (z0 * lam) * (z0 * z0) + (z0 * (1 - qInv * qInv)) * (∑ l : Fin n, y l * x l) := by
          noncomm_ring
    _ = (lam * z0) * (z0 * z0) + ((1 - qInv * qInv) * z0) * (∑ l : Fin n, y l * x l) := by
          rw [← hlam z0, ← h1q z0]
    _ = lam * (z0 * z0) * z0 + (1 - qInv * qInv) * (z0 * (∑ l : Fin n, y l * x l)) := by
          simp only [mul_assoc]
    _ = lam * (z0 * z0) * z0 + (1 - qInv * qInv) * ((∑ l : Fin n, y l * x l) * z0) := by
          rw [hsum]
    _ = (lam * (z0 * z0) + (1 - qInv * qInv) * (∑ l : Fin n, y l * x l)) * z0 := by
          noncomm_ring

private lemma radius_comm_y {A : Type*} [Ring A] {n : ℕ}
    (q qInv lam : A) (z0 : A) (x y : Fin n → A)
    (hq : isCentralScalar q) (hqInv : isCentralScalar qInv) (hlam : isCentralScalar lam)
    (hqqInv : q * qInv = 1)
    (hsat : satisfiesOddQuantumEuclidean q qInv lam z0 x y) (i : Fin n) :
    y i * quantumRadius qInv lam z0 x y = quantumRadius qInv lam z0 x y * y i := by
  rcases hsat with ⟨-, hzy, hyy, hxy, -, hcomm⟩
  have h1 : qInv * q = 1 := qInv_mul_q_eq_one hq hqqInv
  have h1q : isCentralScalar (1 - qInv * qInv) := isCentralScalar_sub_sq hqInv
  let S_lt : A := ∑ l : Fin n, if l < i then y l * x l else 0
  let S_gt : A := ∑ l : Fin n, if i < l then y l * x l else 0
  let C : A := lam * (z0 * z0) + (1 - qInv * qInv) * S_lt
  have hrad : quantumRadius qInv lam z0 x y =
      C + (1 - qInv * qInv) * (y i * x i) + (1 - qInv * qInv) * S_gt := by
    unfold quantumRadius
    rw [sum_split_fin (fun l => y l * x l) i]
    dsimp [C, S_lt, S_gt]
    noncomm_ring
  have hC_rel : x i * y i = y i * x i + C := by
    dsimp [C, S_lt]
    rw [hcomm i]
    abel
  have hy_z0 : y i * z0 = q * (z0 * y i) :=
    ((mul_qInv_iff_q_mul hq hqqInv _ _).mp (hzy i)).symm
  have hy_yx_lt : ∀ l : Fin n, l < i → y i * (y l * x l) = q * (q * ((y l * x l) * y i)) := by
    intro l hl
    have hyl : y i * y l = q * (y l * y i) :=
      ((mul_qInv_iff_q_mul hq hqqInv _ _).mp (hyy l i hl)).symm
    have hxl : y i * x l = q * (x l * y i) :=
      ((mul_qInv_iff_q_mul hq hqqInv _ _).mp (hxy l i (ne_of_lt hl))).symm
    calc y i * (y l * x l) = (y i * y l) * x l := by simp only [mul_assoc]
      _ = (q * (y l * y i)) * x l := by rw [hyl]
      _ = q * (y l * (y i * x l)) := by simp only [mul_assoc]
      _ = q * (y l * (q * (x l * y i))) := by rw [hxl]
      _ = q * ((y l * q) * (x l * y i)) := by simp only [mul_assoc]
      _ = q * ((q * y l) * (x l * y i)) := by rw [← hq (y l)]
      _ = q * (q * ((y l * x l) * y i)) := by simp only [mul_assoc]
  have hy_C : y i * C = q * (q * (C * y i)) := by
    have hz02 : y i * (lam * (z0 * z0)) = q * (q * ((lam * (z0 * z0)) * y i)) := by
      calc y i * (lam * (z0 * z0)) = (y i * lam) * (z0 * z0) := by simp only [mul_assoc]
        _ = (lam * y i) * (z0 * z0) := by rw [← hlam (y i)]
        _ = lam * ((y i * z0) * z0) := by simp only [mul_assoc]
        _ = lam * ((q * (z0 * y i)) * z0) := by rw [hy_z0]
        _ = (lam * q) * (z0 * (y i * z0)) := by simp only [mul_assoc]
        _ = (q * lam) * (z0 * (q * (z0 * y i))) := by rw [hy_z0, ← hq lam]
        _ = q * (lam * ((z0 * q) * (z0 * y i))) := by simp only [mul_assoc]
        _ = q * (lam * ((q * z0) * (z0 * y i))) := by rw [← hq z0]
        _ = q * ((lam * q) * ((z0 * z0) * y i)) := by simp only [mul_assoc]
        _ = q * ((q * lam) * ((z0 * z0) * y i)) := by rw [← hq lam]
        _ = q * (q * ((lam * (z0 * z0)) * y i)) := by simp only [mul_assoc]
    have hSlt : y i * S_lt = q * (q * (S_lt * y i)) := by
      dsimp [S_lt]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro l _
      by_cases hl : l < i
      · simp only [hl, ↓reduceIte]
        exact hy_yx_lt l hl
      · simp [hl]
    dsimp [C]
    calc y i * (lam * (z0 * z0) + (1 - qInv * qInv) * S_lt)
        = y i * (lam * (z0 * z0)) + (y i * (1 - qInv * qInv)) * S_lt := by noncomm_ring
      _ = q * (q * ((lam * (z0 * z0)) * y i)) + ((1 - qInv * qInv) * y i) * S_lt := by
          rw [hz02, ← h1q (y i)]
      _ = q * (q * ((lam * (z0 * z0)) * y i)) + (1 - qInv * qInv) * (y i * S_lt) := by
          simp only [mul_assoc]
      _ = q * (q * ((lam * (z0 * z0)) * y i)) + (1 - qInv * qInv) * (q * (q * (S_lt * y i))) := by
          rw [hSlt]
      _ = q * (q * ((lam * (z0 * z0)) * y i)) +
          ((1 - qInv * qInv) * q) * (q * (S_lt * y i)) := by simp only [mul_assoc]
      _ = q * (q * ((lam * (z0 * z0)) * y i)) +
          (q * (1 - qInv * qInv)) * (q * (S_lt * y i)) := by rw [← hq (1 - qInv * qInv)]
      _ = q * (q * ((lam * (z0 * z0)) * y i)) +
          q * (((1 - qInv * qInv) * q) * (S_lt * y i)) := by simp only [mul_assoc]
      _ = q * (q * ((lam * (z0 * z0)) * y i)) +
          q * ((q * (1 - qInv * qInv)) * (S_lt * y i)) := by rw [← hq (1 - qInv * qInv)]
      _ = q * (q * ((lam * (z0 * z0) + (1 - qInv * qInv) * S_lt) * y i)) := by noncomm_ring
  have hy_Sgt : y i * S_gt = S_gt * y i := by
    dsimp [S_gt]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro l _
    by_cases hl : i < l
    · simp only [hl, ↓reduceIte]
      have hxl : y i * x l = q * (x l * y i) :=
        ((mul_qInv_iff_q_mul hq hqqInv _ _).mp (hxy l i (ne_of_lt hl).symm)).symm
      calc y i * (y l * x l) = (y i * y l) * x l := by simp only [mul_assoc]
        _ = (qInv * (y l * y i)) * x l := by rw [hyy i l hl]
        _ = qInv * (y l * (y i * x l)) := by simp only [mul_assoc]
        _ = qInv * (y l * (q * (x l * y i))) := by rw [hxl]
        _ = qInv * ((y l * q) * (x l * y i)) := by simp only [mul_assoc]
        _ = qInv * ((q * y l) * (x l * y i)) := by rw [← hq (y l)]
        _ = (qInv * q) * (y l * x l) * y i := by simp only [mul_assoc]
        _ = (y l * x l) * y i := by rw [h1, one_mul]
    · simp [hl]
  have hy_mid : y i * (C + (1 - qInv * qInv) * (y i * x i)) =
      (C + (1 - qInv * qInv) * (y i * x i)) * y i := by
    have hyx_sub : y i * x i = x i * y i - C := eq_sub_of_add_eq hC_rel.symm
    have hcoeff : y i * C - (1 - qInv * qInv) * (y i * C) = C * y i := by
      calc y i * C - (1 - qInv * qInv) * (y i * C)
          = (qInv * qInv) * (y i * C) := by noncomm_ring
        _ = (qInv * qInv) * (q * (q * (C * y i))) := by rw [hy_C]
        _ = qInv * ((qInv * q) * (q * (C * y i))) := by simp only [mul_assoc]
        _ = qInv * (q * (C * y i)) := by rw [h1, one_mul]
        _ = (qInv * q) * (C * y i) := by simp only [mul_assoc]
        _ = C * y i := by rw [h1, one_mul]
    calc y i * (C + (1 - qInv * qInv) * (y i * x i))
        = y i * C + (y i * (1 - qInv * qInv)) * (y i * x i) := by noncomm_ring
      _ = y i * C + ((1 - qInv * qInv) * y i) * (y i * x i) := by rw [← h1q (y i)]
      _ = y i * C + (1 - qInv * qInv) * (y i * (x i * y i - C)) := by
          rw [hyx_sub]; simp only [mul_assoc]
      _ = (y i * C - (1 - qInv * qInv) * (y i * C)) + (1 - qInv * qInv) * (y i * x i * y i) := by
          noncomm_ring
      _ = C * y i + (1 - qInv * qInv) * (y i * x i * y i) := by rw [hcoeff]
      _ = (C + (1 - qInv * qInv) * (y i * x i)) * y i := by noncomm_ring
  rw [hrad]
  calc y i * (C + (1 - qInv * qInv) * (y i * x i) + (1 - qInv * qInv) * S_gt)
      = y i * (C + (1 - qInv * qInv) * (y i * x i)) + (y i * (1 - qInv * qInv)) * S_gt := by
          noncomm_ring
    _ = (C + (1 - qInv * qInv) * (y i * x i)) * y i + ((1 - qInv * qInv) * y i) * S_gt := by
          rw [hy_mid, ← h1q (y i)]
    _ = (C + (1 - qInv * qInv) * (y i * x i)) * y i + (1 - qInv * qInv) * (y i * S_gt) := by
          simp only [mul_assoc]
    _ = (C + (1 - qInv * qInv) * (y i * x i)) * y i + (1 - qInv * qInv) * (S_gt * y i) := by
          rw [hy_Sgt]
    _ = (C + (1 - qInv * qInv) * (y i * x i) + (1 - qInv * qInv) * S_gt) * y i := by
          noncomm_ring

private lemma radius_comm_x {A : Type*} [Ring A] {n : ℕ}
    (q qInv lam : A) (z0 : A) (x y : Fin n → A)
    (hq : isCentralScalar q) (hqInv : isCentralScalar qInv) (hlam : isCentralScalar lam)
    (hqqInv : q * qInv = 1)
    (hsat : satisfiesOddQuantumEuclidean q qInv lam z0 x y) (i : Fin n) :
    x i * quantumRadius qInv lam z0 x y = quantumRadius qInv lam z0 x y * x i := by
  rcases hsat with ⟨hzx, -, -, hxy, hxx, hcomm⟩
  have h1 : qInv * q = 1 := qInv_mul_q_eq_one hq hqqInv
  have h1q : isCentralScalar (1 - qInv * qInv) := isCentralScalar_sub_sq hqInv
  let S_lt : A := ∑ l : Fin n, if l < i then y l * x l else 0
  let S_gt : A := ∑ l : Fin n, if i < l then y l * x l else 0
  let C : A := lam * (z0 * z0) + (1 - qInv * qInv) * S_lt
  have hrad : quantumRadius qInv lam z0 x y =
      C + (1 - qInv * qInv) * (y i * x i) + (1 - qInv * qInv) * S_gt := by
    unfold quantumRadius
    rw [sum_split_fin (fun l => y l * x l) i]
    dsimp [C, S_lt, S_gt]
    noncomm_ring
  have hC_rel : x i * y i = y i * x i + C := by
    dsimp [C, S_lt]
    rw [hcomm i]
    abel
  have hx_z0 : x i * z0 = qInv * (z0 * x i) :=
    ((mul_qInv_iff_q_mul hq hqqInv _ _).mpr (hzx i).symm)
  have hx_yx_lt : ∀ l : Fin n, l < i →
      x i * (y l * x l) = qInv * (qInv * ((y l * x l) * x i)) := by
    intro l hl
    have hxl : x i * x l = qInv * (x l * x i) :=
      ((mul_qInv_iff_q_mul hq hqqInv _ _).mpr (hxx l i hl).symm)
    calc x i * (y l * x l) = (x i * y l) * x l := by simp only [mul_assoc]
      _ = (qInv * (y l * x i)) * x l := by rw [hxy i l (ne_of_lt hl).symm]
      _ = qInv * (y l * (x i * x l)) := by simp only [mul_assoc]
      _ = qInv * (y l * (qInv * (x l * x i))) := by rw [hxl]
      _ = qInv * ((y l * qInv) * (x l * x i)) := by simp only [mul_assoc]
      _ = qInv * ((qInv * y l) * (x l * x i)) := by rw [← hqInv (y l)]
      _ = qInv * (qInv * ((y l * x l) * x i)) := by simp only [mul_assoc]
  have hx_C : x i * C = qInv * (qInv * (C * x i)) := by
    have hz02 : x i * (lam * (z0 * z0)) = qInv * (qInv * ((lam * (z0 * z0)) * x i)) := by
      calc x i * (lam * (z0 * z0)) = (x i * lam) * (z0 * z0) := by simp only [mul_assoc]
        _ = (lam * x i) * (z0 * z0) := by rw [← hlam (x i)]
        _ = lam * ((x i * z0) * z0) := by simp only [mul_assoc]
        _ = lam * ((qInv * (z0 * x i)) * z0) := by rw [hx_z0]
        _ = (lam * qInv) * (z0 * (x i * z0)) := by simp only [mul_assoc]
        _ = (qInv * lam) * (z0 * (qInv * (z0 * x i))) := by rw [hx_z0, ← hqInv lam]
        _ = qInv * (lam * ((z0 * qInv) * (z0 * x i))) := by simp only [mul_assoc]
        _ = qInv * (lam * ((qInv * z0) * (z0 * x i))) := by rw [← hqInv z0]
        _ = qInv * ((lam * qInv) * ((z0 * z0) * x i)) := by simp only [mul_assoc]
        _ = qInv * ((qInv * lam) * ((z0 * z0) * x i)) := by rw [← hqInv lam]
        _ = qInv * (qInv * ((lam * (z0 * z0)) * x i)) := by simp only [mul_assoc]
    have hSlt : x i * S_lt = qInv * (qInv * (S_lt * x i)) := by
      dsimp [S_lt]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro l _
      by_cases hl : l < i
      · simp only [hl, ↓reduceIte]
        exact hx_yx_lt l hl
      · simp [hl]
    dsimp [C]
    calc x i * (lam * (z0 * z0) + (1 - qInv * qInv) * S_lt)
        = x i * (lam * (z0 * z0)) + (x i * (1 - qInv * qInv)) * S_lt := by noncomm_ring
      _ = qInv * (qInv * ((lam * (z0 * z0)) * x i)) +
          ((1 - qInv * qInv) * x i) * S_lt := by rw [hz02, ← h1q (x i)]
      _ = qInv * (qInv * ((lam * (z0 * z0)) * x i)) +
          (1 - qInv * qInv) * (x i * S_lt) := by simp only [mul_assoc]
      _ = qInv * (qInv * ((lam * (z0 * z0)) * x i)) +
          (1 - qInv * qInv) * (qInv * (qInv * (S_lt * x i))) := by rw [hSlt]
      _ = qInv * (qInv * ((lam * (z0 * z0)) * x i)) +
          ((1 - qInv * qInv) * qInv) * (qInv * (S_lt * x i)) := by simp only [mul_assoc]
      _ = qInv * (qInv * ((lam * (z0 * z0)) * x i)) +
          (qInv * (1 - qInv * qInv)) * (qInv * (S_lt * x i)) := by rw [← hqInv (1 - qInv * qInv)]
      _ = qInv * (qInv * ((lam * (z0 * z0)) * x i)) +
          qInv * (((1 - qInv * qInv) * qInv) * (S_lt * x i)) := by simp only [mul_assoc]
      _ = qInv * (qInv * ((lam * (z0 * z0)) * x i)) +
          qInv * ((qInv * (1 - qInv * qInv)) * (S_lt * x i)) := by rw [← hqInv (1 - qInv * qInv)]
      _ = qInv * (qInv * ((lam * (z0 * z0) + (1 - qInv * qInv) * S_lt) * x i)) := by noncomm_ring
  have hx_Sgt : x i * S_gt = S_gt * x i := by
    dsimp [S_gt]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro l _
    by_cases hl : i < l
    · simp only [hl, ↓reduceIte]
      calc x i * (y l * x l) = (x i * y l) * x l := by simp only [mul_assoc]
        _ = (qInv * (y l * x i)) * x l := by rw [hxy i l (ne_of_lt hl)]
        _ = qInv * (y l * (x i * x l)) := by simp only [mul_assoc]
        _ = qInv * (y l * (q * (x l * x i))) := by rw [hxx i l hl]
        _ = qInv * ((y l * q) * (x l * x i)) := by simp only [mul_assoc]
        _ = qInv * ((q * y l) * (x l * x i)) := by rw [← hq (y l)]
        _ = (qInv * q) * (y l * x l) * x i := by simp only [mul_assoc]
        _ = (y l * x l) * x i := by rw [h1, one_mul]
    · simp [hl]
  have hx_mid : x i * (C + (1 - qInv * qInv) * (y i * x i)) =
      (C + (1 - qInv * qInv) * (y i * x i)) * x i := by
    calc x i * (C + (1 - qInv * qInv) * (y i * x i))
        = x i * C + (x i * (1 - qInv * qInv)) * (y i * x i) := by noncomm_ring
      _ = x i * C + ((1 - qInv * qInv) * x i) * (y i * x i) := by rw [← h1q (x i)]
      _ = qInv * (qInv * (C * x i)) + (1 - qInv * qInv) * ((x i * y i) * x i) := by
          rw [hx_C]; simp only [mul_assoc]
      _ = qInv * (qInv * (C * x i)) + (1 - qInv * qInv) * ((y i * x i + C) * x i) := by
          rw [hC_rel]
      _ = (C + (1 - qInv * qInv) * (y i * x i)) * x i := by noncomm_ring
  rw [hrad]
  calc x i * (C + (1 - qInv * qInv) * (y i * x i) + (1 - qInv * qInv) * S_gt)
      = x i * (C + (1 - qInv * qInv) * (y i * x i)) + (x i * (1 - qInv * qInv)) * S_gt := by
          noncomm_ring
    _ = (C + (1 - qInv * qInv) * (y i * x i)) * x i + ((1 - qInv * qInv) * x i) * S_gt := by
          rw [hx_mid, ← h1q (x i)]
    _ = (C + (1 - qInv * qInv) * (y i * x i)) * x i + (1 - qInv * qInv) * (x i * S_gt) := by
          simp only [mul_assoc]
    _ = (C + (1 - qInv * qInv) * (y i * x i)) * x i + (1 - qInv * qInv) * (S_gt * x i) := by
          rw [hx_Sgt]
    _ = (C + (1 - qInv * qInv) * (y i * x i) + (1 - qInv * qInv) * S_gt) * x i := by
          noncomm_ring

end OMA.P_mo_462348

theorem OMA.solution : type_of% @OMA.S_mo_462348.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨OMA.P_mo_462348.weylWord_length n, ?_, ?_, ?_⟩
    · intro v
      exact OMA.P_mo_462348.applyWord_weylWord n v
    · intro r
      exact ⟨OMA.P_mo_462348.isPosRootB_convexRoot n r,
        OMA.P_mo_462348.applyWord_convexRoot n r⟩
    · intro γ hγ hneg
      exact OMA.P_mo_462348.invSet_converse n γ hγ hneg
  · intro n r s hrs
    refine ⟨?_, ?_, ?_⟩
    · intro hsum
      exact OMA.P_mo_462348.convexRoot_add_opp n r s hrs hsum
    · intro hne
      exact OMA.P_mo_462348.convexRoot_inner_ne n r s hrs hne
    · intro u v hru huv hvs
      exact OMA.P_mo_462348.convexRoot_support n r s u v hrs hru huv hvs
  · intro A _ n q qInv lam hq hqqInv
    refine ⟨?_, ?_, ?_⟩
    · intro z0 x y
      exact OMA.P_mo_462348.euc_iff_schubert q qInv lam hq hqqInv z0 x y
    · intro E
      exact OMA.P_mo_462348.euc_schubert_left_inv E
    · intro z0 x y
      exact OMA.P_mo_462348.euc_schubert_right_inv z0 x y
  · intro A _ n q qInv lam z0 x y hq hqInv hlam hqqInv hsat
    refine ⟨?_, ?_, ?_⟩
    · exact OMA.P_mo_462348.radius_comm_z0 q qInv lam z0 x y hq hqInv hlam hqqInv hsat
    · intro i
      exact OMA.P_mo_462348.radius_comm_y q qInv lam z0 x y hq hqInv hlam hqqInv hsat i
    · intro i
      exact OMA.P_mo_462348.radius_comm_x q qInv lam z0 x y hq hqInv hlam hqqInv hsat i
