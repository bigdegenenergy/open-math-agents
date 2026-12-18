import OMAStatements.S_mo_389746
import Mathlib

open OMA.S_mo_389746

namespace OMA.P_mo_389746

@[simp] theorem head_cons (b : Bool) (w : CantorWord) : consBit b w 0 = b := rfl
@[simp] theorem tail_cons (b : Bool) (w : CantorWord) : tailWord (consBit b w) = w := rfl

theorem word_eta (w : CantorWord) : consBit (w 0) (tailWord w) = w := by
  funext i
  cases i <;> rfl

theorem inverse_pair (n : Nat) (w : CantorWord) :
    thompsonXInv n (thompsonX n w) = w ∧ thompsonX n (thompsonXInv n w) = w := by
  induction n generalizing w with
  | zero =>
    have e := word_eta w
    have e' := word_eta (tailWord w)
    cases h : w 0 <;> cases h' : w 1 <;>
      simp_all [thompsonX, thompsonXInv, thompsonX0, thompsonX0Inv, consBit, tailWord] <;>
      constructor <;> funext i <;> rcases i with _ | _ | i <;> simp_all [consBit]
  | succ n ih =>
    have e := word_eta w
    cases h : w 0 <;> simp_all [thompsonX, thompsonXInv, (ih (tailWord w)).1, (ih (tailWord w)).2]

theorem intertwine (k n : Nat) (w : CantorWord) (h : k < n) :
    thompsonX n (thompsonX k w) = thompsonX k (thompsonX (n + 1) w) := by
  induction k generalizing n w with
  | zero =>
    obtain _ | n := n
    · omega
    have e : tailWord w 0 = w 1 := rfl
    cases h₀ : w 0 <;> cases h₁ : w 1 <;>
      simp [thompsonX, thompsonX0, h₀, h₁, e, consBit] <;> rfl
  | succ k ih =>
    obtain _ | n := n
    · omega
    cases h₀ : w 0 <;> simp [thompsonX, h₀, ih n (tailWord w) (by omega)]

theorem cylinder (f g : CantorWord → CantorWord) (w : CantorWord) :
    embedLeft f (embedRight g w) = embedRight g (embedLeft f w) := by
  cases h : w 0 <;> simp [embedLeft, embedRight, h]

theorem commute (j k : Nat) (w : CantorWord) :
    cylShift j thompsonX0 (cylShift k thompsonX0 w) =
    cylShift k thompsonX0 (cylShift j thompsonX0 w) := by
  induction j generalizing k w <;> cases k
  · rfl
  · apply cylinder
  · symm
    apply cylinder
  · cases h : w 0 <;> simp_all [cylShift, embedRight]

def zeros : Nat → CantorWord
  | 0 => fun _ => true
  | n + 1 => consBit false (zeros n)

theorem iter_zeros (m : Nat) :
    iterMap (commGen 0) m (zeros 2) = zeros (m + 2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterMap, ih]
    simp [commGen, cylShift, embedLeft, zeros, thompsonX0]

theorem iter_right (f : CantorWord → CantorWord) (m : Nat) (w : CantorWord) :
    iterMap (embedRight f) m (consBit true w) = consBit true (iterMap f m w) := by
  induction m <;> simp_all [iterMap, embedRight]

theorem has_order (k m : Nat) (hm : 0 < m) : ∃ w, iterMap (commGen k) m w ≠ w := by
  induction k with
  | zero =>
    refine ⟨zeros 2, fun h => ?_⟩
    rw [iter_zeros] at h
    have hh := congrFun h 2
    cases m <;> first | omega | cases hh
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨consBit true w, fun h => hw ?_⟩
    change iterMap (embedRight (commGen k)) m (consBit true w) = _ at h
    rw [iter_right] at h
    exact congrArg tailWord h

open BinTree

@[simp] theorem leaves_pos (T : BinTree) : 0 < leafCount T := by
  induction T <;> simp_all [leafCount] <;> omega

theorem exp_count (T : BinTree) (i : Nat) (hi : i < leafCount T) :
    leafCount (expandLeaf T i) = leafCount T + 1 := by
  induction T generalizing i with
  | leaf =>
    obtain rfl : i = 0 := by simpa [leafCount] using hi
    rfl
  | node l r hl hr =>
    simp only [leafCount] at hi
    by_cases h : i < leafCount l
    · simp [expandLeaf, leafCount, h, hl i h]; omega
    · have hh : i - leafCount l < leafCount r := by omega
      simp [expandLeaf, leafCount, h, hr _ hh, Nat.add_assoc]

theorem exp_ends (T : BinTree) (i : Nat) (hi : i < leafCount T) :
    leftDepth (expandLeaf T i) = leftDepth T + (if i = 0 then 1 else 0) ∧
    rightDepth (expandLeaf T i) = rightDepth T + (if i + 1 = leafCount T then 1 else 0) := by
  induction T generalizing i with
  | leaf =>
    obtain rfl : i = 0 := by simpa [leafCount] using hi
    decide
  | node l r hl hr =>
    simp only [leafCount] at hi
    have pl := leaves_pos l
    have pr := leaves_pos r
    by_cases h : i < leafCount l
    · have hn : i + 1 ≠ leafCount l + leafCount r := by omega
      simp [expandLeaf, leafCount, leftDepth, rightDepth, h, hn, (hl i h).1]; omega
    · have hh : i - leafCount l < leafCount r := by omega
      have hn : i ≠ 0 := by omega
      have he : i - leafCount l + 1 = leafCount r ↔ i + 1 = leafCount l + leafCount r := by omega
      simp only [expandLeaf, leafCount, leftDepth, rightDepth, if_neg h, if_neg hn, (hr _ hh).2, he, Nat.add_zero, Nat.add_assoc, true_and]
      rfl

@[simp] theorem depths_len (T : BinTree) : (depthList T).length = leafCount T := by
  induction T <;> simp_all [depthList, leafCount]

def atDepth (T : BinTree) (j : Nat) : Nat := (depthList T).getD j 0

theorem depth_node (l r : BinTree) (j : Nat) (hj : j < leafCount (.node l r)) :
    atDepth (.node l r) j =
      if j < leafCount l then atDepth l j + 1 else atDepth r (j - leafCount l) + 1 := by
  simp only [leafCount] at hj
  simp only [atDepth, depthList, List.getD_eq_getElem?_getD]
  split
  · have h : j < (depthList l).length := by simpa
    rw [List.getElem?_append_left (by simpa), List.getElem?_map]
    rw [getElem?_pos (depthList l) j h]
    rfl
  · have h : j - leafCount l < (depthList r).length := by rw [depths_len]; omega
    rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt ‹¬ j < leafCount l›),
        List.length_map, depths_len, List.getElem?_map]
    rw [getElem?_pos (depthList r) (j - leafCount l) h]
    rfl

theorem exp_depth (T : BinTree) (i j : Nat) (hi : i < leafCount T) (hj : j < leafCount T + 1) :
    atDepth (expandLeaf T i) j =
      if j < i then atDepth T j else if j ≤ i + 1 then atDepth T i + 1 else atDepth T (j - 1) := by
  induction T generalizing i j with
  | leaf =>
    obtain rfl : i = 0 := by simpa [leafCount] using hi
    have : j < 2 := by simpa [leafCount] using hj
    interval_cases j <;> decide
  | node l r hl hr =>
    simp only [leafCount] at hi hj
    by_cases h : i < leafCount l
    · have hc := exp_count l i h
      simp only [expandLeaf, if_pos h]
      rw [depth_node _ _ _ (by simp [leafCount, hc]; omega), hc]
      split <;> rename_i hj'
      · rw [hl i j h (by omega)]
        by_cases h₁ : j < i
        · rw [if_pos h₁, if_pos h₁, depth_node _ _ _ (by simp [leafCount]; omega), if_pos (by omega)]
        · rw [if_neg h₁, if_neg h₁]
          by_cases h₂ : j ≤ i + 1
          · rw [if_pos h₂, if_pos h₂, depth_node _ _ _ (by simp [leafCount]; omega), if_pos h]
          · rw [if_neg h₂, if_neg h₂, depth_node _ _ _ (by simp [leafCount]; omega), if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega), depth_node _ _ _ (by simp [leafCount]; omega),
          if_neg (by omega)]
        congr 2
        omega
    · have hi' : i - leafCount l < leafCount r := by omega
      have hc := exp_count r _ hi'
      simp only [expandLeaf, if_neg h]
      rw [depth_node _ _ _ (by simp [leafCount, hc]; omega)]
      split <;> rename_i hj'
      · rw [if_pos (by omega), depth_node _ _ _ (by simp [leafCount]; omega), if_pos hj']
      · rw [hr _ _ hi' (by omega)]
        by_cases h₁ : j < i
        · rw [if_pos h₁, if_pos (by omega), depth_node _ _ _ (by simp [leafCount]; omega), if_neg hj']
        · rw [if_neg h₁, if_neg (by omega)]
          by_cases h₂ : j ≤ i + 1
          · rw [if_pos h₂, if_pos (by omega), depth_node _ _ _ (by simp [leafCount]; omega), if_neg h]
          · rw [if_neg h₂, if_neg (by omega), depth_node _ _ _ (by simp [leafCount]; omega), if_neg (by omega)]
            congr 2
            omega

def lc : Nat → BinTree
  | 0 => leaf
  | n + 1 => node (lc n) leaf

def rc : Nat → BinTree
  | 0 => leaf
  | n + 1 => node leaf (rc n)

theorem lc_props (n : Nat) : leafCount (lc n) = n + 1 ∧ leftDepth (lc n) = n := by
  induction n <;> simp_all [lc, leafCount, leftDepth] <;> omega

theorem rc_props (n : Nat) : leafCount (rc n) = n + 1 ∧ rightDepth (rc n) = n := by
  induction n <;> simp_all [rc, leafCount, rightDepth] <;> omega

def tree (a b c : Nat) : BinTree := node (node (lc a) (lc c)) (node leaf (rc b))

theorem tree_props (a b c : Nat) :
    leafCount (tree a b c) = a + b + c + 4 ∧
      leftDepth (tree a b c) = a + 2 ∧ rightDepth (tree a b c) = b + 2 := by
  simp [tree, leafCount, leftDepth, rightDepth, (lc_props _).1, (lc_props _).2,
    (rc_props _).1, (rc_props _).2]
  omega

theorem counts (T : BinTree) : leafCount T = caretCount T + 1 := by
  induction T <;> simp_all [leafCount, caretCount] <;> omega

end OMA.P_mo_389746

open OMA.P_mo_389746

theorem OMA.solution : type_of% @OMA.S_mo_389746.main := by
  refine ⟨fun n w => (inverse_pair n w).1, fun n w => (inverse_pair n w).2, ?_, ?_,
    cylinder, fun _ _ => rfl, commute, has_order, counts, ?_, ?_, ?_⟩
  · intro k n w h
    rw [intertwine k n w h, (inverse_pair _ _).1]
  · refine ⟨consBit true (consBit false (fun _ => true)), fun h => ?_⟩
    have hc := congrFun h 2
    change false = true at hc
    cases hc
  · intro P
    have h := P.balanced
    rw [counts, counts] at h
    unfold signedEdgeSum
    omega
  · intro P i hi
    have hb : i < leafCount P.bot := P.balanced ▸ hi
    have ht := exp_ends P.top i hi
    have hu := exp_ends P.bot i hb
    refine ⟨exp_count _ _ hi, ?_, ?_, ?_⟩
    · simp only [leftSlope, stabilize, ht.1, hu.1, Nat.cast_add]
      omega
    · simp only [rightSlope, stabilize, ht.2, hu.2, P.balanced, Nat.cast_add]
      omega
    · intro h j
      change atDepth (expandLeaf P.top i) j % 2 = atDepth (expandLeaf P.bot i) j % 2
      by_cases hj : j < leafCount P.top + 1
      · rw [exp_depth _ _ _ hi hj, exp_depth _ _ _ hb (P.balanced ▸ hj)]
        split <;> try split
        all_goals first | exact h _ | have hh := h i; change atDepth P.top i % 2 = atDepth P.bot i % 2 at hh; omega
      · unfold atDepth
        rw [List.getD_eq_default, List.getD_eq_default] <;> simp [exp_count, hi, hb, ← P.balanced] <;> omega
  · intro a b
    let x := a.toNat
    let y := b.toNat
    let u := (-a).toNat
    let v := (-b).toNat
    have ht := tree_props x y (u + v)
    have hb := tree_props u v (x + y)
    refine ⟨⟨tree x y (u + v), tree u v (x + y), by rw [ht.1, hb.1]; omega⟩, ?_, ?_⟩
    · change (leftDepth (tree x y (u + v)) : Int) - (leftDepth (tree u v (x + y)) : Int) = a
      rw [ht.2.1, hb.2.1]
      dsimp [x, u]
      omega
    · change (rightDepth (tree x y (u + v)) : Int) - (rightDepth (tree u v (x + y)) : Int) = b
      rw [ht.2.2, hb.2.2]
      dsimp [y, v]
      omega
