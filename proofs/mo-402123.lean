import OMAStatements.S_mo_402123
import Mathlib

open OMA.S_mo_402123

namespace OMA.P_mo_402123

lemma altTerm_add (k a b : Nat) : altTerm k (a + b) = altTerm k a + altTerm k b := by
  unfold altTerm; split_ifs <;> push_cast <;> ring

lemma altTerm_succ (k v : Nat) : altTerm (k + 1) v = - altTerm k v := by
  unfold altTerm; split_ifs <;> omega

lemma p1a (d : Nat) (c b r : Nat → Nat) (h0 : r 0 = 0)
    (hc : ∀ k, k ≤ d → c k = b k + r k + r (k + 1)) :
    ∀ k, k ≤ d + 1 → altSum c k - altSum b k = altTerm (k + 1) (r k) := by
  intro k
  induction k with
  | zero => intro _; simp [altSum, altTerm, h0]
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    simp only [altSum]
    rw [hc m (by omega), altTerm_add, altTerm_add]
    have e1 := altTerm_succ m (r m)
    have e2 := altTerm_succ (m + 1) (r (m + 1))
    have e3 := altTerm_succ m (r (m + 1))
    linarith

lemma altSum_eq (f : Nat → Nat) (m : Nat) :
    altSum f m = ∑ j ∈ Finset.range m, altTerm j (f j) := by
  induction m with
  | zero => simp [altSum]
  | succ m ih => simp only [altSum]; rw [ih, Finset.sum_range_succ]

lemma dual_alt (n : Nat) (c : Nat → Nat) :
    altSum (dualCounts (2 * n) c) (2 * n + 1) = altSum c (2 * n + 1) := by
  rw [altSum_eq, altSum_eq]
  refine Eq.trans ?_ (Finset.sum_range_reflect (fun j => altTerm j (c j)) (2 * n + 1))
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  simp only [dualCounts, dualIndex]
  rw [if_pos (show j ≤ 2 * n by omega)]
  have : 2 * n + 1 - 1 - j = 2 * n - j := by omega
  rw [this]
  unfold altTerm
  split_ifs <;> omega

lemma negCount_append : ∀ (xs ys : List Int), negCount (xs ++ ys) = negCount xs + negCount ys
  | [], ys => by simp [negCount]
  | x :: xs, ys => by
    have ih := negCount_append xs ys
    simp only [List.cons_append, negCount]
    rw [ih]; omega

lemma negCount_negHess : ∀ xs : List Int, negCount (negHess xs) = posCount xs
  | [] => rfl
  | x :: xs => by
    have ih := negCount_negHess xs
    simp only [negHess, List.map_cons, negCount, posCount] at *
    rw [ih]
    split_ifs <;> omega

lemma neg_pos_len : ∀ xs : List Int, nonDegenerate xs → negCount xs + posCount xs = xs.length
  | [] => fun _ => rfl
  | x :: xs => fun h => by
    have hx : x ≠ 0 := h x (by simp)
    have ih := neg_pos_len xs (fun y hy => h y (by simp [hy]))
    simp only [negCount, posCount, List.length_cons]
    split_ifs <;> omega

lemma qe_nonneg : ∀ (w x : List Int), (∀ a, a ∈ w → 1 ≤ a) → 0 ≤ quadEnergy w x
  | [], [] => fun _ => by simp [quadEnergy]
  | [], _ :: _ => fun _ => by simp [quadEnergy]
  | _ :: _, [] => fun _ => by simp [quadEnergy]
  | a :: ws, z :: xs => fun h => by
    have ha : 1 ≤ a := h a (by simp)
    have ih := qe_nonneg ws xs (fun b hb => h b (by simp [hb]))
    simp only [quadEnergy]
    have := mul_nonneg (by linarith : (0:Int) ≤ a) (mul_self_nonneg z)
    linarith

lemma qe_zero : ∀ (w x : List Int), (∀ z, z ∈ x → z = 0) → quadEnergy w x = 0
  | [], [] => fun _ => by simp [quadEnergy]
  | [], _ :: _ => fun _ => by simp [quadEnergy]
  | _ :: _, [] => fun _ => by simp [quadEnergy]
  | a :: ws, z :: xs => fun h => by
    have hz : z = 0 := h z (by simp)
    have ih := qe_zero ws xs (fun b hb => h b (by simp [hb]))
    simp only [quadEnergy]
    rw [ih, hz]; ring

lemma qe_lb : ∀ (w x : List Int) (R : Int), (∀ a, a ∈ w → 1 ≤ a) → w.length = x.length →
    (∃ z, z ∈ x ∧ R ≤ z * z) → R ≤ quadEnergy w x
  | [], [], _ => fun _ _ h => by obtain ⟨z, hz, _⟩ := h; simp at hz
  | [], _ :: _, _ => fun _ hl _ => by simp at hl
  | _ :: _, [], _ => fun _ hl _ => by simp at hl
  | a :: ws, y :: xs, R => fun hw hl h => by
    have ha : 1 ≤ a := hw a (by simp)
    have hw' : ∀ b, b ∈ ws → 1 ≤ b := fun b hb => hw b (by simp [hb])
    have hl' : ws.length = xs.length := by simpa using hl
    simp only [quadEnergy]
    have hy := mul_self_nonneg y
    have hm : y * y ≤ a * (y * y) := by nlinarith
    obtain ⟨z, hz, hR⟩ := h
    rcases List.mem_cons.mp hz with hzy | hzx
    · subst hzy
      have := qe_nonneg ws xs hw'
      linarith
    · have := qe_lb ws xs R hw' hl' ⟨z, hzx, hR⟩
      linarith

lemma cancel_alt (c : Nat → Nat) (k : Nat) (h1 : 1 ≤ c k) (h2 : 1 ≤ c (k + 1)) :
    ∀ m, altSum (cancelPair c k) m = altSum c m
      - (if k < m then altTerm k 1 else 0) - (if k + 1 < m then altTerm (k + 1) 1 else 0) := by
  intro m
  induction m with
  | zero => simp [altSum]
  | succ m ih =>
    simp only [altSum]
    rw [ih]
    rcases Nat.lt_trichotomy m k with hlt | heq | hgt
    · have e : cancelPair c k m = c m := by
        unfold cancelPair; rw [if_neg (show ¬ m = k by omega), if_neg (show ¬ m = k + 1 by omega)]
      rw [e]
      split_ifs <;> first | omega | linarith
    · subst heq
      have e : cancelPair c m m = c m - 1 := by unfold cancelPair; rw [if_pos rfl]
      have e2 : altTerm m (c m) = altTerm m (c m - 1) + altTerm m 1 := by
        rw [← altTerm_add]; congr 1; omega
      rw [e, e2]
      split_ifs <;> first | omega | linarith
    · rcases Nat.lt_or_ge (k + 1) m with hgt2 | hle
      · have e : cancelPair c k m = c m := by
          unfold cancelPair; rw [if_neg (show ¬ m = k by omega), if_neg (show ¬ m = k + 1 by omega)]
        rw [e]
        split_ifs <;> first | omega | linarith
      · have hm : m = k + 1 := by omega
        subst hm
        have e : cancelPair c k (k + 1) = c (k + 1) - 1 := by
          unfold cancelPair; rw [if_neg (show ¬ k + 1 = k by omega), if_pos rfl]
        have e2 : altTerm (k + 1) (c (k + 1)) = altTerm (k + 1) (c (k + 1) - 1) + altTerm (k + 1) 1 := by
          rw [← altTerm_add]; congr 1; omega
        have e3 := altTerm_succ k 1
        rw [e, e2]
        split_ifs <;> first | omega | linarith

lemma cancel_sc (c : Nat → Nat) (n k : Nat) (hnk : n < k) (h1 : 1 ≤ c k) (h2 : 1 ≤ c (k + 1)) :
    ∀ m, supercritCount (cancelPair c k) n m + (if k < m then 1 else 0)
      + (if k + 1 < m then 1 else 0) = supercritCount c n m := by
  intro m
  induction m with
  | zero => simp [supercritCount]
  | succ m ih =>
    simp only [supercritCount]
    rcases Nat.lt_trichotomy m k with hlt | heq | hgt
    · have e : cancelPair c k m = c m := by
        unfold cancelPair; rw [if_neg (show ¬ m = k by omega), if_neg (show ¬ m = k + 1 by omega)]
      rw [e]
      split_ifs at ih ⊢ <;> omega
    · subst heq
      have e : cancelPair c m m = c m - 1 := by unfold cancelPair; rw [if_pos rfl]
      rw [e]
      split_ifs at ih ⊢ <;> omega
    · rcases Nat.lt_or_ge (k + 1) m with hgt2 | hle
      · have e : cancelPair c k m = c m := by
          unfold cancelPair; rw [if_neg (show ¬ m = k by omega), if_neg (show ¬ m = k + 1 by omega)]
        rw [e]
        split_ifs at ih ⊢ <;> omega
      · have hm : m = k + 1 := by omega
        subst hm
        have e : cancelPair c k (k + 1) = c (k + 1) - 1 := by
          unfold cancelPair; rw [if_neg (show ¬ k + 1 = k by omega), if_pos rfl]
        rw [e]
        split_ifs at ih ⊢ <;> omega

end OMA.P_mo_402123

open OMA.P_mo_402123 in
theorem OMA.solution : type_of% @OMA.S_mo_402123.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d n c b r h0 hd hc
    have ha := p1a d c b r h0 hc
    refine ⟨ha, ?_, ?_, ?_⟩
    · have := ha (d + 1) le_rfl
      rw [hd] at this
      have e : altTerm (d + 1 + 1) 0 = 0 := by simp [altTerm]
      rw [e] at this; linarith
    · intro k hk; rw [hc k hk]; omega
    · intro hz k hk1 hk2
      have := hc k hk2; have := hz k hk1 hk2; omega
  · intro n c
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk; simp only [dualIndex]; omega
    · intro k hk; simp only [dualIndex]; omega
    · intro hz k hk
      simp only [dualCounts, dualIndex]
      rw [if_pos (show k ≤ 2 * n by omega)]
      exact hz _ (by omega) (by omega)
    · exact dual_alt n c
  · refine ⟨negCount_append, negCount_negHess, ?_, ?_⟩
    · intro n xs hnd hlen
      rw [negCount_negHess]
      have := neg_pos_len xs hnd
      omega
    · intro w x R hw
      exact ⟨qe_nonneg w x hw, qe_zero w x, fun hl hz => qe_lb w x R hw hl hz⟩
  · intro d n k c hkd h1 h2
    refine ⟨?_, ?_, ?_⟩
    · rw [cancel_alt c k h1 h2, if_pos (show k < d + 1 by omega),
        if_pos (show k + 1 < d + 1 by omega)]
      have := altTerm_succ k 1; linarith
    · intro hz j hj1 hj2
      have := hz j hj1 hj2
      unfold cancelPair; split_ifs <;> omega
    · intro hnk
      have := cancel_sc c n k hnk h1 h2 (d + 1)
      rw [if_pos (show k < d + 1 by omega), if_pos (show k + 1 < d + 1 by omega)] at this
      omega
