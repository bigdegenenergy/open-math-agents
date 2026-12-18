import OMAStatements.S_mo_95082
import Mathlib

open OMA.S_mo_95082
open scoped BigOperators

namespace OMA.P_mo_95082

lemma count_sum (N : Nat) (p : Fin N → Bool) :
    countFin N p = ∑ i : Fin N, if p i then 1 else 0 := by
  induction N with
  | zero => simp [countFin]
  | succ N ih =>
    rw [Fin.sum_univ_castSucc, countFin, ih, Nat.add_comm]
    rfl

def ascending {N : Nat} (c : Fin N → Fin N) (i : Fin N) : Nat :=
  if i.val < (c i).val then 1 else 0

lemma pair_count (N : Nat) (c : Fin N → Fin N) :
    complexPairCount N c = ∑ i : Fin N, ascending c i := by
  simp [complexPairCount, count_sum, ascending]

lemma pairing (N : Nat) (c : Fin N → Fin N) (r : Fin N → Bool)
    (hc : ∀ i, c (c i) = i) :
    realTypeCount N c r + quatTypeCount N c r + 2 * complexPairCount N c = N := by
  let e : Fin N ≃ Fin N := ⟨c, c, hc, hc⟩
  have hsum : (∑ i : Fin N, ascending c (c i)) = ∑ i : Fin N, ascending c i :=
    Equiv.sum_comp e (ascending c)
  have htwo : 2 * complexPairCount N c =
      (∑ i : Fin N, ascending c i) + ∑ i : Fin N, ascending c (c i) := by
    rw [hsum, pair_count, two_mul]
  rw [htwo]
  simp only [realTypeCount, quatTypeCount, count_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin N, (1 : Nat) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : c i = i
      · cases hr : r i <;> simp [ascending, h, hr]
      · have hv : (c i).val ≠ i.val := fun he => h (Fin.ext he)
        rcases lt_or_gt_of_ne hv with hl | hl
        · have hn : ¬ i.val < (c i).val := by omega
          simp [ascending, h, hc, hl, hn]
        · have hn : ¬ (c i).val < i.val := by omega
          simp [ascending, h, hc, hl, hn]
    _ = N := by simp

lemma rank_one (N : Nat) (c : Fin N → Fin N) (r : Fin N → Bool)
    (n : Nat) (hn : 2 ≤ n) (hm : n % 4 = 1) :
    kTheoryRankGroupRing N c r n =
      realTypeCount N c r + quatTypeCount N c r + complexPairCount N c := by
  simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, hn, hm]

lemma rank_three (N : Nat) (c : Fin N → Fin N) (r : Fin N → Bool) (k : Nat) :
    kTheoryRankGroupRing N c r (4 * k + 3) = complexPairCount N c := by
  have hn : 2 ≤ 4 * k + 3 := by omega
  have hm : (4 * k + 3) % 4 = 3 := by omega
  simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, hn, hm]

lemma rank_even (N : Nat) (c : Fin N → Fin N) (r : Fin N → Bool)
    (n : Nat) (hm : n % 4 = 0 ∨ n % 4 = 2) :
    kTheoryRankGroupRing N c r n = 0 := by
  rcases hm with h | h <;>
    simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, h]

lemma pairs_zero (N : Nat) (c : Fin N → Fin N) (hc : ∀ i, c (c i) = i) :
    complexPairCount N c = 0 ↔ ∀ i, c i = i := by
  rw [pair_count, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro hz i
    have hi := hz i (Finset.mem_univ i)
    have hj := hz (c i) (Finset.mem_univ (c i))
    apply Fin.ext
    by_contra h
    rcases lt_or_gt_of_ne h with hl | hl
    · simp [ascending, hc, hl] at hj
    · simp [ascending, hl] at hi
  · intro h i _
    simp [ascending, h i]

def cycleConj (i : Fin 3) : Fin 3 :=
  if i = 0 then 0 else if i = 1 then 2 else 1

end OMA.P_mo_95082

open OMA.P_mo_95082

theorem OMA.solution : type_of% @OMA.S_mo_95082.main := by
  refine ⟨pairing, ?_, ?_, ?_, ?_, ?_⟩
  · intro N c r hc
    constructor
    · intro n hn
      refine ⟨fun h => rank_even N c r n (Or.inl h), rank_one N c r n hn,
        fun h => rank_even N c r n (Or.inr h), ?_⟩
      intro hm
      simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, hn, hm]
    · intro k hk
      rw [rank_three, rank_one N c r (4 * k + 1) (by omega) (by omega)]
      have hp := pairing N c r hc
      omega
  · intro n hn
    have hr : realTypeCount 1 id (fun _ => true) = 1 := by decide +kernel
    have hq : quatTypeCount 1 id (fun _ => true) = 0 := by decide +kernel
    have hc : complexPairCount 1 id = 0 := by decide +kernel
    simp [kTheoryRankGroupRing, hr, hq, hc, borelRealFactorRank, hn]
  · intro N c r k hc hex
    obtain ⟨i, _, _⟩ := hex
    have hi := i.isLt
    have hp := pairing N c r hc
    rw [rank_three]
    omega
  · intro N c r k hc
    rw [rank_three]
    exact pairs_zero N c hc
  · refine ⟨cycleConj, fun i => i == 0, ?_, ⟨0, ?_, ?_⟩, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro k hk
      rw [rank_three, rank_one 3 cycleConj (fun i => i == 0) (4 * k + 1) (by omega) (by omega)]
      decide +kernel
