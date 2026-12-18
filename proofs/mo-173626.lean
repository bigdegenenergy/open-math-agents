import OMAStatements.S_mo_173626
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Data.Int.NatAbs

open OMA.S_mo_173626

namespace OMA.P_mo_173626

private lemma scale (A B u : Int) :
    weierstrassDisc (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * weierstrassDisc A B ∧
    naiveHeight (u ^ 4 * A) (u ^ 6 * B) = u.natAbs ^ 12 * naiveHeight A B := by
  constructor
  · unfold weierstrassDisc
    ring
  · simp only [naiveHeight, Int.natAbs_mul, Int.natAbs_pow, mul_max_of_nonneg _ _ (Nat.zero_le _)]
    congr 1 <;> ring

private lemma minimal (A B : Int) (hd : weierstrassDisc A B ≠ 0) :
    ∃ u : Nat, ∃ A0 B0 : Int, 1 ≤ u ∧ A = (u : Int)^4 * A0 ∧
      B = (u : Int)^6 * B0 ∧ weierstrassDisc A0 B0 ≠ 0 ∧
      IsMinimalShort A0 B0 ∧ naiveHeight A0 B0 ≤ naiveHeight A B := by
  generalize hn : naiveHeight A B = n
  induction n using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    by_cases hm : IsMinimalShort A B
    · exact ⟨1, A, B, by simp [hd, hm, hn]⟩
    · simp only [IsMinimalShort, not_forall, Classical.not_imp, not_not] at hm
      obtain ⟨u, hu, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hm
      obtain ⟨hs, hh⟩ := scale a b (u : Int)
      rw [hs] at hd
      have hne : weierstrassDisc a b ≠ 0 := fun h => hd (by simp [h])
      have hp : 0 < naiveHeight a b := by
        by_contra! h
        have ha := (le_max_left (4 * a.natAbs^3) (27 * b.natAbs^2)).trans h
        have hb := (le_max_right (4 * a.natAbs^3) (27 * b.natAbs^2)).trans h
        have za : a = 0 := by
          by_contra z
          have := pow_pos (Int.natAbs_pos.mpr z) 3
          omega
        have zb : b = 0 := by
          by_contra z
          have := pow_pos (Int.natAbs_pos.mpr z) 2
          omega
        exact hne (by simp [za, zb, weierstrassDisc])
      have hlt : naiveHeight a b < n := by
        rw [← hn, hh, Int.natAbs_natCast]
        have hpow : 1 < u ^ 12 := one_lt_pow₀ (by omega) (by decide)
        simpa using Nat.mul_lt_mul_of_pos_right hpow hp
      obtain ⟨v, a0, b0, hv, ha, hb, hvd, hvm, hvh⟩ := ih _ hlt a b hne rfl
      refine ⟨u*v, a0, b0, Nat.mul_pos (by omega) hv, ?_, ?_, hvd, hvm, hvh.trans hlt.le⟩
      · rw [ha, Nat.cast_mul]
        ring
      · rw [hb, Nat.cast_mul]
        ring

private lemma geBound (p : Nat) (hp : 2 ≤ p) (k : Nat) (S : List (Nat × Nat)) :
    p^k * countGe k S ≤ selmerMoment p S ∧
      (p^2-1) * countGe 2 S + S.length ≤ selmerMoment p S := by
  induction S with
  | nil => simp [countGe, selmerMoment]
  | cons x S ih =>
    rcases x with ⟨a,b⟩
    have h1 : 1 ≤ p^a := pow_pos (show 0 < p by omega) a
    obtain ⟨ig, il⟩ := ih
    simp only [countGe, selmerMoment, List.length_cons, Nat.mul_add, mul_ite, mul_one, mul_zero]
    constructor
    · split
      · have := Nat.pow_le_pow_right (n := p) (by omega) (show k ≤ a by assumption)
        omega
      · omega
    · split
      · have := Nat.pow_le_pow_right (n := p) (by omega) (show 2 ≤ a by assumption)
        omega
      · omega

private lemma oddCredit (p : Nat) (hp : 2 ≤ p) : p^2 - 1 + p ≤ p^3 := by
  have h : p ≤ p^2 := by simpa using Nat.pow_le_pow_right (n := p) (by omega) (show 1 ≤ 2 by decide)
  have h' := Nat.mul_le_mul_right (p^2) hp
  rw [← (show p^3 = p * p^2 from pow_succ' p 2)] at h'
  omega

private lemma balanced (p r : Nat) (hp : 2 ≤ p) (S : List (Nat × Nat)) :
    countParity 0 S + p * countParity 1 S + (p^r - p^(r%2)) * countEq r S ≤ selmerMoment p S ∧
    countParity 0 S + p * countParity 1 S + (p^2 - 1) * countGe 2 S ≤ selmerMoment p S := by
  induction S with
  | nil => simp [countEq, countGe, countParity, selmerMoment]
  | cons x S ih =>
    rcases x with ⟨a,b⟩
    obtain ⟨ie, ig⟩ := ih
    have h2 : a%2 = 0 ∨ a%2 = 1 := by omega
    have hbase := Nat.pow_le_pow_right (n := p) (by omega) (Nat.mod_le a 2)
    have he : p^(a%2) + (if a = r ∧ b = r then p^r - p^(r%2) else 0) ≤ p^a := by
      split
      · rename_i hr
        rw [hr.1] at hbase ⊢
        omega
      · simpa using hbase
    have hg : p^(a%2) + (if 2 ≤ a then p^2 - 1 else 0) ≤ p^a := by
      split
      · rename_i ha
        rcases h2 with h | h
        · have := Nat.pow_le_pow_right (n := p) (by omega) ha
          have hpos : 0 < p^2 := pow_pos (show 0 < p by omega) 2
          simp only [h, pow_zero]
          omega
        · have := Nat.pow_le_pow_right (n := p) (by omega) (show 3 ≤ a by omega)
          have := oddCredit p hp
          simp only [h, pow_one]
          omega
      · simpa using hbase
    rcases h2 with h | h <;>
      simp only [h, pow_zero, pow_one, countEq, countGe, countParity, selmerMoment,
        Nat.mul_add, mul_ite, mul_one, mul_zero, reduceCtorEq, if_true, if_false] at he hg ⊢ <;>
      exact ⟨by omega, by omega⟩

private lemma eqSum (r) (S : List (Nat × Nat)) :
    countEq r S = (S.map fun (a,b) => if a = r ∧ b = r then 1 else 0).sum := by
  induction S with
  | nil => rfl
  | cons x S ih => rcases x with ⟨a,b⟩; simp [countEq, ih]

private lemma paritySum (r) (S : List (Nat × Nat)) :
    countParity r S = (S.map fun x => if x.1 % 2 = r then 1 else 0).sum := by
  induction S with
  | nil => rfl
  | cons x S ih => rcases x with ⟨a,b⟩; simp [countParity, ih]

private lemma momentSum (p) (S : List (Nat × Nat)) :
    selmerMoment p S = (S.map fun x => p ^ x.1).sum := by
  induction S with
  | nil => rfl
  | cons x S ih => rcases x with ⟨a,b⟩; simp [selmerMoment, ih]

private def sample (r m k : Nat) : List (Nat × Nat) :=
  List.replicate (m - if r%2 = 0 then k else 0) (0,0) ++
  List.replicate (m - if r%2 = 1 then k else 0) (1,1) ++ List.replicate k (r,r)

private lemma sampleStats (r m k : Nat) (hr : 2 ≤ r) (hk : k ≤ m) :
    (sample r m k).length = 2*m ∧ countParity 0 (sample r m k) = m ∧
    countParity 1 (sample r m k) = m ∧ countEq r (sample r m k) = k ∧
    ∀ p : Nat, 2 ≤ p →
      selmerMoment p (sample r m k) = (p+1)*m + (p^r - p^(r%2))*k := by
  have h0 : 0 ≠ r := by omega
  have h1 : 1 ≠ r := by omega
  have h : r%2 = 0 ∨ r%2 = 1 := by omega
  rcases h with h | h <;>
    simp [sample, h, h0, h1, eqSum, paritySum, momentSum, List.sum_append,
      List.sum_const_nat] <;>
    refine ⟨by omega, by omega, ?_⟩ <;>
    first | exact ⟨by omega, ?_⟩ | skip
  all_goals
    intro p hp
    have ha := Nat.pow_le_pow_right (n := p) (by omega) (Nat.mod_le r 2)
    rw [h] at ha
    simp only [pow_zero, pow_one] at ha
    simp only [Nat.mul_sub, Nat.sub_mul, Nat.add_mul, one_mul]
    rw [Nat.mul_comm m p, Nat.mul_comm k (p^r)]
    try rw [Nat.mul_comm k p]
    have hm := Nat.mul_le_mul_left p hk
    have hrk := Nat.mul_le_mul_right k ha
    try simp only [one_mul] at hrk
    omega

end OMA.P_mo_173626

open OMA.P_mo_173626

theorem OMA.solution : type_of% @OMA.S_mo_173626.main := by
  refine ⟨scale, minimal, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    constructor
    · unfold weierstrassDisc
      ring
    · simp only [naiveHeight, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg]
      change max (4 * (3 * t.natAbs^2)^3) (27 * (2 * t.natAbs^3)^2) = _
      rw [show 4 * (3 * t.natAbs^2)^3 = 108 * t.natAbs^6 by ring,
        show 27 * (2 * t.natAbs^3)^2 = 108 * t.natAbs^6 by ring, max_self]
  · intro p hp S
    exact ⟨fun k => (geBound p hp k S).1, (geBound p hp 2 S).2⟩
  · intro p r hp _ S h0 h1 hs
    obtain ⟨he, hg⟩ := balanced p r hp S
    have h : 2 * (countParity 0 S + p * countParity 1 S) = (p+1)*S.length := calc
      _ = 2 * countParity 0 S + p * (2 * countParity 1 S) := by ring
      _ = _ := by rw [h0, h1]; ring
    have he' := Nat.mul_le_mul_left 2 (he.trans hs)
    have hg' := Nat.mul_le_mul_left 2 (hg.trans hs)
    rw [Nat.mul_add, h, ← Nat.mul_assoc] at he' hg'
    exact ⟨by omega, by omega⟩
  · intro p r hp hr
    let m := p^r - p^(r%2)
    have hs : p^2 - 1 ≤ m := by
      have h : r%2 = 0 ∨ r%2 = 1 := by omega
      rcases h with h | h
      · have := Nat.pow_le_pow_right (n := p) (by omega) hr
        simp [m, h, Nat.sub_le_sub_right this]
      · have := Nat.pow_le_pow_right (n := p) (by omega) (show 3 ≤ r by omega)
        have := oddCredit p hp
        simp only [m, h, pow_one]
        omega
    have hk : p+1 ≤ m := by
      have h := Nat.mul_le_mul_right p hp
      rw [← sq] at h
      omega
    obtain ⟨hl, h0, h1, he, hm⟩ := sampleStats r m (p+1) hr hk
    refine ⟨sample r m (p+1), by omega, by omega, by omega, ?_, by omega, ?_⟩
    · rw [hl, hm p hp]
      change (p+1)*m + m*(p+1) ≤ (p+1)*(2*m)
      exact le_of_eq (by ring)
    · rw [hl, he]
      change 2*m*(p+1) = (p+1)*(2*m)
      ring
  · intro r hr P hP
    let m := 1 + (P.map fun p => p^r).sum
    have hk : 1 ≤ m := by dsimp [m]; omega
    obtain ⟨hl, h0, h1, he, hm⟩ := sampleStats r m 1 hr hk
    refine ⟨sample r m 1, by omega, by omega, by omega, by omega, ?_⟩
    intro p hp
    have hb : p^r ≤ m := by
      have := List.le_sum_of_mem (List.mem_map_of_mem hp : p^r ∈ P.map fun q => q^r)
      dsimp [m]
      omega
    have hc : m ≤ (p+1)*m := by
      simpa using Nat.mul_le_mul_right m (show 1 ≤ p+1 by omega)
    rw [hl, hm p (hP p hp), mul_one, ← Nat.mul_assoc, Nat.mul_comm (p+1) 2, Nat.mul_assoc, two_mul]
    omega
  · intro p D hp _ 
    refine ⟨D*(p+1), ?_⟩
    intro S hs hm
    have hpow : D*(p+1) < p^(D*(p+1)) := Nat.lt_pow_self (by omega)
    have hb := (geBound p hp (D*(p+1)) S).1
    by_contra! h
    have hc : 0 < countGe (D*(p+1)) S := by
      by_contra! hz
      have he : countGe (D*(p+1)) S = 0 := by omega
      rw [he, Nat.mul_zero] at h
      omega
    have ht : (p+1) * (D * countGe (D*(p+1)) S) < p^(D*(p+1)) * countGe (D*(p+1)) S := calc
      _ = (D*(p+1)) * countGe (D*(p+1)) S := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hpow hc
    exact (not_lt_of_ge (hb.trans (hm.trans (Nat.mul_le_mul_left (p+1) h)))) ht
