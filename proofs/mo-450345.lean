import OMAStatements.S_mo_450345
import Mathlib

open OMA.S_mo_450345

namespace OMA.P_mo_450345

lemma bar_bar (f : Laurent) : lBar (lBar f) = f := by
  funext k
  simp [lBar]

lemma bar_one : lBar lOne = lOne := by
  funext k
  simp [lBar, lOne]

lemma bar_shift (d : Int) (f : Laurent) :
    lBar (lShift d f) = lShift (-d) (lBar f) := by
  funext k
  change f (-k - d) = f (-(k - -d))
  congr 1
  omega

lemma negative_shift (d : Int) (f : Laurent) (hd : d ≤ 0) (hf : isNegDeg f) :
    isNegDeg (lShift d f) := by
  intro k hk
  exact hf (k - d) (by omega)

lemma negative_sub {f g : Laurent} (hf : isNegDeg f) (hg : isNegDeg g) :
    isNegDeg (lSub f g) := by
  intro k hk
  simp [lSub, lAdd, lNeg, hf k hk, hg k hk]

lemma sub_eq_zero_iff (f g : Laurent) : lSub f g = lZero ↔ f = g := by
  constructor
  · intro h
    funext k
    have hk := congrFun h k
    change f k + -(g k) = 0 at hk
    omega
  · rintro rfl
    funext k
    simp [lSub, lAdd, lNeg, lZero]

lemma negative_fixed (f : Laurent) (hb : isBarInv f) (hn : isNegDeg f) : f = lZero := by
  funext k
  change f k = 0
  by_cases hk : 0 ≤ k
  · exact hn k hk
  · have he := congrFun hb k
    change f (-k) = f k at he
    exact he.symm.trans (hn (-k) (by omega))

lemma triangular_zero (barM : (Nat → Laurent) → (Nat → Laurent)) (n : Nat)
    (x : Nat → Laurent) (ht : isUpperTriBar barM) (hb : barM x = x)
    (hs : ∀ j, n ≤ j → x j = lZero) (hn : ∀ j, isNegDeg (x j)) :
    ∀ j, x j = lZero := by
  induction n with
  | zero => exact fun j => hs j (Nat.zero_le j)
  | succ n ih =>
    have htop : x n = lZero :=
      negative_fixed (x n) ((ht.2 x n hs).symm.trans (congrFun hb n)) (hn n)
    apply ih
    intro j hj
    by_cases h : j = n
    · exact h ▸ htop
    · exact hs j (by omega)

lemma canonical_unique (barM : (Nat → Laurent) → (Nat → Laurent)) (i : Nat)
    (b₁ b₂ : Nat → Laurent) (ht : isUpperTriBar barM)
    (h₁ : isCanonicalAt barM i b₁) (h₂ : isCanonicalAt barM i b₂) :
    ∀ j, b₁ j = b₂ j := by
  have hb : barM (vSub b₁ b₂) = vSub b₁ b₂ := by
    rw [ht.1, h₁.1, h₂.1]
  have hs : ∀ j, i ≤ j → vSub b₁ b₂ j = lZero := by
    intro j hj
    apply (sub_eq_zero_iff _ _).2
    rcases eq_or_lt_of_le hj with rfl | hj
    · exact h₁.2.1.trans h₂.2.1.symm
    · exact (h₁.2.2.1 j hj).trans (h₂.2.2.1 j hj).symm
  have hn : ∀ j, isNegDeg (vSub b₁ b₂ j) := by
    intro j
    by_cases hj : j < i
    · exact negative_sub (h₁.2.2.2 j hj) (h₂.2.2.2 j hj)
    · rw [hs j (by omega)]
      exact fun _ _ => rfl
  intro j
  exact (sub_eq_zero_iff _ _).1 (triangular_zero barM i _ ht hb hs hn j)

lemma sl2_involution (x : Laurent × Laurent) : barSL2 (barSL2 x) = x := by
  apply Prod.ext
  · funext k
    simp only [barSL2, lAdd, lSub, lNeg, lShift, lBar, neg_neg]
    rw [show -(-k - -1) = k - 1 by omega, show -(-k - 1) = k - -1 by omega]
    omega
  · exact bar_bar x.2

lemma sl2_unit : barSL2 (lOne, lZero) = (lOne, lZero) := by
  apply Prod.ext
  · funext k
    simp [barSL2, bar_one, lAdd, lSub, lNeg, lShift, lBar, lOne, lZero]
  · rfl

lemma sl2_fixed : barSL2 (lShift (-1) lOne, lOne) = (lShift (-1) lOne, lOne) := by
  apply Prod.ext
  · funext k
    simp only [barSL2, bar_shift, bar_one, neg_neg, lAdd, lSub, lNeg, lShift]
    omega
  · exact bar_one

lemma sl2_negative : isNegDeg (lShift (-1) lOne) := by
  intro k hk
  have h : k - -1 ≠ 0 := by omega
  exact if_neg h

lemma sl2_unique (p : Laurent) (hp : isNegDeg p)
    (hb : barSL2 (p, lOne) = (p, lOne)) : p = lShift (-1) lOne := by
  apply (sub_eq_zero_iff _ _).1
  apply negative_fixed
  · funext k
    have h := congrFun (congrArg Prod.fst hb) k
    have h' := congrFun (congrArg Prod.fst sl2_fixed) k
    simp only [barSL2, lAdd, lSub, lNeg] at h h'
    change lBar p k + -(lBar (lShift (-1) lOne) k) = p k + -(lShift (-1) lOne k)
    omega
  · exact negative_sub hp sl2_negative

end OMA.P_mo_450345

open OMA.P_mo_450345

theorem OMA.solution : type_of% @OMA.S_mo_450345.main := by
  refine ⟨⟨bar_bar, fun _ _ => rfl, fun _ => rfl, bar_one, bar_shift, fun _ _ => rfl,
    ?_, ?_, negative_shift, negative_fixed⟩, triangular_zero, canonical_unique,
    sl2_involution, sl2_unit, sl2_fixed, sl2_negative, sl2_unique⟩
  · intro f g hf hg k hk
    simp [lAdd, hf k hk, hg k hk]
  · intro f hf k hk
    simp [lNeg, hf k hk]
