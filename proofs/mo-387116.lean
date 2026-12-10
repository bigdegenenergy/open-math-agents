import OMAStatements.S_mo_387116
import Mathlib

open OMA.S_mo_387116

namespace OMA.P_mo_387116

lemma rigid {M H : Type} (a b : H → M) (h : ∀ x, a x = b x)
    (f g : M) : A1Homotopy a b f g ↔ f = g := by
  constructor
  · intro e
    induction e with
    | refl => rfl
    | step x => exact h x
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  · rintro rfl
    exact .refl _

lemma sum_zero {A} (R : RingData A) (hr : ∀ x, R.add x R.zero = x)
    (n : Nat) (f : Nat → A) (h : ∀ k, k < n → f k = R.zero) :
    finSum R n f = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum, h n (by omega), hr, ih (fun k hk => h k (by omega))]

lemma sum_single {A} (R : RingData A) (hl : ∀ x, R.add R.zero x = x)
    (hr : ∀ x, R.add x R.zero = x) (n i : Nat) (f : Nat → A)
    (hi : i < n) (h : ∀ k, k < n → k ≠ i → f k = R.zero) :
    finSum R n f = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [finSum]
    by_cases e : n = i
    · subst n
      rw [sum_zero R hr i f (fun k hk => h k (by omega) (by omega)), hl]
    · rw [h n (by omega) e, hr]
      exact ih (by omega) (fun k hk he => h k (by omega) he)

lemma support {A} (R : RingData A) (D : IsDomain R) (p q : Nat → A) (m : Nat)
    (h : polyMul R p q = polyMono R m) :
    (∃ k, p k ≠ R.zero) ∧ (∃ k, q k ≠ R.zero) := by
  have hm : polyMul R p q m = R.one := by
    rw [h, polyMono, if_pos rfl]
  constructor
  · by_contra! hp
    apply D.2.2.2.2.1
    rw [← hm]
    exact sum_zero R D.2.1 _ _ (fun k _ => by rw [hp k, D.2.2.1])
  · by_contra! hq
    apply D.2.2.2.2.1
    rw [← hm]
    exact sum_zero R D.2.1 _ _ (fun k _ => by rw [hq _, D.2.2.2.1])

lemma bounds {A} (R : RingData A) (p : Nat → A) (d : Nat)
    (hd : HasDegLe R d p) (he : ∃ k, p k ≠ R.zero) :
    ∃ l u : Nat, p l ≠ R.zero ∧ p u ≠ R.zero ∧
      (∀ k, k < l → p k = R.zero) ∧ (∀ k, u < k → p k = R.zero) := by
  classical
  refine ⟨Nat.find he, Nat.findGreatest (fun k => p k ≠ R.zero) d,
    Nat.find_spec he, ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := he
    exact Nat.findGreatest_spec (P := fun k => p k ≠ R.zero) (by by_contra! hh; exact hk (hd k hh)) hk
  · intro k hk
    by_contra h
    exact Nat.find_min he hk h
  · intro k hk
    by_cases hkd : k ≤ d
    · by_contra h
      exact (Nat.findGreatest_is_greatest hk hkd) h
    · exact hd k (by omega)

lemma endpoint {A} (R : RingData A) (D : IsDomain R) (p q : Nat → A)
    (m i j : Nat) (hp : p i ≠ R.zero) (hq : q j ≠ R.zero)
    (h : polyMul R p q = polyMono R m)
    (hz : (∀ k, k < i → p k = R.zero) ∧ (∀ k, k < j → q k = R.zero) ∨
          (∀ k, i < k → p k = R.zero) ∧ (∀ k, j < k → q k = R.zero)) :
    i + j = m ∧ R.mul (p i) (q j) = R.one := by
  have hs : polyMul R p q (i+j) = R.mul (p i) (q j) := by
    unfold polyMul
    rw [sum_single R D.1 D.2.1 _ i _ (by omega)]
    · congr 2 <;> omega
    · intro k hk hki
      rcases hz with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · by_cases e : k < i
        · rw [ha k e, D.2.2.1]
        · rw [hb _ (by omega), D.2.2.2.1]
      · by_cases e : i < k
        · rw [ha k e, D.2.2.1]
        · rw [hb _ (by omega), D.2.2.2.1]
  rw [h, polyMono] at hs
  by_cases e : i+j = m
  · rw [if_pos e] at hs
    exact ⟨e, hs.symm⟩
  · rw [if_neg e] at hs
    exact ( (D.2.2.2.2.2 _ _ hs.symm).elim hp hq ).elim

lemma intdom : IsDomain intRing := by
  simp [OMA.S_mo_387116.IsDomain, intRing, mul_eq_zero]

end OMA.P_mo_387116

open OMA.P_mo_387116

theorem OMA.solution : type_of% @OMA.S_mo_387116.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro M H a b h
    exact rigid a b h
  · intro M H n a b h
    apply rigid
    intro hs
    funext k
    exact h (hs k)
  · intro f g
    exact ⟨fun t => (1-t)*f+t*g, by simp, by simp⟩
  · intro A R D dp dq p q hp hq h
    obtain ⟨ep,eq⟩ := support R D p q 0 h
    obtain ⟨l,i,hl,hi,hlo,hup⟩ := bounds R p dp hp ep
    obtain ⟨r,j,hr,hj,hrlo,hjup⟩ := bounds R q dq hq eq
    have hzero := (endpoint R D p q 0 i j hi hj h (Or.inr ⟨hup,hjup⟩)).1
    have hc : ∀ k, 1 ≤ k → p k = R.zero := fun k hk => hup k (by omega)
    exact ⟨hc, sum_single R D.1 D.2.1 _ 0 p (by omega) (fun k _ hk => hc k (by omega))⟩
  · constructor
    · funext n
      by_cases hn : n < 3
      · interval_cases n <;> decide
      · unfold polyMul
        rw [sum_zero dualIntRing (by intro x; cases x; simp [dualIntRing, dualAdd]) _ _]
        · simp [polyMono, show n ≠ 0 by omega]
        · intro k hk
          by_cases h : k ≤ 1
          · have e : n-k ≠ 0 := by omega
            have e' : n-k ≠ 1 := by omega
            simp [nonRedUnitInv, e, e', dualIntRing, dualMul]
          · simp [nonRedUnit, show k ≠ 0 by omega, show k ≠ 1 by omega, dualIntRing, dualMul]
    · decide
  · intro m dp dq p q hp hq h
    obtain ⟨ep,eq⟩ := support intRing intdom p q m h
    obtain ⟨l,i,hl,hi,hlo,hup⟩ := bounds intRing p dp hp ep
    obtain ⟨r,j,hr,hj,hrlo,hjup⟩ := bounds intRing q dq hq eq
    obtain ⟨hm,hmul⟩ := endpoint intRing intdom p q m i j hi hj h (Or.inr ⟨hup,hjup⟩)
    have hm' := (endpoint intRing intdom p q m l r hl hr h (Or.inl ⟨hlo,hrlo⟩)).1
    have hli : l ≤ i := by by_contra! e; exact hl (hup l e)
    have hrj : r ≤ j := by by_contra! e; exact hr (hjup r e)
    have e : l = i := by omega
    refine ⟨i, p i, Int.eq_one_or_neg_one_of_mul_eq_one hmul, ?_⟩
    intro k
    by_cases hk : k = i
    · simp [hk]
    · rw [if_neg hk]
      by_cases hh : k < l
      · exact hlo k hh
      · exact hup k (by omega)
