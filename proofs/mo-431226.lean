import OMAStatements.S_mo_431226
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_431226

namespace OMA.P_mo_431226

def inst (A : AbGroup) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  nsmul := nsmul A
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := fun z a => match z with
    | Int.ofNat n => nsmul A n a
    | Int.negSucc n => A.neg (nsmul A (n + 1) a)
  zsmul_zero' := by intros; rfl
  zsmul_succ' := by intros; rfl
  zsmul_neg' := by intros; rfl
  neg_add_cancel := fun a => by
    show A.add (A.neg a) a = A.zero
    rw [A.add_comm]; exact A.add_neg a
  add_comm := A.add_comm

theorem hz (A : AbGroup) (k : Nat) : nsmul A k A.zero = A.zero := by
  induction k with
  | zero => rfl
  | succ k ih => show A.add (nsmul A k A.zero) A.zero = A.zero; rw [ih, A.add_zero]

theorem hnz (A : AbGroup) : A.neg A.zero = A.zero := by
  letI := inst A
  show -(0 : A.Carrier) = 0
  exact neg_zero

theorem eqsub (A : AbGroup) (x y : A.Carrier) (h : A.add x (A.neg y) = A.zero) : x = y := by
  letI := inst A
  change x + -y = 0 at h
  exact add_neg_eq_zero.mp h

theorem L5 (A : AbGroup) (x y : A.Carrier) :
    x = A.add A.zero (A.add y (A.neg (A.add y (A.neg x)))) := by
  letI := inst A
  show x = 0 + (y + -(y + -x))
  abel

theorem L6 (A : AbGroup) (x c : A.Carrier) : x = A.add (A.add x (A.neg c)) c := by
  letI := inst A
  show x = (x + -c) + c
  abel

theorem castZero {A B : AbGroup} (h : A = B) (x : A.Carrier) :
    (h ▸ x : B.Carrier) = B.zero ↔ x = A.zero := by
  subst h; rfl

def back (A : AbGroup) (divK : A.Carrier → A.Carrier) (f : Nat → A.Carrier) (N : Nat) :
    Nat → A.Carrier
  | 0 => A.zero
  | j + 1 => divK (A.add (back A divK f N j) (A.neg (f (N - j))))

def cc (A : AbGroup) (divK : A.Carrier → A.Carrier) (f : Nat → A.Carrier) (N : Nat)
    (m : Nat) : A.Carrier := back A divK f N (N - m)

theorem hkey (A : AbGroup) (divK : A.Carrier → A.Carrier) (f : Nat → A.Carrier) (N m : Nat)
    (hm : m < N) :
    cc A divK f N m = divK (A.add (cc A divK f N (m + 1)) (A.neg (f (m + 1)))) := by
  unfold cc
  rw [show N - m = N - (m + 1) + 1 by omega, back]
  rw [show N - (N - (m + 1)) = m + 1 by omega]

theorem hcz (A : AbGroup) (divK : A.Carrier → A.Carrier) (f : Nat → A.Carrier) (N m : Nat)
    (hm : N ≤ m) : cc A divK f N m = A.zero := by
  unfold cc
  rw [show N - m = 0 by omega]
  rfl

end OMA.P_mo_431226

open OMA.P_mo_431226 in
theorem OMA.solution : type_of% @OMA.S_mo_431226.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L H n
    exact ⟨L.exact_pi0 H n, L.exact_piM H n, fun w => (L.exact_pi1 H n w).symm⟩
  · intro A k a h m
    induction m with
    | zero => exact h 0
    | succ m ih =>
      have h1 := h (m + 1)
      change A.add (a (m + 1)) (A.neg (nsmul A k (a m))) = A.zero at h1
      rw [ih, hz, hnz, A.add_zero] at h1
      exact h1
  · intro L H n hinj
    refine ⟨?_, L.exact_pi0 H n⟩
    intro z
    have h1 := (L.exact_pi1 H n ((L.bdry H n).toFun z)).mpr ⟨z, rfl⟩
    exact (L.exact_piM H n z).mp (hinj _ h1)
  · intro L H n k h1 h2 hp1 hp2
    refine ⟨?_, ?_⟩
    · intro x
      rw [L.exact_pi0 H n x]
      exact exists_congr (fun y => by rw [hp1 y])
    · intro w
      rw [← L.exact_pi1 H n w, hp2 w]
      exact castZero h2 _
  · intro A k divK hd1 hd2
    refine ⟨?_, ?_⟩
    · rintro a ⟨c, ⟨N, hN⟩, hc⟩
      have h0 := hc 0
      change a = A.add A.zero (c 0) at h0
      rw [A.zero_add] at h0
      have hrec : ∀ m, c (m + 1) = nsmul A k (c m) := by
        intro m
        have h1 := hc (m + 1)
        change A.zero = A.add A.zero (A.add (c (m + 1)) (A.neg (nsmul A k (c m)))) at h1
        rw [A.zero_add] at h1
        exact eqsub A _ _ h1.symm
      have claim : ∀ j m, N ≤ m + j → c m = A.zero := by
        intro j
        induction j with
        | zero => intro m hm; exact hN m (by omega)
        | succ j ih =>
          intro m hm
          have h3 := ih (m + 1) (by omega)
          have hk : nsmul A k (c m) = A.zero := (hrec m).symm.trans h3
          calc c m = divK (nsmul A k (c m)) := (hd2 _).symm
            _ = divK (nsmul A k A.zero) := by rw [hk, hz]
            _ = A.zero := hd2 _
      rw [h0]
      exact claim N 0 (by omega)
    · rintro f ⟨N, hN⟩
      refine ⟨A.add (f 0) (A.neg (cc A divK f N 0)), cc A divK f N, ⟨N, fun m hm => hcz A divK f N m hm⟩, ?_⟩
      intro m
      cases m with
      | zero =>
        show f 0 = A.add (A.add (f 0) (A.neg (cc A divK f N 0))) (cc A divK f N 0)
        exact L6 A _ _
      | succ m =>
        show f (m + 1) = A.add A.zero
          (A.add (cc A divK f N (m + 1)) (A.neg (nsmul A k (cc A divK f N m))))
        by_cases hm : m < N
        · rw [hkey A divK f N m hm, hd1]
          exact L5 A _ _
        · rw [hN (m + 1) (by omega), hcz A divK f N m (by omega), hcz A divK f N (m + 1) (by omega),
            hz, hnz, A.add_zero, A.zero_add]
