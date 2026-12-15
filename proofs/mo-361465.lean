import OMAStatements.S_mo_361465

open OMA.S_mo_361465

namespace OMA.P_mo_361465

def encode {M : Type} (A : FullPA M) : Nat → M
  | 0 => A.zero
  | n + 1 => A.succ (encode A n)

theorem model_induction {M : Type} (A : FullPA M) (P : M → Prop)
    (hzero : P A.zero) (hsucc : ∀ x, P x → P (A.succ x)) : ∀ x, P x :=
  A.induction {x | P x} hzero hsucc

theorem encode_bijective {M : Type} (A : FullPA M) :
    Function.Bijective (encode A) := by
  constructor
  · intro n
    induction n with
    | zero =>
      intro m h
      cases m with
      | zero => rfl
      | succ m =>
        exact (A.succ_ne_zero (encode A m) h.symm).elim
    | succ n ih =>
      intro m h
      cases m with
      | zero =>
        exact (A.succ_ne_zero (encode A n) h).elim
      | succ m =>
        exact congrArg Nat.succ (ih (A.succ_injective h))
  · apply model_induction A (fun x => ∃ n, encode A n = x)
    · exact ⟨0, rfl⟩
    · intro x hx
      obtain ⟨n, rfl⟩ := hx
      exact ⟨n + 1, rfl⟩

end OMA.P_mo_361465

open OMA.P_mo_361465

theorem OMA.solution : type_of% @OMA.S_mo_361465.main := by
  intro M₁ M₂ A B
  constructor
  · let eA := Equiv.ofBijective (encode A) (encode_bijective A)
    let eB := Equiv.ofBijective (encode B) (encode_bijective B)
    let e := eA.symm.trans eB
    have hencode (n : Nat) : e (encode A n) = encode B n := by
      change eB (eA.symm (eA n)) = eB n
      rw [Equiv.symm_apply_apply]
    have hzero : e A.zero = B.zero := hencode 0
    have hsucc (x : M₁) : e (A.succ x) = B.succ (e x) := by
      obtain ⟨n, rfl⟩ := (encode_bijective A).2 x
      calc
        e (A.succ (encode A n)) = encode B (n + 1) := hencode (n + 1)
        _ = B.succ (e (encode A n)) := congrArg B.succ (hencode n).symm
    have hadd (x : M₁) : ∀ y, e (A.add x y) = B.add (e x) (e y) := by
      apply model_induction A
      · rw [A.add_zero, hzero, B.add_zero]
      · intro y ih
        rw [A.add_succ, hsucc, ih, hsucc, B.add_succ]
    have hmul (x : M₁) : ∀ y, e (A.mul x y) = B.mul (e x) (e y) := by
      apply model_induction A
      · rw [A.mul_zero, hzero, B.mul_zero]
      · intro y ih
        rw [A.mul_succ, hadd, ih, hsucc, B.mul_succ]
    exact ⟨⟨e, hzero, hsucc, hadd, hmul⟩⟩
  · intro f g
    apply model_induction A
    · rw [f.map_zero, g.map_zero]
    · intro x ih
      rw [f.map_succ, g.map_succ, ih]
