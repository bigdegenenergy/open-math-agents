import OMAStatements.S_mo_297841

open OMA.S_mo_297841

namespace OMA.P_mo_297841

def flip (f : ℕ → Bool) : List Bool → List Bool
  | [] => []
  | b :: u => (b ^^ f 0) :: flip (fun n => f (n + 1)) u

theorem xor_twice (b c : Bool) : ((b ^^ c) ^^ c) = b := by
  cases b <;> cases c <;> rfl

theorem xor_eq_iff (a b c : Bool) : (a ^^ c) = (b ^^ c) ↔ a = b := by
  constructor
  · intro h
    simpa only [xor_twice] using congrArg (fun x => x ^^ c) h
  · rintro rfl
    rfl

theorem flip_twice (f : ℕ → Bool) (u : List Bool) : flip f (flip f u) = u := by
  induction u generalizing f with
  | nil => rfl
  | cons b u ih => simp only [flip, xor_twice, ih]

theorem flip_prefix (f : ℕ → Bool) (u v : List Bool) :
    u <+: v ↔ flip f u <+: flip f v := by
  induction u generalizing f v with
  | nil => simp [flip]
  | cons a u ih =>
    cases v with
    | nil => simp [flip]
    | cons b v =>
      simp only [flip, List.cons_prefix_cons, xor_eq_iff]
      rw [← ih (fun n => f (n + 1)) v]

theorem flip_injective : Function.Injective flip := by
  intro f g h
  funext n
  induction n generalizing f g with
  | zero =>
    have hh := congrArg (fun k : List Bool → List Bool => k [false]) h
    simpa only [flip, Bool.false_xor, List.cons.injEq, and_true] using hh
  | succ n ih =>
    apply ih
    funext u
    exact congrArg List.tail (congrArg (fun k : List Bool → List Bool => k (false :: u)) h)

def treeAut (f : ℕ → Bool) : BinaryTreeAut :=
  ⟨{ toFun := flip f
     invFun := flip f
     left_inv := flip_twice f
     right_inv := flip_twice f }, flip_prefix f⟩

theorem treeAut_injective : Function.Injective treeAut := by
  intro f g h
  apply flip_injective
  exact congrArg (fun a : BinaryTreeAut => a.1.toFun) h

end OMA.P_mo_297841

open OMA.P_mo_297841

theorem OMA.solution : type_of% @OMA.S_mo_297841.main := by
  refine ⟨?_, treeAut, treeAut_injective, flip_twice⟩
  intro hc
  letI : Countable BinaryTreeAut := hc
  letI : Countable (ℕ → Bool) := treeAut_injective.countable
  obtain ⟨enumerate, h⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := h (fun i => !(enumerate i i))
  have hn' : enumerate n n = !(enumerate n n) :=
    congrArg (fun k : ℕ → Bool => k n) hn
  exact (Bool.eq_not_self _).mp hn'
