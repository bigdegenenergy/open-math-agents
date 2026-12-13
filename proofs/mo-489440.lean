import OMAStatements.S_mo_489440

open OMA.S_mo_489440

namespace OMA.P_mo_489440

lemma bounded_recursion (g : ℕ → ℕ → ℕ) (hg : Primrec₂ g)
    (op : ℕ → ℕ → ℕ) (hop : Primrec₂ op) (base : ℕ) :
    Primrec₂ (fun x (n : ℕ) => n.rec (motive := fun _ => ℕ) base (fun i acc => op acc (g x i))) :=
  Primrec.nat_rec (Primrec.const base)
    (hop.comp₂ (Primrec.snd.comp₂ Primrec₂.right)
      (hg.comp₂ Primrec₂.left (Primrec.fst.comp₂ Primrec₂.right)))

end OMA.P_mo_489440

open OMA.P_mo_489440

theorem OMA.solution : type_of% @OMA.S_mo_489440.main := by
  constructor
  · intro g hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (bounded_recursion g hg _ Primrec.nat_add 0).of_eq ?_
      intro x n
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (· + g x n) ih
    · refine (bounded_recursion g hg _ Primrec.nat_mul 1).of_eq ?_
      intro x n
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (· * g x n) ih
    · intro x n
      induction n with
      | zero => simp [bAll]
      | succ n ih =>
        simp only [bAll, Nat.add_eq_zero_iff, ih]
        constructor
        · rintro ⟨h, hn⟩ i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact h i hi
          · exact hn
        · intro h
          exact ⟨fun i hi => h i (Nat.lt.step hi), h n (Nat.lt_succ_self n)⟩
    · intro x n
      induction n with
      | zero => simp [bEx]
      | succ n ih =>
        simp only [bEx, Nat.mul_eq_zero, ih]
        constructor
        · rintro (⟨i, hi, hz⟩ | hn)
          · exact ⟨i, Nat.lt.step hi, hz⟩
          · exact ⟨n, Nat.lt_succ_self n, hn⟩
        · rintro ⟨i, hi, hz⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact Or.inl ⟨i, hi, hz⟩
          · exact Or.inr hz
  · intro g hg
    refine ⟨Nat.unpaired g, Primrec₂.unpaired.mpr hg, ?_⟩
    constructor
    · intro h n
      exact h n.unpair.1 n.unpair.2
    · intro h x y
      simpa only [Nat.unpaired, Nat.unpair_pair] using h (Nat.pair x y)
