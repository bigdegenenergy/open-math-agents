import OMAStatements.S_mo_347743
import Mathlib.Data.Sum.Order
import Mathlib.Data.Int.Order.Basic

open OMA.S_mo_347743

namespace OMA.P_mo_347743

theorem equivalence (M : DiscreteOrder) (C : Set (M.carrier → M.carrier → Prop))
    (closed : IsDelta0Closed M C) :
    (∀ R ∈ C, TI_omega2 M R) ↔
      (∀ R ∈ C, ∀ a, StrongInd M (fun b => R a b)) ∧
      (∀ R ∈ C, OrdInd M (fun a => ∀ b, R a b)) := by
  letI : LinearOrder M.carrier := M.instLinearOrder
  constructor
  · intro ti
    constructor
    · intro R hR a step
      exact ti (fun _ b => R a b) (closed.2 R hR a)
        (fun x b prev => step b (fun y hy => prev x y (Or.inr ⟨rfl, hy⟩))) M.zero
    · intro R hR base step
      have bounded := ti (fun a b => ∀ x, x ≤ a → R x b) (closed.1 R hR)
      intro a₀ b₀
      refine bounded ?_ a₀ b₀ a₀ le_rfl
      intro a b prev x hx
      rcases M.zero_or_succ a with ha | ⟨p, ha⟩
      · subst a
        have h : x = M.zero := le_antisymm hx (M.zero_le x)
        subst x
        exact base b
      · subst a
        have hp : p < M.succ p := M.lt_succ p
        have prior (y : M.carrier) := prev p y (Or.inl hp)
        rcases lt_or_eq_of_le hx with h | rfl
        · exact prior b x ((M.lt_succ_iff x p).mp h)
        · exact step p (fun y => prior y p le_rfl) b
  · rintro ⟨strong, ord⟩ R hR progress
    have all := ord (fun a b => ∀ x, x ≤ a → R x b) (closed.1 R hR)
    have base : ∀ b x, x ≤ M.zero → R x b := by
      have row : ∀ b, R M.zero b := by
        apply strong R hR M.zero
        intro b prev
        apply progress M.zero b
        intro x y h
        rcases h with h | ⟨rfl, h⟩
        · exact (not_lt_of_ge (M.zero_le x) h).elim
        · exact prev y h
      intro b x hx
      have h : x = M.zero := le_antisymm hx (M.zero_le x)
      subst x
      exact row b
    have step (a : M.carrier) (ha : ∀ b x, x ≤ a → R x b) :
        ∀ b x, x ≤ M.succ a → R x b := by
      have row : ∀ b, R (M.succ a) b := by
        apply strong R hR (M.succ a)
        intro b prev
        apply progress (M.succ a) b
        intro x y h
        rcases h with h | ⟨rfl, h⟩
        · exact ha y x ((M.lt_succ_iff x a).mp h)
        · exact prev y h
      intro b x hx
      rcases lt_or_eq_of_le hx with h | rfl
      · exact ha b x ((M.lt_succ_iff x a).mp h)
      · exact row b
    exact fun a b => all base step a b a le_rfl

abbrev Carrier := Lex (ℕ ⊕ ℤ)

def successor : Carrier → Carrier
  | Sum.inlₗ n => Sum.inlₗ (n + 1)
  | Sum.inrₗ z => Sum.inrₗ (z + 1)

def model : DiscreteOrder where
  carrier := Carrier
  instLinearOrder := inferInstance
  zero := Sum.inlₗ 0
  succ := successor
  zero_le x := by
    change (Sum.inlₗ 0 : Carrier) ≤ x
    cases x with
    | inl n => exact Sum.Lex.inl_le_inl_iff.mpr (Nat.zero_le n)
    | inr z => exact Sum.Lex.inl_le_inr 0 z
  lt_succ x := by
    change x < successor x
    cases x with
    | inl n => exact Sum.Lex.inl_lt_inl_iff.mpr (by omega)
    | inr z => exact Sum.Lex.inr_lt_inr_iff.mpr (by omega)
  lt_succ_iff x y := by
    change (x < successor y) ↔ x ≤ y
    cases x <;> cases y
    next n m =>
        change (Sum.inlₗ n : Carrier) < Sum.inlₗ (m + 1) ↔ (Sum.inlₗ n : Carrier) ≤ Sum.inlₗ m
        rw [Sum.Lex.inl_lt_inl_iff, Sum.Lex.inl_le_inl_iff]
        omega
    · exact ⟨fun _ => Sum.Lex.inl_le_inr _ _, fun _ => Sum.Lex.inl_lt_inr _ _⟩
    · exact ⟨fun h => (Sum.Lex.not_inr_lt_inl h).elim,
        fun h => (Sum.Lex.not_inr_le_inl h).elim⟩
    next z w =>
        change (Sum.inrₗ z : Carrier) < Sum.inrₗ (w + 1) ↔ (Sum.inrₗ z : Carrier) ≤ Sum.inrₗ w
        rw [Sum.Lex.inr_lt_inr_iff, Sum.Lex.inr_le_inr_iff]
        omega
  zero_or_succ x := by
    cases x with
    | inl n =>
      cases n with
      | zero => exact Or.inl rfl
      | succ n => exact Or.inr ⟨Sum.inlₗ n, rfl⟩
    | inr z =>
      exact Or.inr ⟨Sum.inrₗ (z - 1), congrArg Sum.inrₗ (show z = z - 1 + 1 by omega)⟩

def initial : Carrier → Prop
  | Sum.inlₗ _ => True
  | Sum.inrₗ _ => False

theorem failures : ∃ (M : DiscreteOrder) (R : M.carrier → M.carrier → Prop),
    ¬ TI_omega2 M R ∧ ¬ OrdInd M (fun a => ∀ b, R a b) := by
  refine ⟨model, fun a _ => initial a, ?_, ?_⟩
  · intro ti
    have all := ti (fun a _ prev => ?_)
    · exact all (Sum.inrₗ 0) model.zero
    · cases a with
      | inl n => trivial
      | inr z =>
        exact prev (Sum.inrₗ (z - 1)) model.zero
          (Or.inl (Sum.Lex.inr_lt_inr_iff.mpr (by omega)))
  · intro ind
    have all := ind (fun _ => True.intro) (fun a ha _ => ?_)
    · exact all (Sum.inrₗ 0) model.zero
    · cases a with
      | inl n => trivial
      | inr z => exact (ha model.zero).elim

end OMA.P_mo_347743

theorem OMA.solution : type_of% @OMA.S_mo_347743.main := by
  exact ⟨OMA.P_mo_347743.equivalence, OMA.P_mo_347743.failures⟩
