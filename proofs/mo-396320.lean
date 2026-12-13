import OMAStatements.S_mo_396320
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Algebra.GroupWithZero.Units.Fintype

open OMA.S_mo_396320

theorem OMA.solution : type_of% @OMA.S_mo_396320.main := by
  intro F _ _
  refine ⟨inferInstance, ?_⟩
  intro n
  change Nat.card (powMonoidHom n : Fˣ →* Fˣ).ker = Nat.gcd n (Fintype.card F - 1)
  rw [IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.card_eq_fintype_card, Nat.gcd_comm]
