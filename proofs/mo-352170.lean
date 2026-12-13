import OMAStatements.S_mo_352170
import Mathlib.Order.Monotone.Basic

open OMA.S_mo_352170

theorem OMA.solution : type_of% @OMA.S_mo_352170.main := by
  intro T inst hPruned hNoChain
  have noPlay (U : ℕ → Set T) (hU : IsValidPlay U) : False := by
    obtain ⟨start, _⟩ := (hU.1 0).2
    let next (t : T) : T := Classical.choose (hPruned t)
    let chain (n : ℕ) : T := Nat.rec start (fun _ t => next t) n
    apply hNoChain
    refine ⟨chain, strictMono_nat_of_lt_succ (fun n => ?_)⟩
    exact Classical.choose_spec (hPruned (chain n))
  refine ⟨?_, fun U hU => (noPlay U hU).elim, fun U hU => (noPlay U hU).elim⟩
  intro U hOpen hNonempty
  obtain ⟨t, ht⟩ := hNonempty
  obtain ⟨s, hts⟩ := hPruned t
  refine ⟨⟨cone s, s, hOpen t ht s hts.le, ⟨t, ht, hts⟩, rfl⟩, ?_⟩
  rintro V ⟨a, ha, _, rfl⟩
  exact ⟨fun x hx y hxy => le_trans hx hxy, ⟨a, le_rfl⟩, fun _ hx => hOpen a ha _ hx⟩
