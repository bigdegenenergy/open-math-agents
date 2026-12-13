import OMAStatements.S_mo_323430
import Mathlib.LinearAlgebra.Countable

open OMA.S_mo_323430

theorem OMA.solution : type_of% @OMA.S_mo_323430.main := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro h
  letI : Module.Finite ℤ (ℕ → ℤ) := Module.Finite.iff_addGroup_fg.mpr h
  obtain ⟨f, hf⟩ := countable_iff_exists_surjective.mp
    (Finsupp.Countable.of_moduleFinite (R := ℤ) (M := ℕ → ℤ))
  obtain ⟨n, hn⟩ := hf (fun i => f i i + 1)
  have he : f n n = f n n + 1 := congrFun hn n
  omega
