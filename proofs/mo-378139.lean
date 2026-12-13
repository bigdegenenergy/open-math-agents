import OMAStatements.S_mo_378139
import Mathlib.Data.Set.Finite.Lattice

open OMA.S_mo_378139
open Set

theorem OMA.solution : type_of% @OMA.S_mo_378139.main := by
  classical
  intro A hinf hfin
  let D (n : ℕ) := A n \ (⋃ i ∈ {i : ℕ | i < n}, A n ∩ A i)
  have hD (n : ℕ) : (D n).Infinite := by
    apply (hinf n).sdiff
    exact (finite_lt_nat n).biUnion fun i hi => hfin n i (Nat.ne_of_gt hi)
  have hmem {x n : ℕ} (hx : x ∈ D n) : x ∈ A n := hx.1
  have havoid {x i n : ℕ} (hi : i < n) (hx : x ∈ D n) : x ∉ A i := by
    intro hxi
    exact hx.2 (mem_iUnion_of_mem i (mem_iUnion_of_mem hi ⟨hmem hx, hxi⟩))
  choose f hf using fun n => (hD n).nonempty
  refine ⟨(range f)ᶜ, ?_, ?_⟩
  · intro n
    apply ((hD n).sdiff (finite_singleton (f n))).mono
    intro x hx
    refine ⟨hmem hx.1, ?_⟩
    change x ∉ range f
    rintro ⟨i, rfl⟩
    rcases lt_trichotomy i n with hi | rfl | hi
    · exact havoid hi hx.1 (hmem (hf i))
    · exact hx.2 (mem_singleton _)
    · exact havoid hi (hf i) (hmem hx.1)
  · intro n hn
    exact (hn (hmem (hf n))) ⟨n, rfl⟩
