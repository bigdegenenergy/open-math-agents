import OMAStatements.S_mo_227807
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

open OMA.S_mo_227807

theorem OMA.solution : type_of% @OMA.S_mo_227807.main := by
  intro R M _ _ _ A hA
  constructor
  · intro hmax x
    refine ⟨?_, fun hx a ha => hA a ha x hx⟩
    intro hx
    let s : Set M := insert x (A : Set M)
    have hs : ∀ u ∈ s, ∀ v ∈ s, u * v = v * u := by
      intro u hu v hv
      rcases Set.mem_insert_iff.mp hu with rfl | huA
      · rcases Set.mem_insert_iff.mp hv with rfl | hvA
        · rfl
        · exact (hx v hvA).symm
      · rcases Set.mem_insert_iff.mp hv with rfl | hvA
        · exact hx u huA
        · exact hA u huA v hvA
    have hsub : A ≤ Algebra.adjoin R s := by
      intro a ha
      exact Algebra.subset_adjoin (Set.mem_insert_of_mem x ha)
    have hcomm : ∀ u ∈ Algebra.adjoin R s, ∀ v ∈ Algebra.adjoin R s,
        u * v = v * u := by
      intro u hu v hv
      exact Set.centralizer_centralizer_comm_of_comm hs u
        (Algebra.adjoin_le_centralizer_centralizer R s hu) v
        (Algebra.adjoin_le_centralizer_centralizer R s hv)
    rw [← hmax (Algebra.adjoin R s) hcomm hsub]
    exact Algebra.subset_adjoin (Set.mem_insert x (A : Set M))
  · intro hcentr B hB hAB
    apply le_antisymm _ hAB
    intro x hx
    exact (hcentr x).mp fun a ha => hB a (hAB ha) x hx
