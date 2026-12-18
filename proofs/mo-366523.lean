import OMAStatements.S_mo_366523
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Irreducible

open OMA.S_mo_366523
open Set

theorem OMA.solution : type_of% @OMA.S_mo_366523.main := by
  let A := CofiniteTopology ℕ
  let e : ℕ ≃ A := CofiniteTopology.of
  letI : Countable A := e.countable_iff.mp inferInstance
  letI : Infinite A := e.infinite_iff.mp inferInstance
  letI : SecondCountableTopology A :=
    TopologicalSpace.isTopologicalBasis_opens.secondCountableTopology (by
      have hfinite : {s : Set A | s.Finite}.Countable := Set.Countable.ofPred_finite
      refine ((countable_singleton (∅ : Set A)).union
        (hfinite.image fun s : Set A => sᶜ)).mono ?_
      intro s hs
      rcases CofiniteTopology.isOpen_iff'.mp hs with h | h
      · exact Or.inl h
      · exact Or.inr ⟨sᶜ, h, compl_compl s⟩)
  exact ⟨⟨inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance⟩⟩
