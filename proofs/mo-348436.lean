import OMAStatements.S_mo_348436
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.Topology.Category.TopCat.Limits.Products

open OMA.S_mo_348436
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_348436.main := by
  have hCantor : ¬ DiscreteTopology (ℕ → Bool) := by
    intro h
    let f : ℕ → Bool := fun _ => false
    have hopen : IsOpen ({f} : Set (ℕ → Bool)) := isOpen_discrete _
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hopen f (Set.mem_singleton f)
    obtain ⟨n, hn⟩ := I.exists_notMem
    let g : ℕ → Bool := fun i => if i = n then true else false
    have hg : g ∈ (I : Set ℕ).pi u := by
      intro i hi
      have hi' : i ∈ I := hi
      have hin : i ≠ n := fun e => hn (e ▸ hi')
      simpa [g, f, hin] using (hu i hi').2
    have heq : g = f := Set.mem_singleton_iff.mp (hsub hg)
    simpa [g, f] using congrFun heq n
  refine ⟨hCantor, ?_⟩
  intro h
  let F : ℕ → Type := fun _ => Bool
  let T := Types.productLimitCone F
  let α : ℕ → TopCat := fun i => TopCat.discrete.obj (F i)
  let e := Discrete.compNatIsoDiscrete F TopCat.discrete
  let c := TopCat.discrete.mapCone T.cone
  have hc : IsLimit c := isLimitOfPreserves TopCat.discrete T.isLimit
  have hc' : IsLimit ((Cone.postcompose e.hom).obj c) :=
    (IsLimit.postcomposeHomEquiv e c).symm hc
  let iso := hc'.conePointUniqueUpToIso (TopCat.piFanIsLimit α)
  exact hCantor ((TopCat.homeoOfIso iso).discreteTopology_iff.mp
    (inferInstance : DiscreteTopology (TopCat.discrete.obj (ℕ → Bool))))
