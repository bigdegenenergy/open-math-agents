import OMAStatements.S_mo_321481
import Mathlib.Topology.Neighborhoods
import Mathlib.Order.BooleanAlgebra.Defs

-- Credit: @bigdegenenergy

namespace OMA.RegClosedProof

open Set
open OMA.S_mo_321481 (RegClosed)

variable {X : Type} [TopologicalSpace X]

private theorem closed_of_rc (A : RegClosed X) : IsClosed A.1 :=
  A.2 ▸ isClosed_closure

private theorem regular_closure {U : Set X} (hU : IsOpen U) :
    closure (interior (closure U)) = closure U :=
  Subset.antisymm isClosed_closure.closure_interior_subset
    (closure_mono hU.subset_interior_closure)

private def rcSup (A B : RegClosed X) : RegClosed X :=
  ⟨A.1 ∪ B.1, Subset.antisymm
    ((closed_of_rc A).union (closed_of_rc B)).closure_interior_subset (by
      calc
        A.1 ∪ B.1 = closure (interior A.1) ∪ closure (interior B.1) :=
          congrArg₂ (· ∪ ·) A.2.symm B.2.symm
        _ = closure (interior A.1 ∪ interior B.1) := closure_union.symm
        _ ⊆ closure (interior (A.1 ∪ B.1)) :=
          closure_mono ((isOpen_interior.union isOpen_interior).subset_interior_iff.mpr
            (union_subset_union interior_subset interior_subset)))⟩

private def rcInf (A B : RegClosed X) : RegClosed X :=
  ⟨closure (interior (A.1 ∩ B.1)), regular_closure isOpen_interior⟩

private def rcCompl (A : RegClosed X) : RegClosed X :=
  ⟨closure A.1ᶜ, regular_closure (closed_of_rc A).isOpen_compl⟩

private def rcBot : RegClosed X := ⟨∅, by simp⟩
private def rcTop : RegClosed X := ⟨univ, by simp⟩

private theorem rcInf_subset (A B : RegClosed X) :
    (rcInf A B).1 ⊆ A.1 ∩ B.1 :=
  ((closed_of_rc A).inter (closed_of_rc B)).closure_interior_subset

private def rcLattice : Lattice (RegClosed X) where
  le A B := A.1 ⊆ B.1
  le_refl _ := Subset.rfl
  le_trans _ _ _ := Subset.trans
  le_antisymm _ _ h k := Subtype.ext (Subset.antisymm h k)
  sup := rcSup
  le_sup_left _ _ := subset_union_left
  le_sup_right _ _ := subset_union_right
  sup_le _ _ _ := union_subset
  inf := rcInf
  inf_le_left A B := (rcInf_subset A B).trans inter_subset_left
  inf_le_right A B := (rcInf_subset A B).trans inter_subset_right
  le_inf A _ _ h k := A.2 ▸ closure_mono (interior_mono (subset_inter h k))

-- Restricting a regular closed set to an open set preserves density of its interior.
private theorem open_inter_rc {U : Set X} (hU : IsOpen U)
    (A B : RegClosed X) (hUA : U ⊆ A.1) :
    U ∩ B.1 ⊆ (rcInf A B).1 := by
  calc
    U ∩ B.1 = U ∩ closure (interior B.1) := congrArg (U ∩ ·) B.2.symm
    _ ⊆ closure (U ∩ interior B.1) := hU.inter_closure
    _ ⊆ closure (interior (A.1 ∩ B.1)) :=
      closure_mono ((hU.inter isOpen_interior).subset_interior_iff.mpr
        (inter_subset_inter hUA interior_subset))

private def rcDistrib : DistribLattice (RegClosed X) := by
  letI : Lattice (RegClosed X) := rcLattice
  apply DistribLattice.ofInfSupLe
  intro A B C
  change closure (interior (A.1 ∩ (B.1 ∪ C.1))) ⊆ (rcInf A B).1 ∪ (rcInf A C).1
  let U := interior (A.1 ∩ (B.1 ∪ C.1))
  have hU : IsOpen U := isOpen_interior
  have hUA : U ⊆ A.1 := interior_subset.trans inter_subset_left
  have hUBC : U ⊆ B.1 ∪ C.1 := interior_subset.trans inter_subset_right
  apply closure_minimal _ ((closed_of_rc (rcInf A B)).union (closed_of_rc (rcInf A C)))
  intro x hx
  rcases hUBC hx with hB | hC
  · exact Or.inl (open_inter_rc hU A B hUA ⟨hx, hB⟩)
  · exact Or.inr (open_inter_rc hU A C hUA ⟨hx, hC⟩)

private theorem rcInf_compl (A : RegClosed X) : (rcInf A (rcCompl A)).1 ⊆ (∅ : Set X) := by
  change closure (interior (A.1 ∩ closure A.1ᶜ)) ⊆ ∅
  apply closure_minimal _ isClosed_empty
  rw [interior_inter, closure_compl]
  intro x hx
  exact (show x ∉ interior A.1 from interior_subset hx.2) hx.1

private def rcBoolean : BooleanAlgebra (RegClosed X) where
  __ := rcDistrib
  top := rcTop
  bot := rcBot
  compl := rcCompl
  sdiff A B := rcInf A (rcCompl B)
  himp A B := rcSup B (rcCompl A)
  inf_compl_le_bot := rcInf_compl
  top_le_sup_compl A := by
    change (univ : Set X) ⊆ A.1 ∪ closure A.1ᶜ
    intro x _
    by_cases h : x ∈ A.1
    · exact Or.inl h
    · exact Or.inr (subset_closure h)
  le_top _ := subset_univ _
  bot_le _ := empty_subset _
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

end OMA.RegClosedProof

open OMA.RegClosedProof in
theorem OMA.solution : type_of% @OMA.S_mo_321481.main := by
  intro X _
  exact ⟨rcBoolean, fun _ _ => Iff.rfl, rfl, rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ => rfl⟩
