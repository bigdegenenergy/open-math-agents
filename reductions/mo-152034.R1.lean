import OMAStatements.S_mo_152034

/-!
Reduction R1 for MathOverflow 152034 (credit: @bigdegenenergy).

H1 (minimality, provable now by parity invariants):
* the planar pentagon loop (length 5, odd) is not `PlanarEquiv false`-equivalent to `nil`,
  since every non-pentagon relation preserves path length mod 2;
* the hexagon loop (3 swaps, odd) is not `SymEquiv false`-equivalent to `nil`,
  since every non-hexagon relation preserves the number of swap steps mod 2.
H2 (open remainder): planar completeness (Mac Lane coherence).
H3 (open remainder): nonplanar completeness (symmetric coherence, distinct leaves).
-/

namespace OMA.R_mo_152034_R1

open OMA.S_mo_152034

/-- Minimality: conjuncts 2 and 4 of the target. -/
def H1 : Prop :=
  (∃ (t : OMA.S_mo_152034.BTree Nat)
      (p : OMA.S_mo_152034.MoveSeq OMA.S_mo_152034.PachnerStep t t),
      OMA.S_mo_152034.AllDistinct (OMA.S_mo_152034.leaves t) ∧
        ¬ OMA.S_mo_152034.PlanarEquiv false p (.nil t)) ∧
  (∃ (t : OMA.S_mo_152034.BTree Nat)
      (p : OMA.S_mo_152034.MoveSeq OMA.S_mo_152034.SymPachnerStep t t),
      OMA.S_mo_152034.AllDistinct (OMA.S_mo_152034.leaves t) ∧
        ¬ OMA.S_mo_152034.SymEquiv false p (.nil t))

/-- Planar completeness (pentagon coherence). -/
def H2 : Prop :=
  ∀ (t : OMA.S_mo_152034.BTree Nat)
    (p : OMA.S_mo_152034.MoveSeq OMA.S_mo_152034.PachnerStep t t),
    OMA.S_mo_152034.PlanarEquiv true p (.nil t)

/-- Nonplanar completeness (pentagon + hexagon coherence, distinct leaves). -/
def H3 : Prop :=
  ∀ (t : OMA.S_mo_152034.BTree Nat)
    (p : OMA.S_mo_152034.MoveSeq OMA.S_mo_152034.SymPachnerStep t t),
    OMA.S_mo_152034.AllDistinct (OMA.S_mo_152034.leaves t) →
      OMA.S_mo_152034.SymEquiv true p (.nil t)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_152034.main := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  exact ⟨h2, h1.1, h3, h1.2⟩

end OMA.R_mo_152034_R1
