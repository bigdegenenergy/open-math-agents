import OMAStatements.S_mo_411865
import Mathlib.Order.BooleanSubalgebra

namespace OMA.R_mo_411865_R1

open Cardinal Set
open OMA.S_mo_411865 (BelowFirstMeasurable SigmaComplete HasOnlyPrincipalCCUltrafilters)

/-! Credit: @bigdegenenergy.

For uncountable cofinality, use a partition into small pieces and allow
arbitrary subsets on a bounded initial segment, but only whole pieces on
the tail. The bounds for countably many sets have a common bound. A
countably complete ultrafilter first selects a single piece, by restriction
to unions of pieces, and then selects a point in that piece.
-/

def H1 : Prop :=
  ∀ κ : Cardinal.{0}, κ.IsSingular → ℵ₀ < κ.ord.cof →
    BelowFirstMeasurable κ → κ < 2 ^< κ → 2 ^< κ < 2 ^ κ →
    ∃ (B : Type) (_ : BooleanAlgebra B),
      #B = 2 ^< κ ∧ SigmaComplete B ∧ HasOnlyPrincipalCCUltrafilters B

def H2 : Prop :=
  ∀ κ : Cardinal.{0}, κ.IsSingular → κ.ord.cof = ℵ₀ →
    BelowFirstMeasurable κ → κ < 2 ^< κ → 2 ^< κ < 2 ^ κ →
    ∃ (B : Type) (_ : BooleanAlgebra B),
      #B = 2 ^< κ ∧ SigmaComplete B ∧ HasOnlyPrincipalCCUltrafilters B

theorem main : H1 → H2 → type_of% @OMA.S_mo_411865.main := by
  intro h1 h2 κ hsing hbelow hlow hhigh
  have hc : ℵ₀ ≤ κ.ord.cof := by
    rw [Ordinal.aleph0_le_cof_iff, Ordinal.one_lt_cof_iff]
    exact Cardinal.isSuccLimit_ord hsing.aleph0_le
  rcases hc.eq_or_lt with he | hl
  · exact h2 κ hsing he.symm hbelow hlow hhigh
  · exact h1 κ hsing hl hbelow hlow hhigh

end OMA.R_mo_411865_R1
