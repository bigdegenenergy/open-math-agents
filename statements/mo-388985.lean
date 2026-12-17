import Mathlib

/-!
# Local obstruction for the constrained electric and magnetic potentials

Source: https://mathoverflow.net/questions/388985

The post's equations (2em) and (3em), and the author's follow-up comment, ask for an
obstruction to coupling electric and magnetic sources using a gauge 1-form A and its
dual gauge 1-form V with F = dA = ⋆dV. The claim is that on any open four-dimensional
spacetime patch where both potentials are C², these constraints force both Maxwell
source forms to vanish on the patch.

We state the source equations as dF = K_m and d(⋆F) = K_e, using the dual 3-forms of
the magnetic and electric 1-currents, with any overall signs absorbed into K_m and
K_e. Vanishing of each 3-form is equivalent to vanishing of its current. We use local
coordinates for the abelian gauge potentials, where curvature is the exterior
derivative. The Hodge star on 2-forms is represented fiberwise by its needed
Lorentzian identity ⋆² = -1. The obstruction concerns the stated curvature
constraints on smooth patches, including local potentials of nontrivial bundles.
Singularities outside the patch are unrestricted.
-/

namespace OMA.S_mo_388985

abbrev Spacetime := Fin 4 → ℝ

abbrev Fiber (k : ℕ) := Spacetime [⋀^Fin k]→L[ℝ] ℝ

abbrev Form (k : ℕ) := Spacetime → Fiber k

theorem main :
    ∀ (U : Set Spacetime), IsOpen U →
    ∀ (star : Spacetime → (Fiber 2 ≃ₗ[ℝ] Fiber 2)),
      (∀ x ∈ U, ∀ b : Fiber 2, star x (star x b) = -b) →
    ∀ (A V : Form 1), ContDiffOn ℝ 2 A U → ContDiffOn ℝ 2 V U →
    ∀ (F : Form 2) (Kₑ Kₘ : Form 3),
      Set.EqOn F (extDerivWithin A U) U →
      Set.EqOn F (fun x ↦ star x (extDerivWithin V U x)) U →
      Set.EqOn (extDerivWithin F U) Kₘ U →
      Set.EqOn (extDerivWithin (fun x ↦ star x (F x)) U) Kₑ U →
      Set.EqOn Kₑ 0 U ∧ Set.EqOn Kₘ 0 U := by
  sorry

end OMA.S_mo_388985
