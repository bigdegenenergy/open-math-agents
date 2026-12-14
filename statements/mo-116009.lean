import Mathlib

/-!
# Independence using reflecting Brownian motion

Source: https://mathoverflow.net/questions/116009

The concrete real Brownian motion claim is that if (X) and (Y) are Brownian
motions and their reflected processes (|X|) and (|Y|) are independent,
then (X) and (Y) are independent. This is also the symmetric two-ray case
of the question about Walsh Brownian motion, since the two-ray star is the
real line and distance to its vertex is absolute value.

Each process is a standard Brownian motion on all nonnegative real times,
with almost surely continuous paths. The hypotheses concern their separate
laws and do not assume a common filtration under which both are Brownian.
Independence in both the premise and conclusion concerns the entire
processes, with the product measurable space on the path space.
-/

namespace OMA.S_mo_116009

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y : ℝ≥0 → Ω → ℝ),
      IsBrownianReal X P → IsBrownianReal Y P →
      IndepFun (fun ω t ↦ |X t ω|) (fun ω t ↦ |Y t ω|) P →
      IndepFun (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P := by
  sorry

end OMA.S_mo_116009
