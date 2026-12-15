import Mathlib

/-!
# Uniform proof that absolute values extend to finite extensions

Source: https://mathoverflow.net/questions/514319

The question asks for a uniform extension proof for archimedean and non-archimedean
absolute values. For every real-valued normed field `K` and finite field extension
`L/K`, there is an absolute value on `L` extending that on `K`. We also formalize the
spectral-radius route proposed in the question. Over a complete base field, the same
extension works for every normalized submultiplicative `K`-algebra norm `p` on `L`:
its value at `x` is the limit of the positive-index sequence
`p (x ^ n) ^ (1 / n)`. This includes the norm from multiplication operators,
since the multiplication-by-`x` representation is a unital algebra homomorphism.
-/

namespace OMA.S_mo_514319

open Filter
open scoped Topology

theorem main :
    ∀ (K L : Type*) [NormedField K] [Field L] [Algebra K L]
    [Module.Finite K L],
      Nonempty (MulAlgebraNorm K L) ∧
        (∀ [CompleteSpace K], ∃ a : MulAlgebraNorm K L,
          ∀ p : AlgebraNorm K L, p 1 = 1 → ∀ x : L,
            Tendsto (fun n : ℕ => p (x ^ (n + 1)) ^ (1 / ((n + 1 : ℕ) : ℝ)))
              atTop (𝓝 (a x))) := by
  sorry

end OMA.S_mo_514319
