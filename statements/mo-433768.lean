import Mathlib

/-!
# Norm-closedness of the finite Radon measure representations on bounded smooth functions

Source: https://mathoverflow.net/questions/433768

For every dimension `d` and positive integer `k`, the functionals on
`C_b^k(ℝ^d)` given by sums of integrals of the coordinate derivatives of
orders zero through `k` against finite signed Radon measures form a
norm-closed subset of the continuous dual. Moreover, there is a constant
`C > 0`, independent of the representable functional `ρ`, such that a
representing family can be chosen with `C * ∑ᵢ ‖μᵢ‖_TV ≤ ‖ρ‖`.

Use the supremum norm of the coordinate derivatives, including the function itself.
As in the product of size `1 + d + ⋯ + d^k` in the source, derivatives
are indexed by words of coordinate directions. Equal mixed partials can be
grouped into the usual multi-index sum by adding their measures. This preserves
the representation and cannot increase the sum of total variations.

A signed measure is expressed as a difference of two finite positive Borel
measures, both Radon on this finite-dimensional Euclidean space. The bound
uses the sum of their masses. For a signed measure this sum can be made equal
to its total variation by taking its Jordan decomposition.
-/

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace OMA.S_mo_433768

abbrev Euc (d : ℕ) := Fin d → ℝ

abbrev Index (d k : ℕ) := Σ n : Fin (k + 1), Fin n.val → Fin d

abbrev Ambient (d k : ℕ) := Index d k → BoundedContinuousFunction (Euc d) ℝ

noncomputable def basisVec {d : ℕ} (i : Fin d) : Euc d := Pi.single i 1

def partialDeriv {d k : ℕ} (f : Euc d → ℝ) (a : Index d k) (x : Euc d) : ℝ :=
  iteratedFDeriv ℝ a.1.val f x (fun i => basisVec (a.2 i))

def Smooth (d k : ℕ) : Submodule ℝ (Euc d → ℝ) where
  carrier := {f | ContDiff ℝ k f}
  zero_mem' := by simpa only [Set.mem_ofPred_eq, Pi.zero_def] using
    (contDiff_const : ContDiff ℝ k (fun _ : Euc d => (0 : ℝ)))
  add_mem' := by
    intro f g hf hg
    exact (show ContDiff ℝ k f from hf).add (show ContDiff ℝ k g from hg)
  smul_mem' := by
    intro c f hf
    exact (show ContDiff ℝ k f from hf).const_smul c

noncomputable def jetMap (d k : ℕ) :
    Smooth d k →ₗ[ℝ] (Index d k → Euc d → ℝ) where
  toFun f := partialDeriv f.val
  map_add' f g := by
    funext a x
    have ha : (a.1.val : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast Nat.le_of_lt_succ a.1.isLt
    have hf : ContDiff ℝ a.1.val f.val := (show ContDiff ℝ k f.val from f.property).of_le ha
    have hg : ContDiff ℝ a.1.val g.val := (show ContDiff ℝ k g.val from g.property).of_le ha
    change partialDeriv (f.val + g.val) a x = _
    simp [partialDeriv, iteratedFDeriv_add hf hg]
  map_smul' c f := by
    funext a x
    have ha : (a.1.val : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast Nat.le_of_lt_succ a.1.isLt
    have hf : ContDiffAt ℝ a.1.val f.val x := ((show ContDiff ℝ k f.val from f.property).of_le ha).contDiffAt
    change partialDeriv (c • f.val) a x = _
    simp [partialDeriv, iteratedFDeriv_const_smul_apply hf]

def forgetBounds (d k : ℕ) : Ambient d k →ₗ[ℝ] (Index d k → Euc d → ℝ) where
  toFun f a x := f a x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Bounded coordinate derivatives of a single real Cᵏ function, in the product supremum norm. -/
noncomputable def BoundedJet (d k : ℕ) : Submodule ℝ (Ambient d k) :=
  (jetMap d k).range.comap (forgetBounds d k)

structure FiniteMeasure (d : ℕ) where
  measure : Measure (Euc d)
  finite : IsFiniteMeasure measure

instance {d : ℕ} (μ : FiniteMeasure d) : IsFiniteMeasure μ.measure := μ.finite

def Represents {d k : ℕ} (ρ : StrongDual ℝ (BoundedJet d k))
    (p n : Index d k → FiniteMeasure d) : Prop :=
  ∀ f : BoundedJet d k, ρ f = ∑ a, ((∫ x, f.val a x ∂(p a).measure) -
    ∫ x, f.val a x ∂(n a).measure)

def Mass {d k : ℕ} (p n : Index d k → FiniteMeasure d) : ℝ :=
  ∑ a, ((p a).measure.real univ + (n a).measure.real univ)

instance (d k : ℕ) : SeminormedAddCommGroup (StrongDual ℝ (BoundedJet d k)) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := BoundedJet d k) (F := ℝ) (σ₁₂ := RingHom.id ℝ)

theorem main : ∀ (d k : ℕ), 0 < k →
    IsClosed {ρ : StrongDual ℝ (BoundedJet d k) | ∃ p n, Represents ρ p n} ∧
      ∃ C : ℝ, 0 < C ∧ ∀ ρ : StrongDual ℝ (BoundedJet d k),
        (∃ p n, Represents ρ p n) →
        ∃ p n, Represents ρ p n ∧ C * Mass p n ≤ ‖ρ‖ := by sorry

end OMA.S_mo_433768
