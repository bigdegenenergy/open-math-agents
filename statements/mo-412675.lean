import Mathlib

/-!
Source: https://mathoverflow.net/questions/412675

The question asks whether four conditions on smooth cubical chains suffice for
orientation and integration to depend only on their image sets, up to one
overall sign, and for boundaries to satisfy the conditions up to equivalence.
We formalize the integration assertion (purpose 2) in the case of smooth
one-dimensional cubical chains in ℝ. Its failure disproves sufficiency for
the stated purposes. A smooth one-form on ℝ is written as `ω(x) dx`.

In this dimension conditions 1–4 say that coefficients are ±1, each
parameterization embeds the open interval and is an immersion there, the
open-interval images are pairwise disjoint, and each pair of closed-interval
images that meet has intersection exactly one common endpoint with opposite
face signs. The lower endpoint has sign −1 and the upper endpoint has sign
+1 by the source's face formula with the coordinate indexed by 1.
No connectivity requirement is imposed in the source.
-/

namespace OMA.S_mo_412675

open Set

def cube : Set ℝ := Icc 0 1

def cubeInterior : Set ℝ := Ioo 0 1

/-- A coefficient and a map whose restriction to the closed unit interval
is the cubical chain element. -/
abbrev Term := ℤ × (ℝ → ℝ)

abbrev Chain := List Term

def admissible (c : Chain) : Prop :=
  (∀ p ∈ c,
    (p.1 = 1 ∨ p.1 = -1) ∧
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) p.2 cube ∧
    Topology.IsEmbedding (fun t : cubeInterior => p.2 t) ∧
    ∀ t ∈ cubeInterior, deriv p.2 t ≠ 0) ∧
  c.Pairwise (fun p q =>
    Disjoint (p.2 '' cubeInterior) (q.2 '' cubeInterior) ∧
    (Disjoint (p.2 '' cube) (q.2 '' cube) ∨
      (p.2 0 = q.2 1 ∧ (p.2 '' cube) ∩ (q.2 '' cube) = {p.2 0}) ∨
      (p.2 1 = q.2 0 ∧ (p.2 '' cube) ∩ (q.2 '' cube) = {p.2 1})))

def imageSet (c : Chain) : Set ℝ :=
  {x | ∃ p ∈ c, x ∈ p.2 '' cube}

/-- Integrate the pullback of the one-form over the unit interval and sum
with the integer coefficients. Values of the integrand at the endpoints
have no effect on the integral. -/
noncomputable def chainIntegral (c : Chain) (ω : ℝ → ℝ) : ℝ :=
  (c.map fun p => (p.1 : ℝ) * (∫ t in (0 : ℝ)..1, ω (p.2 t) * deriv p.2 t)).sum

theorem main :
    ∀ c d : Chain, admissible c → admissible d → imageSet c = imageSet d →
      (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ ω : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ω → chainIntegral c ω = ε * chainIntegral d ω) := by
  sorry

end OMA.S_mo_412675
