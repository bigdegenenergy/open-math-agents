import Mathlib

/-!
# The Greene–Krantz C^j norm on a compact manifold

Source: https://mathoverflow.net/questions/368966

The answer uses a finite atlas cover of a compact smooth manifold. Take the maximum
over the chart patches of the local Greene–Krantz norm. In each patch, sum the suprema
of the absolute values of the mixed Wirtinger derivatives through order j, including
order zero. Each compact patch lies in the source of its chart. Compact patches
include the closures of relatively compact open patches in the answer and give the
same supremum there by continuity.

The question asks how the resulting topology compares with the weak and strong
Whitney C^j topologies. On a compact manifold both have the norm balls as a
neighborhood basis. The follow-up asks whether using the maximum instead of the
sum over derivatives gives an equivalent norm. If there are N derivative
multi-indices through order j, the maximum is at most the sum, which is at most
N times the maximum.

We use chart models ℂ^n × ℝ^d over ℝ, with Wirtinger derivatives in the
complex variables and ordinary partial derivatives in the real variables. Taking
d = 0 gives the local formula in the question. Taking n = 0 gives the real
coordinate formula used for arbitrary real dimensions. We use the identity
target chart on ℂ. A weak Whitney test uses a finite family of nonempty compact
chart patches. A strong test allows a locally finite family. Both bound every
real Fréchet derivative through order j. A complex mixed derivative is evaluated
by expanding the Wirtinger operators in the real coordinate directions. Words
with the same multiplicities represent the same mixed derivative by symmetry of
the smooth derivatives, so the local sum counts each multiplicity once.

The finite cover and compactness are essential for the stated comparison in
general. On the real line the order-zero uniform supremum can be infinite.
Even among smooth functions with finite supremum, every weak neighborhood of
zero contains a function of supremum one. There is a strong neighborhood of zero
excluding functions of arbitrarily small positive supremum. The comparisons on
compact manifolds cannot be extended to all noncompact manifolds.

The norm is represented in ℝ≥0∞ to allow empty patches and unrestricted suprema
in the definitions. The result proves finiteness, so its real value is a norm.
-/

namespace OMA.S_mo_368966

open Set Function
open scoped BigOperators ENNReal NNReal Manifold ContDiff

noncomputable section

abbrev Coord (n d : ℕ) := (Fin n → ℂ) × (Fin d → ℝ)
abbrev Jet (n d k : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin k => Coord n d) ℂ

abbrev Direction (n d : ℕ) := (Fin n × Bool) ⊕ Fin d
abbrev Word (n d j : ℕ) := Σ k : Fin (j + 1), Fin k.val → Direction n d

def multiplicities {n d j : ℕ} (w : Word n d j) (a : Direction n d) : ℕ :=
  (Finset.univ.filter fun i => w.2 i = a).card

def derivativeIndices (n d j : ℕ) : Finset (Direction n d → ℕ) :=
  Finset.univ.image (multiplicities (n := n) (d := d) (j := j))

def realDirection {n d : ℕ} (i : Fin n) : Coord n d := (Pi.single i 1, 0)

def imagDirection {n d : ℕ} (i : Fin n) : Coord n d := (Pi.single i Complex.I, 0)

def extraDirection {n d : ℕ} (i : Fin d) : Coord n d := (0, Pi.single i 1)

/-- The Boolean records conjugation. False denotes ∂/∂z and true denotes ∂/∂z̄. -/
def wirtingerSign (b : Bool) : ℂ := if b then Complex.I else -Complex.I

def wirtinger {n d : ℕ} : {k : ℕ} → Jet n d k → (Fin k → Direction n d) → ℂ
  | 0, A, _ => A (fun i => Fin.elim0 i)
  | _k + 1, A, w =>
      match w 0 with
      | .inl (i, b) =>
          (wirtinger (A.curryLeft (realDirection i)) (Fin.tail w) +
            wirtingerSign b * wirtinger (A.curryLeft (imagDirection i)) (Fin.tail w)) / 2
      | .inr i => wirtinger (A.curryLeft (extraDirection i)) (Fin.tail w)

variable {n d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coord n d) M]

abbrev Chart (n d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Coord n d) M] :=
  {e : OpenPartialHomeomorph M (Coord n d) //
    e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coord n d)) ∞ M}

abbrev Smooth (n d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Coord n d) M] :=
  {f : M → ℂ // ContMDiff (𝓘(ℝ, Coord n d)) (𝓘(ℝ, ℂ)) ∞ f}

structure Patch (n d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Coord n d) M] where
  chart : Chart n d M
  carrier : Set M
  compact : IsCompact carrier
  subset_source : carrier ⊆ chart.val.source

structure PatchCover (n d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Coord n d) M]
    (r : ℕ) where
  patch : Fin r → Patch n d M
  covers : ∀ x : M, ∃ i, x ∈ (patch i).carrier

def chartJet (e : Chart n d M) (f : M → ℂ) (k : ℕ) (x : M) : Jet n d k :=
  iteratedFDeriv ℝ k (f ∘ e.val.symm) (e.val x)

def derivativeSup (p : Patch n d M) (f : M → ℂ) {j : ℕ}
    (a : Direction n d → ℕ) : ℝ≥0∞ :=
  ⨆ (w : Word n d j) (_ : multiplicities w = a) (x : p.carrier),
    (‖wirtinger (chartJet p.chart f w.1.val x.val) w.2‖₊ : ℝ≥0∞)

def localSum (j : ℕ) (p : Patch n d M) (f : M → ℂ) : ℝ≥0∞ :=
  ∑ a ∈ derivativeIndices n d j, derivativeSup p f (j := j) a

def localMax (j : ℕ) (p : Patch n d M) (f : M → ℂ) : ℝ≥0∞ :=
  ⨆ (w : Word n d j) (x : p.carrier),
    (‖wirtinger (chartJet p.chart f w.1.val x.val) w.2‖₊ : ℝ≥0∞)

def gkNorm {r : ℕ} (j : ℕ) (A : PatchCover n d M r) (f : M → ℂ) : ℝ≥0∞ :=
  ⨆ i, localSum j (A.patch i) f

def maxNorm {r : ℕ} (j : ℕ) (A : PatchCover n d M r) (f : M → ℂ) : ℝ≥0∞ :=
  ⨆ i, localMax j (A.patch i) f

def jetSup (j : ℕ) (p : Patch n d M) (f : M → ℂ) : ℝ≥0∞ :=
  ⨆ (k : Fin (j + 1)) (x : p.carrier), (‖chartJet p.chart f k.val x.val‖₊ : ℝ≥0∞)

def normNeighborhood {r : ℕ} (j : ℕ) (A : PatchCover n d M r) (f : Smooth n d M)
    (U : Set (Smooth n d M)) : Prop :=
  ∃ ε : ℝ≥0, 0 < ε ∧ {g | gkNorm j A (g.val - f.val) < (ε : ℝ≥0∞)} ⊆ U

def weakNeighborhood (j : ℕ) (f : Smooth n d M) (U : Set (Smooth n d M)) : Prop :=
  ∃ (ι : Type) (p : ι → Patch n d M) (ε : ι → ℝ≥0),
    {i | (p i).carrier.Nonempty}.Finite ∧ (∀ i, 0 < ε i) ∧
      {g | ∀ i, jetSup j (p i) (g.val - f.val) < (ε i : ℝ≥0∞)} ⊆ U

def strongNeighborhood (j : ℕ) (f : Smooth n d M) (U : Set (Smooth n d M)) : Prop :=
  ∃ (ι : Type) (p : ι → Patch n d M) (ε : ι → ℝ≥0),
    LocallyFinite (fun i => (p i).carrier) ∧ (∀ i, 0 < ε i) ∧
      {g | ∀ i, jetSup j (p i) (g.val - f.val) < (ε i : ℝ≥0∞)} ⊆ U

abbrev RealLine := Coord 0 1

def uniformSup (f : RealLine → ℂ) : ℝ≥0∞ := ⨆ x, (‖f x‖₊ : ℝ≥0∞)

def lineZero : Smooth 0 1 RealLine := ⟨0, contMDiff_const⟩

def noncompactComparison : Prop :=
  (∃ f : Smooth 0 1 RealLine, uniformSup f.val = ⊤) ∧
  (∀ U, weakNeighborhood 0 lineZero U →
    ∃ f ∈ U, uniformSup f.val = 1) ∧
  (∃ U, strongNeighborhood 0 lineZero U ∧
    ∀ ε : ℝ≥0, 0 < ε → ∃ f ∉ U, 0 < uniformSup f.val ∧ uniformSup f.val < (ε : ℝ≥0∞))

theorem main :
    noncompactComparison ∧
    ∀ (n d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Coord n d) M]
      [T2Space M] [SecondCountableTopology M] [CompactSpace M]
      [IsManifold (𝓘(ℝ, Coord n d)) ∞ M],
      (∃ r, Nonempty (PatchCover n d M r)) ∧
      ∀ (j r : ℕ) (A : PatchCover n d M r),
        (∀ (f : Smooth n d M), gkNorm j A f.val < ⊤ ∧
          (gkNorm j A f.val = 0 ↔ f.val = 0) ∧
          maxNorm j A f.val ≤ gkNorm j A f.val ∧
          gkNorm j A f.val ≤ (derivativeIndices n d j).card * maxNorm j A f.val) ∧
        (∀ f g : Smooth n d M, gkNorm j A (f.val + g.val) ≤
          gkNorm j A f.val + gkNorm j A g.val) ∧
        (∀ (a : ℂ) (f : Smooth n d M), gkNorm j A (a • f.val) =
          (‖a‖₊ : ℝ≥0∞) * gkNorm j A f.val) ∧
        (∀ (f : Smooth n d M) (U : Set (Smooth n d M)),
          (normNeighborhood j A f U ↔ weakNeighborhood j f U) ∧
          (normNeighborhood j A f U ↔ strongNeighborhood j f U)) := by
  sorry

end

end OMA.S_mo_368966
