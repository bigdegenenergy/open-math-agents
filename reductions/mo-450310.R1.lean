import OMAStatements.S_mo_450310

/-!
Credit: @bigdegenenergy

For a box with positive half-side lengths a, b, c, a section parallel to a
coordinate face is either empty or a rectangle congruent to that face.
In the corresponding coordinate frame the width of a rectangle with half-side
lengths u, v is 2u|cos θ| + 2v|sin θ|, giving perimeter 4(u+v).
Hence the three coordinate maxima are 4(a+b), 4(a+c), 4(b+c). If they
agree, then a = b = c. In that cube take the plane through its center
spanned by (1,1,0)/√2 and (0,0,1). In this orthonormal frame the central
section is a rectangle with half-side lengths √2 a and a. Its perimeter
4a(1+√2) exceeds the common coordinate maximum 8a, a contradiction.

The reduction uses this box exclusion in one branch and leaves the non-box
case as the open remainder.
-/

namespace OMA.R_mo_450310_R1

open OMA.S_mo_450310 (Plane Space sectionPerimeter)

/-- Positive axis-aligned boxes do not have a common maximal section perimeter. -/
def H1 : Prop :=
  ∀ (z : Space) (a : Fin 3 → ℝ), (∀ i, 0 < a i) →
    ¬ (∃ P : ℝ, ∀ e : Plane →ₗᵢ[ℝ] Space,
      IsGreatest
        (Set.range (sectionPerimeter {x : Space | ∀ i, |x i - z i| ≤ a i} e)) P)

/-- Rigidity for convex bodies not representable as positive axis-aligned boxes. -/
def H2 : Prop :=
  ∀ K : Set Space, IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (¬ ∃ (z : Space) (a : Fin 3 → ℝ), (∀ i, 0 < a i) ∧
      K = {x : Space | ∀ i, |x i - z i| ≤ a i}) →
    (∃ P : ℝ, ∀ e : Plane →ₗᵢ[ℝ] Space,
      IsGreatest (Set.range (sectionPerimeter K e)) P) →
    ∃ (c : Space) (r : ℝ), 0 < r ∧ K = Metric.closedBall c r

theorem main : H1 → H2 → type_of% @OMA.S_mo_450310.main := by
  classical
  intro hBox hOther K hCompact hConvex hInterior hCommon
  by_cases h : ∃ (z : Space) (a : Fin 3 → ℝ), (∀ i, 0 < a i) ∧
      K = {x : Space | ∀ i, |x i - z i| ≤ a i}
  · obtain ⟨z, a, hPos, rfl⟩ := h
    exact (hBox z a hPos hCommon).elim
  · exact hOther K hCompact hConvex hInterior h hCommon

end OMA.R_mo_450310_R1
