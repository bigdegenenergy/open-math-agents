import FormalConjectures.Wikipedia.InscribedSquare
import Mathlib

-- Credit: @bigdegenenergy

open Topology ContDiff Manifold
open scoped EuclideanGeometry
open InscribedSquare (IsRectangle)

namespace OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R3

/-- The axis-aligned ellipse case. Only the image matters here, so no regularity of the
parametrization is needed. -/
def H1 : Prop :=
  ∀ (γ : Circle → ℝ²) (c : ℝ²) (a b : ℝ),
    0 < a → 0 < b →
    Set.range γ = {p : ℝ² | ((p 0 - c 0) / a)^2 + ((p 1 - c 1) / b)^2 = 1} →
    ∀ (r : ℝ), 0 < r →
      ∃ t₁ t₂ t₃ t₄, IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r

/-- The remaining smooth embeddings: their images are not axis-aligned ellipses
with positive semiaxes. -/
def H2 : Prop :=
  ∀ (γ : Circle → ℝ²), IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ →
    (¬ ∃ (c : ℝ²) (a b : ℝ), 0 < a ∧ 0 < b ∧
      Set.range γ = {p : ℝ² | ((p 0 - c 0) / a)^2 + ((p 1 - c 1) / b)^2 = 1}) →
    ∀ (r : ℝ), 0 < r →
      ∃ t₁ t₂ t₃ t₄, IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r

private lemma plane_dist (p q : ℝ²) :
    dist p q = Real.sqrt ((p 0 - q 0)^2 + (p 1 - q 1)^2) := by
  rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma corner_rectangle (c : ℝ²) (x y r : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hxy : x = r * y) :
    let A : ℝ² := WithLp.toLp 2 ![c 0 + x, c 1 + y]
    let B : ℝ² := WithLp.toLp 2 ![c 0 - x, c 1 + y]
    let C : ℝ² := WithLp.toLp 2 ![c 0 - x, c 1 - y]
    let D : ℝ² := WithLp.toLp 2 ![c 0 + x, c 1 - y]
    IsRectangle A B C D r := by
  intro A B C D
  have hAB : dist A B = 2 * x := by
    rw [plane_dist]
    convert Real.sqrt_sq (show 0 ≤ 2 * x by positivity) using 1
    dsimp [A, B]
    ring
  have hBC : dist B C = 2 * y := by
    rw [plane_dist]
    convert Real.sqrt_sq (show 0 ≤ 2 * y by positivity) using 1
    dsimp [B, C]
    ring
  constructor
  · ext i
    fin_cases i <;> dsimp [A, B, C, D] <;> ring
  · rw [plane_dist, plane_dist]
    congr 1
    dsimp [A, B, C, D]
    ring
  · exact dist_pos.mp (hAB ▸ (show 0 < 2 * x by positivity))
  · exact dist_pos.mp (hBC ▸ (show 0 < 2 * y by positivity))
  · rw [hAB, hBC, hxy, div_eq_iff (show 2 * y ≠ 0 by positivity)]
    ring

/-- The four sign choices for the centered coordinates give the four vertices. -/
theorem ellipse_case : H1 := by
  intro γ c a b ha hb himage r hr
  have hd : 0 < a^2 + r^2 * b^2 := by positivity
  let s := Real.sqrt (a^2 + r^2 * b^2)
  have hs : 0 < s := Real.sqrt_pos.2 hd
  have hss : s^2 = a^2 + r^2 * b^2 := Real.sq_sqrt hd.le
  let y := a * b / s
  let x := r * y
  have hy : 0 < y := div_pos (mul_pos ha hb) hs
  have hx : 0 < x := mul_pos hr hy
  have hxy : (x / a)^2 + (y / b)^2 = 1 := by
    calc
      _ = (a^2 + r^2 * b^2) / s^2 := by
        dsimp [x, y]
        field_simp [ha.ne', hb.ne', hs.ne'] <;> ring
      _ = 1 := by rw [← hss, div_self (pow_ne_zero _ hs.ne')]
  have lift (u v : ℝ) (huv : (u / a)^2 + (v / b)^2 = 1) :
      ∃ t, γ t = WithLp.toLp 2 ![c 0 + u, c 1 + v] := by
    show WithLp.toLp 2 ![c 0 + u, c 1 + v] ∈ Set.range γ
    rw [himage]
    change ((c 0 + u - c 0) / a)^2 + ((c 1 + v - c 1) / b)^2 = 1
    simpa only [add_sub_cancel_left] using huv
  obtain ⟨t₁, ht₁⟩ := lift x y hxy
  obtain ⟨t₂, ht₂⟩ := lift (-x) y (by simpa only [neg_div, neg_sq] using hxy)
  obtain ⟨t₃, ht₃⟩ := lift (-x) (-y) (by simpa only [neg_div, neg_sq] using hxy)
  obtain ⟨t₄, ht₄⟩ := lift x (-y) (by simpa only [neg_div, neg_sq] using hxy)
  refine ⟨t₁, t₂, t₃, t₄, ?_⟩
  rw [ht₁, ht₂, ht₃, ht₄]
  simpa only [sub_eq_add_neg] using corner_rectangle c x y r hx hy rfl

/-- Split according to whether the image has the ellipse equation. -/
theorem main : H1 → H2 → type_of% @InscribedSquare.exists_inscribed_rectangle_of_smooth := by
  intro h₁ h₂ γ hγ r hr
  by_cases h : ∃ (c : ℝ²) (a b : ℝ), 0 < a ∧ 0 < b ∧
      Set.range γ = {p : ℝ² | ((p 0 - c 0) / a)^2 + ((p 1 - c 1) / b)^2 = 1}
  · obtain ⟨c, a, b, ha, hb, himage⟩ := h
    exact h₁ γ c a b ha hb himage r hr
  · exact h₂ γ hγ h r hr

end OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R3
