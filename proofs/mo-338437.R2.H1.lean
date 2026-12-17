import OMAReductions.R_mo_338437_R2

-- Credit: @bigdegenenergy.

open OMA.S_mo_338437 (Plane)

private lemma translatedCoord (x : Plane) (t : ℝ) :
    (x + EuclideanSpace.single 0 t : Plane) 0 = x 0 + t := by
  change x 0 + (EuclideanSpace.single 0 t : Plane) 0 = x 0 + t
  simp [EuclideanSpace.single_apply]

theorem OMA.solution : OMA.R_mo_338437_R2.H1 := by
  classical
  intro S hS s₀ _ hdistinct A c hA
  let D : Set Plane := S \ {s₀}
  have hD : D.Finite := hS.subset (fun _ hx => hx.1)
  -- Find a positive lower bound for the projection gaps of the other points.
  obtain ⟨ε, hε, hgap⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ D, ε ≤ |x 0 - s₀ 0| := by
    by_cases hne : D.Nonempty
    · obtain ⟨y, hy, hymin⟩ := Set.exists_min_image D (fun x => |x 0 - s₀ 0|) hD hne
      have hy' : y ∈ S ∧ y ≠ s₀ := by simpa [D] using hy
      exact ⟨|y 0 - s₀ 0|, abs_pos.mpr (sub_ne_zero.mpr (hdistinct y hy'.1 hy'.2)), hymin⟩
    · exact ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩
  let a := c - s₀ 0 - ε / 2
  let b := c - s₀ 0 + ε / 2
  have ha : s₀ 0 + a < c := by dsimp [a]; linarith
  have hb : c < s₀ 0 + b := by dsimp [b]; linarith
  have hside : ∀ x ∈ S, x ≠ s₀ →
      (x 0 + a < c ∧ x 0 + b < c) ∨ (c < x 0 + a ∧ c < x 0 + b) := by
    intro x hx hne
    have hg := hgap x (show x ∈ D from ⟨hx, by simpa using hne⟩)
    rcases (hdistinct x hx hne).lt_or_gt with hlt | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt)] at hg
      left
      dsimp [a, b]
      constructor <;> linarith
    · rw [abs_of_pos (sub_pos.mpr hgt)] at hg
      right
      dsimp [a, b]
      constructor <;> linarith
  rcases hA with hA | hA
  · subst A
    refine ⟨a, b, ?_, ?_, ?_⟩
    · simpa only [Set.mem_setOf_eq, translatedCoord] using ha
    · simpa only [Set.mem_setOf_eq, translatedCoord] using hb.not_gt
    · intro x hx hne
      simp only [Set.mem_setOf_eq, translatedCoord]
      rcases hside x hx hne with ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩
      · exact ⟨fun _ => hxb, fun _ => hxa⟩
      · exact ⟨fun h => (hxa.not_gt h).elim, fun h => (hxb.not_gt h).elim⟩
  · subst A
    refine ⟨b, a, ?_, ?_, ?_⟩
    · simpa only [Set.mem_setOf_eq, translatedCoord] using hb
    · simpa only [Set.mem_setOf_eq, translatedCoord] using ha.not_gt
    · intro x hx hne
      simp only [Set.mem_setOf_eq, translatedCoord]
      rcases hside x hx hne with ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩
      · exact ⟨fun h => (hxb.not_gt h).elim, fun h => (hxa.not_gt h).elim⟩
      · exact ⟨fun _ => hxa, fun _ => hxb⟩
