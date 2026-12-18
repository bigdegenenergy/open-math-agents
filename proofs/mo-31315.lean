import OMAStatements.S_mo_31315

open OMA.S_mo_31315

namespace OMA.P_mo_31315

lemma projection_bound (S : Set Point) (hS : S.Nonempty) (p : Point → ℝ)
    (h : ∀ x ∈ S, ∀ y ∈ S, p x - p y ≤ 1) :
    ∃ a : ℝ, ∀ x ∈ S, a ≤ p x ∧ p x ≤ a + 1 := by
  obtain ⟨z, hz⟩ := hS
  have lower (x : Point) (hx : x ∈ S) : p x - 1 ∈ lowerBounds (p '' S) := by
    rintro _ ⟨y, hy, rfl⟩
    have hxy := h x hx y hy
    linarith
  have hb : BddBelow (p '' S) := ⟨p z - 1, lower z hz⟩
  have hn : (p '' S).Nonempty := ⟨p z, ⟨z, hz, rfl⟩⟩
  refine ⟨sInf (p '' S), fun x hx => ⟨csInf_le hb ⟨x, hx, rfl⟩, ?_⟩⟩
  have hlow := le_csInf hn (lower x hx)
  linarith

lemma square_bound {a u v : ℝ} (hu₁ : a ≤ u) (hu₂ : u ≤ a + 1)
    (hv₁ : a ≤ v) (hv₂ : v ≤ a + 1) : (u - v)^2 ≤ 1 := by
  have hp : 0 ≤ 1 - (u - v) := by linarith
  have hm : 0 ≤ 1 + (u - v) := by linarith
  nlinarith [mul_nonneg hp hm]

end OMA.P_mo_31315

open OMA.P_mo_31315

theorem OMA.solution : type_of% @OMA.S_mo_31315.main := by
  constructor
  · intro S hS
    by_cases hn : S.Nonempty
    · obtain ⟨a, ha⟩ := projection_bound S hn Prod.fst (by
        intro x hx y hy
        have h := hS x hx y hy
        unfold sqDist at h
        change x.1 - y.1 ≤ 1
        nlinarith [sq_nonneg (x.2 - y.2), sq_nonneg (x.1 - y.1 - 1)])
      obtain ⟨b, hb⟩ := projection_bound S hn Prod.snd (by
        intro x hx y hy
        have h := hS x hx y hy
        unfold sqDist at h
        change x.2 - y.2 ≤ 1
        nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2 - 1)])
      refine ⟨a, b, ?_⟩
      intro x hx
      exact ⟨(ha x hx).1, (ha x hx).2, (hb x hx).1, (hb x hx).2⟩
    · exact ⟨0, 0, fun x hx => (hn ⟨x, hx⟩).elim⟩
  · intro a b x hx y hy
    change a ≤ x.1 ∧ x.1 ≤ a + 1 ∧ b ≤ x.2 ∧ x.2 ≤ b + 1 at hx
    change a ≤ y.1 ∧ y.1 ≤ a + 1 ∧ b ≤ y.2 ∧ y.2 ≤ b + 1 at hy
    obtain ⟨hx₁, hx₂, hx₃, hx₄⟩ := hx
    obtain ⟨hy₁, hy₂, hy₃, hy₄⟩ := hy
    unfold sqDist
    linarith [square_bound hx₁ hx₂ hy₁ hy₂, square_bound hx₃ hx₄ hy₃ hy₄]
