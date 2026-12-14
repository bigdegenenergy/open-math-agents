import OMAStatements.S_mo_489670
import Mathlib.Analysis.Normed.Operator.Basic

open OMA.S_mo_489670

theorem OMA.solution : type_of% @OMA.S_mo_489670.main := by
  intro H _ _ hex T₁ T₂ hle
  let values (T : H →L[ℝ] H) (v : H) : Set ℝ :=
    {r | ∃ u : H, ‖u‖ = 1 ∧ inner ℝ u v = 0 ∧ r = inner ℝ u (T u)}
  let levels (T : H →L[ℝ] H) : Set ℝ :=
    {m | ∃ v : H, m = sInf (values T v)}
  change sSup (levels T₁) ≤ sSup (levels T₂)
  have bound (T : H →L[ℝ] H) (u : H) (hu : ‖u‖ = 1) :
      |inner ℝ u (T u)| ≤ ‖T‖ := by
    calc
      |inner ℝ u (T u)| ≤ ‖u‖ * ‖T u‖ := abs_real_inner_le_norm _ _
      _ = ‖T u‖ := by rw [hu, one_mul]
      _ ≤ ‖T‖ := by simpa [hu] using T.le_opNorm u
  have nonempty (T : H →L[ℝ] H) (v : H) : (values T v).Nonempty := by
    obtain ⟨u, hu, huv⟩ := hex v
    exact ⟨_, u, hu, huv, rfl⟩
  have lower (T : H →L[ℝ] H) (v : H) : BddBelow (values T v) := by
    refine ⟨-‖T‖, ?_⟩
    rintro r ⟨u, hu, _, rfl⟩
    exact (abs_le.mp (bound T u hu)).1
  have upper (T : H →L[ℝ] H) : BddAbove (levels T) := by
    refine ⟨‖T‖, ?_⟩
    rintro m ⟨v, rfl⟩
    obtain ⟨u, hu, huv⟩ := hex v
    exact (csInf_le (lower T v) (show inner ℝ u (T u) ∈ values T v from
      ⟨u, hu, huv, rfl⟩)).trans (abs_le.mp (bound T u hu)).2
  apply csSup_le (show (levels T₁).Nonempty from ⟨_, 0, rfl⟩)
  rintro m ⟨v, rfl⟩
  apply le_csSup_of_le (upper T₂) (show sInf (values T₂ v) ∈ levels T₂ from ⟨v, rfl⟩)
  apply le_csInf (nonempty T₂ v)
  rintro r ⟨u, hu, huv, rfl⟩
  exact (csInf_le (lower T₁ v) (show inner ℝ u (T₁ u) ∈ values T₁ v from
    ⟨u, hu, huv, rfl⟩)).trans (hle u)
