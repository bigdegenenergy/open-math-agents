import OMAStatements.S_mo_106862
import Mathlib.Tactic

open OMA.S_mo_106862 MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106862.main) := by
  intro h
  let P : List (List (ℤ × ℕ × ℕ)) :=
    [[(1, 1, 0), (-2, 0, 0)], [(3, 0, 0), (-1, 1, 0)],
     [(1, 0, 1)], [(1, 0, 0), (-1, 0, 1)]]
  have hP : semialgSet P = Set.Icc (2 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext z
    change z ∈ semialgSet P ↔ (2 ≤ z.1 ∧ z.1 ≤ 3) ∧ (0 ≤ z.2 ∧ z.2 ≤ 1)
    simp [P, semialgSet, evalPoly2, Set.mem_prod, Set.mem_Icc]
    constructor <;> intro hz
    · rcases hz with ⟨ha, hb, hc, hd⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨hc, by linarith⟩⟩
    · rcases hz with ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
      exact ⟨by linarith, by linarith, hc, by linarith⟩
  have hv : volume (semialgSet P) = 1 := by
    rw [hP, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    norm_num
  have he : truncatedGridCover (semialgSet P) 1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    simp only [truncatedGridCover, Set.mem_iUnion] at hz
    rcases hz with ⟨i, hi, j, _, ⟨w, hw, hwc⟩, _⟩
    have hi' : i < 1 := by
      simpa using (Finset.mem_Ico.mp hi).2
    have hix : ((i + 1 : ℤ) : ℝ) ≤ 1 := by
      exact_mod_cast (show i + 1 ≤ 1 by omega)
    rw [hP] at hw
    have hlo : (2 : ℝ) ≤ w.1 := hw.1.1
    have hup : w.1 ≤ ((i + 1 : ℤ) : ℝ) := by
      simpa using hwc.1.2
    linarith
  have hle := h P (by simp [hv]) 1 le_rfl
  simpa [hv, he] using hle
