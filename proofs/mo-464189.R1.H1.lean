import OMAReductions.R_mo_464189_R1
import Mathlib.NumberTheory.LSeries.ZetaZeros

/-! Credit: @bigdegenenergy -/

open Set

theorem OMA.solution : OMA.R_mo_464189_R1.H1 := by
  classical
  let D := Metric.closedBall (0 : ℂ) 2 ∩ riemannZetaZeros
  have hD : D.Finite := (isCompact_closedBall (0 : ℂ) 2).inter_riemannZetaZeros_finite
  let A : Set ℝ := insert 1 (Complex.im '' D ∩ Ioi 0)
  have hA : A.Finite := ((hD.image Complex.im).inter_of_left (Ioi 0)).insert 1
  let F := hA.toFinset
  have hOne : (1 : ℝ) ∈ F := hA.mem_toFinset.mpr (mem_insert 1 _)
  have hF : F.Nonempty := ⟨1, hOne⟩
  let ε := F.min' hF
  have hεmem : ε ∈ A := hA.mem_toFinset.mp (F.min'_mem hF)
  have hεpos : 0 < ε := by
    rcases mem_insert_iff.mp hεmem with h | h
    · rw [h]
      exact zero_lt_one
    · exact h.2
  have hεle : ε ≤ 1 := F.min'_le 1 hOne
  refine ⟨ε, hεpos, ?_⟩
  intro t ht htε
  refine ⟨?_⟩
  rintro ⟨s, hr, hr', hi, hz⟩
  have him : 0 < s.im := hi.symm ▸ ht
  have hsD : s ∈ D := by
    refine ⟨?_, mem_riemannZetaZeros.mpr hz⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ = s.re + t := by rw [abs_of_pos hr, abs_of_pos him, hi]
      _ ≤ 2 := by linarith
  have htA : t ∈ A := mem_insert_of_mem _ ⟨⟨s, hsD, hi⟩, ht⟩
  exact (not_lt_of_ge (F.min'_le t (hA.mem_toFinset.mpr htA))) htε
