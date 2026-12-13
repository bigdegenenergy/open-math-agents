import OMAStatements.S_mo_347131
import Mathlib.Analysis.Calculus.FDeriv.Const

open OMA.S_mo_347131 MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347131.main) := by
  intro h
  obtain ⟨C, _, hC⟩ := h 1 one_ne_zero (by simp)
  have hconst := hC (fun _ => (1 : ℝ)) (by
    intro x hx
    simp only [fderiv_const_apply])
  have hzero :
      (fun x : Fin 3 → ℝ =>
        -(∑ i : Fin 3, fderiv ℝ
          (fun y : Fin 3 → ℝ => fderiv ℝ (fun _ => (1 : ℝ)) y (Pi.single i 1))
          x (Pi.single i 1))) = (0 : (Fin 3 → ℝ) → ℝ) := by
    simp only [fderiv_const_apply, ContinuousLinearMap.zero_apply, Finset.sum_const_zero,
      neg_zero, Pi.zero_def]
  let Ω : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1)
  change eLpNorm (fun _ => (1 : ℝ)) 1 (volume.restrict Ω) ≤ C * eLpNorm _ 1
    (volume.restrict Ω) at hconst
  rw [hzero, eLpNorm_zero, mul_zero] at hconst
  have hvol : volume Ω = 1 := by
    simp [Ω, volume_pi_pi, Real.volume_Ioo]
  rw [eLpNorm_const' _ one_ne_zero (by simp), Measure.restrict_apply_univ, hvol] at hconst
  simpa using hconst
