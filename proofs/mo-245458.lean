import OMAStatements.S_mo_245458
import Mathlib.Tactic.NormNum

open OMA.S_mo_245458

theorem OMA.solution : type_of% @OMA.S_mo_245458.main := by
  constructor
  · intro M _ K hK hne x _
    exact hK.exists_infDist_eq_dist hne x
  · let K : Set ℝ := {-1, 1}
    have hK : IsCompact K := isCompact_singleton.insert (-1 : ℝ)
    have hneg : (-1 : ℝ) ∈ K := by simp [K]
    have hpos : (1 : ℝ) ∈ K := by simp [K]
    have hne : K.Nonempty := ⟨-1, hneg⟩
    have hzero : (0 : ℝ) ∉ K := by norm_num [K]
    have hdistNeg : dist (0 : ℝ) (-1) = 1 := by norm_num [Real.dist_eq]
    have hdistPos : dist (0 : ℝ) 1 = 1 := by norm_num [Real.dist_eq]
    have hinf : Metric.infDist (0 : ℝ) K = 1 := by
      apply le_antisymm
      · calc
          Metric.infDist (0 : ℝ) K ≤ dist (0 : ℝ) (-1) :=
            Metric.infDist_le_dist_of_mem hneg
          _ = 1 := hdistNeg
      · apply (Metric.le_infDist hne).2
        intro z hz
        have hz' : z = -1 ∨ z = 1 := by simpa [K] using hz
        rcases hz' with rfl | rfl
        · exact hdistNeg.ge
        · exact hdistPos.ge
    exact ⟨K, 0, hK, hne, hzero, -1, hneg, 1, hpos, by norm_num,
      hinf.trans hdistNeg.symm, hinf.trans hdistPos.symm⟩
