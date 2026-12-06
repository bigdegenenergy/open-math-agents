import OMAStatements.S_mo_489709

open OMA.S_mo_489709

namespace OMA.P_mo_489709

lemma key (X : Type) [MetricSpace X] (m : ℕ) (u : Fin (m + 2) → X) (x y : Fin (m + 2)) :
    dist (u x) (u y) ≤ dist (fun i : Fin (m + 1) => dist (u x) (u (Fin.castSucc i)))
      (fun i : Fin (m + 1) => dist (u y) (u (Fin.castSucc i))) ∧
    dist (fun i : Fin (m + 1) => dist (u x) (u (Fin.castSucc i)))
      (fun i : Fin (m + 1) => dist (u y) (u (Fin.castSucc i))) ≤ dist (u x) (u y) := by
  constructor
  · by_cases hx : x = Fin.last (m + 1)
    · by_cases hy : y = Fin.last (m + 1)
      · rw [hx, hy, dist_self]
        exact dist_nonneg
      · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hy
        have h := dist_le_pi_dist (fun i : Fin (m + 1) => dist (u x) (u (Fin.castSucc i)))
          (fun i : Fin (m + 1) => dist (u y) (u (Fin.castSucc i))) j
        simp only [hj, dist_self, Real.dist_eq, sub_zero] at h
        rwa [abs_of_nonneg dist_nonneg] at h
    · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hx
      have h := dist_le_pi_dist (fun i : Fin (m + 1) => dist (u x) (u (Fin.castSucc i)))
        (fun i : Fin (m + 1) => dist (u y) (u (Fin.castSucc i))) j
      simp only [hj, dist_self, Real.dist_eq, zero_sub, abs_neg] at h
      rwa [abs_of_nonneg dist_nonneg, dist_comm (u y) (u x)] at h
  · rw [dist_pi_le_iff dist_nonneg]
    intro i
    rw [Real.dist_eq]
    exact abs_dist_sub_le _ _ _

end OMA.P_mo_489709

theorem OMA.solution : type_of% @OMA.S_mo_489709.main := by
  intro X _ k hk u hu D hD
  obtain _ | _ | m := k
  · omega
  · refine ⟨1, one_pos, le_max_left _ _, fun _ _ => 0,
      fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega), fun x y => ?_⟩
    have hxy : x = y := Fin.ext (by have := x.isLt; have := y.isLt; omega)
    rw [hxy]
    simp
  · refine ⟨m + 1, Nat.succ_pos m, le_max_of_le_right (by omega),
      fun x i => dist (u x) (u (Fin.castSucc i)), ?_, fun x y => ?_⟩
    · intro x y hxy
      apply hu
      have h := (OMA.P_mo_489709.key X m u x y).1
      have hxy' : (fun i : Fin (m + 1) => dist (u x) (u (Fin.castSucc i)))
          = (fun i : Fin (m + 1) => dist (u y) (u (Fin.castSucc i))) := hxy
      rw [hxy', dist_self] at h
      exact dist_le_zero.mp h
    · have h := OMA.P_mo_489709.key X m u x y
      exact ⟨h.1, h.2.trans (le_mul_of_one_le_left dist_nonneg hD.le)⟩
