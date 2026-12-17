import OMAStatements.S_mo_119906

open OMA.S_mo_119906

namespace OMA.P_mo_119906

theorem orbit_of_normed (K : Type*) [NormedAddCommGroup K] (x y : K) :
    SameBallTreeOrbit K x y := by
  refine ⟨Equiv.addRight (y - x), ?_, ?_, ?_⟩
  · simp
  · intro c r
    ext z
    simp only [Equiv.coe_addRight, Set.mem_image, Metric.mem_closedBall]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [dist_add_right]
      exact hw
    · intro hz
      refine ⟨z - (y - x), ?_, by abel⟩
      have : z - (y - x) - c = z - (c + (y - x)) := by abel
      rw [dist_eq_norm, this, ← dist_eq_norm]
      exact hz
  · intro A B
    exact Set.image_subset_image_iff (Equiv.injective _)

end OMA.P_mo_119906

theorem OMA.solution : type_of% @OMA.S_mo_119906.main := by
  refine ⟨fun K _ x y => OMA.P_mo_119906.orbit_of_normed K x y, ?_⟩
  intro p _ x y _ _
  exact OMA.P_mo_119906.orbit_of_normed (PadicComplex p) x y
