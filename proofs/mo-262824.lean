import OMAStatements.S_mo_262824

open OMA.S_mo_262824

theorem OMA.solution : type_of% @OMA.S_mo_262824.main := by
  intro R L _ _ _ z
  rw [Subring.mem_center_iff]
  constructor
  · intro h x
    exact (h (UniversalEnvelopingAlgebra.ι R x)).symm
  · intro h y
    let q := UniversalEnvelopingAlgebra.mkAlgHom R L
    have hq : Function.Surjective q :=
      RingCon.mkₐ_surjective (UniversalEnvelopingAlgebra.ringCon R L)
    obtain ⟨a, rfl⟩ := hq y
    suffices ha : Commute z (q a) from ha.eq.symm
    induction a using TensorAlgebra.induction with
    | algebraMap r =>
      rw [q.commutes]
      exact Algebra.commute_algebraMap_right r z
    | ι x => exact h x
    | mul a b ha hb =>
      rw [map_mul]
      exact ha.mul_right hb
    | add a b ha hb =>
      rw [map_add]
      exact ha.add_right hb
