import OMAStatements.S_mo_218156

open OMA.S_mo_218156

namespace OMA.P_mo_218156

lemma cnfSAT_complete : NPComplete cnfSAT := by
  constructor
  · exact ⟨id, ⟨Turing.idComputableInPolyTime (id : Word → Word)⟩, fun _ => Iff.rfl⟩
  · exact fun _ h => h

lemma nil_mem_cnfSAT : ([] : Word) ∈ cnfSAT := by
  refine ⟨[], rfl, fun _ => false, ?_⟩
  simp

lemma no_universal_increasing_witness : ¬ UniversalIncreasingWitness := by
  rintro ⟨W, _, universal⟩
  obtain ⟨f, sampler, _, increasing⟩ := universal cnfSAT cnfSAT_complete
  have nil_in_image : ([] : Word) ∈ f '' W := by
    rw [sampler.2.2]
    exact nil_mem_cnfSAT
  obtain ⟨w, hw, hfw⟩ := nil_in_image
  exact Nat.not_lt_zero w.length (by
    simpa only [hfw, List.length_nil] using increasing w hw)

end OMA.P_mo_218156

theorem OMA.solution : type_of% @OMA.S_mo_218156.main :=
  fun h => (OMA.P_mo_218156.no_universal_increasing_witness h).elim
