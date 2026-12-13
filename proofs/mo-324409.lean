import OMAStatements.S_mo_324409

open OMA.S_mo_324409

namespace OMA.P_mo_324409

theorem noncommuting (n : ℕ) (hn : 3 < n) :
    ∃ g h : alternatingGroup (Fin n), g * h ≠ h * g := by
  by_contra! h
  have hc := alternatingGroup.isMulCommutative_iff_card_le_three.mp
    (isMulCommutative_iff.mpr h)
  exact (Nat.not_le_of_lt hn) (by simpa using hc)

theorem stabilizer_equiv :
    Nonempty (MulAction.stabilizer (alternatingGroup (Fin 6)) (0 : Fin 6) ≃*
      alternatingGroup (Fin 5)) := by
  let s := (Finset.univ : Finset (Fin 6)).erase 0
  have hr : MulAction.stabilizer (alternatingGroup (Fin 6)) (0 : Fin 6) =
      (alternatingGroup.ofSubtype s).range := by
    ext g
    rw [MulAction.mem_stabilizer_iff, alternatingGroup.mem_range_ofSubtype_iff]
    change (g : Equiv.Perm (Fin 6)) 0 = 0 ↔ (g : Equiv.Perm (Fin 6)).support ⊆ s
    constructor
    · intro hg x hx
      have hm := Equiv.Perm.mem_support.mp hx
      have hne : x ≠ 0 := fun h => hm (h.symm ▸ hg)
      simp [s, hne]
    · intro hg
      by_contra h
      have hz := hg (Equiv.Perm.mem_support.mpr h)
      simpa [s] using hz
  let e : s ≃ Fin 5 := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp)
  have hm : (alternatingGroup s).map (e.permCongrHom : Equiv.Perm s →*
      Equiv.Perm (Fin 5)) = alternatingGroup (Fin 5) := by
    ext g
    rw [← MulEquiv.toMonoidHom_eq_coe e.permCongrHom, Subgroup.mem_map_equiv, Equiv.Perm.mem_alternatingGroup,
      Equiv.Perm.mem_alternatingGroup]
    change Equiv.Perm.sign (e.symm.permCongr g) = 1 ↔ Equiv.Perm.sign g = 1
    rw [Equiv.Perm.sign_permCongr]
  exact ⟨(MulEquiv.subgroupCongr hr).trans
    (MonoidHom.ofInjective (alternatingGroup.ofSubtype_injective (s := s))).symm |>.trans
    ((e.permCongrHom.subgroupMap (alternatingGroup s)).trans (MulEquiv.subgroupCongr hm))⟩

end OMA.P_mo_324409

theorem OMA.solution : type_of% @OMA.S_mo_324409.main := by
  exact ⟨alternatingGroup.isSimpleGroup (by simp), OMA.P_mo_324409.noncommuting 6 (by decide),
    alternatingGroup.isSimpleGroup (by simp), OMA.P_mo_324409.noncommuting 5 (by decide),
    OMA.P_mo_324409.stabilizer_equiv⟩
