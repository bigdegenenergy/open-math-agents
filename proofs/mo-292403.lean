import OMAStatements.S_mo_292403

open OMA.S_mo_292403
open Set Topology AlgebraicGeometry

namespace OMA.P_mo_292403

variable {Y : Type*} [TopologicalSpace Y]

abbrev N (z : Y) := {C : Set Y // IsClopen C ∧ z ∈ C}

def Q (z : Y) : Set Y := ⋂ C : N z, C.1

lemma avoid (z : Y) {K : Set Y} (hK : IsCompact K)
    (h : K ∩ Q z = ∅) : ∃ C : N z, K ∩ C.1 = ∅ := by
  letI : Nonempty (N z) := ⟨⟨univ, isClopen_univ, mem_univ z⟩⟩
  exact hK.elim_directed_family_closed (fun C : N z => C.1)
    (fun C => C.2.1.1) h (fun A B =>
      ⟨⟨A.1 ∩ B.1, A.2.1.inter B.2.1, A.2.2, B.2.2⟩,
        inter_subset_left, inter_subset_right⟩)

lemma memQ (z : Y) : z ∈ Q z := mem_iInter.mpr fun C => C.2.2

lemma qsub (z : Y) (C : N z) : Q z ⊆ C.1 := iInter_subset _ C

lemma component_eq_Q [CompactSpace Y] [PrespectralSpace Y] [QuasiSeparatedSpace Y]
    (z : Y) : connectedComponent z = Q z := by
  apply subset_antisymm connectedComponent_subset_iInter_isClopen
  apply IsPreconnected.subset_connectedComponent _ (memQ z)
  intro a b ha hb hab hqa hqb
  by_contra hn
  have hQ : IsClosed (Q z) := isClosed_iInter fun C : N z => C.2.1.1
  have e1 : Q z ∩ a = Q z ∩ bᶜ := by
    ext x
    constructor
    · rintro ⟨hx, hxa⟩
      exact ⟨hx, fun hxb => hn ⟨x, hx, hxa, hxb⟩⟩
    · rintro ⟨hx, hxb⟩
      exact ⟨hx, (hab hx).resolve_right hxb⟩
  have e2 : Q z ∩ b = Q z ∩ aᶜ := by
    ext x
    constructor
    · rintro ⟨hx, hxb⟩
      exact ⟨hx, fun hxa => hn ⟨x, hx, hxa, hxb⟩⟩
    · rintro ⟨hx, hxa⟩
      exact ⟨hx, (hab hx).resolve_left hxa⟩
  obtain ⟨A, hAc, hAo, hAs, hAa⟩ :=
    PrespectralSpace.exists_isCompact_and_isOpen_between
      (show IsCompact (Q z ∩ a) by rw [e1]; exact (hQ.inter hb.isClosed_compl).isCompact)
      ha inter_subset_right
  obtain ⟨B, hBc, hBo, hBs, hBb⟩ :=
    PrespectralSpace.exists_isCompact_and_isOpen_between
      (show IsCompact (Q z ∩ b) by rw [e2]; exact (hQ.inter ha.isClosed_compl).isCompact)
      hb inter_subset_right
  have hK : IsCompact ((A ∪ B)ᶜ ∪ (A ∩ B)) :=
    (hAo.union hBo).isClosed_compl.isCompact.union
      (QuasiSeparatedSpace.inter_isCompact A B hAo hAc hBo hBc)
  have hKQ : ((A ∪ B)ᶜ ∪ (A ∩ B)) ∩ Q z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hq⟩
    rcases hx with hx | ⟨hxA, hxB⟩
    · rcases hab hq with hxa | hxb
      · exact hx (Or.inl (hAs ⟨hq, hxa⟩))
      · exact hx (Or.inr (hBs ⟨hq, hxb⟩))
    · exact hn ⟨x, hq, hAa hxA, hBb hxB⟩
  obtain ⟨C, hC⟩ := avoid z hK hKQ
  have hcnot : ∀ x ∈ C.1, x ∉ ((A ∪ B)ᶜ ∪ (A ∩ B)) := by
    intro x hx hk
    have : x ∈ (∅ : Set Y) := hC ▸ (show x ∈ _ ∩ C.1 from ⟨hk, hx⟩)
    exact this
  have hcover : C.1 ⊆ A ∪ B := by
    intro x hx
    by_contra h
    exact hcnot x hx (Or.inl h)
  have hdis : C.1 ∩ (A ∩ B) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hxab⟩
    exact hcnot x hx (Or.inr hxab)
  have hCA : IsClopen (C.1 ∩ A) :=
    isClopen_inter_of_disjoint_cover_clopen' C.2.1 hcover hAo hBo (by
      simpa only [Set.inter_assoc] using hdis)
  by_cases hzA : z ∈ A
  · obtain ⟨x, hxq, hxb⟩ := hqb
    have hx := qsub z ⟨C.1 ∩ A, hCA, C.2.2, hzA⟩ hxq
    exact hn ⟨x, hxq, hAa hx.2, hxb⟩
  · have hz : z ∈ (C.1 ∩ A)ᶜ := fun h => hzA h.2
    obtain ⟨x, hxq, hxa⟩ := hqa
    exact qsub z ⟨(C.1 ∩ A)ᶜ, hCA.compl, hz⟩ hxq
      ⟨qsub z C hxq, hAs ⟨hxq, hxa⟩⟩

end OMA.P_mo_292403

open OMA.P_mo_292403

theorem OMA.solution : type_of% @OMA.S_mo_292403.main := by
  intro X hX hqs U hU Z hZ ⟨z, hz, heq⟩
  let V := (U : Set X)
  letI : CompactSpace V := isCompact_iff_compactSpace.mp hU.isCompact
  have ho : IsOpen V := U.isOpen
  letI : PrespectralSpace V := ho.isOpenEmbedding_subtypeVal.prespectralSpace
  letI : QuasiSeparatedSpace V := ho.isOpenEmbedding_subtypeVal.quasiSeparatedSpace
  let zz : V := ⟨z, hz⟩
  have hZV : Z ⊆ V := heq ▸ connectedComponentIn_subset V z
  have hi : Z = Subtype.val '' Q zz := by
    rw [heq, connectedComponentIn_eq_image hz, component_eq_Q]
  obtain ⟨W, hWc, hWo, hWs, hWZ⟩ :=
    PrespectralSpace.exists_isCompact_and_isOpen_between ho.isClosed_compl.isCompact
      hZ.isOpen_compl (by intro x hx hxZ; exact hx (hZV hxZ))
  let K : Set V := Subtype.val ⁻¹' W
  have hK : IsCompact K := by
    rw [ho.isOpenEmbedding_subtypeVal.isEmbedding.isCompact_iff]
    have e : Subtype.val '' K = V ∩ W := by
      ext x
      simp [K, and_comm]
    rw [e]
    exact QuasiSeparatedSpace.inter_isCompact V W ho hU.isCompact hWo hWc
  have hKQ : K ∩ Q zz = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hxK, hxQ⟩
    exact hWZ hxK (hi.symm ▸ mem_image_of_mem Subtype.val hxQ)
  obtain ⟨C, hC⟩ := avoid zz hK hKQ
  let D : Set X := Subtype.val '' C.1
  have hDopen : IsOpen D := ho.isOpenMap_subtype_val _ C.2.1.2
  have hDclosed : IsClosed D := by
    have e : Dᶜ = W ∪ (Subtype.val '' C.1ᶜ) := by
      ext x
      constructor
      · intro hx
        by_cases hxV : x ∈ V
        · right
          exact ⟨⟨x, hxV⟩, fun hc => hx ⟨⟨x, hxV⟩, hc, rfl⟩, rfl⟩
        · exact Or.inl (hWs hxV)
      · rintro (hxW | ⟨y, hy, rfl⟩) ⟨x, hx, he⟩
        · have hxK : x ∈ K := by simpa [K, he] using hxW
          have : x ∈ (∅ : Set V) := hC ▸ (show x ∈ K ∩ C.1 from ⟨hxK, hx⟩)
          exact this
        · exact hy (Subtype.ext he ▸ hx)
    exact isOpen_compl_iff.mp (e ▸ hWo.union
      (ho.isOpenMap_subtype_val _ C.2.1.1.isOpen_compl))
  rw [heq]
  refine ⟨z, subset_antisymm ?_ ?_⟩
  · exact isPreconnected_connectedComponentIn.subset_connectedComponent (mem_connectedComponentIn hz)
  · exact isPreconnected_connectedComponent.subset_connectedComponentIn mem_connectedComponent
      ((show IsClopen D from ⟨hDclosed, hDopen⟩).connectedComponent_subset
        ⟨zz, C.2.2, rfl⟩ |>.trans (by rintro x ⟨y, hy, rfl⟩; exact y.2))
