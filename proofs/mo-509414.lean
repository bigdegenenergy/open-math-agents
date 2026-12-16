import OMAStatements.S_mo_509414

open OMA.S_mo_509414

namespace OMA.P_mo_509414

theorem basicInconsistent (M : SmallSetStructure) (h : BasicAxioms M) : False := by
  let u := M.dualProject M.emptySet M.emptySet
  have allMem (x : M.Carrier) : M.mem x u :=
    ((h.dualProject M.emptySet M.emptySet).2 x).mpr (fun _ hx => hx)
  let d := M.equalityTable u
  let e := M.membershipTable u
  let c := M.pseudocomplement e M.emptySet d
  have eqTable (x : M.Carrier) : M.mem (M.orderedPair x x) d :=
    ((h.equalityTable u).2 _).mpr ⟨x, rfl, allMem x⟩
  have memTable (x : M.Carrier) : M.mem (M.orderedPair x x) e ↔ M.mem x x := by
    constructor
    · intro hx
      obtain ⟨a, b, he, hab, _⟩ := ((h.membershipTable u).2 _).mp hx
      obtain ⟨rfl, rfl⟩ := h.orderedPairInjective x x a b he
      exact hab
    · intro hx
      exact ((h.membershipTable u).2 _).mpr ⟨x, x, rfl, hx, allMem x⟩
  have diagonal (x : M.Carrier) : M.mem (M.orderedPair x x) c ↔ ¬ M.mem x x := by
    rw [(h.pseudocomplement e M.emptySet d).2]
    change ((M.mem (M.orderedPair x x) e → M.mem (M.orderedPair x x) M.emptySet) ∧
      M.mem (M.orderedPair x x) d) ↔ ¬ M.mem x x
    rw [memTable x]
    exact ⟨fun hx hxx => ((h.emptySet.2 _).mp (hx.1 hxx)),
      fun hx => ⟨fun hxx => (hx hxx).elim, eqTable x⟩⟩
  let r := M.project c
  have russell (x : M.Carrier) : M.mem x r ↔ ¬ M.mem x x := by
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := ((h.project c).2 x).mp hx
      have hd := (((h.pseudocomplement e M.emptySet d).2 _).mp hy).2
      obtain ⟨a, he, _⟩ := ((h.equalityTable u).2 _).mp hd
      obtain ⟨hxa, hya⟩ := h.orderedPairInjective x y a a he
      have hyx : y = x := hya.trans hxa.symm
      rw [hyx] at hy
      exact (diagonal x).mp hy
    · intro hx
      exact ((h.project c).2 x).mpr ⟨x, (diagonal x).mpr hx⟩
  have hn : ¬ M.mem r r := fun hr => (russell r).mp hr hr
  exact hn ((russell r).mpr hn)

abbrev pureSets : SetStructure where
  Carrier := ZFSet.{0}
  atom _ := False
  mem x y := x ∈ y

theorem pureSetsZermelo : IsZermelo pureSets := by
  constructor
  · intro a ha
    exact ha.elim
  · intro a b _ _ h
    exact ZFSet.ext h
  · exact ⟨∅, not_false, fun z hz => ZFSet.notMem_empty z hz⟩
  · intro a b
    exact ⟨{a, b}, not_false, fun _ => ZFSet.mem_pair⟩
  · intro a _
    exact ⟨ZFSet.sUnion a, not_false, fun _ => ZFSet.mem_sUnion⟩
  · intro a _
    refine ⟨ZFSet.powerset a, not_false, fun z => ?_⟩
    exact ⟨fun hz => ⟨not_false, ZFSet.mem_powerset.mp hz⟩,
      fun hz => ZFSet.mem_powerset.mpr hz.2⟩
  · refine ⟨ZFSet.omega, not_false, ⟨∅, ⟨not_false, ?_⟩, ZFSet.omega_zero⟩, ?_⟩
    · exact ZFSet.notMem_empty
    · intro a ha
      refine ⟨insert a a, ⟨not_false, fun z => ?_⟩, ZFSet.omega_succ ha⟩
      exact ZFSet.mem_insert_iff.trans or_comm
  · intro n φ v a _
    exact ⟨a.sep (fun z => pureSets.realize φ (fun x => x.elim z v)), not_false,
      fun z => ZFSet.mem_sep⟩
  · intro a h
    obtain ⟨z, hz⟩ := h
    have ha : a ≠ (∅ : ZFSet.{0}) := fun he => ZFSet.notMem_empty z (he ▸ hz)
    obtain ⟨b, hb, he⟩ := ZFSet.regularity a ha
    exact ⟨b, hb, fun w hw hwb => ZFSet.notMem_empty w (he ▸ ZFSet.mem_inter.mpr ⟨hw, hwb⟩)⟩

theorem pureSetsZFA : IsZFA pureSets where
  toIsZermelo := pureSetsZermelo
  replacement := by
    classical
    intro n φ v a _ h
    let f (x : ↥a) : ZFSet.{0} := Classical.choose (h x.val x.property)
    have hf (x : ↥a) := Classical.choose_spec (h x.val x.property)
    refine ⟨ZFSet.range f, not_false, fun y => ?_⟩
    change y ∈ ZFSet.range f ↔
      ∃ x, x ∈ a ∧ pureSets.realize φ (replacementAssignment v x y)
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, (hf x).1⟩
    · rintro ⟨x, hx, hy⟩
      exact ⟨⟨x, hx⟩, ((hf ⟨x, hx⟩).2 y hy).symm⟩

theorem nonconservative {Base : SetStructure → Prop} {Ext : SmallSetStructure → Prop}
    (hBase : Base pureSets) (hExt : ∀ M, Ext M → BasicAxioms M) :
    ¬ Conservative Base Ext := by
  intro h
  have hb := h ⊥ (fun M hM => (basicInconsistent M (hExt M hM)).elim) pureSets hBase
  exact hb

end OMA.P_mo_509414

open OMA.P_mo_509414

theorem OMA.solution : type_of% @OMA.S_mo_509414.main := by
  exact ⟨nonconservative pureSetsZermelo (fun _ h => h.1.toBasicAxioms),
    fun _ => nonconservative pureSetsZFA (fun _ h => h.1.toBasicAxioms)⟩
