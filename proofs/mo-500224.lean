import OMAStatements.S_mo_500224

open OMA.S_mo_500224

namespace OMA.P_mo_500224

lemma mem_frontier_of_mem_side (P : Polygon) {s : Set UpperHalfPlane}
    (hs : s ∈ P.sides) {y : UpperHalfPlane} (hy : y ∈ s) : y ∈ frontier P.region := by
  rw [P.frontier_eq]
  exact Set.mem_iUnion₂.mpr ⟨s, hs, hy⟩

lemma eq_or_frontier (P : Polygon) {a b : P.Point}
    (h : Relation.EqvGen P.Step a b) :
    a = b ∨ (a.2.val ∈ frontier P.region ∧ b.2.val ∈ frontier P.region) := by
  induction h with
  | rel a b h =>
      obtain ⟨s, ha, _, hb⟩ := h
      exact Or.inr ⟨mem_frontier_of_mem_side P s.property ha,
        mem_frontier_of_mem_side P (P.image_is_side s) ⟨a.2.val, ha, hb.symm⟩⟩
  | refl => exact Or.inl rfl
  | symm a b _ hab =>
      rcases hab with hab | ⟨ha, hb⟩
      · exact Or.inl hab.symm
      · exact Or.inr ⟨hb, ha⟩
  | trans a b c _ _ hab hbc =>
      rcases hab with rfl | ⟨ha, hb⟩
      · exact hbc
      rcases hbc with rfl | ⟨_, hc⟩
      · exact Or.inr ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hc⟩

lemma class_eq_of_interior (P : Polygon) {x : ↥(closure P.region)}
    (hx : x.val ∈ P.region) {a : P.Point} (ha : a ∈ P.glueClass (1, x)) :
    (1, x) = a := by
  rcases eq_or_frontier P ha with e | ⟨hfront, _⟩
  · exact e
  exact (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr P.isOpen_region) hfront hx).elim

end OMA.P_mo_500224

open OMA.P_mo_500224

theorem OMA.solution : type_of% @OMA.S_mo_500224.main := by
  intro P hpair hUniform
  obtain ⟨s, hs⟩ := hpair
  obtain ⟨r, hr, hA6⟩ := hUniform
  obtain ⟨y, hy⟩ := P.nonempty_side s.val s.property
  have hyClosed : y ∈ closure P.region :=
    frontier_subset_closure (mem_frontier_of_mem_side P s.property hy)
  obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.mp hyClosed r hr
  let center : ↥(closure P.region) := ⟨x, subset_closure hx⟩
  have hyBall : y ∈ Metric.ball center.val r := hdist
  let base : P.Point := (1, ⟨y, hyClosed⟩)
  have pairMem : P.pair s ∈ P.group := Subgroup.subset_closure ⟨s, rfl⟩
  have imageClosed : P.pair s y ∈ closure P.region :=
    frontier_subset_closure (mem_frontier_of_mem_side P (P.image_is_side s) ⟨y, hy, rfl⟩)
  let glued : P.Point := (⟨(P.pair s)⁻¹, P.group.inv_mem pairMem⟩, ⟨P.pair s y, imageClosed⟩)
  have hstep : P.Step base glued := ⟨s, hy, (one_mul _).symm, rfl⟩
  obtain ⟨a, hfiber⟩ := (hA6 center).2.2 y hyBall
  have hbase : base ∈ {b ∈ P.neighborhood center r | P.eval b = y} :=
    ⟨⟨(1, center), Relation.EqvGen.refl _, rfl, hyBall⟩, rfl⟩
  have hbaseClass : base ∈ P.glueClass a := by
    rw [← hfiber]
    exact hbase
  have hgluedClass : glued ∈ P.glueClass a :=
    Relation.EqvGen.trans _ _ _ hbaseClass (Relation.EqvGen.rel _ _ hstep)
  have hgluedFiber : glued ∈ {b ∈ P.neighborhood center r | P.eval b = y} := by
    rw [hfiber]
    exact hgluedClass
  obtain ⟨b, hb, hgroup, _⟩ := hgluedFiber.1
  have hidentity : (1 : P.group) = b.1 := congrArg Prod.fst (class_eq_of_interior P hx hb)
  have hinverse : (P.pair s)⁻¹ = 1 := congrArg Subtype.val (hgroup.trans hidentity.symm)
  exact hs (inv_eq_one.mp hinverse)
