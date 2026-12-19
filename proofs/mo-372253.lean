import OMAStatements.S_mo_372253

-- Credit: @bigdegenenergy
-- Proof idea: the currying isomorphism Map(X,[T,A]) ≅ Map(T,[X,A]) is natural in X,
-- so the cone tested in the conclusion is isomorphic to the cone given by the hypothesis
-- (with Y = [T,A]); SpaceLimit is invariant under such an isomorphism.

namespace OMAProof372253

open CategoryTheory Limits Opposite OMA.S_mo_372253

universe u v w

variable {I : Type v} [SmallCategory I] {D : Type u} [Category.{w} D]

lemma homotopic_comp {P G1 G2 : I ⥤ SSet.{v}} {f g : P ⟶ G1} (h : Homotopic f g)
    (α : G1 ⟶ G2) : Homotopic (f ≫ α) (g ≫ α) := by
  obtain ⟨H, hH⟩ := h
  refine ⟨H ≫ α, fun i => ⟨?_, ?_⟩⟩
  · rw [NatTrans.comp_app, ← Category.assoc, (hH i).1, NatTrans.comp_app]
  · rw [NatTrans.comp_app, ← Category.assoc, (hH i).2, NatTrans.comp_app]

lemma comparison_map {G1 G2 : D ⥤ SSet.{v}} (e : G1 ⟶ G2) {K : I ⥤ D} (c : Cone K)
    {S : SSet.{v}} (u : S ⟶ G1.obj c.pt) :
    comparison (G2.mapCone c) (u ≫ e.app c.pt) =
      comparison (G1.mapCone c) u ≫ Functor.whiskerLeft K e := by
  apply NatTrans.ext
  funext i
  simp only [comparison, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.mapCone_π_app,
    Category.assoc]
  rw [e.naturality]

lemma transfer {G1 G2 : D ⥤ SSet.{v}} (e : G1 ≅ G2) {K : I ⥤ D} (c : Cone K)
    (h : SpaceLimit (G1.mapCone c)) : SpaceLimit (G2.mapCone c) := by
  intro S
  obtain ⟨h1, h2⟩ := h S
  refine ⟨fun t => ?_, fun u v huv => ?_⟩
  · obtain ⟨u, hu⟩ := h1 (t ≫ Functor.whiskerLeft K e.inv)
    refine ⟨u ≫ e.hom.app c.pt, ?_⟩
    rw [comparison_map]
    have := homotopic_comp hu (Functor.whiskerLeft K e.hom)
    have ht : (t ≫ Functor.whiskerLeft K e.inv) ≫ Functor.whiskerLeft K e.hom = t := by
      apply NatTrans.ext
      funext i
      simp
    rw [ht] at this
    exact this
  · have h' := homotopic_comp huv (Functor.whiskerLeft K e.inv)
    rw [← comparison_map, ← comparison_map] at h'
    obtain ⟨H, hH0, hH1⟩ := h2 _ _ h'
    refine ⟨H ≫ e.hom.app c.pt, ?_, ?_⟩
    · rw [← Category.assoc, hH0]; simp
    · rw [← Category.assoc, hH1]; simp

end OMAProof372253

open CategoryTheory Opposite OMA.S_mo_372253 in
theorem OMA.solution : type_of% @OMA.S_mo_372253.main := by
  intro I _ C _ _ _ _ kan A curry J _ F U c hc T
  obtain ⟨e⟩ := curry T
  exact OMAProof372253.transfer e (F.mapCocone c).op (hc ((dual A).obj (op T)))
