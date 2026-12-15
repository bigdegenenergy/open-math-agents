import OMAStatements.S_mo_474480
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Constructions.SumProd

-- Credit: @bigdegenenergy.

open Set

namespace OMA.S_mo_474480

-- An open quotient map restricts to an open quotient map onto the image of an open set.
private theorem open_imageFactorization {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {q : X → Y} (hq : IsOpenQuotientMap q) {U : Set X} (hU : IsOpen U) :
    IsOpenQuotientMap (U.imageFactorization q) := by
  refine ⟨imageFactorization_surjective, (hq.continuous.comp continuous_subtype_val).subtype_mk _, ?_⟩
  intro W hW
  have h : IsOpen ((q ∘ (Subtype.val : U → X)) '' W) :=
    (hq.isOpenMap.comp hU.isOpenMap_subtype_val) _ hW
  have he : U.imageFactorization q '' W =
      Subtype.val ⁻¹' ((q ∘ (Subtype.val : U → X)) '' W) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, Subtype.ext hxy⟩
  rw [he]
  exact h.preimage continuous_subtype_val

-- A continuous homotopy, constant on the fibers at each time, descends continuously.
private theorem categorical_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {q : X → Y} (hq : IsOpenQuotientMap q) {U : Set X} (hU : IsOpen U) (p : Y)
    (H : unitInterval × U → Y) (hc : Continuous H)
    (hzero : ∀ x : U, H (0, x) = q x) (hone : ∀ x : U, H (1, x) = p)
    (hfib : ∀ (t : unitInterval) (x y : U), q x = q y → H (t, x) = H (t, y)) :
    IsCategorical (q '' U) := by
  let f := U.imageFactorization q
  have hf : IsOpenQuotientMap f := open_imageFactorization hq hU
  let s (y : q '' U) := Classical.choose (hf.surjective y)
  have hs (y : q '' U) : f (s y) = y := Classical.choose_spec (hf.surjective y)
  let K : unitInterval × (q '' U : Set Y) → Y := fun z => H (z.1, s z.2)
  have hK (t : unitInterval) (x : U) : K (t, f x) = H (t, x) :=
    hfib t _ _ (congrArg Subtype.val (hs (f x)))
  have hp : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval) f) :=
    IsOpenQuotientMap.id.prodMap hf
  refine ⟨hq.isOpenMap _ hU, p, K, ?_, ?_, ?_⟩
  · apply hp.continuous_comp_iff.mp
    have he : K ∘ Prod.map id f = H := funext fun z => hK z.1 z.2
    rwa [he]
  · intro y
    obtain ⟨x, rfl⟩ := hf.surjective y
    exact (hK 0 x).trans (hzero x)
  · intro y
    obtain ⟨x, rfl⟩ := hf.surjective y
    exact (hK 1 x).trans (hone x)

private theorem orbit_categorical_image (G : Type*) [Group G] {X : Type*}
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {U : Set X} (hU : IsEquivariantCategorical G U) :
    IsCategorical (Quotient.mk (MulAction.orbitRel G X) '' U) := by
  let q := Quotient.mk (MulAction.orbitRel G X)
  have hq : IsOpenQuotientMap q := MulAction.isOpenQuotientMap_quotientMk
  have hsmul (g : G) (x : X) : q (g • x) = q x :=
    MulAction.orbitRel.Quotient.quotient_smul_eq
  obtain ⟨ho, hinv, p, H, hc, he, hzero, hone⟩ := hU
  refine categorical_image hq ho (q p) (q ∘ H) (hq.continuous.comp hc)
    (fun x => congrArg q (hzero x)) ?_ ?_
  · intro x
    obtain ⟨g, hg⟩ := hone x
    exact (congrArg q hg).trans (hsmul g p)
  · intro t x y hxy
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hxy)
    have hy : g • y.val ∈ U := hinv g y.val y.property
    have hx : x = ⟨g • y.val, hy⟩ := Subtype.ext hg.symm
    change q (H (t, x)) = q (H (t, y))
    rw [hx, he]
    exact hsmul g _

end OMA.S_mo_474480

open OMA.S_mo_474480 in
theorem OMA.solution : type_of% @OMA.S_mo_474480.main := by
  intro G _ X _ _ _
  unfold equivariantLSCategory
  apply le_sInf
  rintro k ⟨n, U, rfl, hU, hcov⟩
  let q := Quotient.mk (MulAction.orbitRel G X)
  have hq : IsOpenQuotientMap q := MulAction.isOpenQuotientMap_quotientMk
  unfold lsCategory
  apply sInf_le
  refine ⟨n, fun i => q '' U i, rfl, fun i => orbit_categorical_image G (hU i), ?_⟩
  rw [← image_iUnion, hcov, image_univ, hq.surjective.range_eq]
