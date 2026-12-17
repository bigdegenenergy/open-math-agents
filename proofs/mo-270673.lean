import OMAStatements.S_mo_270673

open Set TopologicalSpace CategoryTheory
open Filter hiding map_top map_bot map_inf map_sup
open scoped Topology
open OMA.S_mo_270673

namespace OMA.P_mo_270673

variable {X : Type*} {B : BooleanSubalgebra (Set X)}

lemma basic_top : basic (⊤ : B) = univ := by
  ext p
  change p ⊤ ↔ True
  rw [map_top]
  rfl

lemma basic_bot : basic (⊥ : B) = ∅ := by
  ext p
  change p ⊥ ↔ False
  rw [map_bot]
  rfl

lemma basic_inf (U V : B) : basic (U ⊓ V) = basic U ∩ basic V := by
  ext p
  change p (U ⊓ V) ↔ p U ∧ p V
  rw [map_inf]
  rfl

lemma basic_sup (U V : B) : basic (U ⊔ V) = basic U ∪ basic V := by
  ext p
  change p (U ⊔ V) ↔ p U ∨ p V
  rw [map_sup]
  rfl

def limitPoint (q : Ultrafilter (Spectrum B)) : Spectrum B where
  toFun U := basic U ∈ q
  map_top' := by
    change (basic (⊤ : B) ∈ q) = True
    rw [basic_top]
    exact eq_true univ_mem
  map_bot' := by
    change (basic (⊥ : B) ∈ q) = False
    rw [basic_bot]
    exact eq_false q.empty_notMem
  map_inf' U V := by
    change (basic (U ⊓ V) ∈ q) = ((basic U ∈ q) ∧ (basic V ∈ q))
    rw [basic_inf]
    exact propext inter_mem_iff
  map_sup' U V := by
    change (basic (U ⊔ V) ∈ q) = ((basic U ∈ q) ∨ (basic V ∈ q))
    rw [basic_sup]
    exact propext Ultrafilter.union_mem_iff

def principalPoint (x : X) : Spectrum B where
  toFun U := x ∈ (U : Set X)
  map_top' := rfl
  map_bot' := rfl
  map_inf' _ _ := rfl
  map_sup' _ _ := rfl

lemma basic_finset_sup {ι : Type*} (t : Finset ι) (f : ι → B) (p : Spectrum B) :
    p (t.sup f) ↔ ∃ i ∈ t, p (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp [Finset.sup_insert, sup_Prop_eq, ih, or_and_right, exists_or]

variable [TopologicalSpace X]

lemma basis : IsTopologicalBasis (range (fun U : DefOpen B => basic U.val)) := by
  apply isTopologicalBasis_of_subbasis_of_finiteInter rfl
  constructor
  · exact ⟨⟨⊤, isOpen_univ⟩, basic_top⟩
  · rintro _ ⟨U, rfl⟩ _ ⟨V, rfl⟩
    exact ⟨⟨U.val ⊓ V.val, U.property.inter V.property⟩, basic_inf _ _⟩

lemma compact_basic (U : B) : IsCompact (basic U) := by
  apply isCompact_iff_ultrafilter_le_nhds'.mpr
  intro q hU
  refine ⟨limitPoint q, hU, ?_⟩
  intro s hs
  obtain ⟨_, ⟨V, rfl⟩, hV, hVs⟩ := basis.mem_nhds_iff.mp hs
  exact Filter.mem_of_superset (show basic V.val ∈ q from hV) hVs

instance tilde_full (B : BooleanSubalgebra (Set X)) : (tilde B).Full where
  map_surjective {U V} f := by
    have h : U ≤ V := by
      intro x hx
      exact f.le (show principalPoint (B := B) x ∈ (tilde B).obj U from hx)
    exact ⟨homOfLE h, Subsingleton.elim _ _⟩

lemma tilde_dense (B : BooleanSubalgebra (Set X)) :
    (tilde B).IsCoverDense (spectralSite B) := by
  apply (TopCat.Opens.coverDense_iff_isBasis
    (X := TopCat.of (Spectrum B)) (tilde B)).mpr
  apply Opens.isBasis_iff_nbhd.mpr
  intro U p hp
  obtain ⟨_, ⟨V, rfl⟩, hV, hVU⟩ := basis.exists_subset_of_mem_open hp U.isOpen
  exact ⟨(tilde B).obj V, ⟨V, rfl⟩, hV, hVU⟩

lemma covering_iff (U : DefOpen B) (S : Sieve U) :
    S ∈ basisSite B U ↔ FiniteCover U S := by
  classical
  have := tilde_dense B
  let I := Σ V : DefOpen B, {f : V ⟶ U // S f}
  let A : I → B := fun i => i.1.val
  change S ∈ (tilde B).inducedTopology (spectralSite B) U ↔ _
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense, spectralSite, Opens.mem_grothendieckTopology]
  constructor
  · intro hS
    have hcover : basic U.val ⊆ ⋃ i : I, basic (A i) := by
      intro p hp
      obtain ⟨W, f, ⟨V, g, k, hg, _⟩, hpW⟩ := hS p hp
      exact mem_iUnion.mpr ⟨⟨V, g, hg⟩, k.le hpW⟩
    obtain ⟨t, ht⟩ := (compact_basic U.val).elim_finite_subcover
      (fun i => basic (A i)) (fun i => ((tilde B).obj i.1).isOpen) hcover
    refine ⟨t, ?_⟩
    intro x hx
    have hp : principalPoint (B := B) x ∈ basic U.val := hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hp)
    obtain ⟨hti, hpi⟩ := mem_iUnion.mp hi
    exact ⟨i, hti, hpi⟩
  · rintro ⟨t, ht⟩ p hp
    have hle : U.val ≤ t.sup A := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := ht x hx
      have hi' : A i ≤ t.sup A := Finset.le_sup hi
      exact hi' hxi
    have hmap : p U.val → p (t.sup A) := OrderHomClass.mono p hle
    obtain ⟨i, _, hpi⟩ := (basic_finset_sup t A p).mp (hmap hp)
    exact ⟨(tilde B).obj i.1, (tilde B).map i.2.val,
      ⟨i.1, i.2.val, 𝟙 _, i.2.property, (Category.id_comp _).symm⟩, hpi⟩

end OMA.P_mo_270673

theorem OMA.solution : type_of% @OMA.S_mo_270673.main := by
  intro L N _ _ _ _ _ _ _ _ _ m X _
  dsimp only
  let B := definableSubsets L X
  have := OMA.P_mo_270673.tilde_dense B
  refine ⟨OMA.P_mo_270673.covering_iff, ?_⟩
  exact ⟨(tilde B).sheafInducedTopologyEquivOfIsCoverDense (spectralSite B) AddCommGrpCat, rfl⟩
