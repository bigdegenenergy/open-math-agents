import OMAStatements.S_mo_492224

open OMA.S_mo_492224
open CategoryTheory CategoryTheory.Limits Set Filter Topology

namespace OMA.P_mo_492224

abbrev X := ℕ → Bool

abbrev J := {s : Set X // IsCompact s ∧ s.Countable}

def single (x : X) : J :=
  ⟨{x}, isCompact_singleton, countable_singleton x⟩

instance : IsFiltered J where
  nonempty := ⟨single (fun _ => false)⟩
  cocone_objs a b := by
    let c : J := ⟨a.val ∪ b.val, a.property.1.union b.property.1,
      a.property.2.union b.property.2⟩
    exact ⟨c, homOfLE (show a.val ⊆ c.val from subset_union_left),
      homOfLE (show b.val ⊆ c.val from subset_union_right), trivial⟩
  cocone_maps a b f g := ⟨b, 𝟙 b, Subsingleton.elim _ _⟩

def obj (j : J) : Profinite.{0} :=
  letI : CompactSpace j.val := isCompact_iff_compactSpace.mp j.property.1
  Profinite.of j.val

def F : J ⥤ Profinite.{0} where
  obj := obj
  map {a b} h := ConcreteCategory.ofHom
    (⟨Set.inclusion (show a.val ⊆ b.val from leOfHom h),
        continuous_inclusion _⟩ : C(a.val, b.val))
  map_id j := rfl
  map_comp f g := rfl

abbrev D := F ⋙ Profinite.toTopCat

def c : Cocone D where
  pt := TopCat.of X
  ι :=
    { app := fun j => TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      naturality := by
        intro a b h
        apply TopCat.ext
        intro x
        rfl }

noncomputable def p (x : X) : ↥(colimit D : TopCat) :=
  colimit.ι D (single x) (⟨x, mem_singleton x⟩ : (single x).val)

lemma p_eq (j : J) (x : j.val) : p x.val = colimit.ι D j x := by
  let h : single x.val ⟶ j := homOfLE (show {x.val} ⊆ j.val from
    singleton_subset_iff.mpr x.property)
  have hh := colimit.w D h
  have hh' := congrArg (fun (k : D.obj (single x.val) ⟶ colimit D) =>
    k (⟨x.val, mem_singleton x.val⟩ : (single x.val).val)) hh
  exact hh'.symm

lemma hp : Continuous p := by
  apply SeqContinuous.continuous
  intro u x hu
  let j : J := ⟨insert x (Set.range u), hu.isCompact_insert_range,
    countable_insert.mpr (countable_range u)⟩
  let v : ℕ → j.val := fun n => ⟨u n, mem_insert_of_mem _ (mem_range_self n)⟩
  let y : j.val := ⟨x, mem_insert _ _⟩
  have hv : Tendsto v atTop (𝓝 y) := tendsto_subtype_rng.mpr hu
  have h := (colimit.ι D j).hom.continuous.tendsto y |>.comp hv
  have he : p ∘ u = fun n => colimit.ι D j (v n) := by
    funext n
    exact p_eq j (v n)
  rw [he, p_eq j y]
  exact h

lemma notCountable : ¬ (Set.univ : Set X).Countable := by
  rw [Set.not_countable_univ_iff, uncountable_iff_forall_not_surjective]
  intro f hf
  obtain ⟨n, hn⟩ := hf (fun i => !(f i i))
  have h := congrFun hn n
  change f n n = !(f n n) at h
  cases hnn : f n n <;> simp [hnn] at h

end OMA.P_mo_492224

open OMA.P_mo_492224

theorem OMA.solution : type_of% @OMA.S_mo_492224.main := by
  refine ⟨J, inferInstance, inferInstance, F, Profinite.of X,
    TopCat.ofHom ⟨p, hp⟩, ?_⟩
  rintro ⟨j, g, hg⟩
  let q := colimit.desc D c
  have hq (k : J) (y : k.val) : q (colimit.ι D k y) = y.val := by
    exact congrArg (fun (f : D.obj k ⟶ TopCat.of X) => f y) (colimit.ι_desc c k)
  apply notCountable
  have hj : j.val = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hh := congrArg (fun (f : TopCat.of X ⟶ colimit D) => f x) hg
    change colimit.ι D j (g x) = p x at hh
    have hxx : q (p x) = x := hq (single x) ⟨x, mem_singleton x⟩
    have he : (g x : j.val).val = x := (hq j (g x)).symm.trans
      ((congrArg (fun z => q z) hh).trans hxx)
    rw [← he]
    exact (g x : j.val).property
  rw [← hj]
  exact j.property.2
