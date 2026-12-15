import OMAStatements.S_mo_283567
import Mathlib.Topology.ContinuousOn

open Set OMA.S_mo_283567

namespace OMA.P_mo_283567

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] {S : Set X}

noncomputable def glue (p : A → X) (F : (p ⁻¹' S : Set A) → X) (x : A) : X :=
  by
    classical
    exact if h : p x ∈ S then F ⟨x, h⟩ else p x

lemma glue_mem (p : A → X) (F : (p ⁻¹' S : Set A) → X) (x : A) (h : p x ∈ S) :
    glue p F x = F ⟨x, h⟩ := by
  simp [glue, h]

lemma glue_notMem (p : A → X) (F : (p ⁻¹' S : Set A) → X) (x : A) (h : p x ∉ S) :
    glue p F x = p x := by
  simp [glue, h]

lemma continuous_glue {p : A → X} (hp : Continuous p) (hS : IsClosed S)
    {F : (p ⁻¹' S : Set A) → X} (hF : Continuous F)
    (hfix : ∀ x : (p ⁻¹' S : Set A), p x.1 ∈ frontier S → F x = p x.1) :
    Continuous (glue p F) := by
  have hleft : ContinuousOn (glue p F) (p ⁻¹' S) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : (p ⁻¹' S).domRestrict (glue p F) = F :=
      funext fun x => glue_mem p F x.1 x.2
    rwa [heq]
  have hright : ContinuousOn (glue p F) (p ⁻¹' closure Sᶜ) := by
    refine hp.continuousOn.congr fun x hx => ?_
    by_cases h : p x ∈ S
    · rw [glue_mem p F x h]
      apply hfix
      rw [frontier_eq_closure_inter_closure]
      exact ⟨subset_closure h, hx⟩
    · exact glue_notMem p F x h
  have hcover : (p ⁻¹' S) ∪ (p ⁻¹' closure Sᶜ) = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : p x ∈ S
    · exact Or.inl h
    · exact Or.inr (subset_closure h)
  have hc := hleft.union_of_isClosed hright (hS.preimage hp) (isClosed_closure.preimage hp)
  rwa [hcover, continuousOn_univ] at hc

noncomputable def liftMap (f : S → S) : X → X :=
  glue id fun x : S => (f x).1

lemma liftMap_mem (f : S → S) (x : X) (h : x ∈ S) :
    liftMap f x = (f ⟨x, h⟩).1 :=
  glue_mem id (fun y : S => (f y).1) x h

lemma liftMap_notMem (f : S → S) (x : X) (h : x ∉ S) : liftMap f x = x :=
  glue_notMem id (fun y : S => (f y).1) x h

lemma continuous_liftMap (hS : IsClosed S) {f : S → S} (hf : Continuous f)
    (hfix : ∀ x : S, x.1 ∈ frontier S → f x = x) : Continuous (liftMap f) :=
  continuous_glue continuous_id hS (continuous_subtype_val.comp hf)
    (fun x hx => congrArg Subtype.val (hfix x hx))

noncomputable def extendHomeo (hS : IsClosed S) (f : HomeoRelBoundary S) : X ≃ₜ X where
  toFun := liftMap f.1
  invFun := liftMap f.1.symm
  left_inv x := by
    by_cases hx : x ∈ S
    · rw [liftMap_mem f.1 x hx, liftMap_mem f.1.symm _ (f.1 ⟨x, hx⟩).2]
      exact congrArg Subtype.val (f.1.symm_apply_apply ⟨x, hx⟩)
    · rw [liftMap_notMem f.1 x hx, liftMap_notMem f.1.symm x hx]
  right_inv x := by
    by_cases hx : x ∈ S
    · rw [liftMap_mem f.1.symm x hx, liftMap_mem f.1 _ (f.1.symm ⟨x, hx⟩).2]
      exact congrArg Subtype.val (f.1.apply_symm_apply ⟨x, hx⟩)
    · rw [liftMap_notMem f.1.symm x hx, liftMap_notMem f.1 x hx]
  continuous_toFun := continuous_liftMap hS f.1.continuous f.2
  continuous_invFun := continuous_liftMap hS f.1.symm.continuous
    (fun x hx => f.1.symm_apply_eq.mpr (f.2 x hx).symm)

end OMA.P_mo_283567

open OMA.P_mo_283567

theorem OMA.solution : type_of% @OMA.S_mo_283567.main := by
  intro X _ S hS
  have hin (f : HomeoRelBoundary S) (x : X) (hx : x ∈ S) :
      extendHomeo hS f x = (f.1 ⟨x, hx⟩).1 :=
    liftMap_mem f.1 x hx
  have hout (f : HomeoRelBoundary S) (x : X) (hx : x ∉ S) :
      extendHomeo hS f x = x :=
    liftMap_notMem f.1 x hx
  refine ⟨extendHomeo hS, hin, hout, ?_, ?_, ?_⟩
  · apply Homeomorph.ext
    intro x
    by_cases hx : x ∈ S
    · exact hin _ x hx
    · exact hout _ x hx
  · intro f g
    apply Homeomorph.ext
    intro x
    rw [Homeomorph.trans_apply]
    by_cases hx : x ∈ S
    · rw [hin _ x hx, hin f x hx, hin g _ (f.1 ⟨x, hx⟩).2]
      rfl
    · rw [hout _ x hx, hout f x hx, hout g x hx]
  · rintro f g ⟨H, hH, h0, h1, hfix⟩
    let p : unitInterval × X → X := Prod.snd
    let F : (p ⁻¹' S : Set (unitInterval × X)) → X :=
      fun x => (H (x.1.1, ⟨x.1.2, x.2⟩)).1
    have hc : Continuous F := by
      apply continuous_subtype_val.comp (hH.comp ?_)
      exact (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun x => x.2)
    refine ⟨glue p F, continuous_glue continuous_snd hS hc ?_, ?_, ?_⟩
    · intro x hx
      exact congrArg Subtype.val (hfix x.1.1 ⟨x.1.2, x.2⟩ hx)
    · intro x
      by_cases hx : x ∈ S
      · rw [glue_mem p F (0, x) hx, hin f x hx]
        exact congrArg Subtype.val (h0 ⟨x, hx⟩)
      · rw [glue_notMem p F (0, x) hx, hout f x hx]
    · intro x
      by_cases hx : x ∈ S
      · rw [glue_mem p F (1, x) hx, hin g x hx]
        exact congrArg Subtype.val (h1 ⟨x, hx⟩)
      · rw [glue_notMem p F (1, x) hx, hout g x hx]
