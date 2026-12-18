import OMAStatements.S_mo_128740

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat
open OMA.S_mo_128740

namespace OMA.P_mo_128740

universe u

variable {X : TopCat.{u}} (P : Presheaf AddCommGrpCat.{u} X)
  {ι : Type u} (U : ι → Opens X)

lemma compatible_iff (family : ∀ i, P.obj (op (U i))) :
    P.IsCompatible U family ↔ (augmentedCech P U).g family = 0 := by
  constructor
  · intro h
    funext i j
    exact sub_eq_zero.mpr (h i j)
  · intro h i j
    exact sub_eq_zero.mp (congrFun (congrFun h i) j)

lemma gluing_iff (family : ∀ i, P.obj (op (U i))) (s : P.obj (op (iSup U))) :
    P.IsGluing U family s ↔ (augmentedCech P U).f s = family := by
  exact Iff.intro (fun h => funext h) (fun h i => congrFun h i)

end OMA.P_mo_128740

open OMA.P_mo_128740

theorem OMA.solution : type_of% @OMA.S_mo_128740.main := by
  intro X P
  simp_rw [Presheaf.isSheaf_iff_isSheafUniqueGluing, ← Preadditive.mono_iff_isZero_kernel,
    AddCommGrpCat.mono_iff_injective, ← ShortComplex.exact_iff_isZero_homology,
    ShortComplex.ab_exact_iff]
  constructor
  · intro h ι U
    let S := augmentedCech P U
    constructor
    · intro a b hab
      have hz : S.g (S.f b) = 0 := ConcreteCategory.congr_hom S.zero b
      obtain ⟨s, _, hs⟩ := h U (S.f b) ((compatible_iff P U _).mpr hz)
      exact (hs a ((gluing_iff P U _ a).mpr hab)).trans
        (hs b ((gluing_iff P U _ b).mpr rfl)).symm
    · intro family hf
      obtain ⟨s, hs, _⟩ := h U family ((compatible_iff P U family).mpr hf)
      exact ⟨s, (gluing_iff P U family s).mp hs⟩
  · intro h ι U family hf
    obtain ⟨hinj, hglue⟩ := h ι U
    obtain ⟨s, hs⟩ := hglue family ((compatible_iff P U family).mp hf)
    refine ⟨s, (gluing_iff P U family s).mpr hs, ?_⟩
    intro t ht
    exact hinj (((gluing_iff P U family t).mp ht).trans hs.symm)
