import OMAStatements.S_mo_477164

open OMA.S_mo_477164

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace OMA.P_mo_477164

theorem part1 {T : Type*} [Category T] [Preadditive T] [HasBinaryBiproducts T]
    {B C : T} (f : B ⟶ C) :
    IsSummandInclusion f ↔
      ∃ (r : C ⟶ B) (D : T) (i : D ⟶ C) (p : C ⟶ D),
        f ≫ r = 𝟙 B ∧ i ≫ p = 𝟙 D ∧ p ≫ i = 𝟙 C - r ≫ f := by
  unfold IsSummandInclusion
  constructor
  · rintro ⟨D, e, he⟩
    obtain rfl : f = biprod.inl ≫ e.inv := by rw [← he]; simp
    refine ⟨e.hom ≫ biprod.fst, D, biprod.inr ≫ e.inv, e.hom ≫ biprod.snd, ?_, ?_, ?_⟩
    · simp
    · simp
    · have h1 : e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv = 𝟙 C := by
        rw [biprod.total]; simp
      simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc] at h1
      simp only [Category.assoc]
      rw [eq_sub_iff_add_eq, add_comm]
      exact h1
  · rintro ⟨r, D, i, p, h1, h2, h3⟩
    have hfp : f ≫ p = 0 := by
      have h : f ≫ p = f ≫ (p ≫ i) ≫ p := by simp [h2]
      rw [h, h3]
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.assoc]
      rw [reassoc_of% h1, sub_self]
    have hir : i ≫ r = 0 := by
      have h : i ≫ r = i ≫ (p ≫ i) ≫ r := by simp [reassoc_of% h2]
      rw [h, h3]
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.assoc]
      rw [h1, Category.comp_id, sub_self]
    refine ⟨D, ⟨biprod.lift r p, biprod.desc f i, ?_, ?_⟩, ?_⟩
    · rw [biprod.lift_desc, h3]; abel
    · ext <;> simp [h1, h2, hfp, hir]
    · ext <;> simp [h1, hfp]

end OMA.P_mo_477164

theorem OMA.solution : type_of% @OMA.S_mo_477164.main := by
  refine ⟨fun {T} _ _ _ {B C} f => OMA.P_mo_477164.part1 f, ?_⟩
  intro T _ _ _ _ _ _ t ht
  have key : t.mor₃ = 0 → IsSummandInclusion t.mor₁ := by
    intro h0
    obtain ⟨e, he, -⟩ := exists_iso_binaryBiproduct_of_distTriang t ht h0
    unfold IsSummandInclusion
    exact ⟨t.obj₃, e, he⟩
  have back : IsSummandInclusion t.mor₁ → t.mor₃ = 0 := by
    unfold IsSummandInclusion
    rintro ⟨D, e, he⟩
    apply (Triangle.mor₃_eq_zero_iff_mono₁ t ht).2
    have h : t.mor₁ = biprod.inl ≫ e.inv := by rw [← he]; simp
    rw [h]
    infer_instance
  refine ⟨⟨back, key⟩, ?_⟩
  intro n r hr hiso
  apply key
  apply (Triangle.mor₃_eq_zero_iff_mono₁ t ht).2
  have hs : IsSplitMono t.mor₁ :=
    IsSplitMono.mk' ⟨r ≫ inv (n • 𝟙 t.obj₁), by rw [← Category.assoc, hr, IsIso.hom_inv_id]⟩
  infer_instance
