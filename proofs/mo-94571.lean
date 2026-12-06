import OMAStatements.S_mo_94571

open OMA.S_mo_94571
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.MonoidalCategory CategoryTheory.Preadditive

namespace OMA.P_mo_94571

universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

lemma iso_sq {A B D G : C} (f : A ⟶ B) (g : D ⟶ G)
    (i : A ≅ D) (j : B ≅ G) (h : f ≫ j.hom = i.hom ≫ g)
    [IsIso f] : IsIso g := by
  have : IsIso (i.hom ≫ g) := by rw [← h]; infer_instance
  exact IsIso.of_isIso_comp_left i.hom g

lemma nested (E F : C) {A B : C} (f : A ⟶ B)
    (h : EquivalenceFor (E ⊗ F) f) : IsIso (E ◁ F ◁ f) := by
  letI : IsIso ((E ⊗ F) ◁ f) := h
  exact iso_sq _ _ (α_ E F A) (α_ E F B) (associator_naturality_right E F f)

lemma combined (E F : C) {A B : C} (f : A ⟶ B)
    (h : EquivalenceFor F f) : EquivalenceFor (E ⊗ F) f := by
  letI : IsIso (F ◁ f) := h
  change IsIso ((E ⊗ F) ◁ f)
  exact iso_sq (E ◁ F ◁ f) _ (α_ E F A).symm (α_ E F B).symm
    (associator_inv_naturality_right E F f)

lemma swapped (E F : C) {A B : C} (f : A ⟶ B)
    (h : EquivalenceFor (E ⊗ F) f) : EquivalenceFor (F ⊗ E) f := by
  letI : IsIso ((E ⊗ F) ◁ f) := h
  change IsIso ((F ⊗ E) ◁ f)
  exact iso_sq _ _ (whiskerRightIso (β_ E F) A) (whiskerRightIso (β_ E F) B)
    (whisker_exchange (β_ E F).hom f)

lemma local_iso (E : C) {A B : C} (e : A ≅ B) (h : LocalFor E A) :
    LocalFor E B := by
  intro X Y f hf
  obtain ⟨hi, hs⟩ := h f hf
  constructor
  · intro a b hab
    apply (cancel_mono e.inv).1
    apply hi
    change f ≫ (a ≫ e.inv) = f ≫ (b ≫ e.inv)
    change f ≫ a = f ≫ b at hab
    rw [← Category.assoc, ← Category.assoc, hab]
  · intro a
    obtain ⟨b, hb⟩ := hs (a ≫ e.inv)
    change f ≫ b = a ≫ e.inv at hb
    refine ⟨b ≫ e.hom, ?_⟩
    change f ≫ (b ≫ e.hom) = a
    rw [← Category.assoc, hb, Category.assoc, e.inv_hom_id, Category.comp_id]

lemma local_equiv_iso (E : C) {A B : C} (f : A ⟶ B)
    (ha : LocalFor E A) (hb : LocalFor E B) (hf : EquivalenceFor E f) :
    IsIso f := by
  obtain ⟨r, hr⟩ := (ha f hf).2 (𝟙 A)
  change f ≫ r = 𝟙 A at hr
  have h : r ≫ f = 𝟙 B := (hb f hf).1 (by
    change f ≫ (r ≫ f) = f ≫ 𝟙 B
    rw [← Category.assoc, hr, Category.id_comp, Category.comp_id])
  exact ⟨⟨r, hr, h⟩⟩

lemma tensor_local (E D : C) (hs : Smashing E) {X : C}
    (hx : LocalFor E X) : LocalFor E (D ⊗ X) := by
  obtain ⟨R, η, hη⟩ := hs
  letI := local_equiv_iso E (η.app X) hx (hη X).2 (hη X).1
  exact local_iso E
    ((α_ R D X).symm ≪≫ whiskerRightIso (β_ R D) X ≪≫
      α_ D R X ≪≫ whiskerLeftIso D (asIso (η.app X)).symm) (hη (D ⊗ X)).2

lemma cross (E F : C) (hs : Smashing F) {A B : C} (f : A ⟶ B)
    (ha : LocalFor F A) (hb : LocalFor (E ⊗ F) B)
    (hf : EquivalenceFor (E ⊗ F) f) : IsIso (E ◁ f) := by
  have hb' : LocalFor F B := by
    intro X Y g hg
    exact hb g (combined E F g hg)
  exact local_equiv_iso F _ (tensor_local F E hs ha) (tensor_local F E hs hb')
    (nested F E f (swapped E F f hf))

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

lemma iso_proj (T : Triangle C) (hT : T ∈ distTriang C) {U V : C}
    (a : T.obj₂ ⟶ U) (b : U ⟶ T.obj₂) (c : T.obj₂ ⟶ V) (d : V ⟶ T.obj₂)
    (ha : b ≫ a = 𝟙 U) (hd : d ≫ a = 0)
    (ht : a ≫ b + c ≫ d = 𝟙 T.obj₂) (hi : IsIso (d ≫ T.mor₂)) :
    IsIso (T.mor₁ ≫ a) := by
  letI := hi
  let s := inv (d ≫ T.mor₂) ≫ d
  have hs : s ≫ T.mor₂ = 𝟙 _ := by simp [s, Category.assoc]
  have hsa : s ≫ a = 0 := by simp [s, Category.assoc, hd]
  have hz : T.mor₃ = 0 := by
    rw [← Category.id_comp T.mor₃, ← hs, Category.assoc,
      comp_distTriang_mor_zero₂₃ T hT, comp_zero]
  letI := T.mono₁ hT hz
  obtain ⟨r, hr⟩ := T.coyoneda_exact₂ hT (b - b ≫ T.mor₂ ≫ s) (by
    simp [sub_comp, Category.assoc, hs])
  have hright : r ≫ (T.mor₁ ≫ a) = 𝟙 U := by
    rw [← Category.assoc, ← hr]
    simp [sub_comp, Category.assoc, ha, hsa]
  have joint {Z : C} (x y : Z ⟶ T.obj₂) (h₁ : x ≫ a = y ≫ a)
      (h₂ : x ≫ T.mor₂ = y ≫ T.mor₂) : x = y := by
    have eq : x ≫ c = y ≫ c := by
      apply (cancel_mono (d ≫ T.mor₂)).1
      have aux (z : Z ⟶ T.obj₂) :
          (z ≫ a) ≫ (b ≫ T.mor₂) + (z ≫ c) ≫ (d ≫ T.mor₂) = z ≫ T.mor₂ := by
        calc
          _ = z ≫ ((a ≫ b + c ≫ d) ≫ T.mor₂) := by
            simp only [add_comp, comp_add, Category.assoc]
          _ = _ := by rw [ht, Category.id_comp]
      have hh := (aux x).trans (h₂.trans (aux y).symm)
      rw [h₁] at hh
      exact add_left_cancel hh
    calc
      x = x ≫ (a ≫ b + c ≫ d) := by rw [ht, Category.comp_id]
      _ = y ≫ (a ≫ b + c ≫ d) := by simp only [comp_add, ← Category.assoc, h₁, eq]
      _ = y := by rw [ht, Category.comp_id]
  refine ⟨⟨r, ?_, hright⟩⟩
  apply (cancel_mono T.mor₁).1
  apply joint
  · simp [Category.assoc, hright]
  · simp [Category.assoc, comp_distTriang_mor_zero₁₂ T hT]

lemma projections (F : C ⥤ C) [F.CommShift ℤ] [F.IsTriangulated]
    {P X Z Y : C} (p : P ⟶ X) (q : P ⟶ Z) (f : X ⟶ Y) (g : Z ⟶ Y)
    (δ : Y ⟶ P⟦(1 : ℤ)⟧)
    (h : Triangle.mk (biprod.lift p q) (biprod.desc f (-g)) δ ∈ distTriang C) :
    (IsIso (F.map g) → IsIso (F.map p)) ∧ (IsIso (F.map f) → IsIso (F.map q)) := by
  let T := Triangle.mk (F.map (biprod.lift p q)) (F.map (biprod.desc f (-g)))
    (F.map δ ≫ (F.commShiftIso (1 : ℤ)).hom.app P)
  have hT : T ∈ distTriang C := F.map_distinguished _ h
  let a := F.map (biprod.fst : X ⊞ Z ⟶ X)
  let b := F.map (biprod.inl : X ⟶ X ⊞ Z)
  let c := F.map (biprod.snd : X ⊞ Z ⟶ Z)
  let d := F.map (biprod.inr : Z ⟶ X ⊞ Z)
  have ht : a ≫ b + c ≫ d = 𝟙 (F.obj (X ⊞ Z)) := by
    dsimp [a,b,c,d]
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  have hab : b ≫ a = 𝟙 (F.obj X) := by dsimp [a,b]; simp [← F.map_comp]
  have had : d ≫ a = 0 := by dsimp [a,d]; simp [← F.map_comp]
  have hcd : d ≫ c = 𝟙 (F.obj Z) := by dsimp [c,d]; simp [← F.map_comp]
  have hcb : b ≫ c = 0 := by dsimp [c,b]; simp [← F.map_comp]
  have hp : T.mor₁ ≫ a = F.map p := by
    change F.map (biprod.lift p q) ≫ F.map biprod.fst = _
    rw [← F.map_comp, biprod.lift_fst]
  have hq : T.mor₁ ≫ c = F.map q := by
    change F.map (biprod.lift p q) ≫ F.map biprod.snd = _
    rw [← F.map_comp, biprod.lift_snd]
  have hf' : b ≫ T.mor₂ = F.map f := by
    change F.map biprod.inl ≫ F.map (biprod.desc f (-g)) = _
    rw [← F.map_comp, biprod.inl_desc]
  have hg' : d ≫ T.mor₂ = -(F.map g) := by
    change F.map biprod.inr ≫ F.map (biprod.desc f (-g)) = _
    rw [← F.map_comp, biprod.inr_desc, F.map_neg]
  constructor
  · intro hg
    letI : IsIso (F.map g) := hg
    have hi0 : IsIso (-(F.map g)) := ⟨⟨-inv (F.map g), by simp, by simp⟩⟩
    have hi : IsIso (d ≫ T.mor₂) := by
      change IsIso (F.map biprod.inr ≫ F.map (biprod.desc f (-g)))
      rw [← F.map_comp, biprod.inr_desc, F.map_neg]
      exact hi0
    rw [← hp]
    exact iso_proj T hT a b c d hab had ht hi
  · intro hf
    have hi : IsIso (b ≫ T.mor₂) := by rw [hf']; exact hf
    rw [← hq]
    exact iso_proj T hT c d a b hcd hcb (by rw [add_comm]; exact ht) hi

end OMA.P_mo_94571

open OMA.P_mo_94571

theorem OMA.solution : type_of% @OMA.S_mo_94571.main := by
  intro C _ _ _ _ _ _ _ _ E₁ E₂ X₁ X₂ Y P _ _ _ _ f g p₁ p₂ h₁ h₂ hX₁ hX₂ hY hf hg hP
  obtain ⟨δ, hδ⟩ := hP
  have hy' : LocalFor (E₂ ⊗ E₁) Y := by
    intro A B k hk
    exact hY k (swapped E₂ E₁ k hk)
  exact ⟨(projections (tensorLeft E₁) p₁ p₂ f g δ hδ).1
      (cross E₁ E₂ h₂ g hX₂ hY hg),
    (projections (tensorLeft E₂) p₁ p₂ f g δ hδ).2
      (cross E₂ E₁ h₁ f hX₁ hy' (swapped E₁ E₂ f hf))⟩
