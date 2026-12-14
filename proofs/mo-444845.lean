import OMAStatements.S_mo_444845

open CategoryTheory OMA.S_mo_444845

theorem OMA.solution : type_of% @OMA.S_mo_444845.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C D _ _ ι T T₁ T₂ u₁ u₂ h₁ h₂
    obtain ⟨f, hf⟩ := (h₁ T₂).2 u₂
    obtain ⟨g, hg⟩ := (h₂ T₁).2 u₁
    change u₁ ≫ ι.map f = u₂ at hf
    change u₂ ≫ ι.map g = u₁ at hg
    refine ⟨⟨f, g, ?_, ?_⟩, hf, hg⟩
    · apply (h₁ T₁).1
      change u₁ ≫ ι.map (f ≫ g) = u₁ ≫ ι.map (𝟙 T₁)
      rw [Functor.map_comp, ← Category.assoc, hf, hg, Functor.map_id, Category.comp_id]
    · apply (h₂ T₂).1
      change u₂ ≫ ι.map (g ≫ f) = u₂ ≫ ι.map (𝟙 T₂)
      rw [Functor.map_comp, ← Category.assoc, hg, hf, Functor.map_id, Category.comp_id]
  · intro C D _ _ ι _ _ X A
    simpa only [Category.id_comp] using
      (show Function.Bijective (fun f : X ⟶ A => ι.map f) from
        ⟨ι.map_injective, ι.map_surjective⟩)
  · intro C D _ _ L ι adj T A
    exact (adj.homEquiv T A).bijective
  · intro C D _ _ ι T₁ T₂ P_C j₁ j₂ hPC T₁' T₂' P_D k₁ k₂ hPD u₁ u₂ h₁ h₂
    obtain ⟨u, ⟨hu₁, hu₂⟩⟩ := (hPC (u₁ ≫ ι.map k₁) (u₂ ≫ ι.map k₂)).exists
    refine ⟨u, hu₁, hu₂, ?_⟩
    intro A
    have comp₁ (f : P_D ⟶ A) : j₁ ≫ (u ≫ ι.map f) = u₁ ≫ ι.map (k₁ ≫ f) := by
      rw [← Category.assoc, hu₁, Category.assoc, Functor.map_comp]
    have comp₂ (f : P_D ⟶ A) : j₂ ≫ (u ≫ ι.map f) = u₂ ≫ ι.map (k₂ ≫ f) := by
      rw [← Category.assoc, hu₂, Category.assoc, Functor.map_comp]
    constructor
    · intro f g hfg
      change u ≫ ι.map f = u ≫ ι.map g at hfg
      apply (hPD (k₁ ≫ g) (k₂ ≫ g)).unique _ ⟨rfl, rfl⟩
      constructor
      · apply (h₁ A).1
        change u₁ ≫ ι.map (k₁ ≫ f) = u₁ ≫ ι.map (k₁ ≫ g)
        rw [← comp₁, ← comp₁, hfg]
      · apply (h₂ A).1
        change u₂ ≫ ι.map (k₂ ≫ f) = u₂ ≫ ι.map (k₂ ≫ g)
        rw [← comp₂, ← comp₂, hfg]
    · intro g
      obtain ⟨f₁, hf₁⟩ := (h₁ A).2 (j₁ ≫ g)
      obtain ⟨f₂, hf₂⟩ := (h₂ A).2 (j₂ ≫ g)
      obtain ⟨f, ⟨hk₁, hk₂⟩⟩ := (hPD f₁ f₂).exists
      refine ⟨f, (hPC (j₁ ≫ g) (j₂ ≫ g)).unique ?_ ⟨rfl, rfl⟩⟩
      exact ⟨(comp₁ f).trans ((congrArg (fun a => u₁ ≫ ι.map a) hk₁).trans hf₁),
        (comp₂ f).trans ((congrArg (fun a => u₂ ≫ ι.map a) hk₂).trans hf₂)⟩
  · intro C D _ _ ι T T' u
    constructor
    · intro h A
      constructor
      · intro f g hfg
        apply Quiver.Hom.unop_inj
        apply (h A.unop).1
        exact congrArg Quiver.Hom.unop hfg
      · intro g
        obtain ⟨f, hf⟩ := (h A.unop).2 g.unop
        exact ⟨f.op, Quiver.Hom.unop_inj hf⟩
    · intro h A
      constructor
      · intro f g hfg
        apply Quiver.Hom.op_inj
        apply (h (Opposite.op A)).1
        exact congrArg Quiver.Hom.op hfg
      · intro g
        obtain ⟨f, hf⟩ := (h (Opposite.op A)).2 g.op
        exact ⟨f.unop, Quiver.Hom.op_inj hf⟩
  · intro C D _ _ ι T A zC twoC zD twoD hz htwo htf α hne ht ⟨T', u, hu⟩
    obtain ⟨f, hf⟩ := (hu A).2 α
    change u ≫ ι.map f = α at hf
    have hzero : twoD T' f = zD T' := by
      apply (hu A).1
      change u ≫ ι.map (twoD T' f) = u ≫ ι.map (zD T')
      rw [htwo, hf, ht, hz]
    exact hne (hf.symm.trans ((congrArg (fun a => u ≫ ι.map a) (htf T' f hzero)).trans (hz T' u)))
