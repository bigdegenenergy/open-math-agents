import OMAStatements.S_mo_382387

open OMA.S_mo_382387

namespace OMA.P_mo_382387

open CategoryTheory Limits

universe u v w

/-! ### Part 1: Soundness and connectedness -/

lemma isDFiltered_empty_of_forall_nonempty {ι : Type u} {D : ι → Cat.{u, u}}
    (hD : IsSoundDoctrine D) (hne : ∀ i : ι, Nonempty (↥(D i))) :
    IsDFiltered D (Cat.of (Discrete PEmpty.{u + 1})) := by
  rw [hD]
  intro i F
  obtain ⟨x⟩ := hne i
  exact PEmpty.elim (F.obj (Opposite.op x)).as

lemma isConnected_of_isDFiltered_of_exists_isEmpty {ι : Type u} {D : ι → Cat.{u, u}}
    (hD : IsSoundDoctrine D) (he : ∃ i : ι, IsEmpty (↥(D i)))
    (J : Cat.{u, u}) (hJ : IsDFiltered D J) : IsConnected (↥J) := by
  obtain ⟨i, hi⟩ := he
  let F : (↥(D i))ᵒᵖ ⥤ ↥J :=
    { obj := fun x => hi.elim x.unop
      map := fun {x} _ _ => hi.elim x.unop
      map_id := fun x => hi.elim x.unop
      map_comp := fun {x} _ _ _ _ => hi.elim x.unop }
  have hconn : IsConnected (Cocone F) := (hD J).mp hJ i F
  let e : Cocone F ≌ ↥J :=
    { functor :=
        { obj := fun c => c.pt
          map := fun f => f.hom }
      inverse :=
        { obj := fun j =>
            { pt := j
              ι :=
                { app := fun x => hi.elim x.unop
                  naturality := fun {x} _ _ => hi.elim x.unop } }
          map := fun f =>
            { hom := f
              w := fun x => hi.elim x.unop } }
      unitIso := NatIso.ofComponents (fun c => Cocone.ext (Iso.refl c.pt) (fun x => hi.elim x.unop))
        (fun f => by ext; simp)
      counitIso := NatIso.ofComponents (fun j => Iso.refl j) (fun f => by simp) }
  exact isConnected_of_equivalent e

/-! ### Part 2: Closure of D-presentable objects under (D i)ᵒᵖ-colimits -/

noncomputable def isLimitCoyonedaColimit {C : Type v} [Category.{u} C]
    {I : Type u} [Category.{u} I] (K : Iᵒᵖ ⥤ C) [HasColimit K] (X : C) :
    IsLimit
      ({ pt := (colimit K ⟶ X)
         π :=
           { app := fun d => TypeCat.ofHom (fun (g : colimit K ⟶ X) => colimit.ι K (Opposite.op d) ≫ g)
             naturality := fun d₁ d₂ f => by
               ext g
               change colimit.ι K (Opposite.op d₂) ≫ g =
                 K.map f.op ≫ colimit.ι K (Opposite.op d₁) ≫ g
               rw [← Category.assoc, colimit.w] } } :
        Cone (K.rightOp ⋙ coyoneda.flip.obj X)) where
  lift s := TypeCat.ofHom fun x =>
    colimit.desc K
      { pt := X
        ι :=
          { app := fun d => s.π.app d.unop x
            naturality := fun d₁ d₂ f =>
              (congrArg (fun u => u x) (s.w f.unop)).trans (Category.comp_id _).symm } }
  fac s d := by
    ext x
    exact colimit.ι_desc _ (Opposite.op d)
  uniq s m hm := by
    ext x d
    dsimp only [TypeCat.hom_ofHom, ConcreteCategory.hom]
    rw [colimit.ι_desc]
    exact congrArg (fun u => u x) (hm d.unop)

lemma isDPresentable_colimit {ι : Type u} {D : ι → Cat.{u, u}}
    {C : Type v} [Category.{u} C] [HasColimitsOfSize.{u, u} C]
    (i : ι) (K : (↥(D i))ᵒᵖ ⥤ C) (hK : ∀ d, IsDPresentable D (K.obj d)) :
    IsDPresentable D (colimit K) := by
  intro J hJ
  have : PreservesLimitsOfShape (↥(D i)) (colim : (↥J ⥤ Type u) ⥤ Type u) := hJ i
  have : ∀ d : (↥(D i))ᵒᵖ, PreservesColimitsOfShape (↥J) (coyoneda.obj (Opposite.op (K.obj d))) :=
    fun d => hK d J hJ
  refine ⟨fun {F} => ?_⟩
  let G : C ⥤ Type u := coyoneda.obj (Opposite.op (colimit K))
  let H : ↥(D i) ⥤ (↥J ⥤ Type u) :=
    { obj := fun d => F ⋙ coyoneda.obj (Opposite.op (K.obj (Opposite.op d)))
      map := fun f => Functor.whiskerLeft F (coyoneda.map (K.map f.op).op)
      map_id := fun d => by
        ext j g
        simp
      map_comp := fun f₁ f₂ => by
        ext j g
        simp [Category.assoc] }
  let cone_α : Cone H :=
    { pt := F ⋙ G
      π :=
        { app := fun d => Functor.whiskerLeft F (coyoneda.map (colimit.ι K (Opposite.op d)).op)
          naturality := fun d₁ d₂ f => by
            ext j g
            change colimit.ι K (Opposite.op d₂) ≫ g =
              K.map f.op ≫ colimit.ι K (Opposite.op d₁) ≫ g
            rw [← Category.assoc, colimit.w] } }
  have hcone_α : IsLimit cone_α := by
    apply evaluationJointlyReflectsLimits
    intro j
    exact isLimitCoyonedaColimit K (F.obj j)
  have hcolim_cone : IsLimit (colim.mapCone cone_α) :=
    isLimitOfPreserves colim hcone_α
  let H_pt : ↥(D i) ⥤ Type u := K.rightOp ⋙ coyoneda.flip.obj (colimit F)
  let cone_pt : Cone H_pt :=
    { pt := (colimit K ⟶ colimit F)
      π :=
        { app := fun d => TypeCat.ofHom (fun (g : colimit K ⟶ colimit F) => colimit.ι K (Opposite.op d) ≫ g)
          naturality := fun d₁ d₂ f => by
            ext g
            change colimit.ι K (Opposite.op d₂) ≫ g =
              K.map f.op ≫ colimit.ι K (Opposite.op d₁) ≫ g
            rw [← Category.assoc, colimit.w] } }
  have hcone_pt : IsLimit cone_pt := isLimitCoyonedaColimit K (colimit F)
  let β_app : ∀ d : ↥(D i), colim.obj (H.obj d) ≅ H_pt.obj d := fun d =>
    IsColimit.coconePointUniqueUpToIso
      (colimit.isColimit (H.obj d))
      (isColimitOfPreserves (coyoneda.obj (Opposite.op (K.obj (Opposite.op d)))) (colimit.isColimit F))
  let β : H ⋙ colim ≅ H_pt :=
    NatIso.ofComponents β_app (fun {d₁ d₂} f => by
      apply colimit.hom_ext
      intro j
      ext g
      have h1 := congrArg (fun u => u g) (colimit.ι_desc
        ((coyoneda.obj (Opposite.op (K.obj (Opposite.op d₁)))).mapCocone (colimit.cocone F)) j)
      have h2 := congrArg (fun u => u (K.map f.op ≫ g)) (colimit.ι_desc
        ((coyoneda.obj (Opposite.op (K.obj (Opposite.op d₂)))).mapCocone (colimit.cocone F)) j)
      have h3 := congrArg (fun u => u g) (colimit.ι_map (H.map f) j)
      change (β_app d₂).hom (colim.map (H.map f) (colimit.ι (H.obj d₁) j g)) =
        K.map f.op ≫ (β_app d₁).hom (colimit.ι (H.obj d₁) j g)
      have hβ₁ : (β_app d₁).hom (colimit.ι (H.obj d₁) j g) = g ≫ colimit.ι F j := by
        simpa [β_app, IsColimit.coconePointUniqueUpToIso] using h1
      have hβ₂ : (β_app d₂).hom (colimit.ι (H.obj d₂) j (K.map f.op ≫ g)) =
          (K.map f.op ≫ g) ≫ colimit.ι F j := by
        simpa [β_app, IsColimit.coconePointUniqueUpToIso] using h2
      have hmap : colim.map (H.map f) (colimit.ι (H.obj d₁) j g) =
          colimit.ι (H.obj d₂) j (K.map f.op ≫ g) := by
        simpa [H] using h3
      rw [hmap, hβ₂, hβ₁, Category.assoc])
  let φ : colimit (F ⋙ G) ⟶ G.obj (colimit F) :=
    colimit.desc (F ⋙ G) (G.mapCocone (colimit.cocone F))
  have hφ_iso : IsIso φ := by
    let hlim_pt' : IsLimit ((Cone.postcompose β.hom).obj (colim.mapCone cone_α)) :=
      (IsLimit.postcomposeHomEquiv β (colim.mapCone cone_α)).symm hcolim_cone
    let e := IsLimit.conePointUniqueUpToIso hlim_pt' hcone_pt
    have heq : e.hom = φ := by
      apply hcone_pt.hom_ext
      intro d
      rw [IsLimit.conePointUniqueUpToIso_hom_comp]
      apply colimit.hom_ext
      intro j
      ext g
      have h_lhs1 : colim.map (cone_α.π.app d) (colimit.ι (F ⋙ G) j g) =
          colimit.ι (H.obj d) j (colimit.ι K (Opposite.op d) ≫ g) := by
        have h := congrArg (fun u => u g) (colimit.ι_map (cone_α.π.app d) j)
        simpa [cone_α, H] using h
      have h_lhs2 : (β_app d).hom (colimit.ι (H.obj d) j (colimit.ι K (Opposite.op d) ≫ g)) =
          (colimit.ι K (Opposite.op d) ≫ g) ≫ colimit.ι F j := by
        have h := congrArg (fun u => u (colimit.ι K (Opposite.op d) ≫ g)) (colimit.ι_desc
          ((coyoneda.obj (Opposite.op (K.obj (Opposite.op d)))).mapCocone (colimit.cocone F)) j)
        simpa [β_app, IsColimit.coconePointUniqueUpToIso] using h
      have h_rhs : φ (colimit.ι (F ⋙ G) j g) = g ≫ colimit.ι F j := by
        have h := congrArg (fun u => u g) (colimit.ι_desc (G.mapCocone (colimit.cocone F)) j)
        simpa [φ, G] using h
      change (β_app d).hom (colim.map (cone_α.π.app d) (colimit.ι (F ⋙ G) j g)) =
        colimit.ι K (Opposite.op d) ≫ φ (colimit.ι (F ⋙ G) j g)
      rw [h_lhs1, h_lhs2, h_rhs, Category.assoc]
    rw [← heq]
    infer_instance
  apply preservesColimit_of_preserves_colimit_cocone (colimit.isColimit F)
  refine IsColimit.ofIsoColimit (colimit.isColimit (F ⋙ G)) ?_
  refine Cocone.ext (asIso φ) (fun j => ?_)
  exact colimit.ι_desc (G.mapCocone (colimit.cocone F)) j

/-! ### Part 3: Small closure under (D i)ᵒᵖ-colimits -/

noncomputable def closureStep {ι : Type u} (D : ι → Cat.{u, u})
    {C : Type v} [Category.{u} C] [HasColimitsOfSize.{u, u} C]
    (U : Set C) : Set C :=
  U ∪ { X : C | ∃ (i : ι) (K : (↥(D i))ᵒᵖ ⥤ C), (∀ d, K.obj d ∈ U) ∧ X = colimit K }

lemma small_closureStep {ι : Type u} (D : ι → Cat.{u, u})
    {C : Type v} [Category.{u} C] [HasColimitsOfSize.{u, u} C]
    (U : Set C) [Small.{u} U] : Small.{u} (closureStep D U) := by
  have : ∀ i : ι, Small.{u} { K : (↥(D i))ᵒᵖ ⥤ C // ∀ d, K.obj d ∈ U } := by
    intro i
    let f : { K : (↥(D i))ᵒᵖ ⥤ C // ∀ d, K.obj d ∈ U } →
        Σ (obj : (↥(D i))ᵒᵖ → U), ∀ (x y : (↥(D i))ᵒᵖ), (x ⟶ y) → ((obj x).1 ⟶ (obj y).1) :=
      fun K => ⟨fun d => ⟨K.1.obj d, K.2 d⟩, fun _ _ g => K.1.map g⟩
    have hf : Function.Injective f := by
      rintro ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ h
      dsimp [f] at h
      have h1 : (fun d => (⟨K₁.obj d, hK₁ d⟩ : U)) = (fun d => ⟨K₂.obj d, hK₂ d⟩) :=
        congrArg Sigma.fst h
      have h2 := (Sigma.mk.inj_iff.mp h).2
      have hobj : (fun d => K₁.obj d) = (fun d => K₂.obj d) := by
        funext d
        exact congrArg Subtype.val (congrFun h1 d)
      apply Subtype.ext
      apply Functor.hext
      · intro d
        exact congrFun hobj d
      · intro x y g
        rcases K₁ with ⟨obj₁, map₁, _, _⟩
        rcases K₂ with ⟨obj₂, map₂, _, _⟩
        dsimp at h1 h2
        have hobj' : obj₁ = obj₂ := funext fun d => congrArg Subtype.val (congrFun h1 d)
        subst hobj'
        have h2' := eq_of_heq h2
        exact heq_of_eq (congrFun (congrFun (congrFun h2' x) y) g)
    exact small_of_injective hf
  let g : (Σ i : ι, { K : (↥(D i))ᵒᵖ ⥤ C // ∀ d, K.obj d ∈ U }) → C :=
    fun p => colimit p.2.1
  have hsub : closureStep D U ⊆ U ∪ Set.range g := by
    intro X hX
    rcases hX with hX | ⟨i, K, hK, rfl⟩
    · exact Or.inl hX
    · exact Or.inr ⟨⟨i, ⟨K, hK⟩⟩, rfl⟩
  have : Small.{u} (Set.range g) := small_range g
  exact small_subset hsub

noncomputable def closureStage {ι : Type u} (D : ι → Cat.{u, u})
    {C : Type v} [Category.{u} C] [HasColimitsOfSize.{u, u} C]
    (U₀ : Set C) : Ordinal.{u} → Set C :=
  WellFounded.fix ((IsWellFounded.wf (α := Ordinal.{u}) (r := (· < ·)))) fun α rec =>
    closureStep D (U₀ ∪ ⋃ β : { β : Ordinal.{u} // β < α }, rec β.1 β.2)

lemma closureStage_eq {ι : Type u} (D : ι → Cat.{u, u})
    {C : Type v} [Category.{u} C] [HasColimitsOfSize.{u, u} C]
    (U₀ : Set C) (α : Ordinal.{u}) :
    closureStage D U₀ α =
      closureStep D (U₀ ∪ ⋃ β : { β : Ordinal.{u} // β < α }, closureStage D U₀ β.1) := by
  conv_lhs => rw [closureStage, WellFounded.fix_eq]
  rfl

lemma small_closureStage {ι : Type u} (D : ι → Cat.{u, u})
    {C : Type v} [Category.{u} C] [HasColimitsOfSize.{u, u} C]
    (U₀ : Set C) [Small.{u} U₀] (α : Ordinal.{u}) : Small.{u} (closureStage D U₀ α) := by
  induction α using WellFounded.induction with
  | hwf => exact (IsWellFounded.wf (α := Ordinal.{u}) (r := (· < ·)))
  | h α ih =>
    rw [closureStage_eq]
    have : ∀ β : { β : Ordinal.{u} // β < α }, Small.{u} (closureStage D U₀ β.1) :=
      fun β => ih β.1 β.2
    have : Small.{u} { β : Ordinal.{u} // β < α } := Ordinal.small_Iio α
    have : Small.{u} (⋃ β : { β : Ordinal.{u} // β < α }, closureStage D U₀ β.1) :=
      small_iUnion _
    have : Small.{u} (U₀ ∪ ⋃ β : { β : Ordinal.{u} // β < α }, closureStage D U₀ β.1 : Set C) :=
      small_union U₀ (⋃ β : { β : Ordinal.{u} // β < α }, closureStage D U₀ β.1)
    exact small_closureStep D _

lemma exists_small_closure {ι : Type u} (D : ι → Cat.{u, u})
    {C : Type v} [Category.{u} C] [HasColimitsOfSize.{u, u} C]
    (S₀ : Type u) (G₀ : S₀ → C) (hG₀ : ∀ s₀, IsDPresentable D (G₀ s₀)) :
    ∃ (S : Type u) (G : S → C),
      (∀ s, IsDPresentable D (G s)) ∧
      (∀ s₀, G₀ s₀ ∈ Set.range G) ∧
      (∀ (i : ι) (K : (↥(D i))ᵒᵖ ⥤ C), (∀ d, K.obj d ∈ Set.range G) → colimit K ∈ Set.range G) ∧
      (∀ Q : C → Prop,
        (∀ s₀, Q (G₀ s₀)) →
        (∀ (i : ι) (K : (↥(D i))ᵒᵖ ⥤ C), (∀ d, K.obj d ∈ Set.range G) → (∀ d, Q (K.obj d)) → Q (colimit K)) →
        ∀ s, Q (G s)) := by
  let U₀ : Set C := Set.range G₀
  have : Small.{u} U₀ := small_range G₀
  let c : Cardinal.{u} := max Cardinal.aleph0 (Cardinal.mk (Σ i : ι, ↥(D i)))
  let κ : Cardinal.{u} := Order.succ c
  have hκ_reg : κ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  let P : Set C := ⋃ α : Set.Iio κ.ord, closureStage D U₀ α.1
  have : Small.{u} (Set.Iio κ.ord) := Ordinal.small_Iio κ.ord
  have : ∀ α : Set.Iio κ.ord, Small.{u} (closureStage D U₀ α.1) :=
    fun α => small_closureStage D U₀ α.1
  have : Small.{u} P := small_iUnion _
  let S : Type u := Shrink.{u} P
  let G : S → C := fun s => ((equivShrink P).symm s).1
  have hrange : Set.range G = P := by
    ext X
    constructor
    · rintro ⟨s, rfl⟩
      exact ((equivShrink P).symm s).2
    · intro hX
      exact ⟨equivShrink P ⟨X, hX⟩, by simp [G]⟩
  have hind : ∀ Q : C → Prop,
      (∀ s₀, Q (G₀ s₀)) →
      (∀ (i : ι) (K : (↥(D i))ᵒᵖ ⥤ C), (∀ d, K.obj d ∈ P) → (∀ d, Q (K.obj d)) → Q (colimit K)) →
      ∀ α : Ordinal.{u}, α < κ.ord → ∀ X ∈ closureStage D U₀ α, Q X := by
    intro Q hQ₀ hQcol α
    induction α using WellFounded.induction with
    | hwf => exact (IsWellFounded.wf (α := Ordinal.{u}) (r := (· < ·)))
    | h α ih =>
      intro hα X hX
      rw [closureStage_eq] at hX
      have hU_mem : ∀ Y ∈ U₀ ∪ ⋃ β : { β : Ordinal.{u} // β < α }, closureStage D U₀ β.1, Y ∈ P := by
        intro Y hY
        rcases hY with ⟨s₀, rfl⟩ | hY
        · rw [Set.mem_iUnion]
          refine ⟨⟨α, hα⟩, ?_⟩
          rw [closureStage_eq]
          exact Or.inl (Or.inl ⟨s₀, rfl⟩)
        · rw [Set.mem_iUnion] at hY
          obtain ⟨⟨β, hβ⟩, hY⟩ := hY
          rw [Set.mem_iUnion]
          exact ⟨⟨β, lt_trans hβ hα⟩, hY⟩
      have hU : ∀ Y ∈ U₀ ∪ ⋃ β : { β : Ordinal.{u} // β < α }, closureStage D U₀ β.1, Q Y := by
        intro Y hY
        rcases hY with ⟨s₀, rfl⟩ | hY
        · exact hQ₀ s₀
        · rw [Set.mem_iUnion] at hY
          obtain ⟨⟨β, hβ⟩, hY⟩ := hY
          exact ih β hβ (lt_trans hβ hα) Y hY
      rcases hX with hX | ⟨i, K, hK, rfl⟩
      · exact hU X hX
      · exact hQcol i K (fun d => hU_mem (K.obj d) (hK d)) (fun d => hU (K.obj d) (hK d))
  refine ⟨S, G, ?_, ?_, ?_, ?_⟩
  · intro s
    have hs : G s ∈ P := by rw [← hrange]; exact ⟨s, rfl⟩
    rw [Set.mem_iUnion] at hs
    obtain ⟨α, hα⟩ := hs
    exact hind (IsDPresentable D) hG₀ (fun i K _ hK => isDPresentable_colimit i K hK) α.1 α.2 (G s) hα
  · intro s₀
    rw [hrange]
    have h0 : (0 : Ordinal.{u}) < κ.ord := by
      have hpos : (0 : Cardinal.{u}) < κ :=
        lt_of_lt_of_le (Cardinal.aleph0_pos) (le_trans (le_max_left _ _) (Order.le_succ c))
      exact Cardinal.ord_pos.mpr hpos
    rw [Set.mem_iUnion]
    refine ⟨⟨0, h0⟩, ?_⟩
    rw [closureStage_eq]
    exact Or.inl (Or.inl ⟨s₀, rfl⟩)
  · intro i K hK
    rw [hrange] at hK ⊢
    have hmem : ∀ d : (↥(D i))ᵒᵖ, ∃ α : Ordinal.{u}, α < κ.ord ∧ K.obj d ∈ closureStage D U₀ α := by
      intro d
      have hd := hK d
      rw [Set.mem_iUnion] at hd
      obtain ⟨⟨α, hα⟩, hmem⟩ := hd
      exact ⟨α, hα, hmem⟩
    choose f hf_lt hf_mem using hmem
    have hcard : Cardinal.mk ((↥(D i))ᵒᵖ) < κ := by
      have h1 : Cardinal.mk ((↥(D i))ᵒᵖ) = Cardinal.mk (↥(D i)) :=
        Cardinal.mk_congr Opposite.equivToOpposite.symm
      have h2 : Cardinal.mk (↥(D i)) ≤ Cardinal.mk (Σ j : ι, ↥(D j)) :=
        Cardinal.mk_le_of_injective (f := fun x => ⟨i, x⟩) (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      rw [h1]
      exact lt_of_le_of_lt (le_trans h2 (le_max_right _ _)) (Order.lt_succ c)
    let β : Ordinal.{u} := Ordinal.lsub f
    have hβ_lt : β < κ.ord := Cardinal.lsub_lt_ord_of_isRegular hκ_reg hcard hf_lt
    rw [Set.mem_iUnion]
    refine ⟨⟨β, hβ_lt⟩, ?_⟩
    rw [closureStage_eq]
    refine Or.inr ⟨i, K, fun d => Or.inr ?_, rfl⟩
    rw [Set.mem_iUnion]
    exact ⟨⟨f d, Ordinal.lt_lsub f d⟩, hf_mem d⟩
  · intro Q hQ₀ hQcol s
    have hs : G s ∈ P := by rw [← hrange]; exact ⟨s, rfl⟩
    rw [Set.mem_iUnion] at hs
    obtain ⟨α, hα⟩ := hs
    exact hind Q hQ₀ (fun i K hKmem hKQ => hQcol i K (by simpa [hrange] using hKmem) hKQ) α.1 α.2 (G s) hα

/-! ### Part 4: Comma category GenOver G Y is D-filtered -/

structure GenOver {C : Type v} [Category.{u} C] {S : Type u} (G : S → C) (Y : C) : Type u where
  idx : S
  hom : G idx ⟶ Y

instance {C : Type v} [Category.{u} C] {S : Type u} (G : S → C) (Y : C) :
    Category.{u} (GenOver G Y) where
  Hom a b := { u : G a.idx ⟶ G b.idx // u ≫ b.hom = a.hom }
  id a := ⟨𝟙 (G a.idx), Category.id_comp _⟩
  comp f g := ⟨f.1 ≫ g.1, by rw [Category.assoc, g.2, f.2]⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f g h := Subtype.ext (Category.assoc _ _ _)

def genOverForget {C : Type v} [Category.{u} C] {S : Type u} (G : S → C) (Y : C) :
    GenOver G Y ⥤ C where
  obj a := G a.idx
  map f := f.1

def genOverCocone {C : Type v} [Category.{u} C] {S : Type u} (G : S → C) (Y : C) :
    Cocone (genOverForget G Y) where
  pt := Y
  ι :=
    { app := fun a => a.hom
      naturality := fun _ _ f => by simpa [genOverForget] using f.2 }

lemma isConnected_cocone_genOver {ι : Type u} {D : ι → Cat.{u, u}}
    {C : Type v} [Category.{u} C] [HasColimitsOfSize.{u, u} C]
    {S : Type u} (G : S → C)
    (hclosed : ∀ (i : ι) (K : (↥(D i))ᵒᵖ ⥤ C), (∀ d, K.obj d ∈ Set.range G) → colimit K ∈ Set.range G)
    (Y : C) (i : ι) (F : (↥(D i))ᵒᵖ ⥤ GenOver G Y) : IsConnected (Cocone F) := by
  let K : (↥(D i))ᵒᵖ ⥤ C := F ⋙ genOverForget G Y
  have hK : ∀ d, K.obj d ∈ Set.range G := fun d => ⟨(F.obj d).idx, rfl⟩
  obtain ⟨s, hs⟩ := hclosed i K hK
  let e : colimit K ≅ G s := eqToIso hs.symm
  let cY : Cocone K :=
    { pt := Y
      ι :=
        { app := fun d => (F.obj d).hom
          naturality := fun d₁ d₂ f =>
            (F.map f).2.trans (Category.comp_id (F.obj d₁).hom).symm } }
  let q : G s ⟶ Y := e.inv ≫ colimit.desc K cY
  let a₀ : GenOver G Y := ⟨s, q⟩
  let c₀ : Cocone F :=
    { pt := a₀
      ι :=
        { app := fun d => ⟨colimit.ι K d ≫ e.hom, by
            change (colimit.ι K d ≫ e.hom) ≫ (e.inv ≫ colimit.desc K cY) = (F.obj d).hom
            rw [Category.assoc, Iso.hom_inv_id_assoc, colimit.ι_desc]⟩
          naturality := fun d₁ d₂ f => by
            apply Subtype.ext
            change K.map f ≫ (colimit.ι K d₂ ≫ e.hom) = (colimit.ι K d₁ ≫ e.hom) ≫ 𝟙 (G s)
            rw [Category.comp_id, ← Category.assoc]
            exact congrArg (· ≫ e.hom) (colimit.w K f) } }
  have hinit : IsInitial c₀ :=
    IsInitial.ofUniqueHom
      (fun c =>
        let cC : Cocone K := (genOverForget G Y).mapCocone c
        { hom := ⟨e.inv ≫ colimit.desc K cC, by
            let hpt : cC.pt ⟶ Y := c.pt.hom
            change (e.inv ≫ colimit.desc K cC) ≫ hpt = e.inv ≫ colimit.desc K cY
            rw [Category.assoc]
            congr 1
            apply colimit.hom_ext
            intro d
            rw [colimit.ι_desc_assoc, colimit.ι_desc]
            exact (c.ι.app d).2⟩
          w := fun d => by
            apply Subtype.ext
            change (colimit.ι K d ≫ e.hom) ≫ (e.inv ≫ colimit.desc K cC) = (c.ι.app d).1
            rw [Category.assoc, Iso.hom_inv_id_assoc, colimit.ι_desc]
            rfl })
      (fun c m => by
        apply CoconeMorphism.ext
        apply Subtype.ext
        rw [← Iso.cancel_iso_hom_left e]
        apply colimit.hom_ext
        intro d
        have hm := congrArg Subtype.val (m.w d)
        change colimit.ι K d ≫ e.hom ≫ m.hom.1 =
          colimit.ι K d ≫ e.hom ≫ (e.inv ≫ colimit.desc K ((genOverForget G Y).mapCocone c))
        rw [Iso.hom_inv_id_assoc, colimit.ι_desc]
        exact (Category.assoc _ _ _).symm.trans hm)
  have : HasInitial (Cocone F) := hinit.hasInitial
  exact isConnected_of_hasInitial (Cocone F)

lemma isDFiltered_genOver {ι : Type u} {D : ι → Cat.{u, u}} (hD : IsSoundDoctrine D)
    {C : Type v} [Category.{u} C] [HasColimitsOfSize.{u, u} C]
    {S : Type u} (G : S → C)
    (hclosed : ∀ (i : ι) (K : (↥(D i))ᵒᵖ ⥤ C), (∀ d, K.obj d ∈ Set.range G) → colimit K ∈ Set.range G)
    (Y : C) : IsDFiltered D (Cat.of (GenOver G Y)) := by
  rw [hD]
  intro i F
  exact isConnected_cocone_genOver G hclosed Y i F

/-! ### Part 5: Direction (→) using ULift (Type u) -/

def ULiftType : Type (max (u + 1) w) := ULift.{w, u + 1} (Type u)

def uliftTypeObj (A : Type u) : ULiftType.{u, w} := ULift.up A

def uliftTypeDown (A : ULiftType.{u, w}) : Type u := ULift.down A

instance : Category.{u} ULiftType.{u, w} where
  Hom A B := uliftTypeDown A → uliftTypeDown B
  id _ := id
  comp f g := g ∘ f

def uliftTypeEquiv : ULiftType.{u, w} ≌ Type u where
  functor :=
    { obj := uliftTypeDown
      map := fun f => TypeCat.ofHom f }
  inverse :=
    { obj := uliftTypeObj
      map := fun f => fun x => f x }
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) (fun _ => rfl)
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) (fun _ => rfl)

lemma hasColimits_uliftType : HasColimitsOfSize.{u, u} ULiftType.{u, w} :=
  hasColimits_of_hasColimits_createsColimits uliftTypeEquiv.functor

lemma isDPresentable_uliftPUnit {ι : Type u} (D : ι → Cat.{u, u}) :
    IsDPresentable D (uliftTypeObj PUnit.{u + 1} : ULiftType.{u, w}) := by
  intro J _
  let e : coyoneda.obj (Opposite.op (uliftTypeObj PUnit.{u + 1} : ULiftType.{u, w})) ≅
      uliftTypeEquiv.{u, w}.functor :=
    NatIso.ofComponents
      (fun X =>
        ({ toFun := fun (f : uliftTypeObj PUnit.{u + 1} ⟶ X) => f PUnit.unit
           invFun := fun x _ => x
           left_inv := fun f => by funext ⟨⟩; rfl
           right_inv := fun _ => rfl } :
          (uliftTypeObj PUnit.{u + 1} ⟶ X) ≃ uliftTypeDown X).toIso)
      (fun _ => rfl)
  exact preservesColimitsOfShape_of_natIso e.symm

lemma isLocallyDPresentable_uliftType {ι : Type u} {D : ι → Cat.{u, u}}
    (hD : IsSoundDoctrine D) : IsLocallyDPresentable D ULiftType.{u, w} := by
  have : HasColimitsOfSize.{u, u} ULiftType.{u, w} := hasColimits_uliftType.{u, w}
  refine ⟨inferInstance, ?_⟩
  obtain ⟨S, G, hG_pres, hG_punit, hG_closed, _⟩ :=
    exists_small_closure D PUnit.{u + 1} (fun _ => (uliftTypeObj PUnit.{u + 1} : ULiftType.{u, w}))
      (fun _ => isDPresentable_uliftPUnit D)
  obtain ⟨s₀, hs₀⟩ := hG_punit PUnit.unit
  refine ⟨S, G, hG_pres, fun A => ?_⟩
  let hcol : IsColimit (genOverCocone G A) :=
    { desc := fun c => fun a =>
        (c.ι.app ⟨s₀, fun _ => a⟩ : uliftTypeDown (G s₀) → uliftTypeDown c.pt)
          (cast (congrArg uliftTypeDown hs₀.symm) PUnit.unit)
      fac := fun c a => by
        funext p
        let u : G s₀ ⟶ G a.idx := fun _ => p
        have hu : u ≫ a.hom = (fun _ => a.hom p) := rfl
        let m : (⟨s₀, fun _ => a.hom p⟩ : GenOver G A) ⟶ a := ⟨u, hu⟩
        have hnat := congr_fun (c.w m) (cast (congrArg uliftTypeDown hs₀.symm) PUnit.unit)
        exact hnat.symm
      uniq := fun c m hm => by
        funext a
        have h := congr_fun (hm ⟨s₀, fun _ => a⟩) (cast (congrArg uliftTypeDown hs₀.symm) PUnit.unit)
        exact h }
  exact ⟨Cat.of (GenOver G A),
    { diag := genOverForget G A
      ι := (genOverCocone G A).ι
      isColimit := hcol },
    isDFiltered_genOver hD G hG_closed A,
    fun a => ⟨a.idx, rfl⟩⟩

lemma criterion_mp {ι : Type u} {D : ι → Cat.{u, u}} (hD : IsSoundDoctrine D)
    (hcoslice : ∀ (C : Type (max (u + 1) w)) [Category.{u} C],
      IsLocallyDPresentable D C → ∀ X : C, IsLocallyDPresentable D (Under X)) :
    ∀ J : Cat.{u, u}, IsDFiltered D J → IsConnected (↥J) := by
  by_cases he : ∃ i : ι, IsEmpty (↥(D i))
  · exact isConnected_of_isDFiltered_of_exists_isEmpty hD he
  · exfalso
    have hne : ∀ i : ι, Nonempty (↥(D i)) := by
      intro i
      by_contra h
      exact he ⟨i, not_nonempty_iff.mp h⟩
    have hEmpty : IsDFiltered D (Cat.of (Discrete PEmpty.{u + 1})) :=
      isDFiltered_empty_of_forall_nonempty hD hne
    let X : ULiftType.{u, w} := uliftTypeObj PUnit.{u + 1}
    obtain ⟨_, S_U, G_U, hGU_pres, hGU_col⟩ :=
      hcoslice ULiftType.{u, w} (isLocallyDPresentable_uliftType.{u, w} hD) X
    have hS_empty : IsEmpty S_U := by
      refine ⟨fun s => ?_⟩
      have : PreservesColimitsOfShape (Discrete PEmpty.{u + 1})
          (coyoneda.obj (Opposite.op (G_U s))) := hGU_pres s _ hEmpty
      let F : Discrete PEmpty.{u + 1} ⥤ Under X :=
        { obj := fun x => PEmpty.elim x.as
          map := fun {x} _ _ => PEmpty.elim x.as
          map_id := fun x => PEmpty.elim x.as
          map_comp := fun {x} _ _ _ _ => PEmpty.elim x.as }
      let c_init : Cocone F :=
        { pt := Under.mk (𝟙 X)
          ι :=
            { app := fun x => PEmpty.elim x.as
              naturality := fun {x} _ _ => PEmpty.elim x.as } }
      have hc_init : IsColimit c_init :=
        { desc := fun c => Under.homMk c.pt.hom (Category.id_comp c.pt.hom)
          fac := fun _ x => PEmpty.elim x.as
          uniq := fun c m _ => by
            apply Under.UnderMorphism.ext
            exact (Category.id_comp m.right).symm.trans m.w }
      have hc_pres : IsColimit ((coyoneda.obj (Opposite.op (G_U s))).mapCocone c_init) :=
        isColimitOfPreserves (coyoneda.obj (Opposite.op (G_U s))) hc_init
      let c_empty : Cocone (F ⋙ coyoneda.obj (Opposite.op (G_U s))) :=
        { pt := PEmpty.{u + 1}
          ι :=
            { app := fun x => PEmpty.elim x.as
              naturality := fun {x} _ _ => PEmpty.elim x.as } }
      let toInit : G_U s ⟶ Under.mk (𝟙 X) :=
        Under.homMk (fun _ => PUnit.unit) (by funext ⟨⟩; rfl)
      exact PEmpty.elim (hc_pres.desc c_empty toInit)
    let B : ULiftType.{u, w} := uliftTypeObj (ULift.{u} Bool)
    let Y : Under X := Under.mk (f := (fun _ => ULift.up true : X ⟶ B))
    obtain ⟨J, P, _, hP⟩ := hGU_col Y
    have hJ_empty : IsEmpty (↥J) := by
      refine ⟨fun j => ?_⟩
      obtain ⟨s, _⟩ := hP j
      exact hS_empty.elim s
    let f₁ : Y ⟶ Y := 𝟙 Y
    let f₂ : Y ⟶ Y := Under.homMk (fun _ => ULift.up true) (by funext ⟨⟩; rfl)
    let cY : Cocone P.diag :=
      { pt := Y
        ι :=
          { app := fun j => (hJ_empty.false j).elim
            naturality := fun {j} _ _ => (hJ_empty.false j).elim } }
    have huniq : f₁ = f₂ :=
      (P.isColimit.uniq cY f₁ (fun j => (hJ_empty.false j).elim)).trans
        (P.isColimit.uniq cY f₂ (fun j => (hJ_empty.false j).elim)).symm
    have hval : (f₁.right : ULift.{u} Bool → ULift.{u} Bool) (ULift.up false) =
        (f₂.right : ULift.{u} Bool → ULift.{u} Bool) (ULift.up false) :=
      congrArg (fun (h : Y ⟶ Y) => (h.right : ULift.{u} Bool → ULift.{u} Bool) (ULift.up false)) huniq
    have hbool : false = true := congrArg ULift.down hval
    exact Bool.false_ne_true hbool

/-! ### Part 6: Direction (←) for Under X -/

noncomputable def underFree {C : Type v} [Category.{u} C] [HasBinaryCoproducts C] (X : C) :
    C ⥤ Under X where
  obj A := Under.mk (coprod.inl : X ⟶ X ⨿ A)
  map f := Under.homMk (coprod.map (𝟙 X) f) (by simp)
  map_id A := by
    apply Under.UnderMorphism.ext
    simp
  map_comp f g := by
    apply Under.UnderMorphism.ext
    simp

noncomputable def underFreeHomEquiv {C : Type v} [Category.{u} C] [HasBinaryCoproducts C]
    (X : C) (A : C) (Y : Under X) : ((underFree X).obj A ⟶ Y) ≃ (A ⟶ Y.right) where
  toFun φ := coprod.inr ≫ φ.right
  invFun g := Under.homMk (coprod.desc Y.hom g) (coprod.inl_desc Y.hom g)
  left_inv φ := by
    apply Under.UnderMorphism.ext
    apply coprod.hom_ext
    · exact (coprod.inl_desc _ _).trans φ.w.symm
    · let f : X ⨿ A ⟶ Y.right := φ.right
      change coprod.inr ≫ coprod.desc Y.hom (coprod.inr ≫ f) = coprod.inr ≫ f
      exact coprod.inr_desc _ _
  right_inv g := by
    change coprod.inr ≫ coprod.desc Y.hom g = g
    exact coprod.inr_desc Y.hom g

lemma underFreeHomEquiv_natural {C : Type v} [Category.{u} C] [HasBinaryCoproducts C]
    (X : C) (A : C) {Y Z : Under X} (φ : (underFree X).obj A ⟶ Y) (ψ : Y ⟶ Z) :
    underFreeHomEquiv X A Z (φ ≫ ψ) = underFreeHomEquiv X A Y φ ≫ ψ.right := by
  let f : X ⨿ A ⟶ Y.right := φ.right
  change coprod.inr ≫ (f ≫ ψ.right) = (coprod.inr ≫ f) ≫ ψ.right
  exact (Category.assoc coprod.inr f ψ.right).symm

lemma underFreeHomEquiv_map {C : Type v} [Category.{u} C] [HasBinaryCoproducts C]
    (X : C) {A B : C} (u : A ⟶ B) {Y : Under X} (φ : (underFree X).obj B ⟶ Y) :
    underFreeHomEquiv X A Y ((underFree X).map u ≫ φ) = u ≫ underFreeHomEquiv X B Y φ := by
  let f : X ⨿ B ⟶ Y.right := φ.right
  change coprod.inr ≫ coprod.map (𝟙 X) u ≫ f = u ≫ coprod.inr ≫ f
  rw [← Category.assoc, coprod.inr_map, Category.assoc]

lemma underFreeHomEquiv_symm_comp {C : Type v} [Category.{u} C] [HasBinaryCoproducts C]
    (X : C) {A B : C} (u : A ⟶ B) {Y : Under X} (g : B ⟶ Y.right) :
    (underFree X).map u ≫ (underFreeHomEquiv X B Y).symm g =
      (underFreeHomEquiv X A Y).symm (u ≫ g) := by
  apply Under.UnderMorphism.ext
  apply coprod.hom_ext
  · change coprod.inl ≫ coprod.map (𝟙 X) u ≫ coprod.desc Y.hom g = coprod.inl ≫ coprod.desc Y.hom (u ≫ g)
    simp
  · change coprod.inr ≫ coprod.map (𝟙 X) u ≫ coprod.desc Y.hom g = coprod.inr ≫ coprod.desc Y.hom (u ≫ g)
    simp

lemma isDPresentable_underFree {ι : Type u} {D : ι → Cat.{u, u}}
    (hconn : ∀ J : Cat.{u, u}, IsDFiltered D J → IsConnected (↥J))
    {C : Type v} [Category.{u} C] [HasBinaryCoproducts C] (X : C) {A : C}
    (hA : IsDPresentable D A) : IsDPresentable D ((underFree X).obj A) := by
  intro J hJ
  have : IsConnected (↥J) := hconn J hJ
  have : PreservesColimitsOfShape (↥J) (Under.forget X) :=
    Under.preservesColimitsOfShape_forget_of_isConnected
  have : PreservesColimitsOfShape (↥J) (coyoneda.obj (Opposite.op A)) := hA J hJ
  let e : coyoneda.obj (Opposite.op ((underFree X).obj A)) ≅
      Under.forget X ⋙ coyoneda.obj (Opposite.op A) :=
    NatIso.ofComponents
      (fun Y => (underFreeHomEquiv X A Y).toIso)
      (fun ψ => by
        ext φ
        exact underFreeHomEquiv_natural X A φ ψ)
  exact preservesColimitsOfShape_of_natIso e.symm

lemma isDPresentable_underInit {ι : Type u} {D : ι → Cat.{u, u}}
    (hconn : ∀ J : Cat.{u, u}, IsDFiltered D J → IsConnected (↥J))
    {C : Type v} [Category.{u} C] (X : C) :
    IsDPresentable D (Under.mk (𝟙 X)) := by
  intro J hJ
  have : IsConnected (↥J) := hconn J hJ
  let e : coyoneda.obj (Opposite.op (Under.mk (𝟙 X))) ≅ (Functor.const (Under X)).obj PUnit.{u + 1} :=
    NatIso.ofComponents
      (fun Y =>
        ({ toFun := fun (_ : Under.mk (𝟙 X) ⟶ Y) => PUnit.unit
           invFun := fun _ => Under.homMk Y.hom (by simp)
           left_inv := fun φ => by
             apply Under.UnderMorphism.ext
             simpa using φ.w.symm
           right_inv := fun ⟨⟩ => rfl } : (Under.mk (𝟙 X) ⟶ Y) ≃ PUnit.{u + 1}).toIso)
      (fun _ => rfl)
  have : PreservesColimitsOfShape (↥J) ((Functor.const (Under X)).obj PUnit.{u + 1}) := by
    refine ⟨fun {F} => ⟨fun {c} _ => ⟨?_⟩⟩⟩
    exact
      { desc := fun s => TypeCat.ofHom (fun _ => s.ι.app (Classical.arbitrary (↥J)) PUnit.unit)
        fac := fun s j => by
          ext ⟨⟩
          exact congrArg (fun h => h PUnit.unit)
            (nat_trans_from_is_connected s.ι j (Classical.arbitrary (↥J))).symm
        uniq := fun s m hm => by
          ext ⟨⟩
          exact congrArg (fun h => h PUnit.unit) (hm (Classical.arbitrary (↥J))) }
  exact preservesColimitsOfShape_of_natIso e.symm

lemma criterion_mpr {ι : Type u} {D : ι → Cat.{u, u}} (hD : IsSoundDoctrine D)
    (hconn : ∀ J : Cat.{u, u}, IsDFiltered D J → IsConnected (↥J))
    (C : Type (max (u + 1) w)) [Category.{u} C]
    (hC : IsLocallyDPresentable D C) (X : C) :
    IsLocallyDPresentable D (Under X) := by
  obtain ⟨hCol, S, G, hG_pres, hG_col⟩ := hC
  have : HasColimitsOfSize.{u, u} C := hCol
  have : HasColimitsOfSize.{u, u} (Under X) := inferInstance
  let G₀ : Option S → Under X := Option.elim' (Under.mk (𝟙 X)) (fun s => (underFree X).obj (G s))
  have hG₀ : ∀ s₀ : Option S, IsDPresentable D (G₀ s₀) := by
    rintro (rfl | s)
    · exact isDPresentable_underInit hconn X
    · exact isDPresentable_underFree hconn X (hG_pres s)
  obtain ⟨S', G', hG'_pres, hG'_base, hG'_closed, hG'_ind⟩ :=
    exists_small_closure D (Option S) G₀ hG₀
  refine ⟨inferInstance, S', G', hG'_pres, fun Y => ?_⟩
  obtain ⟨J_B, P_B, hJB_filt, hJB_gen⟩ := hG_col Y.right
  obtain ⟨J_X, P_X, hJX_filt, hJX_gen⟩ := hG_col X
  have hidx_init : ∃ s_init : S', G' s_init = Under.mk (𝟙 X) := hG'_base none
  obtain ⟨s_init, hs_init⟩ := hidx_init
  have hidx_free : ∀ s : S, ∃ s' : S', G' s' = (underFree X).obj (G s) :=
    fun s => hG'_base (some s)
  choose idx_free hidx_free using hidx_free
  choose sB hsB' using hJB_gen
  choose sX hsX' using hJX_gen
  have hsB : ∀ j, P_B.diag.obj j = G (sB j) := fun j => (hsB' j).symm
  have hsX : ∀ k, P_X.diag.obj k = G (sX k) := fun k => (hsX' k).symm
  let toGenB : ∀ j : ↥J_B, GenOver G' Y := fun j =>
    ⟨idx_free (sB j),
      (eqToIso (hidx_free (sB j))).hom ≫
        (underFreeHomEquiv X (G (sB j)) Y).symm ((eqToIso (hsB j).symm).hom ≫ P_B.ι.app j)⟩
  let freeLeg : ∀ (s : S) (g : G s ⟶ Y.right), GenOver G' Y := fun s g =>
    ⟨idx_free s, (eqToIso (hidx_free s)).hom ≫ (underFreeHomEquiv X (G s) Y).symm g⟩
  have hfreeLeg_eq : ∀ (j : ↥J_B), toGenB j = freeLeg (sB j) ((eqToIso (hsB j).symm).hom ≫ P_B.ι.app j) :=
    fun _ => rfl
  let buildCoconeB : ∀ (c : Cocone (genOverForget G' Y)), Cocone P_B.diag := fun c =>
    { pt := c.pt.right
      ι :=
        { app := fun j =>
            (eqToIso (hsB j)).hom ≫
              underFreeHomEquiv X (G (sB j)) c.pt
                ((eqToIso (hidx_free (sB j))).inv ≫ c.ι.app (toGenB j))
          naturality := fun j₁ j₂ f => by
            let u : G (sB j₁) ⟶ G (sB j₂) :=
              (eqToIso (hsB j₁).symm).hom ≫ P_B.diag.map f ≫ (eqToIso (hsB j₂)).hom
            let m : toGenB j₁ ⟶ toGenB j₂ :=
              ⟨(eqToIso (hidx_free (sB j₁))).hom ≫ (underFree X).map u ≫ (eqToIso (hidx_free (sB j₂))).inv, by
                change ((eqToIso (hidx_free (sB j₁))).hom ≫ (underFree X).map u ≫
                  (eqToIso (hidx_free (sB j₂))).inv) ≫
                  ((eqToIso (hidx_free (sB j₂))).hom ≫
                    (underFreeHomEquiv X (G (sB j₂)) Y).symm ((eqToIso (hsB j₂).symm).hom ≫ P_B.ι.app j₂)) =
                  (eqToIso (hidx_free (sB j₁))).hom ≫
                    (underFreeHomEquiv X (G (sB j₁)) Y).symm ((eqToIso (hsB j₁).symm).hom ≫ P_B.ι.app j₁)
                rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, underFreeHomEquiv_symm_comp]
                congr 2
                simp [u, Category.assoc, P_B.w f]⟩
            have hnat := c.w m
            refine Eq.trans ?_ (Category.comp_id _).symm
            change P_B.diag.map f ≫
              ((eqToIso (hsB j₂)).hom ≫
                underFreeHomEquiv X (G (sB j₂)) c.pt
                  ((eqToIso (hidx_free (sB j₂))).inv ≫ c.ι.app (toGenB j₂))) =
              (eqToIso (hsB j₁)).hom ≫
                underFreeHomEquiv X (G (sB j₁)) c.pt
                  ((eqToIso (hidx_free (sB j₁))).inv ≫ c.ι.app (toGenB j₁))
            have h1 : (eqToIso (hidx_free (sB j₁))).inv ≫ c.ι.app (toGenB j₁) =
                (underFree X).map u ≫ ((eqToIso (hidx_free (sB j₂))).inv ≫ c.ι.app (toGenB j₂)) := by
              rw [← hnat]
              simp [m, genOverForget, Category.assoc]
            rw [h1]
            have h2 : underFreeHomEquiv X (G (sB j₁)) c.pt
                ((underFree X).map u ≫ ((eqToIso (hidx_free (sB j₂))).inv ≫ c.ι.app (toGenB j₂))) =
                u ≫ underFreeHomEquiv X (G (sB j₂)) c.pt
                  ((eqToIso (hidx_free (sB j₂))).inv ≫ c.ι.app (toGenB j₂)) :=
              underFreeHomEquiv_map X u ((eqToIso (hidx_free (sB j₂))).inv ≫ c.ι.app (toGenB j₂))
            rw [h2]
            simp [u, Category.assoc] } }
  have hdesc_w : ∀ (c : Cocone (genOverForget G' Y)),
      Y.hom ≫ P_B.isColimit.desc (buildCoconeB c) = c.pt.hom := by
    intro c
    let φ_B := P_B.isColimit.desc (buildCoconeB c)
    apply P_X.isColimit.hom_ext
    intro k
    have : PreservesColimitsOfShape (↥J_B) (coyoneda.obj (Opposite.op (G (sX k)))) :=
      hG_pres (sX k) J_B hJB_filt
    have hcolB := isColimitOfPreserves (coyoneda.obj (Opposite.op (G (sX k)))) P_B.isColimit
    obtain ⟨j, u₀, hu₀⟩ := Types.jointly_surjective_of_isColimit hcolB
      ((eqToIso (hsX k).symm).hom ≫ P_X.ι.app k ≫ Y.hom)
    have hu₀' : u₀ ≫ P_B.ι.app j = (eqToIso (hsX k).symm).hom ≫ P_X.ι.app k ≫ Y.hom := by
      simpa using hu₀
    let a_k : GenOver G' Y := freeLeg (sX k) ((eqToIso (hsX k).symm).hom ≫ P_X.ι.app k ≫ Y.hom)
    let u : G (sX k) ⟶ G (sB j) := u₀ ≫ (eqToIso (hsB j)).hom
    let m₁ : a_k ⟶ toGenB j :=
      ⟨(eqToIso (hidx_free (sX k))).hom ≫ (underFree X).map u ≫ (eqToIso (hidx_free (sB j))).inv, by
        change ((eqToIso (hidx_free (sX k))).hom ≫ (underFree X).map u ≫ (eqToIso (hidx_free (sB j))).inv) ≫
          ((eqToIso (hidx_free (sB j))).hom ≫
            (underFreeHomEquiv X (G (sB j)) Y).symm ((eqToIso (hsB j).symm).hom ≫ P_B.ι.app j)) =
          (eqToIso (hidx_free (sX k))).hom ≫
            (underFreeHomEquiv X (G (sX k)) Y).symm ((eqToIso (hsX k).symm).hom ≫ P_X.ι.app k ≫ Y.hom)
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, underFreeHomEquiv_symm_comp]
        congr 2
        simpa [u, Category.assoc] using hu₀'⟩
    let a_init : GenOver G' Y :=
      ⟨s_init, (eqToIso hs_init).hom ≫ Under.homMk Y.hom (by simp)⟩
    let β : (underFree X).obj (G (sX k)) ⟶ Under.mk (𝟙 X) :=
      (underFreeHomEquiv X (G (sX k)) (Under.mk (𝟙 X))).symm ((eqToIso (hsX k).symm).hom ≫ P_X.ι.app k)
    let m₂ : a_k ⟶ a_init :=
      ⟨(eqToIso (hidx_free (sX k))).hom ≫ β ≫ (eqToIso hs_init).inv, by
        change ((eqToIso (hidx_free (sX k))).hom ≫ β ≫ (eqToIso hs_init).inv) ≫
          ((eqToIso hs_init).hom ≫ Under.homMk Y.hom (by simp)) =
          (eqToIso (hidx_free (sX k))).hom ≫
            (underFreeHomEquiv X (G (sX k)) Y).symm ((eqToIso (hsX k).symm).hom ≫ P_X.ι.app k ≫ Y.hom)
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
        congr 1
        apply (underFreeHomEquiv X (G (sX k)) Y).injective
        rw [underFreeHomEquiv_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact Category.assoc _ _ _⟩
    have hnat1 := c.w m₁
    have hnat2 := c.w m₂
    have hinit_map : (eqToIso hs_init).inv ≫ c.ι.app a_init = Under.homMk c.pt.hom (by simp) := by
      apply Under.UnderMorphism.ext
      have hw := ((eqToIso hs_init).inv ≫ c.ι.app a_init).w
      simpa using hw
    have hpath1 : underFreeHomEquiv X (G (sX k)) c.pt ((eqToIso (hidx_free (sX k))).inv ≫ c.ι.app a_k) =
        (eqToIso (hsX k).symm).hom ≫ P_X.ι.app k ≫ Y.hom ≫ φ_B := by
      have h1 : (eqToIso (hidx_free (sX k))).inv ≫ c.ι.app a_k =
          (underFree X).map u ≫ ((eqToIso (hidx_free (sB j))).inv ≫ c.ι.app (toGenB j)) := by
        rw [← hnat1]
        simp [m₁, genOverForget, Category.assoc]
      rw [h1]
      have h2 : underFreeHomEquiv X (G (sX k)) c.pt
          ((underFree X).map u ≫ ((eqToIso (hidx_free (sB j))).inv ≫ c.ι.app (toGenB j))) =
          u ≫ underFreeHomEquiv X (G (sB j)) c.pt
            ((eqToIso (hidx_free (sB j))).inv ≫ c.ι.app (toGenB j)) :=
        underFreeHomEquiv_map X u ((eqToIso (hidx_free (sB j))).inv ≫ c.ι.app (toGenB j))
      rw [h2]
      have hfac := P_B.isColimit.fac (buildCoconeB c) j
      have h3 : u ≫ underFreeHomEquiv X (G (sB j)) c.pt
          ((eqToIso (hidx_free (sB j))).inv ≫ c.ι.app (toGenB j)) = u₀ ≫ P_B.ι.app j ≫ φ_B := by
        calc u ≫ underFreeHomEquiv X (G (sB j)) c.pt
              ((eqToIso (hidx_free (sB j))).inv ≫ c.ι.app (toGenB j))
            = u₀ ≫ ((eqToIso (hsB j)).hom ≫ underFreeHomEquiv X (G (sB j)) c.pt
                ((eqToIso (hidx_free (sB j))).inv ≫ c.ι.app (toGenB j))) := by
              simp [u, Category.assoc]
          _ = u₀ ≫ (P_B.ι.app j ≫ φ_B) := congrArg (u₀ ≫ ·) hfac.symm
      rw [h3, ← Category.assoc, hu₀', Category.assoc, Category.assoc]
    have hpath2 : underFreeHomEquiv X (G (sX k)) c.pt ((eqToIso (hidx_free (sX k))).inv ≫ c.ι.app a_k) =
        (eqToIso (hsX k).symm).hom ≫ P_X.ι.app k ≫ c.pt.hom := by
      have h1 : (eqToIso (hidx_free (sX k))).inv ≫ c.ι.app a_k =
          β ≫ ((eqToIso hs_init).inv ≫ c.ι.app a_init) := by
        rw [← hnat2]
        simp [m₂, genOverForget, Category.assoc]
      rw [h1, hinit_map, underFreeHomEquiv_natural]
      dsimp only [β]
      rw [Equiv.apply_symm_apply]
      change ((eqToIso (hsX k).symm).hom ≫ P_X.ι.app k) ≫ c.pt.hom = _
      rw [Category.assoc]
    have heq := hpath1.symm.trans hpath2
    have heq' := congrArg ((eqToIso (hsX k)).hom ≫ ·) heq
    simpa [Category.assoc] using heq'
  let hcol_gen : IsColimit (genOverCocone G' Y) :=
    { desc := fun c => Under.homMk (P_B.isColimit.desc (buildCoconeB c)) (hdesc_w c)
      fac := fun c a => by
        let φ : Y ⟶ c.pt := Under.homMk (P_B.isColimit.desc (buildCoconeB c)) (hdesc_w c)
        have hQ : ∀ s' : S', ∀ f : G' s' ⟶ Y, f ≫ φ = c.ι.app ⟨s', f⟩ := by
          let Q : Under X → Prop := fun P =>
            ∀ (s' : S') (heq : G' s' = P) (f : G' s' ⟶ Y), f ≫ φ = c.ι.app ⟨s', f⟩
          have hQ_all : ∀ s' : S', Q (G' s') := by
            apply hG'_ind Q
            · rintro (rfl | s) s' heq f
              · have h1 : ((eqToIso heq.symm).hom ≫ f ≫ φ).right = c.pt.hom := by
                  have hw := ((eqToIso heq.symm).hom ≫ f ≫ φ).w
                  simpa [G₀] using hw
                have h2 : ((eqToIso heq.symm).hom ≫ c.ι.app ⟨s', f⟩).right = c.pt.hom := by
                  have hw := ((eqToIso heq.symm).hom ≫ c.ι.app ⟨s', f⟩).w
                  simpa [G₀] using hw
                have h3 : (eqToIso heq.symm).hom ≫ f ≫ φ =
                    (eqToIso heq.symm).hom ≫ c.ι.app ⟨s', f⟩ :=
                  Under.UnderMorphism.ext (h1.trans h2.symm)
                exact (Iso.cancel_iso_hom_left (eqToIso heq.symm) _ _).mp h3
              · have heq' : G' s' = (underFree X).obj (G s) := heq
                have : PreservesColimitsOfShape (↥J_B) (coyoneda.obj (Opposite.op (G s))) :=
                  hG_pres s J_B hJB_filt
                have hcolB := isColimitOfPreserves (coyoneda.obj (Opposite.op (G s))) P_B.isColimit
                let f' : (underFree X).obj (G s) ⟶ Y := (eqToIso heq'.symm).hom ≫ f
                obtain ⟨j, u₀, hu₀⟩ := Types.jointly_surjective_of_isColimit hcolB
                  (underFreeHomEquiv X (G s) Y f')
                have hu₀' : u₀ ≫ P_B.ι.app j = underFreeHomEquiv X (G s) Y f' := by
                  simpa using hu₀
                let u : G s ⟶ G (sB j) := u₀ ≫ (eqToIso (hsB j)).hom
                let m : (⟨s', f⟩ : GenOver G' Y) ⟶ toGenB j :=
                  ⟨(eqToIso heq').hom ≫ (underFree X).map u ≫ (eqToIso (hidx_free (sB j))).inv, by
                    change ((eqToIso heq').hom ≫ (underFree X).map u ≫ (eqToIso (hidx_free (sB j))).inv) ≫
                      ((eqToIso (hidx_free (sB j))).hom ≫
                        (underFreeHomEquiv X (G (sB j)) Y).symm ((eqToIso (hsB j).symm).hom ≫ P_B.ι.app j)) = f
                    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, underFreeHomEquiv_symm_comp]
                    have hstep : (underFreeHomEquiv X (G s) Y).symm
                        (u ≫ (eqToIso (hsB j).symm).hom ≫ P_B.ι.app j) = f' := by
                      rw [show u ≫ (eqToIso (hsB j).symm).hom ≫ P_B.ι.app j = u₀ ≫ P_B.ι.app j by
                        simp [u, Category.assoc]]
                      rw [hu₀', Equiv.symm_apply_apply]
                    rw [hstep]
                    simp [f']⟩
                have hnat := c.w m
                apply (Iso.cancel_iso_hom_left (eqToIso heq'.symm) _ _).mp
                apply (underFreeHomEquiv X (G s) c.pt).injective
                rw [show (eqToIso heq'.symm).hom ≫ f ≫ φ = f' ≫ φ from (Category.assoc _ _ _).symm]
                rw [underFreeHomEquiv_natural, ← hu₀']
                have h1 : (eqToIso heq'.symm).hom ≫ c.ι.app ⟨s', f⟩ =
                    (underFree X).map u ≫ ((eqToIso (hidx_free (sB j))).inv ≫ c.ι.app (toGenB j)) := by
                  rw [← hnat]
                  simp [m, genOverForget, Category.assoc]
                rw [h1]
                have h2 : underFreeHomEquiv X (G s) c.pt
                    ((underFree X).map u ≫ ((eqToIso (hidx_free (sB j))).inv ≫ c.ι.app (toGenB j))) =
                    u ≫ underFreeHomEquiv X (G (sB j)) c.pt
                      ((eqToIso (hidx_free (sB j))).inv ≫ c.ι.app (toGenB j)) :=
                  underFreeHomEquiv_map X u ((eqToIso (hidx_free (sB j))).inv ≫ c.ι.app (toGenB j))
                rw [h2]
                have hfac := P_B.isColimit.fac (buildCoconeB c) j
                calc (u₀ ≫ P_B.ι.app j) ≫ φ.right
                    = u₀ ≫ (P_B.ι.app j ≫ P_B.isColimit.desc (buildCoconeB c)) := by
                      simp [φ, Category.assoc]
                  _ = u₀ ≫ ((eqToIso (hsB j)).hom ≫ underFreeHomEquiv X (G (sB j)) c.pt
                        ((eqToIso (hidx_free (sB j))).inv ≫ c.ι.app (toGenB j))) := by
                      rw [hfac]
                  _ = u ≫ underFreeHomEquiv X (G (sB j)) c.pt
                        ((eqToIso (hidx_free (sB j))).inv ≫ c.ι.app (toGenB j)) := by
                      simp [u, Category.assoc]
            · intro i K hKmem hKQ s' heq f
              apply (Iso.cancel_iso_hom_left (eqToIso heq.symm) _ _).mp
              apply colimit.hom_ext
              intro d
              obtain ⟨sd, hsd⟩ := hKmem d
              let fd : G' sd ⟶ Y := (eqToIso hsd).hom ≫ colimit.ι K d ≫ (eqToIso heq.symm).hom ≫ f
              let m : (⟨sd, fd⟩ : GenOver G' Y) ⟶ ⟨s', f⟩ :=
                ⟨(eqToIso hsd).hom ≫ colimit.ι K d ≫ (eqToIso heq.symm).hom, by simp [fd, Category.assoc]⟩
              have hnat := c.w m
              have hih := hKQ d sd hsd fd
              have h1 : (eqToIso hsd).hom ≫ colimit.ι K d ≫ (eqToIso heq.symm).hom ≫ f ≫ φ =
                  (eqToIso hsd).hom ≫ colimit.ι K d ≫ (eqToIso heq.symm).hom ≫ c.ι.app ⟨s', f⟩ := by
                have ha : fd ≫ φ = (eqToIso hsd).hom ≫ colimit.ι K d ≫ (eqToIso heq.symm).hom ≫ f ≫ φ := by
                  simp [fd, Category.assoc]
                have hb : c.ι.app ⟨sd, fd⟩ =
                    (eqToIso hsd).hom ≫ colimit.ι K d ≫ (eqToIso heq.symm).hom ≫ c.ι.app ⟨s', f⟩ := by
                  simpa [m, genOverForget, Category.assoc] using hnat.symm
                exact ha.symm.trans (hih.trans hb)
              simpa [Category.assoc] using (Iso.cancel_iso_hom_left (eqToIso hsd) _ _).mp h1
          exact fun s' f => hQ_all s' s' rfl f
        exact hQ a.idx a.hom
      uniq := fun c m hm => by
        apply Under.UnderMorphism.ext
        apply P_B.isColimit.hom_ext
        intro j
        have hj := hm (toGenB j)
        let m' : Y ⟶ c.pt := m
        have h1 : (eqToIso (hidx_free (sB j))).inv ≫ c.ι.app (toGenB j) =
            (underFreeHomEquiv X (G (sB j)) Y).symm ((eqToIso (hsB j).symm).hom ≫ P_B.ι.app j) ≫ m' := by
          rw [← hj]
          change (eqToIso (hidx_free (sB j))).inv ≫
            (((eqToIso (hidx_free (sB j))).hom ≫
              (underFreeHomEquiv X (G (sB j)) Y).symm ((eqToIso (hsB j).symm).hom ≫ P_B.ι.app j)) ≫ m') = _
          rw [Category.assoc, Iso.inv_hom_id_assoc]
        have h2 : underFreeHomEquiv X (G (sB j)) c.pt ((eqToIso (hidx_free (sB j))).inv ≫ c.ι.app (toGenB j)) =
            ((eqToIso (hsB j).symm).hom ≫ P_B.ι.app j) ≫ m'.right := by
          rw [h1, underFreeHomEquiv_natural, Equiv.apply_symm_apply]
        have h3 := congrArg ((eqToIso (hsB j)).hom ≫ ·) h2
        have h4 : (buildCoconeB c).ι.app j = P_B.ι.app j ≫ m'.right := by
          change (eqToIso (hsB j)).hom ≫
            underFreeHomEquiv X (G (sB j)) c.pt ((eqToIso (hidx_free (sB j))).inv ≫ c.ι.app (toGenB j)) = _
          rw [h3, ← Category.assoc, ← Category.assoc]
          simp
        change P_B.ι.app j ≫ m'.right = P_B.ι.app j ≫ P_B.isColimit.desc (buildCoconeB c)
        rw [P_B.isColimit.fac (buildCoconeB c) j, h4] }
  exact ⟨Cat.of (GenOver G' Y),
    { diag := genOverForget G' Y
      ι := (genOverCocone G' Y).ι
      isColimit := hcol_gen },
    isDFiltered_genOver hD G' hG'_closed Y,
    fun a => ⟨a.idx, rfl⟩⟩

end OMA.P_mo_382387

theorem OMA.solution : type_of% @OMA.S_mo_382387.main := by
  intro ι D hD
  exact ⟨OMA.P_mo_382387.criterion_mp hD, OMA.P_mo_382387.criterion_mpr hD⟩
