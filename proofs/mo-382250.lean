import OMAStatements.S_mo_382250

open OMA.S_mo_382250
open CategoryTheory CategoryTheory.Limits Opposite

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_382250.main := by
  intro C _ D _ _ _ Q
  let G (Z : D) := Q ⋙ coyoneda.obj (op Z)
  let K (X : Cᵒᵖ ⥤ Type _) := CategoryOfElements.π X ⋙ Q
  let forward (Z : D) (X : Cᵒᵖ ⥤ Type _) (f : Z ⟶ qcohPrestack Q X) :
      X ⟶ G Z :=
    { app := fun S => ↾fun x => f ≫ limit.π (K X) ⟨S, x⟩
      naturality := by
        intro S T a
        ext x
        change f ≫ limit.π (K X) ⟨T, X.map a x⟩ =
          (f ≫ limit.π (K X) ⟨S, x⟩) ≫ Q.map a
        have h : limit.π (K X) ⟨S, x⟩ ≫ Q.map a =
            limit.π (K X) ⟨T, X.map a x⟩ :=
          limit.w (K X) (CategoryOfElements.homMk ⟨S, x⟩ ⟨T, X.map a x⟩ a rfl)
        exact (congrArg (fun g => f ≫ g) h.symm).trans (Category.assoc _ _ _).symm }
  let toCone (Z : D) (X : Cᵒᵖ ⥤ Type _) (η : X ⟶ G Z) : Cone (K X) :=
    { pt := Z
      π :=
        { app := fun e => η.app e.1 e.2
          naturality := by
            intro s t a
            change 𝟙 Z ≫ η.app t.1 t.2 = η.app s.1 s.2 ≫ Q.map a.val
            have h := η.naturality_apply a.val s.2
            change η.app t.1 (X.map a.val s.2) = η.app s.1 s.2 ≫ Q.map a.val at h
            exact (Category.id_comp _).trans
              ((congrArg (fun y => η.app t.1 y) a.property.symm).trans h) } }
  let equiv (Z : D) (X : Cᵒᵖ ⥤ Type _) :
      (Z ⟶ qcohPrestack Q X) ≃ (X ⟶ G Z) :=
    { toFun := forward Z X
      invFun := fun η => limit.lift (K X) (toCone Z X η)
      left_inv := by
        intro f
        apply limit.hom_ext (F := K X)
        intro e
        exact limit.lift_π (toCone Z X (forward Z X f)) e
      right_inv := by
        intro η
        ext S x
        exact limit.lift_π (toCone Z X η) ⟨S, x⟩ }
  have pull_π {X Y : Cᵒᵖ ⥤ Type _} (α : X ⟶ Y) (S : Cᵒᵖ) (x : X.obj S) :
      qcohPullback Q α ≫ limit.π (K X) ⟨S, x⟩ =
        limit.π (K Y) ⟨S, α.app S x⟩ := by
    unfold qcohPullback
    exact limit.lift_π (F := CategoryOfElements.π X ⋙ Q) _ ⟨S, x⟩
  have restrict {Z : D} {X Y : Cᵒᵖ ⥤ Type _} (α : X ⟶ Y)
      (f : Z ⟶ qcohPrestack Q Y) :
      equiv Z X (f ≫ qcohPullback Q α) = α ≫ equiv Z Y f := by
    ext S x
    change (f ≫ qcohPullback Q α) ≫ limit.π (K X) ⟨S, x⟩ =
      f ≫ limit.π (K Y) ⟨S, α.app S x⟩
    exact (Category.assoc _ _ _).trans (congrArg (fun g => f ≫ g) (pull_π α S x))
  refine ⟨fun Z X => ⟨equiv Z X, fun _ _ _ => rfl⟩, ?_⟩
  intro I _ F c hc
  let cocone (s : Cone (qcohDiagram Q F)) : Cocone F :=
    { pt := G s.pt
      ι :=
        { app := fun i => equiv s.pt (F.obj i) (s.π.app (op i))
          naturality := by
            intro i j a
            change F.map a ≫ equiv s.pt (F.obj j) (s.π.app (op j)) =
              equiv s.pt (F.obj i) (s.π.app (op i)) ≫ 𝟙 (G s.pt)
            exact (restrict (F.map a) (s.π.app (op j))).symm.trans
              ((congrArg (equiv s.pt (F.obj i)) (s.w a.op)).trans
                (Category.comp_id _).symm) } }
  have hlim : IsLimit (qcohCoconeCone Q c) :=
    { lift := fun s => (equiv s.pt c.pt).symm (hc.desc (cocone s))
      fac := by
        intro s i
        change (equiv s.pt c.pt).symm (hc.desc (cocone s)) ≫
          qcohPullback Q (c.ι.app i.unop) = s.π.app i
        apply (equiv s.pt (F.obj i.unop)).injective
        exact (restrict (c.ι.app i.unop) _).trans
          ((congrArg (fun g => c.ι.app i.unop ≫ g)
            ((equiv s.pt c.pt).apply_symm_apply (hc.desc (cocone s)))).trans
            (hc.fac (cocone s) i.unop))
      uniq := by
        intro s m hm
        change m = (equiv s.pt c.pt).symm (hc.desc (cocone s))
        apply (equiv s.pt c.pt).injective
        rw [Equiv.apply_symm_apply]
        apply hc.uniq (cocone s)
        intro i
        exact (restrict (c.ι.app i) m).symm.trans
          (congrArg (equiv s.pt (F.obj i)) (hm (op i))) }
  refine ⟨⟨hlim⟩, hlim.conePointUniqueUpToIso (limit.isLimit (qcohDiagram Q F)), ?_⟩
  intro i
  exact hlim.conePointUniqueUpToIso_hom_comp (limit.isLimit (qcohDiagram Q F)) (op i)
