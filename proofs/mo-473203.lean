import OMAStatements.S_mo_473203

open CategoryTheory OMAProbe473203 BarrKockLocal OMA.S_mo_473203
open scoped CategoryTheory.Bicategory

namespace OMA.P_mo_473203

section OneCat

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

variable {A : Type u₁} {B : Type u₂} {X : Type u₃} {Y : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} X] [Category.{v₄} Y]
  {F : A ⥤ X} {U : A ⥤ B} {G : B ⥤ Y} {S : X ⥤ Y}

private lemma shadow_id (h : U ⋙ G ≅ F ⋙ S) (a : A) :
    shadow h (𝟙 (F.obj a)) = 𝟙 (G.obj (U.obj a)) := by
  simp [shadow]

private lemma shadow_comp (h : U ⋙ G ≅ F ⋙ S) {a a' a'' : A}
    (φ : F.obj a ⟶ F.obj a') (ψ : F.obj a' ⟶ F.obj a'') :
    shadow h (φ ≫ ψ) = shadow h φ ≫ shadow h ψ := by
  simp [shadow]

private lemma shadow_map (h : U ⋙ G ≅ F ⋙ S) {a a' : A} (φ : a ⟶ a') :
    shadow h (F.map φ) = G.map (U.map φ) := by
  change h.hom.app a ≫ (F ⋙ S).map φ ≫ h.inv.app a' = (U ⋙ G).map φ
  rw [← h.hom.naturality_assoc]
  simp

private lemma full_of_kernelComparison_isEquivalence (h : U ⋙ G ≅ F ⋙ S) (e : Endpoint)
    [heq : (kernelComparison h e).IsEquivalence]
    {a₁ a₂ : A} (α : U.obj a₁ ⟶ U.obj a₂) (β : F.obj a₁ ⟶ F.obj a₂)
    (hw : G.map α = shadow h β) :
    ∃ η : a₁ ⟶ a₂, U.map η = α ∧ F.map η = β := by
  cases e with
  | source =>
    let X₀ : Comma F F := ⟨a₁, a₁, 𝟙 (F.obj a₁)⟩
    let Y₀ : Comma F F := ⟨a₁, a₂, β⟩
    let mG : (mapCommaKernel h).obj X₀ ⟶ (mapCommaKernel h).obj Y₀ :=
      { left := 𝟙 (U.obj a₁)
        right := α
        w := by
          change G.map (𝟙 (U.obj a₁)) ≫ shadow h β = shadow h (𝟙 (F.obj a₁)) ≫ G.map α
          rw [G.map_id, Category.id_comp, shadow_id, Category.id_comp, hw] }
    let m : (kernelComparison h .source).obj X₀ ⟶ (kernelComparison h .source).obj Y₀ :=
      ObjectProperty.homMk
        { left := 𝟙 a₁
          right := mG
          w := by
            change U.map (𝟙 a₁) ≫ 𝟙 (U.obj a₁) = 𝟙 (U.obj a₁) ≫ 𝟙 (U.obj a₁)
            simp }
    obtain ⟨f, hf⟩ := (kernelComparison h .source).map_surjective m
    have hleft : f.left = 𝟙 a₁ := by
      have := congrArg (fun k => k.hom.left) hf
      exact this
    have hU : U.map f.right = α := by
      have := congrArg (fun k => k.hom.right.right) hf
      exact this
    have hF : F.map f.right = β := by
      have hw' := f.w
      change F.map f.left ≫ β = 𝟙 (F.obj a₁) ≫ F.map f.right at hw'
      rw [hleft, F.map_id, Category.id_comp, Category.id_comp] at hw'
      exact hw'.symm
    exact ⟨f.right, hU, hF⟩
  | target =>
    let X₀ : Comma F F := ⟨a₁, a₂, β⟩
    let Y₀ : Comma F F := ⟨a₂, a₂, 𝟙 (F.obj a₂)⟩
    let mG : (mapCommaKernel h).obj X₀ ⟶ (mapCommaKernel h).obj Y₀ :=
      { left := α
        right := 𝟙 (U.obj a₂)
        w := by
          change G.map α ≫ shadow h (𝟙 (F.obj a₂)) = shadow h β ≫ G.map (𝟙 (U.obj a₂))
          rw [shadow_id, G.map_id, Category.comp_id, Category.comp_id, hw] }
    let m : (kernelComparison h .target).obj X₀ ⟶ (kernelComparison h .target).obj Y₀ :=
      ObjectProperty.homMk
        { left := 𝟙 a₂
          right := mG
          w := by
            change U.map (𝟙 a₂) ≫ 𝟙 (U.obj a₂) = 𝟙 (U.obj a₂) ≫ 𝟙 (U.obj a₂)
            simp }
    obtain ⟨f, hf⟩ := (kernelComparison h .target).map_surjective m
    have hright : f.right = 𝟙 a₂ := by
      have := congrArg (fun k => k.hom.left) hf
      exact this
    have hU : U.map f.left = α := by
      have := congrArg (fun k => k.hom.right.left) hf
      exact this
    have hF : F.map f.left = β := by
      have hw' := f.w
      change F.map f.left ≫ 𝟙 (F.obj a₂) = β ≫ F.map f.right at hw'
      rw [hright, F.map_id, Category.comp_id, Category.comp_id] at hw'
      exact hw'
    exact ⟨f.left, hU, hF⟩

private lemma faithful_of_kernelComparison_isEquivalence (h : U ⋙ G ≅ F ⋙ S) (e : Endpoint)
    [heq : (kernelComparison h e).IsEquivalence]
    {a₁ a₂ : A} {η₁ η₂ : a₁ ⟶ a₂}
    (hU : U.map η₁ = U.map η₂) (hF : F.map η₁ = F.map η₂) :
    η₁ = η₂ := by
  cases e with
  | source =>
    let X₀ : Comma F F := ⟨a₁, a₁, 𝟙 (F.obj a₁)⟩
    let Y₀ : Comma F F := ⟨a₁, a₂, F.map η₁⟩
    let f₁ : X₀ ⟶ Y₀ :=
      { left := 𝟙 a₁
        right := η₁
        w := by
          change F.map (𝟙 a₁) ≫ F.map η₁ = 𝟙 (F.obj a₁) ≫ F.map η₁
          simp }
    let f₂ : X₀ ⟶ Y₀ :=
      { left := 𝟙 a₁
        right := η₂
        w := by
          change F.map (𝟙 a₁) ≫ F.map η₁ = 𝟙 (F.obj a₁) ≫ F.map η₂
          simp [hF] }
    have hmap : (kernelComparison h .source).map f₁ = (kernelComparison h .source).map f₂ := by
      apply (isoCommaProperty _ _).ι.map_injective
      apply Comma.hom_ext
      · rfl
      · apply Comma.hom_ext
        · rfl
        · exact hU
    have hf := (kernelComparison h .source).map_injective hmap
    exact congrArg CommaMorphism.right hf
  | target =>
    let X₀ : Comma F F := ⟨a₁, a₂, F.map η₁⟩
    let Y₀ : Comma F F := ⟨a₂, a₂, 𝟙 (F.obj a₂)⟩
    let f₁ : X₀ ⟶ Y₀ :=
      { left := η₁
        right := 𝟙 a₂
        w := by
          change F.map η₁ ≫ 𝟙 (F.obj a₂) = F.map η₁ ≫ F.map (𝟙 a₂)
          simp }
    let f₂ : X₀ ⟶ Y₀ :=
      { left := η₂
        right := 𝟙 a₂
        w := by
          change F.map η₂ ≫ 𝟙 (F.obj a₂) = F.map η₁ ≫ F.map (𝟙 a₂)
          simp [hF] }
    have hmap : (kernelComparison h .target).map f₁ = (kernelComparison h .target).map f₂ := by
      apply (isoCommaProperty _ _).ι.map_injective
      apply Comma.hom_ext
      · rfl
      · apply Comma.hom_ext
        · exact hU
        · rfl
    have hf := (kernelComparison h .target).map_injective hmap
    exact congrArg CommaMorphism.left hf

private lemma isIso_of_shadow_isIso_source (h : U ⋙ G ≅ F ⋙ S)
    [heq : (kernelComparison h .source).IsEquivalence]
    {p₁ p₂ : A} (φ : F.obj p₁ ⟶ F.obj p₂) (hφ : IsIso (shadow h φ)) :
    IsIso φ := by
  let ψinv : G.obj (U.obj p₂) ⟶ G.obj (U.obj p₁) := inv (shadow h φ)
  let Z' : IsoComma U (Endpoint.source.proj G) :=
    ⟨⟨p₂, ⟨U.obj p₂, U.obj p₁, ψinv⟩, 𝟙 (U.obj p₂)⟩, by
      change IsIso (𝟙 (U.obj p₂)); infer_instance⟩
  let C' : Comma F F := (kernelComparison h .source).objPreimage Z'
  let ι' : (kernelComparison h .source).obj C' ≅ Z' :=
    (kernelComparison h .source).objObjPreimageIso Z'
  let ι'_left : C'.left ≅ p₂ :=
    (Comma.fst _ _).mapIso ((isoCommaProperty _ _).ι.mapIso ι')
  let ι'_r2 : U.obj C'.right ≅ U.obj p₁ :=
    (Comma.snd _ _).mapIso ((Comma.snd _ _).mapIso ((isoCommaProperty _ _).ι.mapIso ι'))
  have hι'_r1 : (ι'.hom.hom.right.left : U.obj C'.left ⟶ U.obj p₂) = U.map ι'_left.hom := by
    let f : U.obj C'.left ⟶ U.obj p₂ := ι'.hom.hom.right.left
    have hw : U.map ι'_left.hom ≫ 𝟙 (U.obj p₂) = 𝟙 (U.obj C'.left) ≫ f := ι'.hom.hom.w
    exact (Category.id_comp f).symm.trans (hw.symm.trans (Category.comp_id _))
  have hι'_w : G.map (U.map ι'_left.hom) ≫ ψinv = shadow h C'.hom ≫ G.map ι'_r2.hom := by
    have hw : G.map (ι'.hom.hom.right.left : U.obj C'.left ⟶ U.obj p₂) ≫ ψinv =
        shadow h C'.hom ≫ G.map ι'_r2.hom := ι'.hom.hom.right.w
    rw [hι'_r1] at hw
    exact hw
  let φ' : F.obj p₂ ⟶ F.obj C'.right := F.map ι'_left.inv ≫ C'.hom
  have hshadow_φ' : shadow h φ' ≫ G.map ι'_r2.hom = ψinv := by
    dsimp [φ']
    rw [shadow_comp, shadow_map, Category.assoc, ← hι'_w, ← Category.assoc,
      ← G.map_comp, ← U.map_comp, ι'_left.inv_hom_id, U.map_id, G.map_id, Category.id_comp]
  let X₁ : Comma F F := ⟨p₁, C'.right, φ ≫ φ'⟩
  let Y₁ : Comma F F := ⟨p₁, p₁, 𝟙 (F.obj p₁)⟩
  let mG₁ : (mapCommaKernel h).obj X₁ ⟶ (mapCommaKernel h).obj Y₁ :=
    { left := 𝟙 (U.obj p₁)
      right := ι'_r2.hom
      w := by
        change G.map (𝟙 (U.obj p₁)) ≫ shadow h (𝟙 (F.obj p₁)) =
          shadow h (φ ≫ φ') ≫ G.map ι'_r2.hom
        rw [G.map_id, shadow_id, Category.id_comp, shadow_comp, Category.assoc, hshadow_φ']
        simp [ψinv] }
  let m₁ : (kernelComparison h .source).obj X₁ ⟶ (kernelComparison h .source).obj Y₁ :=
    ObjectProperty.homMk
      { left := 𝟙 p₁
        right := mG₁
        w := by
          change U.map (𝟙 p₁) ≫ 𝟙 (U.obj p₁) = 𝟙 (U.obj p₁) ≫ 𝟙 (U.obj p₁)
          simp }
  obtain ⟨k₁, hk₁⟩ := (kernelComparison h .source).map_surjective m₁
  have hk₁_left : k₁.left = 𝟙 p₁ := congrArg (fun k => k.hom.left) hk₁
  have hk₁_r2 : U.map k₁.right = ι'_r2.hom := congrArg (fun k => k.hom.right.right) hk₁
  let φinv : F.obj p₂ ⟶ F.obj p₁ := φ' ≫ F.map k₁.right
  have h_right_inv : φ ≫ φinv = 𝟙 (F.obj p₁) := by
    have hw := k₁.w
    change F.map k₁.left ≫ 𝟙 (F.obj p₁) = (φ ≫ φ') ≫ F.map k₁.right at hw
    rw [hk₁_left, F.map_id, Category.id_comp, Category.assoc] at hw
    exact hw.symm
  have hshadow_φinv : shadow h φinv = ψinv := by
    dsimp [φinv]
    rw [shadow_comp, shadow_map, hk₁_r2, hshadow_φ']
  let e_idem : F.obj p₂ ⟶ F.obj p₂ := φinv ≫ φ
  have hshadow_e : shadow h e_idem = 𝟙 (G.obj (U.obj p₂)) := by
    dsimp [e_idem]
    rw [shadow_comp, hshadow_φinv]
    simp [ψinv]
  let X₂ : Comma F F := ⟨p₂, p₂, e_idem⟩
  let Y₂ : Comma F F := ⟨p₂, p₂, 𝟙 (F.obj p₂)⟩
  let mG₂ : (mapCommaKernel h).obj X₂ ⟶ (mapCommaKernel h).obj Y₂ :=
    { left := 𝟙 (U.obj p₂)
      right := 𝟙 (U.obj p₂)
      w := by
        change G.map (𝟙 (U.obj p₂)) ≫ shadow h (𝟙 (F.obj p₂)) =
          shadow h e_idem ≫ G.map (𝟙 (U.obj p₂))
        rw [G.map_id, shadow_id, hshadow_e, Category.id_comp] }
  let m₂ : (kernelComparison h .source).obj X₂ ⟶ (kernelComparison h .source).obj Y₂ :=
    ObjectProperty.homMk
      { left := 𝟙 p₂
        right := mG₂
        w := by
          change U.map (𝟙 p₂) ≫ 𝟙 (U.obj p₂) = 𝟙 (U.obj p₂) ≫ 𝟙 (U.obj p₂)
          simp }
  obtain ⟨k₂, hk₂⟩ := (kernelComparison h .source).map_surjective m₂
  have hk₂_left : k₂.left = 𝟙 p₂ := congrArg (fun k => k.hom.left) hk₂
  have he_retract : e_idem ≫ F.map k₂.right = 𝟙 (F.obj p₂) := by
    have hw := k₂.w
    change F.map k₂.left ≫ 𝟙 (F.obj p₂) = e_idem ≫ F.map k₂.right at hw
    rw [hk₂_left, F.map_id, Category.id_comp] at hw
    exact hw.symm
  have he_idem : e_idem ≫ e_idem = e_idem := by
    dsimp [e_idem]
    rw [Category.assoc, ← Category.assoc φ φinv φ, h_right_inv, Category.id_comp]
  have h_left_inv : φinv ≫ φ = 𝟙 (F.obj p₂) := by
    change e_idem = 𝟙 (F.obj p₂)
    calc e_idem = e_idem ≫ 𝟙 (F.obj p₂) := (Category.comp_id _).symm
      _ = e_idem ≫ (e_idem ≫ F.map k₂.right) := by rw [he_retract]
      _ = (e_idem ≫ e_idem) ≫ F.map k₂.right := (Category.assoc _ _ _).symm
      _ = e_idem ≫ F.map k₂.right := by rw [he_idem]
      _ = 𝟙 (F.obj p₂) := he_retract
  exact ⟨⟨φinv, h_right_inv, h_left_inv⟩⟩

private lemma isIso_of_shadow_isIso_target (h : U ⋙ G ≅ F ⋙ S)
    [heq : (kernelComparison h .target).IsEquivalence]
    {p₁ p₂ : A} (φ : F.obj p₁ ⟶ F.obj p₂) (hφ : IsIso (shadow h φ)) :
    IsIso φ := by
  let ψinv : G.obj (U.obj p₂) ⟶ G.obj (U.obj p₁) := inv (shadow h φ)
  let Z' : IsoComma U (Endpoint.target.proj G) :=
    ⟨⟨p₁, ⟨U.obj p₂, U.obj p₁, ψinv⟩, 𝟙 (U.obj p₁)⟩, by
      change IsIso (𝟙 (U.obj p₁)); infer_instance⟩
  let C' : Comma F F := (kernelComparison h .target).objPreimage Z'
  let ι' : (kernelComparison h .target).obj C' ≅ Z' :=
    (kernelComparison h .target).objObjPreimageIso Z'
  let ι'_right : C'.right ≅ p₁ :=
    (Comma.fst _ _).mapIso ((isoCommaProperty _ _).ι.mapIso ι')
  let ι'_r1 : U.obj C'.left ≅ U.obj p₂ :=
    (Comma.fst _ _).mapIso ((Comma.snd _ _).mapIso ((isoCommaProperty _ _).ι.mapIso ι'))
  have hι'_r2 : (ι'.hom.hom.right.right : U.obj C'.right ⟶ U.obj p₁) = U.map ι'_right.hom := by
    let f : U.obj C'.right ⟶ U.obj p₁ := ι'.hom.hom.right.right
    have hw : U.map ι'_right.hom ≫ 𝟙 (U.obj p₁) = 𝟙 (U.obj C'.right) ≫ f := ι'.hom.hom.w
    exact (Category.id_comp f).symm.trans (hw.symm.trans (Category.comp_id _))
  have hι'_w : G.map ι'_r1.hom ≫ ψinv = shadow h C'.hom ≫ G.map (U.map ι'_right.hom) := by
    have hw : G.map ι'_r1.hom ≫ ψinv =
        shadow h C'.hom ≫ G.map (ι'.hom.hom.right.right : U.obj C'.right ⟶ U.obj p₁) :=
      ι'.hom.hom.right.w
    rw [hι'_r2] at hw
    exact hw
  let φ' : F.obj C'.left ⟶ F.obj p₁ := C'.hom ≫ F.map ι'_right.hom
  have hshadow_φ' : shadow h φ' = G.map ι'_r1.hom ≫ ψinv := by
    dsimp [φ']
    rw [shadow_comp, shadow_map, ← hι'_w]
  let X₁ : Comma F F := ⟨p₂, p₂, 𝟙 (F.obj p₂)⟩
  let Y₁ : Comma F F := ⟨C'.left, p₂, φ' ≫ φ⟩
  let mG₁ : (mapCommaKernel h).obj X₁ ⟶ (mapCommaKernel h).obj Y₁ :=
    { left := ι'_r1.inv
      right := 𝟙 (U.obj p₂)
      w := by
        change G.map ι'_r1.inv ≫ shadow h (φ' ≫ φ) =
          shadow h (𝟙 (F.obj p₂)) ≫ G.map (𝟙 (U.obj p₂))
        rw [shadow_comp, hshadow_φ', ← Category.assoc, ← Category.assoc, ← G.map_comp,
          ι'_r1.inv_hom_id, G.map_id, Category.id_comp, shadow_id]
        simp [ψinv] }
  let m₁ : (kernelComparison h .target).obj X₁ ⟶ (kernelComparison h .target).obj Y₁ :=
    ObjectProperty.homMk
      { left := 𝟙 p₂
        right := mG₁
        w := by
          change U.map (𝟙 p₂) ≫ 𝟙 (U.obj p₂) = 𝟙 (U.obj p₂) ≫ 𝟙 (U.obj p₂)
          simp }
  obtain ⟨k₁, hk₁⟩ := (kernelComparison h .target).map_surjective m₁
  have hk₁_right : k₁.right = 𝟙 p₂ := congrArg (fun k => k.hom.left) hk₁
  have hk₁_r1 : U.map k₁.left = ι'_r1.inv := congrArg (fun k => k.hom.right.left) hk₁
  let φinv : F.obj p₂ ⟶ F.obj p₁ := F.map k₁.left ≫ φ'
  have h_left_inv : φinv ≫ φ = 𝟙 (F.obj p₂) := by
    have hw := k₁.w
    change F.map k₁.left ≫ (φ' ≫ φ) = 𝟙 (F.obj p₂) ≫ F.map k₁.right at hw
    rw [hk₁_right, F.map_id, Category.id_comp, ← Category.assoc] at hw
    exact hw
  have hshadow_φinv : shadow h φinv = ψinv := by
    dsimp [φinv]
    rw [shadow_comp, shadow_map, hk₁_r1, hshadow_φ', ← Category.assoc, ← G.map_comp,
      ι'_r1.inv_hom_id, G.map_id, Category.id_comp]
  let e_idem : F.obj p₁ ⟶ F.obj p₁ := φ ≫ φinv
  have hshadow_e : shadow h e_idem = 𝟙 (G.obj (U.obj p₁)) := by
    dsimp [e_idem]
    rw [shadow_comp, hshadow_φinv]
    simp [ψinv]
  let X₂ : Comma F F := ⟨p₁, p₁, 𝟙 (F.obj p₁)⟩
  let Y₂ : Comma F F := ⟨p₁, p₁, e_idem⟩
  let mG₂ : (mapCommaKernel h).obj X₂ ⟶ (mapCommaKernel h).obj Y₂ :=
    { left := 𝟙 (U.obj p₁)
      right := 𝟙 (U.obj p₁)
      w := by
        change G.map (𝟙 (U.obj p₁)) ≫ shadow h e_idem =
          shadow h (𝟙 (F.obj p₁)) ≫ G.map (𝟙 (U.obj p₁))
        rw [G.map_id, shadow_id, hshadow_e, Category.id_comp] }
  let m₂ : (kernelComparison h .target).obj X₂ ⟶ (kernelComparison h .target).obj Y₂ :=
    ObjectProperty.homMk
      { left := 𝟙 p₁
        right := mG₂
        w := by
          change U.map (𝟙 p₁) ≫ 𝟙 (U.obj p₁) = 𝟙 (U.obj p₁) ≫ 𝟙 (U.obj p₁)
          simp }
  obtain ⟨k₂, hk₂⟩ := (kernelComparison h .target).map_surjective m₂
  have hk₂_right : k₂.right = 𝟙 p₁ := congrArg (fun k => k.hom.left) hk₂
  have he_section : F.map k₂.left ≫ e_idem = 𝟙 (F.obj p₁) := by
    have hw := k₂.w
    change F.map k₂.left ≫ e_idem = 𝟙 (F.obj p₁) ≫ F.map k₂.right at hw
    rw [hk₂_right, F.map_id, Category.id_comp] at hw
    exact hw
  have he_idem : e_idem ≫ e_idem = e_idem := by
    dsimp [e_idem]
    rw [Category.assoc, ← Category.assoc φinv φ φinv, h_left_inv, Category.id_comp]
  have h_right_inv : φ ≫ φinv = 𝟙 (F.obj p₁) := by
    change e_idem = 𝟙 (F.obj p₁)
    calc e_idem = 𝟙 (F.obj p₁) ≫ e_idem := (Category.id_comp _).symm
      _ = (F.map k₂.left ≫ e_idem) ≫ e_idem := by rw [he_section]
      _ = F.map k₂.left ≫ (e_idem ≫ e_idem) := Category.assoc _ _ _
      _ = F.map k₂.left ≫ e_idem := by rw [he_idem]
      _ = 𝟙 (F.obj p₁) := he_section
  exact ⟨⟨φinv, h_right_inv, h_left_inv⟩⟩

private lemma lift_iso_of_kernelComparison_isEquivalence (h : U ⋙ G ≅ F ⋙ S) (e : Endpoint)
    [heq : (kernelComparison h e).IsEquivalence]
    (a₀ : A) (b : B) (x : X) (β : F.obj a₀ ≅ x) (γ : G.obj b ≅ S.obj x) :
    ∃ (a : A) (σU : U.obj a ≅ b) (σF : F.obj a ≅ x),
      G.map σU.hom ≫ γ.hom = (h.app a).hom ≫ S.map σF.hom := by
  let ψ : G.obj (U.obj a₀) ≅ G.obj b := (h.app a₀) ≪≫ S.mapIso β ≪≫ γ.symm
  cases e with
  | source =>
    let Z : IsoComma U (Endpoint.source.proj G) :=
      ⟨⟨a₀, ⟨U.obj a₀, b, ψ.hom⟩, 𝟙 (U.obj a₀)⟩, by
        change IsIso (𝟙 (U.obj a₀)); infer_instance⟩
    let C : Comma F F := (kernelComparison h .source).objPreimage Z
    let ι : (kernelComparison h .source).obj C ≅ Z :=
      (kernelComparison h .source).objObjPreimageIso Z
    let ι_left : C.left ≅ a₀ :=
      (Comma.fst _ _).mapIso ((isoCommaProperty _ _).ι.mapIso ι)
    let ι_r2 : U.obj C.right ≅ b :=
      (Comma.snd _ _).mapIso ((Comma.snd _ _).mapIso ((isoCommaProperty _ _).ι.mapIso ι))
    have hι_r1 : (ι.hom.hom.right.left : U.obj C.left ⟶ U.obj a₀) = U.map ι_left.hom := by
      let f : U.obj C.left ⟶ U.obj a₀ := ι.hom.hom.right.left
      have hw : U.map ι_left.hom ≫ 𝟙 (U.obj a₀) = 𝟙 (U.obj C.left) ≫ f := ι.hom.hom.w
      exact (Category.id_comp f).symm.trans (hw.symm.trans (Category.comp_id _))
    have hι_w : G.map (U.map ι_left.hom) ≫ ψ.hom = shadow h C.hom ≫ G.map ι_r2.hom := by
      have hw : G.map (ι.hom.hom.right.left : U.obj C.left ⟶ U.obj a₀) ≫ ψ.hom =
          shadow h C.hom ≫ G.map ι_r2.hom := ι.hom.hom.right.w
      rw [hι_r1] at hw
      exact hw
    have hshadow_iso : IsIso (shadow h C.hom) := by
      have hEq : shadow h C.hom = G.map (U.map ι_left.hom) ≫ ψ.hom ≫ G.map ι_r2.inv := by
        rw [← Category.assoc, hι_w, Category.assoc, ← G.map_comp, ι_r2.hom_inv_id, G.map_id,
          Category.comp_id]
      rw [hEq]
      infer_instance
    haveI : IsIso C.hom := isIso_of_shadow_isIso_source h C.hom hshadow_iso
    let φIso : F.obj C.left ≅ F.obj C.right := asIso C.hom
    let σF : F.obj C.right ≅ x := φIso.symm ≪≫ F.mapIso ι_left ≪≫ β
    refine ⟨C.right, ι_r2, σF, ?_⟩
    have hshadow_inv : shadow h φIso.inv ≫ shadow h C.hom = 𝟙 (G.obj (U.obj C.right)) := by
      rw [← shadow_comp]
      change shadow h (φIso.inv ≫ φIso.hom) = _
      rw [φIso.inv_hom_id, shadow_id]
    have hcalc : (h.app C.right).hom ≫ S.map σF.hom ≫ γ.inv = G.map ι_r2.hom := by
      dsimp [σF]
      rw [S.map_comp, S.map_comp, Category.assoc, Category.assoc]
      calc (h.app C.right).hom ≫ S.map φIso.inv ≫ S.map (F.map ι_left.hom) ≫ S.map β.hom ≫ γ.inv
          = ((h.app C.right).hom ≫ S.map φIso.inv ≫ (h.app C.left).inv) ≫
              ((h.app C.left).hom ≫ S.map (F.map ι_left.hom) ≫ (h.app a₀).inv) ≫
                ((h.app a₀).hom ≫ S.map β.hom ≫ γ.inv) := by simp [Category.assoc]
        _ = shadow h φIso.inv ≫ shadow h (F.map ι_left.hom) ≫ ψ.hom := rfl
        _ = shadow h φIso.inv ≫ (G.map (U.map ι_left.hom) ≫ ψ.hom) := by rw [shadow_map]
        _ = shadow h φIso.inv ≫ (shadow h C.hom ≫ G.map ι_r2.hom) := by rw [hι_w]
        _ = (shadow h φIso.inv ≫ shadow h C.hom) ≫ G.map ι_r2.hom := (Category.assoc _ _ _).symm
        _ = G.map ι_r2.hom := by rw [hshadow_inv, Category.id_comp]
    calc G.map ι_r2.hom ≫ γ.hom
        = ((h.app C.right).hom ≫ S.map σF.hom ≫ γ.inv) ≫ γ.hom := by rw [hcalc]
      _ = (h.app C.right).hom ≫ S.map σF.hom := by simp [Category.assoc]
  | target =>
    let Z : IsoComma U (Endpoint.target.proj G) :=
      ⟨⟨a₀, ⟨b, U.obj a₀, ψ.inv⟩, 𝟙 (U.obj a₀)⟩, by
        change IsIso (𝟙 (U.obj a₀)); infer_instance⟩
    let C : Comma F F := (kernelComparison h .target).objPreimage Z
    let ι : (kernelComparison h .target).obj C ≅ Z :=
      (kernelComparison h .target).objObjPreimageIso Z
    let ι_right : C.right ≅ a₀ :=
      (Comma.fst _ _).mapIso ((isoCommaProperty _ _).ι.mapIso ι)
    let ι_r1 : U.obj C.left ≅ b :=
      (Comma.fst _ _).mapIso ((Comma.snd _ _).mapIso ((isoCommaProperty _ _).ι.mapIso ι))
    have hι_r2 : (ι.hom.hom.right.right : U.obj C.right ⟶ U.obj a₀) = U.map ι_right.hom := by
      let f : U.obj C.right ⟶ U.obj a₀ := ι.hom.hom.right.right
      have hw : U.map ι_right.hom ≫ 𝟙 (U.obj a₀) = 𝟙 (U.obj C.right) ≫ f := ι.hom.hom.w
      exact (Category.id_comp f).symm.trans (hw.symm.trans (Category.comp_id _))
    have hι_w : G.map ι_r1.hom ≫ ψ.inv = shadow h C.hom ≫ G.map (U.map ι_right.hom) := by
      have hw : G.map ι_r1.hom ≫ ψ.inv =
          shadow h C.hom ≫ G.map (ι.hom.hom.right.right : U.obj C.right ⟶ U.obj a₀) :=
        ι.hom.hom.right.w
      rw [hι_r2] at hw
      exact hw
    have hshadow_iso : IsIso (shadow h C.hom) := by
      have hEq : shadow h C.hom = G.map ι_r1.hom ≫ ψ.inv ≫ G.map (U.map ι_right.inv) := by
        rw [← Category.assoc, hι_w, Category.assoc, ← G.map_comp, ← U.map_comp,
          ι_right.hom_inv_id, U.map_id, G.map_id, Category.comp_id]
      rw [hEq]
      infer_instance
    haveI : IsIso C.hom := isIso_of_shadow_isIso_target h C.hom hshadow_iso
    let φIso : F.obj C.left ≅ F.obj C.right := asIso C.hom
    let σF : F.obj C.left ≅ x := φIso ≪≫ F.mapIso ι_right ≪≫ β
    refine ⟨C.left, ι_r1, σF, ?_⟩
    have hcalc : (h.app C.left).hom ≫ S.map σF.hom ≫ γ.inv = G.map ι_r1.hom := by
      dsimp [σF]
      rw [S.map_comp, S.map_comp, Category.assoc, Category.assoc]
      calc (h.app C.left).hom ≫ S.map φIso.hom ≫ S.map (F.map ι_right.hom) ≫ S.map β.hom ≫ γ.inv
          = ((h.app C.left).hom ≫ S.map φIso.hom ≫ (h.app C.right).inv) ≫
              ((h.app C.right).hom ≫ S.map (F.map ι_right.hom) ≫ (h.app a₀).inv) ≫
                ((h.app a₀).hom ≫ S.map β.hom ≫ γ.inv) := by simp [Category.assoc]
        _ = shadow h C.hom ≫ shadow h (F.map ι_right.hom) ≫ ψ.hom := rfl
        _ = (shadow h C.hom ≫ G.map (U.map ι_right.hom)) ≫ ψ.hom := by
            rw [shadow_map, Category.assoc]
        _ = (G.map ι_r1.hom ≫ ψ.inv) ≫ ψ.hom := by rw [← hι_w]
        _ = G.map ι_r1.hom := by simp [Category.assoc]
    calc G.map ι_r1.hom ≫ γ.hom
        = ((h.app C.left).hom ≫ S.map σF.hom ≫ γ.inv) ≫ γ.hom := by rw [hcalc]
      _ = (h.app C.left).hom ≫ S.map σF.hom := by simp [Category.assoc]

end OneCat

section BiCat

universe u v w

variable {K : Type u} [Bicategory.{w, v} K]

private def comparisonRepresentedObjIso {A B Y : K} {f : A ⟶ Y} {g : B ⟶ Y}
    {upper lower : WeakSquare f g} (q : Comparison upper lower) (T : K) (s : T ⟶ upper.apex) :
    (lower.represented T).obj (s ≫ q.hom) ≅ (upper.represented T).obj s :=
  ObjectProperty.isoMk _ <|
    Comma.isoMk
      ((α_ s q.hom lower.left) ≪≫ Bicategory.whiskerLeftIso s q.leftIso)
      ((α_ s q.hom lower.right) ≪≫ Bicategory.whiskerLeftIso s q.rightIso)
      (by
        have hq : (q.leftIso.hom ▷ f) ≫ upper.cell.hom =
            ((α_ q.hom lower.left f).hom ≫ (q.hom ◁ lower.cell.hom) ≫
              (α_ q.hom lower.right g).inv) ≫ (q.rightIso.hom ▷ g) :=
          q.coneIso.hom.hom.w
        have hsq := congrArg (fun η => s ◁ η) hq
        simp only [Bicategory.whiskerLeft_comp, Category.assoc] at hsq
        change (((α_ s q.hom lower.left).hom ≫ (s ◁ q.leftIso.hom)) ▷ f) ≫
            ((α_ s upper.left f).hom ≫ (s ◁ upper.cell.hom) ≫ (α_ s upper.right g).inv) =
          ((α_ (s ≫ q.hom) lower.left f).hom ≫ ((s ≫ q.hom) ◁ lower.cell.hom) ≫
            (α_ (s ≫ q.hom) lower.right g).inv) ≫
            (((α_ s q.hom lower.right).hom ≫ (s ◁ q.rightIso.hom)) ▷ g)
        rw [Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight]
        rw [Category.assoc, Category.assoc, ← Category.assoc ((s ◁ q.leftIso.hom) ▷ f)]
        rw [Bicategory.associator_naturality_middle]
        rw [Category.assoc, ← Category.assoc (s ◁ (q.leftIso.hom ▷ f))]
        rw [hsq]
        have hpentL :
            ((α_ s q.hom lower.left).hom ▷ f) ≫ (α_ s (q.hom ≫ lower.left) f).hom ≫
              (s ◁ (α_ q.hom lower.left f).hom) =
            (α_ (s ≫ q.hom) lower.left f).hom ≫ (α_ s q.hom (lower.left ≫ f)).hom := by
          simpa [Category.assoc] using (Bicategory.pentagon s q.hom lower.left f).symm
        have hpentR :
            (α_ s q.hom (lower.right ≫ g)).hom ≫ (s ◁ (α_ q.hom lower.right g).inv) =
            (α_ (s ≫ q.hom) lower.right g).inv ≫ ((α_ s q.hom lower.right).hom ▷ g) ≫
              (α_ s (q.hom ≫ lower.right) g).hom := by
          rw [Iso.eq_inv_comp, ← Category.assoc, ← Bicategory.pentagon, Category.assoc,
            Category.assoc]
          simp [← Bicategory.whiskerLeft_comp]
        simp only [Category.assoc]
        calc ((α_ s q.hom lower.left).hom ▷ f) ≫
              (α_ s (q.hom ≫ lower.left) f).hom ≫
              (s ◁ (α_ q.hom lower.left f).hom) ≫
              (s ◁ (q.hom ◁ lower.cell.hom)) ≫
              (s ◁ (α_ q.hom lower.right g).inv) ≫
              (s ◁ (q.rightIso.hom ▷ g)) ≫
              (α_ s upper.right g).inv
            = (((α_ s q.hom lower.left).hom ▷ f) ≫
                (α_ s (q.hom ≫ lower.left) f).hom ≫
                (s ◁ (α_ q.hom lower.left f).hom)) ≫
                (s ◁ (q.hom ◁ lower.cell.hom)) ≫
                (s ◁ (α_ q.hom lower.right g).inv) ≫
                (s ◁ (q.rightIso.hom ▷ g)) ≫
                (α_ s upper.right g).inv := by simp [Category.assoc]
          _ = ((α_ (s ≫ q.hom) lower.left f).hom ≫ (α_ s q.hom (lower.left ≫ f)).hom) ≫
                (s ◁ (q.hom ◁ lower.cell.hom)) ≫
                (s ◁ (α_ q.hom lower.right g).inv) ≫
                (s ◁ (q.rightIso.hom ▷ g)) ≫
                (α_ s upper.right g).inv := by rw [hpentL]
          _ = (α_ (s ≫ q.hom) lower.left f).hom ≫
                ((α_ s q.hom (lower.left ≫ f)).hom ≫ (s ◁ (q.hom ◁ lower.cell.hom))) ≫
                (s ◁ (α_ q.hom lower.right g).inv) ≫
                (s ◁ (q.rightIso.hom ▷ g)) ≫
                (α_ s upper.right g).inv := by simp [Category.assoc]
          _ = (α_ (s ≫ q.hom) lower.left f).hom ≫
                (((s ≫ q.hom) ◁ lower.cell.hom) ≫ (α_ s q.hom (lower.right ≫ g)).hom) ≫
                (s ◁ (α_ q.hom lower.right g).inv) ≫
                (s ◁ (q.rightIso.hom ▷ g)) ≫
                (α_ s upper.right g).inv := by rw [Bicategory.associator_naturality_right]
          _ = (α_ (s ≫ q.hom) lower.left f).hom ≫
                ((s ≫ q.hom) ◁ lower.cell.hom) ≫
                ((α_ s q.hom (lower.right ≫ g)).hom ≫ (s ◁ (α_ q.hom lower.right g).inv)) ≫
                (s ◁ (q.rightIso.hom ▷ g)) ≫
                (α_ s upper.right g).inv := by simp [Category.assoc]
          _ = (α_ (s ≫ q.hom) lower.left f).hom ≫
                ((s ≫ q.hom) ◁ lower.cell.hom) ≫
                ((α_ (s ≫ q.hom) lower.right g).inv ≫ ((α_ s q.hom lower.right).hom ▷ g) ≫
                  (α_ s (q.hom ≫ lower.right) g).hom) ≫
                (s ◁ (q.rightIso.hom ▷ g)) ≫
                (α_ s upper.right g).inv := by rw [hpentR]
          _ = (α_ (s ≫ q.hom) lower.left f).hom ≫
                ((s ≫ q.hom) ◁ lower.cell.hom) ≫
                (α_ (s ≫ q.hom) lower.right g).inv ≫
                ((α_ s q.hom lower.right).hom ▷ g) ≫
                ((α_ s (q.hom ≫ lower.right) g).hom ≫ (s ◁ (q.rightIso.hom ▷ g))) ≫
                (α_ s upper.right g).inv := by simp [Category.assoc]
          _ = (α_ (s ≫ q.hom) lower.left f).hom ≫
                ((s ≫ q.hom) ◁ lower.cell.hom) ≫
                (α_ (s ≫ q.hom) lower.right g).inv ≫
                ((α_ s q.hom lower.right).hom ▷ g) ≫
                (((s ◁ q.rightIso.hom) ▷ g) ≫ (α_ s upper.right g).hom) ≫
                (α_ s upper.right g).inv := by rw [← Bicategory.associator_naturality_middle]
          _ = (α_ (s ≫ q.hom) lower.left f).hom ≫
                ((s ≫ q.hom) ◁ lower.cell.hom) ≫
                (α_ (s ≫ q.hom) lower.right g).inv ≫
                ((α_ s q.hom lower.right).hom ▷ g) ≫
                ((s ◁ q.rightIso.hom) ▷ g) := by simp [Category.assoc])

private def comparisonRepresentedIso {A B Y : K} {f : A ⟶ Y} {g : B ⟶ Y}
    {upper lower : WeakSquare f g} (q : Comparison upper lower) (T : K) :
    Bicategory.postcomp T q.hom ⋙ lower.represented T ≅ upper.represented T :=
  NatIso.ofComponents (comparisonRepresentedObjIso q T) fun {s₁ s₂} η => by
    apply (isoCommaProperty _ _).ι.map_injective
    apply Comma.hom_ext
    · change ((η ▷ q.hom) ▷ lower.left) ≫ (α_ s₂ q.hom lower.left).hom ≫ (s₂ ◁ q.leftIso.hom) =
        ((α_ s₁ q.hom lower.left).hom ≫ (s₁ ◁ q.leftIso.hom)) ≫ (η ▷ upper.left)
      rw [← Category.assoc, Bicategory.associator_naturality_left, Category.assoc,
        Category.assoc, Bicategory.whisker_exchange]
    · change ((η ▷ q.hom) ▷ lower.right) ≫ (α_ s₂ q.hom lower.right).hom ≫ (s₂ ◁ q.rightIso.hom) =
        ((α_ s₁ q.hom lower.right).hom ≫ (s₁ ◁ q.rightIso.hom)) ≫ (η ▷ upper.right)
      rw [← Category.assoc, Bicategory.associator_naturality_left, Category.assoc,
        Category.assoc, Bicategory.whisker_exchange]

private lemma representablyFF_of_kernelComparison {A B Y : K} {f : A ⟶ Y} {g : B ⟶ Y}
    {upper lower : WeakSquare f g} (hlower : lower.IsPullback) (e : Endpoint)
    (hker : ∀ T, (upper.kernelComparisonAt T e).IsEquivalence)
    (q : Comparison upper lower) :
    RepresentablyFF q.hom := by
  intro T
  letI : (lower.represented T).IsEquivalence := hlower T
  letI : (kernelComparison (upper.representedCell T) e).IsEquivalence := hker T
  let iso := comparisonRepresentedIso q T
  have hfull_upper : (upper.represented T).Full :=
    { map_surjective := by
        intro s₁ s₂ m
        let α : (Bicategory.postcomp T upper.left).obj s₁ ⟶
            (Bicategory.postcomp T upper.left).obj s₂ := m.hom.left
        let β : (Bicategory.postcomp T upper.right).obj s₁ ⟶
            (Bicategory.postcomp T upper.right).obj s₂ := m.hom.right
        have hw : (Bicategory.postcomp T f).map α =
            shadow (upper.representedCell T) β := by
          have hmw : (Bicategory.postcomp T f).map α ≫ ((upper.representedCell T).app s₂).hom =
              ((upper.representedCell T).app s₁).hom ≫ (Bicategory.postcomp T g).map β :=
            m.hom.w
          dsimp [shadow]
          rw [← Category.assoc]
          change (Bicategory.postcomp T f).map α =
            (((upper.representedCell T).app s₁).hom ≫ (Bicategory.postcomp T g).map β) ≫
              ((upper.representedCell T).app s₂).inv
          rw [← hmw, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        obtain ⟨η, hU, hF⟩ :=
          full_of_kernelComparison_isEquivalence (upper.representedCell T) e α β hw
        refine ⟨η, ?_⟩
        apply (isoCommaProperty _ _).ι.map_injective
        apply Comma.hom_ext
        · exact hU
        · exact hF }
  have hfaith_upper : (upper.represented T).Faithful :=
    { map_injective := by
        intro s₁ s₂ η₁ η₂ hmap
        have hU : (Bicategory.postcomp T upper.left).map η₁ =
            (Bicategory.postcomp T upper.left).map η₂ :=
          congrArg (fun k => k.hom.left) hmap
        have hF : (Bicategory.postcomp T upper.right).map η₁ =
            (Bicategory.postcomp T upper.right).map η₂ :=
          congrArg (fun k => k.hom.right) hmap
        exact faithful_of_kernelComparison_isEquivalence (upper.representedCell T) e hU hF }
  constructor
  · exact
      { map_surjective := by
          intro s₁ s₂ m
          let m' : (upper.represented T).obj s₁ ⟶ (upper.represented T).obj s₂ :=
            (iso.app s₁).inv ≫ (lower.represented T).map m ≫ (iso.app s₂).hom
          obtain ⟨η, hη⟩ := (upper.represented T).map_surjective m'
          refine ⟨η, ?_⟩
          apply (lower.represented T).map_injective
          have hnat := iso.hom.naturality η
          have h1 : (lower.represented T).map ((Bicategory.postcomp T q.hom).map η) =
              (iso.app s₁).hom ≫ (upper.represented T).map η ≫ (iso.app s₂).inv := by
            change (Bicategory.postcomp T q.hom ⋙ lower.represented T).map η = _
            rw [← Category.assoc, Iso.eq_comp_inv]
            exact hnat
          rw [h1, hη]
          simp [m'] }
  · exact
      { map_injective := by
          intro s₁ s₂ η₁ η₂ hmap
          apply (upper.represented T).map_injective
          have h1 := congrArg (fun k => (iso.app s₁).inv ≫ (lower.represented T).map k ≫
            (iso.app s₂).hom) hmap
          have hnat₁ := iso.hom.naturality η₁
          have hnat₂ := iso.hom.naturality η₂
          have e₁ : (upper.represented T).map η₁ =
              (iso.app s₁).inv ≫ (lower.represented T).map ((Bicategory.postcomp T q.hom).map η₁) ≫
                (iso.app s₂).hom := by
            rw [Iso.eq_inv_comp]
            exact hnat₁.symm
          have e₂ : (upper.represented T).map η₂ =
              (iso.app s₁).inv ≫ (lower.represented T).map ((Bicategory.postcomp T q.hom).map η₂) ≫
                (iso.app s₂).hom := by
            rw [Iso.eq_inv_comp]
            exact hnat₂.symm
          rw [e₁, e₂, h1] }

private lemma eso_of_comp_iso {W P Q : K} {s : W ⟶ P} {q : P ⟶ Q} {w : W ⟶ Q}
    (e : s ≫ q ≅ w) (hw : ESO w) : ESO q := by
  intro C D m hm t b α
  let β : w ≫ b ≅ (s ≫ t) ≫ m :=
    Bicategory.whiskerRightIso e.symm b ≪≫ α_ s q b ≪≫
      Bicategory.whiskerLeftIso s α ≪≫ (α_ s t m).symm
  exact hw m hm (s ≫ t) b β

private lemma eso_of_kernelComparison {A B Y : K} {f : A ⟶ Y} {g : B ⟶ Y}
    {upper lower : WeakSquare f g}
    (hlower : lower.IsPullback) (hwp : HasWeakPullbacks K) (hstab : StableESO (K := K))
    (heso : ESO upper.right) (e : Endpoint)
    (hker : ∀ T, (upper.kernelComparisonAt T e).IsEquivalence)
    (q : Comparison upper lower) :
    ESO q.hom := by
  obtain ⟨W, hW⟩ := hwp upper.right lower.right
  have hWeso : ESO W.right := hstab upper.right lower.right W hW heso
  let T := W.apex
  letI : (lower.represented T).IsEquivalence := hlower T
  letI : (kernelComparison (upper.representedCell T) e).IsEquivalence := hker T
  obtain ⟨s, σU, σF, hw⟩ :=
    lift_iso_of_kernelComparison_isEquivalence (upper.representedCell T) e
      W.left (W.right ≫ lower.left) (W.right ≫ lower.right)
      W.cell ((lower.representedCell T).app W.right)
  let isoU : (upper.represented T).obj s ≅ (lower.represented T).obj W.right :=
    ObjectProperty.isoMk _ (Comma.isoMk σU σF hw)
  let isoFull : (lower.represented T).obj (s ≫ q.hom) ≅ (lower.represented T).obj W.right :=
    comparisonRepresentedObjIso q T s ≪≫ isoU
  let e_sq : s ≫ q.hom ≅ W.right := (lower.represented T).preimageIso isoFull
  exact eso_of_comp_iso e_sq hWeso

private lemma equivalentVia_of_representablyFF_of_eso {P Q : K} (q : P ⟶ Q)
    (hff : RepresentablyFF q) (heso : ESO q) :
    EquivalentVia q := by
  obtain ⟨d, ⟨hd⟩⟩ := heso q hff (𝟙 P) (𝟙 Q) ((ρ_ q) ≪≫ (λ_ q).symm)
  letI : (Bicategory.postcomp P q).Full := (hff P).1
  letI : (Bicategory.postcomp P q).Faithful := (hff P).2
  let iso_qd : (Bicategory.postcomp P q).obj (q ≫ d) ≅ (Bicategory.postcomp P q).obj (𝟙 P) :=
    (α_ q d q) ≪≫ Bicategory.whiskerLeftIso q hd ≪≫ (ρ_ q) ≪≫ (λ_ q).symm
  exact ⟨d, ⟨(Bicategory.postcomp P q).preimageIso iso_qd⟩, ⟨hd⟩⟩

end BiCat

end OMA.P_mo_473203

theorem OMA.solution : type_of% @OMA.S_mo_473203.main := by
  intro K _ A B Y f g upper lower hlower hwp hstab heso hker q
  rcases hker with hsrc | htgt
  · exact OMA.P_mo_473203.equivalentVia_of_representablyFF_of_eso q.hom
      (OMA.P_mo_473203.representablyFF_of_kernelComparison hlower .source hsrc q)
      (OMA.P_mo_473203.eso_of_kernelComparison hlower hwp hstab heso .source hsrc q)
  · exact OMA.P_mo_473203.equivalentVia_of_representablyFF_of_eso q.hom
      (OMA.P_mo_473203.representablyFF_of_kernelComparison hlower .target htgt q)
      (OMA.P_mo_473203.eso_of_kernelComparison hlower hwp hstab heso .target htgt q)
