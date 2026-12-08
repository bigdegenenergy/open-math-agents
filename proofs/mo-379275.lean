import OMAStatements.S_mo_379275

open OMA.S_mo_379275
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

namespace OMA.P_mo_379275

/-- Small additive category of finite free `ℤ`-modules, objects `ℕ`, morphisms `Matrix (Fin m) (Fin n) ℤ`. -/
structure MatFin : Type 0 where
  dim : ℕ

instance : Category.{0} MatFin where
  Hom m n := Matrix (Fin m.dim) (Fin n.dim) ℤ
  id m := (1 : Matrix (Fin m.dim) (Fin m.dim) ℤ)
  comp f g := f * g
  id_comp f := Matrix.one_mul f
  comp_id f := Matrix.mul_one f
  assoc f g h := Matrix.mul_assoc f g h

instance : Preadditive MatFin where
  homGroup m n := inferInstanceAs (AddCommGroup (Matrix (Fin m.dim) (Fin n.dim) ℤ))
  add_comp _ _ _ f f' g := Matrix.add_mul f f' g
  comp_add _ _ _ f g g' := Matrix.mul_add f g g'

lemma isZero_matFin_zero : IsZero (MatFin.mk 0) := by
  rw [IsZero.iff_id_eq_zero]
  exact Matrix.ext fun i _ => Fin.elim0 i

instance : HasZeroObject MatFin :=
  ⟨⟨MatFin.mk 0, isZero_matFin_zero⟩⟩

def matFinBicone (m n : MatFin) : BinaryBicone m n where
  pt := MatFin.mk (m.dim + n.dim)
  fst := Matrix.of fun i j => if i = Fin.castAdd n.dim j then (1 : ℤ) else 0
  snd := Matrix.of fun i j => if i = Fin.natAdd m.dim j then (1 : ℤ) else 0
  inl := Matrix.of fun i j => if Fin.castAdd n.dim i = j then (1 : ℤ) else 0
  inr := Matrix.of fun i j => if Fin.natAdd m.dim i = j then (1 : ℤ) else 0
  inl_fst := by
    refine Matrix.ext fun i j => ?_
    change ∑ k : Fin (m.dim + n.dim),
      (if Fin.castAdd n.dim i = k then (1 : ℤ) else 0) *
      (if k = Fin.castAdd n.dim j then (1 : ℤ) else 0) =
      if i = j then 1 else 0
    rw [Finset.sum_eq_single (Fin.castAdd n.dim i)]
    · simp [Fin.castAdd_inj]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  inl_snd := by
    refine Matrix.ext fun i j => ?_
    change ∑ k : Fin (m.dim + n.dim),
      (if Fin.castAdd n.dim i = k then (1 : ℤ) else 0) *
      (if k = Fin.natAdd m.dim j then (1 : ℤ) else 0) = 0
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : Fin.castAdd n.dim i = k
    · subst h1
      have hne : Fin.castAdd n.dim i ≠ Fin.natAdd m.dim j := by
        intro h
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
      simp [hne]
    · simp [h1]
  inr_fst := by
    refine Matrix.ext fun i j => ?_
    change ∑ k : Fin (m.dim + n.dim),
      (if Fin.natAdd m.dim i = k then (1 : ℤ) else 0) *
      (if k = Fin.castAdd n.dim j then (1 : ℤ) else 0) = 0
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : Fin.natAdd m.dim i = k
    · subst h1
      have hne : Fin.natAdd m.dim i ≠ Fin.castAdd n.dim j := by
        intro h
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
      simp [hne]
    · simp [h1]
  inr_snd := by
    refine Matrix.ext fun i j => ?_
    change ∑ k : Fin (m.dim + n.dim),
      (if Fin.natAdd m.dim i = k then (1 : ℤ) else 0) *
      (if k = Fin.natAdd m.dim j then (1 : ℤ) else 0) =
      if i = j then 1 else 0
    rw [Finset.sum_eq_single (Fin.natAdd m.dim i)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim

instance : HasBinaryBiproducts MatFin :=
  HasBinaryBiproducts.mk fun m n =>
    hasBinaryBiproduct_of_total (matFinBicone m n) (by
      refine Matrix.ext fun (i j : Fin (m.dim + n.dim)) => ?_
      change (∑ k : Fin m.dim,
        (if i = Fin.castAdd n.dim k then (1 : ℤ) else 0) *
        (if Fin.castAdd n.dim k = j then (1 : ℤ) else 0)) +
        (∑ k : Fin n.dim,
        (if i = Fin.natAdd m.dim k then (1 : ℤ) else 0) *
        (if Fin.natAdd m.dim k = j then (1 : ℤ) else 0)) =
        if i = j then 1 else 0
      by_cases hi : i.val < m.dim
      · let i₀ : Fin m.dim := ⟨i.val, hi⟩
        have hi_eq : i = Fin.castAdd n.dim i₀ := by ext; rfl
        have hsum1 : ∑ k : Fin m.dim,
            (if i = Fin.castAdd n.dim k then (1 : ℤ) else 0) *
            (if Fin.castAdd n.dim k = j then (1 : ℤ) else 0) = if i = j then 1 else 0 := by
          rw [Finset.sum_eq_single i₀]
          · simp [hi_eq]
          · intro k _ hk
            have hne : i ≠ Fin.castAdd n.dim k := by
              rw [hi_eq]; exact fun h => hk (Fin.castAdd_injective _ _ h).symm
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hsum2 : ∑ k : Fin n.dim,
            (if i = Fin.natAdd m.dim k then (1 : ℤ) else 0) *
            (if Fin.natAdd m.dim k = j then (1 : ℤ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hne : i ≠ Fin.natAdd m.dim k := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [hne]
        rw [hsum1, hsum2, add_zero]
      · let i₁ : Fin n.dim := ⟨i.val - m.dim, by omega⟩
        have hi_eq : i = Fin.natAdd m.dim i₁ := by ext; dsimp [i₁]; omega
        have hsum1 : ∑ k : Fin m.dim,
            (if i = Fin.castAdd n.dim k then (1 : ℤ) else 0) *
            (if Fin.castAdd n.dim k = j then (1 : ℤ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hne : i ≠ Fin.castAdd n.dim k := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [hne]
        have hsum2 : ∑ k : Fin n.dim,
            (if i = Fin.natAdd m.dim k then (1 : ℤ) else 0) *
            (if Fin.natAdd m.dim k = j then (1 : ℤ) else 0) = if i = j then 1 else 0 := by
          rw [Finset.sum_eq_single i₁]
          · simp [hi_eq]
          · intro k _ hk
            have hne : i ≠ Fin.natAdd m.dim k := by
              rw [hi_eq]; exact fun h => hk (Fin.natAdd_injective _ _ h).symm
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum1, hsum2, zero_add])

abbrev BaseTriCat : Type 0 := HomotopyCategory MatFin (ComplexShape.up ℤ)

def singleComplex : CochainComplex MatFin ℤ where
  X i := if i = 0 then MatFin.mk 1 else MatFin.mk 0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

noncomputable def baseObj : BaseTriCat :=
  (HomotopyCategory.quotient MatFin (ComplexShape.up ℤ)).obj singleComplex

lemma baseObj_id_ne_zero : 𝟙 baseObj ≠ 0 := by
  intro h
  have hmap : (HomotopyCategory.quotient MatFin (ComplexShape.up ℤ)).map (𝟙 singleComplex) =
      (HomotopyCategory.quotient MatFin (ComplexShape.up ℤ)).map 0 := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
    exact h
  have H : Homotopy (𝟙 singleComplex) 0 := HomotopyCategory.homotopyOfEq _ _ hmap
  have h0 := H.comm 0
  have hd1 : dNext (0 : ℤ) H.hom = 0 := by
    unfold dNext
    change (0 : singleComplex.X 0 ⟶ singleComplex.X ((ComplexShape.up ℤ).next 0)) ≫ _ = 0
    exact zero_comp
  have hd2 : prevD (0 : ℤ) H.hom = 0 := by
    unfold prevD
    change _ ≫ (0 : singleComplex.X ((ComplexShape.up ℤ).prev 0) ⟶ singleComplex.X 0) = 0
    exact comp_zero
  simp only [hd1, hd2, add_zero, zero_add] at h0
  have h0' : (1 : Matrix (Fin 1) (Fin 1) ℤ) = 0 := h0
  have hval := congrArg (fun M => M 0 0) h0'
  simp at hval

lemma baseObj_shift_id_ne_zero : 𝟙 ((shiftFunctor BaseTriCat (1 : ℤ)).obj baseObj) ≠ 0 := by
  intro h
  have hz : IsZero ((shiftFunctor BaseTriCat (1 : ℤ)).obj baseObj) :=
    (IsZero.iff_id_eq_zero _).mpr h
  have hz' : IsZero baseObj :=
    IsZero.of_iso ((shiftFunctor BaseTriCat (-1 : ℤ)).map_isZero hz)
      ((shiftEquiv BaseTriCat (1 : ℤ)).unitIso.app baseObj)
  exact baseObj_id_ne_zero ((IsZero.iff_id_eq_zero _).mp hz')

/-- Universe-polymorphic strict lift of a small triangulated category. -/
def LiftCat.{u, v} (D : Type 0) : Type u :=
  ULiftHom.{v} (ULift.{u} D)

namespace LiftCat

universe u v

variable {D : Type 0} [Category.{0} D]

abbrev down (X : LiftCat.{u, v} D) : D :=
  ULift.down (ULiftHom.objDown X)

abbrev mk (X : D) : LiftCat.{u, v} D :=
  ULiftHom.objUp (ULift.up X)

instance : Category.{v} (LiftCat.{u, v} D) where
  Hom X Y := ULift.{v} (X.down ⟶ Y.down)
  id X := ULift.up (𝟙 X.down)
  comp f g := ULift.up (f.down ≫ g.down)
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by cases f; cases g; cases h; simp

def toD : LiftCat.{u, v} D ⥤ D where
  obj X := X.down
  map f := f.down

def ofD : D ⥤ LiftCat.{u, v} D where
  obj X := mk X
  map f := ULift.up f

def toDFullyFaithful : (toD (D := D) : LiftCat.{u, v} D ⥤ D).FullyFaithful where
  preimage f := ULift.up f
  map_preimage _ := rfl
  preimage_map _ := rfl

instance [Preadditive D] : Preadditive (LiftCat.{u, v} D) where
  homGroup X Y :=
    { add := fun f g => ULift.up (f.down + g.down)
      zero := ULift.up 0
      neg := fun f => ULift.up (-f.down)
      sub := fun f g => ULift.up (f.down - g.down)
      nsmul := fun n f => ULift.up (n • f.down)
      zsmul := fun n f => ULift.up (n • f.down)
      add_assoc := fun a b c => ULift.ext _ _ (add_assoc a.down b.down c.down)
      zero_add := fun a => ULift.ext _ _ (zero_add a.down)
      add_zero := fun a => ULift.ext _ _ (add_zero a.down)
      nsmul_zero := fun a => ULift.ext _ _ (zero_nsmul a.down)
      nsmul_succ := fun n a => ULift.ext _ _ (succ_nsmul a.down n)
      zsmul_zero' := fun a => ULift.ext _ _ (zero_zsmul a.down)
      zsmul_succ' := fun n a => ULift.ext _ _ (SubNegMonoid.zsmul_succ' n a.down)
      zsmul_neg' := fun n a => ULift.ext _ _ (SubNegMonoid.zsmul_neg' n a.down)
      neg_add_cancel := fun a => ULift.ext _ _ (neg_add_cancel a.down)
      add_comm := fun a b => ULift.ext _ _ (add_comm a.down b.down)
      sub_eq_add_neg := fun a b => ULift.ext _ _ (sub_eq_add_neg a.down b.down) }
  add_comp _ _ _ f f' g := congrArg ULift.up (Preadditive.add_comp _ _ _ f.down f'.down g.down)
  comp_add _ _ _ f g g' := congrArg ULift.up (Preadditive.comp_add _ _ _ f.down g.down g'.down)

instance [Preadditive D] : (toD (D := D) : LiftCat.{u, v} D ⥤ D).Additive where
  map_add := rfl

instance [Preadditive D] : (ofD (D := D) : D ⥤ LiftCat.{u, v} D).Additive where
  map_add := rfl

instance [HasZeroObject D] : HasZeroObject (LiftCat.{u, v} D) := by
  refine ⟨⟨mk (0 : D), ?_⟩⟩
  have hZ : IsZero (0 : D) := isZero_zero D
  refine ⟨fun Y => ⟨⟨⟨ULift.up (hZ.to_ Y.down)⟩, fun f => ULift.ext _ _ (hZ.eq_of_src _ _)⟩⟩,
    fun Y => ⟨⟨⟨ULift.up (hZ.from_ Y.down)⟩, fun f => ULift.ext _ _ (hZ.eq_of_tgt _ _)⟩⟩⟩

instance [Preadditive D] [HasBinaryBiproducts D] : HasBinaryBiproducts (LiftCat.{u, v} D) :=
  HasBinaryBiproducts.mk fun X Y =>
    hasBinaryBiproduct_of_total
      { pt := mk (X.down ⊞ Y.down)
        fst := ULift.up biprod.fst
        snd := ULift.up biprod.snd
        inl := ULift.up biprod.inl
        inr := ULift.up biprod.inr
        inl_fst := congrArg ULift.up biprod.inl_fst
        inl_snd := congrArg ULift.up biprod.inl_snd
        inr_fst := congrArg ULift.up biprod.inr_fst
        inr_snd := congrArg ULift.up biprod.inr_snd }
      (congrArg ULift.up biprod.total)

noncomputable instance [HasShift D ℤ] : HasShift (LiftCat.{u, v} D) ℤ :=
  (toDFullyFaithful.{u, v} (D := D)).hasShift
    (fun n => toD ⋙ shiftFunctor D n ⋙ ofD) (fun _ => Iso.refl _)

instance [Preadditive D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] (n : ℤ) :
    (shiftFunctor (LiftCat.{u, v} D) n).Additive where
  map_add {_ _ f g} := congrArg ULift.up ((shiftFunctor D n).map_add (f := f.down) (g := g.down))

def mapTri [HasShift D ℤ] (T : Triangle (LiftCat.{u, v} D)) : Triangle D :=
  Triangle.mk T.mor₁.down T.mor₂.down T.mor₃.down

def mapTriIso [HasShift D ℤ] {T₁ T₂ : Triangle (LiftCat.{u, v} D)} (e : T₁ ≅ T₂) :
    mapTri T₁ ≅ mapTri T₂ :=
  Triangle.isoMk _ _
    { hom := e.hom.hom₁.down, inv := e.inv.hom₁.down,
      hom_inv_id := congrArg ULift.down (congrArg TriangleMorphism.hom₁ e.hom_inv_id),
      inv_hom_id := congrArg ULift.down (congrArg TriangleMorphism.hom₁ e.inv_hom_id) }
    { hom := e.hom.hom₂.down, inv := e.inv.hom₂.down,
      hom_inv_id := congrArg ULift.down (congrArg TriangleMorphism.hom₂ e.hom_inv_id),
      inv_hom_id := congrArg ULift.down (congrArg TriangleMorphism.hom₂ e.inv_hom_id) }
    { hom := e.hom.hom₃.down, inv := e.inv.hom₃.down,
      hom_inv_id := congrArg ULift.down (congrArg TriangleMorphism.hom₃ e.hom_inv_id),
      inv_hom_id := congrArg ULift.down (congrArg TriangleMorphism.hom₃ e.inv_hom_id) }
    (congrArg ULift.down e.hom.comm₁)
    (congrArg ULift.down e.hom.comm₂)
    (congrArg ULift.down e.hom.comm₃)

noncomputable instance [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] :
    Pretriangulated (LiftCat.{u, v} D) where
  distinguishedTriangles := { T | mapTri T ∈ distTriang D }
  isomorphic_distinguished T₁ h₁ T₂ e :=
    isomorphic_distinguished _ h₁ _ (mapTriIso e)
  contractible_distinguished X := by
    refine isomorphic_distinguished _ (contractible_distinguished X.down) _ ?_
    exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
      (IsZero.iso (toD.map_isZero (isZero_zero _)) (isZero_zero _))
      (by change 𝟙 X.down ≫ 𝟙 X.down = 𝟙 X.down ≫ 𝟙 X.down; rfl)
      (by change (0 : X.down ⟶ _) ≫ _ = 𝟙 X.down ≫ 0; simp)
      (by change (0 : _ ⟶ _) ≫ _ = _ ≫ 0; erw [zero_comp, comp_zero])
  distinguished_cocone_triangle f := by
    obtain ⟨Z, g, h, mem⟩ := distinguished_cocone_triangle f.down
    exact ⟨mk Z, ULift.up g, (ULift.up h : mk Z ⟶ (shiftFunctor (LiftCat.{u, v} D) (1 : ℤ)).obj _), mem⟩
  rotate_distinguished_triangle T :=
    rotate_distinguished_triangle (mapTri T)
  complete_distinguished_triangle_morphism T₁ T₂ h₁ h₂ a b comm := by
    obtain ⟨c, hc₁, hc₂⟩ := complete_distinguished_triangle_morphism
      (mapTri T₁) (mapTri T₂) h₁ h₂ a.down b.down (congrArg ULift.down comm)
    exact ⟨ULift.up c, congrArg ULift.up hc₁,
      (congrArg ULift.up hc₂ : T₁.mor₃ ≫ (shiftFunctor (LiftCat.{u, v} D) (1 : ℤ)).map a =
        ULift.up c ≫ T₂.mor₃)⟩

noncomputable instance [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] :
    IsTriangulated (LiftCat.{u, v} D) :=
  ⟨fun {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ u₁₂ u₂₃ u₁₃} comm {v₁₂ w₁₂} h₁₂ {v₂₃ w₂₃} h₂₃ {v₁₃ w₁₃} h₁₃ =>
    let w₁₂' : Z₁₂.down ⟶ (shiftFunctor D (1 : ℤ)).obj X₁.down := w₁₂.down
    let w₂₃' : Z₂₃.down ⟶ (shiftFunctor D (1 : ℤ)).obj X₂.down := w₂₃.down
    let w₁₃' : Z₁₃.down ⟶ (shiftFunctor D (1 : ℤ)).obj X₁.down := w₁₃.down
    let h₁₂' : Triangle.mk u₁₂.down v₁₂.down w₁₂' ∈ distTriang D := h₁₂
    let h₂₃' : Triangle.mk u₂₃.down v₂₃.down w₂₃' ∈ distTriang D := h₂₃
    let h₁₃' : Triangle.mk u₁₃.down v₁₃.down w₁₃' ∈ distTriang D := h₁₃
    let oct := Triangulated.someOctahedron (congrArg ULift.down comm) h₁₂' h₂₃' h₁₃'
    ⟨{ m₁ := ULift.up oct.m₁
       m₃ := ULift.up oct.m₃
       comm₁ := congrArg ULift.up oct.comm₁
       comm₂ := congrArg ULift.up oct.comm₂
       comm₃ := congrArg ULift.up oct.comm₃
       comm₄ := congrArg ULift.up oct.comm₄
       mem := oct.mem }⟩⟩

end LiftCat

lemma biproduct_invRotate_distinguished {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (B : C) :
    Triangle.mk (0 : B ⟶ B) (biprod.inl : B ⟶ B ⊞ (shiftFunctor C (1 : ℤ)).obj B)
      biprod.snd ∈ distTriang C := by
  rw [rotate_distinguished_triangle]
  refine isomorphic_distinguished _
    (binaryBiproductTriangle_distinguished B ((shiftFunctor C (1 : ℤ)).obj B)) _ ?_
  exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by erw [Category.comp_id, Category.id_comp]; rfl)
    (by erw [Category.comp_id, Category.id_comp]; rfl)
    (by
      dsimp [binaryBiproductTriangle, Triangle.rotate]
      erw [Functor.map_zero, neg_zero, zero_comp, comp_zero])

lemma counterexample {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [IsTriangulated C]
    (A : C) (hA : 𝟙 ((shiftFunctor C (1 : ℤ)).obj A) ≠ 0) :
    ¬ (let S := shiftFunctor C (1 : ℤ)
       let Δ : Set (Triangle C) := distinguishedTriangles
       ∀ (X : Fin 3 → Fin 3 → C)
         (h₁ : ∀ i, X i 0 ⟶ X i 1)
         (h₂ : ∀ i, X i 1 ⟶ X i 2)
         (h₃ : ∀ i, X i 2 ⟶ S.obj (X i 0))
         (v₁ : ∀ j, X 0 j ⟶ X 1 j)
         (v₂ : ∀ j, X 1 j ⟶ X 2 j)
         (v₃ : ∀ j, X 2 j ⟶ S.obj (X 0 j)),
         (h₁ 0 ≫ v₁ 1 = v₁ 0 ≫ h₁ 1) →
         (h₂ 0 ≫ v₁ 2 = v₁ 1 ≫ h₂ 1) →
         (h₃ 0 ≫ S.map (v₁ 0) = v₁ 2 ≫ h₃ 1) →
         (h₁ 1 ≫ v₂ 1 = v₂ 0 ≫ h₁ 2) →
         (h₂ 1 ≫ v₂ 2 = v₂ 1 ≫ h₂ 2) →
         (h₃ 1 ≫ S.map (v₂ 0) = v₂ 2 ≫ h₃ 2) →
         (h₁ 2 ≫ v₃ 1 = v₃ 0 ≫ S.map (h₁ 0)) →
         (h₂ 2 ≫ v₃ 2 = v₃ 1 ≫ S.map (h₂ 0)) →
         (h₃ 2 ≫ S.map (v₃ 0) = -(v₃ 2 ≫ S.map (h₃ 0))) →
         (∀ j : Fin 3, Δ (Triangle.mk (v₁ j) (v₂ j) (v₃ j))) →
         ∀ i : Fin 3,
           (∀ k : Fin 3, k ≠ i → Δ (Triangle.mk (h₁ k) (h₂ k) (h₃ k))) →
           Δ (Triangle.mk (h₁ i) (h₂ i) (h₃ i))) := by
  intro H
  let S := shiftFunctor C (1 : ℤ)
  let B : C := S.obj A
  let SB : C := S.obj B
  let X : Fin 3 → Fin 3 → C := fun i j =>
    match i, j with
    | 0, 0 => A
    | 0, 1 => 0
    | 0, 2 => B
    | 1, 0 => 0
    | 1, 1 => B
    | 1, 2 => B
    | 2, 0 => B
    | 2, 1 => B
    | 2, 2 => B ⊞ SB
  let h₁ : ∀ i, X i 0 ⟶ X i 1 := fun i =>
    match i with
    | 0 => 0
    | 1 => 0
    | 2 => 𝟙 B
  let h₂ : ∀ i, X i 1 ⟶ X i 2 := fun i =>
    match i with
    | 0 => 0
    | 1 => 𝟙 B
    | 2 => biprod.inl
  let h₃ : ∀ i, X i 2 ⟶ S.obj (X i 0) := fun i =>
    match i with
    | 0 => 𝟙 B
    | 1 => 0
    | 2 => -biprod.snd
  let v₁ : ∀ j, X 0 j ⟶ X 1 j := fun j =>
    match j with
    | 0 => 0
    | 1 => 0
    | 2 => 0
  let v₂ : ∀ j, X 1 j ⟶ X 2 j := fun j =>
    match j with
    | 0 => 0
    | 1 => 𝟙 B
    | 2 => biprod.inl
  let v₃ : ∀ j, X 2 j ⟶ S.obj (X 0 j) := fun j =>
    match j with
    | 0 => 𝟙 B
    | 1 => 0
    | 2 => biprod.snd
  have hrow2 : Triangle.mk (h₁ 2) (h₂ 2) (h₃ 2) ∈ distTriang C :=
    H X h₁ h₂ h₃ v₁ v₂ v₃
      (by simp [h₁, v₁])
      (by simp [h₂, v₁])
      (by simp [h₃, v₁])
      (by simp [h₁, v₂])
      (by simp [h₂, v₂]; rfl)
      (by simp [h₃, v₂]; exact biprod.inl_snd)
      (by simp [h₁, v₃])
      (by simp [h₂, v₃]; exact biprod.inl_snd)
      (by simp [h₃, v₃])
      (fun j => by
        fin_cases j
        · exact contractible_distinguished₂ A
        · exact contractible_distinguished₁ B
        · exact biproduct_invRotate_distinguished B)
      2
      (fun k hk => by
        fin_cases k
        · exact contractible_distinguished₂ A
        · exact contractible_distinguished₁ B
        · exact (hk rfl).elim)
  have hcomp : h₁ 2 ≫ h₂ 2 = 0 := comp_distTriang_mor_zero₁₂ _ hrow2
  have hinl : (biprod.inl : B ⟶ B ⊞ SB) = 0 := by simpa [h₁, h₂] using hcomp
  have hid : 𝟙 B = 0 := by
    calc 𝟙 B = (biprod.inl : B ⟶ B ⊞ SB) ≫ biprod.fst := biprod.inl_fst.symm
      _ = 0 ≫ biprod.fst := by rw [hinl]
      _ = 0 := zero_comp
  exact hA hid

end OMA.P_mo_379275

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379275.main) := by
  intro hmain
  exact OMA.P_mo_379275.counterexample
    (C := OMA.P_mo_379275.LiftCat OMA.P_mo_379275.BaseTriCat)
    (OMA.P_mo_379275.LiftCat.mk OMA.P_mo_379275.baseObj)
    (fun h => by
      have h' := congrArg (OMA.P_mo_379275.LiftCat.toD (D := OMA.P_mo_379275.BaseTriCat)).map h
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero] at h'
      exact OMA.P_mo_379275.baseObj_shift_id_ne_zero h')
    (hmain (OMA.P_mo_379275.LiftCat OMA.P_mo_379275.BaseTriCat))
