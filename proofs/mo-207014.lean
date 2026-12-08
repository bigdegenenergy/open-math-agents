import OMAStatements.S_mo_207014

open OMA.S_mo_207014
open CategoryTheory

namespace OMA.P_mo_207014

universe u

abbrev Ch (n : ℕ) := ULift.{u} (Fin n)

lemma thin_ext {A B : Type u} [Preorder A] [Preorder B] {F G : A ⥤ B}
    (h : ∀ x, F.obj x = G.obj x) : F = G :=
  CategoryTheory.Functor.ext h (fun _ _ _ => Subsingleton.elim _ _)

def act {A : Type u} [Preorder A] (S : A ⥤ A) (hS : S ⋙ S = S) : CatE.{u} where
  obj _ := Cat.of A
  map a := if (a : Multiplicative ℕ).toAdd = 0 then 𝟙 _ else S.toCatHom
  map_id _ := rfl
  map_comp a b := by
    change (if (b : Multiplicative ℕ).toAdd + (a : Multiplicative ℕ).toAdd = 0
      then 𝟙 (Cat.of A) else S.toCatHom) = _ 
    by_cases ha : (a : Multiplicative ℕ).toAdd = 0 <;>
      by_cases hb : (b : Multiplicative ℕ).toAdd = 0 <;>
      simp [Nat.add_eq_zero, ha, hb]
    exact Cat.ext hS.symm

def actHom {A B : Type u} [Preorder A] [Preorder B] {S : A ⥤ A} {T : B ⥤ B}
    {hS : S ⋙ S = S} {hT : T ⋙ T = T} (H : A ⥤ B) (h : S ⋙ H = H ⋙ T) :
    act S hS ⟶ act T hT :=
  SingleObj.natTrans H.toCatHom (fun a => by
    change (if a.toAdd = 0 then 𝟙 _ else S.toCatHom) ≫ H.toCatHom =
      H.toCatHom ≫ (if a.toAdd = 0 then 𝟙 _ else T.toCatHom)
    split_ifs
    · simp
    · exact Cat.ext h)

def s3 (x : Ch.{u} 3) : Ch.{u} 3 := ⟨if x.down = 2 then 2 else 0⟩
def l3 (x : Ch.{u} 3) : Ch.{u} 3 := ⟨if x.down = 0 then 0 else 2⟩
def r3 (x : Ch.{u} 3) : Ch.{u} 3 := ⟨if x.down = 2 then 2 else 1⟩

lemma gcL : GaloisConnection l3.{u} s3.{u} := by
  intro ⟨x⟩ ⟨y⟩
  fin_cases x <;> fin_cases y <;> decide

lemma gcR : GaloisConnection s3.{u} r3.{u} := by
  intro ⟨x⟩ ⟨y⟩
  fin_cases x <;> fin_cases y <;> decide

def S3 : Ch.{u} 3 ⥤ Ch.{u} 3 := gcL.monotone_u.functor

def C3 : CatE.{u} := act S3 (thin_ext (by
  intro ⟨x⟩
  fin_cases x <;> rfl))

def S2 : Ch.{u} 2 ⥤ Ch.{u} 2 :=
  (show Monotone (fun _ : Ch.{u} 2 => (⟨0⟩ : Ch.{u} 2)) from fun _ _ _ => le_rfl).functor

def C2 : CatE.{u} := act S2 (thin_ext fun _ => rfl)

def D2 : CatE.{u} := act (𝟭 (Ch.{u} 2)) (thin_ext fun _ => rfl)

def inc (x : Ch.{u} 2) : Ch.{u} 3 := ⟨⟨x.down.val, by have := x.down.isLt; omega⟩⟩
def test (x : Ch.{u} 3) : Ch.{u} 2 := ⟨if x.down = 2 then 1 else 0⟩

lemma incMono : Monotone inc.{u} := by
  intro ⟨x⟩ ⟨y⟩
  fin_cases x <;> fin_cases y <;> decide

lemma testMono : Monotone test.{u} := by
  intro ⟨x⟩ ⟨y⟩
  fin_cases x <;> fin_cases y <;> decide

def j : C2.{u} ⟶ C3.{u} := actHom incMono.functor (thin_ext (by
  intro ⟨x⟩
  fin_cases x <;> rfl))

def p : C3.{u} ⟶ D2.{u} := actHom testMono.functor (thin_ext (by
  intro ⟨x⟩
  fin_cases x <;> rfl))

def q : C3.{u} ⟶ D2.{u} := actHom
  ((show Monotone (fun _ : Ch.{u} 3 => (⟨0⟩ : Ch.{u} 2)) from fun _ _ _ => le_rfl).functor)
  (thin_ext fun _ => rfl)

lemma jpq : j.{u} ≫ p = j ≫ q := by
  apply NatTrans.ext
  funext x
  cases x
  apply Cat.ext
  change incMono.functor ⋙ testMono.functor = incMono.functor ⋙
    (show Monotone (fun _ : Ch.{u} 3 => (⟨0⟩ : Ch.{u} 2)) from fun _ _ _ => le_rfl).functor
  apply thin_ext
  intro ⟨x⟩
  fin_cases x <;> rfl

lemma goodC : bothAdjoints C3.{u} := by
  refine ⟨gcL.monotone_l.functor, gcR.monotone_u.functor, ⟨gcL.adjunction⟩, ⟨gcR.adjunction⟩⟩

lemma goodD : bothAdjoints D2.{u} := by
  exact ⟨𝟭 _, 𝟭 _, ⟨Adjunction.id⟩, ⟨Adjunction.id⟩⟩

lemma bad (v : Ch.{u} 3) : test v = ⟨0⟩ → ¬ ((⟨1⟩ : Ch.{u} 3) ≤ s3 v) := by
  rcases v with ⟨v⟩
  fin_cases v <;> decide

end OMA.P_mo_207014

open OMA.P_mo_207014

set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207014.main) := by
  intro h
  obtain ⟨inst⟩ := h.2
  let I := ObjectProperty.ι bothAdjoints
  letI : Reflective I := inst
  let B : bothAdjoints.FullSubcategory := ⟨C3, goodC⟩
  let D : bothAdjoints.FullSubcategory := ⟨D2, goodD⟩
  let R := (reflector I).obj C2
  let e := (reflectorAdjunction I).unit.app C2
  let U : (C2 ⟶ C3) ≃ (I.obj R ⟶ C3) := unitCompPartialBijectiveAux (i := I) C2 B
  let V : (C2 ⟶ D2) ≃ (I.obj R ⟶ D2) := unitCompPartialBijectiveAux (i := I) C2 D
  let k := U j
  have hk : e ≫ k = j := by
    have hh := unitCompPartialBijectiveAux_symm_apply (i := I) (A := C2) (B := B) k
    exact hh.symm.trans (U.symm_apply_apply j)
  have hkp : k ≫ p = k ≫ q := by
    apply V.symm.injective
    change (unitCompPartialBijectiveAux (i := I) C2 D).symm (k ≫ p) =
      (unitCompPartialBijectiveAux (i := I) C2 D).symm (k ≫ q)
    rw [unitCompPartialBijectiveAux_symm_apply, unitCompPartialBijectiveAux_symm_apply]
    change e ≫ (k ≫ p) = e ≫ (k ≫ q)
    rw [← Category.assoc, ← Category.assoc, hk, jpq]
  let z := SingleObj.star (Multiplicative ℕ)
  let K : underlyingCategory (I.obj R) ⥤ Ch 3 := (k.app z).toFunctor
  let E : Ch 2 ⥤ underlyingCategory (I.obj R) := (e.app z).toFunctor
  have he : K.obj (E.obj ⟨1⟩) = (⟨1⟩ : Ch 3) :=
    congrArg (fun f => (f.app z).toFunctor.obj ⟨1⟩) hk
  have hn (x : underlyingCategory (I.obj R)) : test (K.obj x) = (⟨0⟩ : Ch 2) :=
    congrArg (fun f => (f.app z).toFunctor.obj x) hkp
  have hc (x : underlyingCategory (I.obj R)) :
      K.obj ((chosenEndofunctor (I.obj R)).obj x) = s3 (K.obj x) :=
    congrArg (fun f : underlyingCategory (I.obj R) ⟶ underlyingCategory C3 =>
      f.toFunctor.obj x) (k.naturality (X := z) (Y := z) (Multiplicative.ofAdd (1 : ℕ)))
  obtain ⟨F, G, ⟨a⟩, b⟩ := R.property
  let y := F.obj (E.obj ⟨1⟩)
  have hm := leOfHom (K.map (a.unit.app (E.obj ⟨1⟩)))
  change K.obj (E.obj ⟨1⟩) ≤ K.obj ((chosenEndofunctor (I.obj R)).obj y) at hm
  rw [he, hc] at hm
  exact bad (K.obj y) (hn y) hm
