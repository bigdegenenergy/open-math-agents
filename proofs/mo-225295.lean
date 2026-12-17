import OMAStatements.S_mo_225295
import Mathlib

open OMA.S_mo_225295

namespace OMA.P_mo_225295

instance instACG (A : AbGroup) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  nsmul := A.nsmul
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ x => A.add_comm x _
  zsmul := A.zsmul
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ x => A.add_comm x _
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm

theorem zero_def (A : AbGroup) : A.zero = (0 : A.Carrier) := rfl
theorem add_def (A : AbGroup) (x y : A.Carrier) : A.add x y = x + y := rfl
theorem zsmul_def (A : AbGroup) (k : ℤ) (x : A.Carrier) : A.zsmul k x = k • x := rfl

section Basic
variable {A B : AbGroup}

theorem hom_add (φ : AbHom A B) (x y : A.Carrier) : φ.fn (x + y) = φ.fn x + φ.fn y :=
  φ.map_add x y
theorem hom_zero (φ : AbHom A B) : φ.fn 0 = 0 := φ.map_zero
theorem hom_neg (φ : AbHom A B) (x : A.Carrier) : φ.fn (-x) = -φ.fn x := φ.map_neg x
end Basic

section Casts
variable {F : Int → AbGroup}

theorem dCast_add {i j : Int} (h : i = j) (x y : (F i).Carrier) :
    dCast (F := F) h (x + y) = dCast h x + dCast h y := by subst h; rfl
theorem dCast_zero {i j : Int} (h : i = j) : dCast (F := F) h 0 = 0 := by subst h; rfl
theorem dCast_neg {i j : Int} (h : i = j) (x : (F i).Carrier) :
    dCast (F := F) h (-x) = -dCast h x := by subst h; rfl
theorem dCast_zsmul {i j : Int} (h : i = j) (k : ℤ) (x : (F i).Carrier) :
    dCast (F := F) h (k • x) = k • dCast h x := by subst h; rfl
theorem dCast_dCast {i j k : Int} (h1 : i = j) (h2 : j = k) (x : (F i).Carrier) :
    dCast (F := F) h2 (dCast h1 x) = dCast (h1.trans h2) x := by subst h1; subst h2; rfl
theorem sig_eq {i j : Int} (h : i = j) (x : (F i).Carrier) (y : (F j).Carrier)
    (e : dCast (F := F) h x = y) : (⟨i, x⟩ : Σ k, (F k).Carrier) = ⟨j, y⟩ := by
  subst h; subst e; rfl
theorem sig_cast {i j : Int} (h : i = j) (x : (F i).Carrier) :
    (⟨j, dCast (F := F) h x⟩ : Σ k, (F k).Carrier) = ⟨i, x⟩ := by subst h; rfl
theorem eq_of_sig {i j : Int} (h : j = i) (x : (F i).Carrier) (y : (F j).Carrier)
    (e : (⟨i, x⟩ : Σ k, (F k).Carrier) = ⟨j, y⟩) : x = dCast (F := F) h y := by
  subst h; exact eq_of_heq (Sigma.mk.inj e).2
end Casts

theorem d_dCast (C : ChZ) {i j : Int} (h : i = j) (y : (C.deg i).Carrier) :
    (C.d j).fn (dCast (F := C.deg) h y) =
      dCast (F := C.deg) (congrArg (· + 1) h) ((C.d i).fn y) := by subst h; rfl

theorem cob_intro (C : ChZ) (m : Int) (y : (C.deg m).Carrier) :
    IsCoboundary C (m + 1) ((C.d m).fn y) := by
  refine ⟨dCast (F := C.deg) (show m = m + 1 - 1 by omega) y, ?_⟩
  rw [d_dCast, dCast_dCast]; rfl

theorem cob_zero (C : ChZ) (n : Int) : IsCoboundary C n 0 :=
  ⟨0, by rw [hom_zero, dCast_zero]⟩
theorem cob_add (C : ChZ) (n : Int) {x y : (C.deg n).Carrier} :
    IsCoboundary C n x → IsCoboundary C n y → IsCoboundary C n (x + y) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  exact ⟨a + b, by rw [hom_add, dCast_add, ha, hb]⟩
theorem cob_neg (C : ChZ) (n : Int) {x : (C.deg n).Carrier} :
    IsCoboundary C n x → IsCoboundary C n (-x) := by
  rintro ⟨a, ha⟩
  exact ⟨-a, by rw [hom_neg, dCast_neg, ha]⟩

def cobG (C : ChZ) (n : Int) : AddSubgroup (C.deg n).Carrier where
  carrier := {x | IsCoboundary C n x}
  add_mem' := fun ha hb => cob_add C n ha hb
  zero_mem' := cob_zero C n
  neg_mem' := fun ha => cob_neg C n ha

def CobS (C : ChZ) (z : Σ k : Int, (C.deg k).Carrier) : Prop := IsCoboundary C z.1 z.2

theorem signZ_cases (k : Int) : signZ k = 1 ∨ signZ k = -1 := by
  unfold signZ; split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem cohom_of_sign (C : ChZ) (n : Int) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (x D : (C.deg n).Carrier) (e : x = s • D) (h2 : IsCoboundary C n ((2 : ℤ) • D)) :
    CohomEq C n x D := by
  show x - D ∈ cobG C n
  rcases hs with rfl | rfl
  · rw [e, one_zsmul, sub_self]; exact zero_mem _
  · rw [e, neg_one_zsmul, show -D - D = -((2 : ℤ) • D) by rw [two_zsmul]; abel]
    exact neg_mem (show (2 : ℤ) • D ∈ cobG C n from h2)

theorem mem_of_parts {G : Type} [AddCommGroup G] (S : AddSubgroup G) (t2 t1 i : G)
    (ha : t2 - (t1 + t1) ∈ S) (hb : t1 - i ∈ S) (hc : (2 : ℤ) • i ∈ S) : t2 ∈ S := by
  have := add_mem (add_mem (add_mem ha hb) hb) hc
  rwa [two_zsmul, show t2 - (t1 + t1) + (t1 - i) + (t1 - i) + (i + i) = t2 by abel] at this

theorem mem_of_parts2 {G : Type} [AddCommGroup G] (S : AddSubgroup G) (ts tab tba c : G)
    (h1 : ts - (tab - tba) ∈ S) (h2 : tab - c ∈ S) (h3 : tba - c ∈ S) : ts ∈ S := by
  have := sub_mem (add_mem h1 h2) h3
  rwa [show ts - (tab - tba) + (tab - c) - (tba - c) = ts by abel] at this

section DG
variable (C : DGCat)

def compLA {X Y Z : C.Obj} (p q : Int) (f : ((C.Hom X Y).deg q).Carrier) :
    ((C.Hom Y Z).deg p).Carrier →+ ((C.Hom X Z).deg (p + q)).Carrier where
  toFun g := C.comp p q g f
  map_zero' := C.comp_zero_left p q f
  map_add' g1 g2 := C.comp_add_left p q g1 g2 f

def compRA {X Y Z : C.Obj} (p q : Int) (g : ((C.Hom Y Z).deg p).Carrier) :
    ((C.Hom X Y).deg q).Carrier →+ ((C.Hom X Z).deg (p + q)).Carrier where
  toFun f := C.comp p q g f
  map_zero' := C.comp_zero_right p q g
  map_add' f1 f2 := C.comp_add_right p q g f1 f2

theorem comp_zsmul_left {X Y Z : C.Obj} (p q : Int) (k : ℤ) (g : ((C.Hom Y Z).deg p).Carrier)
    (f : ((C.Hom X Y).deg q).Carrier) : C.comp p q (k • g) f = k • C.comp p q g f :=
  map_zsmul (compLA C p q f) k g

theorem comp_zsmul_right {X Y Z : C.Obj} (p q : Int) (k : ℤ) (g : ((C.Hom Y Z).deg p).Carrier)
    (f : ((C.Hom X Y).deg q).Carrier) : C.comp p q g (k • f) = k • C.comp p q g f :=
  map_zsmul (compRA C p q g) k f

theorem comp_neg_right' {X Y Z : C.Obj} (p q : Int) (g : ((C.Hom Y Z).deg p).Carrier)
    (f : ((C.Hom X Y).deg q).Carrier) : C.comp p q g (-f) = -C.comp p q g f :=
  C.comp_neg_right p q g f

theorem comp_zero_left' {X Y Z : C.Obj} (p q : Int) (f : ((C.Hom X Y).deg q).Carrier) :
    C.comp (Z := Z) p q 0 f = 0 := C.comp_zero_left p q f

theorem comp_zero_right' {X Y Z : C.Obj} (p q : Int) (g : ((C.Hom Y Z).deg p).Carrier) :
    C.comp (X := X) p q g 0 = 0 := C.comp_zero_right p q g

theorem cocycle_comp {X Y Z : C.Obj} (p q : Int) (g : ((C.Hom Y Z).deg p).Carrier)
    (f : ((C.Hom X Y).deg q).Carrier) (hg : IsCocycle (C.Hom Y Z) p g)
    (hf : IsCocycle (C.Hom X Y) q f) : IsCocycle (C.Hom X Z) (p + q) (C.comp p q g f) := by
  unfold IsCocycle at *
  rw [C.d_comp, hg, hf]
  simp only [zero_def, add_def, zsmul_def, comp_zero_left', comp_zero_right', zsmul_zero,
    dCast_zero, add_zero]

end DG

abbrev GH (C : DGCat) (A B : C.Obj) := Σ k : Int, ((C.Hom A B).deg k).Carrier

def cmp {C : DGCat} {A B D : C.Obj} (g : GH C B D) (f : GH C A B) : GH C A D :=
  ⟨g.1 + f.1, C.comp g.1 f.1 g.2 f.2⟩

def sm {C : DGCat} {A B : C.Obj} (s : ℤ) (x : GH C A B) : GH C A B := ⟨x.1, s • x.2⟩

theorem cmp_assoc {C : DGCat} {W X Y Z : C.Obj} (h : GH C Y Z) (g : GH C X Y) (f : GH C W X) :
    cmp (cmp h g) f = cmp h (cmp g f) :=
  sig_eq (Int.add_assoc h.1 g.1 f.1) _ _ (C.comp_assoc h.1 g.1 f.1 h.2 g.2 f.2)

theorem cmp_id {C : DGCat} {A B : C.Obj} (f : GH C A B) : cmp f ⟨0, C.id A⟩ = f :=
  sig_eq (Int.add_zero f.1) _ _ (C.comp_id f.1 f.2)

theorem id_cmp {C : DGCat} {A B : C.Obj} (f : GH C A B) : cmp ⟨0, C.id B⟩ f = f :=
  sig_eq (Int.zero_add f.1) _ _ (C.id_comp f.1 f.2)

theorem cmp_sm_left {C : DGCat} {A B D : C.Obj} (s : ℤ) (g : GH C B D) (f : GH C A B) :
    cmp (sm s g) f = sm s (cmp g f) :=
  congrArg (fun z => (⟨g.1 + f.1, z⟩ : GH C A D)) (comp_zsmul_left C g.1 f.1 s g.2 f.2)

theorem cmp_sm_right {C : DGCat} {A B D : C.Obj} (s : ℤ) (g : GH C B D) (f : GH C A B) :
    cmp g (sm s f) = sm s (cmp g f) :=
  congrArg (fun z => (⟨g.1 + f.1, z⟩ : GH C A D)) (comp_zsmul_right C g.1 f.1 s g.2 f.2)

theorem sm_sign {C : DGCat} {A B : C.Obj} (k : Int) (x : GH C A B) :
    sm (signZ k) (sm (signZ k) x) = x := by
  rcases signZ_cases k with h | h <;> rw [h] <;> unfold sm
  · rw [one_zsmul, one_zsmul]
  · rw [neg_one_zsmul, neg_one_zsmul, neg_neg]

theorem sm_one {C : DGCat} {A B : C.Obj} (x : GH C A B) : sm 1 x = x := by
  unfold sm; rw [one_zsmul]

section Mon
variable (M : DGMonCat)

def ten {X X' Y Y' : M.toDGCat.Obj} (f : GH M.toDGCat X X') (g : GH M.toDGCat Y Y') :
    GH M.toDGCat (M.tensorObj X Y) (M.tensorObj X' Y') :=
  ⟨f.1 + g.1, M.tensorHom f.1 g.1 f.2 g.2⟩

theorem ten_cmp {X X' X'' Y Y' Y'' : M.toDGCat.Obj} (f' : GH M.toDGCat X' X'')
    (g' : GH M.toDGCat Y' Y'') (f : GH M.toDGCat X X') (g : GH M.toDGCat Y Y') :
    cmp (ten M f' g') (ten M f g) = sm (signZ (g'.1 * f.1)) (ten M (cmp f' f) (cmp g' g)) :=
  sig_eq _ _ _ (M.interchange f'.1 g'.1 f.1 g.1 f'.2 g'.2 f.2 g.2)

abbrev I : GH M.toDGCat (M.tensorObj M.unit M.unit) M.unit := ⟨0, M.unitIso⟩
abbrev J : GH M.toDGCat M.unit (M.tensorObj M.unit M.unit) := ⟨0, M.unitIsoInv⟩
abbrev EU : GH M.toDGCat M.unit M.unit := ⟨0, M.toDGCat.id M.unit⟩

theorem cmp_EU (f : GH M.toDGCat M.unit M.unit) : cmp f (EU M) = f := cmp_id f
theorem EU_cmp (f : GH M.toDGCat M.unit M.unit) : cmp (EU M) f = f := id_cmp f

theorem JI : cmp (J M) (I M) = ⟨0, M.toDGCat.id (M.tensorObj M.unit M.unit)⟩ :=
  sig_eq _ _ _ M.unit_iso_inv_comp

theorem JI_left {A : M.toDGCat.Obj} (z : GH M.toDGCat A (M.tensorObj M.unit M.unit)) :
    cmp (J M) (cmp (I M) z) = z := by
  rw [← cmp_assoc, JI, id_cmp]

def W (x : GH M.toDGCat (M.tensorObj M.unit M.unit) (M.tensorObj M.unit M.unit)) :
    GH M.toDGCat M.unit M.unit := cmp (cmp (I M) x) (J M)

theorem unitL (f : GH M.toDGCat M.unit M.unit) : W M (ten M f (EU M)) = f :=
  sig_eq _ _ _ (M.unit_left_conj f.1 f.2)

theorem unitR (g : GH M.toDGCat M.unit M.unit) : W M (ten M (EU M) g) = g :=
  sig_eq _ _ _ (M.unit_right_conj g.1 g.2)

theorem W_mul (x y : GH M.toDGCat (M.tensorObj M.unit M.unit) (M.tensorObj M.unit M.unit)) :
    cmp (W M x) (W M y) = W M (cmp x y) := by
  simp only [W, cmp_assoc, JI_left]

theorem W_sm (s : ℤ)
    (x : GH M.toDGCat (M.tensorObj M.unit M.unit) (M.tensorObj M.unit M.unit)) :
    W M (sm s x) = sm s (W M x) := by
  simp only [W, cmp_sm_right, cmp_sm_left]

theorem EH (F G : GH M.toDGCat M.unit M.unit) :
    cmp F G = sm (signZ (F.1 * G.1)) (cmp G F) := by
  have h1 : cmp F G = W M (ten M F G) := by
    calc cmp F G = cmp (W M (ten M F (EU M))) (W M (ten M (EU M) G)) := by rw [unitL, unitR]
      _ = W M (cmp (ten M F (EU M)) (ten M (EU M) G)) := W_mul M _ _
      _ = W M (ten M F G) := by
        rw [ten_cmp, cmp_EU, EU_cmp]
        have : signZ ((EU M).1 * (EU M).1) = 1 := rfl
        rw [this, sm_one]
  have h2 : cmp G F = sm (signZ (G.1 * F.1)) (W M (ten M F G)) := by
    calc cmp G F = cmp (W M (ten M (EU M) G)) (W M (ten M F (EU M))) := by rw [unitL, unitR]
      _ = W M (cmp (ten M (EU M) G) (ten M F (EU M))) := W_mul M _ _
      _ = W M (sm (signZ (G.1 * F.1)) (ten M F G)) := by rw [ten_cmp, EU_cmp, cmp_EU]
      _ = sm (signZ (G.1 * F.1)) (W M (ten M F G)) := W_sm M _ _
  rw [h2, Int.mul_comm F.1 G.1, sm_sign, h1]

theorem part2 (p q : Int) (f : ((M.toDGCat.Hom M.unit M.unit).deg p).Carrier)
    (g : ((M.toDGCat.Hom M.unit M.unit).deg q).Carrier) :
    M.toDGCat.comp p q f g =
      ((M.toDGCat.Hom M.unit M.unit).deg (p + q)).zsmul (signZ (p * q))
        (dCast (F := (M.toDGCat.Hom M.unit M.unit).deg) (Int.add_comm q p)
          (M.toDGCat.comp q p g f)) :=
  (eq_of_sig (Int.add_comm q p) _ _ (EH M ⟨p, f⟩ ⟨q, g⟩)).trans (dCast_zsmul _ _ _)

end Mon

theorem two_cob (C : DGCat) (U : C.Obj)
    (hc : IsCoboundary (C.Hom U U) 0 (((C.Hom U U).deg 0).zsmul 2 (C.id U)))
    (k : Int) (x : ((C.Hom U U).deg k).Carrier) (hx : IsCocycle (C.Hom U U) k x) :
    IsCoboundary (C.Hom U U) k ((2 : ℤ) • x) := by
  obtain ⟨h, hh⟩ := hc
  have key := cob_intro (C.Hom U U) (0 - 1 + k) (C.comp (0 - 1) k h x)
  rw [C.d_comp] at key
  unfold IsCocycle at hx
  rw [hx] at key
  simp only [zero_def, add_def, zsmul_def, comp_zero_right', zsmul_zero, dCast_zero,
    add_zero] at key
  have key2 : CobS (C.Hom U U) ⟨0 - 1 + k + 1, dCast (F := (C.Hom U U).deg)
      (Int.add_right_comm (0 - 1) 1 k)
      (C.comp (0 - 1 + 1) k (((C.Hom U U).d (0 - 1)).fn h) x)⟩ := key
  rw [sig_cast] at key2
  have e1 : (⟨0 - 1 + 1, ((C.Hom U U).d (0 - 1)).fn h⟩ : GH C U U) = sm 2 ⟨0, C.id U⟩ :=
    sig_eq _ _ _ hh
  have e2 : (⟨0 - 1 + 1 + k, C.comp (0 - 1 + 1) k (((C.Hom U U).d (0 - 1)).fn h) x⟩ : GH C U U)
      = cmp ⟨0 - 1 + 1, ((C.Hom U U).d (0 - 1)).fn h⟩ ⟨k, x⟩ := rfl
  rw [e2, e1, cmp_sm_left, id_cmp] at key2
  exact key2

theorem part3 (M : DGMonCat)
    (hc : IsCoboundary (M.toDGCat.Hom M.unit M.unit) 0
      (((M.toDGCat.Hom M.unit M.unit).deg 0).zsmul 2 (M.toDGCat.id M.unit)))
    (p q : Int) (f : ((M.toDGCat.Hom M.unit M.unit).deg p).Carrier)
    (g : ((M.toDGCat.Hom M.unit M.unit).deg q).Carrier)
    (hf : IsCocycle (M.toDGCat.Hom M.unit M.unit) p f)
    (hg : IsCocycle (M.toDGCat.Hom M.unit M.unit) q g) :
    CohomEq (M.toDGCat.Hom M.unit M.unit) (p + q) (M.toDGCat.comp p q f g)
      (dCast (F := (M.toDGCat.Hom M.unit M.unit).deg) (Int.add_comm q p)
        (M.toDGCat.comp q p g f)) := by
  have hDc : IsCocycle (M.toDGCat.Hom M.unit M.unit) (p + q)
      (dCast (F := (M.toDGCat.Hom M.unit M.unit).deg) (Int.add_comm q p)
        (M.toDGCat.comp q p g f)) := by
    have hc2 := cocycle_comp M.toDGCat q p g f hg hf
    unfold IsCocycle at hc2 ⊢
    rw [d_dCast, hc2]
    simp only [zero_def, dCast_zero]
  exact cohom_of_sign _ _ _ (signZ_cases (p * q)) _ _ (part2 M p q f g)
    (two_cob M.toDGCat M.unit hc _ _ hDc)

theorem part1 (C : DGCat) (X : C.Obj) (n : Int)
    (cone : DGConeData C (((C.Hom X X).deg 0).zsmul n (C.id X))) :
    IsCoboundary (C.Hom cone.coneObj cone.coneObj) 0
      (((C.Hom cone.coneObj cone.coneObj).deg 0).zsmul n (C.id cone.coneObj)) := by
  refine ⟨C.comp (-1) 0 cone.sInc cone.proj, ?_⟩
  have hdc : ((C.Hom cone.coneObj cone.coneObj).d (-1 + 0)).fn
        (C.comp (-1) 0 cone.sInc cone.proj) =
      @id ((C.Hom cone.coneObj cone.coneObj).deg 0).Carrier
        (C.comp 0 0 (((C.Hom X cone.coneObj).d (-1)).fn cone.sInc) cone.proj) +
      signZ (-1) • @id ((C.Hom cone.coneObj cone.coneObj).deg 0).Carrier
        (C.comp (-1) 1 cone.sInc (((C.Hom cone.coneObj X).d 0).fn cone.proj)) :=
    C.d_comp (-1) 0 cone.sInc cone.proj
  have hs : ((C.Hom X cone.coneObj).d (-1)).fn cone.sInc =
      (C.comp 0 0 cone.inc (n • C.id X) : ((C.Hom X cone.coneObj).deg 0).Carrier) :=
    cone.d_sInc
  have hp : ((C.Hom cone.coneObj X).d 0).fn cone.proj =
      -(C.comp 0 1 (n • C.id X) cone.sProj : ((C.Hom cone.coneObj X).deg 1).Carrier) :=
    cone.d_proj
  have hci : (C.comp 0 0 cone.inc (C.id X) : ((C.Hom X cone.coneObj).deg 0).Carrier) =
      cone.inc := C.comp_id 0 cone.inc
  have hic : (C.comp 0 1 (C.id X) cone.sProj : ((C.Hom cone.coneObj X).deg 1).Carrier) =
      cone.sProj := C.id_comp 1 cone.sProj
  have hdec : @id ((C.Hom cone.coneObj cone.coneObj).deg 0).Carrier
        (C.comp 0 0 cone.inc cone.proj) +
      @id ((C.Hom cone.coneObj cone.coneObj).deg 0).Carrier
        (C.comp (-1) 1 cone.sInc cone.sProj) =
      C.id cone.coneObj := cone.decomp_id
  rw [hs, hp] at hdc
  erw [comp_zsmul_right, hci, comp_zsmul_left, comp_neg_right', comp_zsmul_left, hic,
    comp_zsmul_right] at hdc
  rw [show signZ (-1) = -1 from rfl, neg_one_zsmul] at hdc
  simp only [id] at hdc hdec
  rw [neg_neg] at hdc
  show ((C.Hom cone.coneObj cone.coneObj).d (-1 + 0)).fn (C.comp (-1) 0 cone.sInc cone.proj) =
    n • C.id cone.coneObj
  rw [hdc, ← hdec]
  exact (zsmul_add _ _ _).symm

theorem part5a (C : DGCat) (X : C.Obj)
    (cone : DGConeData C (((C.Hom X X).deg 0).zsmul 2 (C.id X))) :
    ¬ Nonempty (GradedRingEmbedCohom C cone.coneObj zmod4GradedRing) := by
  rintro ⟨E⟩
  have hc : (2 : ℤ) • C.id cone.coneObj ∈ cobG (C.Hom cone.coneObj cone.coneObj) 0 :=
    part1 C X 2 cone
  have ha : E.toZ 0 ((zmod4GradedRing.deg 0).add zmod4GradedRing.one zmod4GradedRing.one) -
      (E.toZ 0 zmod4GradedRing.one + E.toZ 0 zmod4GradedRing.one) ∈
      cobG (C.Hom cone.coneObj cone.coneObj) 0 := E.map_add 0 _ _
  have hb : E.toZ 0 zmod4GradedRing.one - C.id cone.coneObj ∈
      cobG (C.Hom cone.coneObj cone.coneObj) 0 := E.map_one
  have hz := E.reflect_coboundary 0 _ (mem_of_parts _ _ _ _ ha hb hc)
  exact absurd (show (2 : ℕ) = 0 from congrArg (fun z => z.1.val) hz) (by decide)

def matA (n : Nat) : ((mat2MoravaRing n).deg 0).Carrier :=
  ⟨((true, true), (false, true)), Or.inl (Int.zero_emod _)⟩
def matB (n : Nat) : ((mat2MoravaRing n).deg 0).Carrier :=
  ⟨((true, false), (true, true)), Or.inl (Int.zero_emod _)⟩

theorem part5b (n : Nat) (M : DGMonCat) :
    ¬ Nonempty (GradedRingEmbedCohom M.toDGCat M.unit (mat2MoravaRing n)) := by
  rintro ⟨E⟩
  have hs : signZ (0 * 0) = 1 := rfl
  have hcomm : M.toDGCat.comp 0 0 (E.toZ 0 (matA n)) (E.toZ 0 (matB n)) =
      M.toDGCat.comp 0 0 (E.toZ 0 (matB n)) (E.toZ 0 (matA n)) := by
    rw [part2 M 0 0 (E.toZ 0 (matA n)) (E.toZ 0 (matB n)), hs]
    exact AbGroup.add_zero _ _
  have h1 : E.toZ 0 (((mat2MoravaRing n).deg 0).sub ((mat2MoravaRing n).mul 0 0 (matA n) (matB n))
        ((mat2MoravaRing n).mul 0 0 (matB n) (matA n))) -
      (E.toZ 0 ((mat2MoravaRing n).mul 0 0 (matA n) (matB n)) -
        E.toZ 0 ((mat2MoravaRing n).mul 0 0 (matB n) (matA n))) ∈
      cobG (M.toDGCat.Hom M.unit M.unit) 0 := E.map_sub 0 _ _
  have h2 : E.toZ 0 ((mat2MoravaRing n).mul 0 0 (matA n) (matB n)) -
      @id ((M.toDGCat.Hom M.unit M.unit).deg 0).Carrier
        (M.toDGCat.comp 0 0 (E.toZ 0 (matB n)) (E.toZ 0 (matA n))) ∈
      cobG (M.toDGCat.Hom M.unit M.unit) 0 := by
    rw [← hcomm]; exact E.map_mul 0 0 (matA n) (matB n)
  have h3 : E.toZ 0 ((mat2MoravaRing n).mul 0 0 (matB n) (matA n)) -
      @id ((M.toDGCat.Hom M.unit M.unit).deg 0).Carrier
        (M.toDGCat.comp 0 0 (E.toZ 0 (matB n)) (E.toZ 0 (matA n))) ∈
      cobG (M.toDGCat.Hom M.unit M.unit) 0 := E.map_mul 0 0 (matB n) (matA n)
  have hz := E.reflect_coboundary 0 _ (mem_of_parts2 _ _ _ _ _ h1 h2 h3)
  have := congrArg (fun z => z.1.1.1) hz
  exact Bool.noConfusion (this : true = false)

/-! Characteristic-two model: `F_2` in every degree, zero differential. -/

abbrev boolAb : AbGroup where
  Carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_left_neg := by decide
  add_comm := by decide

abbrev boolCh : ChZ where
  deg _ := boolAb
  d _ := ⟨fun _ => false, rfl, fun _ _ => rfl, fun _ => rfl⟩
  d_sq _ _ := rfl

theorem dCast_bool {i j : Int} (h : i = j) (x : Bool) : dCast (F := boolCh.deg) h x = x := by
  subst h; rfl

theorem bool_nsmul_false (k : Nat) : boolAb.nsmul k false = false := by
  induction k with
  | zero => rfl
  | succ k ih => show xor false (boolAb.nsmul k false) = false; rw [ih]; rfl

theorem bool_zsmul_false (k : Int) : boolAb.zsmul k false = false := by
  cases k with
  | ofNat k => exact bool_nsmul_false k
  | negSucc k => exact bool_nsmul_false (k + 1)

theorem bool_zsmul_sign (k : Int) (x : Bool) : boolAb.zsmul (signZ k) x = x := by
  unfold signZ; split <;> cases x <;> rfl

abbrev boolDG : DGCat where
  Obj := Unit
  Hom _ _ := boolCh
  id _ := true
  comp _ _ a b := a && b
  comp_zero_left _ _ _ := rfl
  comp_zero_right _ _ g := by cases g <;> rfl
  comp_add_left _ _ g1 g2 f := by cases g1 <;> cases g2 <;> cases f <;> rfl
  comp_add_right _ _ g f1 f2 := by cases g <;> cases f1 <;> cases f2 <;> rfl
  comp_neg_left _ _ _ _ := rfl
  comp_neg_right _ _ _ _ := rfl
  comp_assoc _ _ _ h g f := (dCast_bool _ _).trans (Bool.and_assoc h g f)
  id_comp _ f := (dCast_bool _ _).trans (Bool.true_and f)
  comp_id _ f := (dCast_bool _ _).trans (Bool.and_true f)
  d_id _ := rfl
  d_comp p q g f := by
    show false = xor (dCast (F := boolCh.deg) _ (false && f))
      (dCast (F := boolCh.deg) _ (boolAb.zsmul (signZ p) (g && false)))
    rw [dCast_bool, dCast_bool]
    simp only [Bool.and_false, bool_zsmul_false, Bool.false_and, Bool.xor_false]

abbrev boolMon : DGMonCat where
  toDGCat := boolDG
  unit := ()
  tensorObj _ _ := ()
  tensorHom _ _ a b := a && b
  interchange p' q' p q f' g' f g := by
    show dCast (F := boolCh.deg) _ ((f' && g') && (f && g)) =
      boolAb.zsmul (signZ (q' * p)) ((f' && f) && (g' && g))
    rw [dCast_bool, bool_zsmul_sign]
    cases f' <;> cases g' <;> cases f <;> cases g <;> rfl
  unitIso := true
  unitIsoInv := true
  unit_iso_inv_comp := (dCast_bool _ _).trans rfl
  unit_left_conj _ f := (dCast_bool _ _).trans (by cases f <;> rfl)
  unit_right_conj _ g := (dCast_bool _ _).trans (by cases g <;> rfl)

theorem part4 (n : Nat) (_ : 1 ≤ n) :
    ∃ M : DGMonCat,
      IsCoboundary (M.toDGCat.Hom M.unit M.unit) 0
        (((M.toDGCat.Hom M.unit M.unit).deg 0).zsmul 2 (M.toDGCat.id M.unit)) ∧
      ∃ v : ((M.toDGCat.Hom M.unit M.unit).deg (moravaPeriod n)).Carrier,
        IsCocycle (M.toDGCat.Hom M.unit M.unit) (moravaPeriod n) v ∧
        ¬ IsCoboundary (M.toDGCat.Hom M.unit M.unit) (moravaPeriod n) v :=
  ⟨boolMon, ⟨false, (dCast_bool _ _).trans rfl⟩, true, rfl,
    fun ⟨_, hy⟩ => Bool.false_ne_true ((dCast_bool _ _).symm.trans hy)⟩

end OMA.P_mo_225295

theorem OMA.solution : type_of% @OMA.S_mo_225295.main := by
  exact ⟨fun C X n cone => OMA.P_mo_225295.part1 C X n cone,
   fun M p q f g => OMA.P_mo_225295.part2 M p q f g,
   fun M hc p q f g hf hg => OMA.P_mo_225295.part3 M hc p q f g hf hg,
   fun n hn => OMA.P_mo_225295.part4 n hn,
   fun C X cone => OMA.P_mo_225295.part5a C X cone,
   fun n M _ => OMA.P_mo_225295.part5b n M⟩
