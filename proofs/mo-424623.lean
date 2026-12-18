import OMAStatements.S_mo_424623
import Mathlib.Logic.Equiv.Fin.Basic

open OMA.S_mo_424623

namespace OMA.P_mo_424623

lemma zero_reflect {C D : PreTannakianCat} (F : TensorExactFunctor C D) (X : C.Obj)
    (hx : D.id (F.obj X) = D.zeroHom) : C.id X = C.zeroHom := by
  have ht : D.id (F.obj (C.tensor (C.dual X) X)) = D.zeroHom := by
    let e := F.mapTensorIso (C.dual X) X
    have hz : D.id (D.tensor (F.obj (C.dual X)) (F.obj X)) = D.zeroHom := by
      rw [← D.tensorHom_id, hx, D.tensorHom_zero_right]
    rw [← e.inv_hom, ← D.id_comp e.hom, hz, D.zero_comp, D.comp_zero]
  have he : F.map (C.ev X) = D.zeroHom := by
    rw [← D.comp_id (F.map (C.ev X)), ht, D.comp_zero]
  rcases C.unit_simple (C.ev X) with h | h
  · rw [← C.zigzag X, h, C.tensorHom_zero_right, C.zero_comp, C.comp_zero]
  · have hz := F.map_epi h (D.id (F.obj C.unit)) D.zeroHom (by rw [he, D.comp_zero, D.comp_zero])
    have hu := F.mapUnitIso.hom_inv
    rw [← D.id_comp F.mapUnitIso.inv, hz, D.zero_comp, D.comp_zero] at hu
    exact (D.unit_nonzero hu.symm).elim

lemma faithful {C D : PreTannakianCat} (F : TensorExactFunctor C D) (X Y : C.Obj)
    (u v : C.Hom X Y) (h : F.map u = F.map v) : u = v := by
  apply C.eq_of_sub_eq_zero
  obtain ⟨I, e, m, hm, hepi, hmono⟩ := C.image_factor (C.sub u v)
  have hz : D.comp (F.map m) (F.map e) = D.zeroHom := by
    rw [← F.map_comp, hm, F.map_sub, h, D.sub_self]
  have hmz := F.map_epi hepi (F.map m) D.zeroHom (by rw [hz, D.zero_comp])
  have hi := F.map_mono hmono (D.id (F.obj I)) D.zeroHom (by rw [hmz, D.zero_comp, D.comp_zero])
  rw [← hm, ← C.id_comp e, zero_reflect F I hi, C.zero_comp, C.comp_zero]

abbrev Arrow (x y : Bool) := {b : Bool // b = true → x = true ∧ y = true}

lemma arrow_ext {x y : Bool} {u v : Arrow x y} (h : u.val = v.val) : u = v := Subtype.ext h

def lineCat : PreTannakianCat where
  Obj := Bool
  Hom := Arrow
  id x := ⟨x, fun h => ⟨h, h⟩⟩
  comp g f := ⟨g.val && f.val, by simp; exact fun hg hf => ⟨(f.property hf).1, (g.property hg).2⟩⟩
  id_comp := by
    intro x y f
    apply arrow_ext; change (y && f.val) = f.val
    cases h : f.val
    · simp
    · simp [(f.property h).2]
  comp_id := by
    intro x y f
    apply arrow_ext; change (f.val && x) = f.val
    cases h : f.val
    · rfl
    · exact (f.property h).1
  comp_assoc := by intros; apply arrow_ext; exact Bool.and_assoc ..
  zeroHom := ⟨false, by simp⟩
  comp_zero := by intros; apply arrow_ext; simp
  zero_comp := by intros; apply arrow_ext; rfl
  sub f g := ⟨xor f.val g.val, by
    have hf := f.property; have hg := g.property
    cases a : f.val <;> cases b : g.val <;> simp_all⟩
  sub_self := by intro x y f; apply arrow_ext; change xor f.val f.val = false; cases f.val <;> rfl
  eq_of_sub_eq_zero := by
    intro x y f g h; apply arrow_ext
    have hv := congrArg Subtype.val h
    cases hf : f.val <;> cases hg : g.val <;> simp_all
  image_factor := by
    intro x y f
    refine ⟨f.val, ⟨f.val, fun h => ⟨(f.property h).1, h⟩⟩,
      ⟨f.val, fun h => ⟨h, (f.property h).2⟩⟩, ?_, ?_, ?_⟩
    · apply arrow_ext; change (f.val && f.val) = f.val; simp
    · intro z u v h; apply arrow_ext
      have he := congrArg Subtype.val h
      change (u.val && f.val) = (v.val && f.val) at he
      have hu := u.property; have hv := v.property
      by_cases hf : f.val = true
      · simpa [hf] using he
      · cases hu' : u.val <;> cases hv' : v.val <;> simp_all
    · intro z u v h; apply arrow_ext
      have he := congrArg Subtype.val h
      change (f.val && u.val) = (f.val && v.val) at he
      have hu := u.property; have hv := v.property
      by_cases hf : f.val = true
      · simpa [hf] using he
      · cases hu' : u.val <;> cases hv' : v.val <;> simp_all
  unit := true
  tensor := Bool.and
  tensorHom f g := ⟨f.val && g.val, by simp; exact fun hf hg => ⟨⟨(f.property hf).1, (g.property hg).1⟩, (f.property hf).2, (g.property hg).2⟩⟩
  tensorHom_id := by intros; apply arrow_ext; rfl
  tensorHom_zero_right := by intros; apply arrow_ext; simp
  dual := id
  ev x := ⟨x, by intro h; simp [h]⟩
  coev x := ⟨x, by intro h; simp [h]⟩
  lUnitorInv x := ⟨x, by intro h; simp [h]⟩
  rUnitor x := ⟨x, by intro h; simp [h]⟩
  assoc x y z := ⟨x && y && z, by simp; aesop⟩
  zigzag := by intro x; apply arrow_ext; cases x <;> rfl
  unit_nonzero := by decide
  unit_simple := by
    intro x f
    by_cases hf : f.val = true
    · refine Or.inr ?_
      intro z u v h; apply arrow_ext
      have he := congrArg Subtype.val h
      change (u.val && f.val) = (v.val && f.val) at he
      simpa [hf] using he
    · exact Or.inl (arrow_ext (by cases h : f.val <;> simp_all))

lemma mul_zero (K : FieldData) (c : K.K) : K.mul c K.zero = K.zero := by
  have h : K.add (K.mul c K.zero) (K.mul c K.zero) = K.mul c K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h' := congrArg (K.add (K.neg (K.mul c K.zero))) h
  simpa only [← K.add_assoc, K.add_left_neg, K.zero_add] using h'

lemma right_cancel {n : Nat} (G : FinGroup n) (a b h : Fin n)
    (eq : G.mul a h = G.mul b h) : a = b := by
  have lc (g x y : Fin n) (e : G.mul g x = G.mul g y) : x = y := by
    simpa only [← G.mul_assoc, G.inv_mul_cancel, G.one_mul] using congrArg (G.mul (G.inv g)) e
  have ri : G.mul h (G.inv h) = G.one := by
    apply lc (G.inv h)
    rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.mul_one]
  simpa only [G.mul_assoc, ri, G.mul_one] using congrArg (fun x => G.mul x (G.inv h)) eq

lemma image_mul_iff {m n : Nat} {H : FinGroup m} {G : FinGroup n}
    (φ : FinGroupHom H G) (x : Fin n) (h : Fin m) :
    (∃ a, φ.toFun a = G.mul x (φ.toFun h)) ↔ ∃ a, φ.toFun a = x := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨H.mul a (H.inv h), right_cancel G _ _ (φ.toFun h) ?_⟩
    rw [← φ.map_mul, H.mul_assoc, H.inv_mul_cancel, H.mul_one, ha]
  · rintro ⟨a, rfl⟩
    exact ⟨H.mul a h, φ.map_mul a h⟩

def perm {n d : Nat} (K : FieldData) (G : FinGroup n) (r : Fin d → Fin n → Fin d)
    (r1 : ∀ i, r i G.one = i) (rm : ∀ i g h, r i (G.mul g h) = r (r i g) h) : FinRep K G where
  dim := d
  act g v i := v (r i g)
  act_add := by intros; rfl
  act_smul := by intros; rfl
  act_one := by intros; rw [r1]
  act_mul := by intros; rw [rm]

abbrev regular (K : FieldData) {n : Nat} (G : FinGroup n) := perm K G G.mul G.mul_one (fun i g h => (G.mul_assoc i g h).symm)

noncomputable def cut {m n : Nat} {H : FinGroup m} {G : FinGroup n}
    (φ : FinGroupHom H G) (K : FieldData) (v : Fin n → K.K) (i : Fin n) : K.K := by
  classical
  exact if ∃ a, φ.toFun a = i then v i else K.zero

lemma full_surj {K : FieldData} {m n : Nat} {H : FinGroup m} {G : FinGroup n}
    (φ : FinGroupHom H G) (full : ∀ (V W : FinRep K G) (f : RepHom K (resRep φ V) (resRep φ W)),
      ∃ f' : RepHom K V W, (resHom φ f').toFun = f.toFun) : Function.Surjective φ.toFun := by
  classical
  let R := regular K G
  let f : RepHom K (resRep φ R) (resRep φ R) := {
    toFun := cut φ K
    map_add := by intros; simp only [cut]; split <;> simp_all only [if_pos, if_neg, K.zero_add]
    map_smul := by intros; simp only [cut]; split <;> simp_all only [if_pos, if_neg, mul_zero]
    map_act := by
      intro h v i
      change Fin n at i
      change cut φ K (fun j => v (G.mul j (φ.toFun h))) i = cut φ K v (G.mul i (φ.toFun h))
      simp only [cut, image_mul_iff] }
  obtain ⟨f', hf⟩ := full R R f
  intro g
  by_contra hg
  have e := f'.map_act g (fun _ => K.one) G.one
  change f'.toFun (fun _ => K.one) G.one = f'.toFun (fun _ => K.one) (G.mul G.one g) at e
  change f'.toFun = cut φ K at hf
  rw [hf, G.one_mul] at e
  exact K.zero_ne_one (by simpa only [cut, if_neg hg, if_pos (show ∃ a, φ.toFun a = G.one from ⟨H.one, φ.map_one⟩)] using e.symm)

lemma stable_surj {K : FieldData} {m n : Nat} {H : FinGroup m} {G : FinGroup n}
    (φ : FinGroupHom H G) (stable : ∀ (V : FinRep K G) (S : SubRep K (resRep φ V)),
      ∃ S' : SubRep K V, S'.carrier = S.carrier) : Function.Surjective φ.toFun := by
  classical
  let R := regular K G
  let S : SubRep K (resRep φ R) := {
    carrier := fun v => ∀ i, (¬ ∃ a, φ.toFun a = i) → v i = K.zero
    zero_mem := by intros; rfl
    add_mem := by
      intro v w
      change (Fin n → K.K) at v w
      intro hv hw i hi
      change K.add (v i) (w i) = K.zero
      rw [hv i hi, hw i hi, K.zero_add]
    smul_mem := by
      intro c v
      change (Fin n → K.K) at v
      intro hv i hi
      change K.mul c (v i) = K.zero
      rw [hv i hi, mul_zero]
    act_mem := by intro h v hv i hi; exact hv (G.mul i (φ.toFun h)) (fun e => hi ((image_mul_iff φ i h).1 e)) }
  obtain ⟨S', hs⟩ := stable R S
  let v : Fin n → K.K := fun i => if i = G.one then K.one else K.zero
  have hv : S'.carrier v := by
    rw [hs]; intro i hi
    exact if_neg (fun e => hi ⟨H.one, φ.map_one.trans e.symm⟩)
  intro g
  by_contra hg
  have he := S'.act_mem (G.inv g) hv
  rw [hs] at he
  have h := he g hg
  change v (G.mul g (G.inv g)) = K.zero at h
  have e : G.mul g (G.inv g) = G.one := right_cancel G _ _ g (by rw [G.mul_assoc, G.inv_mul_cancel, G.mul_one, G.one_mul])
  exact K.zero_ne_one (by simpa [v, e] using h.symm)

lemma embedding {K : FieldData} {m n : Nat} {H : FinGroup m} {G : FinGroup n}
    (φ : FinGroupHom H G) (hi : Function.Injective φ.toFun) (W : FinRep K H) :
    ∃ (X : FinRep K G) (f : RepHom K W (resRep φ X)), Function.Injective f.toFun := by
  classical
  let E : Fin n × Fin W.dim ≃ Fin (n * W.dim) := finProdFinEquiv
  let r (i : Fin (n * W.dim)) (g : Fin n) := E (G.mul (E.symm i).1 g, (E.symm i).2)
  let X := perm K G r (by intro i; simp [r, G.mul_one])
    (by intro i g h; simp [r, G.mul_assoc])
  let a (i : Fin n) (p : ∃ h, φ.toFun h = i) := Classical.choose p
  have ha (i : Fin n) (p : ∃ h, φ.toFun h = i) : φ.toFun (a i p) = i := Classical.choose_spec p
  let f (v : Fin W.dim → K.K) (i : Fin (n * W.dim)) : K.K :=
    if p : ∃ h, φ.toFun h = (E.symm i).1 then W.act (a _ p) v (E.symm i).2 else K.zero
  have equiv (h : Fin m) (v : Fin W.dim → K.K) (i : Fin (n * W.dim)) :
      f (W.act h v) i = f v (r i (φ.toFun h)) := by
    by_cases p : ∃ b, φ.toFun b = (E.symm i).1
    · have q : ∃ b, φ.toFun b = G.mul (E.symm i).1 (φ.toFun h) :=
        (image_mul_iff φ _ h).2 p
      have he : a _ q = H.mul (a _ p) h := hi (by rw [ha, φ.map_mul, ha])
      simp only [f, r, Equiv.symm_apply_apply, dif_pos p, dif_pos q, he, W.act_mul]
    · have q : ¬ (∃ b, φ.toFun b = G.mul (E.symm i).1 (φ.toFun h)) :=
        fun e => p ((image_mul_iff φ _ h).1 e)
      simp only [f, r, Equiv.symm_apply_apply, dif_neg p, dif_neg q]
  refine ⟨X, ⟨f, ?_, ?_, equiv⟩, ?_⟩
  · intro v w i; simp only [f]; split <;> simp_all only [dif_pos, dif_neg, W.act_add, K.zero_add]
  · intro c v i; simp only [f]; split <;> simp_all only [dif_pos, dif_neg, W.act_smul, mul_zero]
  · intro v w eq
    funext j
    have p : ∃ b, φ.toFun b = G.one := ⟨H.one, φ.map_one⟩
    have he : a G.one p = H.one := hi ((ha _ _).trans φ.map_one.symm)
    simpa only [f, Equiv.symm_apply_apply, dif_pos p, he, W.act_one] using congrFun eq (E (G.one, j))

lemma embed_subquot {K : FieldData} {m : Nat} {H : FinGroup m} {W X : FinRep K H}
    (f : RepHom K W X) (hi : Function.Injective f.toFun) : IsSubquotient W X := by
  let U : SubRep K X := {
    carrier := fun x => ∃ w, f.toFun w = x
    zero_mem := ⟨fun i => K.mul K.zero K.zero, funext fun i => by
      rw [f.map_smul K.zero (fun _ => K.zero) i, K.mul_comm, mul_zero]⟩
    add_mem := by rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩; exact ⟨_, funext (f.map_add v w)⟩
    smul_mem := by rintro c _ ⟨v, rfl⟩; exact ⟨_, funext (f.map_smul c v)⟩
    act_mem := by rintro h _ ⟨v, rfl⟩; exact ⟨_, funext (f.map_act h v)⟩ }
  let p (x : {u // U.carrier u}) := Classical.choose x.property
  have hp (x : {u // U.carrier u}) : f.toFun (p x) = x.val := Classical.choose_spec x.property
  refine ⟨U, p, ?_, ?_, ?_, fun w => ⟨⟨f.toFun w, ⟨w, rfl⟩⟩, hi (hp _)⟩⟩
  · intro x y i; apply congrFun (hi (a₂ := fun j => K.add (p x j) (p y j)) _)
    funext j; rw [hp, f.map_add, hp, hp]
  · intro c x i; apply congrFun (hi (a₂ := fun j => K.mul c (p x j)) _)
    funext j; rw [hp, f.map_smul, hp]
  · intro h x i; apply congrFun (hi (a₂ := W.act h (p x)) _)
    funext j; rw [hp, f.map_act, hp]

lemma injective_of_subquot {K : FieldData} {m n : Nat} {H : FinGroup m} {G : FinGroup n}
    (φ : FinGroupHom H G) (sq : ∀ (W : FinRep K H), ∃ (X : FinRep K G), IsSubquotient W (resRep φ X)) :
    Function.Injective φ.toFun := by
  classical
  intro a b hab
  obtain ⟨X, U, p, _, _, ha, hs⟩ := sq (regular K H)
  let w : Fin m → K.K := fun j => if j = a then K.one else K.zero
  obtain ⟨x, hx⟩ := hs w
  have he : (⟨(resRep φ X).act a x.val, U.act_mem a x.property⟩ : {u // U.carrier u}) =
      ⟨(resRep φ X).act b x.val, U.act_mem b x.property⟩ := Subtype.ext (by simp [resRep, hab])
  have e := (ha a x H.one).symm.trans ((congrArg (fun y => p y H.one) he).trans (ha b x H.one))
  change p x (H.mul H.one a) = p x (H.mul H.one b) at e
  rw [hx, H.one_mul, H.one_mul] at e
  by_contra h
  exact K.zero_ne_one (by simpa [w, Ne.symm h] using e.symm)

abbrev Vec₂ := Fin 2 → Bool

lemma fin_two (i : Fin 2) : i = 0 ∨ i = 1 := by
  have hi := i.isLt
  by_cases h : i.val = 0
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (show i.val = 1 by omega))

lemma orbit_ne (v : Vec₂) (hv : v ≠ fun _ => false) :
    c3Irred2.act 1 v ≠ v ∧ c3Irred2.act 1 v ≠ fun _ => false := by
  have h0 : c3Irred2.act 1 v (0 : Fin 2) = v 1 := rfl
  have h1 : c3Irred2.act 1 v (1 : Fin 2) = xor (v 0) (v 1) := rfl
  have hz : v 0 = false → v 1 = false → False := by
    intro a b; apply hv; funext i
    rcases fin_two i with rfl | rfl
    · exact a
    · exact b
  constructor
  · intro e
    have ea := congrFun e (0 : Fin 2)
    have eb := congrFun e (1 : Fin 2)
    change c3Irred2.act 1 v (0 : Fin 2) = v 0 at ea
    change c3Irred2.act 1 v (1 : Fin 2) = v 1 at eb
    rw [h0] at ea; rw [h1] at eb
    cases a : v 0 <;> cases b : v 1 <;> simp_all
  · intro e
    have ea := congrFun e (0 : Fin 2)
    have eb := congrFun e (1 : Fin 2)
    change c3Irred2.act 1 v (0 : Fin 2) = false at ea
    change c3Irred2.act 1 v (1 : Fin 2) = false at eb
    rw [h0] at ea; rw [h1] at eb
    cases a : v 0 <;> cases b : v 1 <;> simp_all

lemma line_separates : ∃ (Y : SubRep f2Field (resRep c1ToC3 c3Irred2)),
    ∀ Y' : SubRep f2Field c3Irred2, ¬ Nonempty (SubRepIso f2Field (resSubRep c1ToC3 Y') Y) := by
  let Y : SubRep f2Field (resRep c1ToC3 c3Irred2) := {
    carrier := fun v => v (1 : Fin 2) = false
    zero_mem := rfl
    add_mem := by
      intro v w hv hw
      change v (1 : Fin 2) = false at hv
      change w (1 : Fin 2) = false at hw
      change xor (v (1 : Fin 2)) (w (1 : Fin 2)) = false
      simp [hv, hw]
    smul_mem := by
      intro c v hv
      change v (1 : Fin 2) = false at hv
      change (c && v (1 : Fin 2)) = false
      rw [hv]; cases c <;> rfl
    act_mem := by intro g v hv; exact (c3Irred2.act_one v (1 : Fin 2)).trans hv }
  refine ⟨Y, ?_⟩
  rintro T ⟨e⟩
  let z : {v // T.carrier v} := ⟨fun _ => false, T.zero_mem⟩
  let y : {v // Y.carrier v} := ⟨fun i : Fin 2 => decide (i = (0 : Fin 2)), rfl⟩
  let x : {v // T.carrier v} := e.invFun y
  have ez : (e.toFun z).val (0 : Fin 2) = false := by
    have he := e.map_smul false z (0 : Fin 2)
    change (e.toFun (⟨fun i => false && z.val i, _⟩)).val (0 : Fin 2) = false at he
    exact he
  have hx : x.val ≠ fun _ => false := by
    intro he
    have ex : x = z := Subtype.ext he
    have ey : e.toFun x = y := e.right_inv y
    rw [ex] at ey
    have h := congrArg (fun u : {v // Y.carrier v} => u.val (0 : Fin 2)) ey
    rw [ez] at h
    contradiction
  let t : {v // T.carrier v} := ⟨c3Irred2.act 1 x.val, T.act_mem 1 x.property⟩
  let b (u : {v // T.carrier v}) : Bool := (e.toFun u).val (0 : Fin 2)
  have bi : Function.Injective b := by
    intro u v he
    apply Function.LeftInverse.injective e.left_inv
    apply Subtype.ext; funext i
    have h1 : (e.toFun u).val (1 : Fin 2) = (e.toFun v).val (1 : Fin 2) := (e.toFun u).property.trans (e.toFun v).property.symm
    rcases fin_two i with h | h
    · rw [h]; exact he
    · rw [h]; exact h1
  obtain ⟨htx, htz⟩ := orbit_ne x.val hx
  have h1 : b t ≠ b x := fun h => htx (congrArg Subtype.val (bi h))
  have h2 : b t ≠ b z := fun h => htz (congrArg Subtype.val (bi h))
  have h3 : b x ≠ b z := fun h => hx (congrArg Subtype.val (bi h))
  have two_values (a b c : Bool) : a ≠ b → a ≠ c → b ≠ c → False := by
    cases a <;> cases b <;> cases c <;> simp
  exact two_values _ _ _ h1 h2 h3

end OMA.P_mo_424623

open OMA.P_mo_424623

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_424623.main := by
  refine ⟨⟨fun C D F => ⟨zero_reflect F, faithful F⟩, ⟨lineCat, lineCat.id _, lineCat.zeroHom, lineCat.unit_nonzero⟩⟩,
    ?_, ?_, ?_, line_separates⟩
  · intros; exact ⟨fun _ _ _ _ h => h, fun _ _ _ _ _ => Iff.rfl, rfl, fun _ _ => rfl⟩
  · intro K m n H G φ
    have lift (hs : Function.Surjective φ.toFun) (V : FinRep K G) (S : SubRep K (resRep φ V)) :
        ∃ S' : SubRep K V, S'.carrier = S.carrier := by
      refine ⟨⟨S.carrier, S.zero_mem, S.add_mem, S.smul_mem, ?_⟩, rfl⟩
      intro g v hv; obtain ⟨h, rfl⟩ := hs g; exact S.act_mem h hv
    refine ⟨⟨?_, full_surj φ⟩, ⟨lift, stable_surj φ⟩, ?_⟩
    · intro hs V W f
      refine ⟨⟨f.toFun, f.map_add, f.map_smul, ?_⟩, rfl⟩
      intro g v i; obtain ⟨h, rfl⟩ := hs g; exact f.map_act h v i
    · intro hs V Y
      obtain ⟨Y', eq⟩ := lift hs V Y
      refine ⟨Y', ⟨⟨fun x => ⟨x.val, eq ▸ x.property⟩, fun y => ⟨y.val, eq.symm ▸ y.property⟩,
        fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩⟩
  · intro K m n H G φ
    have toSq (emb : ∀ W : FinRep K H, ∃ (X : FinRep K G) (f : RepHom K W (resRep φ X)), Function.Injective f.toFun)
        (W : FinRep K H) : ∃ X : FinRep K G, IsSubquotient W (resRep φ X) := by
      obtain ⟨X, f, hf⟩ := emb W; exact ⟨X, embed_subquot f hf⟩
    exact ⟨⟨embedding φ, fun h => injective_of_subquot φ (toSq h)⟩,
      ⟨fun hi => toSq (embedding φ hi), injective_of_subquot φ⟩⟩
