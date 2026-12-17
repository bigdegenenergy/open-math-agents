import OMAStatements.S_mo_30350
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_30350

namespace OMA.P_mo_30350

section K2

variable {R : Type} [CommRing R]

def SS (x y : DualNum R) (h : x.re = 0 ∨ y.re = 0) : RelK2Dual R :=
  Quot.mk _ (RelK2Expr.sym x y h)

def DD (a b : R) : KaehlerDiff R := Quot.mk _ (KaehlerExpr.diff a b)

theorem dn_ext {x y : DualNum R} (h1 : x.re = y.re) (h2 : x.eps = y.eps) : x = y := by
  cases x; cases y; simp_all

theorem eq_zero_of_self_eq_add {G : Type} [AddCommGroup G] {a b : G} (h : a = a + b) : b = 0 :=
  add_left_cancel (h.symm.trans (add_zero a).symm)

theorem ds1c (x y ny nx : DualNum R) (e1 : DualNum.neg y = ny) (e2 : DualNum.neg x = nx)
    (h : x.re = 0 ∨ y.re = 0) (h' : ny.re = 0 ∨ nx.re = 0) :
    SS x y h + SS ny nx h' = 0 := by
  subst e1 e2
  exact Quot.sound (RelK2Rel.ds1 x y h h')

theorem ds2c (x y z w : DualNum R)
    (e : DualNum.add (DualNum.add y z) (DualNum.mul x (DualNum.mul y z)) = w)
    (hxy : x.re = 0 ∨ y.re = 0) (hxz : x.re = 0 ∨ z.re = 0) (hxw : x.re = 0 ∨ w.re = 0) :
    SS x y hxy + SS x z hxz = SS x w hxw := by
  subst e
  exact Quot.sound (RelK2Rel.ds2 x y z hxy hxz hxw)

theorem ds3c (x y z yz xy xz : DualNum R) (e1 : DualNum.mul y z = yz)
    (e2 : DualNum.mul x y = xy) (e3 : DualNum.mul x z = xz)
    (h1 : x.re = 0 ∨ yz.re = 0) (h2 : xy.re = 0 ∨ z.re = 0) (h3 : xz.re = 0 ∨ y.re = 0) :
    SS x yz h1 = SS xy z h2 + SS xz y h3 := by
  subst e1 e2 e3
  exact Quot.sound (RelK2Rel.ds3 x y z h1 h2 h3)

theorem S_zero_left (y : DualNum R) (h : (⟨0, 0⟩ : DualNum R).re = 0 ∨ y.re = 0) :
    SS ⟨0, 0⟩ y h = 0 := by
  have := ds3c (⟨0, 0⟩ : DualNum R) y ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
    (dn_ext (by simp [DualNum.mul]) (by simp [DualNum.mul]))
    (dn_ext (by simp [DualNum.mul]) (by simp [DualNum.mul]))
    (dn_ext (by simp [DualNum.mul]) (by simp [DualNum.mul]))
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  exact eq_zero_of_self_eq_add this

theorem s_one (a c : R) :
    SS (⟨0, a⟩ : DualNum R) ⟨0, c⟩ (Or.inl rfl) = SS ⟨0, a * c⟩ ⟨0, 1⟩ (Or.inl rfl) := by
  have := ds3c (⟨0, a⟩ : DualNum R) ⟨0, 1⟩ ⟨c, 0⟩ ⟨0, c⟩ ⟨0, 0⟩ ⟨0, a * c⟩
    (dn_ext (by simp [DualNum.mul]) (by simp [DualNum.mul]))
    (dn_ext (by simp [DualNum.mul]) (by simp [DualNum.mul]))
    (dn_ext (by simp [DualNum.mul]) (by simp [DualNum.mul]))
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  rw [this, S_zero_left, zero_add]

theorem s_zero (hu : IsUnit (2 : R)) (a c : R) :
    SS (⟨0, a⟩ : DualNum R) ⟨0, c⟩ (Or.inl rfl) = 0 := by
  have two : ∀ a c : R, SS (⟨0, a⟩ : DualNum R) ⟨0, c⟩ (Or.inl rfl) +
      SS (⟨0, a⟩ : DualNum R) ⟨0, c⟩ (Or.inl rfl) = 0 := by
    intro a c
    have h1 := ds1c (⟨0, a⟩ : DualNum R) ⟨0, c⟩ ⟨0, -c⟩ ⟨0, -a⟩
      (dn_ext (by simp [DualNum.neg]) (by simp [DualNum.neg]))
      (dn_ext (by simp [DualNum.neg]) (by simp [DualNum.neg])) (Or.inl rfl) (Or.inl rfl)
    rw [s_one, s_one (-c) (-a), neg_mul_neg, mul_comm c a] at h1
    rw [s_one]
    exact h1
  obtain ⟨u, hu'⟩ := hu.exists_left_inv
  have := ds2c (⟨0, a⟩ : DualNum R) ⟨0, c * u⟩ ⟨0, c * u⟩ ⟨0, c⟩
    (dn_ext (by simp [DualNum.mul, DualNum.add])
      (by simp [DualNum.mul, DualNum.add]; linear_combination c * hu'))
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  rw [← this, two]

theorem keyfirst (hu : IsUnit (2 : R)) (a b c : R) :
    SS (⟨0, a⟩ : DualNum R) ⟨b, c⟩ (Or.inl rfl) = SS ⟨0, a⟩ ⟨b, 0⟩ (Or.inl rfl) := by
  rw [← ds2c (⟨0, a⟩ : DualNum R) ⟨b, 0⟩ ⟨0, c⟩ ⟨b, c⟩
    (dn_ext (by simp [DualNum.mul, DualNum.add]) (by simp [DualNum.mul, DualNum.add]))
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl), s_zero hu, add_zero]

theorem swapL (a b : R) :
    SS (⟨0, a⟩ : DualNum R) ⟨b, 0⟩ (Or.inl rfl) = -SS ⟨-b, 0⟩ ⟨0, -a⟩ (Or.inr rfl) :=
  eq_neg_of_add_eq_zero_left (ds1c (⟨0, a⟩ : DualNum R) ⟨b, 0⟩ ⟨-b, 0⟩ ⟨0, -a⟩
    (dn_ext (by simp [DualNum.neg]) (by simp [DualNum.neg]))
    (dn_ext (by simp [DualNum.neg]) (by simp [DualNum.neg])) (Or.inl rfl) (Or.inr rfl))

theorem psi_add_left (a₁ a₂ b : R) :
    SS (⟨0, a₁ + a₂⟩ : DualNum R) ⟨b, 0⟩ (Or.inl rfl) =
      SS ⟨0, a₁⟩ ⟨b, 0⟩ (Or.inl rfl) + SS ⟨0, a₂⟩ ⟨b, 0⟩ (Or.inl rfl) := by
  rw [swapL, swapL, swapL, ← neg_add,
    ds2c (⟨-b, 0⟩ : DualNum R) ⟨0, -a₁⟩ ⟨0, -a₂⟩ ⟨0, -(a₁ + a₂)⟩
      (dn_ext (by simp [DualNum.mul, DualNum.add])
        (by simp [DualNum.mul, DualNum.add] <;> ring))
      (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)]

theorem psi_add_right (hu : IsUnit (2 : R)) (a b₁ b₂ : R) :
    SS (⟨0, a⟩ : DualNum R) ⟨b₁ + b₂, 0⟩ (Or.inl rfl) =
      SS ⟨0, a⟩ ⟨b₁, 0⟩ (Or.inl rfl) + SS ⟨0, a⟩ ⟨b₂, 0⟩ (Or.inl rfl) := by
  rw [ds2c (⟨0, a⟩ : DualNum R) ⟨b₁, 0⟩ ⟨b₂, 0⟩ ⟨b₁ + b₂, a * (b₁ * b₂)⟩
      (dn_ext (by simp [DualNum.mul, DualNum.add]) (by simp [DualNum.mul, DualNum.add]))
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)]
  exact (keyfirst hu _ _ _).symm

theorem psi_leib (a b c : R) :
    SS (⟨0, a⟩ : DualNum R) ⟨b * c, 0⟩ (Or.inl rfl) =
      SS ⟨0, a * b⟩ ⟨c, 0⟩ (Or.inl rfl) + SS ⟨0, a * c⟩ ⟨b, 0⟩ (Or.inl rfl) :=
  ds3c (⟨0, a⟩ : DualNum R) ⟨b, 0⟩ ⟨c, 0⟩ ⟨b * c, 0⟩ ⟨0, a * b⟩ ⟨0, a * c⟩
    (dn_ext (by simp [DualNum.mul]) (by simp [DualNum.mul]))
    (dn_ext (by simp [DualNum.mul]) (by simp [DualNum.mul]))
    (dn_ext (by simp [DualNum.mul]) (by simp [DualNum.mul]))
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)

theorem D_add_left (a₁ a₂ b : R) : DD (a₁ + a₂) b = DD a₁ b + DD a₂ b :=
  Quot.sound (KaehlerRel.add_left a₁ a₂ b)

theorem D_add_right (a b₁ b₂ : R) : DD a (b₁ + b₂) = DD a b₁ + DD a b₂ :=
  Quot.sound (KaehlerRel.add_right a b₁ b₂)

theorem D_leib (a b c : R) : DD a (b * c) = DD (a * b) c + DD (a * c) b :=
  Quot.sound (KaehlerRel.leibniz a b c)

theorem D_zero_left (b : R) : DD 0 b = 0 := by
  have := D_add_left (0 : R) 0 b
  rw [add_zero] at this
  exact eq_zero_of_self_eq_add this

theorem D_zero_right (a : R) : DD a 0 = 0 := by
  have := D_add_right a (0 : R) 0
  rw [add_zero] at this
  exact eq_zero_of_self_eq_add this

theorem D_neg_left (a b : R) : DD (-a) b = -DD a b := by
  have := D_add_left a (-a) b
  rw [add_neg_cancel, D_zero_left] at this
  exact eq_neg_of_add_eq_zero_right this.symm

theorem D_neg_right (a b : R) : DD a (-b) = -DD a b := by
  have := D_add_right a b (-b)
  rw [add_neg_cancel, D_zero_right] at this
  exact eq_neg_of_add_eq_zero_right this.symm

theorem D_neg_neg (a b : R) : DD (-a) (-b) = DD a b := by
  rw [D_neg_left, D_neg_right, neg_neg]

def phiR : RelK2Expr R → KaehlerDiff R
  | .zero => 0
  | .add a b => phiR a + phiR b
  | .neg a => -phiR a
  | .sym x y _ => DD x.eps y.re + -DD y.eps x.re

def phiL : RelK2Dual R →+ KaehlerDiff R where
  toFun := Quot.lift phiR (by
    intro a b h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | add_congr _ _ ih₁ ih₂ => simp only [phiR, ih₁, ih₂]
    | neg_congr _ ih => simp only [phiR, ih]
    | add_assoc _ _ _ => simp only [phiR] <;> abel
    | zero_add _ => simp only [phiR] <;> abel
    | add_comm _ _ => simp only [phiR] <;> abel
    | neg_add_cancel _ => simp only [phiR] <;> abel
    | ds1 x y h h' =>
        simp only [phiR, DualNum.neg, D_neg_left, D_neg_right, neg_neg] <;> abel
    | ds2 x y z hxy hxz hxyz =>
        obtain ⟨p, q⟩ := x
        obtain ⟨b, c⟩ := y
        obtain ⟨b', c'⟩ := z
        change p = 0 ∨ b = 0 at hxy
        change p = 0 ∨ b' = 0 at hxz
        rcases hxy with rfl | rfl
        · simp [phiR, DualNum.add, DualNum.mul, D_add_left, D_add_right, D_zero_left,
            D_zero_right] <;> abel
        · rcases hxz with rfl | rfl
          · simp [phiR, DualNum.add, DualNum.mul, D_add_left, D_add_right, D_zero_left,
              D_zero_right] <;> abel
          · simp [phiR, DualNum.add, DualNum.mul, D_add_left, D_add_right, D_zero_left,
              D_zero_right] <;> abel
    | ds3 x y z h1 h2 h3 =>
        obtain ⟨p, q⟩ := x
        obtain ⟨b, c⟩ := y
        obtain ⟨b', c'⟩ := z
        simp only [phiR, DualNum.mul, D_add_left]
        rw [D_leib q b b', D_leib c' p b, D_leib c p b', mul_comm c' p, mul_comm c p,
          mul_comm c' b]
        abel)
  map_zero' := rfl
  map_add' x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

def psiR : KaehlerExpr R → RelK2Dual R
  | .zero => 0
  | .add a b => psiR a + psiR b
  | .neg a => -psiR a
  | .diff a b => SS ⟨0, a⟩ ⟨b, 0⟩ (Or.inl rfl)

def psiL (hu : IsUnit (2 : R)) : KaehlerDiff R →+ RelK2Dual R where
  toFun := Quot.lift psiR (by
    intro a b h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | add_congr _ _ ih₁ ih₂ => simp only [psiR, ih₁, ih₂]
    | neg_congr _ ih => simp only [psiR, ih]
    | add_assoc _ _ _ => simp only [psiR] <;> abel
    | zero_add _ => simp only [psiR] <;> abel
    | add_comm _ _ => simp only [psiR] <;> abel
    | neg_add_cancel _ => simp only [psiR] <;> abel
    | add_left a₁ a₂ b => simp only [psiR]; exact psi_add_left a₁ a₂ b
    | add_right a b₁ b₂ => simp only [psiR]; exact psi_add_right hu a b₁ b₂
    | leibniz a b c => simp only [psiR]; exact psi_leib a b c)
  map_zero' := rfl
  map_add' x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

theorem psiL_DD (hu : IsUnit (2 : R)) (a b : R) :
    psiL hu (DD a b) = SS ⟨0, a⟩ ⟨b, 0⟩ (Or.inl rfl) := rfl

theorem phiL_SS (x y : DualNum R) (h) : phiL (SS x y h) = DD x.eps y.re + -DD y.eps x.re := rfl

theorem psi_neg_neg (hu : IsUnit (2 : R)) (c p : R) :
    SS (⟨0, -c⟩ : DualNum R) ⟨-p, 0⟩ (Or.inl rfl) = SS ⟨0, c⟩ ⟨p, 0⟩ (Or.inl rfl) :=
  congrArg (psiL hu) (D_neg_neg c p)

theorem keysecond (hu : IsUnit (2 : R)) (p q c : R) (h) :
    SS (⟨p, q⟩ : DualNum R) ⟨0, c⟩ h = -SS ⟨0, c⟩ ⟨p, 0⟩ (Or.inl rfl) := by
  have e1 := ds1c (⟨p, q⟩ : DualNum R) ⟨0, c⟩ ⟨0, -c⟩ ⟨-p, -q⟩
    (dn_ext (by simp [DualNum.neg]) (by simp [DualNum.neg]))
    (dn_ext (by simp [DualNum.neg]) (by simp [DualNum.neg])) h (Or.inl rfl)
  rw [keyfirst hu, psi_neg_neg hu] at e1
  exact eq_neg_of_add_eq_zero_left e1

theorem psi_phi (hu : IsUnit (2 : R)) (a : RelK2Expr R) :
    psiL hu (phiR a) = Quot.mk _ a := by
  induction a with
  | zero => simp only [phiR, map_zero]; rfl
  | add a b iha ihb => simp only [phiR, map_add, iha, ihb]; rfl
  | neg a ih => simp only [phiR, map_neg, ih]; rfl
  | sym x y h =>
      show psiL hu (DD x.eps y.re + -DD y.eps x.re) = SS x y h
      rw [map_add, map_neg, psiL_DD, psiL_DD]
      obtain ⟨p, q⟩ := x
      obtain ⟨b, c⟩ := y
      change p = 0 ∨ b = 0 at h
      rcases h with rfl | rfl
      · show SS ⟨0, q⟩ ⟨b, 0⟩ (Or.inl rfl) + -SS ⟨0, c⟩ ⟨0, 0⟩ (Or.inl rfl) = SS ⟨0, q⟩ ⟨b, c⟩ _
        rw [s_zero hu, neg_zero, add_zero]
        exact (keyfirst hu _ _ _).symm
      · show SS ⟨0, q⟩ ⟨0, 0⟩ (Or.inl rfl) + -SS ⟨0, c⟩ ⟨p, 0⟩ (Or.inl rfl) = SS ⟨p, q⟩ ⟨0, c⟩ _
        rw [s_zero hu, zero_add, keysecond hu]

theorem phi_psi (hu : IsUnit (2 : R)) (e : KaehlerExpr R) :
    phiL (psiL hu (Quot.mk _ e)) = Quot.mk _ e := by
  induction e with
  | zero => rfl
  | add a b iha ihb =>
      show phiL (psiL hu (Quot.mk _ a + Quot.mk _ b)) = Quot.mk _ a + Quot.mk _ b
      rw [map_add, map_add, iha, ihb]
  | neg a ih =>
      show phiL (psiL hu (-Quot.mk _ a)) = -Quot.mk _ a
      rw [map_neg, map_neg, ih]
  | diff a b =>
      show phiL (SS ⟨0, a⟩ ⟨b, 0⟩ (Or.inl rfl)) = DD a b
      rw [phiL_SS]
      simp [D_zero_left]

theorem phiR_map {S : Type} [CommRing S] (f : R →+* S) (a : RelK2Expr R) :
    phiR (a.map f) = KaehlerDiff.map f (phiR a) := by
  induction a with
  | zero => simp only [RelK2Expr.map, phiR, map_zero]
  | add a b iha ihb => simp only [RelK2Expr.map, phiR, iha, ihb, map_add]
  | neg a ih => simp only [RelK2Expr.map, phiR, ih, map_neg]
  | sym x y h => simp only [RelK2Expr.map, phiR, map_add, map_neg]; rfl

end K2

def Phi (R : CommRing2) : RelK2Dual R.carrier ≃+ KaehlerDiff R.carrier where
  toFun := phiL
  invFun := psiL R.two_isUnit
  left_inv x := Quot.inductionOn x fun a => psi_phi R.two_isUnit a
  right_inv y := Quot.inductionOn y fun e => phi_psi R.two_isUnit e
  map_add' := map_add phiL

theorem Phi_nat {R S : CommRing2} (f : R.carrier →+* S.carrier) (x : RelK2Dual R.carrier) :
    Phi S (RelK2Dual.map f x) = KaehlerDiff.map f (Phi R x) :=
  Quot.inductionOn x fun a => phiR_map f a

section Cech

variable {I : Type}

theorem cechD1_zero (F : PresheafAb I) (i j k : I) :
    cechD1 F (fun _ _ => 0) i j k = 0 := by simp [cechD1]

def h2map {F G : PresheafAb I} (f : ∀ s, F.obj s →+ G.obj s)
    (hf : ∀ s t h x, f t (F.res s t h x) = G.res s t h (f s x)) : CechH2 F →+ CechH2 G where
  toFun := Quot.lift
    (fun β => Quot.mk _ ⟨fun i j k => f _ (β.1 i j k), fun i j k l => by
      have h := congrArg (f _) (β.2 i j k l)
      simp only [cechD2, map_add, map_sub, map_zero, hf] at h
      simpa only [cechD2] using h⟩)
    (fun β₁ β₂ ⟨α, hα⟩ => Quot.sound ⟨fun i j => f _ (α i j), fun i j k => by
      have h := congrArg (f _) (hα i j k)
      simp only [cechD1, map_add, map_sub, hf] at h
      simpa only [cechD1] using h⟩)
  map_zero' := Quot.sound ⟨fun _ _ => 0, fun i j k => by simp [cechD1]⟩
  map_add' x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ =>
    Quot.sound ⟨fun _ _ => 0, fun i j k => by simp [cechD1]⟩

def h2iso {G G' : PresheafAb I} (e : ∀ s, G.obj s ≃+ G'.obj s)
    (he : ∀ s t h x, e t (G.res s t h x) = G'.res s t h (e s x)) : CechH2 G ≃+ CechH2 G' where
  toFun := h2map (fun s => (e s).toAddMonoidHom) he
  invFun := h2map (fun s => (e s).symm.toAddMonoidHom) (fun s t h y =>
    (e t).injective (by
      show e t ((e t).symm (G'.res s t h y)) = e t (G.res s t h ((e s).symm y))
      rw [AddEquiv.apply_symm_apply, he, AddEquiv.apply_symm_apply]))
  left_inv x := Quot.inductionOn x fun _ =>
    Quot.sound ⟨fun _ _ => 0, fun i j k => by simp [cechD1, h2map]⟩
  right_inv x := Quot.inductionOn x fun _ =>
    Quot.sound ⟨fun _ _ => 0, fun i j k => by simp [cechD1, h2map]⟩
  map_add' := map_add _

def cechH2Snd (F G : PresheafAb I) : CechH2 (ProdPresheaf F G) →+ CechH2 G where
  toFun := Quot.lift
    (fun β => Quot.mk _ ⟨fun i j k => (β.1 i j k).2, fun i j k l => by
      have h := congrArg Prod.snd (β.2 i j k l)
      exact h⟩)
    (fun β₁ β₂ ⟨α, hα⟩ => Quot.sound ⟨fun i j => (α i j).2, fun i j k => by
      have h := congrArg Prod.snd (hα i j k)
      exact h⟩)
  map_zero' := rfl
  map_add' x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

def h2pair (F G : PresheafAb I) (p : CechH2 F × CechH2 G) : CechH2 (ProdPresheaf F G) :=
  Quot.lift₂
    (fun β γ => Quot.mk _ ⟨fun i j k => (β.1 i j k, γ.1 i j k),
      fun i j k l => Prod.ext (β.2 i j k l) (γ.2 i j k l)⟩)
    (fun β γ₁ γ₂ ⟨α, hα⟩ => Quot.sound ⟨fun i j => (0, α i j), fun i j k =>
      Prod.ext (by
        have : β.1 i j k - β.1 i j k = cechD1 F (fun _ _ => 0) i j k := by
          rw [sub_self, cechD1_zero]
        exact this) (hα i j k)⟩)
    (fun β₁ β₂ γ ⟨α, hα⟩ => Quot.sound ⟨fun i j => (α i j, 0), fun i j k =>
      Prod.ext (hα i j k) (by
        have : γ.1 i j k - γ.1 i j k = cechD1 G (fun _ _ => 0) i j k := by
          rw [sub_self, cechD1_zero]
        exact this)⟩)
    p.1 p.2

def h2split (F G : PresheafAb I) : CechH2 (ProdPresheaf F G) ≃+ CechH2 F × CechH2 G where
  toFun x := (cechH2Fst F G x, cechH2Snd F G x)
  invFun p := h2pair F G p
  left_inv x := Quot.inductionOn x fun _ => rfl
  right_inv p := by
    obtain ⟨a, b⟩ := p
    induction a using Quot.ind
    induction b using Quot.ind
    rfl
  map_add' x y := Prod.ext (map_add _ _ _) (map_add _ _ _)

end Cech

end OMA.P_mo_30350

open OMA.P_mo_30350
theorem OMA.solution : type_of% @OMA.S_mo_30350.main := by
  refine ⟨⟨Phi, fun f x => Phi_nat f x⟩, ?_, ?_⟩
  · intro I O K2X
    let e : CechH2 (ProdPresheaf K2X (RelK2Presheaf O)) ≃+
        (CechH2 K2X × CechH2 (KaehlerPresheaf O)) :=
      (h2split K2X (RelK2Presheaf O)).trans
        (AddEquiv.prodCongr (AddEquiv.refl _)
          (h2iso (G := RelK2Presheaf O) (G' := KaehlerPresheaf O) (fun s => Phi (O.obj s))
            (fun s t h x => Phi_nat (O.res s t h) x)))
    have he : ∀ x, (e x).1 = cechH2Fst K2X (RelK2Presheaf O) x := fun x => rfl
    refine ⟨⟨e, he⟩, ?_, ?_⟩
    · intro a
      exact ⟨e.symm (a, 0), by rw [← he, AddEquiv.apply_symm_apply]⟩
    · constructor
      · intro hinj ω
        have h1 : e.symm (0, ω) = e.symm (0, 0) :=
          hinj (by rw [← he, ← he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply])
        have h2 := congrArg (fun x => (e x).2) h1
        simp only [AddEquiv.apply_symm_apply] at h2
        exact h2
      · intro hω x y hxy
        apply e.injective
        exact Prod.ext (by rw [he, he, hxy]) (by rw [hω (e x).2, hω (e y).2])
  · let kev : KaehlerExpr (Polynomial ℚ) → Polynomial ℚ := fun t =>
      KaehlerExpr.rec (motive := fun _ => Polynomial ℚ) 0 (fun _ _ u v => u + v)
        (fun _ u => -u) (fun a b => a * Polynomial.derivative b) t
    have kwd : ∀ a b, KaehlerRel (Polynomial ℚ) a b → kev a = kev b := by
      intro a b h
      induction h with
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      | add_congr _ _ ih₁ ih₂ => simp only [kev] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
      | neg_congr _ ih => simp only [kev] at ih ⊢; rw [ih]
      | add_assoc _ _ _ => simp only [kev]; ring
      | zero_add _ => simp only [kev]; ring
      | add_comm _ _ => simp only [kev]; ring
      | neg_add_cancel _ => simp only [kev]; ring
      | add_left _ _ _ => simp only [kev]; ring
      | add_right _ _ _ => simp only [kev, Polynomial.derivative_add]; ring
      | leibniz _ _ _ => simp only [kev, Polynomial.derivative_mul]; ring
    let kevL : KaehlerDiff (Polynomial ℚ) → Polynomial ℚ := Quot.lift kev kwd
    refine ⟨SS (⟨0, 1⟩ : DualNum (Polynomial ℚ)) ⟨Polynomial.X, 0⟩ (Or.inl rfl), fun hx => ?_⟩
    have h1 : kevL (phiL (SS (⟨0, 1⟩ : DualNum (Polynomial ℚ)) ⟨Polynomial.X, 0⟩
        (Or.inl rfl))) = 1 := by
      show (1 : Polynomial ℚ) * Polynomial.derivative Polynomial.X +
        -((0 : Polynomial ℚ) * Polynomial.derivative 0) = 1
      simp
    rw [hx, map_zero] at h1
    exact zero_ne_one h1
