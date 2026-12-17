import OMAStatements.S_mo_507226
import Mathlib.Tactic.Abel

open OMA.S_mo_507226

namespace OMA.P_mo_507226

instance instAdd (V : F2Space) : Add V.Carrier := ⟨V.add⟩
instance instZero (V : F2Space) : Zero V.Carrier := ⟨V.zero⟩
instance instNeg (V : F2Space) : Neg V.Carrier := ⟨fun a => a⟩

instance instACG (V : F2Space) : AddCommGroup V.Carrier where
  add_assoc := V.add_assoc
  zero_add := V.zero_add
  add_zero := fun a => by
    show V.add a V.zero = a
    rw [V.add_comm]; exact V.zero_add a
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := V.add_self
  add_comm := V.add_comm

theorem add_eq (V : F2Space) (a b : V.Carrier) : V.add a b = a + b := rfl
theorem zero_eq (V : F2Space) : V.zero = (0 : V.Carrier) := rfl
theorem self_add (V : F2Space) (a : V.Carrier) : a + a = 0 := V.add_self a

theorem fadd {V W : F2Space} (f : F2LinearMap V W) (a b : V.Carrier) :
    f.toFun (a + b) = f.toFun a + f.toFun b := f.map_add a b

theorem eq_of_add {V : F2Space} {a b : V.Carrier} (h : a + b = 0) : a = b := by
  have := eq_neg_of_add_eq_zero_left h
  rw [this]; rfl

theorem quot_mk_eq {α : Type} {p : α → Prop} {r : Subtype p → Subtype p → Prop}
    {a b : Subtype p} (h : a.val = b.val) : Quot.mk r a = Quot.mk r b :=
  congrArg _ (Subtype.ext h)

theorem part1 (C : Multicomplex) :
      (∀ x, totalDiffFun C (totalDiffFun C x) = C.space.zero) ∧
      (∀ x, InKer C.space C.d0 x → InKer C.space C.d0 (C.d1.toFun x)) ∧
      (∀ x, InIm C.space C.d0 x → InIm C.space C.d0 (C.d1.toFun x)) ∧
      (∀ x, InKer C.space C.d0 x → InIm C.space C.d0 (C.d1.toFun (C.d1.toFun x))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have h00 := C.d0_sq x
    have h01 := C.d0_d1 x
    have h02 := C.d0_d2_d1_sq x
    have h12 := C.d1_d2 x
    have h22 := C.d2_sq x
    simp only [totalDiffFun, add_eq, zero_eq, fadd] at h00 h01 h02 h12 h22 ⊢
    generalize C.d0.toFun (C.d0.toFun x) = a00 at *
    generalize C.d0.toFun (C.d1.toFun x) = a01 at *
    generalize C.d0.toFun (C.d2.toFun x) = a02 at *
    generalize C.d1.toFun (C.d0.toFun x) = a10 at *
    generalize C.d1.toFun (C.d1.toFun x) = a11 at *
    generalize C.d1.toFun (C.d2.toFun x) = a12 at *
    generalize C.d2.toFun (C.d0.toFun x) = a20 at *
    generalize C.d2.toFun (C.d1.toFun x) = a21 at *
    generalize C.d2.toFun (C.d2.toFun x) = a22 at *
    calc _ = a00 + (a01 + a10) + (a02 + a11 + a20) + (a12 + a21) + a22 := by abel
      _ = 0 := by rw [h00, h01, h02, h12, h22]; simp
  · intro x hx
    unfold InKer at *
    have h := C.d0_d1 x
    rw [hx, C.d1.map_zero] at h
    simp only [add_eq, zero_eq, add_zero] at h ⊢
    exact h
  · intro x hx
    unfold InIm at *
    obtain ⟨y, rfl⟩ := hx
    refine ⟨C.d1.toFun y, ?_⟩
    have h := C.d0_d1 y
    simp only [add_eq, zero_eq] at h
    exact eq_of_add h
  · intro x hx
    unfold InKer at hx
    unfold InIm
    refine ⟨C.d2.toFun x, ?_⟩
    have h := C.d0_d2_d1_sq x
    rw [hx, C.d2.map_zero] at h
    simp only [add_eq, zero_eq, add_zero] at h
    exact eq_of_add h

section P2
variable {A B : Multicomplex}

theorem e1_map (F : FilteredMap A B) (x : A.space.Carrier) (hx : InKer A.space A.d0 x) :
    InKer B.space B.d0 (F.f0.toFun x) := by
  unfold InKer at *
  rw [F.comm0, hx, F.f0.map_zero]

theorem e1_rel (F : FilteredMap A B) (a b : A.space.Carrier)
    (h : InIm A.space A.d0 (A.space.add a b)) :
    InIm B.space B.d0 (B.space.add (F.f0.toFun a) (F.f0.toFun b)) := by
  unfold InIm at *
  obtain ⟨y, hy⟩ := h
  exact ⟨F.f0.toFun y, by rw [F.comm0, hy, F.f0.map_add]⟩

def e1Fun (F : FilteredMap A B) : E1Page A → E1Page B :=
  Quot.lift (fun a => Quot.mk _ ⟨F.f0.toFun a.val, e1_map F a.val a.prop⟩)
    (fun a b h => Quot.sound (e1_rel F a.val b.val h))

theorem e2_cyc (F : FilteredMap A B) (x : A.space.Carrier) (hx : IsE2Cycle A x) :
    IsE2Cycle B (F.f0.toFun x) := by
  unfold IsE2Cycle at *
  obtain ⟨hk, hy0⟩ := hx
  refine ⟨e1_map F x hk, ?_⟩
  unfold InKer at hk
  unfold InIm at *
  obtain ⟨y, hy⟩ := hy0
  refine ⟨B.space.add (F.f0.toFun y) (F.f1.toFun x), ?_⟩
  have h := F.comm1 x
  rw [hk, F.f1.map_zero, ← hy, ← F.comm0] at h
  rw [B.d0.map_add]
  simp only [add_eq, zero_eq, add_zero] at h ⊢
  rw [← h, add_comm (B.d0.toFun (F.f1.toFun x)), add_assoc, self_add, add_zero]

theorem e2_rel (F : FilteredMap A B) (a b : A.space.Carrier)
    (h : IsE2Boundary A (A.space.add a b)) :
    IsE2Boundary B (B.space.add (F.f0.toFun a) (F.f0.toFun b)) := by
  unfold IsE2Boundary InKer at *
  obtain ⟨u, v, hu, huv⟩ := h
  refine ⟨F.f0.toFun u, B.space.add (F.f0.toFun v) (F.f1.toFun u), ?_, ?_⟩
  · rw [F.comm0, hu, F.f0.map_zero]
  · have h := F.comm1 u
    rw [hu, F.f1.map_zero] at h
    rw [← F.f0.map_add, ← huv, F.f0.map_add, ← F.comm0, B.d0.map_add]
    simp only [add_eq, zero_eq, add_zero] at h ⊢
    rw [← h, add_assoc]

def e2Fun (F : FilteredMap A B) : E2Page A → E2Page B :=
  Quot.lift (fun a => Quot.mk _ ⟨F.f0.toFun a.val, e2_cyc F a.val a.prop⟩)
    (fun a b h => Quot.sound (e2_rel F a.val b.val h))

theorem tot_add (F : FilteredMap A B) (a b : A.space.Carrier) :
    filteredTotal F (A.space.add a b) =
      B.space.add (filteredTotal F a) (filteredTotal F b) := by
  unfold filteredTotal
  rw [F.f0.map_add, F.f1.map_add, F.f2.map_add]
  simp only [add_eq]
  abel

theorem tot_zero (F : FilteredMap A B) : filteredTotal F A.space.zero = B.space.zero := by
  unfold filteredTotal
  rw [F.f0.map_zero, F.f1.map_zero, F.f2.map_zero]
  simp only [add_eq, zero_eq, add_zero]

theorem tot_comm (F : FilteredMap A B) (x : A.space.Carrier) :
    totalDiffFun B (filteredTotal F x) = filteredTotal F (totalDiffFun A x) := F.comm_tot x

theorem ei_cyc (F : FilteredMap A B) (x : A.space.Carrier) (hx : totalDiffFun A x = A.space.zero) :
    totalDiffFun B (filteredTotal F x) = B.space.zero := by
  rw [tot_comm, hx, tot_zero]

def eiFun (F : FilteredMap A B) : EInfPage A → EInfPage B :=
  Quot.lift (fun a => Quot.mk _ ⟨filteredTotal F a.val, ei_cyc F a.val a.prop⟩)
    (fun a b h => Quot.sound (by
      obtain ⟨y, hy⟩ := h
      exact ⟨filteredTotal F y, by rw [tot_comm, hy, tot_add]⟩))

theorem part2 (h : FilteredIso A B) :
      TypeBijection (E1Page A) (E1Page B) ∧
      TypeBijection (E2Page A) (E2Page B) ∧
      TypeBijection (EInfPage A) (EInfPage B) := by
  unfold FilteredIso at h
  obtain ⟨F, G, h1, h2, h3, h4⟩ := h
  unfold TypeBijection
  refine ⟨⟨e1Fun F, e1Fun G, ?_, ?_⟩, ⟨e2Fun F, e2Fun G, ?_, ?_⟩, ⟨eiFun F, eiFun G, ?_, ?_⟩⟩
  · intro q; obtain ⟨a⟩ := q; exact quot_mk_eq (h1 a.val)
  · intro q; obtain ⟨a⟩ := q; exact quot_mk_eq (h2 a.val)
  · intro q; obtain ⟨a⟩ := q; exact quot_mk_eq (h1 a.val)
  · intro q; obtain ⟨a⟩ := q; exact quot_mk_eq (h2 a.val)
  · intro q; obtain ⟨a⟩ := q; exact quot_mk_eq (h3 a.val)
  · intro q; obtain ⟨a⟩ := q; exact quot_mk_eq (h4 a.val)

end P2

def bx : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

theorem bx_assoc : ∀ a b c : Bool, bx (bx a b) c = bx a (bx b c) := by decide
theorem bx_comm : ∀ a b : Bool, bx a b = bx b a := by decide
theorem bx_self : ∀ a : Bool, bx a a = false := by decide
theorem bx_eq : ∀ a b : Bool, bx a b = false → a = b := by decide

abbrev B4 := Bool × Bool × Bool × Bool

def V4 : F2Space where
  Carrier := B4
  zero := (false, false, false, false)
  add := fun x y => (bx x.1 y.1, bx x.2.1 y.2.1, bx x.2.2.1 y.2.2.1, bx x.2.2.2 y.2.2.2)
  add_assoc := by
    intro a b c
    obtain ⟨a1, a2, a3, a4⟩ := a
    obtain ⟨b1, b2, b3, b4⟩ := b
    obtain ⟨c1, c2, c3, c4⟩ := c
    simp only [bx_assoc]
  add_comm := by
    intro a b
    obtain ⟨a1, a2, a3, a4⟩ := a
    obtain ⟨b1, b2, b3, b4⟩ := b
    simp only [bx_comm a1, bx_comm a2, bx_comm a3, bx_comm a4]
  zero_add := by
    intro a
    obtain ⟨a1, a2, a3, a4⟩ := a
    rfl
  add_self := by
    intro a
    obtain ⟨a1, a2, a3, a4⟩ := a
    simp only [bx_self]

def d0f (x : B4) : B4 := (false, x.1, false, false)
def phf (x : B4) : B4 := (false, false, false, x.2.2.1)
def zf (_ : B4) : B4 := (false, false, false, false)

def D0 : F2LinearMap V4 V4 := ⟨d0f, rfl, fun _ _ => rfl⟩
def PH : F2LinearMap V4 V4 := ⟨phf, rfl, fun _ _ => rfl⟩
def ZM : F2LinearMap V4 V4 := ⟨zf, rfl, fun _ _ => rfl⟩

def MX : Multicomplex where
  space := V4
  d0 := D0
  d1 := PH
  d2 := ZM
  d0_sq := fun _ => rfl
  d0_d1 := fun _ => rfl
  d0_d2_d1_sq := fun _ => rfl
  d1_d2 := fun _ => rfl
  d2_sq := fun _ => rfl

def MY : Multicomplex where
  space := V4
  d0 := D0
  d1 := ZM
  d2 := PH
  d0_sq := fun _ => rfl
  d0_d1 := fun _ => rfl
  d0_d2_d1_sq := fun _ => rfl
  d1_d2 := fun _ => rfl
  d2_sq := fun _ => rfl

theorem htot : ∀ x : B4, totalDiffFun MX x = totalDiffFun MY x := by
  intro x
  obtain ⟨a, b, c, d⟩ := x
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem nontriv : MX.d0.toFun ((true, false, false, false) : B4) ≠ MX.space.zero := by
  intro h
  exact Bool.noConfusion (congrArg (fun p : B4 => p.2.1) h)

theorem nontrivY : MY.d0.toFun ((true, false, false, false) : B4) ≠ MY.space.zero := nontriv

theorem e1bij : TypeBijection (E1Page MX) (E1Page MY) :=
  ⟨fun q => q, fun q => q, fun _ => rfl, fun _ => rfl⟩

def eiF : EInfPage MX → EInfPage MY :=
  Quot.lift (fun a => Quot.mk _ ⟨a.val, (htot a.val).symm.trans a.prop⟩)
    (fun a b h => Quot.sound (by
      obtain ⟨y, hy⟩ := h
      exact ⟨y, (htot y).symm.trans hy⟩))

def eiB : EInfPage MY → EInfPage MX :=
  Quot.lift (fun a => Quot.mk _ ⟨a.val, (htot a.val).trans a.prop⟩)
    (fun a b h => Quot.sound (by
      obtain ⟨y, hy⟩ := h
      exact ⟨y, (htot y).trans hy⟩))

theorem eibij : TypeBijection (EInfPage MX) (EInfPage MY) := by
  refine ⟨eiF, eiB, ?_, ?_⟩
  · intro q; obtain ⟨a⟩ := q; rfl
  · intro q; obtain ⟨a⟩ := q; rfl

theorem cyc_form (a : B4) (ha : IsE2Cycle MX a) : a.1 = false ∧ a.2.2.1 = false := by
  obtain ⟨hk, y, hy⟩ := ha
  exact ⟨congrArg (fun p : B4 => p.2.1) hk, (congrArg (fun p : B4 => p.2.2.2) hy).symm⟩

theorem hrel (a2 a4 b2 b4 : Bool) :
    IsE2Boundary MX (MX.space.add ((false, a2, false, a4) : B4) ((false, b2, false, b4) : B4)) := by
  refine ⟨((false, false, bx a4 b4, false) : B4), ((bx a2 b2, false, false, false) : B4), rfl, ?_⟩
  cases a2 <;> cases a4 <;> cases b2 <;> cases b4 <;> rfl

theorem e2X_sub (p q : E2Page MX) : p = q := by
  obtain ⟨⟨⟨a1, a2, a3, a4⟩, ha⟩⟩ := p
  obtain ⟨⟨⟨b1, b2, b3, b4⟩, hb⟩⟩ := q
  obtain ⟨ha1, ha3⟩ := cyc_form _ ha
  obtain ⟨hb1, hb3⟩ := cyc_form _ hb
  simp only at ha1 ha3 hb1 hb3
  subst ha1 ha3 hb1 hb3
  exact Quot.sound (hrel a2 a4 b2 b4)

def invY : E2Page MY → Bool :=
  Quot.lift (fun a => a.val.2.2.1) (fun a b h => by
    obtain ⟨u, v, _, huv⟩ := h
    exact bx_eq _ _ (congrArg (fun p : B4 => p.2.2.1) huv).symm)

theorem cycY0 : IsE2Cycle MY ((false, false, false, false) : B4) :=
  ⟨rfl, ⟨((false, false, false, false) : B4), rfl⟩⟩

theorem cycY1 : IsE2Cycle MY ((false, false, true, false) : B4) :=
  ⟨rfl, ⟨((false, false, false, false) : B4), rfl⟩⟩

theorem e2nbij : ¬ TypeBijection (E2Page MX) (E2Page MY) := by
  rintro ⟨fwd, bwd, _, hbf⟩
  let p : E2Page MY := Quot.mk _ ⟨_, cycY0⟩
  let q : E2Page MY := Quot.mk _ ⟨_, cycY1⟩
  have hpq : p = q := by
    calc p = fwd (bwd p) := (hbf p).symm
      _ = fwd (bwd q) := by rw [e2X_sub (bwd p) (bwd q)]
      _ = q := hbf q
  exact Bool.noConfusion (congrArg invY hpq)

end OMA.P_mo_507226

open OMA.P_mo_507226 in
theorem OMA.solution : type_of% @OMA.S_mo_507226.main := by
  refine ⟨fun C => part1 C, fun A B h => part2 h, MX, MY, ⟨_, nontriv⟩, ⟨_, nontrivY⟩,
    e1bij, eibij, e2nbij, ?_⟩
  intro h
  exact e2nbij (part2 h).2.1
