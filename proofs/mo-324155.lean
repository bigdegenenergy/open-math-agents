import OMAStatements.S_mo_324155
import Mathlib.Algebra.Group.End
import Mathlib.Logic.Equiv.Sum

open OMA.S_mo_324155

namespace OMA.P_mo_324155

/-! Part 1 -/

def gz : Z4Elem → Bool
  | .e0 => false
  | .e1 => false
  | .e2 => true
  | .e3 => true

theorem inj1 (S : OrthSystem) (d : Nat) : IsInjective (inclZ2_FH S d) := by
  intro a b h
  have h' := congrArg (fun p : (FHGroup S d).Carrier => gz p.1.2) h
  cases a <;> cases b <;> first | rfl | exact h'

theorem surj1 (S : OrthSystem) (d : Nat) : IsSurjective (projO_FH S d) := by
  intro A
  cases h : (S.det d).toFun A
  · exact ⟨⟨(A, .e0), h⟩, rfl⟩
  · exact ⟨⟨(A, .e1), h⟩, rfl⟩

theorem exact1 (S : OrthSystem) (d : Nat) : IsExactAt (inclZ2_FH S d) (projO_FH S d) := by
  intro p
  constructor
  · intro h
    obtain ⟨⟨A, j⟩, hp⟩ := p
    have hp' : (S.det d).toFun A = sqZ4.toFun j := hp
    have h' : A = (S.O d).one := h
    subst h'
    rw [(S.det d).map_one] at hp'
    cases j
    · exact ⟨false, rfl⟩
    · exact absurd hp' Bool.false_ne_true
    · exact ⟨true, rfl⟩
    · exact absurd hp' Bool.false_ne_true
  · rintro ⟨b, rfl⟩
    rfl

theorem inj2 (S : OrthSystem) (d : Nat) : IsInjective (inclSO_FH S d) := by
  intro a b h
  exact Subtype.ext (congrArg (fun p : (FHGroup S d).Carrier => p.1.1) h)

theorem surj2 (S : OrthSystem) (d : Nat) (hd : d ≥ 1) : IsSurjective (projZ4_FH S d) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hT := S.blockDiag_det d' (S.O d').one true
  rw [(S.det d').map_one] at hT
  have h1 : (S.det (d' + 1)).toFun (S.O (d' + 1)).one = false := (S.det (d' + 1)).map_one
  intro j
  cases j
  · exact ⟨⟨((S.O (d' + 1)).one, .e0), h1⟩, rfl⟩
  · exact ⟨⟨(S.blockDiag d' (S.O d').one true, .e1), hT⟩, rfl⟩
  · exact ⟨⟨((S.O (d' + 1)).one, .e2), h1⟩, rfl⟩
  · exact ⟨⟨(S.blockDiag d' (S.O d').one true, .e3), hT⟩, rfl⟩

theorem exact2 (S : OrthSystem) (d : Nat) : IsExactAt (inclSO_FH S d) (projZ4_FH S d) := by
  intro p
  constructor
  · intro h
    obtain ⟨⟨A, j⟩, hp⟩ := p
    have h' : j = Z4Elem.e0 := h
    subst h'
    exact ⟨⟨A, hp⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    rfl

theorem injphi (S : OrthSystem) (d : Nat) : IsInjective (phiFH S d) := by
  intro a b h
  have h1 := congrArg (fun p : (FHGroup S (d + 1)).Carrier => p.1.1) h
  have h2 := congrArg (fun p : (FHGroup S (d + 1)).Carrier => p.1.2) h
  obtain ⟨hA, _⟩ := S.blockDiag_inj d a.1.1 b.1.1 (sqZ4.toFun a.2) (sqZ4.toFun b.2) h1
  exact Prod.ext (Subtype.ext hA) h2

theorem part1 (S : OrthSystem) (d : Nat) :
      IsShortExact (inclZ2_FH S d) (projO_FH S d) ∧
      (d ≥ 1 → IsShortExact (inclSO_FH S d) (projZ4_FH S d)) ∧
      IsInjective (phiFH S d) ∧
      (∀ (A : (SO S d).Carrier) (j : Z4.Carrier),
        (projO_FH S (d + 1)).toFun ((phiFH S d).toFun (A, j)) =
          S.blockDiag d ((inclSO S d).toFun A) (sqZ4.toFun j)) ∧
      (∀ (A : (SO S d).Carrier) (j : Z4.Carrier),
        (FHGroup S (d + 2)).mul (rotFH S d)
          ((FHGroup S (d + 2)).mul ((stabFH S (d + 1)).toFun ((phiFH S d).toFun (A, j)))
            ((FHGroup S (d + 2)).inv (rotFH S d))) =
          (phiFH S (d + 1)).toFun ((stabSO S d).toFun A, j)) := by
  refine ⟨⟨inj1 S d, surj1 S d, exact1 S d⟩, fun hd => ⟨inj2 S d, surj2 S d hd, exact2 S d⟩,
    injphi S d, fun A j => rfl, fun A j => ?_⟩
  exact Subtype.ext (Prod.ext (S.rot_conj_blockDiag d A.1 (sqZ4.toFun j)) (by cases j <;> rfl))

/-! Part 2 -/

def X : Nat → Type
  | 0 => Empty
  | d + 1 => X d ⊕ Bool

def eB : Bool → Equiv.Perm Bool
  | false => 1
  | true => Equiv.swap true false

theorem eB_mul (a b : Bool) : eB (xor a b) = eB a * eB b := by
  cases a <;> cases b <;> simp [eB, Equiv.swap_mul_self]

theorem eB_inv (a : Bool) : (eB a)⁻¹ = eB a := by
  cases a <;> simp [eB, Equiv.swap_inv]

theorem bxa (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bfx (a : Bool) : xor false a = a := by cases a <;> rfl

theorem bxf (a : Bool) : xor a false = a := by cases a <;> rfl

theorem bxx (a : Bool) : xor a a = false := by cases a <;> rfl

theorem bx4 (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem bx2 (a e : Bool) : xor false (xor (xor a e) false) = xor a e := by
  cases a <;> cases e <;> rfl

def PG (α : Type) : Grp where
  Carrier := Bool × Equiv.Perm α
  mul p q := (xor p.1 q.1, p.2 * q.2)
  one := (false, 1)
  inv p := (p.1, p.2⁻¹)
  mul_assoc a b c := Prod.ext (bxa _ _ _) (mul_assoc _ _ _)
  one_mul a := Prod.ext (bfx _) (one_mul _)
  mul_one a := Prod.ext (bxf _) (mul_one _)
  inv_mul a := Prod.ext (bxx _) (inv_mul_cancel _)
  mul_inv a := Prod.ext (bxx _) (mul_inv_cancel _)

def stP {α : Type} (p : Bool × Equiv.Perm α) : Bool × Equiv.Perm (α ⊕ Bool) :=
  (p.1, Equiv.Perm.sumCongr p.2 1)

def bdP {α : Type} (p : Bool × Equiv.Perm α) (e : Bool) : Bool × Equiv.Perm (α ⊕ Bool) :=
  (xor p.1 e, Equiv.Perm.sumCongr p.2 (eB e))

theorem sc_mul1 {α : Type} (a b : Equiv.Perm α) :
    Equiv.Perm.sumCongr (a * b) (1 : Equiv.Perm Bool) =
      Equiv.Perm.sumCongr a 1 * Equiv.Perm.sumCongr b 1 := by
  rw [Equiv.Perm.sumCongr_mul, mul_one]

theorem sc_inv1 {α : Type} (a : Equiv.Perm α) :
    Equiv.Perm.sumCongr a⁻¹ (1 : Equiv.Perm Bool) = (Equiv.Perm.sumCongr a 1)⁻¹ := by
  rw [Equiv.Perm.sumCongr_inv, inv_one]

theorem bd_mul {α : Type} (a b : Equiv.Perm α) (e1 e2 : Bool) :
    Equiv.Perm.sumCongr (a * b) (eB (xor e1 e2)) =
      Equiv.Perm.sumCongr a (eB e1) * Equiv.Perm.sumCongr b (eB e2) := by
  rw [eB_mul, Equiv.Perm.sumCongr_mul]

theorem bd_inv {α : Type} (a : Equiv.Perm α) (e : Bool) :
    Equiv.Perm.sumCongr a⁻¹ (eB e) = (Equiv.Perm.sumCongr a (eB e))⁻¹ := by
  rw [Equiv.Perm.sumCongr_inv, eB_inv]

theorem stP_mul {α : Type} (p q : (PG α).Carrier) :
    stP ((PG α).mul p q) = (PG (α ⊕ Bool)).mul (stP p) (stP q) :=
  Prod.ext rfl (sc_mul1 p.2 q.2)

theorem stP_one {α : Type} : stP (PG α).one = (PG (α ⊕ Bool)).one :=
  Prod.ext rfl (Equiv.Perm.sumCongr_one (α := α) (β := Bool))

theorem stP_inv {α : Type} (p : (PG α).Carrier) :
    stP ((PG α).inv p) = (PG (α ⊕ Bool)).inv (stP p) :=
  Prod.ext rfl (sc_inv1 p.2)

theorem bdP_false {α : Type} (A : (PG α).Carrier) : bdP A false = stP A :=
  Prod.ext (bxf A.1) rfl

theorem bdP_mul {α : Type} (A₁ A₂ : (PG α).Carrier) (e1 e2 : Bool) :
    bdP ((PG α).mul A₁ A₂) (Z2.mul e1 e2) = (PG (α ⊕ Bool)).mul (bdP A₁ e1) (bdP A₂ e2) :=
  Prod.ext (bx4 _ _ _ _) (bd_mul A₁.2 A₂.2 e1 e2)

theorem bdP_one {α : Type} : bdP (PG α).one false = (PG (α ⊕ Bool)).one :=
  Prod.ext rfl (Equiv.Perm.sumCongr_one (α := α) (β := Bool))

theorem bdP_inv {α : Type} (A : (PG α).Carrier) (e : Bool) :
    bdP ((PG α).inv A) e = (PG (α ⊕ Bool)).inv (bdP A e) :=
  Prod.ext rfl (bd_inv A.2 e)

theorem bdP_inj {α : Type} (A₁ A₂ : Bool × Equiv.Perm α) (e1 e2 : Bool)
    (h : bdP A₁ e1 = bdP A₂ e2) : A₁ = A₂ ∧ e1 = e2 := by
  obtain ⟨a1, p1⟩ := A₁
  obtain ⟨a2, p2⟩ := A₂
  have h1 : xor a1 e1 = xor a2 e2 := congrArg Prod.fst h
  have h2 : Equiv.Perm.sumCongr p1 (eB e1) = Equiv.Perm.sumCongr p2 (eB e2) :=
    congrArg Prod.snd h
  have hp : p1 = p2 := Equiv.ext fun x => by
    have := congrArg (fun f : Equiv.Perm (α ⊕ Bool) => f (Sum.inl x)) h2
    simpa [Equiv.Perm.sumCongr_apply] using this
  have he : e1 = e2 := by
    have := congrArg (fun f : Equiv.Perm (α ⊕ Bool) => f (Sum.inr true)) h2
    cases e1 <;> cases e2 <;> first | rfl | simp [eB, Equiv.Perm.sumCongr_apply] at this
  subst hp he
  refine ⟨?_, rfl⟩
  cases a1 <;> cases a2 <;> cases e1 <;> first | rfl | exact absurd h1 (by decide)

def rf {α : Type} : (α ⊕ Bool) ⊕ Bool → (α ⊕ Bool) ⊕ Bool
  | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl x)
  | Sum.inl (Sum.inr b) => Sum.inr b
  | Sum.inr b => Sum.inl (Sum.inr b)

theorem rf_rf {α : Type} (x : (α ⊕ Bool) ⊕ Bool) : rf (rf x) = x := by
  rcases x with ((x | b) | b) <;> rfl

def rP (α : Type) : Equiv.Perm ((α ⊕ Bool) ⊕ Bool) := ⟨rf, rf, rf_rf, rf_rf⟩

theorem rconj {α : Type} (p : Equiv.Perm α) (e : Bool) :
    rP α * (Equiv.Perm.sumCongr (Equiv.Perm.sumCongr p (eB e)) 1 * (rP α)⁻¹) =
      Equiv.Perm.sumCongr (Equiv.Perm.sumCongr p 1) (eB e) := by
  ext x
  rcases x with ((x | b) | b) <;> rfl

theorem rconjP {α : Type} (A : Bool × Equiv.Perm α) (e : Bool) :
    (PG ((α ⊕ Bool) ⊕ Bool)).mul (false, rP α)
      ((PG ((α ⊕ Bool) ⊕ Bool)).mul (stP (bdP A e))
        ((PG ((α ⊕ Bool) ⊕ Bool)).inv (false, rP α))) = bdP (stP A) e :=
  Prod.ext (bx2 A.1 e) (rconj A.2 e)

def OG (d : Nat) : Grp := PG (X d)

def detG (d : Nat) : GrpHom (OG d) Z2 :=
  ⟨fun p => p.1, fun _ _ => rfl, rfl, fun _ => rfl⟩

def stabG (d : Nat) : GrpHom (OG d) (OG (d + 1)) :=
  ⟨@stP (X d), @stP_mul (X d), @stP_one (X d), @stP_inv (X d)⟩

def orth : OrthSystem where
  O d := OG d
  det d := detG d
  stab d := stabG d
  det_stab _ _ := rfl
  blockDiag d := @bdP (X d)
  blockDiag_false d A := @bdP_false (X d) A
  blockDiag_mul d A₁ A₂ ε₁ ε₂ := @bdP_mul (X d) A₁ A₂ ε₁ ε₂
  blockDiag_one d := @bdP_one (X d)
  blockDiag_inv d A ε := @bdP_inv (X d) A ε
  blockDiag_det _ _ _ := rfl
  blockDiag_inj d A₁ A₂ ε₁ ε₂ h := @bdP_inj (X d) A₁ A₂ ε₁ ε₂ h
  rot d := (false, rP (X d))
  det_rot _ := rfl
  rot_conj_blockDiag d A ε := @rconjP (X d) A ε

/-! Part 3 -/

def shInv (D : SeqGrpSys) : SeqColim (shiftSeqSys D) → SeqColim D :=
  Quot.lift (fun p => Quot.mk (SeqColimStep D) ⟨p.1 + 1, p.2⟩)
    (fun _ _ h => by
      cases h with
      | step d x => exact Quot.sound (SeqColimStep.step (D := D) (d + 1) x))

theorem shInv_left (D : SeqGrpSys) (x : SeqColim D) : shInv D (seqColimShift D x) = x := by
  induction x using Quot.ind with
  | mk p => exact (Quot.sound (SeqColimStep.step (D := D) p.1 p.2)).symm

theorem shInv_right (D : SeqGrpSys) (y : SeqColim (shiftSeqSys D)) :
    seqColimShift D (shInv D y) = y := by
  induction y using Quot.ind with
  | mk q => exact (Quot.sound (SeqColimStep.step (D := shiftSeqSys D) q.1 q.2)).symm

theorem shiftBij (D : SeqGrpSys) :
    (∀ x y, seqColimShift D x = seqColimShift D y → x = y) ∧
    (∀ y, ∃ x, seqColimShift D x = y) := by
  refine ⟨fun x y h => ?_, fun y => ⟨shInv D y, shInv_right D y⟩⟩
  rw [← shInv_left D x, h, shInv_left D y]

theorem grp_eq_of (G : Grp) (x y : G.Carrier) (h : G.mul x (G.inv y) = G.one) : x = y := by
  rw [← G.mul_one x, ← G.inv_mul y, ← G.mul_assoc, h, G.one_mul]

theorem five {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Grp}
    (a₁ : GrpHom A₁ A₂) (a₂ : GrpHom A₂ A₃) (a₃ : GrpHom A₃ A₄) (a₄ : GrpHom A₄ A₅)
    (b₁ : GrpHom B₁ B₂) (b₂ : GrpHom B₂ B₃) (b₃ : GrpHom B₃ B₄) (b₄ : GrpHom B₄ B₅)
    (g₁ : GrpHom A₁ B₁) (g₂ : GrpHom A₂ B₂) (g₃ : GrpHom A₃ B₃)
    (g₄ : GrpHom A₄ B₄) (g₅ : GrpHom A₅ B₅)
    (ha₁ : IsExactAt a₁ a₂) (ha₂ : IsExactAt a₂ a₃) (ha₃ : IsExactAt a₃ a₄)
    (hb₁ : IsExactAt b₁ b₂) (hb₂ : IsExactAt b₂ b₃) (hb₃ : IsExactAt b₃ b₄)
    (c₁ : ∀ x, g₂.toFun (a₁.toFun x) = b₁.toFun (g₁.toFun x))
    (c₂ : ∀ x, g₃.toFun (a₂.toFun x) = b₂.toFun (g₂.toFun x))
    (c₃ : ∀ x, g₄.toFun (a₃.toFun x) = b₃.toFun (g₃.toFun x))
    (c₄ : ∀ x, g₅.toFun (a₄.toFun x) = b₄.toFun (g₄.toFun x))
    (s₁ : IsSurjective g₁) (i₂ : IsGrpIso g₂) (i₄ : IsGrpIso g₄) (j₅ : IsInjective g₅) :
    IsGrpIso g₃ := by
  have ker : ∀ z, g₃.toFun z = B₃.one → z = A₃.one := by
    intro z hz
    have h4 : a₃.toFun z = A₄.one := by
      apply i₄.1
      rw [c₃, hz, b₃.map_one, g₄.map_one]
    obtain ⟨w, hw⟩ := (ha₂ z).1 h4
    have h2 : b₂.toFun (g₂.toFun w) = B₃.one := by rw [← c₂, hw, hz]
    obtain ⟨v, hv⟩ := (hb₁ _).1 h2
    obtain ⟨u, rfl⟩ := s₁ v
    have hu : a₁.toFun u = w := i₂.1 _ _ (by rw [c₁, hv])
    rw [← hw, ← hu]
    exact (ha₁ _).2 ⟨u, rfl⟩
  refine ⟨fun x y hxy => ?_, fun b => ?_⟩
  · refine grp_eq_of A₃ x y (ker _ ?_)
    rw [g₃.map_mul, g₃.map_inv, hxy, B₃.mul_inv]
  · obtain ⟨a, ha⟩ := i₄.2 (b₃.toFun b)
    have h5 : a₄.toFun a = A₅.one := by
      apply j₅
      rw [c₄, ha, g₅.map_one]
      exact (hb₃ _).2 ⟨b, rfl⟩
    obtain ⟨x, hx⟩ := (ha₃ a).1 h5
    have h3 : b₃.toFun (B₃.mul b (B₃.inv (g₃.toFun x))) = B₄.one := by
      rw [b₃.map_mul, b₃.map_inv, ← c₃, hx, ha, B₄.mul_inv]
    obtain ⟨y, hy⟩ := (hb₂ _).1 h3
    obtain ⟨w, rfl⟩ := i₂.2 y
    refine ⟨A₃.mul (a₂.toFun w) x, ?_⟩
    rw [g₃.map_mul, c₂, hy, B₃.mul_assoc, B₃.inv_mul, B₃.mul_one]

def idH (G : Grp) : GrpHom G G := ⟨id, fun _ _ => rfl, rfl, fun _ => rfl⟩

def trivH (G : Grp) : GrpHom G Z2 := ⟨fun _ => false, fun _ _ => rfl, rfl, fun _ => rfl⟩

theorem idIso (G : Grp) : IsGrpIso (idH G) := ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩

theorem ex0 {A B : Grp} (f : GrpHom A B) (h : IsSurjective f) : IsExactAt f (trivH B) :=
  fun b => ⟨fun _ => h b, fun _ => rfl⟩

theorem weq (S : OrthSystem) (C : ClassifyingSpaceSystem S) : IsWeakEquiv C C.BPhi := by
  intro k
  cases k with
  | zero =>
    exact five (C.seq_conn_prod 0) (C.seq_incl_prod 0) (C.seq_proj_prod 0) (trivH _)
      (C.seq_conn_BE 0) (C.seq_incl_BE 0) (C.seq_proj_BE 0) (trivH _)
      (idH _) (C.shift_BSO 0) (C.piMap 0 C.BPhi) (idH _) (idH Z2)
      (C.exact_prod_1 0) (C.exact_prod_2 0) (ex0 _ C.surj_proj_prod_0)
      (C.exact_BE_1 0) (C.exact_BE_2 0) (ex0 _ C.surj_proj_BE_0)
      (fun x => C.comm_conn 0 x) (fun x => C.comm_incl 0 x) (fun x => (C.comm_proj 0 x).symm)
      (fun _ => rfl)
      (fun b => ⟨b, rfl⟩) (C.shift_BSO_iso 0) (idIso _) (fun _ _ h => h)
  | succ k =>
    exact five (C.seq_conn_prod (k + 1)) (C.seq_incl_prod (k + 1)) (C.seq_proj_prod (k + 1))
      (C.seq_conn_prod k)
      (C.seq_conn_BE (k + 1)) (C.seq_incl_BE (k + 1)) (C.seq_proj_BE (k + 1)) (C.seq_conn_BE k)
      (idH _) (C.shift_BSO (k + 1)) (C.piMap (k + 1) C.BPhi) (idH _) (C.shift_BSO k)
      (C.exact_prod_1 (k + 1)) (C.exact_prod_2 (k + 1)) (C.exact_prod_3 k)
      (C.exact_BE_1 (k + 1)) (C.exact_BE_2 (k + 1)) (C.exact_BE_3 k)
      (fun x => C.comm_conn (k + 1) x) (fun x => C.comm_incl (k + 1) x)
      (fun x => (C.comm_proj (k + 1) x).symm) (fun x => C.comm_conn k x)
      (fun b => ⟨b, rfl⟩) (C.shift_BSO_iso (k + 1)) (idIso _) (C.shift_BSO_iso k).1

/-! Part 4 -/

theorem part4 (S : OrthSystem) (C : ClassifyingSpaceSystem S) (T : ThomSpectrumSystem S C) :
      T.SpecEquiv (MTSO T) (MSO T) ∧
      T.SpecEquiv (MTE T) (T.smash (MTSO T) (ThomBZ4_1_minus_sigma T)) ∧
      T.SpecEquiv (MTE T) (T.smash (MSO T) (ThomBZ4_1_minus_sigma T)) ∧
      T.SpecEquiv (MTE T) (T.smash (MSO T) (T.susp (ThomBZ4_minus_sigma T))) := by
  have h1 : T.SpecEquiv (MTSO T) (MSO T) := by
    have := T.thom_weakEquiv T.inv_BSO T.V_SO T.inv_BSO_weakEquiv
    rw [T.pullback_inv_BSO] at this
    exact this
  have h2 : T.SpecEquiv (MTE T) (T.smash (MTSO T) (ThomBZ4_1_minus_sigma T)) := by
    have := T.thom_weakEquiv C.BPhi (T.negBundle T.V_E) (weq S C)
    rw [T.pullback_BPhi_negV] at this
    exact T.equiv_trans (T.equiv_symm this) (T.thom_extSum _ _)
  have h3 : T.SpecEquiv (MTE T) (T.smash (MSO T) (ThomBZ4_1_minus_sigma T)) :=
    T.equiv_trans h2 (T.smash_congr h1 (T.equiv_refl _))
  have h4 : T.SpecEquiv (MTE T) (T.smash (MSO T) (T.susp (ThomBZ4_minus_sigma T))) :=
    T.equiv_trans h3 (T.smash_congr (T.equiv_refl _) (T.thom_addTriv1 (T.negBundle T.sigma)))
  exact ⟨h1, h2, h3, h4⟩

/-! Part 5 -/

theorem part5 : IsCoboundary2 Z4 (cup1 Z4 sqZ4.toFun sqZ4.toFun) ∧
    ¬ IsCoboundary2 Z2 (cup1 Z2 id id) := by
  refine ⟨⟨gz, fun g h => by cases g <;> cases h <;> rfl⟩, ?_⟩
  rintro ⟨c, hc⟩
  have h1 : xor (xor (c true) (c true)) (c false) = true := hc true true
  have h2 : xor (xor (c false) (c false)) (c false) = false := hc false false
  revert h1 h2
  generalize c true = t
  generalize c false = f
  cases t <;> cases f <;> decide

end OMA.P_mo_324155

theorem OMA.solution : type_of% @OMA.S_mo_324155.main := by
  exact ⟨fun S d => OMA.P_mo_324155.part1 S d, ⟨OMA.P_mo_324155.orth⟩,
    ⟨OMA.P_mo_324155.shiftBij, OMA.P_mo_324155.five, OMA.P_mo_324155.weq⟩,
    OMA.P_mo_324155.part4, OMA.P_mo_324155.part5⟩
