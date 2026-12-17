import OMAStatements.S_mo_17182
import Mathlib

open OMA.S_mo_17182

namespace OMA.P_mo_17182

noncomputable section

theorem k_add_zero (K : FieldCharNe23) (a : K.carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]
theorem k_mul_one (K : FieldCharNe23) (a : K.carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]
theorem k_right_distrib (K : FieldCharNe23) (a b c : K.carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]
theorem k_mul_zero (K : FieldCharNe23) (a : K.carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h2 := congrArg (K.add (K.neg (K.mul a K.zero))) h
  rw [← K.add_assoc, K.add_left_neg, K.zero_add] at h2
  exact h2
theorem k_zero_mul (K : FieldCharNe23) (a : K.carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, k_mul_zero]

instance kAddI (K : FieldCharNe23) : Add K.carrier := ⟨K.add⟩
instance kMulI (K : FieldCharNe23) : Mul K.carrier := ⟨K.mul⟩
instance kNegI (K : FieldCharNe23) : Neg K.carrier := ⟨K.neg⟩
instance kZeroI (K : FieldCharNe23) : Zero K.carrier := ⟨K.zero⟩
instance kOneI (K : FieldCharNe23) : One K.carrier := ⟨K.one⟩
instance kInvI (K : FieldCharNe23) : Inv K.carrier :=
  ⟨fun a => @ite _ (a = K.zero) (K.decEq a K.zero) K.zero (K.inv a)⟩

instance kFieldI (K : FieldCharNe23) : Field K.carrier where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  mul := (· * ·)
  one := 1
  inv := Inv.inv
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := k_add_zero K
  add_comm := K.add_comm
  neg_add_cancel := K.add_left_neg
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one := k_mul_one K
  left_distrib := K.left_distrib
  right_distrib := k_right_distrib K
  zero_mul := k_zero_mul K
  mul_zero := k_mul_zero K
  mul_comm := K.mul_comm
  nsmul := nsmulRec
  zsmul := zsmulRec
  nnqsmul := _
  qsmul := _
  exists_pair_ne := ⟨K.zero, K.one, K.zero_ne_one⟩
  mul_inv_cancel := fun a ha => by
    show K.mul a (@ite _ (a = K.zero) (K.decEq a K.zero) K.zero (K.inv a)) = K.one
    rw [@if_neg _ (K.decEq a K.zero) ha]
    exact K.mul_inv_cancel a ha
  inv_zero := by
    show @ite _ (K.zero = K.zero) (K.decEq K.zero K.zero) K.zero (K.inv K.zero) = K.zero
    rw [@if_pos _ (K.decEq K.zero K.zero) rfl]

variable {K : FieldCharNe23} {n : Nat}

theorem kadd (a b : K.carrier) : K.add a b = a + b := rfl
theorem kmul (a b : K.carrier) : K.mul a b = a * b := rfl
theorem kneg (a : K.carrier) : K.neg a = -a := rfl
theorem kzero : K.zero = (0 : K.carrier) := rfl
theorem kone : K.one = (1 : K.carrier) := rfl
theorem vA {m : Nat} (u v : Vec K m) : vecAdd K u v = u + v := rfl
theorem vS {m : Nat} (c : K.carrier) (u : Vec K m) : vecSmul K c u = c • u := rfl

theorem two_ne' (K : FieldCharNe23) : (2 : K.carrier) ≠ 0 := by
  rw [← one_add_one_eq_two]; exact K.two_ne_zero

theorem z2 {a : K.carrier} (h : 2 * a = 0) : a = 0 :=
  (mul_eq_zero.mp h).resolve_left (two_ne' K)
theorem z4 {a : K.carrier} (h : 4 * a = 0) : a = 0 := by
  have : 2 * (2 * a) = 0 := by linear_combination h
  exact z2 (z2 this)

theorem hinv2 (K : FieldCharNe23) : (2 : K.carrier)⁻¹ * 2 = 1 := inv_mul_cancel₀ (two_ne' K)


theorem bAL (B : BilinForm K n) (u v w : Vec K n) :
    B.eval (u + v) w = B.eval u w + B.eval v w := B.add_left u v w
theorem bSL (B : BilinForm K n) (c : K.carrier) (u w : Vec K n) :
    B.eval (c • u) w = c * B.eval u w := B.smul_left c u w
theorem bAR (B : BilinForm K n) (u v w : Vec K n) :
    B.eval u (v + w) = B.eval u v + B.eval u w := B.add_right u v w
theorem bSR (B : BilinForm K n) (c : K.carrier) (u w : Vec K n) :
    B.eval u (c • w) = c * B.eval u w := B.smul_right c u w
theorem lA {m : Nat} (f : LinMap K m n) (u v : Vec K m) :
    f.toFun (u + v) = f.toFun u + f.toFun v := f.map_add u v
theorem lS {m : Nat} (f : LinMap K m n) (c : K.carrier) (u : Vec K m) :
    f.toFun (c • u) = c • f.toFun u := f.map_smul c u

theorem sAlt (S : SymplecticSpace K n) (u : Vec K n) : S.form.eval u u = 0 := S.alt u
theorem sSkew (S : SymplecticSpace K n) (u v : Vec K n) :
    S.form.eval v u = - S.form.eval u v := by
  have h := sAlt S (u + v)
  rw [bAL, bAR, bAR, sAlt, sAlt] at h
  linear_combination h

theorem sSharp (S : SymplecticSpace K n) (α : Vec K n → K.carrier)
    (ha : ∀ u v, α (u + v) = α u + α v) (hs : ∀ (c : K.carrier) u, α (c • u) = c * α u)
    (u : Vec K n) : S.form.eval u (S.sharp α) = α u := S.form_sharp α ha hs u

theorem linMap_ext {m : Nat} {f g : LinMap K m n} (h : ∀ u, f.toFun u = g.toFun u) : f = g := by
  obtain ⟨f, _, _⟩ := f
  obtain ⟨g, _, _⟩ := g
  obtain rfl : f = g := funext h
  rfl

theorem alt_ext {A B : Alt2Form K n} (h : ∀ u v, A.toBilin.eval u v = B.toBilin.eval u v) :
    A = B := by
  obtain ⟨⟨a, _, _, _, _⟩, _⟩ := A
  obtain ⟨⟨b, _, _, _, _⟩, _⟩ := B
  obtain rfl : a = b := funext fun u => funext fun v => h u v
  rfl

theorem sym_ext {A B : Sym2Form K n} (h : ∀ u v, A.toBilin.eval u v = B.toBilin.eval u v) :
    A = B := by
  obtain ⟨⟨a, _, _, _, _⟩, _⟩ := A
  obtain ⟨⟨b, _, _, _, _⟩, _⟩ := B
  obtain rfl : a = b := funext fun u => funext fun v => h u v
  rfl

theorem sym3_ext {A B : Sym3Form K n} (h : ∀ u v w, A.eval u v w = B.eval u v w) : A = B := by
  obtain ⟨a, _, _, _, _⟩ := A
  obtain ⟨b, _, _, _, _⟩ := B
  obtain rfl : a = b := funext fun u => funext fun v => funext fun w => h u v w
  rfl


def toAltF (S : SymplecticSpace K n) (f : LinMap K n n) : Alt2Form K n where
  toBilin := {
    eval := fun u v => (2 : K.carrier)⁻¹ * (S.form.eval u (f.toFun v) - S.form.eval v (f.toFun u))
    add_left := fun _ _ _ => by
      simp only [vA, vS, kadd, kmul, lA, lS, bAL, bAR, bSL, bSR]; ring
    smul_left := fun _ _ _ => by
      simp only [vA, vS, kadd, kmul, lA, lS, bAL, bAR, bSL, bSR]; ring
    add_right := fun _ _ _ => by
      simp only [vA, vS, kadd, kmul, lA, lS, bAL, bAR, bSL, bSR]; ring
    smul_right := fun _ _ _ => by
      simp only [vA, vS, kadd, kmul, lA, lS, bAL, bAR, bSL, bSR]; ring }
  isAlt := fun _ _ => by simp only [kneg]; ring

def toSymF (S : SymplecticSpace K n) (f : LinMap K n n) : Sym2Form K n where
  toBilin := {
    eval := fun u v => (2 : K.carrier)⁻¹ * (S.form.eval u (f.toFun v) + S.form.eval v (f.toFun u))
    add_left := fun _ _ _ => by
      simp only [vA, vS, kadd, kmul, lA, lS, bAL, bAR, bSL, bSR]; ring
    smul_left := fun _ _ _ => by
      simp only [vA, vS, kadd, kmul, lA, lS, bAL, bAR, bSL, bSR]; ring
    add_right := fun _ _ _ => by
      simp only [vA, vS, kadd, kmul, lA, lS, bAL, bAR, bSL, bSR]; ring
    smul_right := fun _ _ _ => by
      simp only [vA, vS, kadd, kmul, lA, lS, bAL, bAR, bSL, bSR]; ring }
  isSym := fun _ _ => by ring

def pv (S : SymplecticSpace K n) (A : Alt2Form K n) (B : Sym2Form K n) (v : Vec K n) : Vec K n :=
  S.sharp (fun u => A.toBilin.eval u v + B.toBilin.eval u v)

theorem pvE (S : SymplecticSpace K n) (A : Alt2Form K n) (B : Sym2Form K n) (u v : Vec K n) :
    S.form.eval u (pv S A B v) = A.toBilin.eval u v + B.toBilin.eval u v :=
  sSharp S _ (fun a b => by rw [bAL, bAL]; ring) (fun c a => by rw [bSL, bSL]; ring) u

def fromPairF (S : SymplecticSpace K n) (A : Alt2Form K n) (B : Sym2Form K n) : LinMap K n n where
  toFun := pv S A B
  map_add := fun v w => S.sharp_unique _ _ fun u => by
    simp only [vA, vS, kadd, kmul, bAR, bSR, pvE]; ring
  map_smul := fun c v => S.sharp_unique _ _ fun u => by
    simp only [vA, vS, kadd, kmul, bAR, bSR, pvE]; ring

theorem endSplit (S : SymplecticSpace K n) : HasSymplecticEndSplitting K n S := by
  refine ⟨toAltF S, toSymF S, fromPairF S, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    apply linMap_ext
    intro v
    apply S.sharp_unique
    intro u
    simp only [fromPairF, toAltF, toSymF, pvE]
    linear_combination (S.form.eval u (f.toFun v)) * hinv2 K
  · intro A B
    apply alt_ext
    intro u v
    have hA : A.toBilin.eval v u = -A.toBilin.eval u v := A.isAlt v u
    have hB : B.toBilin.eval v u = B.toBilin.eval u v := B.isSym v u
    simp only [fromPairF, toAltF, pvE]
    rw [hA, hB]
    linear_combination (A.toBilin.eval u v) * hinv2 K
  · intro A B
    apply sym_ext
    intro u v
    have hA : A.toBilin.eval v u = -A.toBilin.eval u v := A.isAlt v u
    have hB : B.toBilin.eval v u = B.toBilin.eval u v := B.isSym v u
    simp only [fromPairF, toSymF, pvE]
    rw [hA, hB]
    linear_combination (B.toBilin.eval u v) * hinv2 K
  · intro u v
    simp only [toAltF, linId]
    rw [sSkew S u v]
    linear_combination (S.form.eval u v) * hinv2 K
  · apply sym_ext
    intro u v
    simp only [toSymF, linId, zeroSym2Form, kzero]
    rw [sSkew S u v]
    ring


theorem c_rot (C : Sym3Form K n) (u v w : Vec K n) : C.eval u v w = C.eval w u v :=
  (C.sym12 u v w).trans ((C.sym23 v u w).trans ((C.sym12 v w u).trans (C.sym23 w v u)))

theorem c1A (C : Sym3Form K n) (a b v w : Vec K n) :
    C.eval (a + b) v w = C.eval a v w + C.eval b v w := C.add_first a b v w
theorem c1S (C : Sym3Form K n) (c : K.carrier) (a v w : Vec K n) :
    C.eval (c • a) v w = c * C.eval a v w := C.smul_first c a v w
theorem c3A (C : Sym3Form K n) (u v a b : Vec K n) :
    C.eval u v (a + b) = C.eval u v a + C.eval u v b := by
  rw [c_rot C u v (a + b), c1A, ← c_rot C u v a, ← c_rot C u v b]
theorem c3S (C : Sym3Form K n) (c : K.carrier) (u v a : Vec K n) :
    C.eval u v (c • a) = c * C.eval u v a := by
  rw [c_rot C u v (c • a), c1S, ← c_rot C u v a]

def q (S : SymplecticSpace K n) (C : Sym3Form K n) (u v : Vec K n) : Vec K n :=
  S.sharp (fun w => -(C.eval u v w))

theorem qE' (S : SymplecticSpace K n) (C : Sym3Form K n) (u v x : Vec K n) :
    S.form.eval x (q S C u v) = -(C.eval u v x) :=
  sSharp S _ (fun a b => by rw [c3A]; ring) (fun c a => by rw [c3S]; ring) x

theorem qE (S : SymplecticSpace K n) (C : Sym3Form K n) (u v w : Vec K n) :
    S.form.eval (q S C u v) w = C.eval u v w := by
  rw [sSkew S w, qE']; ring

def inclF (S : SymplecticSpace K n) (C : Sym3Form K n) : Sym2ToVec K n where
  eval := q S C
  add_left := fun _ _ _ => S.sharp_unique _ _ fun x => by
    simp only [vA, vS, kadd, kmul, bAR, bSR, qE', c1A, c1S]; ring
  smul_left := fun _ _ _ => S.sharp_unique _ _ fun x => by
    simp only [vA, vS, kadd, kmul, bAR, bSR, qE', c1A, c1S]; ring
  sym := fun u v => by
    unfold q
    congr 1
    funext w
    rw [C.sym12]

def zero3 : Sym3Form K n where
  eval := fun _ _ _ => 0
  add_first := fun _ _ _ _ => by simp only [kadd, add_zero]
  smul_first := fun _ _ _ _ => by simp only [kmul, mul_zero]
  sym12 := fun _ _ _ => rfl
  sym23 := fun _ _ _ => rfl

def projF (S : SymplecticSpace K n) (α : Sym2ToVec K n) : Sym3Form K n := by
  classical
  exact if h : (∀ u v w, S.form.eval (α.eval u v) w = S.form.eval (α.eval u w) v) then
    { eval := fun u v w => S.form.eval (α.eval u v) w
      add_first := fun _ _ _ _ => by rw [α.add_left, S.form.add_left]
      smul_first := fun _ _ _ _ => by rw [α.smul_left, S.form.smul_left]
      sym12 := fun u v _ => by rw [α.sym u v]
      sym23 := h }
  else zero3

theorem cubSplit (S : SymplecticSpace K n) : HasCubicSymmetrySplitting K n S := by
  refine ⟨inclF S, projF S, ?_, ?_⟩
  · intro C
    have hinv : ∀ u v w, S.form.eval ((inclF S C).eval u v) w
        = S.form.eval ((inclF S C).eval u w) v := by
      intro u v w
      show S.form.eval (q S C u v) w = S.form.eval (q S C u w) v
      rw [qE, qE, C.sym23]
    unfold projF
    rw [dif_pos hinv]
    apply sym3_ext
    intro u v w
    show S.form.eval (q S C u v) w = C.eval u v w
    exact qE S C u v w
  · intro α
    constructor
    · intro h u v w
      unfold projF
      rw [dif_pos h]
    · intro H u v w
      rw [← H u v w, ← H u w v]
      exact (projF S α).sym23 u v w


def eH (K : FieldCharNe23) : Vec K 3 := ![1, 0, 0]
def eE (K : FieldCharNe23) : Vec K 3 := ![0, 1, 0]
def eF (K : FieldCharNe23) : Vec K 3 := ![0, 0, 1]

theorem bH0 : eH K 0 = 1 := rfl
theorem bH1 : eH K 1 = 0 := rfl
theorem bH2 : eH K 2 = 0 := rfl
theorem bE0 : eE K 0 = 0 := rfl
theorem bE1 : eE K 1 = 1 := rfl
theorem bE2 : eE K 2 = 0 := rfl
theorem bF0 : eF K 0 = 0 := rfl
theorem bF1 : eF K 1 = 0 := rfl
theorem bF2 : eF K 2 = 1 := rfl

theorem cbr0 (u v : Vec K 3) : sl2Bracket K u v 0 = u 1 * v 2 + -(u 2 * v 1) := rfl
theorem cbr1 (u v : Vec K 3) : sl2Bracket K u v 1 = (1 + 1) * (u 0 * v 1 + -(u 1 * v 0)) := rfl
theorem cbr2 (u v : Vec K 3) : sl2Bracket K u v 2 = (1 + 1) * (u 2 * v 0 + -(u 0 * v 2)) := rfl
theorem cfm (u v : Vec K 3) :
    sl2FormEval K u v = (1 + 1) * (u 0 * v 0) + (u 1 * v 2 + u 2 * v 1) := rfl

theorem v3ext {u v : Vec K 3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  funext i
  fin_cases i
  exacts [h0, h1, h2]

theorem decomp (x : Vec K 3) : x = x 0 • eH K + x 1 • eE K + x 2 • eF K := by
  apply v3ext <;>
  simp only [cbr0, cbr1, cbr2, cfm, bH0, bH1, bH2, bE0, bE1, bE2, bF0, bF1, bF2, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.zero_apply, vA, vS, kadd, kmul, kneg, kzero,
    kone] <;> ring

def sl2L (K : FieldCharNe23) : QuadraticLieAlg K 3 where
  br := sl2Bracket K
  br_add_left := fun _ _ _ => by
    apply v3ext <;>
    simp only [cbr0, cbr1, cbr2, cfm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
      Pi.zero_apply, vA, vS, kadd, kmul, kneg, kzero, kone] <;> ring
  br_smul_left := fun _ _ _ => by
    apply v3ext <;>
    simp only [cbr0, cbr1, cbr2, cfm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
      Pi.zero_apply, vA, vS, kadd, kmul, kneg, kzero, kone] <;> ring
  br_add_right := fun _ _ _ => by
    apply v3ext <;>
    simp only [cbr0, cbr1, cbr2, cfm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
      Pi.zero_apply, vA, vS, kadd, kmul, kneg, kzero, kone] <;> ring
  br_smul_right := fun _ _ _ => by
    apply v3ext <;>
    simp only [cbr0, cbr1, cbr2, cfm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
      Pi.zero_apply, vA, vS, kadd, kmul, kneg, kzero, kone] <;> ring
  br_alt := fun _ => by
    apply v3ext <;>
    simp only [cbr0, cbr1, cbr2, cfm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
      Pi.zero_apply, vA, vS, kadd, kmul, kneg, kzero, kone] <;> ring
  jacobi := fun _ _ _ => by
    apply v3ext <;>
    simp only [cbr0, cbr1, cbr2, cfm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
      Pi.zero_apply, vA, vS, kadd, kmul, kneg, kzero, kone] <;> ring
  form := {
    eval := sl2FormEval K
    add_left := fun _ _ _ => by
      simp only [cfm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vA, vS, kadd, kmul]; ring
    smul_left := fun _ _ _ => by
      simp only [cfm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vA, vS, kadd, kmul]; ring
    add_right := fun _ _ _ => by
      simp only [cfm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vA, vS, kadd, kmul]; ring
    smul_right := fun _ _ _ => by
      simp only [cfm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vA, vS, kadd, kmul]; ring }
  form_sym := fun _ _ => by simp only [cfm]; ring
  form_nondeg := fun u h => by
    have h0 := h (eH K)
    have h1 := h (eF K)
    have h2 := h (eE K)
    simp only [cfm, bH0, bH1, bH2, bE0, bE1, bE2, bF0, bF1, bF2, kzero] at h0 h1 h2
    apply v3ext
    · exact z2 (by linear_combination h0)
    · show u 1 = 0
      linear_combination h1
    · show u 2 = 0
      linear_combination h2
  form_inv := fun _ _ _ => by
    simp only [cbr0, cbr1, cbr2, cfm]; ring

theorem linQ (f : LinMap K 3 3) (a : Vec K 3) :
    f.toFun a = a 0 • f.toFun (eH K) + a 1 • f.toFun (eE K) + a 2 • f.toFun (eF K) := by
  conv_lhs => rw [decomp a]
  rw [lA, lA, lS, lS, lS]

theorem vs1 (K : FieldCharNe23) : VogelSimple1 (sl2L K) := by
  intro f hf
  have hHE : f.toFun (sl2Bracket K (eH K) (eE K)) = sl2Bracket K (eH K) (f.toFun (eE K)) :=
    hf (eH K) (eE K)
  have hHF : f.toFun (sl2Bracket K (eH K) (eF K)) = sl2Bracket K (eH K) (f.toFun (eF K)) :=
    hf (eH K) (eF K)
  have hEF : f.toFun (sl2Bracket K (eE K) (eF K)) = sl2Bracket K (eE K) (f.toFun (eF K)) :=
    hf (eE K) (eF K)
  have hFE : f.toFun (sl2Bracket K (eF K) (eE K)) = sl2Bracket K (eF K) (f.toFun (eE K)) :=
    hf (eF K) (eE K)
  rw [linQ f] at hHE hHF hEF hFE
  have e1 := congrFun hHE 0
  have e2 := congrFun hHE 2
  have e3 := congrFun hHF 0
  have e4 := congrFun hHF 1
  have e5 := congrFun hEF 0
  have e6 := congrFun hEF 2
  have e7 := congrFun hFE 0
  have e8 := congrFun hFE 1
  simp only [cbr0, cbr1, cbr2, bH0, bH1, bH2, bE0, bE1, bE2, bF0, bF1, bF2, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at e1 e2 e3 e4 e5 e6 e7 e8
  have ha0 : f.toFun (eE K) 0 = 0 := z2 (by linear_combination e1)
  have ha2 : f.toFun (eE K) 2 = 0 := z4 (by linear_combination e2)
  have hb0 : f.toFun (eF K) 0 = 0 := z2 (by linear_combination -e3)
  have hb1 : f.toFun (eF K) 1 = 0 := z4 (by linear_combination -e4)
  have hd0b : f.toFun (eH K) 0 = f.toFun (eF K) 2 := by linear_combination e5
  have hd2 : f.toFun (eH K) 2 = 0 := by linear_combination e6
  have hd0 : f.toFun (eH K) 0 = f.toFun (eE K) 1 := by linear_combination -e7
  have hd1 : f.toFun (eH K) 1 = 0 := by linear_combination -e8
  have hb2 : f.toFun (eF K) 2 = f.toFun (eE K) 1 := by linear_combination hd0 - hd0b
  refine ⟨f.toFun (eE K) 1, fun x => ?_⟩
  rw [linQ f x]
  apply v3ext <;>
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vS, ha0, ha2, hb0, hb1, hb2, hd0, hd1,
    hd2] <;> ring

theorem exp2 (Ψ : Vec K 3 → Vec K 3 → Vec K 3)
    (hal : ∀ a b c, Ψ (a + b) c = Ψ a c + Ψ b c)
    (hsl : ∀ (r : K.carrier) a c, Ψ (r • a) c = r • Ψ a c)
    (har : ∀ a b c, Ψ a (b + c) = Ψ a b + Ψ a c)
    (hsr : ∀ (r : K.carrier) a c, Ψ a (r • c) = r • Ψ a c)
    (halt : ∀ a, Ψ a a = 0) (x y : Vec K 3) :
    Ψ x y = (x 0 * y 1 - x 1 * y 0) • Ψ (eH K) (eE K) + (x 0 * y 2 - x 2 * y 0) • Ψ (eH K) (eF K)
      + (x 1 * y 2 - x 2 * y 1) • Ψ (eE K) (eF K) := by
  have sk : ∀ a b, Ψ b a = -Ψ a b := by
    intro a b
    have h := halt (a + b)
    rw [hal, har, har, halt, halt, zero_add, add_zero] at h
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h
  conv_lhs => rw [decomp x, decomp y]
  simp only [hal, har, hsl, hsr, halt, smul_zero, add_zero, zero_add]
  rw [sk (eH K) (eE K), sk (eH K) (eF K), sk (eE K) (eF K)]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  ring

theorem vs2 (K : FieldCharNe23) : VogelSimple2 (sl2L K) := by
  intro φ
  have P := exp2 (K := K) φ.eval φ.add_left φ.smul_left φ.add_right φ.smul_right φ.alt
  have eq : ∀ x y z, sl2Bracket K x (φ.eval y z)
      = φ.eval (sl2Bracket K x y) z + φ.eval y (sl2Bracket K x z) := φ.equivariant
  have q1 := eq (eH K) (eH K) (eE K)
  have q2 := eq (eH K) (eH K) (eF K)
  have q3 := eq (eH K) (eE K) (eF K)
  have q4 := eq (eE K) (eH K) (eF K)
  have q5 := eq (eF K) (eH K) (eE K)
  rw [P (sl2Bracket K (eH K) (eH K)) (eE K), P (eH K) (sl2Bracket K (eH K) (eE K))] at q1
  rw [P (sl2Bracket K (eH K) (eH K)) (eF K), P (eH K) (sl2Bracket K (eH K) (eF K))] at q2
  rw [P (sl2Bracket K (eH K) (eE K)) (eF K), P (eE K) (sl2Bracket K (eH K) (eF K))] at q3
  rw [P (sl2Bracket K (eE K) (eH K)) (eF K), P (eH K) (sl2Bracket K (eE K) (eF K))] at q4
  rw [P (sl2Bracket K (eF K) (eH K)) (eE K), P (eH K) (sl2Bracket K (eF K) (eE K))] at q5
  have e1 := congrFun q1 0
  have e2 := congrFun q1 2
  have e3 := congrFun q2 0
  have e4 := congrFun q2 1
  have e5 := congrFun q3 1
  have e6 := congrFun q3 2
  have e7 := congrFun q4 0
  have e8 := congrFun q5 0
  simp only [cbr0, cbr1, cbr2, bH0, bH1, bH2, bE0, bE1, bE2, bF0, bF1, bF2, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at e1 e2 e3 e4 e5 e6 e7 e8
  have hv0 : φ.eval (eH K) (eE K) 0 = 0 := z2 (by linear_combination -e1)
  have hv2 : φ.eval (eH K) (eE K) 2 = 0 := z4 (by linear_combination -e2)
  have hw0 : φ.eval (eH K) (eF K) 0 = 0 := z2 (by linear_combination e3)
  have hw1 : φ.eval (eH K) (eF K) 1 = 0 := z4 (by linear_combination e4)
  have hz1 : φ.eval (eE K) (eF K) 1 = 0 := z2 (by linear_combination e5)
  have hz2 : φ.eval (eE K) (eF K) 2 = 0 := z2 (by linear_combination -e6)
  have hw2 : φ.eval (eH K) (eF K) 2 = -2 * φ.eval (eE K) (eF K) 0 := by linear_combination e7
  have hv1 : φ.eval (eH K) (eE K) 1 = 2 * φ.eval (eE K) (eF K) 0 := by linear_combination -e8
  refine ⟨φ.eval (eE K) (eF K) 0, fun x y => ?_⟩
  show φ.eval x y = vecSmul K (φ.eval (eE K) (eF K) 0) (sl2Bracket K x y)
  rw [P x y]
  apply v3ext <;>
  simp only [cbr0, cbr1, cbr2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vS, hv0, hv1, hv2, hw0,
    hw1, hw2, hz1, hz2] <;> ring


theorem split_le' {m n : Nat} (s : LinSplitInj K m n) : m ≤ n := by
  let g : (Fin m → K.carrier) →ₗ[K.carrier] (Fin n → K.carrier) :=
    { toFun := s.incl.toFun
      map_add' := fun a b => s.incl.map_add a b
      map_smul' := fun c a => s.incl.map_smul c a }
  have hg : Function.Injective g := fun a b h =>
    calc a = s.retr.toFun (s.incl.toFun a) := (s.retr_incl a).symm
      _ = s.retr.toFun (s.incl.toFun b) := congrArg s.retr.toFun h
      _ = b := s.retr_incl b
  have := LinearMap.finrank_le_finrank_of_injective hg
  simpa using this

def eqSplit {m n : Nat} (e : LinEquiv K m n) : LinSplitInj K n m :=
  ⟨e.invMap, e.toMap, e.right_inv⟩

def ratK : FieldCharNe23 where
  carrier := ℚ
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := Inv.inv
  decEq := inferInstance
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_comm := mul_comm
  left_distrib := mul_add
  zero_ne_one := zero_ne_one
  mul_inv_cancel := fun _ h => mul_inv_cancel₀ h
  two_ne_zero := by norm_num
  three_ne_zero := by norm_num

end

end OMA.P_mo_17182

open OMA.P_mo_17182

theorem OMA.solution : type_of% @OMA.S_mo_17182.main := by
  refine ⟨⟨ratK⟩, fun K n S => ⟨endSplit S, cubSplit S⟩,
    fun K => ⟨sl2L K, rfl, rfl, vs1 K, vs2 K⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · intro K D h hV
    obtain ⟨e⟩ := hV 2
    have h1 := split_le' (eqSplit e)
    have h2 := split_le' (D.omega2Summand 2)
    omega
  · intro K D hD
    have h22 : D.hodge.dim 2 2 = 232 := by rw [hD]; decide
    have h02 : D.hodge.dim 0 2 = 1 := by rw [hD]; decide
    have h3 := split_le' (D.omega2Summand 2)
    refine ⟨by omega, ?_⟩
    intro hV
    obtain ⟨e⟩ := hV 2
    have h1 := split_le' (eqSplit e)
    omega
  · intro K D h hV
    obtain ⟨e⟩ := hV
    have h1 := split_le' (eqSplit e)
    have h2 := split_le' D.sym3Summand
    omega
