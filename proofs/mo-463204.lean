import OMAStatements.S_mo_463204
import Mathlib

open OMA.S_mo_463204

namespace OMA.P_mo_463204

instance instMA {A : GradedF2SteenrodAlg} : Std.Associative A.mul := ⟨A.mul_assoc⟩
instance instMC {A : GradedF2SteenrodAlg} : Std.Commutative A.mul := ⟨A.mul_comm⟩
instance instAA {A : GradedF2SteenrodAlg} : Std.Associative A.add := ⟨A.add_assoc⟩
instance instAC {A : GradedF2SteenrodAlg} : Std.Commutative A.add := ⟨A.add_comm⟩

theorem add_zero' (A : GradedF2SteenrodAlg) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

theorem zero_mul' (A : GradedF2SteenrodAlg) (x : A.Carrier) : A.mul A.zero x = A.zero := by
  rw [A.mul_comm, A.mul_zero]

theorem right_distrib' (A : GradedF2SteenrodAlg) (x y z : A.Carrier) :
    A.mul (A.add x y) z = A.add (A.mul x z) (A.mul y z) := by
  rw [A.mul_comm, A.left_distrib, A.mul_comm z x, A.mul_comm z y]

theorem Sq_zero' (A : GradedF2SteenrodAlg) (k : Nat) : A.Sq k A.zero = A.zero := by
  have h := A.Sq_add k A.zero A.zero
  rw [A.zero_add, A.add_self] at h
  exact h

theorem part1a (A : GradedF2SteenrodAlg) (W : WuThomMSO3 A) :
    A.Sq 4 (A.Sq 2 W.U) = A.mul (A.add (powA A W.w2 3) (powA A W.w3 2)) W.U := by
  have h4U : A.Sq 4 W.U = A.zero := A.Sq_gt W.U_deg (by norm_num)
  have h3w : A.Sq 3 W.w2 = A.zero := A.Sq_gt W.w2_deg (by norm_num)
  have h4w : A.Sq 4 W.w2 = A.zero := A.Sq_gt W.w2_deg (by norm_num)
  have h2w : A.Sq 2 W.w2 = A.mul W.w2 W.w2 := A.Sq_top W.w2_deg
  rw [W.Sq2_U, A.Sq_mul W.w2_deg W.U_deg]
  simp only [f2Sum, A.Sq_zero, W.Sq1_w2, h2w, h3w, h4w, h4U, W.Sq3_U, W.Sq2_U, W.Sq1_U,
    A.mul_zero, zero_mul', A.zero_add, add_zero', powA, right_distrib']
  ac_rfl

theorem part1b (A : GradedF2SteenrodAlg) (W : WuThomMSO3 A) : thomObstruction A W.U = A.zero := by
  have huu : A.mul W.U W.U = A.mul W.w3 W.U := by rw [← A.Sq_top W.U_deg, W.Sq3_U]
  have e1 : powA A W.U 5 = A.mul (A.mul W.w3 W.w3) (A.mul W.U (A.mul W.U W.U)) := by
    simp only [powA]
    calc A.mul (A.mul (A.mul (A.mul W.U W.U) W.U) W.U) W.U
        = A.mul (A.mul W.U W.U) (A.mul W.U (A.mul W.U W.U)) := by ac_rfl
      _ = A.mul (A.mul W.w3 W.U) (A.mul W.U (A.mul W.w3 W.U)) := by rw [huu]
      _ = A.mul (A.mul W.w3 W.w3) (A.mul W.U (A.mul W.U W.U)) := by ac_rfl
  have e2 : A.mul (powA A W.U 2) (A.Sq 4 (A.Sq 2 W.U)) =
      A.add (A.mul (A.mul (A.mul W.w2 W.w2) W.w2) (A.mul W.U (A.mul W.U W.U)))
        (A.mul (A.mul W.w3 W.w3) (A.mul W.U (A.mul W.U W.U))) := by
    rw [part1a A W]
    simp only [powA]
    rw [right_distrib', A.left_distrib]
    ac_rfl
  have e3 : powA A (A.Sq 2 W.U) 3 =
      A.mul (A.mul (A.mul W.w2 W.w2) W.w2) (A.mul W.U (A.mul W.U W.U)) := by
    rw [W.Sq2_U]
    simp only [powA]
    ac_rfl
  have key : ∀ X Y : A.Carrier, A.add (A.add Y (A.add X Y)) X = A.zero := by
    intro X Y
    rw [show A.add (A.add Y (A.add X Y)) X = A.add (A.add X X) (A.add Y Y) by ac_rfl,
      A.add_self, A.add_self, A.zero_add]
  unfold thomObstruction
  rw [e1, e2, e3]
  exact key _ _

theorem theta_zero (A : GradedF2SteenrodAlg) : thomObstruction A A.zero = A.zero := by
  simp only [thomObstruction, powA, Sq_zero', A.mul_zero, A.zero_add]

theorem red2_nsmul {G : AbGrp} {A : GradedF2SteenrodAlg} {d : Nat} (R : Mod2Reduction G A d)
    (c : G.Carrier) : ∀ n : Nat, R.red2 (nsmul G n c) = if n % 2 = 0 then A.zero else R.red2 c
  | 0 => by rw [if_pos rfl]; exact R.map_zero
  | n + 1 => by
    show R.red2 (G.add (nsmul G n c) c) = _
    rw [R.map_add, red2_nsmul R c n]
    by_cases h : n % 2 = 0
    · rw [if_pos h, if_neg (by omega), A.zero_add]
    · rw [if_neg h, if_pos (by omega), A.add_self]

theorem red2_zsmul {G : AbGrp} {A : GradedF2SteenrodAlg} {d : Nat} (R : Mod2Reduction G A d)
    (c : G.Carrier) (ν : Int) : R.red2 (zsmul G ν c) = if ν % 2 = 0 then A.zero else R.red2 c := by
  cases ν with
  | ofNat n =>
    show R.red2 (nsmul G n c) = _
    rw [red2_nsmul]
    have e : (Int.ofNat n) = (n : Int) := rfl
    rw [e]
    by_cases h : n % 2 = 0
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  | negSucc n =>
    show R.red2 (G.neg (nsmul G (n + 1) c)) = _
    rw [R.map_neg, red2_nsmul, Int.negSucc_eq]
    by_cases h : (n + 1) % 2 = 0
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

theorem hom_theta {M A : GradedF2SteenrodAlg} (f : SteenrodHom M A) (x : M.Carrier) :
    f.toFun (thomObstruction M x) = thomObstruction A (f.toFun x) := by
  simp only [thomObstruction, powA, f.map_add, f.map_mul, f.map_Sq]

theorem part3 : ∀ (G : AbGrp) (A : GradedF2SteenrodAlg) (R : Mod2Reduction G A 3) (c : G.Carrier),
      thomObstruction A (R.red2 c) ≠ A.zero →
      ∀ ν : Int, ν % 2 ≠ 0 → ¬ AdmitsCodim3Lift G A R (zsmul G ν c) := by
  intro G A R c h ν hν hl
  obtain ⟨M, W, f, hf⟩ := hl
  apply h
  rw [red2_zsmul, if_neg hν] at hf
  rw [← hf, ← hom_theta, part1b, f.map_zero]

/-! Finite models on `Fin 32` (five basis bits). -/

def fZ : Fin 32 := ⟨0, by decide⟩
def fE (p : Nat) : Fin 32 := ⟨2 ^ p % 32, Nat.mod_lt _ (by decide)⟩
def fAd (u v : Fin 32) : Fin 32 := ⟨(u.val ^^^ v.val) % 32, Nat.mod_lt _ (by decide)⟩
def MuF (m : Nat → Nat → Nat) (u v : Fin 32) : Fin 32 := ⟨m u.val v.val % 32, Nat.mod_lt _ (by decide)⟩
def SqF (s : Nat → Nat → Nat) (k : Nat) (u : Fin 32) : Fin 32 :=
  if k < 16 then ⟨s k u.val % 32, Nat.mod_lt _ (by decide)⟩ else fZ
def IDF (deg : Nat → Nat) (d : Nat) (u : Fin 32) : Prop :=
  u = fZ ∨ ∃ p : Fin 5, deg p.val = d ∧ u = fE p.val

instance (deg : Nat → Nat) (d : Nat) (u : Fin 32) : Decidable (IDF deg d u) := by
  unfold IDF; infer_instance

theorem fAd_val (u v : Fin 32) : (fAd u v).val = u.val ^^^ v.val :=
  Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 5) u.isLt v.isLt)

theorem fAd_assoc (x y z : Fin 32) : fAd (fAd x y) z = fAd x (fAd y z) :=
  Fin.ext (by simp only [fAd_val, Nat.xor_assoc])
theorem fAd_comm (x y : Fin 32) : fAd x y = fAd y x :=
  Fin.ext (by simp only [fAd_val, Nat.xor_comm])
theorem fAd_zero (x : Fin 32) : fAd fZ x = x :=
  Fin.ext (by simp only [fAd_val, fZ, Nat.zero_xor])
theorem fAd_zero' (x : Fin 32) : fAd x fZ = x := by rw [fAd_comm, fAd_zero]
theorem fAd_self (x : Fin 32) : fAd x x = fZ :=
  Fin.ext (by simp only [fAd_val, fZ, Nat.xor_self])

theorem SqF_big (s : Nat → Nat → Nat) (k : Nat) (u : Fin 32) (hk : 16 ≤ k) : SqF s k u = fZ := by
  unfold SqF; rw [if_neg (by omega)]

theorem f2Sum_Z (n : Nat) (f : Nat → Fin 32) (h : ∀ a, a < n → f a = fZ) :
    f2Sum fZ fAd n f = fZ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show fAd (f2Sum fZ fAd n f) (f n) = fZ
    rw [ih (fun a ha => h a (by omega)), h n (by omega)]
    exact fAd_self fZ

def mkAlg (m s : Nat → Nat → Nat) (deg : Nat → Nat)
    (hma : ∀ x y z : Fin 32, MuF m (MuF m x y) z = MuF m x (MuF m y z))
    (hmc : ∀ x y : Fin 32, MuF m x y = MuF m y x)
    (hld : ∀ x y z : Fin 32, MuF m x (fAd y z) = fAd (MuF m x y) (MuF m x z))
    (hmz : ∀ x : Fin 32, MuF m x fZ = fZ)
    (hdi : ∀ p q : Fin 5, deg p.val = deg q.val → p = q)
    (hmd : ∀ p q : Fin 5, IDF deg (deg p.val + deg q.val) (MuF m (fE p.val) (fE q.val)))
    (hs0 : ∀ k : Fin 16, SqF s k.val fZ = fZ)
    (hsd : ∀ p : Fin 5, ∀ k : Fin 16, IDF deg (deg p.val + k.val) (SqF s k.val (fE p.val)))
    (hsz : ∀ x : Fin 32, SqF s 0 x = x)
    (hsa : ∀ k : Fin 16, ∀ x y : Fin 32, SqF s k.val (fAd x y) = fAd (SqF s k.val x) (SqF s k.val y))
    (hst : ∀ p : Fin 5, SqF s (deg p.val) (fE p.val) = MuF m (fE p.val) (fE p.val))
    (hsg : ∀ p : Fin 5, ∀ k : Fin 16, deg p.val < k.val → SqF s k.val (fE p.val) = fZ)
    (hcart : ∀ k : Fin 31, ∀ p q : Fin 5, SqF s k.val (MuF m (fE p.val) (fE q.val)) =
      f2Sum fZ fAd (k.val + 1) (fun a => MuF m (SqF s a (fE p.val)) (SqF s (k.val - a) (fE q.val)))) :
    GradedF2SteenrodAlg :=
  have hmz' : ∀ x : Fin 32, MuF m fZ x = fZ := fun x => by rw [hmc, hmz]
  have hsZ : ∀ k : Nat, SqF s k fZ = fZ := fun k => by
    by_cases hk : k < 16
    · exact hs0 ⟨k, hk⟩
    · exact SqF_big s k fZ (by omega)
  { Carrier := Fin 32
    zero := fZ
    add := fAd
    mul := MuF m
    add_assoc := fAd_assoc
    add_comm := fAd_comm
    zero_add := fAd_zero
    add_self := fAd_self
    mul_assoc := hma
    mul_comm := hmc
    left_distrib := hld
    mul_zero := hmz
    InDeg := IDF deg
    zero_inDeg := fun _ => Or.inl rfl
    add_inDeg := by
      intro d x y hx hy
      rcases hx with rfl | ⟨p, hp, rfl⟩
      · rw [fAd_zero]; exact hy
      rcases hy with rfl | ⟨q, hq, rfl⟩
      · rw [fAd_zero']; exact Or.inr ⟨p, hp, rfl⟩
      have := hdi p q (hp.trans hq.symm)
      subst this
      rw [fAd_self]; exact Or.inl rfl
    mul_inDeg := by
      intro i j x y hx hy
      rcases hx with rfl | ⟨p, rfl, rfl⟩
      · rw [hmz']; exact Or.inl rfl
      rcases hy with rfl | ⟨q, rfl, rfl⟩
      · rw [hmz]; exact Or.inl rfl
      exact hmd p q
    Sq := SqF s
    Sq_inDeg := by
      intro i k x hx
      rcases hx with rfl | ⟨p, rfl, rfl⟩
      · rw [hsZ]; exact Or.inl rfl
      by_cases hk : k < 16
      · exact hsd p ⟨k, hk⟩
      · rw [SqF_big s k _ (by omega)]; exact Or.inl rfl
    Sq_zero := hsz
    Sq_add := by
      intro k x y
      by_cases hk : k < 16
      · exact hsa ⟨k, hk⟩ x y
      · rw [SqF_big s k _ (by omega), SqF_big s k _ (by omega), SqF_big s k _ (by omega), fAd_self]
    Sq_top := by
      intro i x hx
      rcases hx with rfl | ⟨p, rfl, rfl⟩
      · rw [hsZ, hmz]
      exact hst p
    Sq_gt := by
      intro i k x hx hik
      rcases hx with rfl | ⟨p, rfl, rfl⟩
      · exact hsZ k
      by_cases hk : k < 16
      · exact hsg p ⟨k, hk⟩ hik
      · exact SqF_big s k _ (by omega)
    Sq_mul := by
      intro i j k x y hx hy
      rcases hx with rfl | ⟨p, rfl, rfl⟩
      · rw [hmz', hsZ]; symm
        apply f2Sum_Z; intro a _; rw [hsZ, hmz']
      rcases hy with rfl | ⟨q, rfl, rfl⟩
      · rw [hmz, hsZ]; symm
        apply f2Sum_Z; intro a _; rw [hsZ, hmz]
      by_cases hk : k < 31
      · exact hcart ⟨k, hk⟩ p q
      · rw [SqF_big s k _ (by omega)]; symm
        apply f2Sum_Z; intro a _
        by_cases ha : a < 16
        · rw [SqF_big s (k - a) _ (by omega), hmz]
        · rw [SqF_big s a _ (by omega), hmz'] }

def xs : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => xs n f ^^^ f n

def lin (f : Nat → Nat) (u : Nat) : Nat := xs 5 (fun i => if u.testBit i then f i else 0)

/-! Model 1: `x · 𝔽₂[x] / (x⁶)`, `x` in degree 3, total square `x ↦ x + x²`. -/

def m1 (u v : Nat) : Nat := ((xs 5 (fun i => if v.testBit i then u <<< i else 0)) <<< 1) % 32
def s1 (k u : Nat) : Nat :=
  lin (fun i => if k % 3 = 0 ∧ (i + 1).choose (k / 3) % 2 = 1 ∧ i + k / 3 < 5 then 2 ^ (i + k / 3)
    else 0) u
def deg1 (p : Nat) : Nat := 3 * (p + 1)

theorem m1a : ∀ x y z : Fin 32, MuF m1 (MuF m1 x y) z = MuF m1 x (MuF m1 y z) := by decide +kernel
theorem m1c : ∀ x y : Fin 32, MuF m1 x y = MuF m1 y x := by decide +kernel
theorem m1d : ∀ x y z : Fin 32, MuF m1 x (fAd y z) = fAd (MuF m1 x y) (MuF m1 x z) := by
  decide +kernel
theorem m1z : ∀ x : Fin 32, MuF m1 x fZ = fZ := by decide +kernel
theorem m1di : ∀ p q : Fin 5, deg1 p.val = deg1 q.val → p = q := by decide +kernel
theorem m1md : ∀ p q : Fin 5, IDF deg1 (deg1 p.val + deg1 q.val) (MuF m1 (fE p.val) (fE q.val)) := by
  decide +kernel
theorem m1s0 : ∀ k : Fin 16, SqF s1 k.val fZ = fZ := by decide +kernel
theorem m1sd : ∀ p : Fin 5, ∀ k : Fin 16, IDF deg1 (deg1 p.val + k.val) (SqF s1 k.val (fE p.val)) := by
  decide +kernel
theorem m1sz : ∀ x : Fin 32, SqF s1 0 x = x := by decide +kernel
theorem m1sa : ∀ k : Fin 16, ∀ x y : Fin 32,
    SqF s1 k.val (fAd x y) = fAd (SqF s1 k.val x) (SqF s1 k.val y) := by decide +kernel
theorem m1st : ∀ p : Fin 5, SqF s1 (deg1 p.val) (fE p.val) = MuF m1 (fE p.val) (fE p.val) := by
  decide +kernel
theorem m1sg : ∀ p : Fin 5, ∀ k : Fin 16, deg1 p.val < k.val → SqF s1 k.val (fE p.val) = fZ := by
  decide +kernel
theorem m1cart : ∀ k : Fin 31, ∀ p q : Fin 5, SqF s1 k.val (MuF m1 (fE p.val) (fE q.val)) =
    f2Sum fZ fAd (k.val + 1) (fun a => MuF m1 (SqF s1 a (fE p.val)) (SqF s1 (k.val - a) (fE q.val))) := by
  decide +kernel

def A1 : GradedF2SteenrodAlg :=
  mkAlg m1 s1 deg1 m1a m1c m1d m1z m1di m1md m1s0 m1sd m1sz m1sa m1st m1sg m1cart

/-! Model 2: positive part of `H*(BSO(3); 𝔽₂) = 𝔽₂[a, b]` modulo `a³` and degrees `≥ 7`. -/

def m2 (u v : Nat) : Nat :=
  4 * (u % 2 * (v % 2)) + 8 * ((u % 2 * (v / 2 % 2) + u / 2 % 2 * (v % 2)) % 2) +
    16 * (u / 2 % 2 * (v / 2 % 2))
def t2 (k i : Nat) : Nat :=
  match i, k with
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 4
  | 1, 0 => 2 | 1, 2 => 8 | 1, 3 => 16
  | 2, 0 => 4 | 2, 2 => 16
  | 3, 0 => 8 | 3, 1 => 16
  | 4, 0 => 16
  | _, _ => 0
def s2 (k u : Nat) : Nat := lin (fun i => t2 k i) u
def deg2 (p : Nat) : Nat := p + 2

theorem m2a : ∀ x y z : Fin 32, MuF m2 (MuF m2 x y) z = MuF m2 x (MuF m2 y z) := by decide +kernel
theorem m2c : ∀ x y : Fin 32, MuF m2 x y = MuF m2 y x := by decide +kernel
theorem m2d : ∀ x y z : Fin 32, MuF m2 x (fAd y z) = fAd (MuF m2 x y) (MuF m2 x z) := by
  decide +kernel
theorem m2z : ∀ x : Fin 32, MuF m2 x fZ = fZ := by decide +kernel
theorem m2di : ∀ p q : Fin 5, deg2 p.val = deg2 q.val → p = q := by decide +kernel
theorem m2md : ∀ p q : Fin 5, IDF deg2 (deg2 p.val + deg2 q.val) (MuF m2 (fE p.val) (fE q.val)) := by
  decide +kernel
theorem m2s0 : ∀ k : Fin 16, SqF s2 k.val fZ = fZ := by decide +kernel
theorem m2sd : ∀ p : Fin 5, ∀ k : Fin 16, IDF deg2 (deg2 p.val + k.val) (SqF s2 k.val (fE p.val)) := by
  decide +kernel
theorem m2sz : ∀ x : Fin 32, SqF s2 0 x = x := by decide +kernel
theorem m2sa : ∀ k : Fin 16, ∀ x y : Fin 32,
    SqF s2 k.val (fAd x y) = fAd (SqF s2 k.val x) (SqF s2 k.val y) := by decide +kernel
theorem m2st : ∀ p : Fin 5, SqF s2 (deg2 p.val) (fE p.val) = MuF m2 (fE p.val) (fE p.val) := by
  decide +kernel
theorem m2sg : ∀ p : Fin 5, ∀ k : Fin 16, deg2 p.val < k.val → SqF s2 k.val (fE p.val) = fZ := by
  decide +kernel
theorem m2cart : ∀ k : Fin 31, ∀ p q : Fin 5, SqF s2 k.val (MuF m2 (fE p.val) (fE q.val)) =
    f2Sum fZ fAd (k.val + 1) (fun a => MuF m2 (SqF s2 a (fE p.val)) (SqF s2 (k.val - a) (fE q.val))) := by
  decide +kernel

def A2 : GradedF2SteenrodAlg :=
  mkAlg m2 s2 deg2 m2a m2c m2d m2z m2di m2md m2s0 m2sd m2sz m2sa m2st m2sg m2cart

theorem w2f1 : SqF s2 1 (fE 1) = fZ := by decide +kernel
theorem w2f2 : SqF s2 2 (fE 1) = MuF m2 (fE 0) (fE 1) := by decide +kernel
theorem w2f3 : SqF s2 3 (fE 1) = MuF m2 (fE 1) (fE 1) := by decide +kernel
theorem w2f4 : SqF s2 1 (fE 0) = fE 1 := by decide +kernel
theorem w2n1 : fE 1 ≠ fZ := by decide +kernel
theorem w2n2 : SqF s2 2 (fE 1) ≠ fZ := by decide +kernel
theorem w2n3 : SqF s2 3 (fE 1) ≠ fZ := by decide +kernel

def W2 : WuThomMSO3 A2 where
  U := fE 1
  w2 := fE 0
  w3 := fE 1
  U_deg := Or.inr ⟨1, rfl, rfl⟩
  w2_deg := Or.inr ⟨0, rfl, rfl⟩
  w3_deg := Or.inr ⟨1, rfl, rfl⟩
  Sq1_U := w2f1
  Sq2_U := w2f2
  Sq3_U := w2f3
  Sq1_w2 := w2f4

/-! The group `ℤ/2` as an `AbGrp`, reducing onto `x ∈ H³`. -/

def GB : AbGrp where
  Carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  neg_add_cancel := by decide

def rB (b : Bool) : Fin 32 := cond b (fE 0) fZ

theorem rB_add : ∀ x y : Bool, rB (xor x y) = fAd (rB x) (rB y) := by decide +kernel

def R1 : Mod2Reduction GB A1 3 where
  red2 := rB
  map_zero := rfl
  map_add := rB_add
  map_neg := fun _ => rfl
  map_deg := by
    intro x
    cases x
    · exact Or.inl rfl
    · exact Or.inr ⟨0, rfl, rfl⟩

theorem th1 : thomObstruction A1 (fE 0) = fE 4 := by
  exact Fin.ext (by decide +kernel)

theorem e4ne : fE 4 ≠ fZ := by decide +kernel

theorem hne1 : thomObstruction A1 (R1.red2 true) ≠ A1.zero := by
  show thomObstruction A1 (fE 0) ≠ A1.zero
  rw [th1]
  exact e4ne

theorem h15 : A1.InDeg 15 (thomObstruction A1 (R1.red2 true)) := by
  show A1.InDeg 15 (thomObstruction A1 (fE 0))
  rw [th1]
  exact Or.inr ⟨4, rfl, rfl⟩

end OMA.P_mo_463204

open OMA.P_mo_463204

theorem OMA.solution : type_of% @OMA.S_mo_463204.main := by
  refine ⟨fun A W => ⟨part1a A W, part1b A W⟩, ?_, part3, ?_, ?_⟩
  · intro G A R c ν
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [red2_zsmul, if_neg h]; exact ⟨rfl, rfl⟩
    · rw [red2_zsmul, if_pos h]; exact ⟨rfl, theta_zero A⟩
  · exact ⟨GB, A1, R1, true, h15, hne1, part3 GB A1 R1 true hne1⟩
  · exact ⟨A2, W2, w2n1, w2n2, w2n3, part1b A2 W2⟩
