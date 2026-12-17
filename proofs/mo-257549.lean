import OMAStatements.S_mo_257549
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic

open OMA.S_mo_257549

namespace OMA.P_mo_257549

instance (B : WittBase) : CommRing B.W :=
  letI : Add B.W := ⟨B.add⟩
  letI : Mul B.W := ⟨B.mul⟩
  letI : Neg B.W := ⟨B.neg⟩
  letI : Zero B.W := ⟨B.zero⟩
  letI : One B.W := ⟨B.one⟩
  CommRing.ofMinimalAxioms B.add_assoc B.zero_add B.add_left_neg
    B.mul_assoc B.mul_comm B.one_mul B.left_distrib

lemma swapInv (B : WittBase) : B.σInv B.α = B.σ B.α := by
  rw [← B.σInv_σ (B.σ B.α), B.σ_σ_α]

lemma invMul (B : WittBase) (x y : B.W) :
    B.σInv (B.mul x y) = B.mul (B.σInv x) (B.σInv y) := by
  apply (Function.LeftInverse.injective B.σInv_σ)
  rw [B.σ_σInv, B.σ_mul, B.σ_σInv, B.σ_σInv]

lemma mulLC (B : WittBase) (a b c : B.W) :
    B.mul a (B.mul b c) = B.mul b (B.mul a c) := mul_left_comm a b c

lemma invP (B : WittBase) : B.σInv B.p = B.p := by
  exact (congrArg B.σInv B.σ_p.symm).trans (B.σInv_σ B.p)

@[simp] lemma leftCat {B : WittBase} {m n} (x : Fin m → B.W) (y : Fin n → B.W) :
    vecLeft (vecConcat x y) = x := by
  funext i
  simp [vecLeft, vecConcat, i.isLt]

@[simp] lemma rightCat {B : WittBase} {m n} (x : Fin m → B.W) (y : Fin n → B.W) :
    vecRight (vecConcat x y) = y := by
  funext i
  have h : ¬ m + i.val < m := by omega
  simp [vecRight, vecConcat, h]

@[simp] lemma catParts {B : WittBase} {m n} (x : Fin (m+n) → B.W) :
    vecConcat (vecLeft x) (vecRight x) = x := by
  funext i
  unfold vecConcat
  split
  · rfl
  · rename_i h
    simp [vecRight, Nat.add_sub_of_le (Nat.le_of_not_lt h)]

def perm (flip : Bool) (i : Fin 4) : Fin 4 :=
  if flip then ![0, 3, 2, 1] i else ![0, 2, 1, 3] i

def permIso (B : WittBase) (flip : Bool) :
    DieudonneIso (if flip then case1Model B else case2Sig20Model B)
      (dmDirectSum (supersingularRank2 B) (supersingularRank2 B)) := by
  let f : (Fin 4 → B.W) → (Fin 4 → B.W) := fun x i => x (perm flip i)
  cases flip <;>
    refine ⟨f, f, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> funext i <;> fin_cases i <;> rfl

lemma ssRank2 (B : WittBase) : (supersingularRank2 B).isSuperspecial := by
  intro y
  constructor <;> rintro ⟨x, rfl⟩
  · exact ⟨fun i => B.σ (B.σ (x i)), by funext i; fin_cases i <;>
        simp [supersingularRank2, B.σInv_σ]⟩
  · exact ⟨fun i => B.σInv (B.σInv (x i)), by funext i; fin_cases i <;>
        simp [supersingularRank2, B.σ_σInv]⟩

lemma ssTransfer {B : WittBase} {M N : DieudonneModule B} (e : DieudonneIso M N)
    (hn : N.isSuperspecial) : M.isSuperspecial := by
  intro y
  constructor <;> rintro ⟨x, rfl⟩
  · obtain ⟨z, hz⟩ := (hn _).mp ⟨e.toFun x, (e.map_F x).symm⟩
    refine ⟨e.invFun z, (Function.LeftInverse.injective e.left_inv) ?_⟩
    rwa [e.map_V, e.right_inv]
  · obtain ⟨z, hz⟩ := (hn _).mpr ⟨e.toFun x, (e.map_V x).symm⟩
    refine ⟨e.invFun z, (Function.LeftInverse.injective e.left_inv) ?_⟩
    rwa [e.map_F, e.right_inv]

lemma ssSum (B : WittBase) :
    (dmDirectSum (supersingularRank2 B) (supersingularRank2 B)).isSuperspecial := by
  intro y
  constructor <;> rintro ⟨x, rfl⟩
  · obtain ⟨l, hl⟩ := (ssRank2 B _).mp ⟨vecLeft x, rfl⟩
    obtain ⟨r, hr⟩ := (ssRank2 B _).mp ⟨vecRight x, rfl⟩
    exact ⟨vecConcat l r, by simp only [dmDirectSum, leftCat, rightCat, hl, hr]⟩
  · obtain ⟨l, hl⟩ := (ssRank2 B _).mpr ⟨vecLeft x, rfl⟩
    obtain ⟨r, hr⟩ := (ssRank2 B _).mpr ⟨vecRight x, rfl⟩
    exact ⟨vecConcat l r, by simp only [dmDirectSum, leftCat, rightCat, hl, hr]⟩

def assemble {B : WittBase} {n} (a : B.W) (l r : Fin n → B.W) : Fin n → B.W :=
  vecAdd l (vecSmul a r)

def tensorBack {B : WittBase} {n} (x : Fin (n+n) → B.W) : Fin (n+n) → B.W :=
  vecConcat (assemble B.α (vecLeft x) (vecRight x))
    (assemble (B.σ B.α) (vecLeft x) (vecRight x))

def tensorOut {B : WittBase} {n} (x : Fin (n+n) → B.W) : Fin (n+n) → B.W :=
  let r := fun i => B.diffInv * (vecRight x i - vecLeft x i)
  vecConcat (fun i => vecLeft x i - B.α * r i) r

lemma units (B : WittBase) : B.diffInv * (B.σ B.α - B.α) = 1 := B.diffInv_mul

lemma tensorLeft {B : WittBase} {n} (x : Fin (n+n) → B.W) :
    tensorBack (tensorOut x) = x := by
  unfold tensorBack tensorOut
  simp only [leftCat, rightCat, assemble, vecAdd, vecSmul]
  conv_rhs => rw [← catParts x]
  congr 1
  · funext i
    change _ - B.α * _ + B.α * _ = _
    ring
  · funext i
    change _ - B.α * _ + B.σ B.α * _ = _
    linear_combination (vecRight x i - vecLeft x i) * units B

lemma tensorRight {B : WittBase} {n} (x : Fin (n+n) → B.W) :
    tensorOut (tensorBack x) = x := by
  unfold tensorOut tensorBack
  simp only [leftCat, rightCat]
  have h : ∀ i : Fin n, B.diffInv *
      (assemble (B.σ B.α) (vecLeft x) (vecRight x) i -
       assemble B.α (vecLeft x) (vecRight x) i) = vecRight x i := by
    intro i
    change B.diffInv * ((_ + _ * _) - (_ + _ * _)) = _
    linear_combination vecRight x i * units B
  simp only [h]
  conv_rhs => rw [← catParts x]
  congr 1
  funext i
  change _ + B.α * _ - B.α * _ = _
  ring

lemma assembleAdd {B : WittBase} {n} (a : B.W) (x y z w : Fin n → B.W) :
    assemble a (vecAdd x y) (vecAdd z w) = vecAdd (assemble a x z) (assemble a y w) := by
  funext i
  change (_ + _) + a * (_ + _) = (_ + a * _) + (_ + a * _)
  ring

lemma assembleSmul {B : WittBase} {n} (a b : B.W) (x y : Fin n → B.W) :
    assemble a (vecSmul b x) (vecSmul b y) = vecSmul b (assemble a x y) := by
  funext i
  change b * _ + a * (b * _) = b * (_ + a * _)
  ring

lemma catAdd {B : WittBase} {m n} (x y : Fin m → B.W) (z w : Fin n → B.W) :
    vecConcat (vecAdd x y) (vecAdd z w) = vecAdd (vecConcat x z) (vecConcat y w) := by
  funext i
  simp only [vecConcat, vecAdd]
  split <;> rfl

lemma catSmul {B : WittBase} {m n} (a : B.W) (x : Fin m → B.W) (y : Fin n → B.W) :
    vecConcat (vecSmul a x) (vecSmul a y) = vecSmul a (vecConcat x y) := by
  funext i
  simp only [vecConcat, vecSmul]
  split <;> rfl

def tensorIso {B : WittBase} (N : DieudonneModule B) :
    DieudonneIso (serreTensorUnram N) (dmDirectSum N N) where
  toFun := tensorOut
  invFun := tensorBack
  left_inv := tensorLeft
  right_inv := tensorRight
  map_add := by
    intro x y
    change (Fin (N.rank + N.rank) → B.W) at x y
    apply Function.LeftInverse.injective tensorRight
    change tensorBack (tensorOut (vecAdd x y)) = tensorBack (vecAdd (tensorOut x) (tensorOut y))
    rw [tensorLeft]
    generalize hx : tensorOut x = u
    generalize hy : tensorOut y = v
    have hu : tensorBack u = x := hx ▸ tensorLeft x
    have hv : tensorBack v = y := hy ▸ tensorLeft y
    rw [← hu, ← hv]
    unfold tensorBack
    rw [← catAdd]
    simp only [leftCat, rightCat, ← assembleAdd]
    rfl
  map_smul := by
    intro a x
    change (Fin (N.rank + N.rank) → B.W) at x
    apply Function.LeftInverse.injective tensorRight
    change tensorBack (tensorOut (vecSmul a x)) = tensorBack (vecSmul a (tensorOut x))
    rw [tensorLeft]
    generalize hx : tensorOut x = u
    have hu : tensorBack u = x := hx ▸ tensorLeft x
    rw [← hu]
    unfold tensorBack
    rw [← catSmul]
    simp only [leftCat, rightCat, ← assembleSmul]
    rfl
  map_F := by
    intro x
    apply Function.LeftInverse.injective tensorRight
    change tensorBack (tensorOut (vecConcat (N.F (vecRight x)) (N.F (vecLeft x)))) =
      tensorBack (vecConcat (N.F (vecLeft (tensorOut x))) (N.F (vecRight (tensorOut x))))
    rw [tensorLeft]
    generalize he : tensorOut x = y
    have hx : tensorBack y = x := he ▸ tensorLeft x
    rw [← hx]
    simp [dmDirectSum, serreTensorUnram, tensorBack, assemble, N.F_add, N.F_smul, B.σ_σ_α]
  map_V := by
    intro x
    apply Function.LeftInverse.injective tensorRight
    change tensorBack (tensorOut (vecConcat (N.V (vecRight x)) (N.V (vecLeft x)))) =
      tensorBack (vecConcat (N.V (vecLeft (tensorOut x))) (N.V (vecRight (tensorOut x))))
    rw [tensorLeft]
    generalize he : tensorOut x = y
    have hx : tensorBack y = x := he ▸ tensorLeft x
    rw [← hx]
    simp [dmDirectSum, serreTensorUnram, tensorBack, assemble, N.V_add, N.V_smul,
      swapInv, B.σInv_σ]

def tensorEquiv {B : WittBase} {N : DieudonneModule B} (A : RamifiedQuadAction N) :
    RamifiedEquivIso (serreTensorRamifiedAction A) (ramifiedActionDirectSum A A) where
  iso := tensorIso N
  map_pi := by
    intro x
    change tensorOut _ = _
    apply Function.LeftInverse.injective tensorRight
    change tensorBack (tensorOut (vecConcat (A.piAct (vecLeft x)) (A.piAct (vecRight x)))) =
      tensorBack (vecConcat (A.piAct (vecLeft (tensorOut x))) (A.piAct (vecRight (tensorOut x))))
    rw [tensorLeft]
    generalize he : tensorOut x = y
    have hx : tensorBack y = x := he ▸ tensorLeft x
    rw [← hx]
    simp [serreTensorRamifiedAction, ramifiedActionDirectSum, tensorBack, assemble,
      A.pi_add, A.pi_smul]

def ssRam (B : WittBase) : RamifiedQuadAction (supersingularRank2 B) where
  piAct := fun x i => if i.val = 0 then B.mul B.p (x ⟨1, by show 1 < 2; decide⟩) else x ⟨0, by show 0 < 2; decide⟩
  pi_add := by intros; funext i; fin_cases i <;> simp [vecAdd, B.left_distrib]
  pi_smul := by
    intros
    funext i
    fin_cases i <;> simp [vecSmul, B.mul_assoc, mulLC B]
  pi_sq := by intros; funext i; fin_cases i <;> rfl
  pi_comm_F := by
    intros
    funext i
    fin_cases i <;> first | rfl | simp [supersingularRank2, B.σ_mul, B.σ_p]
  pi_comm_V := by
    intros
    funext i
    fin_cases i <;> first | rfl | simp [supersingularRank2, invMul, invP]

def ssUnram (B : WittBase) (flip : Bool) :
    UnramifiedQuadAction (supersingularRank2 B) where
  alphaAct := fun x i =>
    B.mul (if (i.val == 0) == flip then B.α else B.σ B.α) (x i)
  alpha_add := by intros; funext i; simp only [vecAdd, B.left_distrib]
  alpha_smul := by
    intros
    funext i
    exact mul_left_comm _ _ _
  alpha_quad := by
    intro x
    funext i
    cases flip <;> fin_cases i <;>
      first
      | change B.α * (B.α * _) = (B.α + B.σ B.α) * (B.α * _) + -(B.α * B.σ B.α * _)
        ring
      | change B.σ B.α * (B.σ B.α * _) =
          (B.α + B.σ B.α) * (B.σ B.α * _) + -(B.α * B.σ B.α * _)
        ring
  alpha_comm_F := by
    intros
    funext i
    cases flip <;> fin_cases i <;>
      simp [supersingularRank2, B.σ_mul, B.σ_σ_α, mulLC B]
  alpha_comm_V := by
    intros
    funext i
    cases flip <;> fin_cases i <;>
      simp [supersingularRank2, invMul, B.σInv_σ, swapInv, mulLC B]

lemma pNotOne (B : WittBase) (x : B.W) : B.mul B.p x ≠ B.one := by
  intro h
  apply B.kOne_ne_kZero
  rw [← B.red_one, ← h, B.red_mul, B.red_p, B.kZero_mul]

lemma pNotDiff (B : WittBase) (x : B.W) : B.p * x ≠ B.σ B.α - B.α := by
  intro h
  apply pNotOne B (B.diffInv * x)
  change B.p * (B.diffInv * x) = 1
  rw [mul_left_comm, h, units B]

lemma pNotNegDiff (B : WittBase) (x : B.W) : B.p * x ≠ B.α - B.σ B.α := by
  intro h
  apply pNotDiff B (-x)
  rw [mul_neg, h, neg_sub]

lemma pullV {B : WittBase} {M N : DieudonneModule B} (e : DieudonneIso M N)
    {x : Fin M.rank → B.W} (h : ∃ y, N.V y = e.toFun x) : ∃ y, M.V y = x := by
  obtain ⟨y, hy⟩ := h
  exact ⟨e.invFun y, (Function.LeftInverse.injective e.left_inv) (by
    rw [e.map_V, e.right_inv, hy])⟩

lemma ramObstruction (B : WittBase) (N : DieudonneModule B) (A : RamifiedQuadAction N)
    (h : A.killsLie) (e : RamifiedEquivIso (case2Sig20RamifiedAction B)
      (ramifiedActionDirectSum A A)) : False := by
  let x : Fin 4 → B.W := fun _ => B.one
  obtain ⟨l, hl⟩ := h (vecLeft (e.iso.toFun x))
  obtain ⟨r, hr⟩ := h (vecRight (e.iso.toFun x))
  obtain ⟨y, hy⟩ := pullV e.iso (x := (case2Sig20RamifiedAction B).piAct x)
    ⟨vecConcat l r, by
      calc
        _ = (ramifiedActionDirectSum A A).piAct (e.iso.toFun x) := by
          simp [dmDirectSum, ramifiedActionDirectSum, hl, hr]
        _ = _ := (e.map_pi x).symm⟩
  exact pNotOne B (B.σInv (y (3 : Fin 4))) (congrFun hy (1 : Fin 4))

lemma asAdd {B : WittBase} {n} (x y z : Fin n → B.W)
    (h : y = vecAdd x (vecNeg z)) : x = vecAdd y z := by
  rw [h]
  funext i
  change x i = x i + -z i + z i
  ring

lemma pullWeight {B : WittBase} {M N : DieudonneModule B}
    {A : UnramifiedQuadAction M} {C : UnramifiedQuadAction N}
    (e : UnramifiedEquivIso A C) (a : B.W) (x : Fin M.rank → B.W)
    (h : ∃ y, C.alphaAct (e.iso.toFun x) = vecAdd (N.V y) (vecSmul a (e.iso.toFun x))) :
    ∃ y, A.alphaAct x = vecAdd (M.V y) (vecSmul a x) := by
  obtain ⟨y, hy⟩ := h
  exact ⟨e.iso.invFun y, (Function.LeftInverse.injective e.iso.left_inv) (by
    rw [e.map_alpha, e.iso.map_add, e.iso.map_V, e.iso.map_smul, e.iso.right_inv, hy])⟩

lemma sumWeight {B : WittBase} {N : DieudonneModule B} (C : UnramifiedQuadAction N)
    (a : B.W) (h : ∀ x, ∃ y, N.V y = vecAdd (C.alphaAct x) (vecNeg (vecSmul a x)))
    (x : Fin (dmDirectSum N N).rank → B.W) :
    ∃ y, (unramifiedActionDirectSum C C).alphaAct x =
      vecAdd ((dmDirectSum N N).V y) (vecSmul a x) := by
  obtain ⟨l, hl⟩ := h (vecLeft x)
  obtain ⟨r, hr⟩ := h (vecRight x)
  refine ⟨vecConcat l r, ?_⟩
  simp only [dmDirectSum, unramifiedActionDirectSum, leftCat, rightCat, asAdd _ _ _ hl,
    asAdd _ _ _ hr, catAdd, catSmul]
  exact congrArg (fun z => vecAdd (vecConcat (N.V l) (N.V r)) (vecSmul a z))
    (catParts (B := B) (m := N.rank) (n := N.rank) x)

lemma unramObstruction (B : WittBase) (N : DieudonneModule B) (A : UnramifiedQuadAction N)
    (h : A.hasPureLieWeight) (e : UnramifiedEquivIso (case1UnramifiedAction B)
      (unramifiedActionDirectSum A A)) : False := by
  let x : Fin 4 → B.W := fun _ => B.one
  rcases h with h | h
  · obtain ⟨y, hy⟩ := pullWeight e B.α x (sumWeight A _ h _)
    have h2 : B.σ B.α * 1 = B.p * B.σInv (y (1 : Fin 4)) + B.α * 1 := congrFun hy (2 : Fin 4)
    simp only [mul_one] at h2
    exact pNotDiff B _ (eq_sub_of_add_eq h2.symm)
  · obtain ⟨y, hy⟩ := pullWeight e (B.σ B.α) x (sumWeight A _ h _)
    have h0 : B.α * 1 = B.p * B.σInv (y (3 : Fin 4)) + B.σ B.α * 1 := congrFun hy (0 : Fin 4)
    simp only [mul_one] at h0
    exact pNotNegDiff B _ (eq_sub_of_add_eq h0.symm)

lemma rankWeights (B : WittBase) :
    ∃ (A0 A1 : UnramifiedQuadAction (supersingularRank2 B)),
      Nonempty (UnramifiedEquivIso (case1UnramifiedAction B) (unramifiedActionDirectSum A0 A1)) ∧
      (UnramifiedEquivIso A0 A1 → False) := by
  refine ⟨ssUnram B true, ssUnram B false, ⟨⟨permIso B true, ?_⟩⟩, ?_⟩
  · intro x
    funext i
    fin_cases i <;> rfl
  · intro e
    let x : Fin 2 → B.W := fun _ => B.one
    have hh (z : Fin 2 → B.W) : (ssUnram B false).alphaAct z =
        vecAdd ((supersingularRank2 B).V (![B.σ (B.mul
          (B.add B.α (B.neg (B.σ B.α))) (z 1)), B.σ B.zero])) (vecSmul (B.σ B.α) z) := by
      funext i
      fin_cases i
      · change B.σ B.α * z 0 = B.p * B.σInv (B.σ B.zero) + B.σ B.α * z 0
        rw [B.σInv_σ]
        change _ = B.p * 0 + _
        ring
      · change B.α * z 1 = B.σInv (B.σ (B.mul (B.add B.α (B.neg (B.σ B.α))) (z 1))) + _
        rw [B.σInv_σ]
        change B.α * z 1 = (B.α + -B.σ B.α) * z 1 + B.σ B.α * z 1
        ring
    obtain ⟨y, hy⟩ := pullWeight e (B.σ B.α) x ⟨_, hh _⟩
    have h0 : B.α * 1 = B.p * B.σInv (y (1 : Fin 2)) + B.σ B.α * 1 := congrFun hy (0 : Fin 2)
    simp only [mul_one] at h0
    exact pNotNegDiff B _ (eq_sub_of_add_eq h0.symm)

def d1 : CMQuarticLocalData := ⟨.V4, (true, false), (by change ((true,false) : Bool × Bool) ≠ (false,false); decide), rfl⟩
def d2 : CMQuarticLocalData := ⟨.V4, (false, true), (by change ((false,true) : Bool × Bool) ≠ (false,false); decide), rfl⟩

lemma inertTwo : isInertAt3 2 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨i, hi⟩
  fin_cases i <;> contradiction

lemma inertNegOne : isInertAt3 (-1) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨i, hi⟩
  fin_cases i <;> contradiction

lemma cardSig (D : CMQuarticLocalData) (T : CMType D.G) :
    ShimuraTaniyamaSlopeIsHalf T.card 4 ∧
      (D.pInertInKPlus → D.unramSignature T = (1,1)) := by
  obtain ⟨G, g, hn, hs⟩ := D
  cases G
  · change CMType .C4 at T
    let f : Fin 4 → Bool := T.mem
    have h0 : f 0 ≠ f 2 := T.partition (0 : Fin 4)
    have h1 : f 1 ≠ f 3 := T.partition (1 : Fin 4)
    generalize ha : f 0 = a at h0
    generalize hb : f 1 = b at h1
    generalize hc : f 2 = c at h0
    generalize hd : f 3 = d at h1
    have hf : f = ![a,b,c,d] := by
      funext i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
      · exact hd
    constructor
    · change ShimuraTaniyamaSlopeIsHalf (([0,1,2,3] : List (Fin 4)).filter f).length 4
      rw [hf]
      unfold ShimuraTaniyamaSlopeIsHalf
      cases a <;> cases b <;> cases c <;> cases d <;> first | contradiction | decide
    · intro h
      change g = (2 : Fin 4) at h
      subst g
      change ((([0,1,2,3] : List (Fin 4)).filter (fun i => f i && (i.val == 0 || i.val == 2))).length,
        (([0,1,2,3] : List (Fin 4)).filter (fun i => f i && !(i.val == 0 || i.val == 2))).length) = (1,1)
      rw [hf]
      cases a <;> cases b <;> cases c <;> cases d <;> first | contradiction | rfl
  · change CMType .V4 at T
    let f : Bool × Bool → Bool := T.mem
    have h0 : f (false,false) ≠ f (true,false) := T.partition (false,false)
    have h1 : f (false,true) ≠ f (true,true) := T.partition (false,true)
    generalize ha : f (false,false) = a at h0
    generalize hb : f (false,true) = b at h1
    generalize hc : f (true,false) = c at h0
    generalize hd : f (true,true) = d at h1
    have hf : f = fun i => if i.1 then (if i.2 then d else c) else (if i.2 then b else a) := by
      funext i
      obtain ⟨u,v⟩ := i
      cases u <;> cases v
      · exact ha
      · exact hb
      · exact hc
      · exact hd
    let L : List (Bool × Bool) := [(false,false), (false,true), (true,false), (true,true)]
    constructor
    · change ShimuraTaniyamaSlopeIsHalf (L.filter f).length 4
      rw [hf]
      unfold ShimuraTaniyamaSlopeIsHalf
      cases a <;> cases b <;> cases c <;> cases d <;> first | contradiction | decide
    · intro h
      change g = (true,false) at h
      subst g
      change ((L.filter (fun i => f i &&
          ((i.1 == false && i.2 == false) || (i.1 == true && i.2 == false)))).length,
        (L.filter (fun i => f i &&
          !((i.1 == false && i.2 == false) || (i.1 == true && i.2 == false)))).length) = (1,1)
      rw [hf]
      cases a <;> cases b <;> cases c <;> cases d <;> first | contradiction | rfl

lemma ramV4 (D : CMQuarticLocalData) (h : D.pRamifiedInKPlus) : D.G = .V4 := by
  obtain ⟨G, g, hn, hs⟩ := D
  cases G
  · change Fin 4 at g
    change g ≠ (2 : Fin 4) at h
    change g ≠ (0 : Fin 4) at hn
    change (g + g : Fin 4) = 0 at hs
    fin_cases g <;> contradiction
  · rfl

def cmV4 (a b : Bool) : CMType .V4 where
  mem := fun g => xor g.1 (if g.2 then b else a)
  partition := by rintro ⟨x,y⟩; cases x <;> cases y <;> cases a <;> cases b <;> decide

lemma ramSig (D : CMQuarticLocalData) (h : D.pRamifiedInKPlus) :
    (∃ T : CMType D.G, D.unramSignature T = (1,1)) ∧
    (∃ T : CMType D.G, D.unramSignature T = (2,0)) := by
  have hg := ramV4 D h
  obtain ⟨G, g, hn, hs⟩ := D
  change G = .V4 at hg
  subst G
  obtain ⟨a,b⟩ := g
  cases a <;> cases b
  · exact False.elim (hn rfl)
  · exact ⟨⟨cmV4 true false, rfl⟩, ⟨cmV4 true true, rfl⟩⟩
  · exact False.elim (h rfl)
  · exact ⟨⟨cmV4 true true, rfl⟩, ⟨cmV4 true false, rfl⟩⟩

end OMA.P_mo_257549

open OMA.P_mo_257549

theorem OMA.solution : type_of% @OMA.S_mo_257549.main := by
  refine ⟨⟨⟨2,3,by decide,by decide,d1,rfl,Or.inl ⟨rfl,inertTwo,by unfold isRamifiedAt3; decide⟩⟩,rfl⟩,
    ⟨⟨3,1,by decide,by decide,d2,rfl,Or.inr ⟨by change ((false,true) : Bool × Bool) ≠ (true,false); decide,
      by unfold isRamifiedAt3; decide,inertNegOne⟩⟩,by change ((false,true) : Bool × Bool) ≠ (true,false); decide⟩,
    ramV4, fun D T => (cardSig D T).1, fun D h T => (cardSig D T).2 h, ramSig,
    ?_, fun _ _ A => ⟨tensorEquiv A⟩, ?_, ramObstruction, unramObstruction, rankWeights⟩
  · intro B
    exact ⟨ssTransfer (permIso B true) (ssSum B), ssTransfer (tensorIso _) (ssSum B),
      ssTransfer (permIso B false) (ssSum B), ⟨permIso B true⟩, ⟨tensorIso _⟩, ⟨permIso B false⟩⟩
  · intro B
    refine ⟨ssRam B, fun x => ⟨fun i => B.σ (x i), ?_⟩⟩
    funext i
    fin_cases i <;> simp [supersingularRank2, ssRam, B.σInv_σ]
