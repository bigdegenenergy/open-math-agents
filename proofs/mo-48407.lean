import OMAStatements.S_mo_48407
import Mathlib

open OMA.S_mo_48407

namespace OMA.P_mo_48407

-- Part 1

theorem aux_eq (f : Int → Int) (s : Int) (m : Nat) :
    intRangeSumAux f s m = ∑ i ∈ Finset.range m, f (s + (i : Int)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl

def win (B : Nat) : Finset Int := (Finset.range (2 * B + 1)).image (fun i : Nat => -(B : Int) + i)

theorem mem_win {B : Nat} {k : Int} (h : k.natAbs < B) : k ∈ win B := by
  simp only [win, Finset.mem_image, Finset.mem_range]
  exact ⟨(k + B).toNat, by omega, by omega⟩

theorem rs_eq (f : Int → Int) (B : Nat) : intRangeSum f B = ∑ k ∈ win B, f k := by
  unfold intRangeSum win
  rw [aux_eq, Finset.sum_image]
  intro x _ y _ h
  simp only at h
  omega

theorem raw_supp (a : RawLaurent) : ∀ k, a.coeff k ≠ 0 → k ∈ win a.bound := by
  intro k hk
  apply mem_win
  by_contra h
  exact hk (a.zero_outside k (by omega))

noncomputable def rawFin (a : RawLaurent) : ℤ →₀ ℤ :=
  Finsupp.onFinset (win a.bound) a.coeff (raw_supp a)

abbrev RR := AddMonoidAlgebra ℤ ℤ

noncomputable def phi (p : LaurentPoly) : RR :=
  Quot.lift (fun a => AddMonoidAlgebra.ofCoeff (rawFin a)) (fun a b h => by
    congr 1
    ext n
    show a.coeff n = b.coeff n
    exact h n) p

theorem phi_coeff (p : LaurentPoly) (n : Int) : (phi p).coeff n = laurentCoeff p n := by
  induction p using Quot.ind with
  | _ a => rfl

theorem lext {p q : LaurentPoly} (h : ∀ n, laurentCoeff p n = laurentCoeff q n) : p = q := by
  induction p using Quot.ind with
  | _ a =>
  induction q using Quot.ind with
  | _ b => exact Quot.sound h

theorem phi_inj {p q : LaurentPoly} (h : phi p = phi q) : p = q := by
  apply lext
  intro n
  rw [← phi_coeff, ← phi_coeff, h]

theorem phi_mul (p q : LaurentPoly) : phi (laurentMul p q) = phi p * phi q := by
  induction p using Quot.ind with
  | _ a =>
  induction q using Quot.ind with
  | _ b =>
  apply AddMonoidAlgebra.coeff_injective
  ext n
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  show (rawLaurentMul a b).coeff n = (rawFin a).sum (fun h r => r * (rawFin b) (-h + n))
  unfold rawFin
  rw [Finsupp.onFinset_sum _ (fun _ => zero_mul _)]
  simp only [Finsupp.onFinset_apply]
  show intRangeSum _ a.bound = _
  rw [rs_eq]
  apply Finset.sum_congr rfl
  intro x _
  congr 2
  omega

theorem phi_zero : phi laurentZero = 0 := by
  apply AddMonoidAlgebra.coeff_injective
  ext n
  rw [phi_coeff]
  rfl

theorem phi_ne {p : LaurentPoly} (hp : p ≠ laurentZero) : phi p ≠ 0 := by
  intro h
  exact hp (phi_inj (h.trans phi_zero.symm))

theorem phiE_ne : phi laurentEuler ≠ 0 := by
  intro h
  have := congrArg (fun x : RR => x.coeff 0) h
  simp only [phi_coeff] at this
  exact absurd this (by decide)

theorem lmul_comm (p q : LaurentPoly) : laurentMul p q = laurentMul q p :=
  phi_inj (by rw [phi_mul, phi_mul, mul_comm])

theorem coeffE (q : LaurentPoly) (n : Int) :
    laurentCoeff (laurentMul laurentEuler q) n = laurentCoeff q n - laurentCoeff q (n + 1) := by
  rw [← phi_coeff, phi_mul, mul_comm, ← phi_mul, phi_coeff]
  induction q using Quot.ind with
  | _ b =>
  show intRangeSum _ b.bound = b.coeff n - b.coeff (n + 1)
  rw [rs_eq, Finset.sum_eq_add (n + 1) n (by omega)]
  · simp only [rawLaurentAdd, rawLaurentOne, rawLaurentNeg, rawLaurentQInv, laurentEuler, laurentAdd,
      laurentOne, laurentNeg, laurentQInv, mkLaurent]
    have h1 : n - (n + 1) = -1 := by omega
    have h2 : n - n = 0 := by omega
    simp [h1, h2]
    ring
  · intro c _ hc
    have h1 : n - c ≠ 0 := by omega
    have h2 : n - c ≠ -1 := by omega
    simp only [rawLaurentAdd, rawLaurentOne, rawLaurentNeg, rawLaurentQInv, laurentEuler, laurentAdd,
      laurentOne, laurentNeg, laurentQInv, mkLaurent]
    simp [h1, h2]
  · intro h
    by_cases hb : b.coeff (n + 1) = 0
    · simp [hb]
    · exact absurd (raw_supp b _ hb) h
  · intro h
    by_cases hb : b.coeff n = 0
    · simp [hb]
    · exact absurd (raw_supp b _ hb) h

theorem supp_fin (p : LaurentPoly) : (Function.support (laurentCoeff p)).Finite := by
  induction p using Quot.ind with
  | _ a =>
  exact (win a.bound).finite_toSet.subset (fun k hk => raw_supp a k hk)

theorem eval1_eq (p : LaurentPoly) : laurentEval1 p = ∑ᶠ k, laurentCoeff p k := by
  induction p using Quot.ind with
  | _ a =>
  show intRangeSum a.coeff a.bound = _
  rw [rs_eq, finsum_eq_sum_of_support_subset (laurentCoeff (Quot.mk RawLaurentEq a)) (s := win a.bound)
    (fun k hk => raw_supp a k hk)]
  rfl

theorem eqv_frac : Equivalence RawFracEq where
  refl := fun _ => rfl
  symm := fun h => h.symm
  trans := by
    intro x y z h1 h2
    unfold RawFracEq at *
    apply phi_inj
    have e1 := congrArg phi h1
    have e2 := congrArg phi h2
    simp only [phi_mul] at e1 e2 ⊢
    apply mul_right_cancel₀ (phi_ne y.den_ne)
    linear_combination (phi z.den) * e1 + (phi x.den) * e2

theorem frac_exact {r1 r2 : RawFrac} (h : mkFrac r1 = mkFrac r2) : RawFracEq r1 r2 :=
  (Equivalence.eqvGen_iff eqv_frac).mp (Quot.eqvGen_exact h)

theorem eval1E : laurentEval1 laurentEuler = 0 := by decide

theorem Eb_ne (b : LaurentPoly) (hb : b ≠ laurentZero) : laurentMul laurentEuler b ≠ laurentZero := by
  intro h
  have := congrArg phi h
  rw [phi_mul, phi_zero] at this
  exact mul_ne_zero phiE_ne (phi_ne hb) this

theorem fracE (a b : LaurentPoly) (hb : b ≠ laurentZero) :
    mkFrac ⟨laurentMul laurentEuler a, laurentMul laurentEuler b, Eb_ne b hb⟩ = mkFrac ⟨a, b, hb⟩ := by
  apply Quot.sound
  show laurentMul (laurentMul laurentEuler a) b = laurentMul a (laurentMul laurentEuler b)
  apply phi_inj
  simp only [phi_mul]
  ring

theorem part1 :
    ((∀ p q : LaurentPoly, laurentMul laurentEuler p = laurentMul laurentEuler q → p = q) ∧
     (∀ m : Int, ∃ p : LaurentPoly, laurentEval1 p = m) ∧
     (∀ p : LaurentPoly, laurentEval1 p = 0 ↔ ∃ q : LaurentPoly, p = laurentMul laurentEuler q) ∧
     (∀ x y : FracLaurent, fracMulEuler x = fracMulEuler y → x = y) ∧
     (∀ y : FracLaurent, ∃ x : FracLaurent, fracMulEuler x = y) ∧
     (∀ u v : K0GmLoc, u = v)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q h
    apply phi_inj
    have := congrArg phi h
    rw [phi_mul, phi_mul] at this
    exact mul_left_cancel₀ phiE_ne this
  · intro m
    refine ⟨mkLaurent ⟨fun n => if n = 0 then m else 0, 1, fun n hn => by
      have : n ≠ 0 := by omega
      simp [this]⟩, ?_⟩
    show intRangeSum _ 1 = m
    simp [intRangeSum, intRangeSumAux]
  · intro p
    constructor
    · intro hp
      induction p using Quot.ind with
      | _ a =>
      have htot : ∑ k ∈ win a.bound, a.coeff k = 0 := by
        have : intRangeSum a.coeff a.bound = 0 := hp
        rwa [rs_eq] at this
      let qc : Int → Int := fun n => ∑ k ∈ (win a.bound).filter (fun k => n ≤ k), a.coeff k
      have hwin : ∀ k ∈ win a.bound, k.natAbs ≤ a.bound := by
        intro k hk
        simp only [win, Finset.mem_image, Finset.mem_range] at hk
        obtain ⟨i, hi, rfl⟩ := hk
        omega
      have hq : ∀ n : Int, ((a.bound + 1 : Nat) : Int) ≤ n.natAbs → qc n = 0 := by
        intro n hn
        by_cases hpos : 0 ≤ n
        · apply Finset.sum_eq_zero
          intro k hk
          rw [Finset.mem_filter] at hk
          have := hwin k hk.1
          omega
        · show ∑ k ∈ (win a.bound).filter (fun k => n ≤ k), a.coeff k = 0
          rw [Finset.filter_true_of_mem]
          · exact htot
          · intro k hk
            have := hwin k hk
            omega
      refine ⟨mkLaurent ⟨qc, a.bound + 1, hq⟩, ?_⟩
      apply lext
      intro n
      rw [coeffE]
      show a.coeff n = qc n - qc (n + 1)
      simp only [qc, Finset.sum_filter]
      rw [← Finset.sum_sub_distrib]
      have : ∀ k ∈ win a.bound, ((if n ≤ k then a.coeff k else 0) - if n + 1 ≤ k then a.coeff k else 0)
          = if k = n then a.coeff k else 0 := by
        intro k _
        by_cases h1 : k = n
        · subst h1; simp
        · by_cases h2 : n + 1 ≤ k
          · have : n ≤ k := by omega
            simp [h1, h2, this]
          · have : ¬ n ≤ k := by omega
            simp [h1, h2, this]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      split_ifs with hn
      · rfl
      · by_contra hc
        exact hn (raw_supp a n hc)
    · rintro ⟨q, rfl⟩
      rw [eval1_eq]
      have hc : ∀ k, laurentCoeff (laurentMul laurentEuler q) k =
          laurentCoeff q k - (fun k => laurentCoeff q (k + 1)) k := fun k => coeffE q k
      rw [finsum_congr hc, finsum_sub_distrib (supp_fin q)]
      · rw [show (∑ᶠ i, (fun k => laurentCoeff q (k + 1)) i) = ∑ᶠ k, laurentCoeff q k from
          finsum_comp_equiv (Equiv.addRight (1 : Int)) (f := laurentCoeff q)]
        ring
      · have := (supp_fin q).preimage (f := fun k : Int => k + 1) (fun _ _ _ _ h => by simpa using h)
        exact this
  · intro x y
    induction x using Quot.ind with
    | _ r1 =>
    induction y using Quot.ind with
    | _ r2 =>
    intro h
    have h' := frac_exact h
    apply Quot.sound
    show laurentMul r1.num r2.den = laurentMul r2.num r1.den
    unfold RawFracEq at h'
    apply phi_inj
    have e := congrArg phi h'
    simp only [phi_mul] at e ⊢
    apply mul_left_cancel₀ phiE_ne
    linear_combination e
  · intro y
    induction y using Quot.ind with
    | _ r =>
    obtain ⟨a, b, hb⟩ := r
    exact ⟨mkFrac ⟨a, laurentMul laurentEuler b, Eb_ne b hb⟩, fracE a b hb⟩
  · have key : ∀ u : K0GmLoc, u = Quot.mk K0GmLocRel (0, mkFrac ⟨laurentZero, laurentOne, fun h => by
        have h0 := congrArg (fun p => laurentCoeff p 0) h
        dsimp [laurentOne, laurentZero, mkLaurent, laurentCoeff, rawLaurentOne, rawLaurentZero] at h0
        omega⟩) := by
      intro u
      induction u using Quot.ind with
      | _ pr =>
      obtain ⟨m, x⟩ := pr
      induction x using Quot.ind with
      | _ r =>
      obtain ⟨a, b, hb⟩ := r
      have h1 := Quot.sound (K0GmLocRel.scale m laurentEuler ⟨a, laurentMul laurentEuler b, Eb_ne b hb⟩)
      have h3 := Quot.sound (K0GmLocRel.zero_left (mkFrac ⟨a, laurentMul laurentEuler b, Eb_ne b hb⟩))
      rw [eval1E, zero_mul] at h1
      rw [← h3, h1]
      exact congrArg (fun z => Quot.mk K0GmLocRel (m, z)) (fracE a b hb).symm
    intro u v
    rw [key u, key v]



-- Part 2

section P2
variable {k : FieldData}

theorem idem_zero (V : VecSpace k) (a : V.Carrier) (h : V.add a a = a) : a = V.zero := by
  calc a = V.add V.zero a := (V.zero_add a).symm
    _ = V.add (V.add (V.neg a) a) a := by rw [V.add_left_neg]
    _ = V.add (V.neg a) (V.add a a) := V.add_assoc _ _ _
    _ = V.add (V.neg a) a := by rw [h]
    _ = V.zero := V.add_left_neg a

theorem map_zero' {V W : VecSpace k} (L : LinMap k V W) : L.toFun V.zero = W.zero :=
  idem_zero W _ (by rw [← L.map_add, V.zero_add])

theorem smul_zero' (V : VecSpace k) (c : k.Carrier) : V.smul c V.zero = V.zero :=
  idem_zero V _ (by rw [← V.smul_add, V.zero_add])

theorem zero_smul' (V : VecSpace k) (x : V.Carrier) : V.smul k.zero x = V.zero :=
  idem_zero V _ (by rw [← V.add_smul, k.zero_add])

theorem kmul_zero (c : k.Carrier) : k.mul c k.zero = k.zero := smul_zero' (oneDimVecSpace k) c

def zeroLin (V W : VecSpace k) : LinMap k V W where
  toFun := fun _ => W.zero
  map_add := fun _ _ => (W.zero_add _).symm
  map_smul := fun c _ => (smul_zero' W c).symm

theorem cond_false_sub (b : Bool) (hb : b = false) (z w : (condVecSpace k b).Carrier) : z = w := by
  subst hb; rfl

theorem linmap_ext {V W : VecSpace k} {L L' : LinMap k V W} (h : ∀ v, L.toFun v = L'.toFun v) :
    L = L' := by
  cases L; cases L'
  congr
  funext v
  exact h v

theorem hom_ext {M N : GrKxMod k} {φ ψ : GrKxHom k M N}
    (h : ∀ n v, (φ.comp n).toFun v = (ψ.comp n).toFun v) : φ = ψ := by
  cases φ; cases ψ
  congr
  funext n
  exact linmap_ext (h n)

abbrev piVec (P : Prop) (W : VecSpace k) : VecSpace k where
  Carrier := P → W.Carrier
  zero := fun _ => W.zero
  add := fun f g h => W.add (f h) (g h)
  neg := fun f h => W.neg (f h)
  smul := fun c f h => W.smul c (f h)
  add_assoc := fun _ _ _ => funext fun _ => W.add_assoc _ _ _
  add_comm := fun _ _ => funext fun _ => W.add_comm _ _
  zero_add := fun _ => funext fun _ => W.zero_add _
  add_left_neg := fun _ => funext fun _ => W.add_left_neg _
  smul_add := fun _ _ _ => funext fun _ => W.smul_add _ _ _
  add_smul := fun _ _ _ => funext fun _ => W.add_smul _ _ _
  mul_smul := fun _ _ _ => funext fun _ => W.mul_smul _ _ _
  one_smul := fun _ => funext fun _ => W.one_smul _

abbrev K1 (k : FieldData) : VecSpace k where
  Carrier := k.Carrier
  zero := k.zero
  add := k.add
  neg := k.neg
  smul := k.mul
  add_assoc := k.add_assoc
  add_comm := k.add_comm
  zero_add := k.zero_add
  add_left_neg := k.add_left_neg
  smul_add := k.left_distrib
  add_smul := fun a b x => by
    show k.mul (k.add a b) x = k.add (k.mul a x) (k.mul b x)
    rw [k.mul_comm (k.add a b) x, k.left_distrib, k.mul_comm x a, k.mul_comm x b]
  mul_smul := k.mul_assoc
  one_smul := k.one_mul

/-- skyscraper `k` in degree `n` (Prop-indexed). -/
abbrev Tk (k : FieldData) (n : Int) : GrKxMod k where
  deg := fun m => piVec (m = n) (K1 k)
  actX := fun m => zeroLin _ _

/-- `k[x]/(x^2)` generated in degree `n`. -/
abbrev Ek (k : FieldData) (n : Int) : GrKxMod k where
  deg := fun m => piVec (m = n ∨ m = n + 1) (K1 k)
  actX := fun m => {
    toFun := fun f _ => if hm : m = n then f (Or.inl hm) else k.zero
    map_add := fun f g => funext fun _ => by
      by_cases hm : m = n
      · simp only [dif_pos hm] <;> rfl
      · simp only [dif_neg hm]; exact (k.zero_add _).symm
    map_smul := fun c f => funext fun _ => by
      by_cases hm : m = n
      · simp only [dif_pos hm] <;> rfl
      · simp only [dif_neg hm]; exact (kmul_zero c).symm }

abbrev Trk (M : GrKxMod k) (n : Int) : GrKxMod k where
  deg := fun m => piVec (m ≤ n) (M.deg m)
  actX := fun m => {
    toFun := fun f h => (M.actX m).toFun (f (by omega))
    map_add := fun f g => funext fun _ => (M.actX m).map_add _ _
    map_smul := fun c f => funext fun _ => (M.actX m).map_smul _ _ }

def proj (M : GrKxMod k) (n : Int) : GrKxHom k M (Trk M n) where
  comp := fun m => ⟨fun v _ => v, fun _ _ => rfl, fun _ _ => rfl⟩
  comm_x := fun _ _ => rfl

def incl (M : GrKxMod k) (n : Int) (v : (M.deg n).Carrier) : GrKxHom k (Tk k n) (Trk M n) where
  comp := fun m => {
    toFun := fun f _ => if heq : m = n then
        (M.deg m).smul (f heq) (cast (congrArg (fun i => (M.deg i).Carrier) heq.symm) v)
      else (M.deg m).zero
    map_add := fun f g => funext fun _ => by
      by_cases heq : m = n
      · simp only [dif_pos heq]; exact (M.deg m).add_smul _ _ _
      · simp only [dif_neg heq]; exact ((M.deg m).zero_add _).symm
    map_smul := fun c f => funext fun _ => by
      by_cases heq : m = n
      · simp only [dif_pos heq]; exact (M.deg m).mul_smul _ _ _
      · simp only [dif_neg heq]; exact (smul_zero' _ c).symm }
  comm_x := fun m f => funext fun h => by
    have hne : m ≠ n := by omega
    show (if heq : m + 1 = n then (M.deg (m + 1)).smul k.zero _ else (M.deg (m + 1)).zero) =
      (M.actX m).toFun (if heq : m = n then _ else (M.deg m).zero)
    rw [dif_neg hne, map_zero']
    split_ifs
    · exact zero_smul' _ _
    · rfl

def iota (n : Int) : GrKxHom k (Tk k (n + 1)) (Ek k n) where
  comp := fun m => {
    toFun := fun f _ => if heq : m = n + 1 then f heq else k.zero
    map_add := fun f g => funext fun _ => by
      by_cases heq : m = n + 1
      · simp only [dif_pos heq] <;> rfl
      · simp only [dif_neg heq]; exact (k.zero_add _).symm
    map_smul := fun c f => funext fun _ => by
      by_cases heq : m = n + 1
      · simp only [dif_pos heq] <;> rfl
      · simp only [dif_neg heq]; exact (kmul_zero c).symm }
  comm_x := fun m f => funext fun h => by
    show (if heq : m + 1 = n + 1 then k.zero else k.zero) =
      (if hm : m = n then (if heq : m = n + 1 then f heq else k.zero) else k.zero)
    split_ifs <;> first | rfl | omega

def rho (n : Int) : GrKxHom k (Ek k n) (Tk k n) where
  comp := fun m => ⟨fun e h => e (Or.inl h), fun _ _ => rfl, fun _ _ => rfl⟩
  comm_x := fun m e => funext fun h => by
    show (if hm : m = n then e (Or.inl hm) else k.zero) = k.zero
    rw [dif_neg (show ¬ m = n by omega)]

theorem part2d (η : ∀ M : GrKxMod k, GrKxHom k M M)
    (hη : ∀ (M N : GrKxMod k) (f : GrKxHom k M N) (n : Int) (v : (M.deg n).Carrier),
      ((η N).comp n).toFun ((f.comp n).toFun v) = (f.comp n).toFun (((η M).comp n).toFun v)) :
    ∃ lam : k.Carrier, ∀ (M : GrKxMod k) (n : Int) (v : (M.deg n).Carrier),
      ((η M).comp n).toFun v = (M.deg n).smul lam v := by
  let lam : Int → k.Carrier := fun n =>
    ((η (Tk k n)).comp n).toFun (fun _ => k.one) rfl
  have hstep : ∀ n, lam (n + 1) = lam n := by
    intro n
    let e0 : ((Ek k n).deg n).Carrier := fun _ => k.one
    let F := ((η (Ek k n)).comp n).toFun e0
    have hA : lam n = F (Or.inl rfl) := by
      have := hη (Ek k n) (Tk k n) (rho n) n e0
      exact congrFun this rfl
    have hB := (η (Ek k n)).comm_x n e0
    have he1 : ((Ek k n).actX n).toFun e0 = ((iota n).comp (n + 1)).toFun (fun _ => k.one) := by
      funext h
      show (if hm : n = n then k.one else k.zero) = (if heq : n + 1 = n + 1 then k.one else k.zero)
      rw [dif_pos (rfl : n = n), dif_pos (rfl : n + 1 = n + 1)]
    have hC := hη (Tk k (n + 1)) (Ek k n) (iota n) (n + 1) (fun _ => k.one)
    rw [he1] at hB
    rw [hB] at hC
    have := congrFun hC (Or.inr rfl)
    show lam (n + 1) = lam n
    rw [hA]
    have h1 : (((iota n).comp (n + 1)).toFun (((η (Tk k (n + 1))).comp (n + 1)).toFun fun _ => k.one))
        (Or.inr rfl) = lam (n + 1) := by
      show (if heq : n + 1 = n + 1 then _ else k.zero) = _
      rw [dif_pos (rfl : n + 1 = n + 1)]
    have h2 : (((Ek k n).actX n).toFun F) (Or.inr rfl) = F (Or.inl rfl) := by
      show (if hm : n = n then F (Or.inl hm) else k.zero) = _
      rw [dif_pos (rfl : n = n)]
    rw [← h1, ← this, h2]
  have hall : ∀ n, lam n = lam 0 := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [hstep, ih]
    | pred i ih => rw [← hstep (-(i : Int) - 1), show -(i : Int) - 1 + 1 = -i by omega, ih]
  refine ⟨lam 0, fun M n v => ?_⟩
  rw [← hall n]
  have hP := congrFun (hη M (Trk M n) (proj M n) n v) (le_refl n)
  have hG := hη (Tk k n) (Trk M n) (incl M n v) n (fun _ => k.one)
  have hg1 : ((incl M n v).comp n).toFun (fun _ => k.one) = ((proj M n).comp n).toFun v := by
    funext h
    show (if heq : n = n then (M.deg n).smul k.one _ else (M.deg n).zero) = v
    rw [dif_pos (rfl : n = n)]
    exact (M.deg n).one_smul v
  rw [hg1] at hG
  have := congrFun hG (le_refl n)
  rw [show ((η M).comp n).toFun v = ((proj M n).comp n).toFun (((η M).comp n).toFun v) (le_refl n)
    from rfl, ← hP, this]
  show (if heq : n = n then _ else (M.deg n).zero) = _
  rw [dif_pos (rfl : n = n)]
  rfl

theorem sect : ∀ (b : Bool) (B : VecSpace k) (g : LinMap k B (condVecSpace k b)),
    (∀ z, ∃ y, g.toFun y = z) → ∃ s : LinMap k (condVecSpace k b) B, ∀ z, g.toFun (s.toFun z) = z
  | true, B, g, hg => by
    obtain ⟨y, hy⟩ := hg k.one
    refine ⟨⟨fun c => B.smul c y, fun a b => B.add_smul a b y, fun a b => B.mul_smul a b y⟩, fun z => ?_⟩
    have h1 : g.toFun (B.smul z y) = k.mul z (g.toFun y) := g.map_smul z y
    rw [h1, hy]
    exact (k.mul_comm z k.one).trans (k.one_mul z)
  | false, B, g, _ => ⟨zeroLin _ _, fun _ => rfl⟩

def fromCond (W : VecSpace k) : ∀ b : Bool, (b = true → LinMap k (oneDimVecSpace k) W) →
    LinMap k (condVecSpace k b) W
  | true, ψ => ψ rfl
  | false, _ => zeroLin _ _

def toCond (V : VecSpace k) : ∀ b : Bool, (b = true → LinMap k V (oneDimVecSpace k)) →
    LinMap k V (condVecSpace k b)
  | true, φ => φ rfl
  | false, _ => zeroLin _ _

theorem fromCond_false (W : VecSpace k) (b : Bool) (hb : b = false) ψ x :
    (fromCond W b ψ).toFun x = W.zero := by subst hb; rfl

theorem fromCond_inj (W : VecSpace k) (b : Bool) ψ
    (h : ∀ hb x y, (ψ hb).toFun x = (ψ hb).toFun y → x = y) :
    ∀ x y, (fromCond W b ψ).toFun x = (fromCond W b ψ).toFun y → x = y := by
  cases b
  · intro x y _; rfl
  · exact h rfl

theorem fromCond_true_surj (W : VecSpace k) (b : Bool) (hb : b = true) ψ y
    (h : ∃ c, (ψ hb).toFun c = y) : ∃ x, (fromCond W b ψ).toFun x = y := by subst hb; exact h

theorem toCond_surj (V : VecSpace k) (b : Bool) φ (h : ∀ hb z, ∃ y, (φ hb).toFun y = z) :
    ∀ z, ∃ y, (toCond V b φ).toFun y = z := by
  cases b
  · intro z; exact ⟨V.zero, rfl⟩
  · exact h rfl

theorem toCond_zero (V : VecSpace k) (b : Bool) φ y (h : ∀ hb, (φ hb).toFun y = k.zero) :
    (toCond V b φ).toFun y = (condVecSpace k b).zero := by
  cases b
  · rfl
  · exact h rfl

theorem toCond_true_iff (V : VecSpace k) (b : Bool) (hb : b = true) φ y :
    (toCond V b φ).toFun y = (condVecSpace k b).zero ↔ (φ hb).toFun y = k.zero := by
  subst hb; exact Iff.rfl

def constIn (P : Prop) : LinMap k (oneDimVecSpace k) (piVec P (K1 k)) :=
  ⟨fun c _ => c, fun _ _ => rfl, fun _ _ => rfl⟩

def evalAt {P : Prop} (h : P) : LinMap k (piVec P (K1 k)) (oneDimVecSpace k) :=
  ⟨fun e => e h, fun _ _ => rfl, fun _ _ => rfl⟩

def f2b : GrKxHom k (pushforwardZero k (grSkyscraper k (-1))) (Ek k 0) where
  comp := fun m => fromCond ((Ek k 0).deg m) (decide (m + -1 = 0)) (fun _ => constIn _)
  comm_x := fun m c => by
    rw [show (pushforwardZero k (grSkyscraper k (-1))).actX m = _ from rfl]
    show ((fromCond ((Ek k 0).deg (m + 1)) _ _).toFun (condVecSpace k _).zero) = _
    rw [map_zero']
    funext h
    show k.zero = (if hm : m = 0 then _ else k.zero)
    split_ifs with hm
    · have hz := fromCond_false ((Ek k 0).deg m) (decide (m + -1 = 0))
        (decide_eq_false (show ¬ (m + -1 = 0) by omega)) (fun _ => constIn _) c
      exact (congrFun hz _).symm
    · rfl

def g2b : GrKxHom k (Ek k 0) (pushforwardZero k (grSkyscraper k 0)) where
  comp := fun m => toCond ((Ek k 0).deg m) (decide (m + 0 = 0))
    (fun hb => evalAt (Or.inl (by have := of_decide_eq_true hb; omega)))
  comm_x := fun m e => by
    apply toCond_zero
    intro hb
    have := of_decide_eq_true hb
    show (if hm : m = 0 then _ else k.zero) = k.zero
    rw [dif_neg (show ¬ m = 0 by omega)]

def condScale (c : k.Carrier) : ∀ b1 b2 : Bool, LinMap k (condVecSpace k b1) (condVecSpace k b2)
  | false, _ => zeroLin _ _
  | true, false => zeroLin _ _
  | true, true => ⟨fun x => k.mul c x, fun x y => k.left_distrib c x y, fun a x => by
      show k.mul c (k.mul a x) = k.mul a (k.mul c x)
      exact (k.mul_assoc c a x).symm.trans
        ((congrArg (fun t => k.mul t x) (k.mul_comm c a)).trans (k.mul_assoc a c x))⟩

def condGet : ∀ b : Bool, b = true → (condVecSpace k b).Carrier → k.Carrier
  | true, _, x => x
  | false, h, _ => absurd h (by decide)

def condPut : ∀ b : Bool, b = true → k.Carrier → (condVecSpace k b).Carrier
  | true, _, x => x
  | false, h, _ => absurd h (by decide)

theorem condIdMap_inj : ∀ (b1 b2 : Bool) (h : b1 = true → b2 = true) (x y : (condVecSpace k b1).Carrier),
    (condIdMap k b1 b2 h).toFun x = (condIdMap k b1 b2 h).toFun y → x = y
  | true, true, _, _, _, hxy => hxy
  | true, false, h, _, _, _ => absurd (h rfl) (by decide)
  | false, _, _, _, _, _ => rfl

theorem condIdMap_surj : ∀ (b1 b2 : Bool) (h : b1 = true → b2 = true), b1 = true →
    ∀ y, ∃ x, (condIdMap k b1 b2 h).toFun x = y
  | true, true, _, _, y => ⟨y, rfl⟩
  | true, false, h, _, _ => absurd (h rfl) (by decide)
  | false, _, _, hb, _ => absurd hb (by decide)

theorem condId_factor : ∀ (b0 b1 b2 : Bool) (h02 : b0 = true → b2 = true) (h12 : b1 = true → b2 = true),
    b0 = true → ∀ v : (condVecSpace k b1).Carrier,
    ∃ w, (condIdMap k b0 b2 h02).toFun w = (condIdMap k b1 b2 h12).toFun v
  | true, true, true, _, _, _, v => ⟨v, rfl⟩
  | true, false, true, _, _, _, _ => ⟨k.zero, rfl⟩
  | true, false, false, _, _, _, _ => ⟨k.zero, rfl⟩
  | true, true, false, _, h, _, _ => absurd (h rfl) (by decide)
  | false, _, _, _, _, hb, _ => absurd hb (by decide)

theorem condScale_surj : ∀ (b1 b2 : Bool), (b2 = true → b1 = true) →
    ∀ z, ∃ y, (condScale k.one b1 b2).toFun y = z
  | true, true, _, z => ⟨z, k.one_mul z⟩
  | true, false, _, _ => ⟨k.zero, rfl⟩
  | false, false, _, _ => ⟨PUnit.unit, rfl⟩
  | false, true, h, _ => absurd (h rfl) (by decide)

theorem condScale_get : ∀ (b1 b2 : Bool) (h1 : b1 = true) (h2 : b2 = true) (c : k.Carrier),
    condGet b2 h2 ((condScale c b1 b2).toFun (condPut b1 h1 k.one)) = c
  | true, true, _, _, c => (k.mul_comm c k.one).trans (k.one_mul c)

theorem condScale_rec : ∀ (b1 b2 : Bool) (h1 : b1 = true) (h2 : b2 = true)
    (L : LinMap k (condVecSpace k b1) (condVecSpace k b2)) (v : (condVecSpace k b1).Carrier),
    (condScale (condGet b2 h2 (L.toFun (condPut b1 h1 k.one))) b1 b2).toFun v = L.toFun v
  | true, true, _, _, L, v => by
    show k.mul (L.toFun k.one) v = L.toFun v
    have h1 : L.toFun (k.mul v k.one) = k.mul v (L.toFun k.one) := L.map_smul v k.one
    have e : k.mul v k.one = v := (k.mul_comm v k.one).trans (k.one_mul v)
    exact (k.mul_comm _ _).trans (h1.symm.trans (congrArg L.toFun e))

def ofKd (d : Int) (c : k.Carrier) : GrKxHom k (freeKxMod k d) (pushforwardZero k (grSkyscraper k d)) where
  comp := fun n => condScale c (decide (0 ≤ n + d)) (decide (n + d = 0))
  comm_x := fun n v => by
    by_cases h : n + 1 + d = 0
    · have hv : v = ((freeKxMod k d).deg n).zero := cond_false_sub _ (decide_eq_false (by omega)) _ _
      rw [hv]
      exact (congrArg (condScale c (decide (0 ≤ n + 1 + d)) (decide (n + 1 + d = 0))).toFun
        (map_zero' ((freeKxMod k d).actX n))).trans (map_zero' _)
    · exact cond_false_sub _ (decide_eq_false h) _ _

theorem homIso (d : Int) :
    ∃ (toK : GrKxHom k (freeKxMod k d) (pushforwardZero k (grSkyscraper k d)) → k.Carrier)
      (ofK : k.Carrier → GrKxHom k (freeKxMod k d) (pushforwardZero k (grSkyscraper k d))),
      (∀ c, toK (ofK c) = c) ∧ (∀ φ, ofK (toK φ) = φ) := by
  have hb1 : decide (0 ≤ -d + d) = true := decide_eq_true (by omega)
  have hb2 : decide (-d + d = 0) = true := decide_eq_true (by omega)
  refine ⟨fun φ => condGet _ hb2 ((φ.comp (-d)).toFun (condPut _ hb1 k.one)), ofKd d, ?_, ?_⟩
  · intro c
    exact condScale_get _ _ hb1 hb2 c
  · intro φ
    apply hom_ext
    intro n v
    by_cases h : n + d = 0
    · obtain rfl : n = -d := by omega
      exact condScale_rec _ _ hb1 hb2 (φ.comp (-d)) v
    · exact cond_false_sub _ (decide_eq_false h) _ _

def F2 : FieldData where
  Carrier := Bool
  zero := false
  one := true
  add := Bool.xor
  neg := id
  mul := and
  inv := id
  one_ne_zero := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

end P2


section P2b
variable {k : FieldData}

theorem part2a (E : GrVect k) (f : GrVectHom k (grSkyscraper k (-1)) E)
    (g : GrVectHom k E (grSkyscraper k 0)) (h : IsGrVectSES k f g) : SplitsGrVectSES k g := by
  have hs := fun n => sect _ _ (g.comp n) (h.2.1 n)
  exact ⟨⟨fun n => Classical.choose (hs n)⟩, fun n z => Classical.choose_spec (hs n) z⟩

theorem part2b : ∃ (E : GrKxMod k)
      (f : GrKxHom k (pushforwardZero k (grSkyscraper k (-1))) E)
      (g : GrKxHom k E (pushforwardZero k (grSkyscraper k 0))),
    (∀ (n : Int) (v : (E.deg n).Carrier),
      (E.actX (n + 1)).toFun ((E.actX n).toFun v) = (E.deg (n + 1 + 1)).zero) ∧
    IsGrKxSES k f g ∧ ¬ SplitsGrKxSES k g := by
  refine ⟨Ek k 0, f2b, g2b, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro n v
    funext h
    show (if hm : n + 1 = 0 then (if hm' : n = 0 then v _ else k.zero) else k.zero) = k.zero
    split_ifs <;> first | rfl | omega
  · intro n
    apply fromCond_inj
    intro hb x y hxy
    have h1 := of_decide_eq_true hb
    exact congrFun hxy (Or.inr (by omega))
  · intro n
    apply toCond_surj
    intro hb z
    exact ⟨fun _ => z, rfl⟩
  · intro n y
    by_cases h0 : n = 0
    · subst h0
      have hg := toCond_true_iff ((Ek k 0).deg 0) (decide ((0 : Int) + 0 = 0)) (by decide)
        (fun hb => evalAt (Or.inl (by have := of_decide_eq_true hb; omega))) y
      have hf : ∀ x, (f2b.comp 0).toFun x = ((Ek k 0).deg 0).zero := fun x =>
        fromCond_false ((Ek k 0).deg 0) (decide ((0 : Int) + -1 = 0)) (by decide) (fun _ => constIn _) x
      refine hg.trans ⟨fun hy => ?_, fun ⟨x, hx⟩ => ?_⟩
      · exact ⟨((pushforwardZero k (grSkyscraper k (-1))).deg 0).zero,
          (hf _).trans (funext fun h => hy.symm)⟩
      · exact congrFun (hx.symm.trans (hf x)) (Or.inl rfl)
    · by_cases h1 : n = 1
      · subst h1
        constructor
        · intro _
          exact fromCond_true_surj ((Ek k 0).deg 1) (decide ((1 : Int) + -1 = 0)) (by decide)
            (fun _ => constIn _) y
            ⟨y (Or.inr rfl), rfl⟩
        · intro _
          exact cond_false_sub (decide ((1 : Int) + 0 = 0)) (by decide) _ _
      · have hy : y = ((Ek k 0).deg n).zero := funext fun h => absurd h (by omega)
        constructor
        · intro _
          refine ⟨((pushforwardZero k (grSkyscraper k (-1))).deg n).zero, ?_⟩
          rw [map_zero', hy]
        · intro _
          rw [hy, map_zero']
  · rintro ⟨s, hs⟩
    have h0 := hs 0 (show ((pushforwardZero k (grSkyscraper k 0)).deg 0).Carrier from k.one)
    have hc := (s.comm_x 0 (show ((pushforwardZero k (grSkyscraper k 0)).deg 0).Carrier from k.one))
    have hz : (s.comp (0 + 1)).toFun (((pushforwardZero k (grSkyscraper k 0)).actX 0).toFun k.one) =
        ((Ek k 0).deg (0 + 1)).zero := map_zero' _
    rw [hz] at hc
    have h2 := congrFun hc (Or.inr rfl)
    have h2' : ((Ek k 0).actX 0).toFun ((s.comp 0).toFun k.one) (Or.inr rfl) =
        ((s.comp 0).toFun k.one) (Or.inl rfl) := by
      show (if hm : (0 : Int) = 0 then ((s.comp 0).toFun k.one) (Or.inl hm) else k.zero) = _
      exact dif_pos rfl
    have h3 : ((s.comp 0).toFun k.one) (Or.inl rfl) = k.zero := h2'.symm.trans h2.symm
    have h4 : ((s.comp 0).toFun k.one) (Or.inl rfl) = k.one := h0
    exact k.one_ne_zero (h4.symm.trans h3)

def aug : GrKxHom k (freeKxMod k 0) (pushforwardZero k (grSkyscraper k 0)) := ofKd 0 k.one

theorem part2c :
    ∃ aug : GrKxHom k (freeKxMod k 0) (pushforwardZero k (grSkyscraper k 0)),
      IsGrKxSES k (koszulMulX k) aug ∧
      (∀ (d : Int) (φ : GrKxHom k (freeKxMod k 0) (pushforwardZero k (grSkyscraper k d)))
         (n : Int) (v : ((freeKxMod k (-1)).deg n).Carrier),
        ((koszulExtDiff k (pushforwardZero k (grSkyscraper k d)) φ).comp n).toFun v =
          ((pushforwardZero k (grSkyscraper k d)).deg n).zero) ∧
      (∃ (toK : GrKxHom k (freeKxMod k 0) (pushforwardZero k (grSkyscraper k 0)) → k.Carrier)
         (ofK : k.Carrier → GrKxHom k (freeKxMod k 0) (pushforwardZero k (grSkyscraper k 0))),
        (∀ c, toK (ofK c) = c) ∧ (∀ φ, ofK (toK φ) = φ)) ∧
      (∃ (toK : GrKxHom k (freeKxMod k (-1)) (pushforwardZero k (grSkyscraper k (-1))) → k.Carrier)
         (ofK : k.Carrier → GrKxHom k (freeKxMod k (-1)) (pushforwardZero k (grSkyscraper k (-1)))),
        (∀ c, toK (ofK c) = c) ∧ (∀ ψ, ofK (toK ψ) = ψ)) ∧
      (∀ (d : Int), d ≠ -1 →
        ∀ (ψ1 ψ2 : GrKxHom k (freeKxMod k (-1)) (pushforwardZero k (grSkyscraper k d))),
          ψ1 = ψ2) := by
  refine ⟨aug, ⟨?_, ?_, ?_⟩, ?_, homIso 0, homIso (-1), ?_⟩
  · intro n
    exact condIdMap_inj _ _ _
  · intro n
    exact condScale_surj _ _ (fun h => decide_eq_true (by have := of_decide_eq_true h; omega))
  · intro n y
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · constructor
      · intro _
        exact ⟨((freeKxMod k (-1)).deg n).zero, cond_false_sub _ (decide_eq_false (by omega)) _ _⟩
      · intro _
        exact cond_false_sub _ (decide_eq_false (by omega)) _ _
    · show k.mul k.one y = k.zero ↔ ∃ x : PUnit, k.zero = y
      have e : k.mul k.one y = y := k.one_mul y
      rw [e]
      constructor
      · rintro rfl; exact ⟨PUnit.unit, rfl⟩
      · rintro ⟨_, h⟩; exact h.symm
    · constructor
      · intro _
        exact condIdMap_surj _ _ _ (decide_eq_true (by omega)) y
      · intro _
        exact cond_false_sub _ (decide_eq_false (by omega)) _ _
  · intro d φ n v
    by_cases hn : 1 ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨w, hw⟩ := condId_factor (k := k) (decide (0 ≤ m + 0)) (decide (0 ≤ m + 1 + -1))
        (decide (0 ≤ m + 1 + 0))
        (fun h => decide_eq_true (by have := of_decide_eq_true h; omega))
        (fun h => decide_eq_true (by have := of_decide_eq_true h; omega))
        (decide_eq_true (by omega)) v
      have hw' : ((freeKxMod k 0).actX m).toFun w = ((koszulMulX k).comp (m + 1)).toFun v := hw
      show (φ.comp (m + 1)).toFun (((koszulMulX k).comp (m + 1)).toFun v) = _
      rw [← hw']
      exact φ.comm_x m w
    · have hv : v = ((freeKxMod k (-1)).deg n).zero := cond_false_sub _ (decide_eq_false (by omega)) _ _
      rw [hv]
      exact map_zero' _
  · intro d hd ψ1 ψ2
    apply hom_ext
    intro n v
    by_cases h : n + d = 0
    · by_cases hn : 2 ≤ n
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        obtain ⟨w, hw⟩ := condIdMap_surj (k := k) (decide (0 ≤ m + -1)) (decide (0 ≤ m + 1 + -1))
          (fun h => decide_eq_true (by have := of_decide_eq_true h; omega))
          (decide_eq_true (by omega)) v
        have hw' : ((freeKxMod k (-1)).actX m).toFun w = v := hw
        rw [← hw']
        exact (ψ1.comm_x m w).trans (ψ2.comm_x m w).symm
      · have hv : v = ((freeKxMod k (-1)).deg n).zero :=
          cond_false_sub _ (decide_eq_false (by omega)) _ _
        rw [hv, map_zero', map_zero']
    · exact cond_false_sub _ (decide_eq_false h) _ _

end P2b

-- Part 3

section P3
variable {k : FieldData}

theorem add_zero' (V : VecSpace k) (x : V.Carrier) : V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

theorem add_neg' (V : VecSpace k) (x : V.Carrier) : V.add x (V.neg x) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

theorem neg_unique (V : VecSpace k) {a b : V.Carrier} (h : V.add a b = V.zero) : a = V.neg b := by
  calc a = V.add a (V.add b (V.neg b)) := by rw [add_neg', add_zero']
    _ = V.add (V.add a b) (V.neg b) := (V.add_assoc _ _ _).symm
    _ = V.neg b := by rw [h, V.zero_add]

theorem map_neg' {V W : VecSpace k} (L : LinMap k V W) (x : V.Carrier) :
    L.toFun (V.neg x) = W.neg (L.toFun x) :=
  neg_unique W (by rw [← L.map_add, V.add_left_neg, map_zero'])

theorem eq_zero_of_neg (V : VecSpace k) {x : V.Carrier} (h : V.neg x = V.zero) : x = V.zero := by
  have := V.add_left_neg x
  rw [h, V.zero_add] at this
  exact this

theorem sub_of_eq (V : VecSpace k) {A B C : V.Carrier} (h : A = V.add B C) :
    B = V.add A (V.neg C) := by
  rw [h, V.add_assoc, add_neg', add_zero']

theorem add_sub_cancel'' (V : VecSpace k) (a b : V.Carrier) :
    V.add (V.add a b) (V.neg a) = b := by
  rw [V.add_comm a b, V.add_assoc, add_neg', add_zero']

theorem eq_add_of_add_neg (V : VecSpace k) {P Q R : V.Carrier}
    (h : V.add P (V.neg Q) = V.neg R) : P = V.add Q (V.neg R) := by
  calc P = V.add (V.add P (V.neg Q)) Q := by rw [V.add_assoc, V.add_left_neg, add_zero']
    _ = V.add (V.neg R) Q := by rw [h]
    _ = V.add Q (V.neg R) := V.add_comm _ _

theorem iter_congr (C : KuComplex k) (i : Int) {a b : Nat} (h : a = b) (x : (C.deg i).Carrier) :
    actUIter k C i a x = actUIter k C i b x := by rw [h]

theorem iter_add (C : KuComplex k) (i : Int) (a b : Nat) (x : (C.deg i).Carrier) :
    actUIter k C i (a + b) x = actUIter k C i a (actUIter k C i b x) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show (C.actU i).toFun _ = (C.actU i).toFun _
    rw [ih]

theorem iter_map_add (C : KuComplex k) (i : Int) (m : Nat) (x y : (C.deg i).Carrier) :
    actUIter k C i m ((C.deg i).add x y) =
      (C.deg i).add (actUIter k C i m x) (actUIter k C i m y) := by
  induction m with
  | zero => rfl
  | succ m ih => show (C.actU i).toFun _ = _; rw [ih, (C.actU i).map_add]; rfl

theorem iter_zero (C : KuComplex k) (i : Int) (m : Nat) :
    actUIter k C i m (C.deg i).zero = (C.deg i).zero := by
  induction m with
  | zero => rfl
  | succ m ih => show (C.actU i).toFun _ = _; rw [ih, map_zero']

theorem iter_neg (C : KuComplex k) (i : Int) (m : Nat) (x : (C.deg i).Carrier) :
    actUIter k C i m ((C.deg i).neg x) = (C.deg i).neg (actUIter k C i m x) := by
  induction m with
  | zero => rfl
  | succ m ih => show (C.actU i).toFun _ = _; rw [ih, map_neg']; rfl

theorem iter_diff (C : KuComplex k) (i : Int) (m : Nat) (x : (C.deg i).Carrier) :
    actUIter k C (i + 1) m ((C.diff i).toFun x) = (C.diff i).toFun (actUIter k C i m x) := by
  induction m with
  | zero => rfl
  | succ m ih => show (C.actU (i + 1)).toFun _ = _; rw [ih, ← C.diff_u]; rfl

theorem iter_f {C D : KuComplex k} (f : KuChainMap k C D) (i : Int) (m : Nat) (x : (C.deg i).Carrier) :
    actUIter k D i m ((f.comp i).toFun x) = (f.comp i).toFun (actUIter k C i m x) := by
  induction m with
  | zero => rfl
  | succ m ih => show (D.actU i).toFun _ = _; rw [ih, ← f.comm_u]; rfl

theorem locRel_equiv (C : KuComplex k) (i : Int) : Equivalence (LocRel k C i) where
  refl := fun _ => ⟨0, rfl⟩
  symm := fun ⟨r, h⟩ => ⟨r, h.symm⟩
  trans := by
    rintro ⟨p1, p2⟩ ⟨q1, q2⟩ ⟨s1, s2⟩ ⟨r, hr⟩ ⟨t, ht⟩
    refine ⟨r + t + q1, ?_⟩
    simp only at hr ht ⊢
    calc actUIter k C i (r + t + q1 + s1) p2
        = actUIter k C i (t + s1) (actUIter k C i (r + q1) p2) := by
          rw [← iter_add]; exact iter_congr C i (by omega) _
      _ = actUIter k C i (t + s1) (actUIter k C i (r + p1) q2) := by rw [hr]
      _ = actUIter k C i (r + p1) (actUIter k C i (t + s1) q2) := by
          rw [← iter_add, ← iter_add]; exact iter_congr C i (by omega) _
      _ = actUIter k C i (r + p1) (actUIter k C i (t + q1) s2) := by rw [ht]
      _ = actUIter k C i (r + t + q1 + p1) s2 := by
          rw [← iter_add]; exact iter_congr C i (by omega) _

theorem loc_exact {C : KuComplex k} {i : Int} {m1 m2 : Nat} {x1 x2 : (C.deg i).Carrier}
    (h : mkLoc k C i m1 x1 = mkLoc k C i m2 x2) :
    ∃ r, actUIter k C i (r + m2) x1 = actUIter k C i (r + m1) x2 :=
  (Equivalence.eqvGen_iff (locRel_equiv C i)).mp (Quot.eqvGen_exact h)

def Qr (C : KuComplex k) (n : Int) (m1 : Nat) (x1 : (C.deg (n + 1)).Carrier) (m2 : Nat)
    (x2 : (C.deg (n + 1)).Carrier) : Prop :=
  ∃ (mb : Nat) (b : (C.deg n).Carrier) (r : Nat),
    actUIter k C (n + 1) (r + m2 + mb) x1 =
      (C.deg (n + 1)).add (actUIter k C (n + 1) (r + m1 + mb) x2)
        (actUIter k C (n + 1) (r + m1 + m2) ((C.diff n).toFun b))

theorem Qr_symm {C : KuComplex k} {n : Int} {m1 m2 : Nat} {x1 x2 : (C.deg (n + 1)).Carrier}
    (h : Qr C n m1 x1 m2 x2) : Qr C n m2 x2 m1 x1 := by
  obtain ⟨mb, b, r, h⟩ := h
  refine ⟨mb, (C.deg n).neg b, r, ?_⟩
  rw [map_neg', iter_neg, iter_congr C _ (show r + m2 + m1 = r + m1 + m2 by omega)]
  exact sub_of_eq _ h

theorem Qr_rep {C : KuComplex k} {n : Int} {m1 m1' m2 : Nat} {x1 x1' x2 : (C.deg (n + 1)).Carrier}
    (h : Qr C n m1 x1 m2 x2) (s : Nat)
    (hs : actUIter k C (n + 1) (s + m1') x1 = actUIter k C (n + 1) (s + m1) x1') :
    Qr C n m1' x1' m2 x2 := by
  obtain ⟨mb, b, r, h⟩ := h
  refine ⟨mb, b, r + s + m1, ?_⟩
  calc actUIter k C (n + 1) (r + s + m1 + m2 + mb) x1'
      = actUIter k C (n + 1) (r + m2 + mb) (actUIter k C (n + 1) (s + m1) x1') := by
        rw [← iter_add]; exact iter_congr C _ (by omega) _
    _ = actUIter k C (n + 1) (r + m2 + mb) (actUIter k C (n + 1) (s + m1') x1) := by rw [hs]
    _ = actUIter k C (n + 1) (s + m1') (actUIter k C (n + 1) (r + m2 + mb) x1) := by
        rw [← iter_add, ← iter_add]; exact iter_congr C _ (by omega) _
    _ = actUIter k C (n + 1) (s + m1') ((C.deg (n + 1)).add
          (actUIter k C (n + 1) (r + m1 + mb) x2)
          (actUIter k C (n + 1) (r + m1 + m2) ((C.diff n).toFun b))) := by rw [h]
    _ = _ := by
        rw [iter_map_add, ← iter_add, ← iter_add]
        rw [iter_congr C _ (show s + m1' + (r + m1 + mb) = r + s + m1 + m1' + mb by omega),
          iter_congr C _ (show s + m1' + (r + m1 + m2) = r + s + m1 + m1' + m2 by omega)]

theorem Qr_trans {C : KuComplex k} {n : Int} {m1 m2 m3 : Nat} {x1 x2 x3 : (C.deg (n + 1)).Carrier}
    (h1 : Qr C n m1 x1 m2 x2) (h2 : Qr C n m2 x2 m3 x3) : Qr C n m1 x1 m3 x3 := by
  obtain ⟨mb, b, r, h1⟩ := h1
  obtain ⟨mc, c, t, h2⟩ := h2
  refine ⟨mb + mc, (C.deg n).add (actUIter k C n mb c) (actUIter k C n mc b), t + r + m2, ?_⟩
  have e1 : actUIter k C (n + 1) (t + r + m2 + m3 + (mb + mc)) x1 =
      actUIter k C (n + 1) (t + m3 + mc) (actUIter k C (n + 1) (r + m2 + mb) x1) := by
    rw [← iter_add]; exact iter_congr C _ (by omega) _
  rw [e1, h1, iter_map_add, ← iter_add (i := n + 1) (a := t + m3 + mc) (b := r + m1 + m2),
    iter_congr C _ (show r + m1 + mb = r + m1 + mb by rfl),
    show actUIter k C (n + 1) (t + m3 + mc) (actUIter k C (n + 1) (r + m1 + mb) x2) =
      actUIter k C (n + 1) (r + m1 + mb) (actUIter k C (n + 1) (t + m3 + mc) x2) by
        rw [← iter_add, ← iter_add]; exact iter_congr C _ (by omega) _,
    h2, iter_map_add, ← iter_add, ← iter_add, (C.deg (n + 1)).add_assoc,
    (C.diff n).map_add, iter_map_add, ← iter_diff, ← iter_diff, ← iter_add, ← iter_add]
  rw [iter_congr C _ (show r + m1 + mb + (t + m2 + mc) = t + r + m2 + m1 + (mb + mc) by omega),
    iter_congr C _ (show r + m1 + mb + (t + m2 + m3) = t + r + m2 + m1 + m3 + mb by omega),
    iter_congr C _ (show t + m3 + mc + (r + m1 + m2) = t + r + m2 + m1 + m3 + mc by omega)]

abbrev Zc (C : KuComplex k) (n : Int) :=
  { z : LocDeg k C (n + 1) // locDiff k C (n + 1) z = locZero k C (n + 1 + 1) }

def Rel' (C : KuComplex k) (n : Int) (z1 z2 : Zc C n) : Prop :=
  ∀ m1 x1 m2 x2, z1.val = mkLoc k C (n + 1) m1 x1 → z2.val = mkLoc k C (n + 1) m2 x2 →
    Qr C n m1 x1 m2 x2

theorem rel_of_lcr {C : KuComplex k} {n : Int} {z1 z2 : Zc C n} (h : LocCohomRel k C n z1 z2) :
    Rel' C n z1 z2 := by
  obtain ⟨m1, m2, mb, x1, x2, b, h1, h2, r, heq⟩ := h
  intro m1' x1' m2' x2' h1' h2'
  obtain ⟨s, hs⟩ := loc_exact (h1.symm.trans h1')
  obtain ⟨s', hs'⟩ := loc_exact (h2.symm.trans h2')
  have q1 : Qr C n m1' x1' m2 x2 := Qr_rep ⟨mb, b, r, heq⟩ s hs
  exact Qr_symm (Qr_rep (Qr_symm q1) s' hs')

theorem rel'_equiv (C : KuComplex k) (n : Int) : Equivalence (Rel' C n) where
  refl := by
    intro z m1 x1 m2 x2 h1 h2
    obtain ⟨s, hs⟩ := loc_exact (h1.symm.trans h2)
    refine ⟨0, (C.deg n).zero, s, ?_⟩
    rw [map_zero', iter_zero, add_zero']
    simpa only [Nat.add_zero] using hs
  symm := fun h m1 x1 m2 x2 h1 h2 => Qr_symm (h m2 x2 m1 x1 h2 h1)
  trans := by
    intro z1 z2 z3 h12 h23 m1 x1 m3 x3 h1 h3
    obtain ⟨⟨m2, x2⟩, e2⟩ := Quot.exists_rep z2.val
    exact Qr_trans (h12 m1 x1 m2 x2 h1 e2.symm) (h23 m2 x2 m3 x3 e2.symm h3)

theorem coh_exact {C : KuComplex k} {n : Int} {z1 z2 : Zc C n}
    (h : mkLocCohom k C n z1 = mkLocCohom k C n z2) : Rel' C n z1 z2 :=
  (Equivalence.eqvGen_iff (rel'_equiv C n)).mp
    (Relation.EqvGen.mono (fun _ _ h => rel_of_lcr h) _ _ (Quot.eqvGen_exact h))

theorem cocyc_tors {C : KuComplex k} {i : Int} (z : Zc C i) {m : Nat} {x : (C.deg (i + 1)).Carrier}
    (e : Quot.mk _ (m, x) = z.val) :
    ∃ r, (C.diff (i + 1)).toFun (actUIter k C (i + 1) r x) = (C.deg (i + 1 + 1)).zero := by
  have h := z.2
  rw [← e] at h
  obtain ⟨r, hr⟩ := loc_exact (C := C)
    (h : mkLoc k C (i + 1 + 1) m ((C.diff (i + 1)).toFun x) = mkLoc k C (i + 1 + 1) 0 (C.deg (i + 1 + 1)).zero)
  refine ⟨r, ?_⟩
  rw [iter_zero, Nat.add_zero, iter_diff] at hr
  exact hr

theorem locDiff_locMap {C D : KuComplex k} (f : KuChainMap k C D) (i : Int) (w : LocDeg k C i) :
    locDiff k D i (locMap k f i w) = locMap k f (i + 1) (locDiff k C i w) := by
  induction w using Quot.ind with
  | _ p =>
  show mkLoc k D (i + 1) p.1 ((D.diff i).toFun ((f.comp i).toFun p.2)) =
    mkLoc k D (i + 1) p.1 ((f.comp (i + 1)).toFun ((C.diff i).toFun p.2))
  rw [f.comm_d]

theorem locMap_zero {C D : KuComplex k} (f : KuChainMap k C D) (i : Int) :
    locMap k f i (locZero k C i) = locZero k D i := by
  show mkLoc k D i 0 ((f.comp i).toFun (C.deg i).zero) = mkLoc k D i 0 (D.deg i).zero
  rw [map_zero']

theorem cocyc_map {C D : KuComplex k} (f : KuChainMap k C D) {n : Int} (z : Zc C n) :
    locDiff k D (n + 1) (locMap k f (n + 1) z.val) = locZero k D (n + 1 + 1) := by
  rw [locDiff_locMap, z.2, locMap_zero]

theorem map_rel {C D : KuComplex k} (f : KuChainMap k C D) {n : Int} {z1 z2 : Zc C n}
    (h : LocCohomRel k C n z1 z2) :
    LocCohomRel k D n ⟨locMap k f (n + 1) z1.val, cocyc_map f z1⟩ ⟨locMap k f (n + 1) z2.val, cocyc_map f z2⟩ := by
  obtain ⟨m1, m2, mb, x1, x2, b, h1, h2, r, heq⟩ := h
  refine ⟨m1, m2, mb, (f.comp _).toFun x1, (f.comp _).toFun x2, (f.comp _).toFun b,
    by show locMap k f (n + 1) z1.val = _; rw [h1]; rfl,
    by show locMap k f (n + 1) z2.val = _; rw [h2]; rfl, r, ?_⟩
  rw [← f.comm_d, iter_f, iter_f, iter_f, ← (f.comp (n + 1)).map_add, heq]

theorem part3 (C D : KuComplex k) (f : KuChainMap k C D) (hT : ConeIsUTorsion k f) (n : Int) :
    ∃ Hmap : LocCohom k C n → LocCohom k D n,
      (∀ (z : { z : LocDeg k C (n + 1) // locDiff k C (n + 1) z = locZero k C (n + 1 + 1) })
         (hz : locDiff k D (n + 1) (locMap k f (n + 1) z.val) = locZero k D (n + 1 + 1)),
        Hmap (mkLocCohom k C n z) = mkLocCohom k D n ⟨locMap k f (n + 1) z.val, hz⟩) ∧
      (∀ a b : LocCohom k C n, Hmap a = Hmap b → a = b) ∧
      (∀ b : LocCohom k D n, ∃ a : LocCohom k C n, Hmap a = b) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  refine ⟨Quot.lift (fun z => mkLocCohom k D (n' + 1) ⟨locMap k f (n' + 1 + 1) z.val, cocyc_map f z⟩)
    (fun z1 z2 h => Quot.sound (map_rel f h)), fun z hz => rfl, ?_, ?_⟩
  · intro a b hab
    induction a using Quot.ind with
    | _ z1 =>
    induction b using Quot.ind with
    | _ z2 =>
    obtain ⟨⟨m1, x1⟩, e1⟩ := Quot.exists_rep z1.val
    obtain ⟨⟨m2, x2⟩, e2⟩ := Quot.exists_rep z2.val
    have hR := coh_exact hab
    obtain ⟨mb, b, r, heq⟩ := hR m1 ((f.comp _).toFun x1) m2 ((f.comp _).toFun x2)
      (by show locMap k f _ z1.val = _; rw [← e1]; rfl)
      (by show locMap k f _ z2.val = _; rw [← e2]; rfl)
    obtain ⟨r1, hr1⟩ := cocyc_tors z1 e1
    obtain ⟨r2, hr2⟩ := cocyc_tors z2 e2
    let N := r + r1 + r2
    let Cs := C.deg (n' + 1 + 1)
    let A1 := actUIter k C (n' + 1 + 1) (N + m2 + mb) x1
    let A2 := actUIter k C (n' + 1 + 1) (N + m1 + mb) x2
    let X := Cs.add A1 (Cs.neg A2)
    let B := actUIter k D (n' + 1) (N + m1 + m2) b
    have hdA1 : (C.diff (n' + 1 + 1)).toFun A1 = (C.deg (n' + 1 + 1 + 1)).zero := by
      show (C.diff (n' + 1 + 1)).toFun (actUIter k C (n' + 1 + 1) (N + m2 + mb) x1) = _
      rw [iter_congr C _ (show N + m2 + mb = (r + r2 + m2 + mb) + r1 by omega), iter_add,
        ← iter_diff, hr1, iter_zero]
    have hdA2 : (C.diff (n' + 1 + 1)).toFun A2 = (C.deg (n' + 1 + 1 + 1)).zero := by
      show (C.diff (n' + 1 + 1)).toFun (actUIter k C (n' + 1 + 1) (N + m1 + mb) x2) = _
      rw [iter_congr C _ (show N + m1 + mb = (r + r1 + m1 + mb) + r2 by omega), iter_add,
        ← iter_diff, hr2, iter_zero]
    have hdX : (C.diff (n' + 1 + 1)).toFun X = (C.deg (n' + 1 + 1 + 1)).zero := by
      show (C.diff (n' + 1 + 1)).toFun (Cs.add A1 (Cs.neg A2)) = _
      rw [(C.diff _).map_add, map_neg', hdA1, hdA2]
      exact add_neg' _ _
    have hfX : (f.comp (n' + 1 + 1)).toFun X = (D.diff (n' + 1)).toFun B := by
      show (f.comp (n' + 1 + 1)).toFun (Cs.add A1 (Cs.neg A2)) = _
      rw [(f.comp _).map_add, map_neg']
      have hfA1 : (f.comp (n' + 1 + 1)).toFun A1 =
          (D.deg (n' + 1 + 1)).add ((f.comp (n' + 1 + 1)).toFun A2) ((D.diff (n' + 1)).toFun B) := by
        show (f.comp _).toFun (actUIter k C _ (N + m2 + mb) x1) =
          (D.deg _).add ((f.comp _).toFun (actUIter k C _ (N + m1 + mb) x2))
            ((D.diff _).toFun (actUIter k D _ (N + m1 + m2) b))
        rw [← iter_f, ← iter_f, ← iter_diff, iter_congr D _ (show N + m2 + mb = (r1 + r2) + (r + m2 + mb) by omega),
          iter_add, heq, iter_map_add, ← iter_add, ← iter_add,
          iter_congr D _ (show r1 + r2 + (r + m1 + mb) = N + m1 + mb by omega),
          iter_congr D _ (show r1 + r2 + (r + m1 + m2) = N + m1 + m2 by omega)]
      rw [hfA1]
      exact add_sub_cancel'' _ _ _
    have hcoc : IsConeCocycle k f n' X ((D.deg (n' + 1)).neg B) := by
      refine ⟨hdX, ?_⟩
      rw [hfX, map_neg']
      exact add_neg' _ _
    obtain ⟨m, a, b', ha, _⟩ := hT n' X _ hcoc
    have hX : actUIter k C (n' + 1 + 1) m X =
        Cs.add (actUIter k C (n' + 1 + 1) (m + N + m2 + mb) x1)
          (Cs.neg (actUIter k C (n' + 1 + 1) (m + N + m1 + mb) x2)) := by
      show actUIter k C _ m (Cs.add A1 (Cs.neg A2)) = _
      rw [iter_map_add, iter_neg, ← iter_add, ← iter_add]
      rw [iter_congr C _ (show m + (N + m2 + mb) = m + N + m2 + mb by omega),
        iter_congr C _ (show m + (N + m1 + mb) = m + N + m1 + mb by omega)]
    rw [hX] at ha
    have hb := eq_add_of_add_neg _ ha
    rw [← map_neg'] at hb
    apply Quot.sound
    refine ⟨m1, m2, m + N + mb + m1 + m2, x1, x2, (C.deg (n' + 1)).neg a, e1.symm, e2.symm, 0, ?_⟩
    have := congrArg (actUIter k C (n' + 1 + 1) (m1 + m2)) hb
    rw [iter_map_add, ← iter_add, ← iter_add] at this
    rw [iter_congr C _ (show 0 + m2 + (m + N + mb + m1 + m2) = m1 + m2 + (m + N + m2 + mb) by omega),
      iter_congr C _ (show 0 + m1 + (m + N + mb + m1 + m2) = m1 + m2 + (m + N + m1 + mb) by omega),
      iter_congr C _ (show 0 + m1 + m2 = m1 + m2 by omega)]
    exact this
  · intro w
    induction w using Quot.ind with
    | _ z =>
    obtain ⟨⟨m, y⟩, e⟩ := Quot.exists_rep z.val
    obtain ⟨r, hr⟩ := cocyc_tors z e
    have hcoc : IsConeCocycle k f (n' + 1) (C.deg (n' + 1 + 1 + 1)).zero
        (actUIter k D (n' + 1 + 1) r y) := by
      refine ⟨map_zero' _, ?_⟩
      rw [map_zero', hr]
      exact (D.deg _).zero_add _
    obtain ⟨m', a, b, ha, hb⟩ := hT (n' + 1) _ _ hcoc
    have hda : (C.diff (n' + 1 + 1)).toFun a = (C.deg (n' + 1 + 1 + 1)).zero :=
      eq_zero_of_neg _ (by rw [← ha, iter_zero])
    let M := m + r + m'
    refine ⟨Quot.mk _ ⟨mkLoc k C (n' + 1 + 1) M a, ?_⟩, ?_⟩
    · show mkLoc k C (n' + 1 + 1 + 1) M ((C.diff (n' + 1 + 1)).toFun a) =
        mkLoc k C (n' + 1 + 1 + 1) 0 (C.deg (n' + 1 + 1 + 1)).zero
      rw [hda]
      apply Quot.sound
      exact ⟨0, by rw [iter_zero, iter_zero]⟩
    · apply Quot.sound
      refine ⟨M, m, M, (f.comp _).toFun a, y, (D.deg (n' + 1)).neg b, rfl, e.symm, 0, ?_⟩
      have hfa := sub_of_eq _ hb
      rw [← iter_add] at hfa
      have := congrArg (actUIter k D (n' + 1 + 1) (m + M)) hfa
      rw [iter_map_add, ← iter_add, iter_neg] at this
      rw [map_neg', iter_neg, iter_congr D _ (show 0 + m + M = m + M by omega),
        iter_congr D _ (show 0 + M + M = m + M + (m' + r) by omega),
        iter_congr D _ (show 0 + M + m = m + M by omega)]
      exact this

end P3

end OMA.P_mo_48407

theorem OMA.solution : type_of% @OMA.S_mo_48407.main := by
  refine ⟨OMA.P_mo_48407.part1, ⟨⟨OMA.P_mo_48407.F2, trivial⟩, fun k => ⟨OMA.P_mo_48407.part2a,
    OMA.P_mo_48407.part2b, OMA.P_mo_48407.part2c, OMA.P_mo_48407.part2d⟩⟩, ?_⟩
  intro k C D f hT n
  exact OMA.P_mo_48407.part3 C D f hT n
