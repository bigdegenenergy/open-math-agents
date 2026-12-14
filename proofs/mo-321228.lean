import OMAStatements.S_mo_321228
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

open OMA.S_mo_321228

namespace OMA.P_mo_321228

lemma pow_cast (n : Nat) : (pow2Int n : ℚ) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow2Int, ih, pow_succ, mul_comm]

lemma ratio_rel (p q : Int × Nat) :
    (p.1 : ℚ) / 2 ^ p.2 = (q.1 : ℚ) / 2 ^ q.2 ↔ DyadicRel p q := by
  rw [div_eq_div_iff (by positivity) (by positivity), ← pow_cast, ← pow_cast]
  norm_cast

def val : S_mo_321228.Dyadic → ℚ :=
  Quot.lift (fun p => (p.1 : ℚ) / 2 ^ p.2) (fun p q h => (ratio_rel p q).2 h)

lemma val_inj : Function.Injective val := by
  intro u v
  refine Quot.inductionOn u (fun p => ?_)
  refine Quot.inductionOn v (fun q h => ?_)
  exact Quot.sound ((ratio_rel p q).1 h)

@[simp] lemma val_zero : val dyadicZero = 0 := by
  change (0 : ℚ) / 2 ^ (0 : Nat) = 0
  simp

@[simp] lemma val_neg (u : S_mo_321228.Dyadic) : val (dyadicNeg u) = -val u := by
  refine Quot.inductionOn u (fun p => ?_)
  change ((-p.1 : Int) : ℚ) / 2 ^ p.2 = -((p.1 : ℚ) / 2 ^ p.2)
  simp [neg_div]

@[simp] lemma val_double (u : S_mo_321228.Dyadic) : val (dyadicDouble u) = 2 * val u := by
  refine Quot.inductionOn u (fun p => ?_)
  change ((2 * p.1 : Int) : ℚ) / 2 ^ p.2 = 2 * ((p.1 : ℚ) / 2 ^ p.2)
  simp [mul_div_assoc]

@[simp] lemma val_half (u : S_mo_321228.Dyadic) : val (dyadicHalf u) = (2 : ℚ)⁻¹ * val u := by
  refine Quot.inductionOn u (fun p => ?_)
  change (p.1 : ℚ) / 2 ^ (p.2 + 1) = 2⁻¹ * ((p.1 : ℚ) / 2 ^ p.2)
  rw [pow_succ]
  field_simp
  <;> ring

@[simp] lemma val_add (u v : S_mo_321228.Dyadic) : val (dyadicAdd u v) = val u + val v := by
  refine Quot.inductionOn u (fun p => Quot.inductionOn v (fun q => ?_))
  change ((p.1 * pow2Int q.2 + q.1 * pow2Int p.2 : Int) : ℚ) / 2 ^ (p.2 + q.2) =
    (p.1 : ℚ) / 2 ^ p.2 + (q.1 : ℚ) / 2 ^ q.2
  simp [pow_cast, pow_add, div_add_div _ _ (by positivity : (2 : ℚ) ^ p.2 ≠ 0)
    (by positivity : (2 : ℚ) ^ q.2 ≠ 0), mul_comm (q.1 : ℚ)]

lemma val_iter (f : S_mo_321228.Dyadic → S_mo_321228.Dyadic) (c : ℚ) (hf : ∀ u, val (f u) = c * val u)
    (n : Nat) (u : S_mo_321228.Dyadic) : val (iterFn f n u) = c ^ n * val u := by
  induction n with
  | zero => simp [iterFn]
  | succ n ih => rw [iterFn, hf, ih, pow_succ]; ring

@[simp] lemma val_scale (n : Int) (u : S_mo_321228.Dyadic) :
    val (dyadicScalePow2 n u) = (2 : ℚ) ^ n * val u := by
  cases n with
  | ofNat n => simpa [dyadicScalePow2, zpow_natCast] using val_iter _ _ val_double n u
  | negSucc n => simpa [dyadicScalePow2, zpow_negSucc, inv_pow] using (val_iter _ _ val_half (n + 1) u)

lemma two_ne : (2 : ℚ) ≠ 0 := by decide

def bs : GrpStruct (S_mo_321228.Dyadic × Int) where
  mul := bs12Mul
  one := bs12One
  inv := bs12Inv
  mul_assoc a b c := Prod.ext
    (val_inj (by simp [bs12Mul, zpow_add₀ two_ne]; ring))
    (by simp [bs12Mul, add_assoc])
  one_mul a := Prod.ext (val_inj (by simp [bs12Mul, bs12One])) (by simp [bs12Mul, bs12One])
  mul_one a := Prod.ext (val_inj (by simp [bs12Mul, bs12One])) (by simp [bs12Mul, bs12One])
  inv_mul_cancel a := Prod.ext
    (val_inj (by simp [bs12Mul, bs12Inv, bs12One])) (by simp [bs12Mul, bs12Inv, bs12One])
  mul_inv_cancel a := Prod.ext
    (val_inj (by simp [bs12Mul, bs12Inv, bs12One, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ two_ne)]))
    (by simp [bs12Mul, bs12Inv, bs12One])

lemma eh {G : Type} {g : GrpStruct G} (h : EckmannHiltonData g) : IsAbelian g := by
  have e : h.e = g.one := by
    simpa [g.one_mul, g.mul_one, h.e_op, h.op_e] using h.interchange h.e g.one g.one h.e
  have hl (x : G) : h.op g.one x = x := e ▸ h.e_op x
  have hr (x : G) : h.op x g.one = x := e ▸ h.op_e x
  have left (x y : G) : h.op x y = g.mul x y := by
    simpa [g.one_mul, g.mul_one, e, hl, hr] using h.interchange x h.e h.e y
  intro x y
  simpa [g.one_mul, g.mul_one, e, hl, hr, left] using h.interchange h.e x y h.e

lemma comm_trivial {G : Type} {g : GrpStruct G} {P : Subgrp g}
    (h : ∀ a b, P.mem a → P.mem b → g.mul a b = g.mul b a)
    {x : G} (hx : InCommSubgrp g P x) : x = g.one := by
  induction hx with
  | comm a b ha hb => rw [h a b ha hb, g.mul_assoc b a, g.mul_inv_cancel, g.mul_one, g.mul_inv_cancel]
  | one => rfl
  | mul _ _ ih₁ ih₂ => rw [ih₁, ih₂, g.mul_one]
  | inv _ ih => rw [ih, ← g.mul_one (g.inv g.one), g.inv_mul_cancel]

lemma coord_zero {P : Subgrp bs} {x : S_mo_321228.Dyadic × Int}
    (hx : InCommSubgrp bs P x) : x.2 = 0 := by
  induction hx <;> simp_all [bs, bs12Mul, bs12One, bs12Inv] <;> omega

lemma diff (u : S_mo_321228.Dyadic) : dyadicAdd (dyadicDouble u) (dyadicNeg u) = u :=
  val_inj (by simp; ring)

lemma kernel_comm (u : S_mo_321228.Dyadic) : InCommSubgrp bs (topSubgrp bs) (u, 0) := by
  have h := @InCommSubgrp.comm _ bs (topSubgrp bs) (dyadicZero, 1) (u, 0) trivial trivial
  convert h using 1
  apply Prod.ext
  · apply val_inj
    simp [bs, bs12Mul, bs12Inv, bs12One]
    <;> ring
  · rfl

def dyadicOne : S_mo_321228.Dyadic := Quot.mk DyadicRel (1, 0)

lemma nonabelian : ¬ IsAbelian bs := by
  intro h
  have hx := congrArg (fun p : S_mo_321228.Dyadic × Int => val p.1)
    (h (dyadicZero, 1) (dyadicOne, 0))
  have hone : val dyadicOne = 1 := by
    change (1 : ℚ) / 2 ^ (0 : Nat) = 1
    norm_num
  change val (dyadicAdd dyadicZero (dyadicScalePow2 1 dyadicOne)) =
    val (dyadicAdd dyadicOne (dyadicScalePow2 0 dyadicZero)) at hx
  simp [hone] at hx

end OMA.P_mo_321228

open OMA.P_mo_321228

theorem OMA.solution : type_of% @OMA.S_mo_321228.main := by
  refine ⟨fun g h => ⟨eh h, fun P hp x hx => comm_trivial (fun a b _ _ => eh h a b) (hp x hx)⟩, ?_, ?_⟩
  · intro M R L₁ L₂ f g hf hg
    obtain ⟨a, ha, au⟩ := hf.2 L₂ hg.1 g
    obtain ⟨b, hb, bu⟩ := hg.2 L₁ hf.1 f
    refine ⟨a, b, ha, ?_, ?_, au⟩
    · refine (hf.2 L₁ hf.1 f).elim (fun c hc y => ?_)
      exact (hc.2 ⟨fun x => b.toFun (a.toFun x), fun m x => by rw [a.map_act, b.map_act]⟩
        (fun x => (congrArg b.toFun (ha x)).trans (hb x)) y).trans
        (hc.2 ⟨id, fun _ _ => rfl⟩ (fun _ => rfl) y).symm
    · refine (hg.2 L₂ hg.1 g).elim (fun c hc y => ?_)
      exact (hc.2 ⟨fun x => a.toFun (b.toFun x), fun m x => by rw [b.map_act, a.map_act]⟩
        (fun x => (congrArg a.toFun (hb x)).trans (ha x)) y).trans
        (hc.2 ⟨id, fun _ _ => rfl⟩ (fun _ => rfl) y).symm
  · let i : GrpHom intGrp bs := ⟨fun n => (dyadicZero, n), fun a b =>
      Prod.ext (val_inj (by simp [bs, bs12Mul])) rfl⟩
    let p : GrpHom bs intGrp := ⟨Prod.snd, fun _ _ => rfl⟩
    refine ⟨bs, i, p, fun _ _ => rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      nonabelian, fun ⟨h⟩ => nonabelian (eh h), ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨u, n⟩
      exact ⟨coord_zero, fun h => by change n = 0 at h; subst n; exact kernel_comm u⟩
    · have well : ∀ a b, AbelianizationRel bs a b → a.2 = b.2 := by
        intro a b h
        have hz := coord_zero h
        change a.2 + -b.2 = 0 at hz
        omega
      refine ⟨fun n => Quot.mk _ (i.toFun n), Quot.lift Prod.snd well, fun _ => rfl, fun _ => rfl, ?_⟩
      intro q
      refine Quot.inductionOn q (fun x => Quot.sound ?_)
      change InCommSubgrp bs (topSubgrp bs) (bs.mul (i.toFun x.2) (bs.inv x))
      have hz : (bs.mul (i.toFun x.2) (bs.inv x)).2 = 0 := by simp [bs, bs12Mul, bs12Inv, i]
      rw [show bs.mul (i.toFun x.2) (bs.inv x) = (_, 0) from Prod.ext rfl hz]
      exact kernel_comm _
    · simp only [diff]
      exact ⟨fun _ _ h => h, fun w => ⟨w, rfl⟩⟩
    · intro P hP x hx
      apply comm_trivial _ (hP x hx)
      rintro ⟨a, m⟩ ⟨b, n⟩ ha hb
      have hm : m = 0 := coord_zero (hP _ ha)
      have hn : n = 0 := coord_zero (hP _ hb)
      subst m
      subst n
      exact Prod.ext (val_inj (by simp [bs, bs12Mul, add_comm])) rfl
    · rintro ⟨f⟩
      apply nonabelian
      intro a b
      rw [← f.right_inv a, ← f.right_inv b, ← f.toHom.map_mul, ← f.toHom.map_mul]
      exact congrArg f.toHom.toFun (Int.add_comm _ _)
