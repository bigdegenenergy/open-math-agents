import OMAStatements.S_mo_422316
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open OMA.S_mo_422316

namespace OMA.P_mo_422316

variable {V U : Type} [AddCommGroup V] [CommGroup U] {B : V → V → U}

theorem zeroLeft (h : IsBimult B) (w : V) : B 0 w = 1 := by
  have e : B 0 w = B 0 w * B 0 w := by simpa using h.1 0 0 w
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

theorem flipBimult (h : IsBimult B) : IsBimult (fun v w => B w v) :=
  ⟨fun a b w => h.2 w a b, fun w a b => h.1 a b w⟩

theorem negLeft (h : IsBimult B) (v w : V) : B (-v) w = (B v w)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← h.1, neg_add_cancel, zeroLeft h]

theorem altBimult (h : IsBimult B) : IsBimult (altForm B) := by
  constructor
  · intro x y z
    unfold altForm
    rw [h.1, h.2]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · intro x y z
    unfold altForm
    rw [h.2, h.1]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel

theorem latticeSymm {Λ : V → Prop} {q : V → U}
    (hq : ∀ a b, Λ a → Λ b → q (a+b) = q a * q b * B b a)
    {a b} (ha : Λ a) (hb : Λ b) : B a b = B b a := by
  apply mul_left_cancel (a := q a * q b)
  rw [← hq a b ha hb, add_comm a b, hq b a hb ha, mul_comm (q b) (q a)]
  
theorem commFormula (h : IsBimult B) (c e : U) (x y : V) :
    thetaComm B (c,x) (e,y) = (altForm B x y, 0) := by
  apply Prod.ext
  · simp only [thetaComm, thetaMul, thetaInv, altForm, h.1, h.2,
      negLeft h, negLeft (flipBimult h)]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · simp only [thetaComm, thetaMul, thetaInv]
    abel

theorem descentFormula (h : IsBimult B) (c : U) (x y v : V) :
    cartierDescent B (fun w => c * B w y) x y v = altForm B x y := by
  simp only [cartierDescent, altForm, h.1]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

theorem stdAlt (d : ℕ) (x y : ℤ × ℤ) :
    (altForm (stdB d) x y).toAdd = ((x.1 * y.2 - y.1 * x.2 : ℤ) : ZMod d) := by
  simp [altForm, stdB, toAdd_mul, toAdd_inv, sub_eq_add_neg]

theorem descentUnit (h : IsBimult B) (x y v : V) :
    cartierDescent B (fun w => B w y) x y v = altForm B x y := by
  simpa using descentFormula h 1 x y v

end OMA.P_mo_422316

open OMA.P_mo_422316

theorem OMA.solution : type_of% @OMA.S_mo_422316.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ U _ Λ B q h hq
    have ha := altBimult h
    refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro a b v ha hb
      simp only [ahFactor, hq a b ha hb, h.1, h.2]
      ac_rfl
    · intro a b ha hb
      exact mul_inv_eq_one.mpr (latticeSymm hq ha hb)
    · intro l _
      exact zeroLeft ha l
    · intro a b ha' hb' l hl
      rw [ha.1, ha' l hl, hb' l hl, one_mul]
    · intro a ha' l hl
      rw [negLeft ha, ha' l hl, inv_one]
    · intro x
      constructor
      · intro hi l hl
        apply mul_inv_eq_one.mpr
        have e := hi l 0 hl
        simp [ahFactor, translateFactor, zeroLeft h] at e
        exact mul_left_cancel (by simpa [mul_comm] using e.symm : q l * B x l = q l * B l x)
      · intro hx l v hl
        have e := mul_inv_eq_one.mp (hx l hl)
        simp only [ahFactor, translateFactor, h.1, e]
        ac_rfl
  · intro V _ U _ Λ B q h hq
    have ha := altBimult h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, commFormula h, ?_, ?_, ha.1, ha.2⟩
    · intro c e x y v
      simp only [thetaMul, h.1, h.2]
      ac_rfl
    · intro a b c
      apply Prod.ext
      · simp only [thetaMul, h.1, h.2]
        ac_rfl
      · exact add_assoc _ _ _
    · rintro ⟨c,x⟩
      simp [thetaMul, zeroLeft h, zeroLeft (flipBimult h)]
    · rintro ⟨c,x⟩
      simp [thetaMul, thetaInv, negLeft h, negLeft (flipBimult h), mul_assoc]
    · intro a b ha hb
      simp only [thetaMul, hq a b ha hb, latticeSymm hq ha hb]
    · intro l c x hl hx
      simp only [thetaMul, mul_inv_eq_one.mp (hx l hl), mul_comm (q l) c, add_comm l x]
    · intro x y a b hx hy ha' hb'
      have e : altForm B a y = 1 := by
        unfold altForm
        rw [mul_inv_eq_one, mul_inv_eq_one.mp (hy a ha')]
      rw [ha.1, ha.2 x, ha.2 a, hx b hb', e,
        show altForm B a b = 1 from mul_inv_eq_one.mpr (latticeSymm hq ha' hb')]
      simp
    · intro x y
      simp [altForm, mul_comm]
  · intro V _ U _ Λ B h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy
      constructor
      · intro l v hl
        simp only [h.1, mul_one, mul_inv_eq_one.mp (hy l hl), mul_comm (B v y)]
      · intro c x v
        simp only [descentFormula h, commFormula h, Prod.fst, and_self]
    · intros
      simp only [commFormula h, descentUnit h]
    · intro x
      simp only [descentUnit h]
      constructor
      · rintro hx ⟨c,y⟩ hy
        rw [commFormula h, hx y hy]
      · intro hx y hy
        simpa only [commFormula h, Prod.mk.injEq, and_true] using hx (1,y) hy
    · intro n
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x y z
        simp only [h.1, mul_pow]
      · intro x y z
        simp only [h.2, mul_pow]
      · intro x y
        simp [altForm, mul_pow, inv_pow]
  · intro d
    dsimp only
    have h : IsBimult (stdB d) := by
      constructor
      · intro x y z
        apply Multiplicative.toAdd.injective
        simp [stdB, toAdd_mul, add_mul]
      · intro x y z
        apply Multiplicative.toAdd.injective
        simp [stdB, toAdd_mul, mul_add]
    have rad (x : ℤ × ℤ) :
        (∀ y, altForm (stdB d) x y = 1) ↔ (d : ℤ) ∣ x.1 ∧ (d : ℤ) ∣ x.2 := by
      simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · intro hx
        have e (y : ℤ × ℤ) := congrArg Multiplicative.toAdd (hx y)
        have e₁ := e (0,1)
        have e₂ := e (1,0)
        simp [stdAlt, toAdd_one] at e₁ e₂
        exact ⟨e₁,e₂⟩
      · intro ⟨ha,hb⟩ y
        apply Multiplicative.toAdd.injective
        simp [stdAlt, toAdd_one, ha, hb]
    have cd (x y : ℤ × ℤ) :
        cartierDescent (stdB d) (fun v => stdB d v y) x y (0,0) = altForm (stdB d) x y := by
      simpa using descentFormula h 1 x y (0,0)
    refine ⟨⟨⟨dvd_zero _, dvd_zero _⟩, ?_, ?_⟩, h, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hx hy
      exact ⟨dvd_add hx.1 hy.1, dvd_add hx.2 hy.2⟩
    · intro x hx
      exact ⟨dvd_neg.mpr hx.1, dvd_neg.mpr hx.2⟩
    · intro a b ha hb
      apply Multiplicative.toAdd.injective
      have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha.2
      simp [stdB, toAdd_one, e]
    · intro x y hy
      apply Multiplicative.toAdd.injective
      have e₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hy.1
      have e₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hy.2
      simp [stdAlt, toAdd_one, e₁, e₂]
    · simpa only [cd] using rad
    · simpa only [commFormula h] using rad
    · intro χ hχ
      let f : ℤ × ℤ →+ ZMod d :=
        AddMonoidHom.mk' (fun v => (χ v).toAdd) (by intro v w; rw [hχ]; rfl)
      obtain ⟨a,ha⟩ := ZMod.intCast_surjective (f (1,0))
      obtain ⟨b,hb⟩ := ZMod.intCast_surjective (f (0,1))
      refine ⟨(b,-a), ?_⟩
      intro y
      rw [cd, commFormula h]
      suffices e : altForm (stdB d) (b,-a) y = χ y from ⟨e,e⟩
      apply Multiplicative.toAdd.injective
      rw [stdAlt]
      change ((b * y.2 - y.1 * -a : ℤ) : ZMod d) = f y
      have ey : y = y.1 • ((1,0) : ℤ × ℤ) + y.2 • ((0,1) : ℤ × ℤ) := by
        ext <;> simp [zsmul_eq_mul]
      conv_rhs => rw [ey, map_add, map_zsmul, map_zsmul, ← ha, ← hb]
      push_cast
      simp only [zsmul_eq_mul]
      ring
