import OMAStatements.S_mo_407134
import Mathlib

open OMA.S_mo_407134

namespace OMA.P_mo_407134

noncomputable instance asField (F : FieldData) : Field F.Carrier := by
  classical
  letI : Add F.Carrier := ⟨F.add⟩
  letI : Mul F.Carrier := ⟨F.mul⟩
  letI : Neg F.Carrier := ⟨F.neg⟩
  letI : Zero F.Carrier := ⟨F.zero⟩
  letI : One F.Carrier := ⟨F.one⟩
  letI : Inv F.Carrier := ⟨fun a => if a = F.zero then F.zero else F.inv a⟩
  refine Field.ofMinimalAxioms _ F.add_assoc F.zero_add F.neg_add F.mul_assoc
    F.mul_comm F.one_mul ?_ ?_ F.left_distrib ⟨F.one, F.zero, F.one_ne_zero⟩
  · intro a ha
    change a ≠ F.zero at ha
    change F.mul a (if a = F.zero then F.zero else F.inv a) = F.one
    rw [if_neg ha]
    exact F.mul_inv a ha
  · change (if F.zero = F.zero then F.zero else F.inv F.zero) = F.zero
    rw [if_pos rfl]

lemma inverse_eq (F : FieldData) (a : F.Carrier) (ha : a ≠ 0) : a⁻¹ = F.inv a := by
  unfold Inv.inv asField
  exact if_neg ha

lemma natCast_eq (F : FieldData) (n : Nat) : fieldNatCast F n = (n : F.Carrier) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change fieldNatCast F n + 1 = (n.succ : F.Carrier)
    rw [ih, Nat.cast_succ]

lemma intCast_eq (F : FieldData) (n : Int) : fieldIntCast F n = (n : F.Carrier) := by
  cases n with
  | ofNat n => exact natCast_eq F n
  | negSucc n =>
    change -fieldNatCast F (n + 1) = (Int.negSucc n : F.Carrier)
    rw [natCast_eq, Int.cast_negSucc]

lemma natPow_eq (F : FieldData) (a : F.Carrier) (n : Nat) :
    fieldNatPow F a n = a ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change a * fieldNatPow F a n = a ^ (n + 1)
    rw [ih, pow_succ']

lemma zPow_eq (F : FieldData) (a : F.Carrier) (ha : a ≠ 0) (n : Int) :
    fieldZPow F a n = a ^ n := by
  cases n with
  | ofNat n => exact natPow_eq F a n
  | negSucc n =>
    change F.inv (fieldNatPow F a (n + 1)) = a ^ (Int.negSucc n)
    rw [natPow_eq, zpow_negSucc, inverse_eq F _ (pow_ne_zero _ ha)]

variable {k : FieldData} (X : SmoothProjCurveData k)

instance formsGroup : AddCommGroup X.Omega1 := by
  letI : Add X.Omega1 := ⟨X.Ωadd⟩
  letI : Zero X.Omega1 := ⟨X.Ωzero⟩
  letI : Neg X.Omega1 := ⟨X.Ωneg⟩
  letI := AddGroup.ofLeftAxioms X.Ωadd_assoc X.Ωzero_add X.Ωneg_add
  exact { add_comm := X.Ωadd_comm }

noncomputable instance formsModule : Module X.K.Carrier X.Omega1 := by
  letI : SMul X.K.Carrier X.Omega1 := ⟨X.smul⟩
  exact Module.ofMinimalAxioms X.smul_add X.add_smul X.smul_mul X.smul_one

noncomputable def logForm : Additive X.K.Carrierˣ →+ X.Omega1 :=
  AddMonoidHom.mk' (fun u => ((u.toMul : X.K.Carrier)⁻¹) • X.d u.toMul) (by
    intro u v
    change (((u.toMul : X.K.Carrier) * (v.toMul : X.K.Carrier))⁻¹) •
      X.d ((u.toMul : X.K.Carrier) * (v.toMul : X.K.Carrier)) = _
    generalize hu : (u.toMul : X.K.Carrier) = a
    generalize hv : (v.toMul : X.K.Carrier) = b
    have ha : a ≠ 0 := hu ▸ u.toMul.ne_zero
    have hb : b ≠ 0 := hv ▸ v.toMul.ne_zero
    have hd : X.d (a * b) = a • X.d b + b • X.d a := X.d_mul a b
    have h₁ : (a * b)⁻¹ * a = b⁻¹ := by
      rw [← inv_mul_cancel_left₀ (mul_ne_zero ha hb) b⁻¹, mul_assoc, mul_inv_cancel₀ hb, mul_one]
    have h₂ : (a * b)⁻¹ * b = a⁻¹ := by
      rw [mul_comm a b, ← inv_mul_cancel_left₀ (mul_ne_zero hb ha) a⁻¹,
        mul_assoc, mul_inv_cancel₀ ha, mul_one]
    rw [hd, smul_add, ← mul_smul, ← mul_smul, h₁, h₂, add_comm])

lemma logForm_apply (u : X.K.Carrierˣ) :
    logForm X (Additive.ofMul u) = X.smul (X.K.inv u) (X.d u) := by
  change (u.val⁻¹) • X.d u.val = _
  rw [inverse_eq X.K _ u.ne_zero]
  rfl

noncomputable def residue (P : X.Point) : X.Omega1 →+ k.Carrier :=
  AddMonoidHom.mk' (X.res P) (X.res_add P)

lemma point_residue (L : LineBundleWithConnection X) (P : X.Point) :
    X.res P L.connForm = ((L.order P * (X.ptDeg P : Int) : Int) : k.Carrier) := by
  obtain ⟨u, η, hu, hη, h⟩ := L.local_regular P
  let a := Units.mk0 u (X.localUnit_ne_zero P u hu)
  let t := Units.mk0 (X.uniformizer P) (X.uniformizer_ne_zero P)
  let n := L.order P
  have hg : ((a * t ^ n : X.K.Carrierˣ) : X.K.Carrier) =
      X.K.mul u (fieldZPow X.K (X.uniformizer P) n) := by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, zPow_eq X.K _ (X.uniformizer_ne_zero P)]
    rfl
  have hconn : logForm X (Additive.ofMul (a * t ^ n)) + η = L.connForm := by
    rw [logForm_apply, hg]
    exact h
  have ha : residue X P (logForm X (Additive.ofMul a)) = 0 := by
    rw [logForm_apply]
    exact X.res_regular P _ (X.regular_dlog_unit P u hu)
  have ht : residue X P (logForm X (Additive.ofMul t)) = (X.ptDeg P : k.Carrier) := by
    rw [logForm_apply, ← natCast_eq]
    exact X.res_dlog_uniformizer P
  have he : residue X P η = 0 := X.res_regular P η hη
  change residue X P L.connForm = _
  rw [← hconn, map_add, he, add_zero, ofMul_mul, ofMul_zpow,
    map_add, map_zsmul, map_add, map_zsmul, ha, zero_add, ht]
  simp [zsmul_eq_mul, n]

lemma degree_cast (L : LineBundleWithConnection X) :
    fieldIntCast k (lineBundleDeg L) = k.zero := by
  have hsum (S : List X.Point) :
      fieldListSum k (S.map (X.res · L.connForm)) =
        (intListSum (S.map (fun P => L.order P * (X.ptDeg P : Int))) : k.Carrier) := by
    induction S with
    | nil => rfl
    | cons P S ih =>
      change X.res P L.connForm + fieldListSum k (S.map (X.res · L.connForm)) =
        ((L.order P * (X.ptDeg P : Int) +
          intListSum (S.map (fun Q => L.order Q * (X.ptDeg Q : Int))) : Int) : k.Carrier)
      rw [Int.cast_add, ih, point_residue X L P]
  rw [intCast_eq, lineBundleDeg, ← hsum]
  apply X.residue_theorem _ _ L.support_nodup
  intro P hP
  rw [point_residue X L P, L.order_zero_outside P hP, zero_mul, Int.cast_zero]
  rfl

lemma p1_iff (k : FieldData) (m : Int) : hasP1Connection k m ↔ fieldIntCast k m = k.zero := by
  constructor
  · rintro ⟨f, g, h⟩
    exact (h (Int.negSucc 0)).symm
  · intro h
    refine ⟨[], [], ?_⟩
    intro e
    cases e with
    | ofNat j => rfl
    | negSucc j =>
      cases j with
      | zero => exact h.symm
      | succ j => exact neg_zero

end OMA.P_mo_407134

open OMA.P_mo_407134

theorem OMA.solution : type_of% @OMA.S_mo_407134.main := by
  refine ⟨fun _ X L => degree_cast X L, ?_, ?_, p1_iff, ?_, ?_⟩
  · intro k hk X L
    exact hk _ (degree_cast X L)
  · intro k p hp X L
    exact (hp.2 _).mp (degree_cast X L)
  · intro k p hp
    have hp₂ := hp.1
    exact ⟨by omega, (p1_iff k p).mpr ((hp.2 _).mpr (dvd_refl _))⟩
  · intro p hp d hd
    by_contra hn
    have hdiv : p ^ d.natAbs ∣ d.natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (hd d.natAbs)
    have hpos : 0 < d.natAbs := by omega
    exact (not_lt_of_ge (Nat.le_of_dvd hpos hdiv)) (Nat.lt_pow_self (by omega : 1 < p))
