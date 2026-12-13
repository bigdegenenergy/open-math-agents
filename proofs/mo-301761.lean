import OMAStatements.S_mo_301761

open OMA.S_mo_301761

namespace OMA.P_mo_301761

abbrev G := Matrix.GeneralLinearGroup (Fin 2) ℤ
abbrev V := {v : Fin 2 → ℚ // v ≠ 0}

def mat (A : G) : Matrix (Fin 2) (Fin 2) ℚ :=
  A.val.map (Int.castRingHom ℚ)

lemma mat_mul (A B : G) : mat (A * B) = mat A * mat B := by
  exact Matrix.map_mul (f := Int.castRingHom ℚ)

lemma mat_one : mat 1 = 1 :=
  Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _)

lemma mat_neg_one : mat (-1) = -1 := by
  change (-(1 : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.castRingHom ℚ) = -1
  rw [Matrix.map_neg (Int.castRingHom ℚ) (map_neg _), ← mat_one]
  rfl

def actVec (A : G) (v : V) : V :=
  ⟨(mat A).mulVec v.val, by
    intro hz
    apply v.property
    calc
      v.val = (mat 1).mulVec v.val := by rw [mat_one, Matrix.one_mulVec]
      _ = (mat (A⁻¹ * A)).mulVec v.val := by rw [inv_mul_cancel]
      _ = (mat A⁻¹).mulVec ((mat A).mulVec v.val) := by
        rw [mat_mul, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hz, Matrix.mulVec_zero]⟩

def act (A : G) : P1Q → P1Q :=
  Quotient.map (actVec A) (by
    rintro u v ⟨c, hc, h⟩
    exact ⟨c, hc, by
      change (mat A).mulVec u.val = c • (mat A).mulVec v.val
      rw [h, Matrix.mulVec_smul]⟩)

lemma act_one (q : P1Q) : act 1 q = q := by
  refine Quotient.inductionOn q fun v => ?_
  change Quotient.mk ratProjSetoid (actVec 1 v) = Quotient.mk ratProjSetoid v
  congr 1
  apply Subtype.ext
  change (mat 1).mulVec v.val = v.val
  rw [mat_one, Matrix.one_mulVec]

lemma act_mul (A B : G) (q : P1Q) : act (A * B) q = act A (act B q) := by
  refine Quotient.inductionOn q fun v => ?_
  change Quotient.mk ratProjSetoid (actVec (A * B) v) =
    Quotient.mk ratProjSetoid (actVec A (actVec B v))
  congr 1
  apply Subtype.ext
  change (mat (A * B)).mulVec v.val = (mat A).mulVec ((mat B).mulVec v.val)
  rw [mat_mul, Matrix.mulVec_mulVec]

lemma act_neg_one (q : P1Q) : act (-1) q = q := by
  refine Quotient.inductionOn q fun v => ?_
  change Quotient.mk ratProjSetoid (actVec (-1) v) = Quotient.mk ratProjSetoid v
  apply Quotient.sound
  exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by
    change (mat (-1)).mulVec v.val = (-1 : ℚ) • v.val
    rw [mat_neg_one, Matrix.neg_mulVec, Matrix.one_mulVec, neg_one_smul]⟩

def perm (A : G) : Equiv.Perm P1Q where
  toFun := act A
  invFun := act A⁻¹
  left_inv q := by rw [← act_mul, inv_mul_cancel, act_one]
  right_inv q := by rw [← act_mul, mul_inv_cancel, act_one]

def projective : G →* Equiv.Perm P1Q where
  toFun := perm
  map_one' := Equiv.ext act_one
  map_mul' A B := Equiv.ext (act_mul A B)

end OMA.P_mo_301761

open OMA.P_mo_301761

theorem OMA.solution : type_of% @OMA.S_mo_301761.main := by
  refine ⟨?_, ?_, projective, Equiv.ext act_neg_one, ?_⟩
  · apply Subtype.ext
    decide +kernel
  · apply Subtype.ext
    decide +kernel
  · intro A v hv
    rfl
