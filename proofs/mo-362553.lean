import OMAStatements.S_mo_362553

open OMA.S_mo_362553

namespace OMA.P_mo_362553

abbrev IntegerGL (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℤ

theorem action_one {n : ℕ} (x : Fin n → ℝ) :
    linearAction (1 : IntegerGL n) x = x := by
  change ((1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℝ)).mulVec x = x
  rw [Matrix.map_one _ (map_zero (Int.castRingHom ℝ)) (map_one (Int.castRingHom ℝ)),
    Matrix.one_mulVec]

theorem action_mul {n : ℕ} (A B : IntegerGL n) (x : Fin n → ℝ) :
    linearAction (A * B) x = linearAction A (linearAction B x) := by
  change ((A.val * B.val).map (Int.castRingHom ℝ)).mulVec x =
    (A.val.map (Int.castRingHom ℝ)).mulVec ((B.val.map (Int.castRingHom ℝ)).mulVec x)
  rw [Matrix.map_mul, Matrix.mulVec_mulVec]

theorem action_lattice {n : ℕ} (A : IntegerGL n) {x : Fin n → ℝ}
    (hx : x ∈ intLattice n) : linearAction A x ∈ intLattice n := by
  classical
  change ∀ i, ∃ k : ℤ, x i = k at hx
  choose k hk using hx
  have h : x = (Int.castRingHom ℝ) ∘ k := funext hk
  intro i
  refine ⟨(A.val.mulVec k) i, ?_⟩
  rw [h]
  exact (RingHom.map_mulVec (Int.castRingHom ℝ) A.val k i).symm

def actionHom {n : ℕ} (A : IntegerGL n) : (Fin n → ℝ) →+ (Fin n → ℝ) where
  toFun := linearAction A
  map_zero' := Matrix.mulVec_zero _
  map_add' := Matrix.mulVec_add _

def descend {n : ℕ} (A : IntegerGL n) : Torus n →+ Torus n :=
  QuotientAddGroup.lift (intLattice n)
    ((QuotientAddGroup.mk' (intLattice n)).comp (actionHom A)) fun x hx =>
      (QuotientAddGroup.eq_zero_iff _).2 (action_lattice A hx)

theorem descend_mk {n : ℕ} (A : IntegerGL n) (x : Fin n → ℝ) :
    descend A (QuotientAddGroup.mk x) = QuotientAddGroup.mk (linearAction A x) := rfl

theorem descend_one {n : ℕ} (x : Torus n) : descend (1 : IntegerGL n) x = x := by
  induction x using QuotientAddGroup.induction_on with
  | _ x => rw [descend_mk, action_one]

theorem descend_mul {n : ℕ} (A B : IntegerGL n) (x : Torus n) :
    descend (A * B) x = descend A (descend B x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ x => simp only [descend_mk, action_mul]

def torusEquiv {n : ℕ} (A : IntegerGL n) : Torus n ≃+ Torus n where
  toFun := descend A
  invFun := descend A⁻¹
  left_inv x := by rw [← descend_mul, inv_mul_cancel, descend_one]
  right_inv x := by rw [← descend_mul, mul_inv_cancel, descend_one]
  map_add' := (descend A).map_add

theorem action_continuous {n : ℕ} (A : IntegerGL n) : Continuous (linearAction A) := by
  apply continuous_pi
  intro i
  unfold linearAction Matrix.mulVec dotProduct
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

end OMA.P_mo_362553

open OMA.P_mo_362553

theorem OMA.solution : type_of% @OMA.S_mo_362553.main := by
  intro n
  refine ⟨torusEquiv, ?_, ?_, descend_mk, ?_⟩
  · ext x
    exact descend_one x
  · intro A B
    ext x
    exact descend_mul A B x
  · intro A
    apply (QuotientAddGroup.isQuotientMap_mk (intLattice n)).continuous_iff.mpr
    exact QuotientAddGroup.continuous_mk.comp (action_continuous A)
