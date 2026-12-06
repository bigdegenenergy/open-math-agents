import OMAStatements.S_mo_386342

open OMA.S_mo_386342
open scoped OMA.S_mo_386342.Milnor TensorProduct

namespace OMA.P_mo_386342

open TrivSqZeroExt

lemma mem_fst (x : R) : x ∈ IsLocalRing.maximalIdeal R ↔ x.fst = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnit_fst,
    isUnit_iff_ne_zero, not_not]

lemma sq_fst (x : R) (h : x.fst = 0) : x ^ 2 = 0 := by
  rw [pow_two]
  apply TrivSqZeroExt.ext
  · simp [h]
  · simp [DualNumber.snd_mul, h]

lemma hasHensel : HenselianLocalRing R := by
  constructor
  intro f _ a h hu
  obtain ⟨u, he⟩ := hu
  let y : R := -(f.eval a * ↑u⁻¹)
  have hy : y.fst = 0 := by
    simp [y, (mem_fst _).mp h]
  refine ⟨a + y, ?_, ?_⟩
  · change f.eval (a + y) = 0
    rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ (sq_fst _ hy)]
    dsimp [y]
    rw [mul_neg, ← he]
    rw [mul_comm (f.eval a), ← mul_assoc, Units.mul_inv, one_mul, add_neg_cancel]
  · simpa using (mem_fst y).mpr hy

lemma fst_nonzero (u : Rˣ) : (u : R).fst ≠ 0 :=
  isUnit_iff_ne_zero.mp (isUnit_iff_isUnit_fst.mp u.isUnit)

noncomputable def logMap : Milnor.Symbols R →ₗ[ℤ] Base :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun (x : Milnor.Symbols R) => (↑(Additive.toMul x : Rˣ) : R).snd / (↑(Additive.toMul x : Rˣ) : R).fst
      map_zero' := by change (0 : Base) / 1 = 0; simp
      map_add' := by
        intro x y
        change ((↑((Additive.toMul x) * (Additive.toMul y)) : R).snd / (↑((Additive.toMul x) * (Additive.toMul y)) : R).fst) =
          (↑(Additive.toMul x : Rˣ) : R).snd / (↑(Additive.toMul x : Rˣ) : R).fst + (↑(Additive.toMul y : Rˣ) : R).snd / (↑(Additive.toMul y : Rˣ) : R).fst
        rw [Units.val_mul, DualNumber.snd_mul, TrivSqZeroExt.fst_mul]
        field_simp [fst_nonzero (Additive.toMul x), fst_nonzero (Additive.toMul y)]
        <;> ring }

noncomputable def tmap : Milnor.TensorRing R →ₐ[ℤ] R :=
  TensorAlgebra.lift ℤ (((inrHom Base Base).restrictScalars ℤ).comp logMap)

lemma tmap_i (x : Milnor.Symbols R) :
    tmap (TensorAlgebra.ι ℤ x) = inr (logMap x) := by
  rw [tmap, TensorAlgebra.lift_ι_apply]
  rfl

noncomputable def qmap : Milnor.Ring R →ₐ[ℤ] R :=
  RingCon.liftₐ (Milnor.steinbergIdeal R).ringCon tmap (by
    have h : Milnor.steinbergIdeal R ≤ TwoSidedIdeal.ker tmap.toRingHom := by
      apply TwoSidedIdeal.span_le.mpr
      rintro _ ⟨u, v, huv, rfl⟩
      apply (TwoSidedIdeal.mem_ker _).2
      change tmap (_ * _) = 0
      rw [map_mul, tmap_i, tmap_i, inr_mul_inr]
    intro x y hxy
    exact (RingCon.ker_apply _).2
      ((TwoSidedIdeal.ker_ringCon _).1 ((TwoSidedIdeal.ringCon_le_iff.mp h) hxy)))

noncomputable def detect : Milnor.K1 R →ₗ[ℤ] Base :=
  ((sndHom Base Base).restrictScalars ℤ).comp
    (qmap.toLinearMap.comp (LinearMap.range (Milnor.degreeOne R)).subtype)

lemma detect_val (x : Milnor.Symbols R) :
    detect ⟨Milnor.degreeOne R x, ⟨x, rfl⟩⟩ = logMap x := by
  change (qmap (Milnor.quotient R (TensorAlgebra.ι ℤ x))).snd = _
  change (tmap (TensorAlgebra.ι ℤ x)).snd = _
  rw [tmap_i, snd_inr]

end OMA.P_mo_386342

open OMA.P_mo_386342 TrivSqZeroExt

theorem OMA.solution : type_of% @OMA.S_mo_386342.main := by
  refine ⟨hasHensel, ?_, ?_⟩
  · apply isUnit_iff_isUnit_fst.mpr
    change IsUnit (2 : Base)
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  · intro hinj
    let u : Rˣ := ⟨⟨1, 1⟩, ⟨1, -1⟩, by
      apply TrivSqZeroExt.ext
      · change (1 : Base) * 1 = 1
        simp
      · change (1 : Base) * (-1) + 1 * 1 = 0
        simp
      , by
      apply TrivSqZeroExt.ext
      · change (1 : Base) * 1 = 1
        simp
      · change (1 : Base) * 1 + (-1) * 1 = 0
        simp⟩
    let x : Milnor.Symbols R := Additive.ofMul u
    let k : Milnor.K1 R := ⟨Milnor.degreeOne R x, ⟨x, rfl⟩⟩
    have hres : IsLocalRing.residue R (u : R) = 1 := by
      have h : (u : R) - 1 ∈ IsLocalRing.maximalIdeal R := by
        apply (mem_fst _).mpr
        change (1 : Base) - 1 = 0
        simp
      have h' := (IsLocalRing.residue_eq_zero_iff _).mpr h
      simpa only [map_sub, map_one, sub_eq_zero] using h'
    have hmap : Milnor.map R (IsLocalRing.residue R) k = 0 := by
      apply Subtype.ext
      change Milnor.toQuotient R (IsLocalRing.residue R) (TensorAlgebra.ι ℤ x) = 0
      change Milnor.quotient _ (TensorAlgebra.lift ℤ _ (TensorAlgebra.ι ℤ x)) = 0
      rw [TensorAlgebra.lift_ι_apply]
      change Milnor.quotient _ (TensorAlgebra.ι ℤ (Milnor.unitsLinear R (IsLocalRing.residue R) x)) = 0
      have hzero : Milnor.unitsLinear R (IsLocalRing.residue R) x = 0 := by
        change Additive.ofMul (Units.map (IsLocalRing.residue R).toMonoidHom u) = Additive.ofMul 1
        congr 1
        apply Units.ext
        exact hres
      rw [hzero, map_zero, map_zero]
    have ht : residueTensor (k ⊗ₜ[ℤ] (1 : Coeff)) = 0 := by
      rw [TensorProduct.map_tmul, hmap, TensorProduct.zero_tmul]
    have hk := hinj (ht.trans (map_zero residueTensor).symm)
    let c : Coeff →ₗ[ℤ] Base :=
      (algebraMap Coeff Base).toAddMonoidHom.toIntLinearMap
    let D := (LinearMap.mul' ℤ Base).comp (TensorProduct.map detect c)
    have hd := congrArg D hk
    change D (k ⊗ₜ[ℤ] (1 : Coeff)) = D 0 at hd
    rw [map_zero] at hd
    have hd' : D (k ⊗ₜ[ℤ] (1 : Coeff)) = 1 := by
      dsimp only [D, LinearMap.comp_apply]
      rw [TensorProduct.map_tmul, LinearMap.mul'_apply]
      change detect k * algebraMap Coeff Base 1 = 1
      rw [map_one, mul_one, detect_val]
      change (1 : Base) / 1 = 1
      simp
    rw [hd'] at hd
    exact one_ne_zero hd
