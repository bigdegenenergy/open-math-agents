import OMAStatements.S_mo_40589

open OMA.S_mo_40589
open scoped Matrix commutatorElement Pointwise

namespace OMA.P_mo_40589

def SL3 : Subgroup (RealGL 3) where
  carrier := {g | (g : RealMatrix 3).det = 1}
  mul_mem' {a b} ha hb := by
    change (a : RealMatrix 3).det = 1 at ha
    change (b : RealMatrix 3).det = 1 at hb
    simp only [Set.mem_setOf_eq, Units.val_mul, Matrix.det_mul, ha, hb, mul_one]
  one_mem' := by simp only [Set.mem_setOf_eq, Units.val_one, Matrix.det_one]
  inv_mem' {a} ha := by
    have h : (a : RealMatrix 3) * (↑(a⁻¹) : RealMatrix 3) = 1 := Units.mul_inv a
    have hd := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one, ha, one_mul] at hd
    exact hd

def SO3 : Subgroup (RealGL 3) where
  carrier := {g | star (g : RealMatrix 3) * (g : RealMatrix 3) = 1 ∧ (g : RealMatrix 3).det = 1}
  mul_mem' {a b} ha hb := by
    refine ⟨?_, by simp only [Set.mem_setOf_eq, Units.val_mul, Matrix.det_mul, ha.2, hb.2, mul_one]⟩
    calc star ((a * b : RealGL 3) : RealMatrix 3) * ((a * b : RealGL 3) : RealMatrix 3)
        = (star (b : RealMatrix 3) * star (a : RealMatrix 3)) * ((a : RealMatrix 3) * (b : RealMatrix 3)) := by
          simp [Units.val_mul, star_mul]
      _ = star (b : RealMatrix 3) * (star (a : RealMatrix 3) * (a : RealMatrix 3)) * (b : RealMatrix 3) := by
          simp only [Matrix.mul_assoc]
      _ = star (b : RealMatrix 3) * 1 * (b : RealMatrix 3) := by rw [ha.1]
      _ = 1 := by simp [hb.1]
  one_mem' := by simp [Set.mem_setOf_eq]
  inv_mem' {a} ha := by
    have hinv : (↑(a⁻¹) : RealMatrix 3) = star (a : RealMatrix 3) := by
      calc (↑(a⁻¹) : RealMatrix 3)
          = 1 * (↑(a⁻¹) : RealMatrix 3) := (one_mul _).symm
        _ = (star (a : RealMatrix 3) * (a : RealMatrix 3)) * (↑(a⁻¹) : RealMatrix 3) := by rw [ha.1]
        _ = star (a : RealMatrix 3) * ((a : RealMatrix 3) * (↑(a⁻¹) : RealMatrix 3)) := Matrix.mul_assoc _ _ _
        _ = star (a : RealMatrix 3) := by simp [Units.mul_inv]
    refine ⟨?_, ?_⟩
    · calc star (↑(a⁻¹) : RealMatrix 3) * (↑(a⁻¹) : RealMatrix 3)
          = (a : RealMatrix 3) * (↑(a⁻¹) : RealMatrix 3) := by rw [hinv, star_star]
        _ = 1 := Units.mul_inv a
    · have h : (a : RealMatrix 3) * (↑(a⁻¹) : RealMatrix 3) = 1 := Units.mul_inv a
      have hd := congrArg Matrix.det h
      rw [Matrix.det_mul, Matrix.det_one, ha.2, one_mul] at hd
      exact hd

lemma bot_le_SO3 : (⊥ : Subgroup (RealGL 3)) ≤ SO3 := bot_le

lemma SO3_le_SL3 : SO3 ≤ SL3 := fun _ hg => hg.2

lemma cartan_bot : IsCartanStable (⊥ : Subgroup (RealGL 3)) := by
  intro g hg
  rw [Subgroup.mem_bot] at hg
  subst hg
  simp

lemma cartan_SO3 : IsCartanStable SO3 := by
  intro g hg
  have hinv : (↑(g⁻¹) : RealMatrix 3) = star (g : RealMatrix 3) := by
    calc (↑(g⁻¹) : RealMatrix 3)
        = 1 * (↑(g⁻¹) : RealMatrix 3) := (one_mul _).symm
      _ = (star (g : RealMatrix 3) * (g : RealMatrix 3)) * (↑(g⁻¹) : RealMatrix 3) := by rw [hg.1]
      _ = star (g : RealMatrix 3) * ((g : RealMatrix 3) * (↑(g⁻¹) : RealMatrix 3)) := Matrix.mul_assoc _ _ _
      _ = star (g : RealMatrix 3) := by simp [Units.mul_inv]
  have heq : star (g⁻¹) = g := by
    apply Units.ext
    rw [Units.coe_star, hinv, star_star]
  rw [heq]
  exact hg

lemma cartan_SL3 : IsCartanStable SL3 := by
  intro g hg
  change (↑(star (g⁻¹)) : RealMatrix 3).det = 1
  rw [Units.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.det_transpose]
  exact SL3.inv_mem hg

lemma SO3_compact : HasCompactCentralizer (⊥ : Subgroup (RealGL 3)) SO3 := by
  unfold HasCompactCentralizer
  have hcarrier : (↑(Subgroup.centralizer ((⊥ : Subgroup (RealGL 3)) : Set (RealGL 3)) ⊓ SO3) :
      Set (RealGL 3)) = ((Matrix.specialOrthogonalGroup (Fin 3) ℝ).units : Set (RealGL 3)) := by
    ext g
    simp only [SetLike.mem_coe, Subgroup.mem_inf, Subgroup.mem_centralizer_iff, Subgroup.mem_bot,
      forall_eq, mul_one, one_mul, true_and, Submonoid.mem_units_iff,
      Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨fun hg => ?_, fun hg => ?_⟩
    · have hinv : (↑(g⁻¹) : RealMatrix 3) = (g : RealMatrix 3)ᵀ := by
        have hst : star (g : RealMatrix 3) = (g : RealMatrix 3)ᵀ := by
          rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        calc (↑(g⁻¹) : RealMatrix 3)
            = (star (g : RealMatrix 3) * (g : RealMatrix 3)) * (↑(g⁻¹) : RealMatrix 3) := by
              rw [hg.1, one_mul]
          _ = star (g : RealMatrix 3) := by simp [Matrix.mul_assoc, Units.mul_inv]
          _ = (g : RealMatrix 3)ᵀ := hst
      have h1 : (g : RealMatrix 3) * (g : RealMatrix 3)ᵀ = 1 := by
        rw [← hinv, Units.mul_inv]
      refine ⟨⟨h1, hg.2⟩, ⟨?_, ?_⟩⟩
      · rw [hinv]
        calc (g : RealMatrix 3)ᵀ * ((g : RealMatrix 3)ᵀ)ᵀ
            = (g : RealMatrix 3)ᵀ * (g : RealMatrix 3) := by rw [Matrix.transpose_transpose]
          _ = star (g : RealMatrix 3) * (g : RealMatrix 3) := by
              rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
          _ = 1 := hg.1
      · rw [hinv, Matrix.det_transpose]
        exact hg.2
    · have hinv : (↑(g⁻¹) : RealMatrix 3) = (g : RealMatrix 3)ᵀ := by
        calc (↑(g⁻¹) : RealMatrix 3)
            = (↑(g⁻¹) : RealMatrix 3) * ((g : RealMatrix 3) * (g : RealMatrix 3)ᵀ) := by
              rw [hg.1.1, mul_one]
          _ = ((↑(g⁻¹) : RealMatrix 3) * (g : RealMatrix 3)) * (g : RealMatrix 3)ᵀ := by
              rw [Matrix.mul_assoc]
          _ = (g : RealMatrix 3)ᵀ := by simp
      refine ⟨?_, hg.1.2⟩
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, ← hinv]
      exact Units.inv_mul g
  rw [hcarrier]
  refine Submonoid.units_isCompact ?_
  let box : Set (RealMatrix 3) := Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (RealMatrix 3)) ⊆ box := by
    intro A hA i _ j _
    rw [SetLike.mem_coe, Matrix.mem_specialOrthogonalGroup_iff,
      Matrix.mem_orthogonalGroup_iff] at hA
    have hdiag : (A * Aᵀ) i i = 1 := by rw [hA.1]; simp
    rw [Matrix.mul_apply] at hdiag
    have hsum : ∑ k : Fin 3, (A i k) ^ 2 = 1 := by
      simpa [Matrix.transpose_apply, sq] using hdiag
    have hle : (A i j) ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)
    exact ⟨by nlinarith, by nlinarith⟩
  have hclosed : IsClosed (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (RealMatrix 3)) := by
    have hset : (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (RealMatrix 3)) =
        {A | A * Aᵀ = 1} ∩ {A | A.det = 1} := by
      ext A
      simp [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    rw [hset]
    refine (isClosed_singleton.preimage ?_).inter (isClosed_singleton.preimage ?_)
    · fun_prop
    · fun_prop
  exact hbox.of_isClosed_subset hclosed hsub

lemma SL3_not_compact : ¬ HasCompactCentralizer (⊥ : Subgroup (RealGL 3)) SL3 := by
  intro hc
  unfold HasCompactCentralizer at hc
  have heq : (↑(Subgroup.centralizer ((⊥ : Subgroup (RealGL 3)) : Set (RealGL 3)) ⊓ SL3) :
      Set (RealGL 3)) = (SL3 : Set (RealGL 3)) := by
    ext g
    simp [Subgroup.mem_centralizer_iff]
  rw [heq] at hc
  let f : RealGL 3 → ℝ := fun g => (g : RealMatrix 3) 0 1
  have hf : Continuous f := by fun_prop
  have himg : IsCompact (f '' (SL3 : Set (RealGL 3))) := hc.image hf
  have hbdd : BddAbove (f '' (SL3 : Set (RealGL 3))) := himg.bddAbove
  have huniv : f '' (SL3 : Set (RealGL 3)) = Set.univ := by
    ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    let T : Matrix.SpecialLinearGroup (Fin 3) ℝ :=
      Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 3) ≠ 1) x
    refine ⟨Matrix.SpecialLinearGroup.toGL T, ?_, ?_⟩
    · change (Matrix.SpecialLinearGroup.toGL T : RealMatrix 3).det = 1
      simpa using T.2
    · change (T : RealMatrix 3) 0 1 = x
      simp [T, Matrix.SpecialLinearGroup.transvection_coe, Matrix.single_apply]
  rw [huniv] at hbdd
  exact not_bddAbove_univ hbdd

noncomputable def mkSO3 (M : RealMatrix 3) (h1 : star M * M = 1) (h2 : M.det = 1) : SO3 :=
  ⟨⟨M, star M, by
    have hinv : M⁻¹ = star M := Matrix.inv_eq_left_inv h1
    have hdet_u : IsUnit M.det := by rw [h2]; exact isUnit_one
    rw [← hinv]
    exact Matrix.mul_nonsing_inv M hdet_u, h1⟩, ⟨h1, h2⟩⟩

lemma centralizer_SO3_SL3 : HasCompactCentralizer SO3 SL3 := by
  unfold HasCompactCentralizer
  have hd1 : (!![(1 : ℝ), 0, 0; 0, -1, 0; 0, 0, -1] : RealMatrix 3) ∈
      {M | star M * M = 1 ∧ M.det = 1} := by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply]
    · simp [Matrix.det_fin_three]
  have hd2 : (!![(-1 : ℝ), 0, 0; 0, 1, 0; 0, 0, -1] : RealMatrix 3) ∈
      {M | star M * M = 1 ∧ M.det = 1} := by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply]
    · simp [Matrix.det_fin_three]
  have hp : (!![(0 : ℝ), 0, 1; 1, 0, 0; 0, 1, 0] : RealMatrix 3) ∈
      {M | star M * M = 1 ∧ M.det = 1} := by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply]
    · simp [Matrix.det_fin_three]
  let g1 : SO3 := mkSO3 _ hd1.1 hd1.2
  let g2 : SO3 := mkSO3 _ hd2.1 hd2.2
  let gp : SO3 := mkSO3 _ hp.1 hp.2
  have hbot : Subgroup.centralizer (SO3 : Set (RealGL 3)) ⊓ SL3 = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_inf, Subgroup.mem_centralizer_iff] at hg
    have hc1 : (g1.1 : RealMatrix 3) * (g : RealMatrix 3) = (g : RealMatrix 3) * (g1.1 : RealMatrix 3) :=
      congrArg Units.val (hg.1 g1.1 g1.2)
    have hc2 : (g2.1 : RealMatrix 3) * (g : RealMatrix 3) = (g : RealMatrix 3) * (g2.1 : RealMatrix 3) :=
      congrArg Units.val (hg.1 g2.1 g2.2)
    have hcp : (gp.1 : RealMatrix 3) * (g : RealMatrix 3) = (g : RealMatrix 3) * (gp.1 : RealMatrix 3) :=
      congrArg Units.val (hg.1 gp.1 gp.2)
    set M := (g : RealMatrix 3)
    have h01 : M 0 1 = 0 := by
      have h := congrFun (congrFun hc1 0) 1
      simp [g1, mkSO3, Matrix.mul_apply, Fin.sum_univ_three] at h
      linarith
    have h02 : M 0 2 = 0 := by
      have h := congrFun (congrFun hc1 0) 2
      simp [g1, mkSO3, Matrix.mul_apply, Fin.sum_univ_three] at h
      linarith
    have h10 : M 1 0 = 0 := by
      have h := congrFun (congrFun hc1 1) 0
      simp [g1, mkSO3, Matrix.mul_apply, Fin.sum_univ_three] at h
      linarith
    have h20 : M 2 0 = 0 := by
      have h := congrFun (congrFun hc1 2) 0
      simp [g1, mkSO3, Matrix.mul_apply, Fin.sum_univ_three] at h
      linarith
    have h12 : M 1 2 = 0 := by
      have h := congrFun (congrFun hc2 1) 2
      simp [g2, mkSO3, Matrix.mul_apply, Fin.sum_univ_three] at h
      linarith
    have h21 : M 2 1 = 0 := by
      have h := congrFun (congrFun hc2 2) 1
      simp [g2, mkSO3, Matrix.mul_apply, Fin.sum_univ_three] at h
      linarith
    have h11 : M 1 1 = M 0 0 := by
      have h := congrFun (congrFun hcp 1) 0
      simp [gp, mkSO3, Matrix.mul_apply, Fin.sum_univ_three] at h
      linarith
    have h22 : M 2 2 = M 1 1 := by
      have h := congrFun (congrFun hcp 2) 1
      simp [gp, mkSO3, Matrix.mul_apply, Fin.sum_univ_three] at h
      linarith
    have hdet : M.det = 1 := hg.2
    rw [Matrix.det_fin_three, h01, h02, h10, h20, h12, h21, h22, h11] at hdet
    have hc00 : M 0 0 = 1 := by nlinarith [sq_nonneg (M 0 0 + 1 / 2)]
    rw [Subgroup.mem_bot]
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, h01, h02, h10, h20, h12, h21, h11, h22, hc00]
  rw [hbot]
  simp [isCompact_singleton]

lemma isRealAlgebraic_SL3 : IsRealAlgebraicSubgroup SL3 := by
  let poly : MvPolynomial ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) ℝ :=
    Matrix.det (Matrix.of fun i j : Fin 3 => MvPolynomial.X (Sum.inl (i, j))) - 1
  refine ⟨{poly}, fun g => ?_⟩
  simp only [Set.mem_singleton_iff, forall_eq, poly, map_sub, map_one, sub_eq_zero]
  let φ := MvPolynomial.eval
    (Sum.elim (fun ij : Fin 3 × Fin 3 => (g : RealMatrix 3) ij.1 ij.2)
      (fun ij : Fin 3 × Fin 3 => (↑(g⁻¹) : RealMatrix 3) ij.1 ij.2))
  have heq : (Matrix.of fun i j : Fin 3 =>
      MvPolynomial.X (Sum.inl (i, j))).map φ = (g : RealMatrix 3) := by
    ext i j
    simp [φ]
  change g ∈ SL3 ↔ φ (Matrix.det (Matrix.of fun i j : Fin 3 => MvPolynomial.X (Sum.inl (i, j)))) = 1
  rw [RingHom.map_det, RingHom.mapMatrix_apply, heq]
  rfl

lemma diag2n_decompose_three {i j : Fin 3} (hij : i ≠ j) (a : ℝ) (ha : a ≠ 0) :
    Matrix.SpecialLinearGroup.diag2n hij a ha =
      Matrix.SpecialLinearGroup.transvection hij a *
      Matrix.SpecialLinearGroup.transvection hij.symm (-a⁻¹) *
      Matrix.SpecialLinearGroup.transvection hij a *
      Matrix.SpecialLinearGroup.transvection hij (-1) *
      Matrix.SpecialLinearGroup.transvection hij.symm 1 *
      Matrix.SpecialLinearGroup.transvection hij (-1) := by
  have htriple : ∀ (c : ℝ) (hc : c ≠ 0),
      ((1 : RealMatrix 3) + Matrix.single i j c) * (1 + Matrix.single j i (-c⁻¹)) *
          (1 + Matrix.single i j c) =
        1 + Matrix.single i i (-1) + Matrix.single j j (-1) +
          Matrix.single i j c + Matrix.single j i (-c⁻¹) := by
    intro c hc
    have h12 : ((1 : RealMatrix 3) + Matrix.single i j c) * (1 + Matrix.single j i (-c⁻¹)) =
        1 + Matrix.single j i (-c⁻¹) + Matrix.single i j c + Matrix.single i i (-1) := by
      simp only [mul_add, add_mul, mul_one, one_mul, Matrix.single_mul_single_same,
        mul_neg, mul_inv_cancel₀ hc]
      abel
    rw [h12]
    simp only [mul_add, add_mul, mul_one, one_mul,
      Matrix.single_mul_single_of_ne _ _ _ _ hij,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      Matrix.single_mul_single_same, neg_mul, inv_mul_cancel₀ hc]
    ext p q
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> simp_all <;> ring
  have hA := htriple a ha
  have hB : ((1 : RealMatrix 3) + Matrix.single i j (-1)) * (1 + Matrix.single j i 1) *
      (1 + Matrix.single i j (-1)) =
      1 + Matrix.single i i (-1) + Matrix.single j j (-1) +
        Matrix.single i j (-1) + Matrix.single j i 1 := by
    simpa using htriple (-1) (by norm_num)
  apply Subtype.ext
  have hprod : ((Matrix.SpecialLinearGroup.transvection hij a *
      Matrix.SpecialLinearGroup.transvection hij.symm (-a⁻¹) *
      Matrix.SpecialLinearGroup.transvection hij a *
      Matrix.SpecialLinearGroup.transvection hij (-1) *
      Matrix.SpecialLinearGroup.transvection hij.symm 1 *
      Matrix.SpecialLinearGroup.transvection hij (-1) :
      Matrix.SpecialLinearGroup (Fin 3) ℝ) : RealMatrix 3) =
      1 + Matrix.single i i (a - 1) + Matrix.single j j (a⁻¹ - 1) := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe]
    have hassoc : ∀ X1 X2 X3 X4 X5 X6 : RealMatrix 3,
        X1 * X2 * X3 * X4 * X5 * X6 = (X1 * X2 * X3) * (X4 * X5 * X6) := by
      intros
      simp only [Matrix.mul_assoc]
    rw [hassoc, hA, hB]
    simp only [mul_add, add_mul, mul_one, one_mul,
      Matrix.single_mul_single_of_ne _ _ _ _ hij,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      Matrix.single_mul_single_same]
    ext p q
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    clear hA hB htriple hassoc
    split_ifs <;> simp_all <;> ring
  rw [hprod, Matrix.SpecialLinearGroup.diag2n_coe]
  ext r s
  fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
    fin_cases r <;> fin_cases s <;>
    simp [Matrix.add_apply]

lemma SL3_isConnected : IsConnected (SL3 : Set (RealGL 3)) := by
  have hpath : IsPathConnected (SL3 : Set (RealGL 3)) := by
    refine ⟨1, SL3.one_mem, fun g hg => ?_⟩
    let P : Matrix.SpecialLinearGroup (Fin 3) ℝ → Prop :=
      fun M => JoinedIn (SL3 : Set (RealGL 3)) 1 (Matrix.SpecialLinearGroup.toGL M)
    have ht : ∀ {u v : Fin 3} (huv : u ≠ v) (b : ℝ),
        P (Matrix.SpecialLinearGroup.transvection huv b) := by
      intro u v huv b
      refine JoinedIn.ofLine
        (f := fun t => Matrix.SpecialLinearGroup.toGL
          (Matrix.SpecialLinearGroup.transvection huv (t * b)))
        ?_ ?_ ?_ ?_
      · refine (Matrix.SpecialLinearGroup.continuous_toGL.comp ?_).continuousOn
        refine Continuous.subtype_mk ?_ _
        change Continuous fun t : ℝ => (1 : RealMatrix 3) + Matrix.single u v (t * b)
        refine continuous_matrix fun p q => ?_
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
        split_ifs <;> fun_prop
      · simp
      · simp
      · rintro _ ⟨t, _, rfl⟩
        exact (Matrix.SpecialLinearGroup.transvection huv (t * b)).2
    have hmul : ∀ A B, P A → P B → P (A * B) := by
      intro A B hA hB
      dsimp only [P]
      rw [map_mul]
      have hmul' := hA.mul hB
      have hsub : (SL3 : Set (RealGL 3)) * (SL3 : Set (RealGL 3)) ⊆ (SL3 : Set (RealGL 3)) := by
        rintro _ ⟨x, hx, y, hy, rfl⟩
        exact SL3.mul_mem hx hy
      simpa using hmul'.mono hsub
    have hM : P ⟨g.val, hg⟩ := by
      refine Matrix.SpecialLinearGroup.diagonal_transvection_induction' P ⟨g.val, hg⟩ ?_ ?_ hmul
      · intro i j hij c hc
        rw [diag2n_decompose_three hij c hc]
        exact hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (ht hij c)
          (ht hij.symm (-c⁻¹))) (ht hij c)) (ht hij (-1))) (ht hij.symm 1)) (ht hij (-1))
      · intro i j hij a
        exact ht hij a
    have hto : Matrix.SpecialLinearGroup.toGL (⟨g.val, hg⟩ : Matrix.SpecialLinearGroup (Fin 3) ℝ) = g :=
      Units.ext rfl
    rw [← hto]
    exact hM
  exact hpath.isConnected

lemma isConnectedRealAlgebraic_SL3 : IsConnectedRealAlgebraicGroup SL3 :=
  ⟨SL3, isRealAlgebraic_SL3, (SL3_isConnected.isPreconnected.connectedComponentIn SL3.one_mem).symm⟩

def rot12 (z : Circle) : RealGL 3 where
  val := !![1, 0, 0; 0, (z : ℂ).re, -(z : ℂ).im; 0, (z : ℂ).im, (z : ℂ).re]
  inv := !![1, 0, 0; 0, (z : ℂ).re, (z : ℂ).im; 0, -(z : ℂ).im, (z : ℂ).re]
  val_inv := by
    have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using z.normSq_coe
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
  inv_val := by
    have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using z.normSq_coe
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith

def rot01 (z : Circle) : RealGL 3 where
  val := !![(z : ℂ).re, -(z : ℂ).im, 0; (z : ℂ).im, (z : ℂ).re, 0; 0, 0, 1]
  inv := !![(z : ℂ).re, (z : ℂ).im, 0; -(z : ℂ).im, (z : ℂ).re, 0; 0, 0, 1]
  val_inv := by
    have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using z.normSq_coe
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
  inv_val := by
    have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using z.normSq_coe
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith

@[simp] lemma rot12_one : rot12 1 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot12]

@[simp] lemma rot01_one : rot01 1 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot01]

lemma rot12_mem_SO3 (z : Circle) : rot12 z ∈ SO3 := by
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using z.normSq_coe
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot12, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] <;> nlinarith
  · simp [rot12, Matrix.det_fin_three]; nlinarith

lemma rot01_mem_SO3 (z : Circle) : rot01 z ∈ SO3 := by
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using z.normSq_coe
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot01, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] <;> nlinarith
  · simp [rot01, Matrix.det_fin_three]; nlinarith

lemma continuous_rot12 : Continuous rot12 := by
  rw [Units.continuous_iff]
  refine ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [rot12] <;> fun_prop
  · fin_cases i <;> fin_cases j <;> simp [rot12] <;> fun_prop

lemma continuous_rot01 : Continuous rot01 := by
  rw [Units.continuous_iff]
  refine ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [rot01] <;> fun_prop
  · fin_cases i <;> fin_cases j <;> simp [rot01] <;> fun_prop

noncomputable def mkCircle (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : Circle :=
  ⟨⟨c, s⟩, mem_sphere_zero_iff_norm.2 (by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Real.sqrt_eq_one]
    nlinarith)⟩

lemma mkCircle_re (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : ((mkCircle c s h : Circle) : ℂ).re = c := rfl
lemma mkCircle_im (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : ((mkCircle c s h : Circle) : ℂ).im = s := rfl

lemma exists_rot_mulVec_eq_e0 (u : Fin 3 → ℝ) (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    ∃ z1 z2 : Circle, ((rot01 z2 * rot12 z1 : RealGL 3) : RealMatrix 3) *ᵥ u = ![1, 0, 0] := by
  set r := Real.sqrt (u 1 ^ 2 + u 2 ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = u 1 ^ 2 + u 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hu0r : u 0 ^ 2 + r ^ 2 = 1 := by linarith
  have hz1 : ∃ z1 : Circle,
      (z1 : ℂ).re * u 1 - (z1 : ℂ).im * u 2 = r ∧
      (z1 : ℂ).im * u 1 + (z1 : ℂ).re * u 2 = 0 := by
    by_cases hr0 : r = 0
    · have hu1 : u 1 = 0 := by nlinarith
      have hu2 : u 2 = 0 := by nlinarith
      refine ⟨1, ?_, ?_⟩ <;> simp [hr0, hu1, hu2]
    · have hcs1 : (u 1 / r) ^ 2 + (-u 2 / r) ^ 2 = 1 := by
        field_simp
        nlinarith
      refine ⟨mkCircle (u 1 / r) (-u 2 / r) hcs1, ?_, ?_⟩
      · rw [mkCircle_re, mkCircle_im]
        field_simp
        nlinarith
      · rw [mkCircle_re, mkCircle_im]
        field_simp
        ring
  obtain ⟨z1, hz1_a, hz1_b⟩ := hz1
  let z2 := mkCircle (u 0) (-r) (by linarith)
  refine ⟨z1, z2, ?_⟩
  rw [Units.val_mul, ← Matrix.mulVec_mulVec]
  have hv1 : (rot12 z1 : RealMatrix 3) *ᵥ u = ![u 0, r, 0] := by
    ext i
    fin_cases i <;> simp [rot12, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      linarith [hz1_a, hz1_b]
  rw [hv1]
  ext i
  fin_cases i <;>
    simp [rot01, z2, mkCircle_re, mkCircle_im, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · linarith
  · ring

lemma SO3_eq_rot12_of_mulVec_e0 {g : RealGL 3} (hg : g ∈ SO3)
    (he0 : (g : RealMatrix 3) *ᵥ ![1, 0, 0] = ![1, 0, 0]) :
    ∃ z : Circle, g = rot12 z := by
  set M := (g : RealMatrix 3)
  have hcol0 : M 0 0 = 1 := by
    simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun he0 0
  have hcol1 : M 1 0 = 0 := by
    simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun he0 1
  have hcol2 : M 2 0 = 0 := by
    simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun he0 2
  have hMMt : M * star M = 1 := by
    have hinv : (↑(g⁻¹) : RealMatrix 3) = star M := by
      calc (↑(g⁻¹) : RealMatrix 3)
          = (star M * M) * (↑(g⁻¹) : RealMatrix 3) := by rw [hg.1, one_mul]
        _ = star M * (M * (↑(g⁻¹) : RealMatrix 3)) := Matrix.mul_assoc _ _ _
        _ = star M := by simp [M]
    rw [← hinv]
    exact Units.mul_inv g
  have hrow0 : M 0 0 ^ 2 + M 0 1 ^ 2 + M 0 2 ^ 2 = 1 := by
    have h := congrFun (congrFun hMMt 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, sq] using h
  have h01 : M 0 1 = 0 := by nlinarith
  have h02 : M 0 2 = 0 := by nlinarith
  have hc11 : M 1 1 ^ 2 + M 2 1 ^ 2 = 1 := by
    have h := congrFun (congrFun hg.1 1) 1
    simpa [M, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, h01, sq] using h
  have hc22 : M 1 2 ^ 2 + M 2 2 ^ 2 = 1 := by
    have h := congrFun (congrFun hg.1 2) 2
    simpa [M, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, h02, sq] using h
  have hdet : M 1 1 * M 2 2 - M 1 2 * M 2 1 = 1 := by
    have hd : M.det = 1 := hg.2
    rw [Matrix.det_fin_three, hcol0, hcol1, hcol2, h01, h02] at hd
    linarith
  have hsq : (M 1 1 - M 2 2) ^ 2 + (M 1 2 + M 2 1) ^ 2 = 0 := by nlinarith
  have h22 : M 2 2 = M 1 1 := by nlinarith
  have h12 : M 1 2 = -M 2 1 := by nlinarith
  refine ⟨mkCircle (M 1 1) (M 2 1) hc11, Units.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, rot12, mkCircle_re, mkCircle_im, hcol0, hcol1, hcol2, h01, h02, h22, h12]

lemma joinedIn_SO3_rot12 (z : Circle) : JoinedIn (SO3 : Set (RealGL 3)) 1 (rot12 z) := by
  have hj := (joinedIn_univ.mpr (PathConnectedSpace.joined (1 : Circle) z)).map continuous_rot12
  rw [rot12_one] at hj
  refine hj.mono ?_
  rintro _ ⟨w, _, rfl⟩
  exact rot12_mem_SO3 w

lemma joinedIn_SO3_rot01 (z : Circle) : JoinedIn (SO3 : Set (RealGL 3)) 1 (rot01 z) := by
  have hj := (joinedIn_univ.mpr (PathConnectedSpace.joined (1 : Circle) z)).map continuous_rot01
  rw [rot01_one] at hj
  refine hj.mono ?_
  rintro _ ⟨w, _, rfl⟩
  exact rot01_mem_SO3 w

lemma SO3_isConnected : IsConnected (SO3 : Set (RealGL 3)) := by
  have hpath : IsPathConnected (SO3 : Set (RealGL 3)) := by
    refine ⟨1, SO3.one_mem, fun g hg => ?_⟩
    have hu : ((g : RealMatrix 3) 0 0) ^ 2 + ((g : RealMatrix 3) 1 0) ^ 2 +
        ((g : RealMatrix 3) 2 0) ^ 2 = 1 := by
      have h := congrFun (congrFun hg.1 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, sq] using h
    let u : Fin 3 → ℝ := fun i => (g : RealMatrix 3) i 0
    have hmul_e0 : (g : RealMatrix 3) *ᵥ ![1, 0, 0] = u := by
      ext i
      fin_cases i <;> simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    obtain ⟨z1, z2, hqu⟩ := exists_rot_mulVec_eq_e0 u hu
    let q := rot01 z2 * rot12 z1
    have hq : q ∈ SO3 := SO3.mul_mem (rot01_mem_SO3 z2) (rot12_mem_SO3 z1)
    have hqg : q * g ∈ SO3 := SO3.mul_mem hq hg
    have hqg_e0 : ((q * g : RealGL 3) : RealMatrix 3) *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
      rw [Units.val_mul, ← Matrix.mulVec_mulVec, hmul_e0]
      exact hqu
    obtain ⟨z3, hz3⟩ := SO3_eq_rot12_of_mulVec_e0 hqg hqg_e0
    have hg_eq : g = (rot12 z1)⁻¹ * (rot01 z2)⁻¹ * rot12 z3 := by
      have h1 : q * g = rot12 z3 := hz3
      calc g = q⁻¹ * (q * g) := by simp
        _ = (rot01 z2 * rot12 z1)⁻¹ * rot12 z3 := by rw [h1]
        _ = (rot12 z1)⁻¹ * (rot01 z2)⁻¹ * rot12 z3 := by rw [mul_inv_rev]
    have hmul_S : ∀ {a b : RealGL 3},
        JoinedIn (SO3 : Set (RealGL 3)) 1 a →
        JoinedIn (SO3 : Set (RealGL 3)) 1 b →
        JoinedIn (SO3 : Set (RealGL 3)) 1 (a * b) := by
      intro a b ha hb
      have hsub : (SO3 : Set (RealGL 3)) * (SO3 : Set (RealGL 3)) ⊆ (SO3 : Set (RealGL 3)) := by
        rintro _ ⟨x, hx, y, hy, rfl⟩
        exact SO3.mul_mem hx hy
      simpa using (ha.mul hb).mono hsub
    have hinv_S : ∀ {a : RealGL 3},
        JoinedIn (SO3 : Set (RealGL 3)) 1 a →
        JoinedIn (SO3 : Set (RealGL 3)) 1 a⁻¹ := by
      intro a ha
      have hsub : (SO3 : Set (RealGL 3))⁻¹ ⊆ (SO3 : Set (RealGL 3)) := by
        intro x hx
        exact SO3.inv_mem hx
      simpa using ha.inv.mono hsub
    rw [hg_eq]
    exact hmul_S (hmul_S (hinv_S (joinedIn_SO3_rot12 z1)) (hinv_S (joinedIn_SO3_rot01 z2)))
      (joinedIn_SO3_rot12 z3)
  exact hpath.isConnected

lemma exists_abelian_normal_of_solvable_ne_bot {G : Type*} [Group G]
    (N : Subgroup G) (hN : N.Normal) (hSolv : Group.IsSolvable N) (hne : N ≠ ⊥) :
    ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  obtain ⟨m, hm⟩ := hSolv.solvable
  have h0 : derivedSeries N 0 ≠ ⊥ := by
    rw [derivedSeries_zero]
    intro htop
    apply hne
    rw [eq_bot_iff]
    intro x hx
    have : (⟨x, hx⟩ : N) ∈ (⊤ : Subgroup N) := trivial
    rw [htop, Subgroup.mem_bot] at this
    exact congrArg Subtype.val this
  have hex : ∃ k, derivedSeries N k ≠ ⊥ ∧ derivedSeries N (k + 1) = ⊥ := by
    induction m with
    | zero => exact absurd hm h0
    | succ m ih =>
      by_cases hmk : derivedSeries N m = ⊥
      · exact ih hmk
      · exact ⟨m, hmk, hm⟩
  obtain ⟨k, hk, hk1⟩ := hex
  refine ⟨(derivedSeries N k).map N.subtype, inferInstance, ?_, ?_⟩
  · intro hbot
    apply hk
    rw [eq_bot_iff]
    intro x hx
    have hx' : (x : G) ∈ (derivedSeries N k).map N.subtype := ⟨x, hx, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hx'
    exact Subtype.ext hx'
  · intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    have hcomm : ⁅x, y⁆ ∈ derivedSeries N (k + 1) := by
      rw [derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator hx hy
    rw [hk1, Subgroup.mem_bot, commutatorElement_def] at hcomm
    have hxy : x * y = y * x := by
      calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
        _ = 1 * (y * x) := by rw [hcomm]
        _ = y * x := one_mul _
    exact congrArg Subtype.val hxy

lemma semisimple_bot : IsConnectedSemisimple (⊥ : Subgroup (RealGL 3)) := by
  refine ⟨isClosed_singleton, isConnected_singleton, fun N _ _ _ _ => ?_⟩
  rw [eq_bot_iff]
  intro x _
  have hx : (x : RealGL 3) = 1 := Subgroup.mem_bot.mp x.2
  exact Subtype.ext hx

lemma semisimple_SO3 : IsConnectedSemisimple SO3 := by
  refine ⟨?_, SO3_isConnected, fun N hN _ _ hSolv => ?_⟩
  · have hset : (SO3 : Set (RealGL 3)) =
        {g : RealGL 3 | star (g : RealMatrix 3) * (g : RealMatrix 3) = 1} ∩
          {g : RealGL 3 | (g : RealMatrix 3).det = 1} := rfl
    rw [hset]
    refine (isClosed_singleton.preimage ?_).inter (isClosed_singleton.preimage ?_)
    · fun_prop
    · fun_prop
  · by_contra hne
    obtain ⟨A, hA_norm, hA_ne, hA_comm⟩ :=
      exists_abelian_normal_of_solvable_ne_bot N hN hSolv hne
    have hex : ∃ g ∈ A, g ≠ 1 := by
      by_contra h
      push Not at h
      apply hA_ne
      rw [eq_bot_iff]
      exact h
    obtain ⟨g, hgA, hg1⟩ := hex
    let M : RealMatrix 3 := (g.1 : RealMatrix 3)
    have hdet0 : (M - 1).det = 0 := by
      have hmul : star M * (M - 1) = star (-(M - 1)) := by
        calc star M * (M - 1) = star M * M - star M * 1 := mul_sub (star M) M 1
          _ = 1 - star M := by rw [g.2.1, mul_one]
          _ = star (1 - M) := by simp
          _ = star (-(M - 1)) := by rw [neg_sub]
      have hd := congrArg Matrix.det hmul
      rw [Matrix.det_mul] at hd
      simp_rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.det_transpose] at hd
      rw [g.2.2, one_mul, Matrix.det_neg, Fintype.card_fin] at hd
      linarith
    obtain ⟨v, hv0, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hMv : M *ᵥ v = v := by
      have h : (M - 1) *ᵥ v = 0 := hv_eq
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
      exact h
    have hv_sq_pos : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      have hne0 : ∃ i : Fin 3, v i ≠ 0 := Function.ne_iff.mp hv0
      obtain ⟨i, hi⟩ := hne0
      fin_cases i <;> positivity
    set r := Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hv_sq_pos
    have hr_sq : r ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := Real.sq_sqrt (le_of_lt hv_sq_pos)
    let u : Fin 3 → ℝ := r⁻¹ • v
    have hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
      simp only [u, Pi.smul_apply, smul_eq_mul]
      have hr0 : r ≠ 0 := ne_of_gt hr_pos
      field_simp
      linarith
    have hMu : M *ᵥ u = u := by
      simp only [u, Matrix.mulVec_smul, hMv]
    obtain ⟨z1, z2, hqu⟩ := exists_rot_mulVec_eq_e0 u hu
    let q : SO3 := ⟨rot01 z2 * rot12 z1, SO3.mul_mem (rot01_mem_SO3 z2) (rot12_mem_SO3 z1)⟩
    let a : SO3 := q * g * q⁻¹
    have haA : a ∈ A := hA_norm.conj_mem g hgA q
    have ha1 : a ≠ 1 := by
      intro h
      apply hg1
      dsimp only [a] at h
      calc g = q⁻¹ * (q * g * q⁻¹) * q := by group
        _ = q⁻¹ * 1 * q := by rw [h]
        _ = 1 := by group
    have ha_e0 : (a.1 : RealMatrix 3) *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
      have hq_eq : (q.1 : RealMatrix 3) *ᵥ u = ![1, 0, 0] := hqu
      have hqinv : (q⁻¹.1 : RealMatrix 3) *ᵥ ![1, 0, 0] = u := by
        have hqq : (q⁻¹.1 : RealMatrix 3) * (q.1 : RealMatrix 3) = 1 := by
          change ((q⁻¹ * q : SO3).1 : RealMatrix 3) = 1
          simp
        calc (q⁻¹.1 : RealMatrix 3) *ᵥ ![1, 0, 0]
            = (q⁻¹.1 : RealMatrix 3) *ᵥ ((q.1 : RealMatrix 3) *ᵥ u) := by rw [← hq_eq]
          _ = ((q⁻¹.1 : RealMatrix 3) * (q.1 : RealMatrix 3)) *ᵥ u := Matrix.mulVec_mulVec _ _ _
          _ = u := by rw [hqq, Matrix.one_mulVec]
      change ((q.1 * g.1 * q⁻¹.1 : RealGL 3) : RealMatrix 3) *ᵥ ![1, 0, 0] = ![1, 0, 0]
      rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hqinv, hMu, hq_eq]
    obtain ⟨z, hz⟩ := SO3_eq_rot12_of_mulVec_e0 a.2 ha_e0
    have hz1 : z ≠ 1 := by
      intro h
      apply ha1
      apply Subtype.ext
      rw [hz, h, rot12_one]
      rfl
    have hre_ne : (z : ℂ).re ≠ 1 := by
      intro hre
      apply hz1
      have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        simpa [Complex.normSq_apply, sq] using z.normSq_coe
      have him : (z : ℂ).im = 0 := by nlinarith
      exact Circle.ext (Complex.ext hre him)
    let q1 : SO3 := ⟨rot01 (mkCircle 0 1 (by norm_num)), rot01_mem_SO3 _⟩
    let b1 : SO3 := q1 * a * q1⁻¹
    have hb1A : b1 ∈ A := hA_norm.conj_mem a haA q1
    have hcomm1 : (a.1 : RealMatrix 3) * (b1.1 : RealMatrix 3) =
        (b1.1 : RealMatrix 3) * (a.1 : RealMatrix 3) := by
      have h := congrArg (fun x : SO3 => (x.1 : RealMatrix 3)) (hA_comm a haA b1 hb1A)
      simpa using h
    have hq1_inv : (↑(q1.1⁻¹) : RealMatrix 3) = !![(0 : ℝ), 1, 0; -1, 0, 0; 0, 0, 1] := by
      change (rot01 (mkCircle 0 1 (by norm_num))).inv = _
      simp [rot01, mkCircle_re, mkCircle_im]
    have hb1_mat : (b1.1 : RealMatrix 3) = (q1.1 : RealMatrix 3) * (rot12 z : RealMatrix 3) *
        !![(0 : ℝ), 1, 0; -1, 0, 0; 0, 0, 1] := by
      have h1 : (b1.1 : RealMatrix 3) =
          (q1.1 : RealMatrix 3) * (a.1 : RealMatrix 3) * (↑(q1.1⁻¹) : RealMatrix 3) := by
        change ((q1.1 * a.1 * (q1.1)⁻¹ : RealGL 3) : RealMatrix 3) = _
        rw [Units.val_mul, Units.val_mul]
      rw [h1, hz, hq1_inv]
    have him0 : (z : ℂ).im = 0 := by
      have h01 := congrFun (congrFun hcomm1 0) 1
      rw [hz, hb1_mat] at h01
      simp only [q1, rot01, rot12, mkCircle_re, mkCircle_im] at h01
      simp [Matrix.mul_apply, Fin.sum_univ_three] at h01
      nlinarith
    have hre_neg1 : (z : ℂ).re = -1 := by
      have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        simpa [Complex.normSq_apply, sq] using z.normSq_coe
      rw [him0] at hsq
      rcases sq_eq_one_iff.mp (by linarith : (z : ℂ).re ^ 2 = 1) with h | h
      · exact absurd h hre_ne
      · exact h
    let q2 : SO3 := ⟨rot01 (mkCircle (3 / 5) (4 / 5) (by norm_num)), rot01_mem_SO3 _⟩
    let b2 : SO3 := q2 * a * q2⁻¹
    have hb2A : b2 ∈ A := hA_norm.conj_mem a haA q2
    have hcomm2 : (a.1 : RealMatrix 3) * (b2.1 : RealMatrix 3) =
        (b2.1 : RealMatrix 3) * (a.1 : RealMatrix 3) := by
      have h := congrArg (fun x : SO3 => (x.1 : RealMatrix 3)) (hA_comm a haA b2 hb2A)
      simpa using h
    have hq2_inv : (↑(q2.1⁻¹) : RealMatrix 3) =
        !![(3 / 5 : ℝ), 4 / 5, 0; -(4 / 5), 3 / 5, 0; 0, 0, 1] := by
      change (rot01 (mkCircle (3 / 5) (4 / 5) (by norm_num))).inv = _
      simp [rot01, mkCircle_re, mkCircle_im]
    have hb2_mat : (b2.1 : RealMatrix 3) = (q2.1 : RealMatrix 3) * (rot12 z : RealMatrix 3) *
        !![(3 / 5 : ℝ), 4 / 5, 0; -(4 / 5), 3 / 5, 0; 0, 0, 1] := by
      have h1 : (b2.1 : RealMatrix 3) =
          (q2.1 : RealMatrix 3) * (a.1 : RealMatrix 3) * (↑(q2.1⁻¹) : RealMatrix 3) := by
        change ((q2.1 * a.1 * (q2.1)⁻¹ : RealGL 3) : RealMatrix 3) = _
        rw [Units.val_mul, Units.val_mul]
      rw [h1, hz, hq2_inv]
    have h01_2 := congrFun (congrFun hcomm2 0) 1
    rw [hz, hb2_mat] at h01_2
    simp only [q2, rot01, rot12, mkCircle_re, mkCircle_im, him0, hre_neg1] at h01_2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h01_2
    norm_num at h01_2

lemma semisimple_SL3 : IsConnectedSemisimple SL3 := by
  refine ⟨?_, SL3_isConnected, fun N hN _ _ hSolv => ?_⟩
  · have hset : (SL3 : Set (RealGL 3)) = {g : RealGL 3 | (g : RealMatrix 3).det = 1} := rfl
    rw [hset]
    exact isClosed_singleton.preimage (by fun_prop)
  · by_contra hne
    obtain ⟨A, hA_norm, hA_ne, hA_comm⟩ :=
      exists_abelian_normal_of_solvable_ne_bot N hN hSolv hne
    have hex : ∃ a ∈ A, a ≠ 1 := by
      by_contra h
      push Not at h
      apply hA_ne
      rw [eq_bot_iff]
      exact h
    obtain ⟨a, haA, ha1⟩ := hex
    set M : RealMatrix 3 := (a.1 : RealMatrix 3)
    have hcomm_transv : ∀ {i j : Fin 3} (hij : i ≠ j) (t : ℝ),
        let T := 1 + Matrix.single i j t
        let Tinv := 1 + Matrix.single i j (-t)
        M * (T * M * Tinv) = (T * M * Tinv) * M := by
      intro i j hij t
      let tg : SL3 := ⟨Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection hij t),
        (Matrix.SpecialLinearGroup.transvection hij t).2⟩
      let b : SL3 := tg * a * tg⁻¹
      have hbA : b ∈ A := hA_norm.conj_mem a haA tg
      have hc := congrArg (fun x : SL3 => (x.1 : RealMatrix 3)) (hA_comm a haA b hbA)
      have htg : (tg.1 : RealMatrix 3) = 1 + Matrix.single i j t := rfl
      have htg_inv : (↑(tg.1⁻¹) : RealMatrix 3) = 1 + Matrix.single i j (-t) := by
        change ((Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection hij t)⁻¹ :
          RealGL 3) : RealMatrix 3) = 1 + Matrix.single i j (-t)
        rw [Matrix.SpecialLinearGroup.transvection_inv]
        rfl
      have hc' : M * ((tg.1 : RealMatrix 3) * M * (↑(tg.1⁻¹) : RealMatrix 3)) =
          ((tg.1 : RealMatrix 3) * M * (↑(tg.1⁻¹) : RealMatrix 3)) * M := by
        simpa [b, M, Units.val_mul, Matrix.mul_assoc] using hc
      rw [htg, htg_inv] at hc'
      exact hc'
    have hoff : ∀ {i j : Fin 3}, i ≠ j → M j i = 0 := by
      intro i j hij
      have hp := hcomm_transv hij 1
      have hm := hcomm_transv hij (-1)
      have hp_ji := congrFun (congrFun hp j) i
      have hm_ji := congrFun (congrFun hm j) i
      fin_cases i <;> fin_cases j <;>
        simp only [ne_eq, not_true_eq_false, Fin.reduceFinMk, Fin.isValue] at hij ⊢ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply, Matrix.one_apply,
          Matrix.single_apply] at hp_ji hm_ji <;>
        nlinarith
    have hdiag : ∀ {i j : Fin 3}, i ≠ j → M i i = M j j := by
      intro i j hij
      have hp := hcomm_transv hij 1
      have hm := hcomm_transv hij (-1)
      have hp_ij := congrFun (congrFun hp i) j
      have hm_ij := congrFun (congrFun hm i) j
      have h01 : M 0 1 = 0 := hoff (by decide)
      have h02 : M 0 2 = 0 := hoff (by decide)
      have h10 : M 1 0 = 0 := hoff (by decide)
      have h12 : M 1 2 = 0 := hoff (by decide)
      have h20 : M 2 0 = 0 := hoff (by decide)
      have h21 : M 2 1 = 0 := hoff (by decide)
      fin_cases i <;> fin_cases j <;>
        simp only [ne_eq, not_true_eq_false, Fin.reduceFinMk, Fin.isValue] at hij ⊢ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply, Matrix.one_apply,
          Matrix.single_apply, h01, h02, h10, h12, h20, h21] at hp_ij hm_ij <;>
        nlinarith
    have h11 : M 1 1 = M 0 0 := hdiag (by decide)
    have h22 : M 2 2 = M 0 0 := hdiag (by decide)
    have h01 : M 0 1 = 0 := hoff (by decide)
    have h02 : M 0 2 = 0 := hoff (by decide)
    have h10 : M 1 0 = 0 := hoff (by decide)
    have h12 : M 1 2 = 0 := hoff (by decide)
    have h20 : M 2 0 = 0 := hoff (by decide)
    have h21 : M 2 1 = 0 := hoff (by decide)
    have hdet : M.det = 1 := a.2
    rw [Matrix.det_fin_three, h01, h02, h10, h12, h20, h21, h11, h22] at hdet
    have hc00 : M 0 0 = 1 := by nlinarith [sq_nonneg (M 0 0 + 1 / 2)]
    apply ha1
    apply Subtype.ext
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, h01, h02, h10, h12, h20, h21, h11, h22, hc00]

end OMA.P_mo_40589

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_40589.main) := by
  intro hmain
  exact OMA.P_mo_40589.SL3_not_compact
    (hmain 3 ⊥ OMA.P_mo_40589.SO3 OMA.P_mo_40589.SL3
      OMA.P_mo_40589.bot_le_SO3
      OMA.P_mo_40589.SO3_le_SL3
      OMA.P_mo_40589.isConnectedRealAlgebraic_SL3
      OMA.P_mo_40589.semisimple_bot
      OMA.P_mo_40589.semisimple_SO3
      OMA.P_mo_40589.semisimple_SL3
      OMA.P_mo_40589.cartan_bot
      OMA.P_mo_40589.cartan_SO3
      OMA.P_mo_40589.cartan_SL3
      OMA.P_mo_40589.SO3_compact
      OMA.P_mo_40589.centralizer_SO3_SL3)
