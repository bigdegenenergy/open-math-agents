import OMAStatements.S_mo_211961

open OMA.S_mo_211961
open scoped Matrix Quaternion
open Matrix

namespace OMA.P_mo_211961

private lemma realify_det {n : ℕ} (M : U n) : (realify n M.val).det = 1 := by
  let A := M.val.map (fun z : ℂ => (z.re : ℂ))
  let B := M.val.map (fun z : ℂ => (z.im : ℂ))
  let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    fromBlocks 1 (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) 0 1
  let T := fromBlocks M.val (0 : Matrix (Fin n) (Fin n) ℂ) B (M.val.map star)
  have hm : A + Complex.I • B = M.val := by
    ext i j
    change (M.val i j).re + Complex.I * (M.val i j).im = M.val i j
    simpa [mul_comm Complex.I] using Complex.re_add_im (M.val i j)
  have hc : A - Complex.I • B = M.val.map star := by
    ext i j
    apply Complex.ext <;> simp [A, B, Matrix.smul_apply, smul_eq_mul]
  have hP : P.det = 1 := by simp [P, det_fromBlocks_zero₂₁]
  have ht : T.det = 1 := by
    have hu := congrArg Matrix.det (mem_unitaryGroup_iff.mp M.property)
    rw [det_mul, star_eq_conjTranspose, det_conjTranspose, det_one] at hu
    rw [show T = fromBlocks M.val 0 B ((starRingEnd ℂ).mapMatrix M.val) from rfl,
      det_fromBlocks_zero₁₂, ← (starRingEnd ℂ).map_det]
    exact hu
  have he : P * (realify n M.val).map Complex.ofRealHom = T * P := by
    have hr : (realify n M.val).map Complex.ofRealHom = fromBlocks A (-B) B A := by
      ext i j
      cases i <;> cases j <;> simp [realify, A, B]
    rw [hr, show T = fromBlocks (A + Complex.I • B) 0 B (A - Complex.I • B) by rw [hm, hc]]
    dsimp [P]
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp [smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, smul_smul, Complex.I_mul_I] <;>
      abel
  have hd := congrArg Matrix.det he
  rw [det_mul, det_mul, hP, ht, one_mul, mul_one] at hd
  change (Complex.ofRealHom.mapMatrix (realify n M.val)).det = 1 at hd
  rw [← Complex.ofRealHom.map_det] at hd
  exact Complex.ofReal_injective (hd.trans Complex.ofReal_one.symm)

private lemma stab_det (n : ℕ) (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    (stabMatrix n A).det = A.det := by
  let e : Fin (n + 1) ≃ Fin n ⊕ PUnit.{1} := finSuccEquivLast.trans (Equiv.optionEquivSumPUnit _)
  let f := (Equiv.sumSumSumComm (Fin n) (Fin n) PUnit.{1} PUnit.{1}).trans (Equiv.sumCongr e.symm e.symm)
  have h : (stabMatrix n A).submatrix f f =
      fromBlocks A 0 0 (1 : Matrix (PUnit.{1} ⊕ PUnit.{1}) (PUnit.{1} ⊕ PUnit.{1}) ℝ) := by
    ext (i | i) (j | j)
    all_goals cases i <;> cases j <;>
      simp [f, e, Equiv.sumSumSumComm, Equiv.sumCongr, stabMatrix, Matrix.one_apply]
  rw [← det_submatrix_equiv_self f, h, det_fromBlocks_zero₂₁, det_one, mul_one]

private abbrev Signs := {r : ℝ // r ∈ ({1, -1} : Set ℝ)}

private def signDet {n : ℕ} (A : O n) : Signs :=
  ⟨A.val.det, by
    have h := congrArg Matrix.det ((mem_orthogonalGroup_iff _ _).mp A.property)
    rw [det_mul, det_transpose, det_one] at h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases mul_eq_zero.mp (show (A.val.det - 1) * (A.val.det + 1) = 0 by nlinarith) with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)⟩

private lemma contSign {n : ℕ} : Continuous (signDet (n := n)) :=
  continuous_subtype_val.matrix_det.subtype_mk _

private def finiteSign (n : ℕ) : C(OU n, Signs) :=
  ⟨Quot.lift signDet (by
      rintro A B ⟨M, h⟩
      apply Subtype.ext
      change A.val.det = B.val.det
      rw [← h, det_mul, realify_det, mul_one]),
    continuous_coinduced_dom.mpr contSign⟩

private def bottSign : C(BottOU, Signs) :=
  ⟨Quot.lift (fun x => signDet x.2) (by
      intro a b h
      apply Subtype.ext
      cases h with
      | step A B h => exact (stab_det _ A.val).symm.trans (congrArg Matrix.det h)
      | rightU A B M h =>
        change A.val.det = B.val.det
        rw [← h, det_mul, realify_det, mul_one]),
    continuous_coinduced_dom.mpr (continuous_sigma_iff.mpr fun _ => contSign)⟩

private lemma reflection (n : ℕ) (hn : 1 ≤ n) : ∃ A : O n, A.val.det = -1 := by
  let j : Fin n ⊕ Fin n := Sum.inl ⟨0, by omega⟩
  let d : Fin n ⊕ Fin n → ℝ := fun i => if i = j then -1 else 1
  refine ⟨⟨diagonal d, (mem_orthogonalGroup_iff _ _).mpr ?_⟩, ?_⟩
  · rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    by_cases h : i = j <;> simp [d, h]
  · simp [det_diagonal, d, Fintype.prod_ite_eq']

private lemma detect {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, Signs)) (a b : X)
    (h : (g (f a)).val ≠ (g (f b)).val) :
    (∃ a b, ConnectedComponents.mk (f a) ≠ ConnectedComponents.mk (f b)) ∧
      ∀ y : Y, ¬ f.Homotopic (ContinuousMap.const X y) := by
  letI : Finite Signs := (Set.finite_singleton (-1 : ℝ)).insert 1 |>.to_subtype
  have sep : ConnectedComponents.mk (f a) ≠ ConnectedComponents.mk (f b) := by
    intro he
    have hm := Set.mem_image_of_mem g (ConnectedComponents.coe_eq_coe'.mp he)
    rw [g.continuous.image_connectedComponent_eq_singleton] at hm
    exact h (congrArg Subtype.val (Set.mem_singleton_iff.mp hm))
  refine ⟨⟨a, b, sep⟩, ?_⟩
  rintro y ⟨H⟩
  have he (x : X) : ConnectedComponents.mk y = ConnectedComponents.mk (f x) :=
    ConnectedComponents.coe_eq_coe'.mpr (pathComponent_subset_component _ ⟨H.evalAt x⟩)
  exact sep ((he a).symm.trans (he b))

private def qi : ℍ := ⟨0, 1, 0, 0⟩
private def qj : ℍ := ⟨0, 0, 1, 0⟩

private lemma unit_iff (q : ℍ) : q * star q = 1 ↔ Quaternion.normSq q = 1 := by
  rw [Quaternion.self_mul_star]
  exact ⟨fun h => congrArg (fun q : ℍ => q.re) h, fun h => by simp [h]⟩

private lemma leftUnit {q : ℍ} (h : q * star q = 1) : star q * q = 1 := by
  rw [Quaternion.star_mul_self, (unit_iff q).mp h, Quaternion.coe_one]

private lemma hopf_iff {q v : ℍ} (h : q * star q = 1) :
    hopfVal q = v ↔ q * qi = v * q := by
  change q * qi * star q = v ↔ _
  constructor
  · intro he
    rw [← he, mul_assoc _ (star q), leftUnit h, mul_one]
  · intro he
    rw [he, mul_assoc, h, mul_one]

private lemma comm_qi (q : ℍ) : q * qi = qi * q ↔ q.imJ = 0 ∧ q.imK = 0 := by
  constructor
  · intro h
    have hj := congrArg (fun q : ℍ => q.imJ) h
    have hk := congrArg (fun q : ℍ => q.imK) h
    simp only [Quaternion.imJ_mul, Quaternion.imK_mul] at hj hk
    simp [qi] at hj hk
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hj, hk⟩
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      simp [qi, hj, hk]

private lemma hopf_homeo :
    ∃ e : Sp1ModU1 ≃ₜ PureUnitQuat, ∀ q : Sp1, (e (sp1QuotMap q)).val = hopfVal q.val := by
  have ni : Quaternion.normSq qi = 1 := by
    rw [Quaternion.normSq_def']
    norm_num [qi]
  let F : Sp1 → PureUnitQuat := fun q => ⟨hopfVal q.val, by
    constructor
    · change (q.val * qi * star q.val).re = 0
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star]
      simp [qi] <;> ring
    · apply (unit_iff _).mpr
      change Quaternion.normSq (q.val * qi * star q.val) = 1
      simp [ni, Quaternion.normSq_star, (unit_iff _).mp q.property]⟩
  let G : Sp1ModU1 → PureUnitQuat := Quot.lift F (by
    rintro p q ⟨u, hu⟩
    apply Subtype.ext
    change hopfVal p.val = hopfVal q.val
    apply ((hopf_iff q.property).mpr ?_).symm
    have hp : p.val * qi = hopfVal p.val * p.val := (hopf_iff p.property).mp rfl
    rw [← hu, mul_assoc, (comm_qi _).mpr u.property.2, ← mul_assoc]
    exact (congrArg (· * u.val) hp).trans (mul_assoc _ _ _))
  have hi : Function.Injective G := by
    intro a b
    obtain ⟨p, rfl⟩ := Quot.mk_surjective (r := sp1Rel) a
    obtain ⟨q, rfl⟩ := Quot.mk_surjective (r := sp1Rel) b
    intro h
    change F p = F q at h
    have hp : p.val * qi = hopfVal p.val * p.val := (hopf_iff p.property).mp rfl
    have hq : q.val * qi = hopfVal p.val * q.val :=
      (hopf_iff q.property).mp (congrArg Subtype.val h).symm
    let u := star p.val * q.val
    have hu : p.val * u = q.val := by simp [u, ← mul_assoc, p.property]
    have hc : u * qi = qi * u := by
      have he : p.val * (u * qi) = p.val * (qi * u) := by
        rw [← mul_assoc, hu, hq, ← mul_assoc, hp, mul_assoc, hu]
      simpa [← mul_assoc, leftUnit p.property] using congrArg (star p.val * ·) he
    exact Quot.sound ⟨⟨u, (unit_iff _).mpr (by
      simp [u, Quaternion.normSq_star, (unit_iff _).mp p.property, (unit_iff _).mp q.property]),
      (comm_qi _).mp hc⟩, hu⟩
  have hs : Function.Surjective G := by
    intro v
    have vi : v.val * v.val = -1 := by
      have hv := Quaternion.star_eq_neg.mpr v.property.1
      have h := v.property.2
      rw [hv, mul_neg, neg_eq_iff_eq_neg] at h
      exact h
    by_cases hv : v.val = -qi
    · have h : qj * star qj = 1 := (unit_iff _).mpr (by
        rw [Quaternion.normSq_def']
        norm_num [qj])
      refine ⟨Quot.mk sp1Rel ⟨qj, h⟩, Subtype.ext ((hopf_iff h).mpr ?_)⟩
      rw [hv]
      apply Quaternion.ext <;>
        simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
          Quaternion.imK_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg] <;>
        norm_num [qi, qj]
    · let w := v.val + qi
      have hw : w ≠ 0 := fun h => hv (eq_neg_of_add_eq_zero_left h)
      have hpos : 0 < Quaternion.normSq w :=
        lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.mpr hw).symm
      let c := (Real.sqrt (Quaternion.normSq w))⁻¹
      have h : (c • w) * star (c • w) = 1 := by
        apply (unit_iff _).mpr
        rw [Quaternion.normSq_smul]
        simp [c, inv_pow, Real.sq_sqrt hpos.le, hpos.ne']
      refine ⟨Quot.mk sp1Rel ⟨c • w, h⟩, Subtype.ext ((hopf_iff h).mpr ?_)⟩
      have ii : qi * qi = -1 := by
        simpa [sq, ni] using Quaternion.sq_eq_neg_normSq.mpr (show qi.re = 0 from rfl)
      rw [smul_mul_assoc, mul_smul_comm]
      simp [w, add_mul, mul_add, vi, ii, add_comm]
  have hcompact : IsCompact {q : ℍ | q * star q = 1} := by
    convert isCompact_sphere (0 : ℍ) 1 using 1
    ext q
    simp only [Set.mem_setOf_eq, Metric.mem_sphere, dist_zero_right, unit_iff,
      Quaternion.normSq_eq_norm_mul_self]
    constructor
    · intro h
      nlinarith [norm_nonneg q]
    · intro h
      rw [h, mul_one]
  letI : CompactSpace Sp1 := isCompact_iff_compactSpace.mp hcompact
  letI : CompactSpace Sp1ModU1 :=
    Quot.mk_surjective.compactSpace continuous_coinduced_rng
  letI : T2Space PureUnitQuat := by
    change T2Space {v : ℍ // v.re = 0 ∧ v * star v = 1}
    infer_instance
  let e := Equiv.ofBijective G ⟨hi, hs⟩
  have hg : Continuous G := continuous_coinduced_dom.mpr (by
    change Continuous F
    apply Continuous.subtype_mk
    change Continuous fun q : Sp1 => q.val * qi * star q.val
    exact ((continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.star))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hg, fun _ => rfl⟩

end OMA.P_mo_211961

open OMA.P_mo_211961

theorem OMA.solution : type_of% @OMA.S_mo_211961.main := by
  refine ⟨fun n hn => ?_, ?_, hopf_homeo⟩
  · obtain ⟨A, hA⟩ := reflection n hn
    apply detect (quotMap n) (finiteSign n) 1 A
    change ((1 : O n).val).det ≠ A.val.det
    rw [hA]
    norm_num
  · obtain ⟨A, hA⟩ := reflection 1 (by omega)
    apply detect bottQuotMap bottSign (Quot.mk stabRel ⟨1, 1⟩) (Quot.mk stabRel ⟨1, A⟩)
    change ((1 : O 1).val).det ≠ A.val.det
    rw [hA]
    norm_num
