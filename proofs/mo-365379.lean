import OMAStatements.S_mo_365379

open OMA.S_mo_365379
open scoped unitInterval

namespace OMA.P_mo_365379

open Matrix

private lemma complex_GL_joined {n : ℕ} (x : MatUnit ℂ n) :
    Joined (⟨1, isUnit_one⟩ : MatUnit ℂ n) x := by
  classical
  let P (M : Matrix (Fin n) (Fin n) ℂ) :=
    ∃ hM : IsUnit M, Joined (⟨1, isUnit_one⟩ : MatUnit ℂ n) ⟨M, hM⟩
  have unitOfDet (M : Matrix (Fin n) (Fin n) ℂ) :
      M.det ≠ 0 → IsUnit M :=
    fun h => (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h)
  have hx : x.val.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det x.val).mp x.property)
  suffices h : P x.val by
    obtain ⟨_, p⟩ := h
    exact p
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero P x.val hx ?_ ?_ ?_
  · intro d hd
    have hd' : ∀ i, d i ≠ 0 := by
      rw [Matrix.det_diagonal] at hd
      exact fun i => Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ i)
    let : PathConnectedSpace ↥({0}ᶜ : Set ℂ) :=
      isPathConnected_iff_pathConnectedSpace.mp
        (isPathConnected_compl_singleton_of_one_lt_rank
          (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (0 : ℂ))
    let q (i : Fin n) :
        Path (⟨1, by simp⟩ : ↥({0}ᶜ : Set ℂ)) ⟨d i, by simpa using hd' i⟩ :=
      PathConnectedSpace.somePath _ _
    let f (t : I) : MatUnit ℂ n :=
      ⟨diagonal (fun i => (q i t : ℂ)), unitOfDet _ (by
        rw [Matrix.det_diagonal]
        apply Finset.prod_ne_zero_iff.mpr
        intro i _
        intro hz
        exact (q i t).property (Set.mem_singleton_iff.mpr hz))⟩
    refine ⟨unitOfDet _ hd, ⟨{
      toFun := f
      continuous_toFun := ?_
      source' := ?_
      target' := ?_ }⟩⟩
    · refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
      change Continuous (fun t : I => diagonal (fun k => (q k t : ℂ)) i j)
      by_cases h : i = j
      · subst j
        simpa only [Matrix.diagonal_apply_eq, Function.comp_def] using
          continuous_subtype_val.comp (q i).continuous
      · simp only [Matrix.diagonal_apply_ne _ h]
        exact continuous_const
    · apply Subtype.ext
      change diagonal (fun i => (q i 0 : ℂ)) = 1
      simp only [Path.source, Matrix.diagonal_one]
    · apply Subtype.ext
      change diagonal (fun i => (q i 1 : ℂ)) = diagonal d
      simp only [Path.target]
  · intro e
    let f (t : I) : MatUnit ℂ n :=
      ⟨transvection e.i e.j ((t : ℝ) * e.c),
        unitOfDet _ (by rw [Matrix.det_transvection_of_ne _ _ e.hij]; exact one_ne_zero)⟩
    refine ⟨unitOfDet _ (by rw [e.det]; exact one_ne_zero), ⟨{
      toFun := f
      continuous_toFun := ?_
      source' := ?_
      target' := ?_ }⟩⟩
    · refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
      change Continuous
        (fun t : I => transvection e.i e.j ((t : ℝ) * e.c) i j)
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
      split_ifs
      · exact continuous_const.add
          ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
      · exact continuous_const
    · apply Subtype.ext
      change transvection e.i e.j (((0 : I) : ℝ) * e.c) = 1
      simp
    · apply Subtype.ext
      change transvection e.i e.j (((1 : I) : ℝ) * e.c) = e.toMatrix
      simp [Matrix.TransvectionStruct.toMatrix]
  · intro a b _ _ ha hb
    obtain ⟨ha, ⟨p⟩⟩ := ha
    obtain ⟨hb, ⟨q⟩⟩ := hb
    let f (t : I) : MatUnit ℂ n :=
      ⟨(p t).val * (q t).val, (p t).property.mul (q t).property⟩
    refine ⟨ha.mul hb, ⟨{
      toFun := f
      continuous_toFun := Continuous.subtype_mk
        ((continuous_subtype_val.comp p.continuous).mul
          (continuous_subtype_val.comp q.continuous)) _
      source' := ?_
      target' := ?_ }⟩⟩
    · apply Subtype.ext
      change (p 0).val * (q 0).val = 1
      simp
    · apply Subtype.ext
      change (p 1).val * (q 1).val = a * b
      simp

private lemma classOf_complex_eq_zero (x : Generator ℂ) : classOf x = 0 := by
  obtain ⟨n, x⟩ := x
  let y : MatUnit ℂ n := ⟨1, isUnit_one⟩
  obtain ⟨p⟩ : Joined y x := complex_GL_joined x
  have hy : classOf (R := ℂ) ⟨n, y⟩ = 0 := by
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact AddSubgroup.subset_closure (K11Relation.identity (R := ℂ) n)
  have hxy : classOf (R := ℂ) ⟨n, x⟩ - classOf (R := ℂ) ⟨n, y⟩ = 0 := by
    rw [classOf, classOf, ← map_sub]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact AddSubgroup.subset_closure (K11Relation.homotopy (R := ℂ) x y p.symm)
  exact (sub_eq_zero.mp hxy).trans hy

end OMA.P_mo_365379

theorem OMA.solution : type_of% @OMA.S_mo_365379.main := by
  intro A _
  refine ⟨0, ?_, by simp⟩
  intro x
  exact (OMA.P_mo_365379.classOf_complex_eq_zero _).symm
