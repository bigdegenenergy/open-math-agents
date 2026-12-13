import OMAStatements.S_mo_372216
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

open OMA.S_mo_372216
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_372216.main := by
  classical
  intro n σ φ x dσ J DZ hσ hφ hd hJ hentry
  let coefficient (p : Equiv.Perm (Fin n)) : ℝ := ((Equiv.Perm.sign p : ℤ) : ℝ)
  let slope (p : Equiv.Perm (Fin n)) : ℝ :=
    ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, J 0 (p j) j) • DZ (p i) i
  have hproduct (p : Equiv.Perm (Fin n)) :
      HasDerivAt (fun t => ∏ i : Fin n, J t (p i) i) (slope p) 0 :=
    HasDerivAt.fun_finsetProd (fun i _ => hentry (p i) i)
  have hsum : HasDerivAt
      (fun t => ∑ p : Equiv.Perm (Fin n), coefficient p * ∏ i : Fin n, J t (p i) i)
      (∑ p : Equiv.Perm (Fin n), coefficient p * slope p) 0 :=
    HasDerivAt.fun_sum (fun p _ => (hproduct p).const_mul (coefficient p))
  have hslope (p : Equiv.Perm (Fin n)) (hp : p ≠ 1) : slope p = 0 := by
    obtain ⟨a, ha⟩ : ∃ a, p a ≠ a := not_forall.mp (fun hall => hp (Equiv.ext hall))
    unfold slope
    refine Finset.sum_eq_zero (fun i _ => ?_)
    obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ p j ≠ j := by
      by_cases hai : a = i
      · exact ⟨p a, hai ▸ ha, fun heq => ha (p.injective heq)⟩
      · exact ⟨a, hai, ha⟩
    have hzero : J 0 (p j) j = 0 := by
      rw [hJ, Matrix.one_apply_ne hj]
    rw [Finset.prod_eq_zero (f := fun k => J 0 (p k) k)
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hzero, zero_smul]
  have htrace :
      (∑ p : Equiv.Perm (Fin n), coefficient p * slope p) = Matrix.trace DZ := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · have hdiagonal (j : Fin n) : J 0 ((1 : Equiv.Perm (Fin n)) j) j = 1 := by
        rw [hJ, Equiv.Perm.one_apply, Matrix.one_apply_eq]
      have hslope_one : slope 1 = Matrix.trace DZ := by
        unfold slope Matrix.trace
        simp_rw [hdiagonal, Finset.prod_const_one, one_smul, Equiv.Perm.one_apply,
          Matrix.diag_apply]
      simp [coefficient, hslope_one]
    · intro p _ hp
      rw [hslope p hp, mul_zero]
    · simp
  have hdet : HasDerivAt (fun t => (J t).det) (Matrix.trace DZ) 0 := by
    rw [← htrace]
    simpa only [Matrix.det_apply', coefficient] using hsum
  simpa only [hφ, hJ, Matrix.det_one, div_self hσ, mul_one, one_mul, add_div,
    mul_div_cancel_left₀ _ hσ] using (hd.div_const (σ x)).fun_mul hdet
