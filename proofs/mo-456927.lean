import OMAStatements.S_mo_456927

-- Credit: @bigdegenenergy

open MeasureTheory
open scoped BigOperators

namespace OMA.Mo456927Proof

open OMA.S_mo_456927 (pd)

private abbrev E := EuclideanSpace ℝ (Fin 3)

private theorem pd_contDiff {f : E → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    ContDiff ℝ 1 (pd i f) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
    (hf.fderiv_right (by norm_num))

private theorem pd_continuous {f : E → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (pd i f) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
    (hf.continuous_fderiv (by norm_num))

private theorem pd_support {f : E → ℝ} (hf : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (pd i f) :=
  hf.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)

private theorem pd_commute {f : E → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin 3) (x : E) :
    pd i (pd j f) x = pd j (pd i f) x := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hsym := hf.contDiffAt.isSymmSndFDerivAt
    (x := x) (by rw [minSmoothness_of_isRCLikeNormedField])
  unfold pd
  rw [fderiv_clm_apply (hd x) (differentiableAt_const (EuclideanSpace.single j (1 : ℝ))),
      fderiv_clm_apply (hd x) (differentiableAt_const (EuclideanSpace.single i (1 : ℝ)))]
  simpa using hsym.eq (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

private theorem integrable_mul_left {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hs : HasCompactSupport f) : Integrable (fun x => f x * g x) volume :=
  (hf.mul hg).integrable_of_hasCompactSupport (hs.mul_right (f' := g))

private theorem ibp (i : Fin 3) {f g : E → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport f) :
    (∫ x, f x * pd i g x) = -(∫ x, pd i f x * g x) := by
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := EuclideanSpace.single i 1)
    (integrable_mul_left (pd_continuous hf i) hg.continuous (pd_support hs i))
    (integrable_mul_left hf.continuous (pd_continuous hg i) hs)
    (integrable_mul_left hf.continuous hg.continuous hs)
    (fun x _ => hf.differentiable (by norm_num) x)
    (fun x _ => hg.differentiable (by norm_num) x)

-- For each fixed component, integrate by parts twice and commute mixed derivatives.
private theorem vector_zero (v : Fin 3 → E → ℝ) (hd : ∀ i, ContDiff ℝ 2 (v i))
    (hs : ∀ i, HasCompactSupport (v i))
    (hdiv : ∀ x, ∑ j, pd j (v j) x = 0)
    (hcurl : ∀ i j, pd i (v j) = pd j (v i)) (i : Fin 3) (x : E) : v i x = 0 := by
  have hd1 : ∀ j, ContDiff ℝ 1 (v j) := fun j => (hd j).of_le (by norm_num)
  have he (j : Fin 3) :
      (∫ y, pd j (v i) y * pd j (v i) y) = ∫ y, pd j (v j) y * pd i (v i) y := by
    calc
      (∫ y, pd j (v i) y * pd j (v i) y) = ∫ y, pd i (v j) y * pd j (v i) y := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => congrArg (· * pd j (v i) y)
          (congrFun (hcurl i j).symm y)
      _ = -(∫ y, v j y * pd i (pd j (v i)) y) := by
        rw [ibp i (hd1 j) (pd_contDiff (hd i) j) (hs j), neg_neg]
      _ = -(∫ y, v j y * pd j (pd i (v i)) y) := by
        simp only [pd_commute (hd i) i j]
      _ = ∫ y, pd j (v j) y * pd i (v i) y := by
        rw [ibp j (hd1 j) (pd_contDiff (hd i) i) (hs j), neg_neg]
  have hsum : ∑ j, (∫ y, pd j (v i) y * pd j (v i) y) = 0 := by
    simp_rw [he]
    rw [← integral_finsetSum]
    · simp [← Finset.sum_mul, hdiv]
    · intro j _
      exact integrable_mul_left (pd_continuous (hd1 j) j) (pd_continuous (hd1 i) i)
        (pd_support (hs j) j)
  have hnonneg (j : Fin 3) (y : E) : 0 ≤ pd j (v i) y * pd j (v i) y :=
    mul_self_nonneg _
  have hzero (j : Fin 3) : (∫ y, pd j (v i) y * pd j (v i) y) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => integral_nonneg (hnonneg j))).mp hsum
      j (Finset.mem_univ j)
  have hd0 (j : Fin 3) (y : E) : pd j (v i) y = 0 := by
    have hc := pd_continuous (hd1 i) j
    have ha := (integral_eq_zero_iff_of_nonneg (hnonneg j)
      (integrable_mul_left hc hc (pd_support (hs i) j))).mp (hzero j)
    have heq := (Continuous.ae_eq_iff_eq (μ := (volume : Measure E)) (hc.mul hc)
      continuous_const).mp ha
    exact (mul_eq_zero.mp (congrFun heq y)).elim id id
  have hderiv (y : E) : fderiv ℝ (v i) y = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
    intro j
    change fderiv ℝ (v i) y (EuclideanSpace.basisFun (Fin 3) ℝ j) = 0
    rw [EuclideanSpace.basisFun_apply]
    exact hd0 j y
  have hconst (y : E) : v i y = v i x :=
    is_const_of_fderiv_eq_zero ((hd1 i).differentiable (by norm_num)) hderiv y x
  by_contra hnonzero
  have hall : Function.support (v i) = Set.univ := by
    ext y
    simp [Function.mem_support, hconst y, hnonzero]
  have hcompact := hs i
  change IsCompact (closure (Function.support (v i))) at hcompact
  rw [hall, closure_univ] at hcompact
  exact noncompact_univ E hcompact

end OMA.Mo456927Proof

open OMA.S_mo_456927 (pd)

theorem OMA.solution : type_of% @OMA.S_mo_456927.main := by
  intro p u hd hs hdiv hcurl I x
  let J := Fin.tail I
  let v := fun a : Fin 3 => u (Fin.cons a J)
  have hc (k : Fin 3) (y : OMA.Mo456927Proof.E) :
      pd (k + 1) (v (k + 2)) y = pd (k + 2) (v (k + 1)) y := by
    apply sub_eq_zero.mp
    simpa only [Fin.cons_zero, Fin.update_cons_zero, v] using hcurl (Fin.cons k J) y
  have hsym (i j : Fin 3) : pd i (v j) = pd j (v i) := by
    funext y
    have h0 : pd 1 (v 2) y = pd 2 (v 1) y := hc 0 y
    have h1 : pd 2 (v 0) y = pd 0 (v 2) y := hc 1 y
    have h2 : pd 0 (v 1) y = pd 1 (v 0) y := hc 2 y
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact h0 | exact h0.symm | exact h1 | exact h1.symm | exact h2 | exact h2.symm
  have hz := OMA.Mo456927Proof.vector_zero v (fun a => hd _) (fun a => hs _) (hdiv J) hsym (I 0) x
  simpa only [v, J, Fin.cons_self_tail] using hz
