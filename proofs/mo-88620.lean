import OMAStatements.S_mo_88620
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential

open OMA.S_mo_88620
open NormedSpace Set Filter Topology
open scoped Matrix

namespace OMA.P_mo_88620

noncomputable local instance matNormedRing {n : ℕ} : NormedRing (Mat n) :=
  Matrix.linftyOpNormedRing

noncomputable local instance matNormedAlgebra {n : ℕ} : NormedAlgebra ℝ (Mat n) :=
  Matrix.linftyOpNormedAlgebra

private lemma linfty_top_eq (n : ℕ) :
    (matNormedRing (n := n)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      instTopologicalSpaceMatrix := by
  apply TopologicalSpace.ext_nhds
  intro A
  have hnhds : @nhds (Mat n) instTopologicalSpaceMatrix A =
      ⨅ i : Fin n, ⨅ j : Fin n, Filter.comap (fun B : Mat n => B i j) (nhds (A i j)) := by
    rw [show @nhds (Mat n) instTopologicalSpaceMatrix A =
        ⨅ i : Fin n, Filter.comap (fun B : Fin n → Fin n → ℂ => B i) (nhds (A i)) by
      exact @nhds_pi (Fin n) (fun _ => Fin n → ℂ) _ A]
    refine iInf_congr fun i => ?_
    rw [nhds_pi, Filter.pi, Filter.comap_iInf]
    refine iInf_congr fun j => ?_
    rw [Filter.comap_comap]
    rfl
  apply le_antisymm
  · rw [hnhds]
    refine le_iInf fun i => le_iInf fun j => ?_
    rw [← Filter.tendsto_iff_comap, Metric.tendsto_nhds]
    intro ε hε
    refine Filter.mem_of_superset (Metric.ball_mem_nhds A hε) fun B hB => ?_
    change dist (B i j) (A i j) < ε
    rw [dist_eq_norm]
    calc
      ‖B i j - A i j‖ = ‖(B - A) i j‖ := rfl
      _ ≤ ∑ k : Fin n, ‖(B - A) i k‖ :=
          Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      _ ≤ ‖B - A‖ := by
          rw [Matrix.linfty_opNorm_def]
          rw [show ∑ k : Fin n, ‖(B - A) i k‖ = ((∑ k : Fin n, ‖(B - A) i k‖₊ : NNReal) : ℝ) by
            simp [NNReal.coe_sum]]
          exact NNReal.coe_le_coe.mpr
            (Finset.le_sup (f := fun i => ∑ k : Fin n, ‖(B - A) i k‖₊) (Finset.mem_univ i))
      _ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hB
  · rw [hnhds, Metric.nhds_basis_ball.ge_iff]
    intro ε hε
    have hpos : 0 < ε / (n + 1 : ℝ) := by positivity
    have hmem : (⋂ i : Fin n, ⋂ j : Fin n,
        (fun B : Mat n => B i j) ⁻¹' Metric.ball (A i j) (ε / (n + 1 : ℝ))) ∈
        ⨅ i : Fin n, ⨅ j : Fin n, Filter.comap (fun B : Mat n => B i j) (nhds (A i j)) := by
      refine Filter.iInter_mem.mpr fun i => Filter.iInter_mem.mpr fun j => ?_
      exact Filter.mem_iInf_of_mem i <| Filter.mem_iInf_of_mem j <|
        Filter.preimage_mem_comap (Metric.ball_mem_nhds _ hpos)
    refine Filter.mem_of_superset hmem fun B hB => ?_
    simp only [Set.mem_iInter, Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hB ⊢
    rw [Matrix.linfty_opNorm_def]
    have hle : ∀ i : Fin n, ∑ j : Fin n, ‖(B - A) i j‖₊ ≤
        Real.toNNReal (n * (ε / (n + 1 : ℝ))) := by
      intro i
      rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal _ (by positivity)]
      calc
        ∑ j : Fin n, ‖(B - A) i j‖
            ≤ ∑ _j : Fin n, (ε / (n + 1 : ℝ)) :=
              Finset.sum_le_sum fun j _ => (hB i j).le
        _ = n * (ε / (n + 1 : ℝ)) := by simp
    calc
      ↑(Finset.univ.sup fun i : Fin n => ∑ j : Fin n, ‖(B - A) i j‖₊)
          ≤ (Real.toNNReal (n * (ε / (n + 1 : ℝ))) : ℝ) := by
            exact_mod_cast Finset.sup_le fun i _ => hle i
      _ = n * (ε / (n + 1 : ℝ)) := Real.coe_toNNReal _ (by positivity)
      _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            linarith

private lemma smul_mem_su {n : ℕ} {X : Mat n} (s : ℝ) (hX : X ∈ su n) : s • X ∈ su n := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_smul, star_trivial, hX.1, smul_neg]
  · rw [Matrix.trace_smul, hX.2, smul_zero]

private lemma exp_mem_unitary {n : ℕ} {X : Mat n} (hX : X.conjTranspose = -X) :
    exp X ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change exp X * (exp X)ᴴ = 1
  rw [← Matrix.exp_conjTranspose, hX, ← Matrix.exp_add_of_commute X (-X) (Commute.neg_right rfl)]
  simp [NormedSpace.exp_zero]

private lemma exp_diagonal_complex {n : ℕ} (d : Fin n → ℂ) :
    exp (Matrix.diagonal d) = Matrix.diagonal (fun i => Complex.exp (d i)) := by
  rw [Matrix.exp_diagonal]
  congr 1
  ext i
  have h : (exp d) i = exp (d i) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    have hs : Summable (fun k : ℕ => (k.factorial⁻¹ : ℂ) • d ^ k) :=
      NormedSpace.expSeries_summable' (𝕂 := ℂ) d
    have hsum_i : HasSum (fun k : ℕ => ((k.factorial⁻¹ : ℂ) • d ^ k) i)
        ((∑' k : ℕ, (k.factorial⁻¹ : ℂ) • d ^ k) i) :=
      hs.hasSum.map (Pi.evalAddMonoidHom (fun _ => ℂ) i) (continuous_apply i)
    dsimp only
    rw [← hsum_i.tsum_eq]
    congr 1
  rw [h, Complex.exp_eq_exp_ℂ]

private lemma det_exp_of_mem_su {n : ℕ} {X : Mat n} (hX : X ∈ su n) :
    (exp X).det = 1 := by
  let H : Mat n := Complex.I • X
  have hH : H.IsHermitian := by
    change (Complex.I • X)ᴴ = Complex.I • X
    rw [Matrix.conjTranspose_smul, hX.1]
    simp [smul_neg, neg_smul]
  let U : (Mat n)ˣ := Unitary.toUnits hH.eigenvectorUnitary
  let d : Fin n → ℂ := fun i => (-Complex.I) * (hH.eigenvalues i : ℂ)
  have hUinv : (↑U⁻¹ : Mat n) = star (hH.eigenvectorUnitary : Mat n) := rfl
  have hXeq : X = (↑U : Mat n) * Matrix.diagonal d * (↑U⁻¹ : Mat n) := by
    have hH' : H = (↑U : Mat n) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (↑U⁻¹ : Mat n) := by
      rw [hUinv]
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
    have hXI : X = (-Complex.I) • H := by
      simp [H, smul_smul]
    rw [hXI, hH', ← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]
    rfl
  have htrace : ∑ i : Fin n, d i = 0 := by
    have h1 : (Matrix.diagonal d).trace = ∑ i : Fin n, d i := Matrix.trace_diagonal d
    rw [← h1]
    have h2 : X.trace = (Matrix.diagonal d).trace := by
      rw [hXeq, Matrix.trace_mul_cycle]
      simp
    rw [← h2, hX.2]
  rw [hXeq, Matrix.exp_units_conj U (Matrix.diagonal d), exp_diagonal_complex]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hUdet : (↑U : Mat n).det * (↑U⁻¹ : Mat n).det = 1 := by
    rw [← Matrix.det_mul]
    simp
  calc
    (↑U : Mat n).det * (∏ i : Fin n, Complex.exp (d i)) * (↑U⁻¹ : Mat n).det
        = ((↑U : Mat n).det * (↑U⁻¹ : Mat n).det) * ∏ i : Fin n, Complex.exp (d i) := by ring
    _ = ∏ i : Fin n, Complex.exp (d i) := by rw [hUdet, one_mul]
    _ = Complex.exp (∑ i : Fin n, d i) := (Complex.exp_sum Finset.univ d).symm
    _ = 1 := by rw [htrace, Complex.exp_zero]

private lemma exp_mem_SU {n : ℕ} {X : Mat n} (hX : X ∈ su n) : exp X ∈ SU n := by
  exact ⟨exp_mem_unitary hX.1, det_exp_of_mem_su hX⟩

private lemma mul_mem_SU {n : ℕ} {X Y : Mat n} (hX : X ∈ SU n) (hY : Y ∈ SU n) :
    X * Y ∈ SU n :=
  Submonoid.mul_mem (Matrix.specialUnitaryGroup (Fin n) ℂ) hX hY

private lemma hasDerivAt_of_top_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {t1 t2 : TopologicalSpace E} (ht : t1 = t2)
    {hc1 : @ContinuousSMul ℝ E _ _ t1} {hc2 : @ContinuousSMul ℝ E _ _ t2}
    {f : ℝ → E} {f' : E} {x : ℝ}
    (h : @HasDerivAt ℝ _ E _ _ t1 hc1 f f' x) :
    @HasDerivAt ℝ _ E _ _ t2 hc2 f f' x := by
  subst ht
  cases Subsingleton.elim hc1 hc2
  exact h

private lemma norm_exp_sub_taylor_gen {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] (X : E) (k : ℕ) (hk : 1 ≤ k) :
    ‖exp X - ∑ i ∈ Finset.range k, (i.factorial⁻¹ : ℝ) • X ^ i‖ ≤
      ‖X‖ ^ k * Real.exp ‖X‖ := by
  have hs : Summable (fun i : ℕ => (i.factorial⁻¹ : ℝ) • X ^ i) :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) X
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hsplit := hs.sum_add_tsum_nat_add k
  have hsub :
      (∑' i : ℕ, (i.factorial⁻¹ : ℝ) • X ^ i) -
        ∑ i ∈ Finset.range k, (i.factorial⁻¹ : ℝ) • X ^ i =
      ∑' m : ℕ, (((m + k).factorial⁻¹ : ℝ) • X ^ (m + k)) := by
    rw [← hsplit]
    abel
  rw [hsub]
  have hs_tail : Summable (fun m : ℕ => ((m + k).factorial⁻¹ : ℝ) • X ^ (m + k)) :=
    (summable_nat_add_iff k).mpr hs
  have hs_rhs : Summable (fun m : ℕ => ‖X‖ ^ k * ((m.factorial⁻¹ : ℝ) * ‖X‖ ^ m)) :=
    (Real.summable_pow_div_factorial ‖X‖).mul_left (‖X‖ ^ k) |>.congr fun m => by
      simp [div_eq_inv_mul]
  have hterm : ∀ m : ℕ, ‖((m + k).factorial⁻¹ : ℝ) • X ^ (m + k)‖ ≤
      ‖X‖ ^ k * ((m.factorial⁻¹ : ℝ) * ‖X‖ ^ m) := by
    intro m
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hpow : ‖X ^ (m + k)‖ ≤ ‖X‖ ^ (m + k) :=
      norm_pow_le' X (by omega)
    have hfac : ((m + k).factorial⁻¹ : ℝ) ≤ (m.factorial⁻¹ : ℝ) := by
      apply inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))
      exact_mod_cast Nat.factorial_le (Nat.le_add_right m k)
    calc
      ((m + k).factorial⁻¹ : ℝ) * ‖X ^ (m + k)‖
          ≤ ((m + k).factorial⁻¹ : ℝ) * ‖X‖ ^ (m + k) := by gcongr
      _ ≤ (m.factorial⁻¹ : ℝ) * ‖X‖ ^ (m + k) := by gcongr
      _ = ‖X‖ ^ k * ((m.factorial⁻¹ : ℝ) * ‖X‖ ^ m) := by
        rw [pow_add]
        ring
  have hs_tail_norm : Summable (fun m : ℕ => ‖((m + k).factorial⁻¹ : ℝ) • X ^ (m + k)‖) :=
    hs_rhs.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  calc
    ‖∑' m : ℕ, ((m + k).factorial⁻¹ : ℝ) • X ^ (m + k)‖
        ≤ ∑' m : ℕ, ‖((m + k).factorial⁻¹ : ℝ) • X ^ (m + k)‖ :=
          norm_tsum_le_tsum_norm hs_tail_norm
    _ ≤ ∑' m : ℕ, ‖X‖ ^ k * ((m.factorial⁻¹ : ℝ) * ‖X‖ ^ m) :=
          Summable.tsum_le_tsum hterm hs_tail_norm hs_rhs
    _ = ‖X‖ ^ k * ∑' m : ℕ, (m.factorial⁻¹ : ℝ) * ‖X‖ ^ m := tsum_mul_left
    _ = ‖X‖ ^ k * Real.exp ‖X‖ := by
      congr 1
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      simp [smul_eq_mul]

private lemma norm_exp_sub_one_add_gen {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] (X : E) :
    ‖exp X - (1 + X)‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  have h := norm_exp_sub_taylor_gen X 2 (by norm_num)
  simpa [Finset.sum_range_succ, Nat.factorial] using h

private lemma norm_exp_sub_quad_gen {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] (X : E) :
    ‖exp X - (1 + X + (2⁻¹ : ℝ) • X ^ 2)‖ ≤ ‖X‖ ^ 3 * Real.exp ‖X‖ := by
  have h := norm_exp_sub_taylor_gen X 3 (by norm_num)
  simpa [Finset.sum_range_succ, Nat.factorial] using h

private lemma taylorWithinEval_Icc_eq_iteratedDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {k : ℕ} (hf : ContDiff ℝ k f) (h : ℝ) :
    taylorWithinEval f k (Icc (0 : ℝ) 1) 0 h =
      ∑ i ∈ Finset.range (k + 1), (i.factorial⁻¹ : ℝ) • (h ^ i • iteratedDeriv i f 0) := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : (i : WithTop ℕ∞) ≤ k := by
    exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [sub_zero, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
    (hf.contDiffAt.of_le hik) (left_mem_Icc.mpr (by norm_num)), smul_smul]

private lemma norm_sub_taylor1_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f0 f1 : E} {M h : ℝ} (hf : ContDiff ℝ 2 f)
    (hf0 : f 0 = f0) (hf1 : HasDerivAt f f1 0)
    (hM : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 2 f (Icc 0 1) y‖ ≤ M)
    (hh : h ∈ Icc (0 : ℝ) 1) :
    ‖f h - (f0 + h • f1)‖ ≤ M * h ^ 2 := by
  have ht := taylor_mean_remainder_bound (n := 1) (by norm_num : (0 : ℝ) ≤ 1)
    hf.contDiffOn hh hM
  rw [taylorWithinEval_Icc_eq_iteratedDeriv (hf.of_le (by norm_num)) h] at ht
  have hsum :
      ∑ i ∈ Finset.range 2, (i.factorial⁻¹ : ℝ) • (h ^ i • iteratedDeriv i f 0) =
        f0 + h • f1 := by
    simp [Finset.sum_range_succ, Nat.factorial, iteratedDeriv_zero, iteratedDeriv_one,
      hf0, hf1.deriv]
  rw [hsum] at ht
  simpa [Nat.factorial] using ht

private lemma norm_sub_taylor2_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f0 f1 f2 : E} {M h : ℝ} (hf : ContDiff ℝ 3 f)
    (hf0 : f 0 = f0) (hf1 : HasDerivAt f f1 0) (hf2 : HasDerivAt (deriv f) f2 0)
    (hM : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 3 f (Icc 0 1) y‖ ≤ M)
    (hh : h ∈ Icc (0 : ℝ) 1) :
    ‖f h - (f0 + h • f1 + (h ^ 2 / 2) • f2)‖ ≤ (M / 2) * h ^ 3 := by
  have ht := taylor_mean_remainder_bound (n := 2) (by norm_num : (0 : ℝ) ≤ 1)
    hf.contDiffOn hh hM
  rw [taylorWithinEval_Icc_eq_iteratedDeriv (hf.of_le (by norm_num)) h] at ht
  have hsum :
      ∑ i ∈ Finset.range 3, (i.factorial⁻¹ : ℝ) • (h ^ i • iteratedDeriv i f 0) =
        f0 + h • f1 + (h ^ 2 / 2) • f2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, one_smul,
      pow_zero, pow_one, iteratedDeriv_zero, iteratedDeriv_succ]
    rw [hf0, hf1.deriv, hf2.deriv, smul_smul, show (2⁻¹ : ℝ) * h ^ 2 = h ^ 2 / 2 by ring]
  rw [hsum] at ht
  refine ht.trans_eq ?_
  simp [Nat.factorial]
  ring

private lemma contDiff_exp_smul_const_gen {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] (A0 : E) (k : ℕ) :
    ContDiff ℝ k (fun s : ℝ => exp (s • A0)) := by
  induction k with
  | zero =>
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 by norm_cast, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun s => (hasDerivAt_exp_smul_const A0 s).continuousAt
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast]
    rw [contDiff_succ_iff_deriv]
    have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ => exp (t • A0)) (exp (s • A0) * A0) s :=
      fun s => hasDerivAt_exp_smul_const A0 s
    refine ⟨fun s => (hd s).differentiableAt, by simp, ?_⟩
    have hfun : deriv (fun t : ℝ => exp (t • A0)) = fun s => exp (s • A0) * A0 :=
      funext fun s => (hd s).deriv
    rw [hfun]
    exact ih.mul contDiff_const

private lemma main_error_bounds {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] (A : ℝ → E → E) (Y : ℝ → E) (t0 : ℝ)
    (hA_cd : ContDiff ℝ 2 (fun p : ℝ × E => A p.1 p.2))
    (hY_deriv : ∀ t, HasDerivAt Y (A t (Y t) * Y t) t) :
    ∃ C δ : ℝ, 0 < δ ∧
      (∀ h, 0 ≤ h → h ≤ δ →
        ‖Y (t0 + h) - exp (h • A t0 (Y t0)) * Y t0‖ ≤ C * h ^ 2 ∧
        ‖Y (t0 + h) - exp (h • A (t0 + h / 2) (exp ((h / 2) • A t0 (Y t0)) * Y t0)) * Y t0‖ ≤
          C * h ^ 3 ∧
        |‖exp (h • A (t0 + h / 2) (exp ((h / 2) • A t0 (Y t0)) * Y t0)) * Y t0 -
            exp (h • A t0 (Y t0)) * Y t0‖ -
          ‖Y (t0 + h) - exp (h • A t0 (Y t0)) * Y t0‖| ≤ C * h ^ 3) ∧
      ∀ tol H : ℝ, 0 < tol → 0 < H → ∃ j : ℕ,
        ‖exp ((H / 2 ^ j) • A (t0 + (H / 2 ^ j) / 2)
              (exp (((H / 2 ^ j) / 2) • A t0 (Y t0)) * Y t0)) * Y t0 -
          exp ((H / 2 ^ j) • A t0 (Y t0)) * Y t0‖ ≤ tol ∧
        ‖Y (t0 + H / 2 ^ j) - exp ((H / 2 ^ j) • A t0 (Y t0)) * Y t0‖ ≤ tol := by
  let Y0 : E := Y t0
  let A0 : E := A t0 Y0
  let F : ℝ × E → E := fun p => A p.1 p.2
  have hY_diff : Differentiable ℝ Y := fun t => (hY_deriv t).differentiableAt
  have hY_deriv_eq : deriv Y = fun t => F (t, Y t) * Y t :=
    funext fun t => (hY_deriv t).deriv
  have hY_cd1 : ContDiff ℝ 1 Y := by
    rw [contDiff_one_iff_deriv]
    exact ⟨hY_diff, by
      rw [hY_deriv_eq]
      exact (hA_cd.continuous.comp (continuous_id.prodMk hY_diff.continuous)).mul hY_diff.continuous⟩
  have hY_cd2 : ContDiff ℝ 2 Y := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨hY_diff, by simp, ?_⟩
    rw [hY_deriv_eq]
    exact ((hA_cd.of_le (by norm_num)).comp (contDiff_id.prodMk hY_cd1)).mul hY_cd1
  have hY_cd3 : ContDiff ℝ 3 Y := by
    rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨hY_diff, by simp, ?_⟩
    rw [hY_deriv_eq]
    exact (hA_cd.comp (contDiff_id.prodMk hY_cd2)).mul hY_cd2
  let g : ℝ → E := fun h => Y (t0 + h)
  have hg_cd3 : ContDiff ℝ 3 g := hY_cd3.comp (contDiff_const.add contDiff_id)
  have hg_cd2 : ContDiff ℝ 2 g := hg_cd3.of_le (by norm_num)
  let L : ℝ × E →L[ℝ] E := fderiv ℝ F (t0, Y0)
  have hF_fderiv : HasFDerivAt F L (t0, Y0) :=
    (hA_cd.differentiable (by norm_num) (t0, Y0)).hasFDerivAt
  let dA0 : E := L (1, A0 * Y0)
  have hg_deriv : ∀ h : ℝ, HasDerivAt g (F (t0 + h, g h) * g h) h := by
    intro h
    have ht : HasDerivAt (fun s : ℝ => t0 + s) 1 h := (hasDerivAt_id h).const_add t0
    have hd := HasDerivAt.scomp h (hY_deriv (t0 + h)) ht
    rw [one_smul] at hd
    exact hd
  have hg_deriv0_at : HasDerivAt g (A0 * Y0) 0 := by
    simpa [g, F, A0, Y0] using hg_deriv 0
  have hg_deriv2_at : HasDerivAt (deriv g) ((dA0 + A0 ^ 2) * Y0) 0 := by
    have h1 : deriv g = fun h => F (t0 + h, g h) * g h := funext fun h => (hg_deriv h).deriv
    rw [h1]
    have hpair : HasDerivAt (fun h : ℝ => (t0 + h, g h)) (1, A0 * Y0) 0 :=
      ((hasDerivAt_id 0).const_add t0).prodMk hg_deriv0_at
    have hF0 : HasFDerivAt F L (t0 + (0 : ℝ), g 0) := by
      simpa [g, Y0] using hF_fderiv
    have hf : HasDerivAt (F ∘ fun h : ℝ => (t0 + h, g h)) dA0 0 :=
      hF0.comp_hasDerivAt 0 hpair
    have hmul : HasDerivAt (fun h : ℝ => F (t0 + h, g h) * g h)
        (dA0 * g 0 + F (t0 + (0 : ℝ), g 0) * (A0 * Y0)) 0 :=
      hf.mul hg_deriv0_at
    have hval : dA0 * g 0 + F (t0 + (0 : ℝ), g 0) * (A0 * Y0) = (dA0 + A0 ^ 2) * Y0 := by
      simp [g, F, A0, Y0, pow_two, mul_assoc, add_mul]
    rw [hval] at hmul
    exact hmul
  let halfE : ℝ → E := fun h => exp ((h / 2) • A0) * Y0
  let B : ℝ → E := fun h => A (t0 + h / 2) (halfE h)
  have hhalf_cd2 : ContDiff ℝ 2 halfE := by
    have he : ContDiff ℝ 2 (fun h : ℝ => exp ((h / 2) • A0)) :=
      (contDiff_exp_smul_const_gen A0 2).comp (contDiff_id.div_const 2)
    exact he.mul contDiff_const
  have hB_cd2 : ContDiff ℝ 2 B :=
    hA_cd.comp ((contDiff_const.add (contDiff_id.div_const 2)).prodMk hhalf_cd2)
  have hB0 : B 0 = A0 := by
    simp [B, halfE, A0, Y0, NormedSpace.exp_zero]
  have hB_deriv0_at : HasDerivAt B ((2⁻¹ : ℝ) • dA0) 0 := by
    have h1 : HasDerivAt (fun h : ℝ => t0 + h / 2) (2⁻¹ : ℝ) 0 := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id (0 : ℝ)).div_const 2).const_add t0
    have hexp_h : HasDerivAt (fun h : ℝ => exp ((h / 2) • A0)) ((2⁻¹ : ℝ) • A0) 0 := by
      have hd := hasDerivAt_exp_smul_const ((2⁻¹ : ℝ) • A0) (0 : ℝ)
      have hfun : (fun h : ℝ => exp (h • ((2⁻¹ : ℝ) • A0))) = fun h : ℝ => exp ((h / 2) • A0) := by
        funext h
        congr 1
        rw [smul_smul, div_eq_mul_inv]
      rw [hfun] at hd
      simpa [NormedSpace.exp_zero] using hd
    have hhalf_d : HasDerivAt halfE ((2⁻¹ : ℝ) • (A0 * Y0)) 0 := by
      simpa [halfE] using hexp_h.mul_const Y0
    have hpair : HasDerivAt (fun h : ℝ => (t0 + h / 2, halfE h))
        ((2⁻¹ : ℝ), (2⁻¹ : ℝ) • (A0 * Y0)) 0 :=
      h1.prodMk hhalf_d
    have hF' : HasFDerivAt F L (t0 + (0 : ℝ) / 2, halfE 0) := by
      simpa [halfE, A0, Y0, NormedSpace.exp_zero] using hF_fderiv
    have hBd := hF'.comp_hasDerivAt 0 hpair
    have heq : L ((2⁻¹ : ℝ), (2⁻¹ : ℝ) • (A0 * Y0)) = (2⁻¹ : ℝ) • dA0 := by
      dsimp [dA0]
      rw [← map_smul]; congr 1; simp [Prod.smul_mk]
    rw [heq] at hBd
    exact hBd
  have hIcc : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨Mg2, hMg2⟩ := hIcc.exists_bound_of_continuousOn
    ((hg_cd3.continuous_iteratedDeriv 2 (by norm_num)).continuousOn)
  obtain ⟨Mg3, hMg3⟩ := hIcc.exists_bound_of_continuousOn
    ((hg_cd3.continuous_iteratedDeriv 3 (by norm_num)).continuousOn)
  obtain ⟨MB, hMB⟩ := hIcc.exists_bound_of_continuousOn hB_cd2.continuous.continuousOn
  obtain ⟨MB1, hMB1⟩ := hIcc.exists_bound_of_continuousOn
    ((hB_cd2.continuous_deriv (by norm_num)).continuousOn)
  obtain ⟨MB2, hMB2⟩ := hIcc.exists_bound_of_continuousOn
    ((hB_cd2.continuous_iteratedDeriv 2 (by norm_num)).continuousOn)
  let M0 : ℝ := max 0 (max Mg2 (max Mg3 (max MB (max MB1 MB2))))
  have hM0_nn : 0 ≤ M0 := le_max_left _ _
  have hMg2_le : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 2 g (Icc 0 1) y‖ ≤ M0 := by
    intro y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      (hg_cd3.contDiffAt.of_le (by norm_num)) hy]
    exact (hMg2 y hy).trans (by dsimp [M0]; exact le_trans (le_max_left _ _) (le_max_right _ _))
  have hMg3_le : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 3 g (Icc 0 1) y‖ ≤ M0 := by
    intro y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      hg_cd3.contDiffAt hy]
    exact (hMg3 y hy).trans (by dsimp [M0]; grind)
  have hMB_le : ∀ y ∈ Icc (0 : ℝ) 1, ‖B y‖ ≤ M0 := by
    intro y hy
    exact (hMB y hy).trans (by dsimp [M0]; grind)
  have hMB1_le : ∀ y ∈ Icc (0 : ℝ) 1, ‖deriv B y‖ ≤ M0 := by
    intro y hy
    exact (hMB1 y hy).trans (by dsimp [M0]; grind)
  have hMB2_le : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 2 B (Icc 0 1) y‖ ≤ M0 := by
    intro y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      hB_cd2.contDiffAt hy]
    exact (hMB2 y hy).trans (by dsimp [M0]; grind)
  let C_low : ℝ := M0 + ‖A0‖ ^ 2 * Real.exp ‖A0‖ * ‖Y0‖
  let C_high : ℝ :=
    M0 / 2 + (M0 ^ 3 * Real.exp M0 + M0 + (2⁻¹ : ℝ) * (M0 * (M0 + ‖A0‖))) * ‖Y0‖
  let C : ℝ := max C_low C_high
  have hC_nn : 0 ≤ C := by
    refine le_trans ?_ (le_max_left C_low C_high)
    dsimp [C_low]
    positivity
  have hbounds : ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      ‖Y (t0 + h) - exp (h • A t0 (Y t0)) * Y t0‖ ≤ C * h ^ 2 ∧
      ‖Y (t0 + h) - exp (h • A (t0 + h / 2) (exp ((h / 2) • A t0 (Y t0)) * Y t0)) * Y t0‖ ≤
        C * h ^ 3 ∧
      |‖exp (h • A (t0 + h / 2) (exp ((h / 2) • A t0 (Y t0)) * Y t0)) * Y t0 -
          exp (h • A t0 (Y t0)) * Y t0‖ -
        ‖Y (t0 + h) - exp (h • A t0 (Y t0)) * Y t0‖| ≤ C * h ^ 3 := by
    intro h hh0 hh1
    have hh_mem : h ∈ Icc (0 : ℝ) 1 := ⟨hh0, hh1⟩
    have hg_t1 : ‖g h - (Y0 + h • (A0 * Y0))‖ ≤ M0 * h ^ 2 :=
      norm_sub_taylor1_le hg_cd2 (by simp [g, Y0]) hg_deriv0_at hMg2_le hh_mem
    have hlow_t1 : ‖exp (h • A0) * Y0 - (Y0 + h • (A0 * Y0))‖ ≤
        ‖A0‖ ^ 2 * Real.exp ‖A0‖ * ‖Y0‖ * h ^ 2 := by
      have hdiff : exp (h • A0) * Y0 - (Y0 + h • (A0 * Y0)) =
          (exp (h • A0) - (1 + h • A0)) * Y0 := by
        simp [sub_mul, add_mul]
      rw [hdiff]
      have hn : ‖h • A0‖ = h * ‖A0‖ := by rw [norm_smul, Real.norm_of_nonneg hh0]
      have hexp_le : Real.exp (h * ‖A0‖) ≤ Real.exp ‖A0‖ := by
        apply Real.exp_le_exp.mpr
        nlinarith [norm_nonneg A0]
      calc
        ‖(exp (h • A0) - (1 + h • A0)) * Y0‖
            ≤ ‖exp (h • A0) - (1 + h • A0)‖ * ‖Y0‖ := norm_mul_le _ _
        _ ≤ (‖h • A0‖ ^ 2 * Real.exp ‖h • A0‖) * ‖Y0‖ := by
              gcongr
              exact norm_exp_sub_one_add_gen (h • A0)
        _ = (h ^ 2 * ‖A0‖ ^ 2 * Real.exp (h * ‖A0‖)) * ‖Y0‖ := by rw [hn]; ring
        _ ≤ (h ^ 2 * ‖A0‖ ^ 2 * Real.exp ‖A0‖) * ‖Y0‖ := by gcongr
        _ = ‖A0‖ ^ 2 * Real.exp ‖A0‖ * ‖Y0‖ * h ^ 2 := by ring
    have hlow_err : ‖Y (t0 + h) - exp (h • A t0 (Y t0)) * Y t0‖ ≤ C * h ^ 2 := by
      calc
        ‖g h - exp (h • A0) * Y0‖
            = ‖(g h - (Y0 + h • (A0 * Y0))) - (exp (h • A0) * Y0 - (Y0 + h • (A0 * Y0)))‖ := by
              abel_nf
        _ ≤ ‖g h - (Y0 + h • (A0 * Y0))‖ + ‖exp (h • A0) * Y0 - (Y0 + h • (A0 * Y0))‖ :=
              norm_sub_le _ _
        _ ≤ M0 * h ^ 2 + ‖A0‖ ^ 2 * Real.exp ‖A0‖ * ‖Y0‖ * h ^ 2 := by gcongr
        _ = C_low * h ^ 2 := by dsimp [C_low]; ring
        _ ≤ C * h ^ 2 := by gcongr; exact le_max_left _ _
    have hg_t2 : ‖g h - (Y0 + h • (A0 * Y0) + (h ^ 2 / 2) • ((dA0 + A0 ^ 2) * Y0))‖ ≤
        (M0 / 2) * h ^ 3 :=
      norm_sub_taylor2_le hg_cd3 (by simp [g, Y0]) hg_deriv0_at hg_deriv2_at hMg3_le hh_mem
    have hB_t1 : ‖B h - (A0 + h • ((2⁻¹ : ℝ) • dA0))‖ ≤ M0 * h ^ 2 :=
      norm_sub_taylor1_le hB_cd2 hB0 hB_deriv0_at hMB2_le hh_mem
    have hB_lip : ‖B h - A0‖ ≤ M0 * h := by
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (0 : ℝ) 1)
        (fun x _ => hB_cd2.differentiable (by norm_num) x) hMB1_le
        (convex_Icc 0 1) (left_mem_Icc.mpr (by norm_num)) hh_mem
      simpa [hB0, Real.norm_of_nonneg hh0] using hmv
    let Mh : E := h • B h
    let Ph : E := h • A0 + (h ^ 2 / 2) • dA0
    have hMh_norm : ‖Mh‖ ≤ M0 * h := by
      rw [show ‖Mh‖ = h * ‖B h‖ by simp [Mh, norm_smul, Real.norm_of_nonneg hh0]]
      calc
        h * ‖B h‖ ≤ h * M0 := by gcongr; exact hMB_le h hh_mem
        _ = M0 * h := mul_comm _ _
    have hMh_sub_Ph : ‖Mh - Ph‖ ≤ M0 * h ^ 3 := by
      have heq : Mh - Ph = h • (B h - (A0 + h • ((2⁻¹ : ℝ) • dA0))) := by
        dsimp [Mh, Ph]
        rw [smul_sub, smul_add, smul_smul, smul_smul]
        congr 1; congr 1; congr 1; ring
      rw [heq, norm_smul, Real.norm_of_nonneg hh0]
      calc
        h * ‖B h - (A0 + h • ((2⁻¹ : ℝ) • dA0))‖ ≤ h * (M0 * h ^ 2) := by gcongr
        _ = M0 * h ^ 3 := by ring
    have hMh_sq_sub : ‖Mh ^ 2 - (h • A0) ^ 2‖ ≤ M0 * (M0 + ‖A0‖) * h ^ 3 := by
      have heq : Mh ^ 2 - (h • A0) ^ 2 =
          (Mh - h • A0) * Mh + (h • A0) * (Mh - h • A0) := by
        simp [pow_two, sub_mul, mul_sub]
      have hdiff_lin : ‖Mh - h • A0‖ ≤ M0 * h ^ 2 := by
        rw [show Mh - h • A0 = h • (B h - A0) by dsimp [Mh]; rw [smul_sub],
          norm_smul, Real.norm_of_nonneg hh0]
        calc
          h * ‖B h - A0‖ ≤ h * (M0 * h) := by gcongr
          _ = M0 * h ^ 2 := by ring
      have hA0h : ‖h • A0‖ = ‖A0‖ * h := by
        rw [norm_smul, Real.norm_of_nonneg hh0, mul_comm]
      rw [heq]
      calc
        ‖(Mh - h • A0) * Mh + (h • A0) * (Mh - h • A0)‖
            ≤ ‖(Mh - h • A0) * Mh‖ + ‖(h • A0) * (Mh - h • A0)‖ := norm_add_le _ _
        _ ≤ ‖Mh - h • A0‖ * ‖Mh‖ + ‖h • A0‖ * ‖Mh - h • A0‖ := by gcongr <;> exact norm_mul_le _ _
        _ ≤ (M0 * h ^ 2) * (M0 * h) + (‖A0‖ * h) * (M0 * h ^ 2) := by rw [hA0h]; gcongr
        _ = M0 * (M0 + ‖A0‖) * h ^ 3 := by ring
    have hhigh_t2 :
        ‖exp Mh * Y0 - (Y0 + h • (A0 * Y0) + (h ^ 2 / 2) • ((dA0 + A0 ^ 2) * Y0))‖ ≤
          (M0 ^ 3 * Real.exp M0 + M0 + (2⁻¹ : ℝ) * (M0 * (M0 + ‖A0‖))) * ‖Y0‖ * h ^ 3 := by
      have hpoly :
          1 + Ph + (2⁻¹ : ℝ) • (h • A0) ^ 2 =
            1 + h • A0 + (h ^ 2 / 2) • (dA0 + A0 ^ 2) := by
        dsimp [Ph]
        rw [smul_pow, smul_smul, smul_add, show (2⁻¹ : ℝ) * h ^ 2 = h ^ 2 / 2 by ring]
        abel
      have hdiff :
          exp Mh * Y0 - (Y0 + h • (A0 * Y0) + (h ^ 2 / 2) • ((dA0 + A0 ^ 2) * Y0)) =
            ((exp Mh - (1 + Mh + (2⁻¹ : ℝ) • Mh ^ 2)) +
              (Mh - Ph) +
              (2⁻¹ : ℝ) • (Mh ^ 2 - (h • A0) ^ 2)) * Y0 := by
        have hrhs :
            (exp Mh - (1 + Mh + (2⁻¹ : ℝ) • Mh ^ 2)) +
              (Mh - Ph) +
              (2⁻¹ : ℝ) • (Mh ^ 2 - (h • A0) ^ 2) =
            exp Mh - (1 + Ph + (2⁻¹ : ℝ) • (h • A0) ^ 2) := by
          rw [smul_sub]
          abel
        rw [hrhs, hpoly]
        simp [sub_mul, add_mul]
      have h1 : ‖exp Mh - (1 + Mh + (2⁻¹ : ℝ) • Mh ^ 2)‖ ≤ M0 ^ 3 * Real.exp M0 * h ^ 3 := by
        have hMh_le_M0 : ‖Mh‖ ≤ M0 := hMh_norm.trans (by nlinarith)
        calc
          ‖exp Mh - (1 + Mh + (2⁻¹ : ℝ) • Mh ^ 2)‖
              ≤ ‖Mh‖ ^ 3 * Real.exp ‖Mh‖ := norm_exp_sub_quad_gen Mh
          _ ≤ (M0 * h) ^ 3 * Real.exp M0 := by gcongr
          _ = M0 ^ 3 * Real.exp M0 * h ^ 3 := by ring
      have h3 : ‖(2⁻¹ : ℝ) • (Mh ^ 2 - (h • A0) ^ 2)‖ ≤
          (2⁻¹ : ℝ) * (M0 * (M0 + ‖A0‖)) * h ^ 3 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        calc
          (2⁻¹ : ℝ) * ‖Mh ^ 2 - (h • A0) ^ 2‖
              ≤ (2⁻¹ : ℝ) * (M0 * (M0 + ‖A0‖) * h ^ 3) := by gcongr
          _ = (2⁻¹ : ℝ) * (M0 * (M0 + ‖A0‖)) * h ^ 3 := by ring
      rw [hdiff]
      calc
        ‖((exp Mh - (1 + Mh + (2⁻¹ : ℝ) • Mh ^ 2)) + (Mh - Ph) +
            (2⁻¹ : ℝ) • (Mh ^ 2 - (h • A0) ^ 2)) * Y0‖
            ≤ ‖(exp Mh - (1 + Mh + (2⁻¹ : ℝ) • Mh ^ 2)) + (Mh - Ph) +
                (2⁻¹ : ℝ) • (Mh ^ 2 - (h • A0) ^ 2)‖ * ‖Y0‖ := norm_mul_le _ _
        _ ≤ (‖exp Mh - (1 + Mh + (2⁻¹ : ℝ) • Mh ^ 2)‖ + ‖Mh - Ph‖ +
                ‖(2⁻¹ : ℝ) • (Mh ^ 2 - (h • A0) ^ 2)‖) * ‖Y0‖ := by
              gcongr
              exact (norm_add_le _ _).trans
                (by linarith [norm_add_le (exp Mh - (1 + Mh + (2⁻¹ : ℝ) • Mh ^ 2)) (Mh - Ph)])
        _ ≤ (M0 ^ 3 * Real.exp M0 * h ^ 3 + M0 * h ^ 3 +
                (2⁻¹ : ℝ) * (M0 * (M0 + ‖A0‖)) * h ^ 3) * ‖Y0‖ := by gcongr
        _ = (M0 ^ 3 * Real.exp M0 + M0 + (2⁻¹ : ℝ) * (M0 * (M0 + ‖A0‖))) * ‖Y0‖ * h ^ 3 := by
              ring
    have hhigh_err :
        ‖Y (t0 + h) - exp (h • A (t0 + h / 2) (exp ((h / 2) • A t0 (Y t0)) * Y t0)) * Y t0‖ ≤
          C * h ^ 3 := by
      calc
        ‖g h - exp Mh * Y0‖
            = ‖(g h - (Y0 + h • (A0 * Y0) + (h ^ 2 / 2) • ((dA0 + A0 ^ 2) * Y0))) -
                (exp Mh * Y0 - (Y0 + h • (A0 * Y0) + (h ^ 2 / 2) • ((dA0 + A0 ^ 2) * Y0)))‖ := by
              abel_nf
        _ ≤ ‖g h - (Y0 + h • (A0 * Y0) + (h ^ 2 / 2) • ((dA0 + A0 ^ 2) * Y0))‖ +
            ‖exp Mh * Y0 - (Y0 + h • (A0 * Y0) + (h ^ 2 / 2) • ((dA0 + A0 ^ 2) * Y0))‖ :=
              norm_sub_le _ _
        _ ≤ (M0 / 2) * h ^ 3 +
            (M0 ^ 3 * Real.exp M0 + M0 + (2⁻¹ : ℝ) * (M0 * (M0 + ‖A0‖))) * ‖Y0‖ * h ^ 3 := by
              gcongr
        _ = C_high * h ^ 3 := by dsimp [C_high]; ring
        _ ≤ C * h ^ 3 := by gcongr; exact le_max_right _ _
    have hdiff_est :
        |‖exp (h • A (t0 + h / 2) (exp ((h / 2) • A t0 (Y t0)) * Y t0)) * Y t0 -
            exp (h • A t0 (Y t0)) * Y t0‖ -
          ‖Y (t0 + h) - exp (h • A t0 (Y t0)) * Y t0‖| ≤ C * h ^ 3 := by
      calc
        |‖exp Mh * Y0 - exp (h • A0) * Y0‖ - ‖g h - exp (h • A0) * Y0‖|
            ≤ ‖(exp Mh * Y0 - exp (h • A0) * Y0) - (g h - exp (h • A0) * Y0)‖ :=
              abs_norm_sub_norm_le _ _
        _ = ‖g h - exp Mh * Y0‖ := by
              rw [show (exp Mh * Y0 - exp (h • A0) * Y0) - (g h - exp (h • A0) * Y0) =
                  -(g h - exp Mh * Y0) by abel, norm_neg]
        _ ≤ C * h ^ 3 := hhigh_err
    exact ⟨hlow_err, hhigh_err, hdiff_est⟩
  refine ⟨C, 1, by norm_num, hbounds, ?_⟩
  intro tol H htol hH
  let ε : ℝ := min 1 (tol / (2 * (C + 1)))
  have hε_pos : 0 < ε := by
    apply lt_min (by norm_num)
    positivity
  obtain ⟨j, hj⟩ :=
    exists_pow_lt_of_lt_one (show 0 < ε / H by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨j, ?_⟩
  let h : ℝ := H / 2 ^ j
  have hh_pos : 0 < h := by positivity
  have hh_lt_ε : h < ε := by
    have : h = H * (1 / 2 : ℝ) ^ j := by dsimp [h]; rw [one_div_pow]; ring
    rw [this]
    have := mul_lt_mul_of_pos_left hj hH
    rwa [mul_div_cancel₀ _ hH.ne'] at this
  have hh_le_1 : h ≤ 1 := (hh_lt_ε.le).trans (min_le_left _ _)
  have hh_le_tol : h ≤ tol / (2 * (C + 1)) := (hh_lt_ε.le).trans (min_le_right _ _)
  obtain ⟨hlow, hhigh, _⟩ := hbounds h hh_pos.le hh_le_1
  have hh2_le_h : h ^ 2 ≤ h := by
    calc
      h ^ 2 = h * h := pow_two h
      _ ≤ 1 * h := mul_le_mul_of_nonneg_right hh_le_1 hh_pos.le
      _ = h := one_mul h
  have hh3_le_h : h ^ 3 ≤ h := by
    calc
      h ^ 3 = h * h ^ 2 := by ring
      _ ≤ 1 * h := mul_le_mul hh_le_1 hh2_le_h (sq_nonneg h) (by norm_num)
      _ = h := one_mul h
  have hCh_le : 2 * C * h ≤ tol := by
    have h2pos : 0 < 2 * (C + 1) := by linarith
    have h1 : 2 * (C + 1) * h ≤ tol := by
      have := mul_le_mul_of_nonneg_left hh_le_tol h2pos.le
      rwa [mul_div_cancel₀ _ h2pos.ne'] at this
    calc
      2 * C * h ≤ 2 * (C + 1) * h := by
        apply mul_le_mul_of_nonneg_right _ hh_pos.le
        linarith
      _ ≤ tol := h1
  have hlow_tol : ‖Y (t0 + h) - exp (h • A t0 (Y t0)) * Y t0‖ ≤ tol := by
    calc
      ‖Y (t0 + h) - exp (h • A t0 (Y t0)) * Y t0‖ ≤ C * h ^ 2 := hlow
      _ ≤ C * h := mul_le_mul_of_nonneg_left hh2_le_h hC_nn
      _ ≤ 2 * C * h := by
        have : 0 ≤ C * h := mul_nonneg hC_nn hh_pos.le
        linarith
      _ ≤ tol := hCh_le
  have hest_tol :
      ‖exp (h • A (t0 + h / 2) (exp ((h / 2) • A t0 (Y t0)) * Y t0)) * Y t0 -
        exp (h • A t0 (Y t0)) * Y t0‖ ≤ tol := by
    calc
      ‖exp (h • A (t0 + h / 2) (exp ((h / 2) • A t0 (Y t0)) * Y t0)) * Y t0 -
          exp (h • A t0 (Y t0)) * Y t0‖
          = ‖(Y (t0 + h) - exp (h • A t0 (Y t0)) * Y t0) -
              (Y (t0 + h) - exp (h • A (t0 + h / 2) (exp ((h / 2) • A t0 (Y t0)) * Y t0)) * Y t0)‖ := by
            abel_nf
      _ ≤ ‖Y (t0 + h) - exp (h • A t0 (Y t0)) * Y t0‖ +
            ‖Y (t0 + h) - exp (h • A (t0 + h / 2) (exp ((h / 2) • A t0 (Y t0)) * Y t0)) * Y t0‖ :=
            norm_sub_le _ _
      _ ≤ C * h ^ 2 + C * h ^ 3 := add_le_add hlow hhigh
      _ ≤ C * h + C * h :=
            add_le_add (mul_le_mul_of_nonneg_left hh2_le_h hC_nn)
              (mul_le_mul_of_nonneg_left hh3_le_h hC_nn)
      _ = 2 * C * h := by ring
      _ ≤ tol := hCh_le
  exact ⟨hest_tol, hlow_tol⟩

private theorem main_proof : type_of% @OMA.S_mo_88620.main := by
  intro n A Y t0 hA_cd hA_su hY_deriv hY0
  have hpart1 : ∀ h : ℝ,
      low A t0 (Y t0) h ∈ SU n ∧ half A t0 (Y t0) h ∈ SU n ∧ high A t0 (Y t0) h ∈ SU n := by
    intro h
    have hA0 : A t0 (Y t0) ∈ su n := hA_su t0 (Y t0) hY0
    have hlow : low A t0 (Y t0) h ∈ SU n :=
      mul_mem_SU (exp_mem_SU (smul_mem_su h hA0)) hY0
    have hhalf : half A t0 (Y t0) h ∈ SU n :=
      mul_mem_SU (exp_mem_SU (smul_mem_su (h / 2) hA0)) hY0
    have hhigh : high A t0 (Y t0) h ∈ SU n :=
      mul_mem_SU (exp_mem_SU (smul_mem_su h (hA_su (t0 + h / 2) _ hhalf))) hY0
    exact ⟨hlow, hhalf, hhigh⟩
  have hY_deriv' : ∀ t,
      @HasDerivAt ℝ _ (Mat n) (matNormedRing (n := n)).toAddCommGroup
        (matNormedAlgebra (n := n)).toModule
        (matNormedRing (n := n)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _
        Y (A t (Y t) * Y t) t :=
    fun t => hasDerivAt_of_top_eq (linfty_top_eq n).symm (hY_deriv t)
  exact ⟨hpart1, main_error_bounds (E := Mat n) A Y t0 hA_cd hY_deriv'⟩

end OMA.P_mo_88620

theorem OMA.solution : type_of% @OMA.S_mo_88620.main :=
  OMA.P_mo_88620.main_proof
