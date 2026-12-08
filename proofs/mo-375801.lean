import OMAStatements.S_mo_375801

open OMA.S_mo_375801
open scoped Matrix

namespace OMA.P_mo_375801

variable {g : ℕ}

/-- Upper-triangular coordinate index for `(i, j)`. -/
def symIdx (i j : Fin g) : CoordIndex g :=
  Sum.inl ⟨(min i j, max i j), le_trans (min_le_left i j) (le_max_left i j)⟩

lemma symIdx_comm (i j : Fin g) : symIdx i j = symIdx j i := by
  simp [symIdx, min_comm, max_comm]

lemma imagZ_apply (p : Coordinates g) (i j : Fin g) :
    imagZ p i j = (p (symIdx i j)).im := rfl

lemma imagZ_isSymm (p : Coordinates g) : (imagZ p).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, imagZ_apply, symIdx_comm]

lemma imagZ_add (p q : Coordinates g) : imagZ (p + q) = imagZ p + imagZ q := by
  ext i j
  simp [imagZ_apply]

lemma imagZ_sub (p q : Coordinates g) : imagZ (p - q) = imagZ p - imagZ q := by
  ext i j
  simp [imagZ_apply]

lemma imagZ_smul (c : ℝ) (p : Coordinates g) : imagZ (c • p) = c • imagZ p := by
  ext i j
  simp [imagZ_apply]

/-- Imaginary part of the fiber coordinates. -/
def imagW (p : Coordinates g) : Fin g → ℝ :=
  fun i => (p (Sum.inr i)).im

lemma imagW_apply (p : Coordinates g) (i : Fin g) :
    imagW p i = (p (Sum.inr i)).im := rfl

/-- Complex symmetric matrix associated to a coordinate vector. -/
def zMat (u : Coordinates g) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun i j => u (symIdx i j)

lemma zMat_apply (u : Coordinates g) (i j : Fin g) :
    zMat u i j = u (symIdx i j) := rfl

lemma zMat_isSymm (u : Coordinates g) : (zMat u).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, zMat_apply, symIdx_comm]

/-- Entrywise conjugate of `zMat u`. -/
def zMatConj (u : Coordinates g) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun i j => star (u (symIdx i j))

lemma zMatConj_apply (u : Coordinates g) (i j : Fin g) :
    zMatConj u i j = star (u (symIdx i j)) := rfl

lemma zMatConj_isSymm (u : Coordinates g) : (zMatConj u).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, zMatConj_apply, symIdx_comm]

/-- Complex fiber vector associated to a coordinate vector. -/
def wVec (u : Coordinates g) : Fin g → ℂ :=
  fun i => u (Sum.inr i)

/-- Entrywise conjugate of `wVec u`. -/
def wVecConj (u : Coordinates g) : Fin g → ℂ :=
  fun i => star (u (Sum.inr i))

/-- Entrywise real-to-complex cast of a real matrix. -/
def matC (M : Matrix (Fin g) (Fin g) ℝ) : Matrix (Fin g) (Fin g) ℂ :=
  M.map Complex.ofReal

/-- Entrywise real-to-complex cast of a real vector. -/
def vecC (v : Fin g → ℝ) : Fin g → ℂ :=
  fun i => Complex.ofReal (v i)

lemma matC_isSymm {M : Matrix (Fin g) (Fin g) ℝ} (hM : M.IsSymm) :
    (matC M).IsSymm := by
  ext i j
  simpa [matC, Matrix.transpose_apply] using congrArg Complex.ofReal (congrFun (congrFun hM i) j)

lemma matC_mul (A B : Matrix (Fin g) (Fin g) ℝ) :
    matC (A * B) = matC A * matC B := by
  ext i j
  simp [matC, Matrix.mul_apply]

lemma matC_one : matC (1 : Matrix (Fin g) (Fin g) ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [matC, Matrix.one_apply, h]

lemma matC_mulVec (A : Matrix (Fin g) (Fin g) ℝ) (v : Fin g → ℝ) :
    matC A *ᵥ vecC v = vecC (A *ᵥ v) := by
  ext i
  simp [matC, vecC, Matrix.mulVec, dotProduct]

lemma im_sub_I_mul_im_I_smul (z : ℂ) :
    (z.im : ℂ) - Complex.I * ((Complex.I * z).im : ℂ) = -Complex.I * z := by
  apply Complex.ext <;> simp

lemma im_add_I_mul_im_I_smul (z : ℂ) :
    (z.im : ℂ) + Complex.I * ((Complex.I * z).im : ℂ) = Complex.I * star z := by
  apply Complex.ext <;> simp

lemma imagZ_hol_comb (u : Coordinates g) (i j : Fin g) :
    (imagZ u i j : ℂ) - Complex.I * (imagZ (Complex.I • u) i j : ℂ) =
      -Complex.I * zMat u i j := by
  simpa [imagZ_apply, zMat_apply] using im_sub_I_mul_im_I_smul (u (symIdx i j))

lemma imagZ_anti_comb (u : Coordinates g) (i j : Fin g) :
    (imagZ u i j : ℂ) + Complex.I * (imagZ (Complex.I • u) i j : ℂ) =
      Complex.I * zMatConj u i j := by
  simpa [imagZ_apply, zMatConj_apply] using im_add_I_mul_im_I_smul (u (symIdx i j))

lemma imagW_hol_comb (u : Coordinates g) (i : Fin g) :
    (imagW u i : ℂ) - Complex.I * (imagW (Complex.I • u) i : ℂ) =
      -Complex.I * wVec u i := by
  simpa [imagW_apply, wVec] using im_sub_I_mul_im_I_smul (u (Sum.inr i))

lemma imagW_anti_comb (u : Coordinates g) (i : Fin g) :
    (imagW u i : ℂ) + Complex.I * (imagW (Complex.I • u) i : ℂ) =
      Complex.I * wVecConj u i := by
  simpa [imagW_apply, wVecConj] using im_add_I_mul_im_I_smul (u (Sum.inr i))

/-- Continuous linear map extracting the imaginary part of a coordinate. -/
noncomputable def imCoordCLM (k : CoordIndex g) : Coordinates g →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) k)

lemma imCoordCLM_apply (k : CoordIndex g) (p : Coordinates g) :
    imCoordCLM k p = (p k).im := rfl

lemma hasFDerivAt_imagZ_entry (i j : Fin g) (p : Coordinates g) :
    HasFDerivAt (fun q : Coordinates g => imagZ q i j) (imCoordCLM (symIdx i j)) p :=
  (imCoordCLM (symIdx i j)).hasFDerivAt

lemma hasFDerivAt_imagW_entry (i : Fin g) (p : Coordinates g) :
    HasFDerivAt (fun q : Coordinates g => imagW q i) (imCoordCLM (Sum.inr i)) p :=
  (imCoordCLM (Sum.inr i)).hasFDerivAt

lemma continuous_imagZ_entry (i j : Fin g) :
    Continuous (fun q : Coordinates g => imagZ q i j) :=
  (imCoordCLM (symIdx i j)).continuous

lemma continuous_det_imagZ :
    Continuous (fun q : Coordinates g => (imagZ q).det) := by
  have h : (fun q : Coordinates g => (imagZ q).det) =
      fun q => ∑ σ : Equiv.Perm (Fin g), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin g, imagZ q (σ i) i := by
    funext q
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [h]
  refine continuous_finset_sum _ fun σ _ => continuous_const.mul ?_
  exact continuous_finset_prod _ fun i _ => continuous_imagZ_entry (σ i) i

lemma continuous_adjugate_imagZ_entry (i j : Fin g) :
    Continuous (fun q : Coordinates g => (imagZ q).adjugate i j) := by
  have h : (fun q : Coordinates g => (imagZ q).adjugate i j) =
      fun q => ((imagZ q).updateRow j (Pi.single i 1)).det := by
    funext q
    rw [Matrix.adjugate_apply]
  rw [h]
  have hdet : (fun q : Coordinates g => ((imagZ q).updateRow j (Pi.single i 1)).det) =
      fun q => ∑ σ : Equiv.Perm (Fin g), (Equiv.Perm.sign σ : ℝ) *
        ∏ k : Fin g, ((imagZ q).updateRow j (Pi.single i 1)) (σ k) k := by
    funext q
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine continuous_finset_sum _ fun σ _ => continuous_const.mul ?_
  refine continuous_finset_prod _ fun k _ => ?_
  by_cases hk : σ k = j
  · simp [Matrix.updateRow_apply, hk]
    exact continuous_const
  · simp [Matrix.updateRow_apply, hk]
    exact continuous_imagZ_entry (σ k) k

lemma continuousAt_inv_imagZ_entry {p : Coordinates g} (hp : (imagZ p).det ≠ 0) (i j : Fin g) :
    ContinuousAt (fun q : Coordinates g => (imagZ q)⁻¹ i j) p := by
  have h : (fun q : Coordinates g => (imagZ q)⁻¹ i j) =
      fun q => (imagZ q).det⁻¹ * (imagZ q).adjugate i j := by
    funext q
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  exact (continuous_det_imagZ.continuousAt.inv₀ hp).mul
    (continuous_adjugate_imagZ_entry i j).continuousAt

/-- Derivative of `q ↦ (imagZ q)⁻¹ i j` at `p` where `det (imagZ p) ≠ 0`. -/
noncomputable def invEntryDerivCLM (p : Coordinates g) (i j : Fin g) :
    Coordinates g →L[ℝ] ℝ :=
  ∑ k : Fin g, ∑ l : Fin g,
    (-((imagZ p)⁻¹ i k * (imagZ p)⁻¹ l j)) • imCoordCLM (symIdx k l)

lemma invEntryDerivCLM_apply (p u : Coordinates g) (i j : Fin g) :
    invEntryDerivCLM p i j u = -(((imagZ p)⁻¹ * imagZ u * (imagZ p)⁻¹) i j) := by
  simp only [invEntryDerivCLM, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    imCoordCLM_apply, smul_eq_mul, ← imagZ_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

lemma hasFDerivAt_inv_imagZ_entry {p : Coordinates g} (hp : (imagZ p).det ≠ 0) (i j : Fin g) :
    HasFDerivAt (fun q : Coordinates g => (imagZ q)⁻¹ i j) (invEntryDerivCLM p i j) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hopen : IsOpen {q : Coordinates g | (imagZ q).det ≠ 0} :=
    isOpen_ne.preimage continuous_det_imagZ
  have hmem : {q : Coordinates g | (imagZ q).det ≠ 0} ∈ nhds p :=
    hopen.mem_nhds hp
  have hnhds : ∀ᶠ u in nhds (0 : Coordinates g), (imagZ (p + u)).det ≠ 0 := by
    have hcont : ContinuousAt (fun u : Coordinates g => p + u) 0 := continuousAt_const.add continuousAt_id
    have h0 : p + (0 : Coordinates g) = p := add_zero p
    rw [← h0] at hmem
    exact hcont.eventually hmem
  have hterm : ∀ (k l : Fin g),
      (fun u : Coordinates g =>
        ((imagZ p)⁻¹ i k - (imagZ (p + u))⁻¹ i k) * imagZ u k l * (imagZ p)⁻¹ l j) =o[nhds 0]
      (fun u : Coordinates g => u) := by
    intro k l
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hcont_add : ContinuousAt (fun u : Coordinates g => p + u) 0 :=
      continuousAt_const.add continuousAt_id
    have hc_inv : ContinuousAt (fun u : Coordinates g => (imagZ (p + u))⁻¹ i k) 0 := by
      have h1 : ContinuousAt (fun q : Coordinates g => (imagZ q)⁻¹ i k) (p + 0) := by
        simpa [add_zero] using continuousAt_inv_imagZ_entry hp i k
      exact h1.comp hcont_add
    have htend : Filter.Tendsto (fun u : Coordinates g => (imagZ p)⁻¹ i k - (imagZ (p + u))⁻¹ i k)
        (nhds 0) (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (imagZ p)⁻¹ i k)).sub hc_inv.tendsto
    set C : ℝ := ‖imCoordCLM (symIdx k l)‖ * ‖(imagZ p)⁻¹ l j‖ + 1
    have hCpos : 0 < C := by positivity
    have hball : ∀ᶠ u in nhds (0 : Coordinates g),
        ‖(imagZ p)⁻¹ i k - (imagZ (p + u))⁻¹ i k‖ < c / C := by
      have := (Metric.tendsto_nhds.mp htend) (c / C) (div_pos hc hCpos)
      filter_upwards [this] with u hu
      simpa [Real.dist_eq] using hu
    filter_upwards [hball] with u hu
    have him : ‖imagZ u k l‖ ≤ ‖imCoordCLM (symIdx k l)‖ * ‖u‖ :=
      (imCoordCLM (symIdx k l)).le_opNorm u
    calc ‖((imagZ p)⁻¹ i k - (imagZ (p + u))⁻¹ i k) * imagZ u k l * (imagZ p)⁻¹ l j‖
        = ‖(imagZ p)⁻¹ i k - (imagZ (p + u))⁻¹ i k‖ * ‖imagZ u k l‖ * ‖(imagZ p)⁻¹ l j‖ := by
            simp [norm_mul]
      _ ≤ (c / C) * (‖imCoordCLM (symIdx k l)‖ * ‖u‖) * ‖(imagZ p)⁻¹ l j‖ := by
            gcongr
      _ = c * (‖imCoordCLM (symIdx k l)‖ * ‖(imagZ p)⁻¹ l j‖ / C) * ‖u‖ := by ring
      _ ≤ c * 1 * ‖u‖ := by
            gcongr
            rw [div_le_one hCpos]
            linarith
      _ = c * ‖u‖ := by ring
  have hsum : (fun u : Coordinates g =>
      ∑ k : Fin g, ∑ l : Fin g,
        ((imagZ p)⁻¹ i k - (imagZ (p + u))⁻¹ i k) * imagZ u k l * (imagZ p)⁻¹ l j) =o[nhds 0]
      (fun u : Coordinates g => u) := by
    refine (Asymptotics.IsLittleO.sum (s := Finset.univ) fun k _ =>
      Asymptotics.IsLittleO.sum (s := Finset.univ) fun l _ => hterm k l).congr_left fun u => ?_
    simp
  refine hsum.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hnhds] with u hu
  have hYp : IsUnit (imagZ p).det := isUnit_iff_ne_zero.mpr hp
  have hYpu : IsUnit (imagZ (p + u)).det := isUnit_iff_ne_zero.mpr hu
  have hmat : (imagZ (p + u))⁻¹ - (imagZ p)⁻¹ + (imagZ p)⁻¹ * imagZ u * (imagZ p)⁻¹ =
      ((imagZ p)⁻¹ - (imagZ (p + u))⁻¹) * imagZ u * (imagZ p)⁻¹ := by
    have h1 : (imagZ (p + u))⁻¹ * imagZ (p + u) = 1 := Matrix.nonsing_inv_mul _ hYpu
    have h2 : imagZ p * (imagZ p)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hYp
    have h3 : (imagZ (p + u))⁻¹ - (imagZ p)⁻¹ =
        -(imagZ (p + u))⁻¹ * imagZ u * (imagZ p)⁻¹ := by
      calc (imagZ (p + u))⁻¹ - (imagZ p)⁻¹
          = (imagZ (p + u))⁻¹ * (imagZ p * (imagZ p)⁻¹) -
              ((imagZ (p + u))⁻¹ * imagZ (p + u)) * (imagZ p)⁻¹ := by
              rw [h1, h2, Matrix.mul_one, Matrix.one_mul]
        _ = (imagZ (p + u))⁻¹ * (imagZ p - imagZ (p + u)) * (imagZ p)⁻¹ := by
              simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = -(imagZ (p + u))⁻¹ * imagZ u * (imagZ p)⁻¹ := by
              rw [imagZ_add]
              simp [Matrix.mul_neg, Matrix.neg_mul]
    rw [h3, Matrix.sub_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.neg_mul, sub_eq_add_neg, add_comm]
  have hentry := congrFun (congrFun hmat i) j
  rw [invEntryDerivCLM_apply]
  have hlhs : (imagZ (p + u))⁻¹ i j - (imagZ p)⁻¹ i j -
      -(((imagZ p)⁻¹ * imagZ u * (imagZ p)⁻¹) i j) =
      ((imagZ (p + u))⁻¹ - (imagZ p)⁻¹ + (imagZ p)⁻¹ * imagZ u * (imagZ p)⁻¹) i j := by
    simp [sub_neg_eq_add]
  rw [hlhs, hentry]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.sub_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Derivative of `q ↦ (imagZ q).det` at `p`. -/
noncomputable def detDerivCLM (p : Coordinates g) : Coordinates g →L[ℝ] ℝ :=
  ∑ σ : Equiv.Perm (Fin g), (Equiv.Perm.sign σ : ℝ) •
    ∑ j : Fin g, (∏ i ∈ Finset.univ.erase j, imagZ p (σ i) i) • imCoordCLM (symIdx (σ j) j)

lemma hasFDerivAt_det_imagZ (p : Coordinates g) :
    HasFDerivAt (fun q : Coordinates g => (imagZ q).det) (detDerivCLM p) p := by
  have hfun : (fun q : Coordinates g => (imagZ q).det) =
      fun q => ∑ σ : Equiv.Perm (Fin g), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin g, imagZ q (σ i) i := by
    funext q
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  refine HasFDerivAt.fun_sum fun σ _ => ?_
  refine HasFDerivAt.const_mul (𝕜 := ℝ) ?_ (Equiv.Perm.sign σ : ℝ)
  exact HasFDerivAt.finsetProd fun i _ => hasFDerivAt_imagZ_entry (σ i) i p

lemma detDerivCLM_apply (p u : Coordinates g) :
    detDerivCLM p u = ((imagZ p).adjugate * imagZ u).trace := by
  simp only [detDerivCLM, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    imCoordCLM_apply, smul_eq_mul, ← imagZ_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcramer : ((imagZ p).updateCol j (fun k => imagZ u k j)).det =
      ((imagZ p).adjugate * imagZ u) j j := by
    have h1 := Matrix.cramer_apply (imagZ p) (fun k => imagZ u k j) j
    have h2 := congrFun (Matrix.cramer_eq_adjugate_mulVec (imagZ p) (fun k => imagZ u k j)) j
    rw [← h1, h2, Matrix.mulVec, Matrix.mul_apply, dotProduct]
  rw [← hcramer, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ((imagZ p).updateCol j (fun k => imagZ u k j)) (σ i) i)
    (Finset.mem_univ j)]
  simp only [Matrix.updateCol_self]
  have hprod : ∏ i ∈ Finset.univ.erase j, ((imagZ p).updateCol j (fun k => imagZ u k j)) (σ i) i =
      ∏ i ∈ Finset.univ.erase j, imagZ p (σ i) i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    simp [Matrix.updateCol_ne hij]
  rw [hprod]
  ring

lemma detDerivCLM_apply_inv {p : Coordinates g} (hp : (imagZ p).det ≠ 0) (u : Coordinates g) :
    detDerivCLM p u = (imagZ p).det * ((imagZ p)⁻¹ * imagZ u).trace := by
  rw [detDerivCLM_apply]
  have hadj : (imagZ p).adjugate = (imagZ p).det • (imagZ p)⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hp, one_smul]
  rw [hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- Explicit real Fréchet derivative of the real Kahler potential at `p`. -/
noncomputable def kahlerPotReal (t : ℝ) (q : Coordinates g) : ℝ :=
  2 * t ^ 2 * dotProduct (imagW q) ((imagZ q)⁻¹ *ᵥ imagW q) + Real.log ((imagZ q).det⁻¹)

lemma kahlerPotential_eq_ofReal (t : ℝ) (q : Coordinates g) :
    kahlerPotential t q = Complex.ofReal (kahlerPotReal t q) := rfl

lemma hasFDerivAt_quad_term {p : Coordinates g} (hp : (imagZ p).det ≠ 0) :
    HasFDerivAt (fun q : Coordinates g => dotProduct (imagW q) ((imagZ q)⁻¹ *ᵥ imagW q))
      (∑ i : Fin g, ∑ j : Fin g,
        (((imagZ p)⁻¹ i j * imagW p j) • imCoordCLM (Sum.inr i) +
          (imagW p i * imagW p j) • invEntryDerivCLM p i j +
          (imagW p i * (imagZ p)⁻¹ i j) • imCoordCLM (Sum.inr j))) p := by
  have hfun : (fun q : Coordinates g => dotProduct (imagW q) ((imagZ q)⁻¹ *ᵥ imagW q)) =
      fun q => ∑ i : Fin g, ∑ j : Fin g, imagW q i * (imagZ q)⁻¹ i j * imagW q j := by
    funext q
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hfun]
  refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
  have h1 := (hasFDerivAt_imagW_entry i p).mul (hasFDerivAt_inv_imagZ_entry hp i j)
  have h2 := h1.mul (hasFDerivAt_imagW_entry j p)
  refine h2.congr_fderiv ?_
  ext u
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Pi.mul_apply]
  ring

lemma hasFDerivAt_log_det_inv {p : Coordinates g} (hp : 0 < (imagZ p).det) :
    HasFDerivAt (fun q : Coordinates g => Real.log ((imagZ q).det⁻¹))
      (-((imagZ p).det⁻¹) • detDerivCLM p) p := by
  have hne : (imagZ p).det ≠ 0 := ne_of_gt hp
  have heq : (fun q : Coordinates g => Real.log ((imagZ q).det⁻¹)) =
      fun q => -Real.log (imagZ q).det := by
    funext q
    exact Real.log_inv _
  rw [heq]
  have hlog := ((hasFDerivAt_det_imagZ p).log hne).neg
  refine hlog.congr_fderiv ?_
  ext u
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_neg, Pi.neg_apply, smul_eq_mul]
  ring

lemma hasFDerivAt_kahlerPotReal (t : ℝ) {p : Coordinates g} (hp : 0 < (imagZ p).det) :
    HasFDerivAt (kahlerPotReal t)
      ((2 * t ^ 2) • (∑ i : Fin g, ∑ j : Fin g,
        (((imagZ p)⁻¹ i j * imagW p j) • imCoordCLM (Sum.inr i) +
          (imagW p i * imagW p j) • invEntryDerivCLM p i j +
          (imagW p i * (imagZ p)⁻¹ i j) • imCoordCLM (Sum.inr j))) +
        (-((imagZ p).det⁻¹) • detDerivCLM p)) p := by
  have hne : (imagZ p).det ≠ 0 := ne_of_gt hp
  exact ((hasFDerivAt_quad_term hne).const_mul (2 * t ^ 2)).add (hasFDerivAt_log_det_inv hp)

lemma fderiv_kahlerPotReal_apply (t : ℝ) {p : Coordinates g} (hp : 0 < (imagZ p).det)
    (u : Coordinates g) :
    fderiv ℝ (kahlerPotReal t) p u =
      4 * t ^ 2 * dotProduct (imagW u) ((imagZ p)⁻¹ *ᵥ imagW p) -
        2 * t ^ 2 * dotProduct (imagW p) (((imagZ p)⁻¹ * imagZ u * (imagZ p)⁻¹) *ᵥ imagW p) -
        ((imagZ p)⁻¹ * imagZ u).trace := by
  rw [(hasFDerivAt_kahlerPotReal t hp).fderiv]
  have hne : (imagZ p).det ≠ 0 := ne_of_gt hp
  have hsymm : ((imagZ p)⁻¹).IsSymm := (imagZ_isSymm p).inv
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_neg, Pi.neg_apply, smul_eq_mul,
    imCoordCLM_apply, invEntryDerivCLM_apply, detDerivCLM_apply_inv hne, ← imagW_apply]
  have hlog : -(imagZ p).det⁻¹ * ((imagZ p).det * ((imagZ p)⁻¹ * imagZ u).trace) =
      -((imagZ p)⁻¹ * imagZ u).trace := by
    field_simp [hne]
  rw [hlog]
  have hsum1 : ∑ i : Fin g, ∑ j : Fin g, (imagZ p)⁻¹ i j * imagW p j * imagW u i =
      dotProduct (imagW u) ((imagZ p)⁻¹ *ᵥ imagW p) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsum3 : ∑ i : Fin g, ∑ j : Fin g, imagW p i * (imagZ p)⁻¹ i j * imagW u j =
      dotProduct (imagW u) ((imagZ p)⁻¹ *ᵥ imagW p) := by
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hij : (imagZ p)⁻¹ i j = (imagZ p)⁻¹ j i := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm j) i
    rw [hij]
    ring
  have hsum2 : ∑ i : Fin g, ∑ j : Fin g,
      imagW p i * imagW p j * -(((imagZ p)⁻¹ * imagZ u * (imagZ p)⁻¹) i j) =
      -dotProduct (imagW p) (((imagZ p)⁻¹ * imagZ u * (imagZ p)⁻¹) *ᵥ imagW p) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsplit : ∑ i : Fin g, ∑ j : Fin g,
      ((imagZ p)⁻¹ i j * imagW p j * imagW u i +
        imagW p i * imagW p j * -(((imagZ p)⁻¹ * imagZ u * (imagZ p)⁻¹) i j) +
        imagW p i * (imagZ p)⁻¹ i j * imagW u j) =
      (∑ i : Fin g, ∑ j : Fin g, (imagZ p)⁻¹ i j * imagW p j * imagW u i) +
      (∑ i : Fin g, ∑ j : Fin g, imagW p i * imagW p j * -(((imagZ p)⁻¹ * imagZ u * (imagZ p)⁻¹) i j)) +
      (∑ i : Fin g, ∑ j : Fin g, imagW p i * (imagZ p)⁻¹ i j * imagW u j) := by
    simp [Finset.sum_add_distrib]
  rw [hsplit, hsum1, hsum2, hsum3]
  ring

lemma fderiv_kahlerPotential_apply (t : ℝ) {p : Coordinates g} (hp : 0 < (imagZ p).det)
    (u : Coordinates g) :
    fderiv ℝ (kahlerPotential t) p u = Complex.ofReal (fderiv ℝ (kahlerPotReal t) p u) := by
  have h : HasFDerivAt (kahlerPotential t)
      (Complex.ofRealCLM.comp (fderiv ℝ (kahlerPotReal t) p)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_kahlerPotReal t hp).differentiableAt.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- Explicit formula for `dAnti (kahlerPotential t) q v` when `det (imagZ q) > 0`. -/
noncomputable def dAntiPotFormula (t : ℝ) (v q : Coordinates g) : ℂ :=
  let Yinv := matC (imagZ q)⁻¹
  let y := vecC (imagW q)
  (Complex.I / 2) *
    (4 * (t : ℂ) ^ 2 * dotProduct (wVecConj v) (Yinv *ᵥ y) -
      2 * (t : ℂ) ^ 2 * dotProduct y ((Yinv * zMatConj v * Yinv) *ᵥ y) -
      (Yinv * zMatConj v).trace)

lemma dAnti_kahlerPotential_eq (t : ℝ) {q : Coordinates g} (hq : 0 < (imagZ q).det)
    (v : Coordinates g) :
    dAnti (kahlerPotential t) q v = dAntiPotFormula t v q := by
  simp only [dAnti, dAntiPotFormula, fderiv_kahlerPotential_apply t hq,
    fderiv_kahlerPotReal_apply t hq]
  have h1 : Complex.ofReal (dotProduct (imagW v) ((imagZ q)⁻¹ *ᵥ imagW q)) +
      Complex.I * Complex.ofReal (dotProduct (imagW (Complex.I • v)) ((imagZ q)⁻¹ *ᵥ imagW q)) =
      Complex.I * dotProduct (wVecConj v) (matC (imagZ q)⁻¹ *ᵥ vecC (imagW q)) := by
    simp only [dotProduct, Matrix.mulVec, matC, vecC, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi := imagW_anti_comb v i
    calc (imagW v i : ℂ) * (((imagZ q)⁻¹ i j : ℂ) * (imagW q j : ℂ)) +
          Complex.I * ((imagW (Complex.I • v) i : ℂ) * (((imagZ q)⁻¹ i j : ℂ) * (imagW q j : ℂ)))
        = ((imagW v i : ℂ) + Complex.I * (imagW (Complex.I • v) i : ℂ)) *
            (((imagZ q)⁻¹ i j : ℂ) * (imagW q j : ℂ)) := by ring
      _ = Complex.I * (wVecConj v i * (((imagZ q)⁻¹.map Complex.ofReal) i j * (imagW q j : ℂ))) := by
            rw [hi]; simp; ring
  have h2 : Complex.ofReal (dotProduct (imagW q) (((imagZ q)⁻¹ * imagZ v * (imagZ q)⁻¹) *ᵥ imagW q)) +
      Complex.I * Complex.ofReal (dotProduct (imagW q)
        (((imagZ q)⁻¹ * imagZ (Complex.I • v) * (imagZ q)⁻¹) *ᵥ imagW q)) =
      Complex.I * dotProduct (vecC (imagW q))
        ((matC (imagZ q)⁻¹ * zMatConj v * matC (imagZ q)⁻¹) *ᵥ vecC (imagW q)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, matC, vecC, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    have hkl := imagZ_anti_comb v k l
    calc (imagW q i : ℂ) * (((imagZ q)⁻¹ i k : ℂ) * (imagZ v k l : ℂ) * ((imagZ q)⁻¹ l j : ℂ) * (imagW q j : ℂ)) +
          Complex.I * ((imagW q i : ℂ) * (((imagZ q)⁻¹ i k : ℂ) * (imagZ (Complex.I • v) k l : ℂ) *
            ((imagZ q)⁻¹ l j : ℂ) * (imagW q j : ℂ)))
        = (imagW q i : ℂ) * ((imagZ q)⁻¹ i k : ℂ) *
            ((imagZ v k l : ℂ) + Complex.I * (imagZ (Complex.I • v) k l : ℂ)) *
            ((imagZ q)⁻¹ l j : ℂ) * (imagW q j : ℂ) := by ring
      _ = Complex.I * ((imagW q i : ℂ) * ((((imagZ q)⁻¹.map Complex.ofReal) i k * zMatConj v k l) *
            ((imagZ q)⁻¹.map Complex.ofReal) l j * (imagW q j : ℂ))) := by
            rw [hkl]; simp; ring
  have h3 : Complex.ofReal (((imagZ q)⁻¹ * imagZ v).trace) +
      Complex.I * Complex.ofReal (((imagZ q)⁻¹ * imagZ (Complex.I • v)).trace) =
      Complex.I * (matC (imagZ q)⁻¹ * zMatConj v).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matC, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji := imagZ_anti_comb v j i
    calc ((imagZ q)⁻¹ i j : ℂ) * (imagZ v j i : ℂ) +
          Complex.I * (((imagZ q)⁻¹ i j : ℂ) * (imagZ (Complex.I • v) j i : ℂ))
        = ((imagZ q)⁻¹ i j : ℂ) * ((imagZ v j i : ℂ) + Complex.I * (imagZ (Complex.I • v) j i : ℂ)) := by ring
      _ = Complex.I * (((imagZ q)⁻¹.map Complex.ofReal) i j * zMatConj v j i) := by
            rw [hji]; simp; ring
  have hcomb :
      ((Complex.ofReal (4 * t ^ 2 * dotProduct (imagW v) ((imagZ q)⁻¹ *ᵥ imagW q) -
          2 * t ^ 2 * dotProduct (imagW q) (((imagZ q)⁻¹ * imagZ v * (imagZ q)⁻¹) *ᵥ imagW q) -
          ((imagZ q)⁻¹ * imagZ v).trace)) +
        Complex.I * Complex.ofReal (4 * t ^ 2 * dotProduct (imagW (Complex.I • v)) ((imagZ q)⁻¹ *ᵥ imagW q) -
          2 * t ^ 2 * dotProduct (imagW q) (((imagZ q)⁻¹ * imagZ (Complex.I • v) * (imagZ q)⁻¹) *ᵥ imagW q) -
          ((imagZ q)⁻¹ * imagZ (Complex.I • v)).trace)) =
      4 * (t : ℂ) ^ 2 * (Complex.ofReal (dotProduct (imagW v) ((imagZ q)⁻¹ *ᵥ imagW q)) +
          Complex.I * Complex.ofReal (dotProduct (imagW (Complex.I • v)) ((imagZ q)⁻¹ *ᵥ imagW q))) -
      2 * (t : ℂ) ^ 2 * (Complex.ofReal (dotProduct (imagW q) (((imagZ q)⁻¹ * imagZ v * (imagZ q)⁻¹) *ᵥ imagW q)) +
          Complex.I * Complex.ofReal (dotProduct (imagW q)
            (((imagZ q)⁻¹ * imagZ (Complex.I • v) * (imagZ q)⁻¹) *ᵥ imagW q))) -
      (Complex.ofReal (((imagZ q)⁻¹ * imagZ v).trace) +
          Complex.I * Complex.ofReal (((imagZ q)⁻¹ * imagZ (Complex.I • v)).trace)) := by
    push_cast
    ring
  rw [hcomb, h1, h2, h3]
  ring

/-- Helper: `HasFDerivAt` for `q ↦ Complex.ofReal ((imagZ q)⁻¹ i j)`. -/
lemma hasFDerivAt_matC_inv_entry {p : Coordinates g} (hp : (imagZ p).det ≠ 0) (i j : Fin g) :
    HasFDerivAt (fun q : Coordinates g => matC (imagZ q)⁻¹ i j)
      (Complex.ofRealCLM.comp (invEntryDerivCLM p i j)) p :=
  Complex.ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_inv_imagZ_entry hp i j)

/-- Helper: `HasFDerivAt` for `q ↦ Complex.ofReal (imagW q i)`. -/
lemma hasFDerivAt_vecC_entry (i : Fin g) (p : Coordinates g) :
    HasFDerivAt (fun q : Coordinates g => vecC (imagW q) i)
      (Complex.ofRealCLM.comp (imCoordCLM (Sum.inr i))) p :=
  Complex.ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_imagW_entry i p)

/-- Explicit factored formula for `kahlerMetric t q u v` when `det (imagZ q) > 0`. -/
noncomputable def kahlerMetricFormula (t : ℝ) (q u v : Coordinates g) : ℂ :=
  let Yinv := matC (imagZ q)⁻¹
  let y := vecC (imagW q)
  (t : ℂ) ^ 2 * dotProduct (wVec u - zMat u *ᵥ (Yinv *ᵥ y))
      (Yinv *ᵥ (wVecConj v - zMatConj v *ᵥ (Yinv *ᵥ y))) +
    (1 / 4 : ℂ) * (Yinv * zMat u * Yinv * zMatConj v).trace

/-- Derivative of `dAntiPotFormula t v` at `p` applied to `u`. -/
lemma fderiv_dAntiPotFormula_apply (t : ℝ) (v : Coordinates g) {p : Coordinates g}
    (hp : 0 < (imagZ p).det) (u : Coordinates g) :
    fderiv ℝ (dAntiPotFormula t v) p u =
      let Yinv := matC (imagZ p)⁻¹
      let y := vecC (imagW p)
      let H := matC (imagZ u)
      let η := vecC (imagW u)
      (Complex.I / 2) *
        (4 * (t : ℂ) ^ 2 * (dotProduct (wVecConj v) (Yinv *ᵥ η) -
            dotProduct (wVecConj v) ((Yinv * H * Yinv) *ᵥ y)) -
          2 * (t : ℂ) ^ 2 * (2 * dotProduct η ((Yinv * zMatConj v * Yinv) *ᵥ y) -
            2 * dotProduct y ((Yinv * H * Yinv * zMatConj v * Yinv) *ᵥ y)) +
          (Yinv * H * Yinv * zMatConj v).trace) := by
  have hne : (imagZ p).det ≠ 0 := ne_of_gt hp
  have hsymm : (matC (imagZ p)⁻¹).IsSymm := matC_isSymm (imagZ_isSymm p).inv
  have hZv : (zMatConj v).IsSymm := zMatConj_isSymm v
  -- Term 1: dotProduct (wVecConj v) (Yinv *ᵥ y)
  have ht1 : HasFDerivAt
      (fun q : Coordinates g => dotProduct (wVecConj v) (matC (imagZ q)⁻¹ *ᵥ vecC (imagW q)))
      (∑ i : Fin g, ∑ j : Fin g,
        wVecConj v i • ((vecC (imagW p) j • Complex.ofRealCLM.comp (invEntryDerivCLM p i j)) +
          (matC (imagZ p)⁻¹ i j • Complex.ofRealCLM.comp (imCoordCLM (Sum.inr j))))) p := by
    have hfun : (fun q : Coordinates g => dotProduct (wVecConj v) (matC (imagZ q)⁻¹ *ᵥ vecC (imagW q))) =
        fun q => ∑ i : Fin g, ∑ j : Fin g, wVecConj v i * (matC (imagZ q)⁻¹ i j * vecC (imagW q) j) := by
      funext q
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hfun]
    refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
    have hmul := (hasFDerivAt_matC_inv_entry hne i j).mul (hasFDerivAt_vecC_entry j p)
    have hcmul := hmul.const_mul (wVecConj v i)
    refine hcmul.congr_fderiv ?_
    ext w
    simp
    ring
  -- Term 2: dotProduct y ((Yinv * zMatConj v * Yinv) *ᵥ y)
  have ht2 : HasFDerivAt
      (fun q : Coordinates g => dotProduct (vecC (imagW q))
        ((matC (imagZ q)⁻¹ * zMatConj v * matC (imagZ q)⁻¹) *ᵥ vecC (imagW q)))
      (∑ i : Fin g, ∑ j : Fin g, ∑ k : Fin g, ∑ l : Fin g,
        zMatConj v k l •
          ((matC (imagZ p)⁻¹ i k * matC (imagZ p)⁻¹ l j * vecC (imagW p) j) •
              Complex.ofRealCLM.comp (imCoordCLM (Sum.inr i)) +
           (vecC (imagW p) i * matC (imagZ p)⁻¹ l j * vecC (imagW p) j) •
              Complex.ofRealCLM.comp (invEntryDerivCLM p i k) +
           (vecC (imagW p) i * matC (imagZ p)⁻¹ i k * vecC (imagW p) j) •
              Complex.ofRealCLM.comp (invEntryDerivCLM p l j) +
           (vecC (imagW p) i * matC (imagZ p)⁻¹ i k * matC (imagZ p)⁻¹ l j) •
              Complex.ofRealCLM.comp (imCoordCLM (Sum.inr j)))) p := by
    have hfun : (fun q : Coordinates g => dotProduct (vecC (imagW q))
        ((matC (imagZ q)⁻¹ * zMatConj v * matC (imagZ q)⁻¹) *ᵥ vecC (imagW q))) =
        fun q => ∑ i : Fin g, ∑ j : Fin g, ∑ k : Fin g, ∑ l : Fin g,
          zMatConj v k l * (vecC (imagW q) i * matC (imagZ q)⁻¹ i k *
            matC (imagZ q)⁻¹ l j * vecC (imagW q) j) := by
      funext q
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hfun]
    refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
      HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun l _ => ?_
    have h1 := (hasFDerivAt_vecC_entry i p).mul (hasFDerivAt_matC_inv_entry hne i k)
    have h2 := h1.mul (hasFDerivAt_matC_inv_entry hne l j)
    have h3 := h2.mul (hasFDerivAt_vecC_entry j p)
    have h4 := h3.const_mul (zMatConj v k l)
    refine h4.congr_fderiv ?_
    ext w
    simp
    ring
  -- Term 3: (Yinv * zMatConj v).trace
  have ht3 : HasFDerivAt
      (fun q : Coordinates g => (matC (imagZ q)⁻¹ * zMatConj v).trace)
      (∑ i : Fin g, ∑ j : Fin g,
        zMatConj v j i • Complex.ofRealCLM.comp (invEntryDerivCLM p i j)) p := by
    have hfun : (fun q : Coordinates g => (matC (imagZ q)⁻¹ * zMatConj v).trace) =
        fun q => ∑ i : Fin g, ∑ j : Fin g, zMatConj v j i * matC (imagZ q)⁻¹ i j := by
      funext q
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hfun]
    refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
    exact (hasFDerivAt_matC_inv_entry hne i j).const_mul (zMatConj v j i)
  have hall : HasFDerivAt (dAntiPotFormula t v)
      ((Complex.I / 2) • ((4 * (t : ℂ) ^ 2) • _ - (2 * (t : ℂ) ^ 2) • _ - _)) p :=
    (((ht1.const_mul (4 * (t : ℂ) ^ 2)).sub (ht2.const_mul (2 * (t : ℂ) ^ 2))).sub ht3).const_mul
      (Complex.I / 2)
  rw [hall.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub, Pi.sub_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, imCoordCLM_apply, invEntryDerivCLM_apply, smul_eq_mul,
    ← imagW_apply]
  congr 1
  have heval_inv : ∀ a b : Fin g,
      Complex.ofReal (-(((imagZ p)⁻¹ * imagZ u * (imagZ p)⁻¹) a b)) =
        -((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹) a b) := by
    intro a b
    rw [Complex.ofReal_neg, ← matC_mul, ← matC_mul]
    rfl
  simp_rw [heval_inv]
  -- Match Term 1
  have hT1 : (∑ i : Fin g, ∑ j : Fin g,
      wVecConj v i * (vecC (imagW p) j * -((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹) i j) +
        matC (imagZ p)⁻¹ i j * (imagW u j : ℂ))) =
      dotProduct (wVecConj v) (matC (imagZ p)⁻¹ *ᵥ vecC (imagW u)) -
        dotProduct (wVecConj v) ((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p)) := by
    simp only [dotProduct, Matrix.mulVec, vecC, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  -- Match Term 3
  have hT3 : (∑ i : Fin g, ∑ j : Fin g,
      zMatConj v j i * -((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹) i j)) =
      -((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹ * zMatConj v).trace) := by
    set M := matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  -- Match Term 2
  have hT2 : (∑ i : Fin g, ∑ j : Fin g, ∑ k : Fin g, ∑ l : Fin g,
      zMatConj v k l *
        (matC (imagZ p)⁻¹ i k * matC (imagZ p)⁻¹ l j * vecC (imagW p) j * (imagW u i : ℂ) +
         vecC (imagW p) i * matC (imagZ p)⁻¹ l j * vecC (imagW p) j *
           -((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹) i k) +
         vecC (imagW p) i * matC (imagZ p)⁻¹ i k * vecC (imagW p) j *
           -((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹) l j) +
         vecC (imagW p) i * matC (imagZ p)⁻¹ i k * matC (imagZ p)⁻¹ l j * (imagW u j : ℂ))) =
      2 * dotProduct (vecC (imagW u)) ((matC (imagZ p)⁻¹ * zMatConj v * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p)) -
      2 * dotProduct (vecC (imagW p))
        ((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹ * zMatConj v * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p)) := by
    have hsplit : (∑ i : Fin g, ∑ j : Fin g, ∑ k : Fin g, ∑ l : Fin g,
        zMatConj v k l *
          (matC (imagZ p)⁻¹ i k * matC (imagZ p)⁻¹ l j * vecC (imagW p) j * (imagW u i : ℂ) +
           vecC (imagW p) i * matC (imagZ p)⁻¹ l j * vecC (imagW p) j *
             -((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹) i k) +
           vecC (imagW p) i * matC (imagZ p)⁻¹ i k * vecC (imagW p) j *
             -((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹) l j) +
           vecC (imagW p) i * matC (imagZ p)⁻¹ i k * matC (imagZ p)⁻¹ l j * (imagW u j : ℂ))) =
        (∑ i : Fin g, ∑ j : Fin g, ∑ k : Fin g, ∑ l : Fin g,
          zMatConj v k l * (matC (imagZ p)⁻¹ i k * matC (imagZ p)⁻¹ l j * vecC (imagW p) j * (imagW u i : ℂ))) +
        (∑ i : Fin g, ∑ j : Fin g, ∑ k : Fin g, ∑ l : Fin g,
          zMatConj v k l * (vecC (imagW p) i * matC (imagZ p)⁻¹ l j * vecC (imagW p) j *
            -((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹) i k))) +
        (∑ i : Fin g, ∑ j : Fin g, ∑ k : Fin g, ∑ l : Fin g,
          zMatConj v k l * (vecC (imagW p) i * matC (imagZ p)⁻¹ i k * vecC (imagW p) j *
            -((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹) l j))) +
        (∑ i : Fin g, ∑ j : Fin g, ∑ k : Fin g, ∑ l : Fin g,
          zMatConj v k l * (vecC (imagW p) i * matC (imagZ p)⁻¹ i k * matC (imagZ p)⁻¹ l j * (imagW u j : ℂ))) := by
      simp [mul_add, Finset.sum_add_distrib]
    rw [hsplit]
    have hA : (∑ i : Fin g, ∑ j : Fin g, ∑ k : Fin g, ∑ l : Fin g,
        zMatConj v k l * (matC (imagZ p)⁻¹ i k * matC (imagZ p)⁻¹ l j * vecC (imagW p) j * (imagW u i : ℂ))) =
        dotProduct (vecC (imagW u)) ((matC (imagZ p)⁻¹ * zMatConj v * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, vecC, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    have hD : (∑ i : Fin g, ∑ j : Fin g, ∑ k : Fin g, ∑ l : Fin g,
        zMatConj v k l * (vecC (imagW p) i * matC (imagZ p)⁻¹ i k * matC (imagZ p)⁻¹ l j * (imagW u j : ℂ))) =
        dotProduct (vecC (imagW u)) ((matC (imagZ p)⁻¹ * zMatConj v * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p)) := by
      rw [Finset.sum_comm]
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, vecC, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      have h1 : matC (imagZ p)⁻¹ i k = matC (imagZ p)⁻¹ k i := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm k) i
      have h2 : matC (imagZ p)⁻¹ l j = matC (imagZ p)⁻¹ j l := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm j) l
      have h3 : zMatConj v k l = zMatConj v l k := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hZv l) k
      rw [h1, h2, h3]
      ring
    have hB : (∑ i : Fin g, ∑ j : Fin g, ∑ k : Fin g, ∑ l : Fin g,
        zMatConj v k l * (vecC (imagW p) i * matC (imagZ p)⁻¹ l j * vecC (imagW p) j *
          -((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹) i k))) =
        -dotProduct (vecC (imagW p))
          ((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹ * zMatConj v * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    have hC : (∑ i : Fin g, ∑ j : Fin g, ∑ k : Fin g, ∑ l : Fin g,
        zMatConj v k l * (vecC (imagW p) i * matC (imagZ p)⁻¹ i k * vecC (imagW p) j *
          -((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹) l j))) =
        -dotProduct (vecC (imagW p))
          ((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹ * zMatConj v * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p)) := by
      rw [← hB]
      set M := matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹
      have hM : M.IsSymm := by
        have hHu : (matC (imagZ u)).IsSymm := matC_isSymm (imagZ_isSymm u)
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hsymm.eq, hHu.eq, ← Matrix.mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      have h1 : matC (imagZ p)⁻¹ i k = matC (imagZ p)⁻¹ k i := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm k) i
      have h2 : M l j = M j l := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hM j) l
      have h3 : zMatConj v k l = zMatConj v l k := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hZv l) k
      rw [h1, h2, h3]
      ring
    rw [hA, hB, hC, hD]
    ring
  rw [hT1, hT2, hT3]
  ring

lemma matC_imagZ_hol_comb (u : Coordinates g) :
    matC (imagZ u) - Complex.I • matC (imagZ (Complex.I • u)) = (-Complex.I) • zMat u := by
  ext i j
  simpa [matC] using imagZ_hol_comb u i j

lemma vecC_imagW_hol_comb (u : Coordinates g) :
    vecC (imagW u) - Complex.I • vecC (imagW (Complex.I • u)) = (-Complex.I) • wVec u := by
  ext i
  simpa [vecC] using imagW_hol_comb u i

lemma dotProduct_symm_mulVec {A : Matrix (Fin g) (Fin g) ℂ} (hA : A.IsSymm) (u v : Fin g → ℂ) :
    dotProduct u (A *ᵥ v) = dotProduct v (A *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]

lemma dotProduct_mul_mulVec_symm {A B : Matrix (Fin g) (Fin g) ℂ} (hA : A.IsSymm)
    (u v : Fin g → ℂ) :
    dotProduct u ((A * B) *ᵥ v) = dotProduct (A *ᵥ u) (B *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq]

lemma kahlerMetric_eq_formula (t : ℝ) {p : Coordinates g} (hp : 0 < (imagZ p).det)
    (u v : Coordinates g) :
    kahlerMetric t p u v = kahlerMetricFormula t p u v := by
  have hopen : IsOpen {q : Coordinates g | 0 < (imagZ q).det} :=
    isOpen_lt continuous_const continuous_det_imagZ
  have hev : (fun q => dAnti (kahlerPotential t) q v) =ᶠ[nhds p] dAntiPotFormula t v := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact dAnti_kahlerPotential_eq t hq v
  have hfderiv : fderiv ℝ (fun q => dAnti (kahlerPotential t) q v) p =
      fderiv ℝ (dAntiPotFormula t v) p :=
    hev.fderiv_eq
  simp only [kahlerMetric, dHol, hfderiv, fderiv_dAntiPotFormula_apply t v hp]
  have hsymm : (matC (imagZ p)⁻¹).IsSymm := matC_isSymm (imagZ_isSymm p).inv
  have hZu : (zMat u).IsSymm := zMat_isSymm u
  have c1 : dotProduct (wVecConj v) (matC (imagZ p)⁻¹ *ᵥ vecC (imagW u)) -
      Complex.I * dotProduct (wVecConj v) (matC (imagZ p)⁻¹ *ᵥ vecC (imagW (Complex.I • u))) =
      -Complex.I * dotProduct (wVec u) (matC (imagZ p)⁻¹ *ᵥ wVecConj v) := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.mulVec_smul, ← dotProduct_sub,
      ← Matrix.mulVec_sub, vecC_imagW_hol_comb, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul, dotProduct_symm_mulVec hsymm]
  have c2 : dotProduct (wVecConj v) ((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p)) -
      Complex.I * dotProduct (wVecConj v)
        ((matC (imagZ p)⁻¹ * matC (imagZ (Complex.I • u)) * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p)) =
      -Complex.I * dotProduct (zMat u *ᵥ (matC (imagZ p)⁻¹ *ᵥ vecC (imagW p)))
        (matC (imagZ p)⁻¹ *ᵥ wVecConj v) := by
    rw [← smul_eq_mul Complex.I, ← dotProduct_smul, ← Matrix.smul_mulVec, ← dotProduct_sub,
      ← Matrix.sub_mulVec, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul,
      ← Matrix.mul_sub, matC_imagZ_hol_comb, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    rw [Matrix.mul_assoc, dotProduct_mul_mulVec_symm hsymm, ← Matrix.mulVec_mulVec, dotProduct_comm]
  have c3 : dotProduct (vecC (imagW u)) ((matC (imagZ p)⁻¹ * zMatConj v * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p)) -
      Complex.I * dotProduct (vecC (imagW (Complex.I • u)))
        ((matC (imagZ p)⁻¹ * zMatConj v * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p)) =
      -Complex.I * dotProduct (wVec u)
        (matC (imagZ p)⁻¹ *ᵥ (zMatConj v *ᵥ (matC (imagZ p)⁻¹ *ᵥ vecC (imagW p)))) := by
    rw [← smul_eq_mul Complex.I, ← smul_dotProduct, ← sub_dotProduct, vecC_imagW_hol_comb,
      smul_dotProduct, smul_eq_mul]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have c4 : dotProduct (vecC (imagW p))
        ((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹ * zMatConj v * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p)) -
      Complex.I * dotProduct (vecC (imagW p))
        ((matC (imagZ p)⁻¹ * matC (imagZ (Complex.I • u)) * matC (imagZ p)⁻¹ * zMatConj v * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p)) =
      -Complex.I * dotProduct (zMat u *ᵥ (matC (imagZ p)⁻¹ *ᵥ vecC (imagW p)))
        (matC (imagZ p)⁻¹ *ᵥ (zMatConj v *ᵥ (matC (imagZ p)⁻¹ *ᵥ vecC (imagW p)))) := by
    rw [← smul_eq_mul Complex.I, ← dotProduct_smul, ← Matrix.smul_mulVec, ← dotProduct_sub,
      ← Matrix.sub_mulVec, ← Matrix.smul_mul, ← Matrix.smul_mul, ← Matrix.smul_mul,
      ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.sub_mul, ← Matrix.sub_mul,
      ← Matrix.mul_sub, matC_imagZ_hol_comb]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    rw [Matrix.mul_assoc (matC (imagZ p)⁻¹) (zMat u),
      Matrix.mul_assoc (matC (imagZ p)⁻¹) (zMat u * matC (imagZ p)⁻¹),
      Matrix.mul_assoc (matC (imagZ p)⁻¹) (zMat u * matC (imagZ p)⁻¹ * zMatConj v),
      dotProduct_mul_mulVec_symm hsymm,
      Matrix.mul_assoc (zMat u) (matC (imagZ p)⁻¹),
      Matrix.mul_assoc (zMat u) (matC (imagZ p)⁻¹ * zMatConj v),
      dotProduct_mul_mulVec_symm hZu]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have c5 : (matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹ * zMatConj v).trace -
      Complex.I * (matC (imagZ p)⁻¹ * matC (imagZ (Complex.I • u)) * matC (imagZ p)⁻¹ * zMatConj v).trace =
      -Complex.I * (matC (imagZ p)⁻¹ * zMat u * matC (imagZ p)⁻¹ * zMatConj v).trace := by
    rw [← smul_eq_mul Complex.I, ← Matrix.trace_smul, ← Matrix.trace_sub, ← Matrix.smul_mul,
      ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.sub_mul,
      ← Matrix.mul_sub, matC_imagZ_hol_comb]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hfactor : kahlerMetricFormula t p u v =
      (t : ℂ) ^ 2 * dotProduct (wVec u) (matC (imagZ p)⁻¹ *ᵥ wVecConj v) -
      (t : ℂ) ^ 2 * dotProduct (zMat u *ᵥ (matC (imagZ p)⁻¹ *ᵥ vecC (imagW p)))
        (matC (imagZ p)⁻¹ *ᵥ wVecConj v) -
      (t : ℂ) ^ 2 * dotProduct (wVec u)
        (matC (imagZ p)⁻¹ *ᵥ (zMatConj v *ᵥ (matC (imagZ p)⁻¹ *ᵥ vecC (imagW p)))) +
      (t : ℂ) ^ 2 * dotProduct (zMat u *ᵥ (matC (imagZ p)⁻¹ *ᵥ vecC (imagW p)))
        (matC (imagZ p)⁻¹ *ᵥ (zMatConj v *ᵥ (matC (imagZ p)⁻¹ *ᵥ vecC (imagW p)))) +
      (1 / 4 : ℂ) * (matC (imagZ p)⁻¹ * zMat u * matC (imagZ p)⁻¹ * zMatConj v).trace := by
    simp only [kahlerMetricFormula, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
    ring
  rw [hfactor]
  have hlin :
      ((Complex.I / 2 *
          (4 * (t : ℂ) ^ 2 * (dotProduct (wVecConj v) (matC (imagZ p)⁻¹ *ᵥ vecC (imagW u)) -
              dotProduct (wVecConj v) ((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p))) -
            2 * (t : ℂ) ^ 2 * (2 * dotProduct (vecC (imagW u)) ((matC (imagZ p)⁻¹ * zMatConj v * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p)) -
              2 * dotProduct (vecC (imagW p)) ((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹ * zMatConj v * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p))) +
            (matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹ * zMatConj v).trace)) -
        Complex.I * (Complex.I / 2 *
          (4 * (t : ℂ) ^ 2 * (dotProduct (wVecConj v) (matC (imagZ p)⁻¹ *ᵥ vecC (imagW (Complex.I • u))) -
              dotProduct (wVecConj v) ((matC (imagZ p)⁻¹ * matC (imagZ (Complex.I • u)) * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p))) -
            2 * (t : ℂ) ^ 2 * (2 * dotProduct (vecC (imagW (Complex.I • u))) ((matC (imagZ p)⁻¹ * zMatConj v * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p)) -
              2 * dotProduct (vecC (imagW p)) ((matC (imagZ p)⁻¹ * matC (imagZ (Complex.I • u)) * matC (imagZ p)⁻¹ * zMatConj v * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p))) +
            (matC (imagZ p)⁻¹ * matC (imagZ (Complex.I • u)) * matC (imagZ p)⁻¹ * zMatConj v).trace))) / 2 =
      (Complex.I / 4) *
        (4 * (t : ℂ) ^ 2 * (dotProduct (wVecConj v) (matC (imagZ p)⁻¹ *ᵥ vecC (imagW u)) -
            Complex.I * dotProduct (wVecConj v) (matC (imagZ p)⁻¹ *ᵥ vecC (imagW (Complex.I • u)))) -
         4 * (t : ℂ) ^ 2 * (dotProduct (wVecConj v) ((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p)) -
            Complex.I * dotProduct (wVecConj v) ((matC (imagZ p)⁻¹ * matC (imagZ (Complex.I • u)) * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p))) -
         4 * (t : ℂ) ^ 2 * (dotProduct (vecC (imagW u)) ((matC (imagZ p)⁻¹ * zMatConj v * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p)) -
            Complex.I * dotProduct (vecC (imagW (Complex.I • u))) ((matC (imagZ p)⁻¹ * zMatConj v * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p))) +
         4 * (t : ℂ) ^ 2 * (dotProduct (vecC (imagW p)) ((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹ * zMatConj v * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p)) -
            Complex.I * dotProduct (vecC (imagW p)) ((matC (imagZ p)⁻¹ * matC (imagZ (Complex.I • u)) * matC (imagZ p)⁻¹ * zMatConj v * matC (imagZ p)⁻¹) *ᵥ vecC (imagW p))) +
         ((matC (imagZ p)⁻¹ * matC (imagZ u) * matC (imagZ p)⁻¹ * zMatConj v).trace -
            Complex.I * (matC (imagZ p)⁻¹ * matC (imagZ (Complex.I • u)) * matC (imagZ p)⁻¹ * zMatConj v).trace)) := by
    ring
  rw [hlin, c1, c2, c3, c4, c5]
  ring_nf
  simp [Complex.I_sq]
  ring

/-! ### Step 3: Vertical metric, mixed derivative, and `a`, `b` vectors -/

lemma zMat_vertical (v : Fin g → ℂ) : zMat (vertical v) = 0 := by
  ext i j
  simp [zMat_apply, symIdx, vertical]

lemma zMatConj_vertical (v : Fin g → ℂ) : zMatConj (vertical v) = 0 := by
  ext i j
  simp [zMatConj_apply, symIdx, vertical]

lemma wVec_vertical (v : Fin g → ℂ) : wVec (vertical v) = v := by
  ext i
  simp [wVec, vertical]

lemma wVecConj_vertical (v : Fin g → ℂ) : wVecConj (vertical v) = fun i => star (v i) := by
  ext i
  simp [wVecConj, vertical]

lemma imagZ_vertical (v : Fin g → ℂ) : imagZ (vertical v) = 0 := by
  ext i j
  simp [imagZ_apply, symIdx, vertical]

lemma imagZ_I_smul_vertical (v : Fin g → ℂ) : imagZ (Complex.I • vertical v) = 0 := by
  ext i j
  simp [imagZ_apply, symIdx, vertical]

lemma kahlerMetric_vertical_vertical (t : ℝ) {q : Coordinates g} (hq : 0 < (imagZ q).det)
    (v : Fin g → ℂ) :
    kahlerMetric t q (vertical v) (vertical v) =
      (t : ℂ) ^ 2 * dotProduct v (matC (imagZ q)⁻¹ *ᵥ (fun i => star (v i))) := by
  rw [kahlerMetric_eq_formula t hq]
  simp [kahlerMetricFormula, zMat_vertical, zMatConj_vertical, wVec_vertical, wVecConj_vertical]

lemma normalizedVerticalMetric_eq (t : ℝ) (ht : t ≠ 0) {p : Coordinates g} (hp : 0 < (imagZ p).det)
    (v : Fin g → ℂ) :
    normalizedVerticalMetric t p v v = dotProduct v (matC (imagZ p)⁻¹ *ᵥ (fun i => star (v i))) := by
  simp only [normalizedVerticalMetric, kahlerMetric_vertical_vertical t hp]
  have ht' : (t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht)
  exact mul_div_cancel_left₀ _ ht'

lemma invEntryDerivCLM_vertical (p : Coordinates g) (v : Fin g → ℂ) (i j : Fin g) :
    invEntryDerivCLM p i j (vertical v) = 0 := by
  rw [invEntryDerivCLM_apply, imagZ_vertical]
  simp

lemma invEntryDerivCLM_I_smul_vertical (p : Coordinates g) (v : Fin g → ℂ) (i j : Fin g) :
    invEntryDerivCLM p i j (Complex.I • vertical v) = 0 := by
  rw [invEntryDerivCLM_apply, imagZ_I_smul_vertical]
  simp

lemma dAnti_kahlerMetric_vertical_eq_zero (t : ℝ) {q : Coordinates g} (hq : 0 < (imagZ q).det)
    (v : Fin g → ℂ) :
    dAnti (fun r => kahlerMetric t r (vertical v) (vertical v)) q (vertical v) = 0 := by
  have hopen : IsOpen {r : Coordinates g | 0 < (imagZ r).det} :=
    isOpen_lt continuous_const continuous_det_imagZ
  have hev : (fun r => kahlerMetric t r (vertical v) (vertical v)) =ᶠ[nhds q]
      (fun r => (t : ℂ) ^ 2 * dotProduct v (matC (imagZ r)⁻¹ *ᵥ (fun i => star (v i)))) := by
    filter_upwards [hopen.mem_nhds hq] with r hr
    exact kahlerMetric_vertical_vertical t hr v
  have hne : (imagZ q).det ≠ 0 := ne_of_gt hq
  have hderiv : HasFDerivAt
      (fun r : Coordinates g => (t : ℂ) ^ 2 * dotProduct v (matC (imagZ r)⁻¹ *ᵥ (fun i => star (v i))))
      ((t : ℂ) ^ 2 • ∑ i : Fin g, ∑ j : Fin g,
        (v i * star (v j)) • Complex.ofRealCLM.comp (invEntryDerivCLM q i j)) q := by
    refine HasFDerivAt.const_mul (𝕜 := ℝ) ?_ ((t : ℂ) ^ 2)
    have hfun : (fun r : Coordinates g => dotProduct v (matC (imagZ r)⁻¹ *ᵥ (fun i => star (v i)))) =
        fun r => ∑ i : Fin g, ∑ j : Fin g, (v i * star (v j)) * matC (imagZ r)⁻¹ i j := by
      funext r
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hfun]
    refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
    exact (hasFDerivAt_matC_inv_entry hne i j).const_mul (v i * star (v j))
  have hf : fderiv ℝ (fun r => kahlerMetric t r (vertical v) (vertical v)) q =
      ((t : ℂ) ^ 2 • ∑ i : Fin g, ∑ j : Fin g,
        (v i * star (v j)) • Complex.ofRealCLM.comp (invEntryDerivCLM q i j)) := by
    rw [hev.fderiv_eq, hderiv.fderiv]
  simp [dAnti, hf, invEntryDerivCLM_vertical, invEntryDerivCLM_I_smul_vertical]

lemma mixed_eq_zero (t : ℝ) {p : Coordinates g} (hp : 0 < (imagZ p).det) (v : Fin g → ℂ) :
    dHol (fun q => dAnti (fun r => kahlerMetric t r (vertical v) (vertical v)) q (vertical v))
      p (vertical v) = 0 := by
  have hopen : IsOpen {q : Coordinates g | 0 < (imagZ q).det} :=
    isOpen_lt continuous_const continuous_det_imagZ
  have hev : (fun q => dAnti (fun r => kahlerMetric t r (vertical v) (vertical v)) q (vertical v)) =ᶠ[nhds p]
      (fun _ => (0 : ℂ)) := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact dAnti_kahlerMetric_vertical_eq_zero t hq v
  simp [dHol, hev.fderiv_eq]

lemma zMatConj_coordVector (k : CoordIndex g) : zMatConj (coordVector k) = zMat (coordVector k) := by
  ext i j
  simp only [zMatConj_apply, zMat_apply, coordVector]
  by_cases h : symIdx i j = k
  · simp [h]
  · simp [h]

lemma wVecConj_coordVector (k : CoordIndex g) : wVecConj (coordVector k) = wVec (coordVector k) := by
  ext i
  simp only [wVecConj, wVec, coordVector]
  by_cases h : Sum.inr i = k
  · simp [h]
  · simp [h]

lemma a_vec_eq (t : ℝ) {p : Coordinates g} (hp : 0 < (imagZ p).det) (v : Fin g → ℂ)
    (j : CoordIndex g) :
    dHol (fun q => kahlerMetric t q (vertical v) (coordVector j)) p (vertical v) =
      (Complex.I / 2) * (t : ℂ) ^ 2 *
        dotProduct v ((matC (imagZ p)⁻¹ * zMat (coordVector j) * matC (imagZ p)⁻¹) *ᵥ v) := by
  have hopen : IsOpen {q : Coordinates g | 0 < (imagZ q).det} :=
    isOpen_lt continuous_const continuous_det_imagZ
  have hev : (fun q => kahlerMetric t q (vertical v) (coordVector j)) =ᶠ[nhds p]
      (fun q => (t : ℂ) ^ 2 * dotProduct v (matC (imagZ q)⁻¹ *ᵥ wVec (coordVector j)) -
        (t : ℂ) ^ 2 * dotProduct v
          ((matC (imagZ q)⁻¹ * zMat (coordVector j) * matC (imagZ q)⁻¹) *ᵥ vecC (imagW q))) := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    rw [kahlerMetric_eq_formula t hq]
    simp only [kahlerMetricFormula, zMat_vertical, wVec_vertical, zMatConj_coordVector,
      wVecConj_coordVector, Matrix.zero_mulVec, sub_zero, Matrix.zero_mul,
      Matrix.trace_zero, mul_zero, add_zero, Matrix.mulVec_sub, dotProduct_sub, mul_sub,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hne : (imagZ p).det ≠ 0 := ne_of_gt hp
  have hd1 : HasFDerivAt
      (fun q : Coordinates g => (t : ℂ) ^ 2 * dotProduct v (matC (imagZ q)⁻¹ *ᵥ wVec (coordVector j)))
      ((t : ℂ) ^ 2 • ∑ r : Fin g, ∑ c : Fin g,
        (v r * wVec (coordVector j) c) • Complex.ofRealCLM.comp (invEntryDerivCLM p r c)) p := by
    refine HasFDerivAt.const_mul (𝕜 := ℝ) ?_ ((t : ℂ) ^ 2)
    have hfun : (fun q : Coordinates g => dotProduct v (matC (imagZ q)⁻¹ *ᵥ wVec (coordVector j))) =
        fun q => ∑ r : Fin g, ∑ c : Fin g, (v r * wVec (coordVector j) c) * matC (imagZ q)⁻¹ r c := by
      funext q
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [hfun]
    refine HasFDerivAt.fun_sum fun r _ => HasFDerivAt.fun_sum fun c _ => ?_
    exact (hasFDerivAt_matC_inv_entry hne r c).const_mul (v r * wVec (coordVector j) c)
  have hd2 : HasFDerivAt
      (fun q : Coordinates g => (t : ℂ) ^ 2 * dotProduct v
        ((matC (imagZ q)⁻¹ * zMat (coordVector j) * matC (imagZ q)⁻¹) *ᵥ vecC (imagW q)))
      ((t : ℂ) ^ 2 • ∑ r : Fin g, ∑ c : Fin g, ∑ k : Fin g, ∑ l : Fin g,
        (v r * zMat (coordVector j) k l) •
          ((matC (imagZ p)⁻¹ l c * vecC (imagW p) c) • Complex.ofRealCLM.comp (invEntryDerivCLM p r k) +
           (matC (imagZ p)⁻¹ r k * vecC (imagW p) c) • Complex.ofRealCLM.comp (invEntryDerivCLM p l c) +
           (matC (imagZ p)⁻¹ r k * matC (imagZ p)⁻¹ l c) • Complex.ofRealCLM.comp (imCoordCLM (Sum.inr c)))) p := by
    refine HasFDerivAt.const_mul (𝕜 := ℝ) ?_ ((t : ℂ) ^ 2)
    have hfun : (fun q : Coordinates g => dotProduct v
        ((matC (imagZ q)⁻¹ * zMat (coordVector j) * matC (imagZ q)⁻¹) *ᵥ vecC (imagW q))) =
        fun q => ∑ r : Fin g, ∑ c : Fin g, ∑ k : Fin g, ∑ l : Fin g,
          (v r * zMat (coordVector j) k l) * (matC (imagZ q)⁻¹ r k * matC (imagZ q)⁻¹ l c * vecC (imagW q) c) := by
      funext q
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hfun]
    refine HasFDerivAt.fun_sum fun r _ => HasFDerivAt.fun_sum fun c _ =>
      HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun l _ => ?_
    have h1 := (hasFDerivAt_matC_inv_entry hne r k).mul (hasFDerivAt_matC_inv_entry hne l c)
    have h2 := h1.mul (hasFDerivAt_vecC_entry c p)
    have h3 := h2.const_mul (v r * zMat (coordVector j) k l)
    refine h3.congr_fderiv ?_
    ext w
    simp
    ring
  have hf := hev.fderiv_eq.trans (hd1.sub hd2).fderiv
  simp only [dHol, hf, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, invEntryDerivCLM_vertical, invEntryDerivCLM_I_smul_vertical,
    imCoordCLM_apply, smul_eq_mul, Complex.ofReal_zero, mul_zero, zero_add, add_zero, zero_sub,
    Finset.sum_const_zero]
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    sub_eq_add_neg, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hc : ((vertical v (Sum.inr c)).im : ℂ) - Complex.I * (((Complex.I • vertical v) (Sum.inr c)).im : ℂ) =
      -Complex.I * v c := by
    simpa [vertical] using im_sub_I_mul_im_I_smul (v c)
  calc (-(↑t ^ 2 * (v r * zMat (coordVector j) l k *
            (matC (imagZ p)⁻¹ r l * matC (imagZ p)⁻¹ k c * ↑(vertical v (Sum.inr c)).im))) +
          -(Complex.I * -(↑t ^ 2 * (v r * zMat (coordVector j) l k *
            (matC (imagZ p)⁻¹ r l * matC (imagZ p)⁻¹ k c * ↑((Complex.I • vertical v) (Sum.inr c)).im))))) / 2
      = -(↑t ^ 2 / 2) * v r * zMat (coordVector j) l k *
          matC (imagZ p)⁻¹ r l * matC (imagZ p)⁻¹ k c *
          (↑(vertical v (Sum.inr c)).im - Complex.I * ↑((Complex.I • vertical v) (Sum.inr c)).im) := by ring
    _ = Complex.I / 2 * ↑t ^ 2 *
          (v r * (matC (imagZ p)⁻¹ r l * zMat (coordVector j) l k * matC (imagZ p)⁻¹ k c * v c)) := by
          rw [hc]; ring

lemma b_vec_eq (t : ℝ) {p : Coordinates g} (hp : 0 < (imagZ p).det) (v : Fin g → ℂ)
    (i : CoordIndex g) :
    dAnti (fun q => kahlerMetric t q (coordVector i) (vertical v)) p (vertical v) =
      -(Complex.I / 2) * (t : ℂ) ^ 2 *
        dotProduct (fun r => star (v r))
          ((matC (imagZ p)⁻¹ * zMat (coordVector i) * matC (imagZ p)⁻¹) *ᵥ (fun r => star (v r))) := by
  have hopen : IsOpen {q : Coordinates g | 0 < (imagZ q).det} :=
    isOpen_lt continuous_const continuous_det_imagZ
  have hsymm : ∀ q : Coordinates g, 0 < (imagZ q).det → (matC (imagZ q)⁻¹).IsSymm :=
    fun q _ => matC_isSymm (imagZ_isSymm q).inv
  have hZi : (zMat (coordVector i)).IsSymm := zMat_isSymm (coordVector i)
  have hev : (fun q => kahlerMetric t q (coordVector i) (vertical v)) =ᶠ[nhds p]
      (fun q => (t : ℂ) ^ 2 * dotProduct (wVec (coordVector i))
          (matC (imagZ q)⁻¹ *ᵥ (fun r => star (v r))) -
        (t : ℂ) ^ 2 * dotProduct (fun r => star (v r))
          ((matC (imagZ q)⁻¹ * zMat (coordVector i) * matC (imagZ q)⁻¹) *ᵥ vecC (imagW q))) := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    rw [kahlerMetric_eq_formula t hq]
    simp only [kahlerMetricFormula, zMatConj_vertical, wVecConj_vertical, Matrix.zero_mulVec,
      sub_zero, Matrix.trace_zero, mul_zero, add_zero, sub_dotProduct, mul_sub]
    congr 2
    symm
    rw [Matrix.mul_assoc, dotProduct_mul_mulVec_symm (hsymm q hq), ← Matrix.mulVec_mulVec, dotProduct_comm]
  have hne : (imagZ p).det ≠ 0 := ne_of_gt hp
  have hd1 : HasFDerivAt
      (fun q : Coordinates g => (t : ℂ) ^ 2 * dotProduct (wVec (coordVector i))
        (matC (imagZ q)⁻¹ *ᵥ (fun r => star (v r))))
      ((t : ℂ) ^ 2 • ∑ r : Fin g, ∑ c : Fin g,
        (wVec (coordVector i) r * star (v c)) • Complex.ofRealCLM.comp (invEntryDerivCLM p r c)) p := by
    refine HasFDerivAt.const_mul (𝕜 := ℝ) ?_ ((t : ℂ) ^ 2)
    have hfun : (fun q : Coordinates g => dotProduct (wVec (coordVector i))
        (matC (imagZ q)⁻¹ *ᵥ (fun r => star (v r)))) =
        fun q => ∑ r : Fin g, ∑ c : Fin g, (wVec (coordVector i) r * star (v c)) * matC (imagZ q)⁻¹ r c := by
      funext q
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [hfun]
    refine HasFDerivAt.fun_sum fun r _ => HasFDerivAt.fun_sum fun c _ => ?_
    exact (hasFDerivAt_matC_inv_entry hne r c).const_mul (wVec (coordVector i) r * star (v c))
  have hd2 : HasFDerivAt
      (fun q : Coordinates g => (t : ℂ) ^ 2 * dotProduct (fun r => star (v r))
        ((matC (imagZ q)⁻¹ * zMat (coordVector i) * matC (imagZ q)⁻¹) *ᵥ vecC (imagW q)))
      ((t : ℂ) ^ 2 • ∑ r : Fin g, ∑ c : Fin g, ∑ k : Fin g, ∑ l : Fin g,
        (star (v r) * zMat (coordVector i) k l) •
          ((matC (imagZ p)⁻¹ l c * vecC (imagW p) c) • Complex.ofRealCLM.comp (invEntryDerivCLM p r k) +
           (matC (imagZ p)⁻¹ r k * vecC (imagW p) c) • Complex.ofRealCLM.comp (invEntryDerivCLM p l c) +
           (matC (imagZ p)⁻¹ r k * matC (imagZ p)⁻¹ l c) • Complex.ofRealCLM.comp (imCoordCLM (Sum.inr c)))) p := by
    refine HasFDerivAt.const_mul (𝕜 := ℝ) ?_ ((t : ℂ) ^ 2)
    have hfun : (fun q : Coordinates g => dotProduct (fun r => star (v r))
        ((matC (imagZ q)⁻¹ * zMat (coordVector i) * matC (imagZ q)⁻¹) *ᵥ vecC (imagW q))) =
        fun q => ∑ r : Fin g, ∑ c : Fin g, ∑ k : Fin g, ∑ l : Fin g,
          (star (v r) * zMat (coordVector i) k l) * (matC (imagZ q)⁻¹ r k * matC (imagZ q)⁻¹ l c * vecC (imagW q) c) := by
      funext q
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hfun]
    refine HasFDerivAt.fun_sum fun r _ => HasFDerivAt.fun_sum fun c _ =>
      HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun l _ => ?_
    have h1 := (hasFDerivAt_matC_inv_entry hne r k).mul (hasFDerivAt_matC_inv_entry hne l c)
    have h2 := h1.mul (hasFDerivAt_vecC_entry c p)
    have h3 := h2.const_mul (star (v r) * zMat (coordVector i) k l)
    refine h3.congr_fderiv ?_
    ext w
    simp
    ring
  have hf := hev.fderiv_eq.trans (hd1.sub hd2).fderiv
  simp only [dAnti, hf, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, invEntryDerivCLM_vertical, invEntryDerivCLM_I_smul_vertical,
    imCoordCLM_apply, smul_eq_mul, Complex.ofReal_zero, mul_zero, zero_add, add_zero, zero_sub,
    Finset.sum_const_zero]
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hc : ((vertical v (Sum.inr c)).im : ℂ) + Complex.I * (((Complex.I • vertical v) (Sum.inr c)).im : ℂ) =
      Complex.I * star (v c) := by
    simpa [vertical] using im_add_I_mul_im_I_smul (v c)
  calc (-(↑t ^ 2 * (star (v r) * zMat (coordVector i) l k *
            (matC (imagZ p)⁻¹ r l * matC (imagZ p)⁻¹ k c * ↑(vertical v (Sum.inr c)).im))) +
          Complex.I * -(↑t ^ 2 * (star (v r) * zMat (coordVector i) l k *
            (matC (imagZ p)⁻¹ r l * matC (imagZ p)⁻¹ k c * ↑((Complex.I • vertical v) (Sum.inr c)).im)))) / 2
      = -(↑t ^ 2 / 2) * star (v r) * zMat (coordVector i) l k *
          matC (imagZ p)⁻¹ r l * matC (imagZ p)⁻¹ k c *
          (↑(vertical v (Sum.inr c)).im + Complex.I * ↑((Complex.I • vertical v) (Sum.inr c)).im) := by ring
    _ = -(Complex.I / 2) * ↑t ^ 2 *
          (star (v r) * (matC (imagZ p)⁻¹ r l * zMat (coordVector i) l k * matC (imagZ p)⁻¹ k c * star (v c))) := by
          rw [hc]; ring

/-! ### Step 4: Metric matrix action, invertibility, and explicit solution -/

lemma sum_smul_zMat_coordVector (x : Coordinates g) :
    ∑ j : CoordIndex g, x j • zMat (coordVector j) = zMat x := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, zMat_apply, coordVector,
    Pi.single_apply]
  simp

lemma sum_smul_wVec_coordVector (x : Coordinates g) :
    ∑ j : CoordIndex g, x j • wVec (coordVector j) = wVec x := by
  ext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wVec, coordVector, Pi.single_apply]
  simp

lemma metricMatrix_mulVec_apply (t : ℝ) {p : Coordinates g} (hp : 0 < (imagZ p).det)
    (x : Coordinates g) (i : CoordIndex g) :
    (metricMatrix t p *ᵥ x) i =
      let Yinv := matC (imagZ p)⁻¹
      let y := vecC (imagW p)
      (t : ℂ) ^ 2 * dotProduct (wVec (coordVector i) - zMat (coordVector i) *ᵥ (Yinv *ᵥ y))
          (Yinv *ᵥ (wVec x - zMat x *ᵥ (Yinv *ᵥ y))) +
        (1 / 4 : ℂ) * (Yinv * zMat (coordVector i) * Yinv * zMat x).trace := by
  simp only [Matrix.mulVec, dotProduct, metricMatrix, Matrix.of_apply]
  have hentry : ∀ j : CoordIndex g,
      kahlerMetric t p (coordVector i) (coordVector j) * x j =
      (t : ℂ) ^ 2 * dotProduct (wVec (coordVector i) - zMat (coordVector i) *ᵥ (matC (imagZ p)⁻¹ *ᵥ vecC (imagW p)))
          (matC (imagZ p)⁻¹ *ᵥ (x j • wVec (coordVector j) - (x j • zMat (coordVector j)) *ᵥ (matC (imagZ p)⁻¹ *ᵥ vecC (imagW p)))) +
        (1 / 4 : ℂ) * (matC (imagZ p)⁻¹ * zMat (coordVector i) * matC (imagZ p)⁻¹ * (x j • zMat (coordVector j))).trace := by
    intro j
    rw [kahlerMetric_eq_formula t hp]
    simp only [kahlerMetricFormula, zMatConj_coordVector, wVecConj_coordVector,
      Matrix.smul_mulVec, ← smul_sub, Matrix.mulVec_smul, dotProduct_smul,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    ring
  simp_rw [hentry, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.mul_sum]
    congr 1
    rw [← dotProduct_sum, ← Matrix.mulVec_sum, Finset.sum_sub_distrib,
      sum_smul_wVec_coordVector, ← Matrix.sum_mulVec, sum_smul_zMat_coordVector]
    rfl
  · rw [← Finset.mul_sum]
    congr 1
    simp only [Matrix.trace, Matrix.diag]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Matrix.sum_apply, ← Matrix.mul_sum, sum_smul_zMat_coordVector]

lemma trace_zMat_coordVector_mul_eq_zero {M : Matrix (Fin g) (Fin g) ℂ} (hM : M.IsSymm)
    (h : ∀ α : {ij : Fin g × Fin g // ij.1 ≤ ij.2},
      (zMat (coordVector (Sum.inl α)) * M).trace = 0) : M = 0 := by
  ext r c
  have hrc : ∀ a b : Fin g, a ≤ b → M a b = 0 := by
    intro a b hab
    have h0 := h ⟨(a, b), hab⟩
    by_cases hEq : a = b
    · subst hEq
      have htr : (zMat (coordVector (Sum.inl ⟨(a, a), le_rfl⟩)) * M).trace = M a a := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, zMat_apply, coordVector, symIdx,
          Pi.single_apply]
        have hcond : ∀ x y : Fin g,
            (if (Sum.inl ⟨(min x y, max x y), le_trans (min_le_left x y) (le_max_left x y)⟩ : CoordIndex g) =
                Sum.inl ⟨(a, a), le_rfl⟩ then (1 : ℂ) else 0) =
            if x = a ∧ y = a then 1 else 0 := by
          intro x y
          split_ifs with h1 h2 h2
          · rfl
          · exfalso
            simp only [Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h1
            have hxa : x = a := le_antisymm (le_trans (le_max_left x y) h1.2.le) (le_trans h1.1.ge (min_le_left x y))
            have hya : y = a := le_antisymm (le_trans (le_max_right x y) h1.2.le) (le_trans h1.1.ge (min_le_right x y))
            exact h2 ⟨hxa, hya⟩
          · exfalso
            rcases h2 with ⟨rfl, rfl⟩
            exact h1 (by simp)
          · rfl
        simp_rw [hcond]
        simp [ite_and]
      rw [htr] at h0
      exact h0
    · have hlt : a < b := lt_of_le_of_ne hab hEq
      have htr : (zMat (coordVector (Sum.inl ⟨(a, b), hab⟩)) * M).trace = 2 * M a b := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, zMat_apply, coordVector, symIdx,
          Pi.single_apply]
        have hcond : ∀ x y : Fin g,
            (if (Sum.inl ⟨(min x y, max x y), le_trans (min_le_left x y) (le_max_left x y)⟩ : CoordIndex g) =
                Sum.inl ⟨(a, b), hab⟩ then (1 : ℂ) else 0) =
            (if x = a ∧ y = b then 1 else 0) + (if x = b ∧ y = a then 1 else 0) := by
          intro x y
          by_cases h1 : x = a ∧ y = b
          · rcases h1 with ⟨hx, hy⟩
            subst hx; subst hy
            have hne : ¬(x = y ∧ y = x) := fun h => hEq h.1
            simp [hne, min_eq_left hab, max_eq_right hab]
          · by_cases h2 : x = b ∧ y = a
            · rcases h2 with ⟨hx, hy⟩
              subst hx; subst hy
              simp [h1, min_eq_right hab, max_eq_left hab]
            · have hneq : (Sum.inl ⟨(min x y, max x y), le_trans (min_le_left x y) (le_max_left x y)⟩ : CoordIndex g) ≠
                  Sum.inl ⟨(a, b), hab⟩ := by
                intro heq
                simp only [Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at heq
                rcases le_total x y with hxy | hyx
                · rw [min_eq_left hxy, max_eq_right hxy] at heq
                  exact h1 heq
                · rw [min_eq_right hyx, max_eq_left hyx] at heq
                  exact h2 ⟨heq.2, heq.1⟩
              simp [h1, h2, hneq]
        simp_rw [hcond, add_mul, Finset.sum_add_distrib]
        have h1 : (∑ x : Fin g, ∑ y : Fin g, (if x = a ∧ y = b then (1 : ℂ) else 0) * M y x) = M b a := by
          simp [ite_and]
        have h2 : (∑ x : Fin g, ∑ y : Fin g, (if x = b ∧ y = a then (1 : ℂ) else 0) * M y x) = M a b := by
          simp [ite_and]
        rw [h1, h2]
        have hba : M b a = M a b := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hM a) b
        rw [hba]
        ring
      rw [htr] at h0
      exact (mul_eq_zero.mp h0).resolve_left two_ne_zero
  rcases le_total r c with hle | hle
  · exact hrc r c hle
  · have hcr : M r c = M c r := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hM c) r
    rw [hcr]
    exact hrc c r hle

lemma metricMatrix_mulVec_injective (t : ℝ) (ht : t ≠ 0) {p : Coordinates g}
    (hp : 0 < (imagZ p).det) :
    Function.Injective (metricMatrix t p).mulVec := by
  intro x₁ x₂ hx
  have hsub : metricMatrix t p *ᵥ (x₁ - x₂) = 0 := by
    rw [Matrix.mulVec_sub, hx, sub_self]
  suffices hzero : ∀ x : Coordinates g, metricMatrix t p *ᵥ x = 0 → x = 0 from
    sub_eq_zero.mp (hzero (x₁ - x₂) hsub)
  intro x hx0
  have hne : (imagZ p).det ≠ 0 := ne_of_gt hp
  have hYunit : IsUnit (imagZ p).det := isUnit_iff_ne_zero.mpr hne
  have hYYinv : matC (imagZ p) * matC (imagZ p)⁻¹ = 1 := by
    rw [← matC_mul, Matrix.mul_nonsing_inv _ hYunit, matC_one]
  have hYinvY : matC (imagZ p)⁻¹ * matC (imagZ p) = 1 := by
    rw [← matC_mul, Matrix.nonsing_inv_mul _ hYunit, matC_one]
  have ht2 : (t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht)
  -- Step 1: fiber block gives wVec x = zMat x *ᵥ (Yinv *ᵥ y)
  have hw : wVec x - zMat x *ᵥ (matC (imagZ p)⁻¹ *ᵥ vecC (imagW p)) = 0 := by
    have hYinv_w : matC (imagZ p)⁻¹ *ᵥ (wVec x - zMat x *ᵥ (matC (imagZ p)⁻¹ *ᵥ vecC (imagW p))) = 0 := by
      ext k
      have hk := congrFun hx0 (Sum.inr k)
      rw [metricMatrix_mulVec_apply t hp] at hk
      dsimp only at hk
      have hz0 : zMat (coordVector (Sum.inr k)) = 0 := by
        ext r c
        simp [zMat_apply, symIdx, coordVector]
      have hw0 : wVec (coordVector (Sum.inr k)) = Pi.single k 1 := by
        ext r
        simp [wVec, coordVector, Pi.single_apply]
      rw [hz0, hw0] at hk
      simp only [Matrix.zero_mulVec, sub_zero,
        Matrix.trace_zero, mul_zero, add_zero, Pi.zero_apply, dotProduct, Pi.single_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
      exact (mul_eq_zero.mp hk).resolve_left ht2
    calc wVec x - zMat x *ᵥ (matC (imagZ p)⁻¹ *ᵥ vecC (imagW p))
        = (matC (imagZ p) * matC (imagZ p)⁻¹) *ᵥ
            (wVec x - zMat x *ᵥ (matC (imagZ p)⁻¹ *ᵥ vecC (imagW p))) := by rw [hYYinv, Matrix.one_mulVec]
      _ = matC (imagZ p) *ᵥ (matC (imagZ p)⁻¹ *ᵥ
            (wVec x - zMat x *ᵥ (matC (imagZ p)⁻¹ *ᵥ vecC (imagW p)))) := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hYinv_w, Matrix.mulVec_zero]
  -- Step 2: base block gives Yinv * zMat x * Yinv = 0
  have hM0 : matC (imagZ p)⁻¹ * zMat x * matC (imagZ p)⁻¹ = 0 := by
    have hMsymm : (matC (imagZ p)⁻¹ * zMat x * matC (imagZ p)⁻¹).IsSymm := by
      have hsymm : (matC (imagZ p)⁻¹).IsSymm := matC_isSymm (imagZ_isSymm p).inv
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hsymm.eq, (zMat_isSymm x).eq,
        Matrix.mul_assoc]
    refine trace_zMat_coordVector_mul_eq_zero hMsymm fun α => ?_
    have hα := congrFun hx0 (Sum.inl α)
    rw [metricMatrix_mulVec_apply t hp] at hα
    dsimp only at hα
    rw [hw] at hα
    simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, zero_add, Pi.zero_apply] at hα
    have htr0 : (matC (imagZ p)⁻¹ * zMat (coordVector (Sum.inl α)) * matC (imagZ p)⁻¹ * zMat x).trace = 0 :=
      (mul_eq_zero.mp hα).resolve_left (by norm_num)
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm] at htr0
    simpa [Matrix.mul_assoc] using htr0
  -- Step 3: zMat x = 0, hence x = 0
  have hzMat0 : zMat x = 0 := by
    calc zMat x
        = matC (imagZ p) * (matC (imagZ p)⁻¹ * zMat x * matC (imagZ p)⁻¹) * matC (imagZ p) := by
            simp only [← Matrix.mul_assoc, hYYinv, Matrix.one_mul]
            rw [Matrix.mul_assoc, hYinvY, Matrix.mul_one]
      _ = 0 := by rw [hM0, Matrix.mul_zero, Matrix.zero_mul]
  have hwVec0 : wVec x = 0 := by
    rw [hzMat0, Matrix.zero_mulVec, sub_zero] at hw
    exact hw
  ext k
  cases k with
  | inl α =>
    have h := congrFun (congrFun hzMat0 α.1.1) α.1.2
    simpa [zMat_apply, symIdx, min_eq_left α.2, max_eq_right α.2] using h
  | inr r =>
    exact congrFun hwVec0 r

lemma isUnit_det_metricMatrix (t : ℝ) (ht : t ≠ 0) {p : Coordinates g}
    (hp : 0 < (imagZ p).det) :
    IsUnit (metricMatrix t p).det := by
  have hinj : Function.Injective (Matrix.mulVecLin (metricMatrix t p)) :=
    metricMatrix_mulVec_injective t ht hp
  have hbij : Function.Bijective (Matrix.mulVecLin (metricMatrix t p)) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e := LinearEquiv.ofBijective (Matrix.mulVecLin (metricMatrix t p)) hbij
  let B : Matrix (CoordIndex g) (CoordIndex g) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hmul : B * metricMatrix t p = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    simp only [Matrix.toLin'_apply, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : B *ᵥ (metricMatrix t p *ᵥ x) = e.symm (e x) := by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
      rfl
    rw [h1, e.symm_apply_apply]
  have hdet : B.det * (metricMatrix t p).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hdet)

/-- Explicit solution vector `x` to `metricMatrix t p *ᵥ x = b`. -/
noncomputable def solVec (t : ℝ) (p : Coordinates g) (v : Fin g → ℂ) : Coordinates g
  | Sum.inl α => -2 * Complex.I * (t : ℂ) ^ 2 * star (v α.1.1) * star (v α.1.2)
  | Sum.inr k =>
      -2 * Complex.I * (t : ℂ) ^ 2 *
        dotProduct (fun r => star (v r)) (matC (imagZ p)⁻¹ *ᵥ vecC (imagW p)) * star (v k)

lemma zMat_solVec (t : ℝ) (p : Coordinates g) (v : Fin g → ℂ) :
    zMat (solVec t p v) =
      (-2 * Complex.I * (t : ℂ) ^ 2) • Matrix.vecMulVec (fun r => star (v r)) (fun r => star (v r)) := by
  ext r c
  simp only [zMat_apply, symIdx, solVec, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  rcases le_total r c with hle | hle
  · simp [min_eq_left hle, max_eq_right hle, mul_assoc]
  · simp [min_eq_right hle, max_eq_left hle]
    ring

lemma wVec_solVec (t : ℝ) (p : Coordinates g) (v : Fin g → ℂ) :
    wVec (solVec t p v) = zMat (solVec t p v) *ᵥ (matC (imagZ p)⁻¹ *ᵥ vecC (imagW p)) := by
  ext k
  rw [zMat_solVec]
  simp only [wVec, solVec, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  ring

lemma metricMatrix_mulVec_solVec (t : ℝ) {p : Coordinates g} (hp : 0 < (imagZ p).det)
    (v : Fin g → ℂ) :
    metricMatrix t p *ᵥ solVec t p v =
      fun i => dAnti (fun q => kahlerMetric t q (coordVector i) (vertical v)) p (vertical v) := by
  ext i
  rw [metricMatrix_mulVec_apply t hp]
  dsimp only
  rw [wVec_solVec, sub_self, Matrix.mulVec_zero,
    dotProduct_zero, mul_zero, zero_add, b_vec_eq t hp, zMat_solVec]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have htr : (matC (imagZ p)⁻¹ * zMat (coordVector i) * matC (imagZ p)⁻¹ *
      Matrix.vecMulVec (fun r => star (v r)) (fun r => star (v r))).trace =
      dotProduct (fun r => star (v r))
        ((matC (imagZ p)⁻¹ * zMat (coordVector i) * matC (imagZ p)⁻¹) *ᵥ (fun r => star (v r))) := by
    set M := matC (imagZ p)⁻¹ * zMat (coordVector i) * matC (imagZ p)⁻¹
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [htr]
  ring

lemma star_dotProduct_matC_inv (p : Coordinates g) (v : Fin g → ℂ) :
    dotProduct (fun r => star (v r)) (matC (imagZ p)⁻¹ *ᵥ v) =
      star (dotProduct v (matC (imagZ p)⁻¹ *ᵥ (fun r => star (v r)))) := by
  simp only [dotProduct, Matrix.mulVec, matC, Matrix.map_apply, star_sum, star_mul',
    Complex.star_def, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]

theorem main_proof :
    ∀ (g : ℕ), 0 < g →
    ∀ (t : ℝ), t ≠ 0 →
    ∀ (p : Coordinates g), (imagZ p).PosDef →
    ∀ (v : Fin g → ℂ),
      verticalCurvature t p v =
        Complex.ofReal (t ^ 4 * ‖normalizedVerticalMetric t p v v‖ ^ 2) := by
  intro g _ t ht p hpos v
  have hp : 0 < (imagZ p).det := hpos.det_pos
  have hGunit : IsUnit (metricMatrix t p).det := isUnit_det_metricMatrix t ht hp
  simp only [verticalCurvature, mixed_eq_zero t hp v, sub_zero]
  have hinvb : (metricMatrix t p)⁻¹ *ᵥ
      (fun i => dAnti (fun q => kahlerMetric t q (coordVector i) (vertical v)) p (vertical v)) =
      solVec t p v := by
    rw [← metricMatrix_mulVec_solVec t hp v, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hGunit, Matrix.one_mulVec]
  rw [hinvb]
  simp_rw [a_vec_eq t hp v]
  have hdot : dotProduct
      (fun j => (Complex.I / 2) * (t : ℂ) ^ 2 *
        dotProduct v ((matC (imagZ p)⁻¹ * zMat (coordVector j) * matC (imagZ p)⁻¹) *ᵥ v))
      (solVec t p v) =
      (Complex.I / 2) * (t : ℂ) ^ 2 *
        dotProduct v ((matC (imagZ p)⁻¹ * zMat (solVec t p v) * matC (imagZ p)⁻¹) *ᵥ v) := by
    have hlin : ∀ j : CoordIndex g,
        (Complex.I / 2) * (t : ℂ) ^ 2 *
          dotProduct v ((matC (imagZ p)⁻¹ * zMat (coordVector j) * matC (imagZ p)⁻¹) *ᵥ v) *
          solVec t p v j =
        (Complex.I / 2) * (t : ℂ) ^ 2 *
          dotProduct v ((matC (imagZ p)⁻¹ * (solVec t p v j • zMat (coordVector j)) * matC (imagZ p)⁻¹) *ᵥ v) := by
      intro j
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      ring
    calc dotProduct
          (fun j => (Complex.I / 2) * (t : ℂ) ^ 2 *
            dotProduct v ((matC (imagZ p)⁻¹ * zMat (coordVector j) * matC (imagZ p)⁻¹) *ᵥ v))
          (solVec t p v)
        = ∑ j : CoordIndex g,
          (Complex.I / 2) * (t : ℂ) ^ 2 *
            dotProduct v ((matC (imagZ p)⁻¹ * (solVec t p v j • zMat (coordVector j)) * matC (imagZ p)⁻¹) *ᵥ v) := by
          simp only [dotProduct]
          exact Finset.sum_congr rfl fun j _ => hlin j
      _ = (Complex.I / 2) * (t : ℂ) ^ 2 *
          dotProduct v ((matC (imagZ p)⁻¹ * zMat (solVec t p v) * matC (imagZ p)⁻¹) *ᵥ v) := by
          rw [← Finset.mul_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, ← Matrix.sum_mul,
            ← Matrix.mul_sum, sum_smul_zMat_coordVector]
  rw [hdot, zMat_solVec]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hrank1 : dotProduct v ((matC (imagZ p)⁻¹ *
      Matrix.vecMulVec (fun r => star (v r)) (fun r => star (v r)) * matC (imagZ p)⁻¹) *ᵥ v) =
      dotProduct v (matC (imagZ p)⁻¹ *ᵥ (fun r => star (v r))) *
        dotProduct (fun r => star (v r)) (matC (imagZ p)⁻¹ *ᵥ v) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hv : Matrix.vecMulVec (fun r => star (v r)) (fun r => star (v r)) *ᵥ (matC (imagZ p)⁻¹ *ᵥ v) =
        dotProduct (fun r => star (v r)) (matC (imagZ p)⁻¹ *ᵥ v) • (fun r => star (v r)) := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [hv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
  rw [hrank1, star_dotProduct_matC_inv, normalizedVerticalMetric_eq t ht hp v]
  set z : ℂ := dotProduct v (matC (imagZ p)⁻¹ *ᵥ (fun r => star (v r)))
  have hz : z * star z = Complex.ofReal (‖z‖ ^ 2) := by
    simpa [Complex.star_def] using Complex.mul_conj' z
  calc (Complex.I / 2) * (t : ℂ) ^ 2 * (-2 * Complex.I * (t : ℂ) ^ 2 * (z * star z))
      = (t : ℂ) ^ 4 * (z * star z) := by
        ring_nf
        simp [Complex.I_sq]
    _ = (t : ℂ) ^ 4 * Complex.ofReal (‖z‖ ^ 2) := by rw [hz]
    _ = Complex.ofReal (t ^ 4 * ‖z‖ ^ 2) := by push_cast; ring

end OMA.P_mo_375801

theorem OMA.solution : type_of% @OMA.S_mo_375801.main :=
  OMA.P_mo_375801.main_proof
