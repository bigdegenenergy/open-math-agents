import OMAStatements.S_mo_444803

open OMA.S_mo_444803 MeasureTheory Set Filter Topology
open scoped ContDiff BigOperators NNReal ENNReal

namespace OMA.P_mo_444803

/-! ## Section 1: Euclidean norm squared and exterior ball domain -/

def normSq (x : Space) : ℝ := ∑ i : Fin 3, (x i) ^ 2

lemma normSq_nonneg (x : Space) : 0 ≤ normSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma normSq_eq_zero_iff (x : Space) : normSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hi : (x i) ^ 2 = 0 := by
      have hle := Finset.single_le_sum (f := fun j : Fin 3 => (x j) ^ 2)
        (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      unfold normSq at h
      linarith [sq_nonneg (x i)]
    exact sq_eq_zero_iff.mp hi
  · rintro rfl
    simp [normSq]

lemma normSq_pos_of_ne_zero {x : Space} (hx : x ≠ 0) : 0 < normSq x :=
  lt_of_le_of_ne (normSq_nonneg x) (fun h => hx ((normSq_eq_zero_iff x).mp h.symm))

lemma contDiff_normSq : ContDiff ℝ ∞ normSq := by
  unfold normSq
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2

lemma continuous_normSq : Continuous normSq := contDiff_normSq.continuous

lemma normSq_sub_le (x y : Space) : normSq (x - y) ≤ 2 * normSq x + 2 * normSq y := by
  unfold normSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (x i + y i)]

lemma sq_le_normSq (x : Space) (i : Fin 3) : (x i) ^ 2 ≤ normSq x :=
  Finset.single_le_sum (f := fun j : Fin 3 => (x j) ^ 2)
    (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

lemma normSq_le_three_mul_norm_sq (x : Space) : normSq x ≤ 3 * ‖x‖ ^ 2 := by
  unfold normSq
  calc ∑ i : Fin 3, (x i) ^ 2
      ≤ ∑ _i : Fin 3, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) 2
    _ = 3 * ‖x‖ ^ 2 := by simp

lemma norm_sq_le_normSq (x : Space) : ‖x‖ ^ 2 ≤ normSq x := by
  rw [Pi.norm_def]
  rcases Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun j : Fin 3 => ‖x j‖₊) with ⟨i, _, hi⟩
  rw [hi]
  simpa [Real.norm_eq_abs, sq_abs] using sq_le_normSq x i

def extBall (p : Space) : Set Space := {x | 1 < normSq (x - p)}

lemma isOpen_extBall (p : Space) : IsOpen (extBall p) :=
  isOpen_lt continuous_const (continuous_normSq.comp (continuous_id.sub continuous_const))

lemma extBall_ne_univ (p : Space) : extBall p ≠ univ := by
  intro h
  have hp : p ∈ extBall p := h ▸ mem_univ p
  simp [extBall, normSq] at hp
  linarith

noncomputable def eR (θ φ : ℝ) : Space :=
  fun i => match i with
    | ⟨0, _⟩ => Real.sin θ * Real.cos φ
    | ⟨1, _⟩ => Real.sin θ * Real.sin φ
    | ⟨2, _⟩ => Real.cos θ

noncomputable def eTheta (θ φ : ℝ) : Space :=
  fun i => match i with
    | ⟨0, _⟩ => Real.cos θ * Real.cos φ
    | ⟨1, _⟩ => Real.cos θ * Real.sin φ
    | ⟨2, _⟩ => -Real.sin θ

noncomputable def ePhi (φ : ℝ) : Space :=
  fun i => match i with
    | ⟨0, _⟩ => -Real.sin φ
    | ⟨1, _⟩ => Real.cos φ
    | ⟨2, _⟩ => 0

noncomputable def sph (r θ φ : ℝ) : Space := r • eR θ φ

lemma normSq_eR (θ φ : ℝ) : normSq (eR θ φ) = 1 := by
  simp only [normSq, Fin.sum_univ_three, eR]
  have h1 := Real.sin_sq_add_cos_sq φ
  have h2 := Real.sin_sq_add_cos_sq θ
  nlinarith

lemma normSq_sph (r θ φ : ℝ) : normSq (sph r θ φ) = r ^ 2 := by
  simp only [normSq, sph, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [show (∑ i : Fin 3, eR θ φ i ^ 2) = normSq (eR θ φ) from rfl, normSq_eR, mul_one]

lemma continuous_sph_tuple : Continuous (fun t : ℝ × ℝ × ℝ => sph t.1 t.2.1 t.2.2) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [sph, eR] <;> fun_prop

lemma exists_sph_eq (v : Space) :
    ∃ θ ∈ Icc (0 : ℝ) Real.pi, ∃ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      sph (Real.sqrt (normSq v)) θ φ = v := by
  set r := Real.sqrt (normSq v)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  by_cases hr0 : r = 0
  · refine ⟨0, ⟨le_refl _, Real.pi_pos.le⟩, 0, ⟨le_refl _, by positivity⟩, ?_⟩
    have hv : v = 0 := (normSq_eq_zero_iff v).mp (by
      have := Real.sq_sqrt (normSq_nonneg v)
      nlinarith)
    simp [sph, hr0, hv]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
    have hr_sq : r ^ 2 = normSq v := Real.sq_sqrt (normSq_nonneg v)
    have hv2_le : |v 2 / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
      have : (v 2) ^ 2 ≤ r ^ 2 := by rw [hr_sq]; exact sq_le_normSq v 2
      nlinarith [sq_abs (v 2), abs_nonneg (v 2)]
    have hv2_mem : v 2 / r ∈ Icc (-1 : ℝ) 1 := abs_le.mp hv2_le
    set θ := Real.arccos (v 2 / r)
    have hθ_mem : θ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hcosθ : Real.cos θ = v 2 / r := Real.cos_arccos hv2_mem.1 hv2_mem.2
    have hsinθ_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ_mem
    have hsinθ_sq : (r * Real.sin θ) ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      have h1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have h2 : normSq v = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
        simp [normSq, Fin.sum_univ_three]
      rw [mul_pow]
      have hrcos : r ^ 2 * Real.cos θ ^ 2 = (v 2) ^ 2 := by
        rw [hcosθ, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hr0)]
      nlinarith
    set ρ := r * Real.sin θ
    have hρ_nonneg : 0 ≤ ρ := mul_nonneg hr_nonneg hsinθ_nonneg
    by_cases hρ0 : ρ = 0
    · refine ⟨θ, hθ_mem, 0, ⟨le_refl _, by positivity⟩, ?_⟩
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      funext i
      fin_cases i
      · simp [sph, eR, hv0]; exact mul_eq_zero.mp hρ0
      · simp [sph, eR, hv1]
      · simp [sph, eR, hcosθ, mul_div_cancel₀ _ hr0]
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nonneg (Ne.symm hρ0)
      have hv0_mem : v 0 / ρ ∈ Icc (-1 : ℝ) 1 := by
        apply abs_le.mp
        rw [abs_div, abs_of_pos hρ_pos, div_le_one hρ_pos]
        nlinarith [sq_abs (v 0), abs_nonneg (v 0), sq_nonneg (v 1)]
      set φ₀ := Real.arccos (v 0 / ρ)
      have hφ₀_mem : φ₀ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      have hcosφ₀ : Real.cos φ₀ = v 0 / ρ := Real.cos_arccos hv0_mem.1 hv0_mem.2
      have hsinφ₀_sq : (ρ * Real.sin φ₀) ^ 2 = (v 1) ^ 2 := by
        have h1 : Real.sin φ₀ ^ 2 + Real.cos φ₀ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ₀
        have hrcos : ρ ^ 2 * Real.cos φ₀ ^ 2 = (v 0) ^ 2 := by
          rw [hcosφ₀, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hρ0)]
        rw [mul_pow]; nlinarith
      have hsinφ₀_nonneg : 0 ≤ Real.sin φ₀ := Real.sin_nonneg_of_mem_Icc hφ₀_mem
      by_cases hv1 : 0 ≤ v 1
      · refine ⟨θ, hθ_mem, φ₀, ⟨hφ₀_mem.1, by linarith [hφ₀_mem.2, Real.pi_pos]⟩, ?_⟩
        have hsinφ₀ : ρ * Real.sin φ₀ = v 1 := by
          nlinarith [mul_nonneg hρ_nonneg hsinφ₀_nonneg]
        funext i; fin_cases i
        · simp [sph, eR, ← mul_assoc, show r * Real.sin θ = ρ from rfl, hcosφ₀,
            mul_div_cancel₀ _ hρ0]
        · simp [sph, eR, ← mul_assoc, show r * Real.sin θ = ρ from rfl, hsinφ₀]
        · simp [sph, eR, hcosθ, mul_div_cancel₀ _ hr0]
      · push Not at hv1
        refine ⟨θ, hθ_mem, 2 * Real.pi - φ₀, ⟨by linarith [hφ₀_mem.2, Real.pi_pos], by linarith [hφ₀_mem.1]⟩, ?_⟩
        have hsinφ₀ : ρ * Real.sin φ₀ = -v 1 := by
          nlinarith [mul_nonneg hρ_nonneg hsinφ₀_nonneg]
        funext i; fin_cases i
        · simp [sph, eR, ← mul_assoc, show r * Real.sin θ = ρ from rfl,
            Real.cos_two_pi_sub, hcosφ₀, mul_div_cancel₀ _ hρ0]
        · simp [sph, eR, ← mul_assoc, show r * Real.sin θ = ρ from rfl,
            Real.sin_two_pi_sub, hsinφ₀]
        · simp [sph, eR, hcosθ, mul_div_cancel₀ _ hr0]

lemma isConnected_extBall (p : Space) : IsConnected (extBall p) := by
  let S : Set (ℝ × ℝ × ℝ) := Ioi 1 ×ˢ (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi))
  have hS : IsConnected S :=
    isConnected_Ioi.prod
      ((isConnected_Icc Real.pi_pos.le).prod (isConnected_Icc (by positivity)))
  let F : ℝ × ℝ × ℝ → Space := fun t => p + sph t.1 t.2.1 t.2.2
  have hF : Continuous F := continuous_const.add continuous_sph_tuple
  have hImg : F '' S = extBall p := by
    ext x
    constructor
    · rintro ⟨⟨r, θ, φ⟩, ⟨hr, _, _⟩, rfl⟩
      simp only [extBall, mem_ofPred_eq, F, add_sub_cancel_left, normSq_sph]
      nlinarith [mem_Ioi.mp hr]
    · intro hx
      simp only [extBall, mem_ofPred_eq] at hx
      rcases exists_sph_eq (x - p) with ⟨θ, hθ, φ, hφ, hsph⟩
      refine ⟨⟨Real.sqrt (normSq (x - p)), θ, φ⟩, ⟨?_, hθ, hφ⟩, ?_⟩
      · simp only [mem_Ioi]
        rw [Real.lt_sqrt zero_le_one]
        simpa using hx
      · simp [F, hsph]
  rw [← hImg]
  exact hS.image F hF.continuousOn

lemma exists_extBall_superset {K : Set Space} (hK : IsCompact K) :
    ∃ p : Space, K ⊆ extBall p := by
  rcases hK.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  set R₀ := max R 0
  let p : Space := Pi.single 0 (R₀ + 2)
  refine ⟨p, fun x hx => ?_⟩
  have hnorm : ‖x‖ ≤ R₀ := le_trans (by simpa using hR hx) (le_max_left _ _)
  have hx0 : |x 0| ≤ R₀ := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0) hnorm
  have hsub : 2 ≤ (R₀ + 2) - x 0 := by linarith [(abs_le.mp hx0).2]
  have hsq : 1 < (x 0 - (R₀ + 2)) ^ 2 := by nlinarith
  simp only [extBall, mem_ofPred_eq]
  calc (1 : ℝ) < ((x - p) 0) ^ 2 := by simpa [p] using hsq
    _ ≤ normSq (x - p) := sq_le_normSq _ 0

lemma hasFDerivAt_normSq (x : Space) :
    HasFDerivAt normSq
      (∑ i : Fin 3, (2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x := by
  have h1 : ∀ i : Fin 3, HasFDerivAt (fun y : Space => (y i) ^ 2)
      ((2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x := fun i => by
    have hp : HasFDerivAt (fun y : Space => y i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
    have hsq := hp.pow 2
    have heq : ((2 : ℕ) • (x i) ^ (2 - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i =
        (2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i := by
      simp [pow_one, nsmul_eq_mul]
    rwa [heq] at hsq
  have hsum : HasFDerivAt (∑ i : Fin 3, fun y : Space => (y i) ^ 2)
      (∑ i : Fin 3, (2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x :=
    HasFDerivAt.sum fun i _ => h1 i
  have hfn : (∑ i : Fin 3, fun y : Space => (y i) ^ 2) = normSq := by
    funext y; simp [normSq]
  rwa [hfn] at hsum

lemma smoothBoundary_extBall (p : Space) : SmoothBoundary (extBall p) := by
  intro x hx
  have hcl : closure (extBall p) ⊆ {y | 1 ≤ normSq (y - p)} :=
    closure_minimal (fun y hy => show 1 ≤ normSq (y - p) from le_of_lt hy)
      (isClosed_le continuous_const (continuous_normSq.comp (continuous_id.sub continuous_const)))
  have h1 : 1 ≤ normSq (x - p) := hcl hx.1
  have h2 : ¬ (1 < normSq (x - p)) := by
    have : x ∉ extBall p := by
      have := hx.2
      rwa [(isOpen_extBall p).interior_eq] at this
    exact this
  have hEq : normSq (x - p) = 1 := le_antisymm (not_lt.mp h2) h1
  refine ⟨univ, isOpen_univ, mem_univ x, fun y => 1 - normSq (y - p), ?_, ?_, ?_, ?_⟩
  · exact (contDiff_const.sub (contDiff_normSq.comp (contDiff_id.sub contDiff_const))).contDiffOn
  · simp [hEq]
  · intro hf
    have hderiv : HasFDerivAt (fun y : Space => 1 - normSq (y - p))
        (-(∑ i : Fin 3, (2 * (x - p) i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)) x := by
      have hsub : HasFDerivAt (fun y : Space => y - p) (ContinuousLinearMap.id ℝ Space) x := by
        have h := (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const p x)
        have hL : ContinuousLinearMap.id ℝ Space - (0 : Space →L[ℝ] Space) = ContinuousLinearMap.id ℝ Space :=
          sub_zero _
        rwa [hL] at h
      have hcomp := (hasFDerivAt_normSq (x - p)).comp x hsub
      have h3 := (hasFDerivAt_const (1 : ℝ) x).sub hcomp
      have hL : (0 : Space →L[ℝ] ℝ) -
          (∑ i : Fin 3, (2 * (x - p) i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
            (ContinuousLinearMap.id ℝ Space) =
          -(∑ i : Fin 3, (2 * (x - p) i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) := by
        ext v; simp
      rwa [hL] at h3
    have hfeq := hderiv.fderiv
    have heval : fderiv ℝ (fun y : Space => 1 - normSq (y - p)) x (x - p) = -2 := by
      rw [hfeq]
      simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      have : ∑ i : Fin 3, 2 * (x - p) i * (x - p) i = 2 * normSq (x - p) := by
        simp [normSq, Finset.mul_sum, sq, mul_assoc]
      rw [this, hEq]; norm_num
    rw [hf] at heval
    norm_num at heval
  · intro y _
    simp [extBall, sub_lt_zero]

/-! ## Section 2: Partial derivatives and integration by parts -/

lemma hasDerivAt_update_of_differentiableAt {f : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => f (Function.update x i t)) (partialDeriv f i x) (x i) := by
  have h1 : HasDerivAt (fun t : ℝ => Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
    have : (fun t : ℝ => Function.update x i t) =
        fun t => x + (t - x i) • Pi.single i (1 : ℝ) := by
      funext t j
      by_cases h : j = i
      · subst h; simp
      · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
    rw [this]
    have h2 : HasDerivAt (fun t : ℝ => t - x i) 1 (x i) := (hasDerivAt_id (x i)).sub_const (x i)
    have h3 := (hasDerivAt_const (x i) x).add (h2.smul_const (Pi.single i (1 : ℝ)))
    exact h3.congr_deriv (by simp)
  have h2 : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  exact h2.comp_hasDerivAt (x i) h1

lemma partialDeriv_const (c : ℝ) (i : Fin 3) (x : Space) :
    partialDeriv (fun _ => c) i x = 0 := by
  simp [partialDeriv]

lemma partialDeriv_add {f g : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDeriv (fun y => f y + g y) i x = partialDeriv f i x + partialDeriv g i x := by
  unfold partialDeriv
  change (fderiv ℝ (f + g) x) (Pi.single i 1) = _
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  simp

lemma partialDeriv_sub {f g : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDeriv (fun y => f y - g y) i x = partialDeriv f i x - partialDeriv g i x := by
  unfold partialDeriv
  change (fderiv ℝ (f - g) x) (Pi.single i 1) = _
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  simp

lemma partialDeriv_const_mul {f : Space → ℝ} {x : Space} (c : ℝ)
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialDeriv (fun y => c * f y) i x = c * partialDeriv f i x := by
  unfold partialDeriv
  rw [(hf.hasFDerivAt.const_mul c).fderiv]
  simp

lemma partialDeriv_mul {f g : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDeriv (fun y => f y * g y) i x =
      partialDeriv f i x * g x + f x * partialDeriv g i x := by
  unfold partialDeriv
  change (fderiv ℝ (f * g) x) (Pi.single i 1) = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [mul_comm, add_comm]

lemma partialDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → Space → ℝ} {x : Space}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (i : Fin 3) :
    partialDeriv (fun y => ∑ a ∈ s, f a y) i x = ∑ a ∈ s, partialDeriv (f a) i x := by
  unfold partialDeriv
  have h : HasFDerivAt (∑ a ∈ s, f a) (∑ a ∈ s, fderiv ℝ (f a) x) x :=
    HasFDerivAt.sum fun a ha => (hf a ha).hasFDerivAt
  have hfn : (fun y => ∑ a ∈ s, f a y) = ∑ a ∈ s, f a := by
    funext y; simp
  rw [hfn, h.fderiv]
  simp

lemma partialDeriv_exp {f : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialDeriv (fun y => Real.exp (f y)) i x = Real.exp (f x) * partialDeriv f i x := by
  unfold partialDeriv
  change (fderiv ℝ (Real.exp ∘ f) x) (Pi.single i 1) = _
  rw [((Real.hasDerivAt_exp (f x)).comp_hasFDerivAt x hf.hasFDerivAt).fderiv]
  simp [smul_eq_mul]

lemma contDiff_partialDeriv_n {f : Space → ℝ} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ (n + 1) f) (i : Fin 3) :
    ContDiff ℝ n (partialDeriv f i) := by
  unfold partialDeriv
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).contDiff.comp (hf.fderiv_right le_rfl)

lemma contDiff_partialDeriv {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (partialDeriv f i) :=
  contDiff_partialDeriv_n (n := ∞) hf i

lemma hasCompactSupport_sq {f : Space → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => (f x) ^ 2) := by
  have h : (fun x => (f x) ^ 2) = f * f := by funext x; simp [sq]
  rw [h]
  exact hf.mul_right

lemma hasCompactSupport_finset_sum {ι : Type*} {s : Finset ι} {f : ι → Space → ℝ}
    (hf : ∀ a ∈ s, HasCompactSupport (f a)) :
    HasCompactSupport (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact HasCompactSupport.zero
  | @insert a s ha ih =>
    have h1 : HasCompactSupport (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : HasCompactSupport (fun x => ∑ b ∈ s, f b x) :=
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have heq : (fun x => ∑ b ∈ insert a s, f b x) = fun x => f a x + ∑ b ∈ s, f b x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

lemma contDiffOn_partialDeriv {f : Space → ℝ} {s : Set Space} (hs : IsOpen s)
    {n : WithTop ℕ∞} (hf : ContDiffOn ℝ (n + 1) f s) (i : Fin 3) :
    ContDiffOn ℝ n (partialDeriv f i) s := by
  intro x hx
  have hAt : ContDiffAt ℝ (n + 1) f x := hf.contDiffAt (hs.mem_nhds hx)
  have h' : ContDiffAt ℝ n (fun y => fderiv ℝ f y (Pi.single i 1)) x := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).contDiff.contDiffAt).comp x
        (hAt.fderiv_right le_rfl)
  exact h'.contDiffWithinAt

lemma partialDeriv_comm {f : Space → ℝ} {x : Space} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    partialDeriv (partialDeriv f j) i x = partialDeriv (partialDeriv f i) j x := by
  have hsymm := hf.isSymmSndFDerivAt (by norm_num)
  have h1 : HasFDerivAt (partialDeriv f j)
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).hasFDerivAt.comp x hfd.hasFDerivAt
  have h2 : HasFDerivAt (partialDeriv f i)
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).hasFDerivAt.comp x hfd.hasFDerivAt
  change fderiv ℝ (partialDeriv f j) x (Pi.single i 1) =
    fderiv ℝ (partialDeriv f i) x (Pi.single j 1)
  rw [h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hsymm.eq (Pi.single i 1) (Pi.single j 1)

lemma partialDeriv_eq_of_eqOn_open {f g : Space → ℝ} {s : Set Space} (hs : IsOpen s)
    (hfg : EqOn f g s) {x : Space} (hx : x ∈ s) (i : Fin 3) :
    partialDeriv f i x = partialDeriv g i x := by
  unfold partialDeriv
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hx, hfg⟩)]

lemma integral_partialDeriv_eq_zero {f : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) (i : Fin 3) :
    ∫ x : Space, partialDeriv f i x = 0 := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) i).symm
  change ∫ x : Space, partialDeriv f i x ∂(Measure.pi fun _ => volume) = 0
  rw [← hmp.integral_comp']
  have hint : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
      partialDeriv f i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm p))
      (volume.prod (Measure.pi fun _ : Fin 2 => volume)) := by
    have hcont : Continuous (partialDeriv f i) := (contDiff_partialDeriv_n (n := 0) hf i).continuous
    have hcs : HasCompactSupport (partialDeriv f i) := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp ?_
      intro x hx
      by_contra hnot
      have hev : f =ᶠ[𝓝 x] 0 := by
        refine Filter.eventually_of_mem (isOpen_compl_iff.mpr isClosed_closure |>.mem_nhds hnot) ?_
        intro y hy
        exact Function.notMem_support.mp (fun h => hy (subset_closure h))
      have h0 : partialDeriv f i x = 0 := by
        unfold partialDeriv
        rw [hev.fderiv_eq]
        simp
      exact hx h0
    exact (hmp.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm.measurableEmbedding).mpr
      (hcont.integrable_of_hasCompactSupport hcs)
  rw [integral_prod_symm _ hint]
  have hzero : ∀ y : Fin 2 → ℝ,
      ∫ t : ℝ, partialDeriv f i (i.insertNth t y) = 0 := by
    intro y
    let g : ℝ → ℝ := fun t => f (i.insertNth t y)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (partialDeriv f i (i.insertNth t y)) t := by
      intro t
      have hupd : (fun s => f (Function.update (i.insertNth t y) i s)) = g := by
        funext s; simp [g, Fin.update_insertNth]
      have h := hasDerivAt_update_of_differentiableAt (hf.differentiable one_ne_zero (i.insertNth t y)) i
      simpa [hupd, Fin.insertNth_apply_same] using h
    have hg_supp : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, M < |t| → g t = 0 := by
      rcases hsupp.isBounded.subset_closedBall 0 with ⟨M, hM⟩
      refine ⟨max M 0, le_max_right M 0, fun t ht => ?_⟩
      by_contra hne
      have hmem : (i.insertNth t y : Space) ∈ tsupport f := subset_closure hne
      have hle : ‖(i.insertNth t y : Space)‖ ≤ M := by simpa using hM hmem
      have ht_le : |t| ≤ M := by
        have := norm_le_pi_norm (i.insertNth t y : Space) i
        simpa [Real.norm_eq_abs, Fin.insertNth_apply_same] using this.trans hle
      linarith [le_max_left M 0]
    rcases hg_supp with ⟨M, hM0, hM⟩
    have hg_tend_top : Tendsto g atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨M + 1, fun t ht => by
        symm; exact hM t (by rw [abs_of_pos (by linarith)]; linarith)⟩)
    have hg_tend_bot : Tendsto g atBot (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.eventually_atBot.mpr ⟨-(M + 1), fun t ht => by
        symm; exact hM t (by rw [abs_of_neg (by linarith)]; linarith)⟩)
    have hg'_int : Integrable (fun t : ℝ => partialDeriv f i (i.insertNth t y)) volume := by
      have hcont : Continuous (fun t : ℝ => partialDeriv f i (i.insertNth t y)) :=
        (contDiff_partialDeriv_n (n := 0) hf i).continuous.comp
          (continuous_pi fun j => by
            by_cases h : j = i
            · subst h; simp [Fin.insertNth_apply_same]; exact continuous_id
            · rcases Fin.exists_succAbove_eq h with ⟨k, rfl⟩
              simp [Fin.insertNth_apply_succAbove]; exact continuous_const)
      have hcs : HasCompactSupport (fun t : ℝ => partialDeriv f i (i.insertNth t y)) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(max M 0 + 1)) (b := max M 0 + 1)) ?_
        intro t ht
        by_contra hnot
        have hgt : max M 0 + 1 < |t| := by
          simp only [mem_Icc, not_and_or, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith [le_max_right M 0])]; linarith
          · rw [abs_of_pos (by linarith [le_max_right M 0])]; linarith
        have hev : g =ᶠ[𝓝 t] 0 := by
          refine Filter.eventually_of_mem (Ioo_mem_nhds (a := t - 1/2) (b := t + 1/2) (by linarith) (by linarith)) ?_
          intro s hs
          have hsgt : M < |s| := by
            have : |t| - |s| ≤ |t - s| := abs_sub_abs_le_abs_sub t s
            have : |t - s| < 1/2 := abs_lt.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
            linarith [le_max_left M 0]
          exact hM s hsgt
        have h0 : partialDeriv f i (i.insertNth t y) = 0 := by
          have hd := (hg_deriv t).deriv
          rw [hev.deriv_eq] at hd
          simpa using hd.symm
        exact ht h0
      exact hcont.integrable_of_hasCompactSupport hcs
    have := integral_of_hasDerivAt_of_tendsto hg_deriv hg'_int hg_tend_bot hg_tend_top
    simpa using this
  change ∫ y : Fin 2 → ℝ, ∫ t : ℝ, partialDeriv f i (i.insertNth t y) ∂volume ∂(Measure.pi fun _ => volume) = 0
  simp [hzero]

lemma integral_mul_partialDeriv {f g : Space → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport f ∨ HasCompactSupport g) (i : Fin 3) :
    ∫ x : Space, f x * partialDeriv g i x = - ∫ x : Space, partialDeriv f i x * g x := by
  have hcs : HasCompactSupport (fun x => f x * g x) := by
    rcases hsupp with h | h
    · exact h.mul_right
    · exact h.mul_left
  have h0 := integral_partialDeriv_eq_zero (hf.mul hg) hcs i
  have hpe : (fun x => partialDeriv (fun y => f y * g y) i x) =
      fun x => partialDeriv f i x * g x + f x * partialDeriv g i x := by
    funext x
    exact partialDeriv_mul (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x) i
  rw [hpe] at h0
  have hcont1 : Continuous (fun x => partialDeriv f i x * g x) :=
    (contDiff_partialDeriv_n (n := 0) hf i).continuous.mul hg.continuous
  have hcont2 : Continuous (fun x => f x * partialDeriv g i x) :=
    hf.continuous.mul (contDiff_partialDeriv_n (n := 0) hg i).continuous
  have hsupp_pd : ∀ {h : Space → ℝ}, ContDiff ℝ 1 h → HasCompactSupport h →
      HasCompactSupport (partialDeriv h i) := fun {h} hh hsh => by
    refine HasCompactSupport.of_support_subset_isCompact hsh ?_
    intro x hx
    by_contra hnot
    have hev : h =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem
      (isOpen_compl_iff.mpr isClosed_closure |>.mem_nhds hnot)
      (fun y hy => Function.notMem_support.mp (fun h' => hy (subset_closure h')))
    exact hx (by unfold partialDeriv; rw [hev.fderiv_eq]; simp)
  have hcs1 : HasCompactSupport (fun x => partialDeriv f i x * g x) := by
    rcases hsupp with h | h
    · exact (hsupp_pd hf h).mul_right
    · exact h.mul_left
  have hcs2 : HasCompactSupport (fun x => f x * partialDeriv g i x) := by
    rcases hsupp with h | h
    · exact h.mul_right
    · exact (hsupp_pd hg h).mul_left
  rw [integral_add (hcont1.integrable_of_hasCompactSupport hcs1)
    (hcont2.integrable_of_hasCompactSupport hcs2)] at h0
  linarith

/-! ## Section 3: Metric helpers, nonpositive eigenvalues, and pointwise PDE -/

noncomputable def wFun (g : Space → MetricMatrix) (x : Space) : ℝ :=
  Real.sqrt (g x).det

noncomputable def aFun (g : Space → MetricMatrix) (x : Space) (i j : Fin 3) : ℝ :=
  wFun g x * (g x)⁻¹ i j

lemma det_pos_of_posDef {g : Space → MetricMatrix} (hg : ∀ x, (g x).PosDef) (x : Space) :
    0 < (g x).det :=
  (hg x).det_pos

lemma wFun_pos {g : Space → MetricMatrix} (hg : ∀ x, (g x).PosDef) (x : Space) :
    0 < wFun g x :=
  Real.sqrt_pos.mpr (det_pos_of_posDef hg x)

lemma aFun_symm {g : Space → MetricMatrix} (hg : ∀ x, (g x).PosDef) (x : Space) (i j : Fin 3) :
    aFun g x i j = aFun g x j i := by
  unfold aFun
  have hH : (g x)⁻¹.IsHermitian := (hg x).inv.isHermitian
  have hsym : (g x)⁻¹ j i = (g x)⁻¹ i j := by
    have := congr_fun (congr_fun hH i) j
    simpa [Matrix.conjTranspose_apply] using this
  rw [hsym]

lemma contDiff_det_metric {g : Space → MetricMatrix}
    (hgs : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) :
    ContDiff ℝ ∞ (fun x => (g x).det) := by
  have : (fun x => (g x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin 3, g x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [this]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (by
    have hp : (fun x => ∏ i : Fin 3, g x (σ i) i) =
        fun x => g x (σ 0) 0 * g x (σ 1) 1 * g x (σ 2) 2 := by
      funext x; exact Fin.prod_univ_three _
    rw [hp]
    exact ((hgs (σ 0) 0).mul (hgs (σ 1) 1)).mul (hgs (σ 2) 2))

lemma contDiff_wFun {g : Space → MetricMatrix}
    (hgs : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hg : ∀ x, (g x).PosDef) :
    ContDiff ℝ ∞ (wFun g) := by
  unfold wFun
  exact (contDiff_det_metric hgs).sqrt fun x => (det_pos_of_posDef hg x).ne'

lemma contDiff_inv_metric {g : Space → MetricMatrix}
    (hgs : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hg : ∀ x, (g x).PosDef) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun x => (g x)⁻¹ i j) := by
  have hEq : (fun x => (g x)⁻¹ i j) = fun x => (g x).det⁻¹ * (g x).adjugate i j := by
    funext x
    rw [Matrix.inv_def]
    simp [Ring.inverse_eq_inv', smul_eq_mul]
  rw [hEq]
  refine ((contDiff_det_metric hgs).inv fun x => (det_pos_of_posDef hg x).ne').mul ?_
  have hadj : (fun x => (g x).adjugate i j) =
      fun x => ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℝ) *
        ∏ k : Fin 3, if σ k = j then (if k = i then (1 : ℝ) else 0) else g x (σ k) k := by
    funext x
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hkj : σ k = j
    · rw [hkj, Matrix.updateRow_self, Pi.single_apply]
      simp
    · rw [Matrix.updateRow_ne hkj]
      simp [hkj]
  rw [hadj]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  have hfac : ∀ k : Fin 3, ContDiff ℝ ∞ (fun x => if σ k = j then if k = i then (1 : ℝ) else 0 else g x (σ k) k) := by
    intro k
    by_cases hkj : σ k = j
    · simp [hkj, contDiff_const]
    · simp [hkj, hgs (σ k) k]
  have hprod_eq : (fun x => ∏ k : Fin 3, if σ k = j then if k = i then (1 : ℝ) else 0 else g x (σ k) k) =
      fun x => (if σ 0 = j then if (0 : Fin 3) = i then (1 : ℝ) else 0 else g x (σ 0) 0) *
        (if σ 1 = j then if (1 : Fin 3) = i then (1 : ℝ) else 0 else g x (σ 1) 1) *
        (if σ 2 = j then if (2 : Fin 3) = i then (1 : ℝ) else 0 else g x (σ 2) 2) := by
    funext x; exact Fin.prod_univ_three _
  rw [hprod_eq]
  exact ((hfac 0).mul (hfac 1)).mul (hfac 2)

lemma contDiff_aFun {g : Space → MetricMatrix}
    (hgs : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hg : ∀ x, (g x).PosDef) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun x => aFun g x i j) :=
  (contDiff_wFun hgs hg).mul (contDiff_inv_metric hgs hg i j)

lemma exists_uniform_bounds {K : Set Space} (hK : IsCompact K)
    {g : Space → MetricMatrix}
    (hgs : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hg : ∀ x, (g x).PosDef) (hg1 : ∀ x ∉ K, g x = 1) :
    (∃ cW CW : ℝ, 0 < cW ∧ ∀ x, cW ≤ wFun g x ∧ wFun g x ≤ CW) ∧
    (∃ cA CA : ℝ, 0 < cA ∧ ∀ x (v : Space),
      cA * normSq v ≤ (∑ i, ∑ j, aFun g x i j * v i * v j) ∧
      (∑ i, ∑ j, aFun g x i j * v i * v j) ≤ CA * normSq v) := by
  constructor
  · have hcont : Continuous (wFun g) := (contDiff_wFun hgs hg).continuous
    by_cases hKe : K.Nonempty
    · rcases hK.exists_isMinOn hKe hcont.continuousOn with ⟨xmin, _, hmin⟩
      rcases hK.exists_isMaxOn hKe hcont.continuousOn with ⟨xmax, _, hmax⟩
      refine ⟨min 1 (wFun g xmin), max 1 (wFun g xmax), lt_min zero_lt_one (wFun_pos hg xmin),
        fun x => ?_⟩
      by_cases hx : x ∈ K
      · exact ⟨le_trans (min_le_right _ _) (hmin hx), le_trans (hmax hx) (le_max_right _ _)⟩
      · have hw1 : wFun g x = 1 := by simp [wFun, hg1 x hx]
        rw [hw1]
        exact ⟨min_le_left _ _, le_max_left _ _⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKe
      refine ⟨1, 1, zero_lt_one, fun x => ?_⟩
      have hx : x ∉ K := by simp [hKe]
      simp [wFun, hg1 x hx]
  · let S : Set Space := {v | normSq v = 1}
    have hS_closed : IsClosed S := isClosed_eq continuous_normSq continuous_const
    have hS_bdd : Bornology.IsBounded S := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun v hv => ?_⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      have h1 := norm_sq_le_normSq v
      rw [hv] at h1
      nlinarith [norm_nonneg v]
    have hS : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
    have hS_ne : S.Nonempty := ⟨Pi.single 0 1, by simp [S, normSq, Fin.sum_univ_three]⟩
    let Q : Space × Space → ℝ := fun p => ∑ i, ∑ j, aFun g p.1 i j * p.2 i * p.2 j
    have hQ_cont : Continuous Q := by
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      exact (((contDiff_aFun hgs hg i j).continuous.comp continuous_fst).mul
        ((continuous_apply i).comp continuous_snd)).mul ((continuous_apply j).comp continuous_snd)
    have hQ_pos : ∀ x, ∀ v ∈ S, 0 < Q (x, v) := by
      intro x v hv
      have hv0 : v ≠ 0 := by
        intro h0; rw [h0] at hv; simp [S, normSq] at hv
      have hpd := (hg x).inv.dotProduct_mulVec_pos hv0
      have hsum : ∑ i, ∑ j, (g x)⁻¹ i j * v i * v j = star v ⬝ᵥ (g x)⁻¹.mulVec v := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hH : (g x)⁻¹ i j = (g x)⁻¹ j i := by
          have := congr_fun (congr_fun (hg x).inv.isHermitian j) i
          simpa [Matrix.conjTranspose_apply] using this
        rw [hH]; ring
      have hQeq : Q (x, v) = wFun g x * (star v ⬝ᵥ (g x)⁻¹.mulVec v) := by
        rw [← hsum]
        simp only [Q, aFun, Finset.mul_sum, mul_assoc]
      rw [hQeq]
      exact mul_pos (wFun_pos hg x) hpd
    have hKS : IsCompact (K ×ˢ S) := hK.prod hS
    by_cases hKe : K.Nonempty
    · rcases hKS.exists_isMinOn (hKe.prod hS_ne) hQ_cont.continuousOn with ⟨pmin, hpmin, hmin⟩
      rcases hKS.exists_isMaxOn (hKe.prod hS_ne) hQ_cont.continuousOn with ⟨pmax, _, hmax⟩
      refine ⟨min 1 (Q pmin), max 1 (Q pmax), lt_min zero_lt_one (hQ_pos pmin.1 pmin.2 hpmin.2),
        fun x v => ?_⟩
      by_cases hv : v = 0
      · subst hv; simp [normSq]
      · set r := Real.sqrt (normSq v)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (normSq_pos_of_ne_zero hv)
        have hr_sq : r ^ 2 = normSq v := Real.sq_sqrt (normSq_nonneg v)
        set u := r⁻¹ • v
        have huS : u ∈ S := by
          simp only [S, mem_ofPred_eq, normSq, u, Pi.smul_apply, smul_eq_mul, mul_pow,
            ← Finset.mul_sum]
          rw [show (∑ i : Fin 3, v i ^ 2) = normSq v from rfl, ← hr_sq, inv_pow,
            inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')]
        have hscale : ∑ i, ∑ j, aFun g x i j * v i * v j = normSq v * Q (x, u) := by
          rw [← hr_sq]
          simp only [Q, u, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          field_simp [hr_pos.ne']
        rw [hscale]
        have hbounds : min 1 (Q pmin) ≤ Q (x, u) ∧ Q (x, u) ≤ max 1 (Q pmax) := by
          by_cases hx : x ∈ K
          · exact ⟨le_trans (min_le_right _ _) (hmin ⟨hx, huS⟩),
              le_trans (hmax ⟨hx, huS⟩) (le_max_right _ _)⟩
          · have hQ1 : Q (x, u) = 1 := by
              have h1 : g x = 1 := hg1 x hx
              have hw1 : wFun g x = 1 := by simp [wFun, h1]
              have ha1 : ∀ i j, aFun g x i j = (1 : MetricMatrix) i j := by
                intro i j; simp [aFun, hw1, h1]
              simp only [Q, ha1, Matrix.one_apply]
              simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              simpa [S, normSq, sq] using huS
            rw [hQ1]; exact ⟨min_le_left _ _, le_max_left _ _⟩
        constructor
        · nlinarith [normSq_nonneg v, hbounds.1]
        · nlinarith [normSq_nonneg v, hbounds.2]
    · rw [Set.not_nonempty_iff_eq_empty] at hKe
      refine ⟨1, 1, zero_lt_one, fun x v => ?_⟩
      have hx : x ∉ K := by simp [hKe]
      have h1 : g x = 1 := hg1 x hx
      have hQ1 : ∑ i, ∑ j, aFun g x i j * v i * v j = normSq v := by
        simp [aFun, wFun, h1, Matrix.one_apply, normSq, sq]
      rw [hQ1]; exact ⟨by linarith, by linarith⟩

lemma contDiff_ext_of_contDiffOn {Ω : Set Space} (hΩ : IsOpen Ω) {u : Space → ℝ}
    (hu : ContDiffOn ℝ ∞ u Ω) {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsupp : tsupport χ ⊆ Ω) :
    ContDiff ℝ ∞ (fun x => χ x * u x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact (hχ.contDiffAt).mul (hu.contDiffAt (hΩ.mem_nhds (hsupp hx)))
  · have hev : (fun y => χ y * u y) =ᶠ[𝓝 x] 0 := by
      refine Filter.eventually_of_mem
        ((isOpen_compl_iff.mpr isClosed_closure).mem_nhds hx) fun y hy => ?_
      have hχ0 : χ y = 0 := Function.notMem_support.mp (fun h => hy (subset_closure h))
      simp [hχ0]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev

lemma memLp_of_zeroDirichlet {Ω : Set Space} (hΩ : IsOpen Ω) {u : Space → ℝ}
    (hu : ContDiffOn ℝ ∞ u Ω) (hzd : ZeroDirichlet Ω u) :
    MemLp u 2 (volume.restrict Ω) ∧
    ∀ i : Fin 3, MemLp (partialDeriv u i) 2 (volume.restrict Ω) := by
  rcases hzd 1 one_pos with ⟨φ, ⟨hφ_smooth, hφ_supp, _⟩, hφ_u, hφ_du⟩
  have hmeas_u : AEStronglyMeasurable u (volume.restrict Ω) :=
    hu.continuousOn.aestronglyMeasurable hΩ.measurableSet
  have hmeas_φ : AEStronglyMeasurable φ (volume.restrict Ω) :=
    hφ_smooth.continuous.aestronglyMeasurable
  have hφ_Lp : MemLp φ 2 (volume.restrict Ω) :=
    (hφ_smooth.continuous.memLp_of_hasCompactSupport hφ_supp).restrict Ω
  have hdiff_Lp : MemLp (fun x => u x - φ x) 2 (volume.restrict Ω) :=
    ⟨hmeas_u.sub hmeas_φ, lt_trans hφ_u ENNReal.one_lt_top⟩
  have hu_Lp : MemLp u 2 (volume.restrict Ω) := by
    have : u = (fun x => u x - φ x) + φ := by funext x; simp
    rw [this]
    exact hdiff_Lp.add hφ_Lp
  refine ⟨hu_Lp, fun i => ?_⟩
  have hmeas_du : AEStronglyMeasurable (partialDeriv u i) (volume.restrict Ω) :=
    (contDiffOn_partialDeriv (n := ∞) hΩ hu i).continuousOn.aestronglyMeasurable hΩ.measurableSet
  have hdφ_smooth : ContDiff ℝ ∞ (partialDeriv φ i) := contDiff_partialDeriv hφ_smooth i
  have hdφ_supp : HasCompactSupport (partialDeriv φ i) := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_supp ?_
    intro x hx
    by_contra hnot
    have hev : φ =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem
      ((isOpen_compl_iff.mpr isClosed_closure).mem_nhds hnot)
      (fun y hy => Function.notMem_support.mp (fun h => hy (subset_closure h)))
    exact hx (by unfold partialDeriv; rw [hev.fderiv_eq]; simp)
  have hdφ_Lp : MemLp (partialDeriv φ i) 2 (volume.restrict Ω) :=
    (hdφ_smooth.continuous.memLp_of_hasCompactSupport hdφ_supp).restrict Ω
  have hddiff_Lp : MemLp (fun x => partialDeriv u i x - partialDeriv φ i x) 2 (volume.restrict Ω) :=
    ⟨hmeas_du.sub hdφ_smooth.continuous.aestronglyMeasurable, lt_trans (hφ_du i) ENNReal.one_lt_top⟩
  have : partialDeriv u i = (fun x => partialDeriv u i x - partialDeriv φ i x) + partialDeriv φ i := by
    funext x; simp
  rw [this]
  exact hddiff_Lp.add hdφ_Lp

lemma integral_mul_le_eLpNorm_mul {μ : Measure Space} {f g : Space → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hint : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  calc |∫ x, f x * g x ∂μ|
      = ‖∫ x, f x * g x ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖f x * g x‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by simp_rw [norm_mul]
    _ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
      have h := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
        (p := 2) (q := 2) (by constructor <;> norm_num) (by simpa using hf) (by simpa using hg)
      have hL2 : ∀ {u : Space → ℝ}, MemLp u 2 μ →
          (∫ a, u a ^ 2 ∂μ) ^ (2 : ℝ)⁻¹ = (eLpNorm u 2 μ).toReal := by
        intro u hu
        rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.toReal_rpow, integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun a => sq_nonneg _)
          (hu.1.pow 2)]
        congr 2
        refine lintegral_congr fun a => ?_
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
        simp [sq_abs]
      rw [← hL2 hf, ← hL2 hg]
      simpa [Real.norm_eq_abs, abs_mul] using h

lemma weak_self_energy {K : Set Space} (hK : IsCompact K)
    {g : Space → MetricMatrix}
    (hgs : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hg : ∀ x, (g x).PosDef) (hg1 : ∀ x ∉ K, g x = 1)
    {Ω : Set Space} (hΩ : IsOpen Ω) {eigenvalue : ℝ} {u : Space → ℝ}
    (heig : EigenEquation g Ω eigenvalue u) :
    (∫ x in Ω, ∑ i, ∑ j, aFun g x i j * partialDeriv u i x * partialDeriv u j x) =
    eigenvalue * ∫ x in Ω, wFun g x * (u x) ^ 2 := by
  rcases heig with ⟨hu_smooth, hzd, hweak⟩
  rcases memLp_of_zeroDirichlet hΩ hu_smooth hzd with ⟨hu_Lp, hdu_Lp⟩
  rcases exists_uniform_bounds hK hgs hg hg1 with ⟨⟨cW, CW, hcW, hW⟩, ⟨cA, CA, hcA, hA⟩⟩
  have hA_bdd : ∀ i j, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |aFun g x i j| ≤ M := by
    intro i j
    have hcont : Continuous (fun x => |aFun g x i j|) := (contDiff_aFun hgs hg i j).continuous.abs
    by_cases hKe : K.Nonempty
    · rcases hK.exists_isMaxOn hKe hcont.continuousOn with ⟨xmax, _, hmax⟩
      refine ⟨max 1 |aFun g xmax i j|, le_trans zero_le_one (le_max_left _ _), fun x => ?_⟩
      by_cases hx : x ∈ K
      · exact le_trans (hmax hx) (le_max_right _ _)
      · have h1 : g x = 1 := hg1 x hx
        have : |aFun g x i j| ≤ 1 := by
          simp only [aFun, wFun, h1, Matrix.det_one, Real.sqrt_one, one_mul, inv_one,
            Matrix.one_apply]
          split_ifs <;> norm_num
        exact le_trans this (le_max_left _ _)
    · rw [Set.not_nonempty_iff_eq_empty] at hKe
      refine ⟨1, zero_le_one, fun x => ?_⟩
      have h1 : g x = 1 := hg1 x (by simp [hKe])
      simp only [aFun, wFun, h1, Matrix.det_one, Real.sqrt_one, one_mul, inv_one, Matrix.one_apply]
      split_ifs <;> norm_num
  have hA_memLp : ∀ i j, MemLp (fun x => aFun g x i j * partialDeriv u i x) 2 (volume.restrict Ω) := by
    intro i j
    rcases hA_bdd i j with ⟨M, _, hM⟩
    refine ((hdu_Lp i).norm.const_mul M).mono'
      ((contDiff_aFun hgs hg i j).continuous.aestronglyMeasurable.mul (hdu_Lp i).1)
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)
  have hw_memLp : MemLp (fun x => wFun g x * u x) 2 (volume.restrict Ω) := by
    refine (hu_Lp.norm.const_mul CW).mono'
      ((contDiff_wFun hgs hg).continuous.aestronglyMeasurable.mul hu_Lp.1)
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (wFun_pos hg x)]
    exact mul_le_mul_of_nonneg_right (hW x).2 (abs_nonneg _)
  set D := (∫ x in Ω, ∑ i, ∑ j, aFun g x i j * partialDeriv u i x * partialDeriv u j x) -
      eigenvalue * ∫ x in Ω, wFun g x * (u x) ^ 2
  suffices hD : |D| = 0 by linarith [abs_eq_zero.mp hD]
  apply le_antisymm _ (abs_nonneg _)
  set C := (∑ i : Fin 3, ∑ j : Fin 3, (eLpNorm (fun x => aFun g x i j * partialDeriv u i x) 2
      (volume.restrict Ω)).toReal) +
    |eigenvalue| * (eLpNorm (fun x => wFun g x * u x) 2 (volume.restrict Ω)).toReal
  have hC_nonneg : 0 ≤ C := by
    refine add_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg)
      (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
  have hbound : ∀ δ : ℝ, 0 < δ → |D| ≤ C * δ := by
    intro δ hδ
    rcases hzd (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ) with
      ⟨φ, hφ, hφ_u, hφ_du⟩
    have hweak_φ := hweak φ hφ
    have hφ_Lp : MemLp φ 2 (volume.restrict Ω) :=
      (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).restrict Ω
    have hdφ_Lp : ∀ j, MemLp (partialDeriv φ j) 2 (volume.restrict Ω) := fun j => by
      have hdφ_supp : HasCompactSupport (partialDeriv φ j) := by
        refine HasCompactSupport.of_support_subset_isCompact hφ.2.1 ?_
        intro x hx
        by_contra hnot
        have hev : φ =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem
          ((isOpen_compl_iff.mpr isClosed_closure).mem_nhds hnot)
          (fun y hy => Function.notMem_support.mp (fun h => hy (subset_closure h)))
        exact hx (by unfold partialDeriv; rw [hev.fderiv_eq]; simp)
      exact ((contDiff_partialDeriv hφ.1 j).continuous.memLp_of_hasCompactSupport hdφ_supp).restrict Ω
    have hweak_rew : (∫ x in Ω, ∑ i, ∑ j, aFun g x i j * partialDeriv u i x * partialDeriv φ j x) =
        eigenvalue * ∫ x in Ω, wFun g x * u x * φ x := by
      convert hweak_φ using 1
      · refine setIntegral_congr_fun hΩ.measurableSet fun x _ => ?_
        simp only [aFun, wFun, Finset.mul_sum, mul_assoc]
      · rfl
    have hD_eq : D =
        (∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x in Ω, (aFun g x i j * partialDeriv u i x) * (partialDeriv u j x - partialDeriv φ j x)) -
        eigenvalue * ∫ x in Ω, (wFun g x * u x) * (u x - φ x) := by
      have h1 : (∫ x in Ω, ∑ i, ∑ j, aFun g x i j * partialDeriv u i x * partialDeriv u j x) -
          (∫ x in Ω, ∑ i, ∑ j, aFun g x i j * partialDeriv u i x * partialDeriv φ j x) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ x in Ω, (aFun g x i j * partialDeriv u i x) * (partialDeriv u j x - partialDeriv φ j x) := by
        rw [← integral_sub]
        · have hfun : (fun x => (∑ i, ∑ j, aFun g x i j * partialDeriv u i x * partialDeriv u j x) -
              (∑ i, ∑ j, aFun g x i j * partialDeriv u i x * partialDeriv φ j x)) =
              fun x => ∑ i, ∑ j, (aFun g x i j * partialDeriv u i x) * (partialDeriv u j x - partialDeriv φ j x) := by
            funext x
            simp only [← Finset.sum_sub_distrib, mul_sub]
          have hint_sub : ∀ i j : Fin 3, Integrable
              (fun x => (aFun g x i j * partialDeriv u i x) * (partialDeriv u j x - partialDeriv φ j x))
              (volume.restrict Ω) := fun i j =>
            (hA_memLp i j).integrable_mul ((hdu_Lp j).sub (hdφ_Lp j))
          rw [hfun, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_sub i j]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact integral_finsetSum _ fun j _ => hint_sub i j
        · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
            (hA_memLp i j).integrable_mul (hdu_Lp j)
        · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
            (hA_memLp i j).integrable_mul (hdφ_Lp j)
      have h2 : (∫ x in Ω, wFun g x * (u x) ^ 2) - (∫ x in Ω, wFun g x * u x * φ x) =
          ∫ x in Ω, (wFun g x * u x) * (u x - φ x) := by
        have hsq : (fun x => wFun g x * (u x) ^ 2) = fun x => (wFun g x * u x) * u x := by
          funext x; ring
        rw [hsq, ← integral_sub]
        · congr 1; funext x; ring
        · exact hw_memLp.integrable_mul hu_Lp
        · exact hw_memLp.integrable_mul hφ_Lp
      calc D = ((∫ x in Ω, ∑ i, ∑ j, aFun g x i j * partialDeriv u i x * partialDeriv u j x) -
              (∫ x in Ω, ∑ i, ∑ j, aFun g x i j * partialDeriv u i x * partialDeriv φ j x)) -
            eigenvalue * ((∫ x in Ω, wFun g x * (u x) ^ 2) - (∫ x in Ω, wFun g x * u x * φ x)) := by
            dsimp only [D]; linarith [hweak_rew]
        _ = _ := by rw [h1, h2]
    rw [hD_eq]
    have hle1 : |∑ i : Fin 3, ∑ j : Fin 3,
        ∫ x in Ω, (aFun g x i j * partialDeriv u i x) * (partialDeriv u j x - partialDeriv φ j x)| ≤
        (∑ i : Fin 3, ∑ j : Fin 3, (eLpNorm (fun x => aFun g x i j * partialDeriv u i x) 2
          (volume.restrict Ω)).toReal) * δ := by
      calc |∑ i : Fin 3, ∑ j : Fin 3,
            ∫ x in Ω, (aFun g x i j * partialDeriv u i x) * (partialDeriv u j x - partialDeriv φ j x)|
          ≤ ∑ i : Fin 3, |∑ j : Fin 3,
            ∫ x in Ω, (aFun g x i j * partialDeriv u i x) * (partialDeriv u j x - partialDeriv φ j x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
            |∫ x in Ω, (aFun g x i j * partialDeriv u i x) * (partialDeriv u j x - partialDeriv φ j x)| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
            (eLpNorm (fun x => aFun g x i j * partialDeriv u i x) 2 (volume.restrict Ω)).toReal * δ := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have hcs := integral_mul_le_eLpNorm_mul (hA_memLp i j) ((hdu_Lp j).sub (hdφ_Lp j))
            have hlt : (eLpNorm (fun x => partialDeriv u j x - partialDeriv φ j x) 2
                (volume.restrict Ω)).toReal ≤ δ := by
              have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_of_lt (hφ_du j))
              simpa [ENNReal.toReal_ofReal hδ.le] using h1
            exact hcs.trans (mul_le_mul_of_nonneg_left hlt ENNReal.toReal_nonneg)
        _ = _ := by simp only [Finset.sum_mul]
    have hle2 : |eigenvalue * ∫ x in Ω, (wFun g x * u x) * (u x - φ x)| ≤
        |eigenvalue| * (eLpNorm (fun x => wFun g x * u x) 2 (volume.restrict Ω)).toReal * δ := by
      rw [abs_mul]
      have hcs := integral_mul_le_eLpNorm_mul hw_memLp (hu_Lp.sub hφ_Lp)
      have hlt : (eLpNorm (fun x => u x - φ x) 2 (volume.restrict Ω)).toReal ≤ δ := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_of_lt hφ_u)
        simpa [ENNReal.toReal_ofReal hδ.le] using h1
      calc |eigenvalue| * |∫ x in Ω, (wFun g x * u x) * (u x - φ x)|
          ≤ |eigenvalue| * ((eLpNorm (fun x => wFun g x * u x) 2 (volume.restrict Ω)).toReal * δ) :=
            mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hlt ENNReal.toReal_nonneg))
              (abs_nonneg _)
        _ = _ := by ring
    calc |(∑ i : Fin 3, ∑ j : Fin 3,
            ∫ x in Ω, (aFun g x i j * partialDeriv u i x) * (partialDeriv u j x - partialDeriv φ j x)) -
          eigenvalue * ∫ x in Ω, (wFun g x * u x) * (u x - φ x)|
        ≤ |∑ i : Fin 3, ∑ j : Fin 3,
            ∫ x in Ω, (aFun g x i j * partialDeriv u i x) * (partialDeriv u j x - partialDeriv φ j x)| +
          |eigenvalue * ∫ x in Ω, (wFun g x * u x) * (u x - φ x)| := abs_sub _ _
      _ ≤ _ := by linarith
  by_contra hpos
  push Not at hpos
  have hlt := hbound (|D| / (2 * (C + 1))) (by positivity)
  have : C * (|D| / (2 * (C + 1))) < |D| := by
    have h1 : C / (2 * (C + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    calc C * (|D| / (2 * (C + 1))) = (C / (2 * (C + 1))) * |D| := by ring
      _ < 1 * |D| := mul_lt_mul_of_pos_right h1 hpos
      _ = |D| := one_mul _
  linarith

lemma volume_extBall_eq_top (p : Space) : volume (extBall p) = ⊤ := by
  let S : Set Space := {x | p 0 + 2 < x 0}
  have hsub : S ⊆ extBall p := fun x hx => by
    simp only [S, mem_ofPred_eq] at hx
    simp only [extBall, mem_ofPred_eq]
    have h1 : 1 < (x 0 - p 0) ^ 2 := by nlinarith
    calc (1 : ℝ) < ((x - p) 0) ^ 2 := by simpa using h1
      _ ≤ normSq (x - p) := sq_le_normSq _ 0
  have hS : volume S = ⊤ := by
    have hpi : ∀ n : ℕ, (Set.univ.pi fun i : Fin 3 =>
        if i = 0 then Icc (p 0 + 3) (p 0 + 3 + n) else Icc (0 : ℝ) 1) ⊆ S := by
      intro n x hx
      have hx0 := hx 0 (mem_univ 0)
      simp only [↓reduceIte, mem_Icc] at hx0
      simp only [S, mem_ofPred_eq]; linarith
    have hge : ∀ n : ℕ, (n : ℝ≥0∞) ≤ volume S := fun n => by
      have hv := measure_mono (μ := (volume : Measure Space)) (hpi n)
      rw [volume_pi_pi] at hv
      have hprod : (∏ i : Fin 3, volume (if i = 0 then Icc (p 0 + 3) (p 0 + 3 + (n : ℝ)) else Icc (0 : ℝ) 1)) = (n : ℝ≥0∞) := by
        rw [Fin.prod_univ_three]
        simp [Real.volume_Icc]
      rw [hprod] at hv
      exact hv
    rw [eq_top_iff]
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (volume S).toReal
    have h1 := hge n
    have h2 : (n : ℝ) ≤ (volume S).toReal := by
      have := ENNReal.toReal_mono hlt.ne h1
      simpa using this
    linarith
  exact top_unique (hS ▸ measure_mono hsub)

lemma eq_zero_of_eigenvalue_nonpos {K : Set Space} (hK : IsCompact K)
    {g : Space → MetricMatrix}
    (hgs : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hg : ∀ x, (g x).PosDef) (hg1 : ∀ x ∉ K, g x = 1)
    {p : Space} {eigenvalue : ℝ} (heig_nonpos : eigenvalue ≤ 0) {u : Space → ℝ}
    (heig : EigenEquation g (extBall p) eigenvalue u) :
    ∀ x ∈ extBall p, u x = 0 := by
  have hΩ := isOpen_extBall p
  have henergy := weak_self_energy hK hgs hg hg1 hΩ heig
  rcases exists_uniform_bounds hK hgs hg hg1 with ⟨⟨cW, CW, hcW, hW⟩, ⟨cA, CA, hcA, hA⟩⟩
  have hnonneg : ∀ x, 0 ≤ ∑ i, ∑ j, aFun g x i j * partialDeriv u i x * partialDeriv u j x := fun x =>
    le_trans (mul_nonneg hcA.le (normSq_nonneg _)) (hA x (fun i => partialDeriv u i x)).1
  have hrhs_nonpos : eigenvalue * ∫ x in extBall p, wFun g x * (u x) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg heig_nonpos (setIntegral_nonneg hΩ.measurableSet fun x _ =>
      mul_nonneg (wFun_pos hg x).le (sq_nonneg _))
  have hint_zero : (∫ x in extBall p, ∑ i, ∑ j, aFun g x i j * partialDeriv u i x * partialDeriv u j x) = 0 :=
    le_antisymm (henergy ▸ hrhs_nonpos) (setIntegral_nonneg hΩ.measurableSet fun x _ => hnonneg x)
  have hcont_en : ContinuousOn (fun x => ∑ i, ∑ j, aFun g x i j * partialDeriv u i x * partialDeriv u j x)
      (extBall p) := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact (((contDiff_aFun hgs hg i j).continuous.continuousOn).mul
      (contDiffOn_partialDeriv (n := ∞) hΩ heig.1 i).continuousOn).mul
      (contDiffOn_partialDeriv (n := ∞) hΩ heig.1 j).continuousOn
  have hgrad_zero : ∀ x ∈ extBall p, ∀ i : Fin 3, partialDeriv u i x = 0 := by
    intro x hx
    have hval0 : ∑ i, ∑ j, aFun g x i j * partialDeriv u i x * partialDeriv u j x = 0 := by
      by_contra hne
      have hpos : 0 < ∑ i, ∑ j, aFun g x i j * partialDeriv u i x * partialDeriv u j x :=
        lt_of_le_of_ne (hnonneg x) (Ne.symm hne)
      have hcont_at : ContinuousAt (fun y => ∑ i, ∑ j, aFun g y i j * partialDeriv u i y * partialDeriv u j y) x :=
        hcont_en.continuousAt (hΩ.mem_nhds hx)
      have hnhds : {y | (∑ i, ∑ j, aFun g x i j * partialDeriv u i x * partialDeriv u j x) / 2 <
          ∑ i, ∑ j, aFun g y i j * partialDeriv u i y * partialDeriv u j y} ∈ 𝓝 x :=
        hcont_at.eventually (Ioi_mem_nhds (half_lt_self hpos))
      rcases Metric.mem_nhds_iff.mp (Filter.inter_mem (hΩ.mem_nhds hx) hnhds) with ⟨r, hr, hsub⟩
      have hint_pos : 0 < ∫ y in extBall p, ∑ i, ∑ j, aFun g y i j * partialDeriv u i y * partialDeriv u j y := by
        have hint_tot : IntegrableOn (fun y => ∑ i, ∑ j, aFun g y i j * partialDeriv u i y * partialDeriv u j y)
            (extBall p) volume := by
          rcases memLp_of_zeroDirichlet hΩ heig.1 heig.2.1 with ⟨_, hdu_Lp⟩
          refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
          have hA_bdd : ∃ M : ℝ, ∀ y, |aFun g y i j| ≤ M := by
            have hcont : Continuous (fun y => |aFun g y i j|) := (contDiff_aFun hgs hg i j).continuous.abs
            by_cases hKe : K.Nonempty
            · rcases hK.exists_isMaxOn hKe hcont.continuousOn with ⟨xmax, _, hmax⟩
              refine ⟨max 1 |aFun g xmax i j|, fun y => ?_⟩
              by_cases hy : y ∈ K
              · exact le_trans (hmax hy) (le_max_right _ _)
              · have h1 : g y = 1 := hg1 y hy
                have : |aFun g y i j| ≤ 1 := by
                  simp only [aFun, wFun, h1, Matrix.det_one, Real.sqrt_one, one_mul, inv_one,
                    Matrix.one_apply]
                  split_ifs <;> norm_num
                exact le_trans this (le_max_left _ _)
            · rw [Set.not_nonempty_iff_eq_empty] at hKe
              refine ⟨1, fun y => ?_⟩
              have h1 : g y = 1 := hg1 y (by simp [hKe])
              simp only [aFun, wFun, h1, Matrix.det_one, Real.sqrt_one, one_mul, inv_one,
                Matrix.one_apply]
              split_ifs <;> norm_num
          rcases hA_bdd with ⟨M, hM⟩
          have h1 : MemLp (partialDeriv u i) 2 (volume.restrict (extBall p)) := hdu_Lp i
          have h2 : MemLp (partialDeriv u j) 2 (volume.restrict (extBall p)) := hdu_Lp j
          have hprod : Integrable (fun y => partialDeriv u i y * partialDeriv u j y)
              (volume.restrict (extBall p)) := h1.integrable_mul h2
          have hmul : Integrable (fun y => aFun g y i j * (partialDeriv u i y * partialDeriv u j y))
              (volume.restrict (extBall p)) :=
            hprod.bdd_mul (contDiff_aFun hgs hg i j).continuous.aestronglyMeasurable
              (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hM y)
          exact hmul.congr (Filter.Eventually.of_forall fun y => by ring)
        have hball_sub : Metric.ball x r ⊆ extBall p := fun y hy => (hsub hy).1
        have hle1 : (∫ y in Metric.ball x r,
            (∑ i, ∑ j, aFun g x i j * partialDeriv u i x * partialDeriv u j x) / 2) ≤
            ∫ y in Metric.ball x r, ∑ i, ∑ j, aFun g y i j * partialDeriv u i y * partialDeriv u j y := by
          refine setIntegral_mono_on (integrableOn_const (by simp [measure_ball_lt_top.ne]))
            (hint_tot.mono_set hball_sub) measurableSet_ball fun y hy => le_of_lt (hsub hy).2
        have hle2 : (∫ y in Metric.ball x r,
            ∑ i, ∑ j, aFun g y i j * partialDeriv u i y * partialDeriv u j y) ≤
            ∫ y in extBall p, ∑ i, ∑ j, aFun g y i j * partialDeriv u i y * partialDeriv u j y :=
          setIntegral_mono_set hint_tot (Filter.Eventually.of_forall hnonneg)
            (Filter.Eventually.of_forall hball_sub)
        have hball_pos : 0 < ∫ _y in Metric.ball x r,
            (∑ i, ∑ j, aFun g x i j * partialDeriv u i x * partialDeriv u j x) / 2 := by
          rw [setIntegral_const, smul_eq_mul]
          exact mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume x hr).ne'
            measure_ball_lt_top.ne) (half_pos hpos)
        linarith
      linarith
    have hns0 : normSq (fun i => partialDeriv u i x) = 0 := by
      have h1 := (hA x (fun i => partialDeriv u i x)).1
      rw [hval0] at h1
      nlinarith [normSq_nonneg (fun i => partialDeriv u i x)]
    intro i
    exact congr_fun ((normSq_eq_zero_iff _).mp hns0) i
  -- u is locally constant on connected open extBall p, hence constant
  have hfderiv_zero : ∀ x ∈ extBall p, fderiv ℝ u x = 0 := by
    intro x hx
    ext v
    have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : ℝ) := by
      funext j; simp [Pi.single_apply]
    rw [hv, map_sum]
    simp only [map_smul, smul_eq_mul, ContinuousLinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by
      have := hgrad_zero x hx i
      unfold partialDeriv at this
      rw [this, mul_zero]
  have hconst : ∀ x ∈ extBall p, ∀ y ∈ extBall p, u x = u y := by
    intro x hx
    let S := {y ∈ extBall p | u y = u x}
    have hS_open : IsOpen S := by
      rw [Metric.isOpen_iff]
      intro y hy
      rcases Metric.isOpen_iff.mp hΩ y hy.1 with ⟨r, hr, hball⟩
      refine ⟨r, hr, fun z hz => ⟨hball hz, ?_⟩⟩
      have hconv : Convex ℝ (Metric.ball y r) := convex_ball y r
      have heq := hconv.is_const_of_fderivWithin_eq_zero
        (fun w hw => (heig.1.differentiableOn (by simp) w (hball hw)).mono hball)
        (fun w hw => by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
          exact hfderiv_zero w (hball hw))
        (Metric.mem_ball_self hr) hz
      rw [← heq, hy.2]
    have hT_open : IsOpen {y ∈ extBall p | u y ≠ u x} := by
      rw [Metric.isOpen_iff]
      intro y hy
      rcases Metric.isOpen_iff.mp hΩ y hy.1 with ⟨r, hr, hball⟩
      refine ⟨r, hr, fun z hz => ⟨hball hz, ?_⟩⟩
      have hconv : Convex ℝ (Metric.ball y r) := convex_ball y r
      have heq := hconv.is_const_of_fderivWithin_eq_zero
        (fun w hw => (heig.1.differentiableOn (by simp) w (hball hw)).mono hball)
        (fun w hw => by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
          exact hfderiv_zero w (hball hw))
        (Metric.mem_ball_self hr) hz
      rw [← heq]; exact hy.2
    have hsub := (isConnected_extBall p).isPreconnected.subset_left_of_subset_union
      hS_open hT_open (Set.disjoint_left.mpr fun z hz1 hz2 => hz2.2 hz1.2)
      (fun y hy => by by_cases h : u y = u x; exact Or.inl ⟨hy, h⟩; exact Or.inr ⟨hy, h⟩)
      ⟨x, hx, hx, rfl⟩
    intro y hy
    exact (hsub hy).2.symm
  -- If constant c ≠ 0, contradicts MemLp u 2 (volume.restrict (extBall p)) since volume = ⊤
  intro x hx
  by_contra hne
  rcases memLp_of_zeroDirichlet hΩ heig.1 heig.2.1 with ⟨hu_Lp, _⟩
  have heq : eLpNorm u 2 (volume.restrict (extBall p)) =
      eLpNorm (fun _ : Space => u x) 2 (volume.restrict (extBall p)) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    exact (hconst x hx y hy).symm
  have htop : eLpNorm (fun _ : Space => u x) 2 (volume.restrict (extBall p)) = ⊤ := by
    rw [eLpNorm_const (u x) (by norm_num) (by
      simp [Measure.restrict_apply_univ, volume_extBall_eq_top])]
    simp [Measure.restrict_apply_univ, volume_extBall_eq_top, hne]
  exact hu_Lp.2.ne (heq.trans htop)

lemma pointwise_pde_of_eigenEquation {g : Space → MetricMatrix}
    (hgs : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hg : ∀ x, (g x).PosDef)
    {Ω : Set Space} (hΩ : IsOpen Ω) {eigenvalue : ℝ} {u : Space → ℝ}
    (heig : EigenEquation g Ω eigenvalue u) :
    ∀ x ∈ Ω,
      (∑ i : Fin 3, ∑ j : Fin 3,
        partialDeriv (fun y => aFun g y i j * partialDeriv u j y) i x) +
      eigenvalue * wFun g x * u x = 0 := by
  intro x₀ hx₀
  let F : Space → ℝ := fun x =>
    (∑ i : Fin 3, ∑ j : Fin 3,
      partialDeriv (fun y => aFun g y i j * partialDeriv u j y) i x) +
    eigenvalue * wFun g x * u x
  have hF_cont : ContinuousOn F Ω := by
    refine (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_).add
      ((continuousOn_const.mul (contDiff_wFun hgs hg).continuous.continuousOn).mul
        heig.1.continuousOn)
    exact (contDiffOn_partialDeriv hΩ (n := ∞)
      ((contDiff_aFun hgs hg i j).contDiffOn.mul (contDiffOn_partialDeriv hΩ (n := ∞) heig.1 j)) i).continuousOn
  by_contra hne
  rcases Metric.isOpen_iff.mp hΩ x₀ hx₀ with ⟨r₀, hr₀, hball₀⟩
  -- Pick r ∈ (0, r₀/2) so that F keeps sign on closedBall x₀ r
  have hF_sign : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ 0 < sgn * F x₀ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  rcases hF_sign with ⟨sgn, _, hsgn_pos⟩
  have hcont_at : ContinuousAt (fun x => sgn * F x) x₀ :=
    (continuousOn_const.mul hF_cont).continuousAt (hΩ.mem_nhds hx₀)
  rcases Metric.mem_nhds_iff.mp (hcont_at.eventually (Ioi_mem_nhds (half_lt_self hsgn_pos))) with
    ⟨r₁, hr₁, hr₁_pos⟩
  set r := min (r₀ / 4) (r₁ / 2)
  have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
  -- Bump function φ supported in closedBall x₀ r, equal to 1 on closedBall x₀ (r/2)
  let b : ContDiffBump x₀ := ⟨r / 2, r, by linarith, by linarith⟩
  -- Cutoff χ equal to 1 on closedBall x₀ (2*r), supported in closedBall x₀ (3*r) ⊆ Ω
  let χb : ContDiffBump x₀ := ⟨2 * r, 3 * r, by linarith, by linarith⟩
  have hχ_supp : tsupport χb ⊆ Ω := by
    rw [χb.tsupport_eq]
    intro y hy
    apply hball₀
    have h1 : dist y x₀ ≤ 3 * r := Metric.mem_closedBall.mp hy
    have h2 : 3 * r < r₀ := by linarith [min_le_left (r₀ / 4) (r₁ / 2)]
    exact Metric.mem_ball.mpr (lt_of_le_of_lt h1 h2)
  have hb_supp : tsupport b ⊆ Ω := by
    rw [b.tsupport_eq]
    intro y hy
    apply hball₀
    have h1 : dist y x₀ ≤ r := Metric.mem_closedBall.mp hy
    have h2 : r < r₀ := by linarith [min_le_left (r₀ / 4) (r₁ / 2)]
    exact Metric.mem_ball.mpr (lt_of_le_of_lt h1 h2)
  have hb_test : TestFunction Ω b := ⟨b.contDiff, b.hasCompactSupport, hb_supp⟩
  have hweak_b := heig.2.2 b hb_test
  -- Smooth global extension ũ = χb * u
  let uExt : Space → ℝ := fun y => χb y * u y
  have huExt_smooth : ContDiff ℝ ∞ uExt := contDiff_ext_of_contDiffOn hΩ heig.1 χb.contDiff hχ_supp
  have huExt_eq : EqOn uExt u (Metric.ball x₀ (2 * r)) := fun y hy => by
    simp only [uExt, χb.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
  have hduExt_eq : ∀ j, EqOn (partialDeriv uExt j) (partialDeriv u j) (Metric.ball x₀ (2 * r)) :=
    fun j y hy => partialDeriv_eq_of_eqOn_open Metric.isOpen_ball huExt_eq hy j
  -- Rewrite weak equation using IBP on uExt and b
  have hibp : ∀ i j,
      (∫ x in Ω, aFun g x i j * partialDeriv u i x * partialDeriv b j x) =
      - ∫ x in Ω, partialDeriv (fun y => aFun g y i j * partialDeriv u i y) j x * b x := by
    intro i j
    have hball_b : tsupport b ⊆ Metric.ball x₀ (2 * r) := by
      rw [b.tsupport_eq]
      intro y hy
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith))
    have hEq1 : (∫ x in Ω, aFun g x i j * partialDeriv u i x * partialDeriv b j x) =
        ∫ x : Space, (aFun g x i j * partialDeriv uExt i x) * partialDeriv b j x := by
      rw [← integral_indicator hΩ.measurableSet]
      congr 1; funext x
      by_cases hx : x ∈ Metric.ball x₀ (2 * r)
      · have hxΩ : x ∈ Ω := hball₀ (Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hx)
          (by linarith [min_le_left (r₀ / 4) (r₁ / 2)])))
        simp [indicator_of_mem hxΩ, hduExt_eq i hx]
      · have hb0 : partialDeriv b j x = 0 := by
          have hnot : x ∉ tsupport b := fun h => hx (hball_b h)
          have hev : (b : Space → ℝ) =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem
            ((isOpen_compl_iff.mpr isClosed_closure).mem_nhds hnot)
            (fun y hy => Function.notMem_support.mp (fun h => hy (subset_closure h)))
          unfold partialDeriv; rw [hev.fderiv_eq]; simp
        by_cases hxΩ : x ∈ Ω <;> simp [indicator, hxΩ, hb0]
    have hEq2 : (∫ x in Ω, partialDeriv (fun y => aFun g y i j * partialDeriv u i y) j x * b x) =
        ∫ x : Space, partialDeriv (fun y => aFun g y i j * partialDeriv uExt i y) j x * b x := by
      rw [← integral_indicator hΩ.measurableSet]
      congr 1; funext x
      by_cases hx : x ∈ Metric.ball x₀ (2 * r)
      · have hxΩ : x ∈ Ω := hball₀ (Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hx)
          (by linarith [min_le_left (r₀ / 4) (r₁ / 2)])))
        have hpd_eq : partialDeriv (fun y => aFun g y i j * partialDeriv u i y) j x =
            partialDeriv (fun y => aFun g y i j * partialDeriv uExt i y) j x :=
          partialDeriv_eq_of_eqOn_open Metric.isOpen_ball
            (fun y hy => by simp [hduExt_eq i hy]) hx j
        simp [indicator_of_mem hxΩ, hpd_eq]
      · have hb0 : b x = 0 := Function.notMem_support.mp (fun h => hx (hball_b (subset_closure h)))
        by_cases hxΩ : x ∈ Ω <;> simp [indicator, hxΩ, hb0]
    rw [hEq1, hEq2]
    exact integral_mul_partialDeriv
      (((contDiff_aFun hgs hg i j).mul (contDiff_partialDeriv huExt_smooth i)).of_le (by simp))
      (b.contDiff (n := 1))
      (Or.inr b.hasCompactSupport) j
  -- Sum over i, j and use symmetry aFun g x i j = aFun g x j i
  have hint_F_zero : ∫ x in Ω, F x * b x = 0 := by
    have hcont_term : ∀ i j, ContinuousOn
        (fun x => aFun g x i j * partialDeriv u i x * partialDeriv b j x) Ω := fun i j =>
      ((contDiff_aFun hgs hg i j).continuous.continuousOn.mul
        (contDiffOn_partialDeriv (n := ∞) hΩ heig.1 i).continuousOn).mul
        (contDiff_partialDeriv b.contDiff j).continuous.continuousOn
    have hcb : Metric.closedBall x₀ r ⊆ Ω := fun y hy =>
      hball₀ (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy)
        (by linarith [min_le_left (r₀ / 4) (r₁ / 2)])))
    have hzero_out : ∀ {h : Space → ℝ}, (∀ x ∉ Metric.closedBall x₀ r, h x = 0) →
        ContinuousOn h Ω → IntegrableOn h Ω volume := fun {h} h0 hc => by
      have hint_cb : IntegrableOn h (Metric.closedBall x₀ r) volume :=
        (hc.mono hcb).integrableOn_compact (isCompact_closedBall x₀ r)
      rw [← integrable_indicator_iff hΩ.measurableSet]
      have heq : Ω.indicator h = (Metric.closedBall x₀ r).indicator h := by
        funext x
        by_cases hx : x ∈ Metric.closedBall x₀ r
        · simp [indicator_of_mem hx, indicator_of_mem (hcb hx)]
        · by_cases hxΩ : x ∈ Ω <;> simp [indicator, hx, hxΩ, h0 x hx]
      rw [heq, integrable_indicator_iff measurableSet_closedBall]
      exact hint_cb
    have hdb_zero : ∀ j x, x ∉ Metric.closedBall x₀ r → partialDeriv b j x = 0 := fun j x hx => by
      have hnot : x ∉ tsupport b := by rwa [b.tsupport_eq]
      have hev : (b : Space → ℝ) =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem
        ((isOpen_compl_iff.mpr isClosed_closure).mem_nhds hnot)
        (fun y hy => Function.notMem_support.mp (fun h => hy (subset_closure h)))
      unfold partialDeriv; rw [hev.fderiv_eq]; simp
    have hb_zero : ∀ x, x ∉ Metric.closedBall x₀ r → b x = 0 := fun x hx =>
      Function.notMem_support.mp (fun h => hx (b.tsupport_eq ▸ subset_closure h))
    have hweak_sum : (∑ i : Fin 3, ∑ j : Fin 3,
        ∫ x in Ω, aFun g x i j * partialDeriv u i x * partialDeriv b j x) =
        eigenvalue * ∫ x in Ω, wFun g x * u x * b x := by
      have hrew : (∫ x in Ω, Real.sqrt (g x).det *
          (∑ i, ∑ j, (g x)⁻¹ i j * partialDeriv u i x * partialDeriv b j x)) =
          ∫ x in Ω, ∑ i, ∑ j, aFun g x i j * partialDeriv u i x * partialDeriv b j x := by
        refine setIntegral_congr_fun hΩ.measurableSet fun x _ => ?_
        simp only [aFun, wFun, Finset.mul_sum, mul_assoc]
      rw [hrew] at hweak_b
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        hzero_out (fun x hx => by simp [hdb_zero j x hx]) (hcont_term i j)] at hweak_b
      simp only [wFun]
      rw [← hweak_b]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (integral_finsetSum _ fun j _ =>
        hzero_out (fun x hx => by simp [hdb_zero j x hx]) (hcont_term i j)).symm
    have hsum_ibp : (∑ i : Fin 3, ∑ j : Fin 3,
        ∫ x in Ω, partialDeriv (fun y => aFun g y i j * partialDeriv u j y) i x * b x) =
        - (eigenvalue * ∫ x in Ω, wFun g x * u x * b x) := by
      rw [← hweak_sum]
      rw [Finset.sum_comm]
      have : (∑ j : Fin 3, ∑ i : Fin 3,
          ∫ x in Ω, partialDeriv (fun y => aFun g y i j * partialDeriv u j y) i x * b x) =
          ∑ j : Fin 3, ∑ i : Fin 3,
          (- ∫ x in Ω, aFun g x j i * partialDeriv u j x * partialDeriv b i x) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have h1 := hibp j i
        have hsym : (fun y => aFun g y i j * partialDeriv u j y) =
            fun y => aFun g y j i * partialDeriv u j y := by
          funext y; rw [aFun_symm hg y i j]
        rw [hsym]; linarith
      rw [this]
      simp only [Finset.sum_neg_distrib]
    have hF_split : ∫ x in Ω, F x * b x =
        (∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x in Ω, partialDeriv (fun y => aFun g y i j * partialDeriv u j y) i x * b x) +
        eigenvalue * ∫ x in Ω, wFun g x * u x * b x := by
      have hfun : (fun x => F x * b x) =
          fun x => (∑ i : Fin 3, ∑ j : Fin 3,
            partialDeriv (fun y => aFun g y i j * partialDeriv u j y) i x * b x) +
            eigenvalue * (wFun g x * u x * b x) := by
        funext x; simp only [F, add_mul, Finset.sum_mul, mul_assoc]
      have hint_ij : ∀ i j : Fin 3, IntegrableOn
          (fun x => partialDeriv (fun y => aFun g y i j * partialDeriv u j y) i x * b x) Ω volume :=
        fun i j => hzero_out (fun x hx => by simp [hb_zero x hx])
          ((contDiffOn_partialDeriv (n := ∞) hΩ ((contDiff_aFun hgs hg i j).contDiffOn.mul
            (contDiffOn_partialDeriv (n := ∞) hΩ heig.1 j)) i).continuousOn.mul
            b.continuous.continuousOn)
      have hint_eig : IntegrableOn (fun x => eigenvalue * (wFun g x * u x * b x)) Ω volume :=
        hzero_out (fun x hx => by simp [hb_zero x hx])
          (continuousOn_const.mul (((contDiff_wFun hgs hg).continuous.continuousOn.mul
            heig.1.continuousOn).mul b.continuous.continuousOn))
      rw [hfun, integral_add (integrable_finset_sum _ fun i _ =>
        integrable_finset_sum _ fun j _ => hint_ij i j) hint_eig]
      rw [integral_const_mul, integral_finset_sum _ fun i _ =>
        integrable_finset_sum _ fun j _ => hint_ij i j]
      congr 1
      refine Finset.sum_congr rfl fun i _ => integral_finset_sum _ fun j _ => hint_ij i j
    rw [hF_split, hsum_ibp]; ring
  -- Now show sgn * ∫_Ω F x * b x > 0, contradiction!
  have hpos_int : 0 < ∫ x in Ω, sgn * F x * b x := by
    have hcb : Metric.closedBall x₀ r ⊆ Ω := fun y hy =>
      hball₀ (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy)
        (by linarith [min_le_left (r₀ / 4) (r₁ / 2)])))
    have hcb2 : Metric.ball x₀ (r / 2) ⊆ Ω := fun y hy =>
      hcb (Metric.mem_closedBall.mpr (le_of_lt (lt_trans (Metric.mem_ball.mp hy) (by linarith))))
    have hnonneg : ∀ x ∈ Ω, 0 ≤ sgn * F x * b x := fun x _ => by
      by_cases hx : x ∈ Metric.closedBall x₀ r
      · have hdist : dist x x₀ < r₁ := lt_of_le_of_lt (Metric.mem_closedBall.mp hx)
          (by linarith [min_le_right (r₀ / 4) (r₁ / 2)])
        exact mul_nonneg (le_of_lt (lt_trans (half_pos hsgn_pos) (hr₁_pos (Metric.mem_ball.mpr hdist))))
          b.nonneg
      · have hb0 : b x = 0 := Function.notMem_support.mp (fun h => hx (b.tsupport_eq ▸ subset_closure h))
        simp [hb0]
    have hint_tot : IntegrableOn (fun x => sgn * F x * b x) Ω volume := by
      have hint_cb : IntegrableOn (fun x => sgn * F x * b x) (Metric.closedBall x₀ r) volume :=
        (((continuousOn_const.mul hF_cont).mul b.continuous.continuousOn).mono hcb).integrableOn_compact
          (isCompact_closedBall x₀ r)
      rw [← integrable_indicator_iff hΩ.measurableSet]
      have heq : Ω.indicator (fun x => sgn * F x * b x) =
          (Metric.closedBall x₀ r).indicator (fun x => sgn * F x * b x) := by
        funext x
        by_cases hx : x ∈ Metric.closedBall x₀ r
        · simp [indicator_of_mem hx, indicator_of_mem (hcb hx)]
        · have hb0 : b x = 0 := Function.notMem_support.mp (fun h => hx (b.tsupport_eq ▸ subset_closure h))
          by_cases hxΩ : x ∈ Ω <;> simp [indicator, hx, hxΩ, hb0]
      rw [heq, integrable_indicator_iff measurableSet_closedBall]
      exact hint_cb
    have hle1 : (∫ _x in Metric.ball x₀ (r / 2), (sgn * F x₀) / 2) ≤
        ∫ x in Metric.ball x₀ (r / 2), sgn * F x * b x := by
      refine setIntegral_mono_on (integrableOn_const (by simp [measure_ball_lt_top.ne]))
        (hint_tot.mono_set hcb2) measurableSet_ball fun x hx => ?_
      have hb1 : b x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
      have hdist : dist x x₀ < r₁ := lt_trans (Metric.mem_ball.mp hx)
        (by linarith [min_le_right (r₀ / 4) (r₁ / 2)])
      rw [hb1, mul_one]
      exact le_of_lt (hr₁_pos (Metric.mem_ball.mpr hdist))
    have hle2 : (∫ x in Metric.ball x₀ (r / 2), sgn * F x * b x) ≤
        ∫ x in Ω, sgn * F x * b x :=
      setIntegral_mono_set hint_tot (ae_restrict_of_forall_mem hΩ.measurableSet hnonneg)
        (Filter.Eventually.of_forall hcb2)
    have hball_pos : 0 < ∫ _x in Metric.ball x₀ (r / 2), (sgn * F x₀) / 2 := by
      rw [setIntegral_const, smul_eq_mul]
      exact mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ (half_pos hr_pos)).ne'
        measure_ball_lt_top.ne) (half_pos hsgn_pos)
    linarith
  have hzero_sgn : ∫ x in Ω, sgn * F x * b x = 0 := by
    have : (fun x => sgn * F x * b x) = fun x => sgn * (F x * b x) := by funext x; ring
    rw [this, integral_const_mul, hint_F_zero, mul_zero]
  linarith

/-! ## Section 4: 3D Rellich Theorem -/

lemma hasDerivAt_eR_theta (θ φ : ℝ) (i : Fin 3) :
    HasDerivAt (fun t => eR t φ i) (eTheta θ φ i) θ := by
  fin_cases i <;> simp only [eR, eTheta]
  · simpa using (Real.hasDerivAt_sin θ).mul_const (Real.cos φ)
  · simpa using (Real.hasDerivAt_sin θ).mul_const (Real.sin φ)
  · exact Real.hasDerivAt_cos θ

lemma hasDerivAt_eR_phi (θ φ : ℝ) (i : Fin 3) :
    HasDerivAt (fun t => eR θ t i) (Real.sin θ * ePhi φ i) φ := by
  fin_cases i <;> simp only [eR, ePhi]
  · simpa [mul_neg] using (Real.hasDerivAt_cos φ).const_mul (Real.sin θ)
  · simpa using (Real.hasDerivAt_sin φ).const_mul (Real.sin θ)
  · simpa using hasDerivAt_const φ (Real.cos θ)

lemma hasDerivAt_eTheta_theta (θ φ : ℝ) (i : Fin 3) :
    HasDerivAt (fun t => eTheta t φ i) (-eR θ φ i) θ := by
  fin_cases i <;> simp only [eTheta, eR]
  · simpa [neg_mul] using (Real.hasDerivAt_cos θ).mul_const (Real.cos φ)
  · simpa [neg_mul] using (Real.hasDerivAt_cos θ).mul_const (Real.sin φ)
  · exact (Real.hasDerivAt_sin θ).neg

lemma hasDerivAt_ePhi_phi (θ φ : ℝ) (i : Fin 3) :
    HasDerivAt (fun t => ePhi t i) (-Real.sin θ * eR θ φ i - Real.cos θ * eTheta θ φ i) φ := by
  have hsc := Real.sin_sq_add_cos_sq θ
  fin_cases i <;> simp only [ePhi, eR, eTheta]
  · exact (Real.hasDerivAt_sin φ).neg.congr_deriv (by linear_combination Real.cos φ * hsc)
  · exact (Real.hasDerivAt_cos φ).congr_deriv (by linear_combination Real.sin φ * hsc)
  · exact (hasDerivAt_const φ (0 : ℝ)).congr_deriv (by ring)

lemma hasDerivAt_sph_r (r θ φ : ℝ) :
    HasDerivAt (fun t => sph t θ φ) (eR θ φ) r := by
  rw [hasDerivAt_pi]
  intro i
  simpa [sph] using (hasDerivAt_id r).mul_const (eR θ φ i)

lemma hasDerivAt_sph_theta (r θ φ : ℝ) :
    HasDerivAt (fun t => sph r t φ) (r • eTheta θ φ) θ := by
  rw [hasDerivAt_pi]
  intro i
  simpa [sph] using (hasDerivAt_eR_theta θ φ i).const_mul r

lemma hasDerivAt_sph_phi (r θ φ : ℝ) :
    HasDerivAt (fun t => sph r θ t) ((r * Real.sin θ) • ePhi φ) φ := by
  rw [hasDerivAt_pi]
  intro i
  simpa [sph, mul_assoc] using (hasDerivAt_eR_phi θ φ i).const_mul r

lemma fderiv_apply_eq_sum_partialDeriv {f : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (v : Space) :
    fderiv ℝ f x v = ∑ i : Fin 3, partialDeriv f i x * v i := by
  have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : ℝ) := by
    funext j; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

lemma hasDerivAt_comp_sph_r {f : Space → ℝ} {r θ φ : ℝ}
    (hf : DifferentiableAt ℝ f (sph r θ φ)) :
    HasDerivAt (fun t => f (sph t θ φ))
      (∑ i : Fin 3, partialDeriv f i (sph r θ φ) * eR θ φ i) r := by
  have h := hf.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_sph_r r θ φ)
  rwa [fderiv_apply_eq_sum_partialDeriv hf] at h

lemma hasDerivAt_comp_sph_theta {f : Space → ℝ} {r θ φ : ℝ}
    (hf : DifferentiableAt ℝ f (sph r θ φ)) :
    HasDerivAt (fun t => f (sph r t φ))
      (r * ∑ i : Fin 3, partialDeriv f i (sph r θ φ) * eTheta θ φ i) θ := by
  have h := hf.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_sph_theta r θ φ)
  rw [fderiv_apply_eq_sum_partialDeriv hf] at h
  refine h.congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma hasDerivAt_comp_sph_phi {f : Space → ℝ} {r θ φ : ℝ}
    (hf : DifferentiableAt ℝ f (sph r θ φ)) :
    HasDerivAt (fun t => f (sph r θ t))
      (r * Real.sin θ * ∑ i : Fin 3, partialDeriv f i (sph r θ φ) * ePhi φ i) φ := by
  have h := hf.hasFDerivAt.comp_hasDerivAt φ (hasDerivAt_sph_phi r θ φ)
  rw [fderiv_apply_eq_sum_partialDeriv hf] at h
  refine h.congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma eFrame_completeness (θ φ : ℝ) (i j : Fin 3) :
    eR θ φ i * eR θ φ j + eTheta θ φ i * eTheta θ φ j + ePhi φ i * ePhi φ j =
      if i = j then 1 else 0 := by
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq φ
  fin_cases i <;> fin_cases j <;> simp [eR, eTheta, ePhi]
  · linear_combination Real.cos φ ^ 2 * h1 + h2
  · linear_combination Real.sin φ * Real.cos φ * h1
  · ring
  · linear_combination Real.sin φ * Real.cos φ * h1
  · linear_combination Real.sin φ ^ 2 * h1 + h2
  · ring
  · ring
  · ring
  · linear_combination h1

lemma hasDerivAt_intervalIntegral_of_continuous {a b : ℝ} {F F' : ℝ → ℝ → ℝ} {r₀ δ : ℝ}
    (hδ : 0 < δ)
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc (r₀ - δ) (r₀ + δ) ×ˢ uIcc a b))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (Icc (r₀ - δ) (r₀ + δ) ×ˢ uIcc a b))
    (hdiff : ∀ r ∈ Icc (r₀ - δ) (r₀ + δ), ∀ t ∈ uIcc a b, HasDerivAt (fun s => F s t) (F' r t) r) :
    HasDerivAt (fun r => ∫ t in a..b, F r t) (∫ t in a..b, F' r₀ t) r₀ := by
  have hcomp : IsCompact (Icc (r₀ - δ) (r₀ + δ) ×ˢ uIcc a b) :=
    isCompact_Icc.prod isCompact_uIcc
  rcases hcomp.exists_bound_of_continuousOn hF'_cont with ⟨M, hM⟩
  have hmem : Icc (r₀ - δ) (r₀ + δ) ∈ 𝓝 r₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ r in 𝓝 r₀, AEStronglyMeasurable (F r) (volume.restrict (uIoc a b)) := by
    filter_upwards [hmem] with r hr
    have hc : ContinuousOn (F r) (uIcc a b) :=
      hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hr, ht⟩
    exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (F r₀) volume a b := by
    have hr₀ : r₀ ∈ Icc (r₀ - δ) (r₀ + δ) := ⟨by linarith, by linarith⟩
    exact (hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hr₀, ht⟩).intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' r₀) (volume.restrict (uIoc a b)) := by
    have hr₀ : r₀ ∈ Icc (r₀ - δ) (r₀ + δ) := ⟨by linarith, by linarith⟩
    have hc : ContinuousOn (F' r₀) (uIcc a b) :=
      hF'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hr₀, ht⟩
    exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hmem hF_meas hF_int hF'_meas
    (Filter.Eventually.of_forall fun t ht r hr => hM (r, t) ⟨hr, Set.uIoc_subset_uIcc ht⟩)
    (continuousOn_const : ContinuousOn (fun _ : ℝ => M) (uIcc a b)).intervalIntegrable
    (Filter.Eventually.of_forall fun t ht r hr => hdiff r hr t (Set.uIoc_subset_uIcc ht))).2

lemma hasDerivAt_double_intervalIntegral {a b c d : ℝ} {F F' : ℝ → ℝ → ℝ → ℝ} {r₀ δ : ℝ}
    (hδ : 0 < δ)
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)
      (Icc (r₀ - δ) (r₀ + δ) ×ˢ (uIcc a b ×ˢ uIcc c d)))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => F' p.1 p.2.1 p.2.2)
      (Icc (r₀ - δ) (r₀ + δ) ×ˢ (uIcc a b ×ˢ uIcc c d)))
    (hdiff : ∀ r ∈ Icc (r₀ - δ) (r₀ + δ), ∀ θ ∈ uIcc a b, ∀ φ ∈ uIcc c d,
      HasDerivAt (fun s => F s θ φ) (F' r θ φ) r) :
    HasDerivAt (fun r => ∫ θ in a..b, ∫ φ in c..d, F r θ φ)
      (∫ θ in a..b, ∫ φ in c..d, F' r₀ θ φ) r₀ := by
  let G : ℝ → ℝ → ℝ := fun r θ => ∫ φ in c..d, F r θ φ
  let G' : ℝ → ℝ → ℝ := fun r θ => ∫ φ in c..d, F' r θ φ
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc (r₀ - δ) (r₀ + δ) ×ˢ uIcc a b) := by
    have hcomp : IsCompact (Icc (r₀ - δ) (r₀ + δ) ×ˢ (uIcc a b ×ˢ uIcc c d)) :=
      isCompact_Icc.prod (isCompact_uIcc.prod isCompact_uIcc)
    rcases hcomp.exists_bound_of_continuousOn hF_cont with ⟨M, hM⟩
    intro p hp
    have h1 : ContinuousAt (fun q : (Icc (r₀ - δ) (r₀ + δ) ×ˢ uIcc a b) => G q.1.1 q.1.2) ⟨p, hp⟩ := by
      refine intervalIntegral.continuousAt_of_dominated_interval
        (F := fun (q : Icc (r₀ - δ) (r₀ + δ) ×ˢ uIcc a b) (φ : ℝ) => F q.1.1 q.1.2 φ)
        (bound := fun _ => M) ?_ ?_ intervalIntegrable_const ?_
      · refine Filter.Eventually.of_forall fun q => ?_
        have hc : ContinuousOn (fun φ => F q.1.1 q.1.2 φ) (uIcc c d) :=
          hF_cont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
            fun φ hφ => ⟨q.2.1, q.2.2, hφ⟩
        exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · refine Filter.Eventually.of_forall fun q => Filter.Eventually.of_forall fun φ hφ => ?_
        exact hM (q.1.1, q.1.2, φ) ⟨q.2.1, q.2.2, Set.uIoc_subset_uIcc hφ⟩
      · refine Filter.Eventually.of_forall fun φ hφ => ?_
        exact (hF_cont.comp_continuous
          ((continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_snd.comp continuous_subtype_val).prodMk continuous_const))
          (fun q => ⟨q.2.1, q.2.2, Set.uIoc_subset_uIcc hφ⟩)).continuousAt
    exact continuousWithinAt_iff_continuousAt_restrict _ hp |>.mpr h1
  have hG'_cont : ContinuousOn (fun p : ℝ × ℝ => G' p.1 p.2) (Icc (r₀ - δ) (r₀ + δ) ×ˢ uIcc a b) := by
    have hcomp : IsCompact (Icc (r₀ - δ) (r₀ + δ) ×ˢ (uIcc a b ×ˢ uIcc c d)) :=
      isCompact_Icc.prod (isCompact_uIcc.prod isCompact_uIcc)
    rcases hcomp.exists_bound_of_continuousOn hF'_cont with ⟨M, hM⟩
    intro p hp
    have h1 : ContinuousAt (fun q : (Icc (r₀ - δ) (r₀ + δ) ×ˢ uIcc a b) => G' q.1.1 q.1.2) ⟨p, hp⟩ := by
      refine intervalIntegral.continuousAt_of_dominated_interval
        (F := fun (q : Icc (r₀ - δ) (r₀ + δ) ×ˢ uIcc a b) (φ : ℝ) => F' q.1.1 q.1.2 φ)
        (bound := fun _ => M) ?_ ?_ intervalIntegrable_const ?_
      · refine Filter.Eventually.of_forall fun q => ?_
        have hc : ContinuousOn (fun φ => F' q.1.1 q.1.2 φ) (uIcc c d) :=
          hF'_cont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
            fun φ hφ => ⟨q.2.1, q.2.2, hφ⟩
        exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · refine Filter.Eventually.of_forall fun q => Filter.Eventually.of_forall fun φ hφ => ?_
        exact hM (q.1.1, q.1.2, φ) ⟨q.2.1, q.2.2, Set.uIoc_subset_uIcc hφ⟩
      · refine Filter.Eventually.of_forall fun φ hφ => ?_
        exact (hF'_cont.comp_continuous
          ((continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_snd.comp continuous_subtype_val).prodMk continuous_const))
          (fun q => ⟨q.2.1, q.2.2, Set.uIoc_subset_uIcc hφ⟩)).continuousAt
    exact continuousWithinAt_iff_continuousAt_restrict _ hp |>.mpr h1
  have hG_diff : ∀ r ∈ Icc (r₀ - δ / 2) (r₀ + δ / 2), ∀ θ ∈ uIcc a b,
      HasDerivAt (fun s => G s θ) (G' r θ) r := by
    intro r hr θ hθ
    have hsub : Icc (r - δ / 2) (r + δ / 2) ⊆ Icc (r₀ - δ) (r₀ + δ) := fun s hs =>
      ⟨by linarith [hr.1, hs.1], by linarith [hr.2, hs.2]⟩
    exact hasDerivAt_intervalIntegral_of_continuous (half_pos hδ)
      (hF_cont.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
        fun p hp => ⟨hsub hp.1, hθ, hp.2⟩)
      (hF'_cont.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
        fun p hp => ⟨hsub hp.1, hθ, hp.2⟩)
      (fun s hs φ hφ => hdiff s (hsub hs) θ hθ φ hφ)
  exact hasDerivAt_intervalIntegral_of_continuous (half_pos hδ)
    (hG_cont.mono (Set.prod_mono (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) Subset.rfl))
    (hG'_cont.mono (Set.prod_mono (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) Subset.rfl))
    hG_diff

noncomputable def sphMap (y : Space) : Space := sph (y 0) (y 1) (y 2)

lemma sphMap_injOn {R : ℝ} (hR : 0 < R) :
    InjOn sphMap (Set.univ.pi ![Ioi R, Ioo 0 Real.pi, Ioo 0 (2 * Real.pi)]) := by
  intro y hy z hz hEq
  have hy0 : R < y 0 := hy 0 (mem_univ 0)
  have hz0 : R < z 0 := hz 0 (mem_univ 0)
  have hy1 : y 1 ∈ Ioo 0 Real.pi := hy 1 (mem_univ 1)
  have hz1 : z 1 ∈ Ioo 0 Real.pi := hz 1 (mem_univ 1)
  have hy2 : y 2 ∈ Ioo 0 (2 * Real.pi) := hy 2 (mem_univ 2)
  have hz2 : z 2 ∈ Ioo 0 (2 * Real.pi) := hz 2 (mem_univ 2)
  have hr_sq : (y 0) ^ 2 = (z 0) ^ 2 := by
    have h1 := congr_arg normSq hEq
    simpa [sphMap, normSq_sph] using h1
  have hr : y 0 = z 0 := by nlinarith
  have hcosθ : Real.cos (y 1) = Real.cos (z 1) := by
    have h2 := congr_fun hEq 2
    simp only [sphMap, sph, Pi.smul_apply, smul_eq_mul, eR] at h2
    rw [hr] at h2
    exact mul_left_cancel₀ (by linarith : z 0 ≠ 0) h2
  have hθ : y 1 = z 1 :=
    Real.strictAntiOn_cos.injOn (Ioo_subset_Icc_self hy1) (Ioo_subset_Icc_self hz1) hcosθ
  have hsinθ_pos : 0 < Real.sin (z 1) := Real.sin_pos_of_pos_of_lt_pi hz1.1 hz1.2
  have hcosφ : Real.cos (y 2) = Real.cos (z 2) := by
    have h0 := congr_fun hEq 0
    simp only [sphMap, sph, Pi.smul_apply, smul_eq_mul, eR, ← mul_assoc] at h0
    rw [hr, hθ] at h0
    exact mul_left_cancel₀ (mul_ne_zero (by linarith) hsinθ_pos.ne') h0
  have hsinφ : Real.sin (y 2) = Real.sin (z 2) := by
    have h1 := congr_fun hEq 1
    simp only [sphMap, sph, Pi.smul_apply, smul_eq_mul, eR, ← mul_assoc] at h1
    rw [hr, hθ] at h1
    exact mul_left_cancel₀ (mul_ne_zero (by linarith) hsinθ_pos.ne') h1
  have hφ : y 2 = z 2 := by
    by_cases hy_le : y 2 ≤ Real.pi
    · have hsin_nn : 0 ≤ Real.sin (y 2) := Real.sin_nonneg_of_mem_Icc ⟨hy2.1.le, hy_le⟩
      have hz_le : z 2 ≤ Real.pi := by
        by_contra hgt; push Not at hgt
        have hneg : Real.sin (z 2) < 0 := by
          have h := Real.sin_neg_of_neg_of_neg_pi_lt (x := z 2 - 2 * Real.pi)
            (by linarith [hz2.2]) (by linarith)
          simpa [Real.sin_sub_two_pi] using h
        linarith
      exact Real.strictAntiOn_cos.injOn ⟨hy2.1.le, hy_le⟩ ⟨hz2.1.le, hz_le⟩ hcosφ
    · push Not at hy_le
      have hsin_neg : Real.sin (y 2) < 0 := by
        have h := Real.sin_neg_of_neg_of_neg_pi_lt (x := y 2 - 2 * Real.pi)
          (by linarith [hy2.2]) (by linarith)
        simpa [Real.sin_sub_two_pi] using h
      have hz_gt : Real.pi < z 2 := by
        by_contra hle; push Not at hle
        have hnn : 0 ≤ Real.sin (z 2) := Real.sin_nonneg_of_mem_Icc ⟨hz2.1.le, hle⟩
        linarith
      have hcos_sub : Real.cos (2 * Real.pi - y 2) = Real.cos (2 * Real.pi - z 2) := by
        simpa [Real.cos_two_pi_sub] using hcosφ
      have heq_sub := Real.strictAntiOn_cos.injOn
        ⟨by linarith [hy2.2], by linarith⟩ ⟨by linarith [hz2.2], by linarith⟩ hcos_sub
      linarith
  funext i; fin_cases i <;> assumption

lemma hasFDerivAt_sphMap_det (y : Space) :
    ∃ L : Space →L[ℝ] Space, HasFDerivAt sphMap L y ∧
      L.det = (y 0) ^ 2 * Real.sin (y 1) := by
  let M : MetricMatrix := fun i j =>
    match j with
    | ⟨0, _⟩ => eR (y 1) (y 2) i
    | ⟨1, _⟩ => y 0 * eTheta (y 1) (y 2) i
    | ⟨2, _⟩ => y 0 * Real.sin (y 1) * ePhi (y 2) i
  let L : Space →L[ℝ] Space := (Matrix.toLin' M).toContinuousLinearMap
  refine ⟨L, ?_, ?_⟩
  · have hL_pi : L = ContinuousLinearMap.pi fun i : Fin 3 =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp L := by
      ext v i; rfl
    rw [hL_pi, hasFDerivAt_pi]
    intro i
    have hp : ∀ j : Fin 3, HasFDerivAt (fun z : Space => z j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) y := fun j =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt
    have congr_fderiv : ∀ {f : Space → ℝ} {A B : Space →L[ℝ] ℝ},
        HasFDerivAt f A y → A = B → HasFDerivAt f B y := fun h he => he ▸ h
    have hcomp : HasFDerivAt (fun z : Space => sphMap z i)
        (∑ j : Fin 3, M i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) y := by
      fin_cases i <;> simp only [sphMap, sph, Pi.smul_apply, smul_eq_mul, eR, M, eTheta, ePhi,
        Fin.sum_univ_three]
      · have h1 : HasFDerivAt (fun z : Space => Real.sin (z 1))
            (Real.cos (y 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) y := by
          simpa only [Function.comp_def] using (Real.hasDerivAt_sin (y 1)).comp_hasFDerivAt y (hp 1)
        have h2 : HasFDerivAt (fun z : Space => Real.cos (z 2))
            ((-Real.sin (y 2)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) y := by
          simpa only [Function.comp_def] using (Real.hasDerivAt_cos (y 2)).comp_hasFDerivAt y (hp 2)
        refine congr_fderiv ((hp 0).mul (h1.mul h2)) ?_
        apply ContinuousLinearMap.ext; intro v
        simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul]
        ring
      · have h1 : HasFDerivAt (fun z : Space => Real.sin (z 1))
            (Real.cos (y 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) y := by
          simpa only [Function.comp_def] using (Real.hasDerivAt_sin (y 1)).comp_hasFDerivAt y (hp 1)
        have h2 : HasFDerivAt (fun z : Space => Real.sin (z 2))
            (Real.cos (y 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) y := by
          simpa only [Function.comp_def] using (Real.hasDerivAt_sin (y 2)).comp_hasFDerivAt y (hp 2)
        refine congr_fderiv ((hp 0).mul (h1.mul h2)) ?_
        apply ContinuousLinearMap.ext; intro v
        simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul]
        ring
      · have h1 : HasFDerivAt (fun z : Space => Real.cos (z 1))
            ((-Real.sin (y 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) y := by
          simpa only [Function.comp_def] using (Real.hasDerivAt_cos (y 1)).comp_hasFDerivAt y (hp 1)
        refine congr_fderiv ((hp 0).mul h1) ?_
        apply ContinuousLinearMap.ext; intro v
        simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul]
        ring
    have hL_eq : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp L =
        ∑ j : Fin 3, M i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      change (Matrix.toLin' M v) i = ∑ j : Fin 3, M i j * v j
      rw [Matrix.toLin'_apply]
      rfl
    rw [hL_eq]
    exact hcomp
  · have hdet : L.det = M.det := by
      simp [L, ContinuousLinearMap.det, LinearMap.det_toLin']
    rw [hdet, Matrix.det_fin_three]
    simp only [M, eR, eTheta, ePhi]
    have h1 := Real.sin_sq_add_cos_sq (y 1)
    have h2 := Real.sin_sq_add_cos_sq (y 2)
    linear_combination y 0 ^ 2 * Real.sin (y 1) * (Real.sin (y 2) ^ 2 + Real.cos (y 2) ^ 2) * h1 +
      y 0 ^ 2 * Real.sin (y 1) * h2

lemma integrableOn_sph_of_integrableOn_ext {R : ℝ} (hR : 0 < R) {f : Space → ℝ}
    (hf : IntegrableOn f {x | R ^ 2 < normSq x} volume) :
    IntegrableOn (fun r => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      r ^ 2 * Real.sin θ * f (sph r θ φ)) (Ioi R) volume := by
  let S : Set Space := Set.univ.pi ![Ioi R, Ioo 0 Real.pi, Ioo 0 (2 * Real.pi)]
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun i => by
    fin_cases i <;> simp [measurableSet_Ioi, measurableSet_Ioo]
  have hImg : sphMap '' S ⊆ {x | R ^ 2 < normSq x} := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [mem_ofPred_eq, sphMap, normSq_sph]
    have hy0 : R < y 0 := hy 0 (mem_univ 0)
    nlinarith
  have hf_img : IntegrableOn f (sphMap '' S) volume := hf.mono_set hImg
  let Lf : Space → Space →L[ℝ] Space := fun y => (hasFDerivAt_sphMap_det y).choose
  have hLf_deriv : ∀ y ∈ S, HasFDerivWithinAt sphMap (Lf y) S y := fun y _ =>
    (hasFDerivAt_sphMap_det y).choose_spec.1.hasFDerivWithinAt
  have hLf_det : ∀ y ∈ S, |(Lf y).det| = (y 0) ^ 2 * Real.sin (y 1) := fun y hy => by
    rw [(hasFDerivAt_sphMap_det y).choose_spec.2, abs_of_nonneg]
    have hy1 : y 1 ∈ Ioo 0 Real.pi := hy 1 (mem_univ 1)
    exact mul_nonneg (sq_nonneg _) (Real.sin_pos_of_pos_of_lt_pi hy1.1 hy1.2).le
  have hint_S : IntegrableOn (fun y : Space => (y 0) ^ 2 * Real.sin (y 1) * f (sphMap y)) S volume := by
    have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS_meas hLf_deriv
      (sphMap_injOn hR) f).mp hf_img
    exact h1.congr_fun (fun y hy => by simp [smul_eq_mul, hLf_det y hy]) hS_meas
  -- Convert S integral to iterated integral via piFinSuccAbove twice
  have hmp0 := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0).symm
  have hmp1 := (measurePreserving_piFinSuccAbove (fun _ : Fin 2 => (volume : Measure ℝ)) 0).symm
  have hS_pre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm ⁻¹' S =
      Ioi R ×ˢ (Set.univ.pi ![Ioo (0 : ℝ) Real.pi, Ioo (0 : ℝ) (2 * Real.pi)]) := by
    ext ⟨r, y'⟩
    simp only [mem_preimage, mem_prod, mem_univ_pi, S]
    constructor
    · intro h
      refine ⟨h 0, fun j => ?_⟩
      fin_cases j
      · simpa using h 1
      · exact h 2
    · rintro ⟨hr, hy'⟩ i
      fin_cases i
      · simpa using hr
      · simpa using hy' 0
      · exact hy' 1
  have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
      p.1 ^ 2 * Real.sin (p.2 0) * f (sph p.1 (p.2 0) (p.2 1)))
      ((volume.restrict (Ioi R)).prod
        (volume.restrict (Set.univ.pi ![Ioo (0 : ℝ) Real.pi, Ioo (0 : ℝ) (2 * Real.pi)]))) := by
    rw [Measure.prod_restrict, ← hS_pre]
    have h1 := ((hmp0.restrict_preimage hS_meas).integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.measurableEmbedding).mpr hint_S.integrable
    have heq1 : ((fun y : Space => (y 0) ^ 2 * Real.sin (y 1) * f (sphMap y)) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm) =
        fun p : ℝ × (Fin 2 → ℝ) => p.1 ^ 2 * Real.sin (p.2 0) * f (sph p.1 (p.2 0) (p.2 1)) := by
      funext ⟨r, y'⟩; rfl
    rwa [heq1] at h1
  have hprod_ae : ∀ᵐ r ∂(volume.restrict (Ioi R)),
      Integrable (fun p : ℝ × ℝ => r ^ 2 * Real.sin p.1 * f (sph r p.1 p.2))
        ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi)))) := by
    have hprod2 : Integrable (fun q : ℝ × (ℝ × ℝ) => q.1 ^ 2 * Real.sin q.2.1 * f (sph q.1 q.2.1 q.2.2))
        ((volume.restrict (Ioi R)).prod
          ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))))) := by
      let S2 : Set (Fin 2 → ℝ) := Set.univ.pi ![Ioo (0 : ℝ) Real.pi, Ioo (0 : ℝ) (2 * Real.pi)]
      have hS2_meas : MeasurableSet S2 := MeasurableSet.univ_pi fun j => by
        fin_cases j <;> simp [measurableSet_Ioo]
      have hS2_pre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm ⁻¹' S2 =
          Ioo (0 : ℝ) Real.pi ×ˢ (Set.univ.pi ![Ioo (0 : ℝ) (2 * Real.pi)]) := by
        ext ⟨θ, z⟩
        simp only [mem_preimage, mem_prod, mem_univ_pi, S2]
        constructor
        · intro h; refine ⟨h 0, fun j => by fin_cases j; simpa using h 1⟩
        · rintro ⟨hθ, hz⟩ j; fin_cases j
          · simpa using hθ
          · simpa using hz 0
      let e1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
      have hmp_e1 : MeasurePreserving e1 volume volume := volume_preserving_funUnique (Fin 1) ℝ
      have hS1_pre : e1.symm ⁻¹' (Set.univ.pi ![Ioo (0 : ℝ) (2 * Real.pi)]) = Ioo (0 : ℝ) (2 * Real.pi) := by
        ext φ; simp [e1]
      have hmp_inner : MeasurePreserving
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm ∘ Prod.map id e1.symm)
          ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))))
          (volume.restrict S2) := by
        have hS1_meas : MeasurableSet (Set.univ.pi ![Ioo (0 : ℝ) (2 * Real.pi)]) :=
          MeasurableSet.univ_pi fun j => by fin_cases j; simp [measurableSet_Ioo]
        have h1 : MeasurePreserving (Prod.map id e1.symm)
            ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))))
            ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod
              (volume.restrict (Set.univ.pi ![Ioo (0 : ℝ) (2 * Real.pi)]))) := by
          refine (MeasurePreserving.id _).prod ?_
          have hmp_s1 := hmp_e1.symm.restrict_preimage hS1_meas
          rwa [hS1_pre] at hmp_s1
        have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm
            ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod
              (volume.restrict (Set.univ.pi ![Ioo (0 : ℝ) (2 * Real.pi)])))
            (volume.restrict S2) := by
          rw [Measure.prod_restrict, ← hS2_pre]
          exact hmp1.restrict_preimage hS2_meas
        exact h2.comp h1
      let h_eqv : ℝ × (ℝ × ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
        (MeasurableEquiv.refl ℝ).prodCongr
          (((MeasurableEquiv.refl ℝ).prodCongr e1.symm).trans
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm)
      have hmp_eqv : MeasurePreserving h_eqv
          ((volume.restrict (Ioi R)).prod
            ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi)))))
          ((volume.restrict (Ioi R)).prod (volume.restrict S2)) :=
        (MeasurePreserving.id _).prod hmp_inner
      have h3 := (hmp_eqv.integrable_comp_emb h_eqv.measurableEmbedding).mpr hint_prod
      have heq3 : (fun p : ℝ × (Fin 2 → ℝ) => p.1 ^ 2 * Real.sin (p.2 0) * f (sph p.1 (p.2 0) (p.2 1))) ∘ h_eqv =
          fun q : ℝ × (ℝ × ℝ) => q.1 ^ 2 * Real.sin q.2.1 * f (sph q.1 q.2.1 q.2.2) := by
        funext ⟨r, θ, φ⟩
        simp [h_eqv, e1]; rfl
      rwa [heq3] at h3
    exact hprod2.prod_right_ae
  have hint_r := hint_prod.integral_prod_left
  refine hint_r.congr ?_
  filter_upwards [hprod_ae] with r hint2
  let S2 : Set (Fin 2 → ℝ) := Set.univ.pi ![Ioo (0 : ℝ) Real.pi, Ioo (0 : ℝ) (2 * Real.pi)]
  have hS2_meas : MeasurableSet S2 := MeasurableSet.univ_pi fun j => by
    fin_cases j <;> simp [measurableSet_Ioo]
  have hS2_pre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm ⁻¹' S2 =
      Ioo (0 : ℝ) Real.pi ×ˢ (Set.univ.pi ![Ioo (0 : ℝ) (2 * Real.pi)]) := by
    ext ⟨θ, z⟩
    simp only [mem_preimage, mem_prod, mem_univ_pi, S2]
    constructor
    · intro h; refine ⟨h 0, fun j => by fin_cases j; simpa using h 1⟩
    · rintro ⟨hθ, hz⟩ j; fin_cases j
      · simpa using hθ
      · simpa using hz 0
  change ∫ (y : Fin 2 → ℝ) in S2, r ^ 2 * Real.sin (y 0) * f (sph r (y 0) (y 1)) ∂(Measure.pi fun _ => volume) = _
  rw [← (hmp1.restrict_preimage hS2_meas).integral_comp', hS2_pre, ← Measure.prod_restrict]
  let e1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp_e1 : MeasurePreserving e1 volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hS1_pre : e1.symm ⁻¹' (Set.univ.pi ![Ioo (0 : ℝ) (2 * Real.pi)]) = Ioo (0 : ℝ) (2 * Real.pi) := by
    ext φ; simp [e1]
  have hS1_meas : MeasurableSet (Set.univ.pi ![Ioo (0 : ℝ) (2 * Real.pi)]) :=
    MeasurableSet.univ_pi fun j => by fin_cases j; simp [measurableSet_Ioo]
  have hprod_mp : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr e1.symm)
      ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))))
      ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod
        ((Measure.pi fun _ : Fin 1 => volume).restrict (Set.univ.pi ![Ioo (0 : ℝ) (2 * Real.pi)]))) := by
    refine (MeasurePreserving.id _).prod ?_
    have hmp_s1 := hmp_e1.symm.restrict_preimage hS1_meas
    rwa [hS1_pre] at hmp_s1
  rw [← hprod_mp.integral_comp']
  have heq_fn : (fun x : ℝ × ℝ =>
      r ^ 2 * Real.sin (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm
        (((MeasurableEquiv.refl ℝ).prodCongr e1.symm) x)) 0) *
      f (sph r (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm
        (((MeasurableEquiv.refl ℝ).prodCongr e1.symm) x)) 0)
        (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm
          (((MeasurableEquiv.refl ℝ).prodCongr e1.symm) x)) 1))) =
      fun x : ℝ × ℝ => r ^ 2 * Real.sin x.1 * f (sph r x.1 x.2) := by
    funext ⟨θ, φ⟩
    simp [e1]; rfl
  rw [heq_fn, integral_prod _ hint2]
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    integral_Ioc_eq_integral_Ioo]

lemma continuousOn_double_intervalIntegral_Ioi {R : ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ r, R < r → ∃ δ > 0, Icc (r - δ) (r + δ) ⊆ Ioi R ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)
        (Icc (r - δ) (r + δ) ×ˢ (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)))) :
    ContinuousOn (fun r => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), F r θ φ) (Ioi R) := by
  intro r hr
  rcases hF r hr with ⟨δ, hδ, _, hc⟩
  have hcomp : IsCompact (Icc (r - δ) (r + δ) ×ˢ (Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) (2 * Real.pi))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  rcases hcomp.exists_bound_of_continuousOn hc with ⟨M, hM⟩
  have hinner_c : ContinuousOn (fun p : ℝ × ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), F p.1 p.2 φ)
      (Icc (r - δ) (r + δ) ×ˢ Icc 0 Real.pi) := by
    intro q hq
    have h1 : ContinuousAt (fun z : (Icc (r - δ) (r + δ) ×ˢ Icc (0 : ℝ) Real.pi) =>
        ∫ φ in (0 : ℝ)..(2 * Real.pi), F z.1.1 z.1.2 φ) ⟨q, hq⟩ := by
      refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M) ?_ ?_
        intervalIntegrable_const ?_
      · exact Filter.Eventually.of_forall fun z =>
          ((hc.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
            fun φ hφ => ⟨z.2.1, z.2.2, by simpa [show (0 : ℝ) ≤ 2 * Real.pi by positivity] using hφ⟩).mono
            Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · exact Filter.Eventually.of_forall fun z => Filter.Eventually.of_forall fun φ hφ =>
          hM (z.1.1, z.1.2, φ) ⟨z.2.1, z.2.2,
            by simpa [show (0 : ℝ) ≤ 2 * Real.pi by positivity] using Set.uIoc_subset_uIcc hφ⟩
      · exact Filter.Eventually.of_forall fun φ hφ =>
          (hc.comp ((continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_snd.comp continuous_subtype_val).prodMk continuous_const)).continuousOn
            fun z _ => ⟨z.2.1, z.2.2,
              by simpa [show (0 : ℝ) ≤ 2 * Real.pi by positivity] using Set.uIoc_subset_uIcc hφ⟩).continuousAt
            Filter.univ_mem
    exact continuousWithinAt_iff_continuousAt_domRestrict _ hq |>.mpr h1
  have hcomp2 : IsCompact (Icc (r - δ) (r + δ) ×ˢ Icc (0 : ℝ) Real.pi) :=
    isCompact_Icc.prod isCompact_Icc
  rcases hcomp2.exists_bound_of_continuousOn hinner_c with ⟨M2, hM2⟩
  have hrmem : r ∈ Icc (r - δ) (r + δ) := ⟨by linarith, by linarith⟩
  have houter : ContinuousAt (fun z : Icc (r - δ) (r + δ) =>
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), F z.1 θ φ)
      ⟨r, hrmem⟩ := by
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M2) ?_ ?_
      intervalIntegrable_const ?_
    · exact Filter.Eventually.of_forall fun z =>
        ((hinner_c.comp (continuousOn_const.prodMk continuousOn_id)
          fun θ hθ => ⟨z.2, by simpa [Real.pi_pos.le] using hθ⟩).mono
          Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · exact Filter.Eventually.of_forall fun z => Filter.Eventually.of_forall fun θ hθ =>
        hM2 (z.1, θ) ⟨z.2, by simpa [Real.pi_pos.le] using Set.uIoc_subset_uIcc hθ⟩
    · exact Filter.Eventually.of_forall fun θ hθ =>
        (hinner_c.comp (continuous_subtype_val.prodMk continuous_const).continuousOn
          fun z _ => ⟨z.2, by simpa [Real.pi_pos.le] using Set.uIoc_subset_uIcc hθ⟩).continuousAt Filter.univ_mem
  have hwa : ContinuousWithinAt (fun s => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), F s θ φ)
      (Icc (r - δ) (r + δ)) r :=
    (continuousWithinAt_iff_continuousAt_domRestrict
      (fun s => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), F s θ φ) hrmem).mpr houter
  exact (hwa.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt

noncomputable def sphU (u : Space → ℝ) (r θ φ : ℝ) : ℝ := u (sph r θ φ)
noncomputable def sphUr (u : Space → ℝ) (r θ φ : ℝ) : ℝ :=
  ∑ i : Fin 3, partialDeriv u i (sph r θ φ) * eR θ φ i
noncomputable def sphUθ (u : Space → ℝ) (r θ φ : ℝ) : ℝ :=
  ∑ i : Fin 3, partialDeriv u i (sph r θ φ) * eTheta θ φ i
noncomputable def sphUφ (u : Space → ℝ) (r θ φ : ℝ) : ℝ :=
  ∑ i : Fin 3, partialDeriv u i (sph r θ φ) * ePhi φ i
noncomputable def sphUrr (u : Space → ℝ) (r θ φ : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, partialDeriv (partialDeriv u i) j (sph r θ φ) * eR θ φ j * eR θ φ i
noncomputable def sphV (u : Space → ℝ) (m r θ φ : ℝ) : ℝ := r ^ (m + 1) * sphU u r θ φ
noncomputable def sphVr (u : Space → ℝ) (m r θ φ : ℝ) : ℝ :=
  r ^ (m + 1) * sphUr u r θ φ + (m + 1) * r ^ m * sphU u r θ φ
noncomputable def sphVrr (u : Space → ℝ) (m r θ φ : ℝ) : ℝ :=
  r ^ (m + 1) * sphUrr u r θ φ + 2 * (m + 1) * r ^ m * sphUr u r θ φ +
  m * (m + 1) * r ^ (m - 1) * sphU u r θ φ
noncomputable def sphQ (eigenvalue : ℝ) (u : Space → ℝ) (m r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    Real.sin θ * (r ^ 2 * (sphVr u m r θ φ) ^ 2 -
      r ^ (2 * m + 4) * ((sphUθ u r θ φ) ^ 2 + (sphUφ u r θ φ) ^ 2) +
      (eigenvalue * r ^ 2 + m * (m + 1)) * (sphV u m r θ φ) ^ 2)
noncomputable def sphQ' (eigenvalue : ℝ) (u : Space → ℝ) (m r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    Real.sin θ * (2 * (2 * m + 1) * r * (sphVr u m r θ φ) ^ 2 +
      2 * eigenvalue * r * (sphV u m r θ φ) ^ 2)
noncomputable def sphJ0 (u : Space → ℝ) (m r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * (sphV u m r θ φ) ^ 2
noncomputable def sphJ1 (u : Space → ℝ) (m r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * (sphVr u m r θ φ) ^ 2

lemma sphJ0_nonneg (u : Space → ℝ) (m r : ℝ) : 0 ≤ sphJ0 u m r :=
  intervalIntegral.integral_nonneg Real.pi_pos.le fun θ hθ =>
    intervalIntegral.integral_nonneg (by positivity) fun φ _ =>
      mul_nonneg (Real.sin_nonneg_of_mem_Icc hθ) (sq_nonneg _)

lemma sphJ1_nonneg (u : Space → ℝ) (m r : ℝ) : 0 ≤ sphJ1 u m r :=
  intervalIntegral.integral_nonneg Real.pi_pos.le fun θ hθ =>
    intervalIntegral.integral_nonneg (by positivity) fun φ _ =>
      mul_nonneg (Real.sin_nonneg_of_mem_Icc hθ) (sq_nonneg _)

lemma sph_mem_ext {R r : ℝ} (hR : 0 < R) (hr : R < r) (θ φ : ℝ) :
    sph r θ φ ∈ {x : Space | R ^ 2 < normSq x} := by
  simp only [mem_ofPred_eq, normSq_sph]
  nlinarith

lemma continuous_intervalIntegral_prod {f : ℝ → ℝ → ℝ} {a b : ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    Continuous (fun θ => ∫ φ in a..b, f θ φ) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) hf a b

noncomputable def sphDθ (u : Space → ℝ) (m r θ φ : ℝ) : ℝ :=
  Real.cos θ * r ^ (m + 2) * sphUθ u r θ φ +
    Real.sin θ * r ^ (m + 2) *
      (r * ∑ i : Fin 3, ∑ j : Fin 3,
          partialDeriv (partialDeriv u i) j (sph r θ φ) * eTheta θ φ j * eTheta θ φ i -
        sphUr u r θ φ)

noncomputable def sphDφ (u : Space → ℝ) (m r θ φ : ℝ) : ℝ :=
  r ^ (m + 2) *
    (r * Real.sin θ * ∑ i : Fin 3, ∑ j : Fin 3,
        partialDeriv (partialDeriv u i) j (sph r θ φ) * ePhi φ j * ePhi φ i +
      (-Real.sin θ * sphUr u r θ φ - Real.cos θ * sphUθ u r θ φ))

lemma rellich_sph_pde {R : ℝ} (hR : 1 ≤ R) {eigenvalue : ℝ} {u : Space → ℝ}
    (hu_smooth : ContDiffOn ℝ ∞ u {x | R ^ 2 < normSq x})
    (hpde : ∀ x, R ^ 2 < normSq x →
      (∑ i : Fin 3, partialDeriv (partialDeriv u i) i x) + eigenvalue * u x = 0)
    (m : ℝ) {r : ℝ} (hr : R < r) (θ φ : ℝ) :
    HasDerivAt (fun t => Real.sin t * r ^ (m + 2) * sphUθ u r t φ) (sphDθ u m r θ φ) θ ∧
    HasDerivAt (fun t => r ^ (m + 2) * sphUφ u r θ t) (sphDφ u m r θ φ) φ ∧
    Real.sin θ * (r ^ 2 * sphVrr u m r θ φ - 2 * m * r * sphVr u m r θ φ +
      (eigenvalue * r ^ 2 + m * (m + 1)) * sphV u m r θ φ) +
      sphDθ u m r θ φ + sphDφ u m r θ φ = 0 := by
  have hOpen : IsOpen {x : Space | R ^ 2 < normSq x} := isOpen_lt continuous_const continuous_normSq
  have hR_pos : 0 < R := by linarith
  have hr_pos : 0 < r := by linarith
  have hsph_mem : ∀ {s : ℝ}, R < s → ∀ θ' φ', sph s θ' φ' ∈ {x : Space | R ^ 2 < normSq x} :=
    fun hs θ' φ' => sph_mem_ext hR_pos hs θ' φ'
  have hdu_diff : ∀ i : Fin 3, DifferentiableAt ℝ (partialDeriv u i) (sph r θ φ) := fun i =>
    ((contDiffOn_partialDeriv hOpen (n := ∞) hu_smooth i).contDiffAt
      (hOpen.mem_nhds (hsph_mem hr θ φ))).differentiableAt (by simp)
  refine ⟨?_, ?_, ?_⟩
  · have hUθ_θ : HasDerivAt (fun t => sphUθ u r t φ)
        (r * ∑ i : Fin 3, ∑ j : Fin 3,
          partialDeriv (partialDeriv u i) j (sph r θ φ) * eTheta θ φ j * eTheta θ φ i -
          sphUr u r θ φ) θ := by
      have h := HasDerivAt.sum (u := Finset.univ) fun i _ =>
        (hasDerivAt_comp_sph_theta (hdu_diff i)).mul (hasDerivAt_eTheta_theta θ φ i)
      refine h.congr_deriv ?_
      simp only [sphUr, Finset.mul_sum, Finset.sum_mul, mul_neg, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, sub_eq_add_neg]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_assoc]
    have h1 := ((Real.hasDerivAt_sin θ).mul_const (r ^ (m + 2))).mul hUθ_θ
    exact h1.congr_deriv (by dsimp only [sphDθ]; try ring)
  · have hUφ_φ : HasDerivAt (fun t => sphUφ u r θ t)
        (r * Real.sin θ * ∑ i : Fin 3, ∑ j : Fin 3,
          partialDeriv (partialDeriv u i) j (sph r θ φ) * ePhi φ j * ePhi φ i +
          (-Real.sin θ * sphUr u r θ φ - Real.cos θ * sphUθ u r θ φ)) φ := by
      have h := HasDerivAt.sum (u := Finset.univ) fun i _ =>
        (hasDerivAt_comp_sph_phi (hdu_diff i)).mul (hasDerivAt_ePhi_phi θ φ i)
      refine h.congr_deriv ?_
      simp only [sphUr, sphUθ, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib,
        mul_sub, Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [mul_assoc]
      · ring_nf
        simp only [← Finset.mul_sum, mul_comm, mul_left_comm]
    exact hUφ_φ.const_mul (r ^ (m + 2))
  · have hLap : ∑ i : Fin 3, ∑ j : Fin 3,
        partialDeriv (partialDeriv u i) j (sph r θ φ) *
          (eR θ φ j * eR θ φ i + eTheta θ φ j * eTheta θ φ i + ePhi φ j * ePhi φ i) =
        - eigenvalue * sphU u r θ φ := by
      have h1 : ∀ i j : Fin 3,
          eR θ φ j * eR θ φ i + eTheta θ φ j * eTheta θ φ i + ePhi φ j * ePhi φ i =
          if j = i then 1 else 0 := fun i j => eFrame_completeness θ φ j i
      simp_rw [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [if_true]
      dsimp only [sphU]
      linarith [hpde (sph r θ φ) (hsph_mem hr θ φ)]
    have hpow1 : r ^ (m + 2) = r ^ 2 * r ^ m := by
      rw [show m + 2 = 2 + m by ring, Real.rpow_add hr_pos, Real.rpow_two]
    have hpow2 : r ^ (m + 1) = r * r ^ m := by
      rw [show m + 1 = 1 + m by ring, Real.rpow_add hr_pos, Real.rpow_one]
    have hpow3 : r ^ (m - 1) = r⁻¹ * r ^ m := by
      rw [show m - 1 = (-1 : ℝ) + m by ring, Real.rpow_add hr_pos, Real.rpow_neg_one]
    have hsum_split : sphUrr u r θ φ +
        (∑ i : Fin 3, ∑ j : Fin 3,
          partialDeriv (partialDeriv u i) j (sph r θ φ) * eTheta θ φ j * eTheta θ φ i) +
        (∑ i : Fin 3, ∑ j : Fin 3,
          partialDeriv (partialDeriv u i) j (sph r θ φ) * ePhi φ j * ePhi φ i) =
        - eigenvalue * sphU u r θ φ := by
      rw [← hLap]
      dsimp only [sphUrr]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    dsimp only [sphDθ, sphDφ, sphV, sphVr, sphVrr]
    rw [hpow1, hpow2, hpow3]
    have hinv : r ^ 2 * (m * (m + 1) * (r⁻¹ * r ^ m) * sphU u r θ φ) =
        m * (m + 1) * r * r ^ m * sphU u r θ φ := by
      field_simp [hr_pos.ne']
    linear_combination Real.sin θ * r ^ 3 * r ^ m * hsum_split + Real.sin θ * hinv

noncomputable def sphUθ_r (u : Space → ℝ) (s θ φ : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    partialDeriv (partialDeriv u i) j (sph s θ φ) * eR θ φ j * eTheta θ φ i

noncomputable def sphUφ_r (u : Space → ℝ) (s θ φ : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    partialDeriv (partialDeriv u i) j (sph s θ φ) * eR θ φ j * ePhi φ i

noncomputable def sphF (eigenvalue : ℝ) (u : Space → ℝ) (m s θ φ : ℝ) : ℝ :=
  Real.sin θ * (s ^ 2 * (sphVr u m s θ φ) ^ 2 -
    s ^ (2 * m + 4) * ((sphUθ u s θ φ) ^ 2 + (sphUφ u s θ φ) ^ 2) +
    (eigenvalue * s ^ 2 + m * (m + 1)) * (sphV u m s θ φ) ^ 2)

noncomputable def sphF' (eigenvalue : ℝ) (u : Space → ℝ) (m s θ φ : ℝ) : ℝ :=
  Real.sin θ * (2 * s * (sphVr u m s θ φ) ^ 2 + 2 * s ^ 2 * sphVr u m s θ φ * sphVrr u m s θ φ -
    ((2 * m + 4) * s ^ (2 * m + 3) * ((sphUθ u s θ φ) ^ 2 + (sphUφ u s θ φ) ^ 2) +
      s ^ (2 * m + 4) * (2 * sphUθ u s θ φ * sphUθ_r u s θ φ + 2 * sphUφ u s θ φ * sphUφ_r u s θ φ)) +
    2 * eigenvalue * s * (sphV u m s θ φ) ^ 2 +
    2 * (eigenvalue * s ^ 2 + m * (m + 1)) * sphV u m s θ φ * sphVr u m s θ φ)

set_option maxHeartbeats 800000 in
lemma rellich_Q_deriv_raw {R : ℝ} (hR : 1 ≤ R) {eigenvalue : ℝ} {u : Space → ℝ}
    (hu_smooth : ContDiffOn ℝ ∞ u {x | R ^ 2 < normSq x})
    (m : ℝ) {r : ℝ} (hr : R < r) :
    HasDerivAt (sphQ eigenvalue u m)
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), sphF' eigenvalue u m r θ φ) r := by
  have hOpen : IsOpen {x : Space | R ^ 2 < normSq x} := isOpen_lt continuous_const continuous_normSq
  have hR_pos : 0 < R := by linarith
  have hsph_mem : ∀ {s : ℝ}, R < s → ∀ θ φ, sph s θ φ ∈ {x : Space | R ^ 2 < normSq x} :=
    fun hs θ φ => sph_mem_ext hR_pos hs θ φ
  have hu_diff : ∀ {s : ℝ}, R < s → ∀ θ φ, DifferentiableAt ℝ u (sph s θ φ) := fun hs θ φ =>
    (hu_smooth.contDiffAt (hOpen.mem_nhds (hsph_mem hs θ φ))).differentiableAt (by simp)
  have hdu_diff : ∀ {s : ℝ}, R < s → ∀ θ φ i, DifferentiableAt ℝ (partialDeriv u i) (sph s θ φ) :=
    fun hs θ φ i =>
      ((contDiffOn_partialDeriv hOpen (n := ∞) hu_smooth i).contDiffAt
        (hOpen.mem_nhds (hsph_mem hs θ φ))).differentiableAt (by simp)
  have hU_r : ∀ {s : ℝ}, R < s → ∀ θ φ, HasDerivAt (fun t => sphU u t θ φ) (sphUr u s θ φ) s :=
    fun hs θ φ => hasDerivAt_comp_sph_r (hu_diff hs θ φ)
  have hUr_r : ∀ {s : ℝ}, R < s → ∀ θ φ, HasDerivAt (fun t => sphUr u t θ φ) (sphUrr u s θ φ) s := by
    intro s hs θ φ
    have h := HasDerivAt.sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_comp_sph_r (hdu_diff hs θ φ i)).mul_const (eR θ φ i)
    exact h.congr_deriv (by simp [sphUrr, Finset.sum_mul])
  have hV_r : ∀ {s : ℝ}, R < s → ∀ θ φ, HasDerivAt (fun t => sphV u m t θ φ) (sphVr u m s θ φ) s := by
    intro s hs θ φ
    have hs_pos : 0 < s := by linarith
    have hp : HasDerivAt (fun t : ℝ => t ^ (m + 1)) ((m + 1) * s ^ m) s := by
      simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := m + 1) (Or.inl hs_pos.ne')
    exact (hp.mul (hU_r hs θ φ)).congr_deriv (by dsimp only [sphVr]; ring)
  have hVr_r : ∀ {s : ℝ}, R < s → ∀ θ φ, HasDerivAt (fun t => sphVr u m t θ φ) (sphVrr u m s θ φ) s := by
    intro s hs θ φ
    have hs_pos : 0 < s := by linarith
    have hp1 : HasDerivAt (fun t : ℝ => t ^ (m + 1)) ((m + 1) * s ^ m) s := by
      simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := m + 1) (Or.inl hs_pos.ne')
    have hp2 : HasDerivAt (fun t : ℝ => t ^ m) (m * s ^ (m - 1)) s :=
      Real.hasDerivAt_rpow_const (p := m) (Or.inl hs_pos.ne')
    have h1 := hp1.mul (hUr_r hs θ φ)
    have h2 := ((hp2.const_mul (m + 1)).mul (hU_r hs θ φ))
    exact (h1.add h2).congr_deriv (by dsimp only [sphVrr]; ring)
  set δ := (r - R) / 2 with hδ_def
  have hδ : 0 < δ := by linarith [hδ_def]
  have hsub_R : ∀ s ∈ Icc (r - δ) (r + δ), R < s := fun s hs => by linarith [hs.1, hδ_def]
  have hF_diff : ∀ s ∈ Icc (r - δ) (r + δ), ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
      ∀ φ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t => sphF eigenvalue u m t θ φ) (sphF' eigenvalue u m s θ φ) s := by
    intro s hs θ _ φ _
    have hsR : R < s := hsub_R s hs
    have hs_pos : 0 < s := by linarith
    have hUθ_dr : HasDerivAt (fun t => sphUθ u t θ φ) (sphUθ_r u s θ φ) s := by
      have h := HasDerivAt.sum (u := Finset.univ) fun i _ =>
        (hasDerivAt_comp_sph_r (hdu_diff hsR θ φ i)).mul_const (eTheta θ φ i)
      exact h.congr_deriv (by simp [sphUθ_r, Finset.sum_mul])
    have hUφ_dr : HasDerivAt (fun t => sphUφ u t θ φ) (sphUφ_r u s θ φ) s := by
      have h := HasDerivAt.sum (u := Finset.univ) fun i _ =>
        (hasDerivAt_comp_sph_r (hdu_diff hsR θ φ i)).mul_const (ePhi φ i)
      exact h.congr_deriv (by simp [sphUφ_r, Finset.sum_mul])
    have h1 : HasDerivAt (fun t => t ^ 2 * (sphVr u m t θ φ) ^ 2)
        (2 * s * (sphVr u m s θ φ) ^ 2 + 2 * s ^ 2 * sphVr u m s θ φ * sphVrr u m s θ φ) s :=
      ((hasDerivAt_pow 2 s).mul ((hVr_r hsR θ φ).pow 2)).congr_deriv (by norm_num; ring)
    have h2 : HasDerivAt (fun t => t ^ (2 * m + 4) * ((sphUθ u t θ φ) ^ 2 + (sphUφ u t θ φ) ^ 2))
        ((2 * m + 4) * s ^ (2 * m + 3) * ((sphUθ u s θ φ) ^ 2 + (sphUφ u s θ φ) ^ 2) +
          s ^ (2 * m + 4) * (2 * sphUθ u s θ φ * sphUθ_r u s θ φ + 2 * sphUφ u s θ φ * sphUφ_r u s θ φ)) s := by
      have hp : HasDerivAt (fun t : ℝ => t ^ (2 * m + 4)) ((2 * m + 4) * s ^ (2 * m + 3)) s := by
        have := Real.hasDerivAt_rpow_const (p := 2 * m + 4) (Or.inl hs_pos.ne')
        rwa [show 2 * m + 4 - 1 = 2 * m + 3 by ring] at this
      exact (hp.mul ((hUθ_dr.pow 2).add (hUφ_dr.pow 2))).congr_deriv (by norm_num; try ring)
    have h3 : HasDerivAt (fun t => (eigenvalue * t ^ 2 + m * (m + 1)) * (sphV u m t θ φ) ^ 2)
        (2 * eigenvalue * s * (sphV u m s θ φ) ^ 2 +
          2 * (eigenvalue * s ^ 2 + m * (m + 1)) * sphV u m s θ φ * sphVr u m s θ φ) s := by
      have hc : HasDerivAt (fun t => eigenvalue * t ^ 2 + m * (m + 1)) (2 * eigenvalue * s) s :=
        (((hasDerivAt_pow 2 s).const_mul eigenvalue).add (hasDerivAt_const s (m * (m + 1)))).congr_deriv (by norm_num; ring)
      exact (hc.mul ((hV_r hsR θ φ).pow 2)).congr_deriv (by norm_num; ring)
    exact (((h1.sub h2).add h3).const_mul (Real.sin θ)).congr_deriv (by dsimp only [sphF']; ring)
  let box := Icc (r - δ) (r + δ) ×ˢ (uIcc (0 : ℝ) Real.pi ×ˢ uIcc (0 : ℝ) (2 * Real.pi))
  have hbox_mem : ∀ p ∈ box, sph p.1 p.2.1 p.2.2 ∈ {x : Space | R ^ 2 < normSq x} := fun p hp =>
    hsph_mem (hsub_R p.1 hp.1) p.2.1 p.2.2
  have hbox_pos : ∀ p ∈ box, p.1 ≠ 0 := fun p hp => by linarith [hsub_R p.1 hp.1]
  have hU_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => sphU u p.1 p.2.1 p.2.2) box :=
    hu_smooth.continuousOn.comp continuous_sph_tuple.continuousOn hbox_mem
  have hdu_cont : ∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ × ℝ => partialDeriv u i (sph p.1 p.2.1 p.2.2)) box :=
    fun i => (contDiffOn_partialDeriv hOpen (n := ∞) hu_smooth i).continuousOn.comp
      continuous_sph_tuple.continuousOn hbox_mem
  have hd2u_cont : ∀ i j : Fin 3, ContinuousOn
      (fun p : ℝ × ℝ × ℝ => partialDeriv (partialDeriv u i) j (sph p.1 p.2.1 p.2.2)) box := fun i j =>
    (contDiffOn_partialDeriv hOpen (n := ∞) (contDiffOn_partialDeriv hOpen (n := ∞) hu_smooth i) j).continuousOn.comp
      continuous_sph_tuple.continuousOn hbox_mem
  have heR_cont : ∀ i : Fin 3, Continuous (fun p : ℝ × ℝ × ℝ => eR p.2.1 p.2.2 i) := fun i => by
    fin_cases i <;> simp [eR] <;> fun_prop
  have heTh_cont : ∀ i : Fin 3, Continuous (fun p : ℝ × ℝ × ℝ => eTheta p.2.1 p.2.2 i) := fun i => by
    fin_cases i <;> simp [eTheta] <;> fun_prop
  have hePh_cont : ∀ i : Fin 3, Continuous (fun p : ℝ × ℝ × ℝ => ePhi p.2.2 i) := fun i => by
    fin_cases i <;> simp [ePhi] <;> fun_prop
  have hUr_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => sphUr u p.1 p.2.1 p.2.2) box :=
    continuousOn_finsetSum _ fun i _ => (hdu_cont i).mul (heR_cont i).continuousOn
  have hUθ_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => sphUθ u p.1 p.2.1 p.2.2) box :=
    continuousOn_finsetSum _ fun i _ => (hdu_cont i).mul (heTh_cont i).continuousOn
  have hUφ_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => sphUφ u p.1 p.2.1 p.2.2) box :=
    continuousOn_finsetSum _ fun i _ => (hdu_cont i).mul (hePh_cont i).continuousOn
  have hUrr_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => sphUrr u p.1 p.2.1 p.2.2) box :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((hd2u_cont i j).mul (heR_cont j).continuousOn).mul (heR_cont i).continuousOn
  have hUθr_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => sphUθ_r u p.1 p.2.1 p.2.2) box :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((hd2u_cont i j).mul (heR_cont j).continuousOn).mul (heTh_cont i).continuousOn
  have hUφr_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => sphUφ_r u p.1 p.2.1 p.2.2) box :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((hd2u_cont i j).mul (heR_cont j).continuousOn).mul (hePh_cont i).continuousOn
  have hrpow_cont : ∀ c : ℝ, ContinuousOn (fun p : ℝ × ℝ × ℝ => p.1 ^ c) box := fun c =>
    continuousOn_fst.rpow_const fun p hp => Or.inl (hbox_pos p hp)
  have hV_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => sphV u m p.1 p.2.1 p.2.2) box :=
    (hrpow_cont (m + 1)).mul hU_cont
  have hVr_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => sphVr u m p.1 p.2.1 p.2.2) box :=
    ((hrpow_cont (m + 1)).mul hUr_cont).add ((continuousOn_const.mul (hrpow_cont m)).mul hU_cont)
  have hVrr_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => sphVrr u m p.1 p.2.1 p.2.2) box :=
    (((hrpow_cont (m + 1)).mul hUrr_cont).add
      ((continuousOn_const.mul (hrpow_cont m)).mul hUr_cont)).add
      ((continuousOn_const.mul (hrpow_cont (m - 1))).mul hU_cont)
  have hsin_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => Real.sin p.2.1) box :=
    (Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).continuousOn
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => sphF eigenvalue u m p.1 p.2.1 p.2.2) box :=
    hsin_cont.mul ((((continuousOn_fst.pow 2).mul (hVr_cont.pow 2)).sub
      ((hrpow_cont (2 * m + 4)).mul ((hUθ_cont.pow 2).add (hUφ_cont.pow 2)))).add
      (((continuousOn_const.mul (continuousOn_fst.pow 2)).add continuousOn_const).mul (hV_cont.pow 2)))
  have hF'_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => sphF' eigenvalue u m p.1 p.2.1 p.2.2) box :=
    hsin_cont.mul ((((((continuousOn_const.mul continuousOn_fst).mul (hVr_cont.pow 2)).add
      (((continuousOn_const.mul (continuousOn_fst.pow 2)).mul hVr_cont).mul hVrr_cont)).sub
      (((continuousOn_const.mul (hrpow_cont (2 * m + 3))).mul ((hUθ_cont.pow 2).add (hUφ_cont.pow 2))).add
        ((hrpow_cont (2 * m + 4)).mul
          (((continuousOn_const.mul hUθ_cont).mul hUθr_cont).add
            ((continuousOn_const.mul hUφ_cont).mul hUφr_cont))))).add
      ((continuousOn_const.mul continuousOn_fst).mul (hV_cont.pow 2))).add
      (((continuousOn_const.mul ((continuousOn_const.mul (continuousOn_fst.pow 2)).add continuousOn_const)).mul
        hV_cont).mul hVr_cont))
  exact hasDerivAt_double_intervalIntegral hδ hF_cont hF'_cont hF_diff

set_option maxHeartbeats 800000 in
lemma rellich_Q_deriv {R : ℝ} (hR : 1 ≤ R) {eigenvalue : ℝ} {u : Space → ℝ}
    (hu_smooth : ContDiffOn ℝ ∞ u {x | R ^ 2 < normSq x})
    (hpde : ∀ x, R ^ 2 < normSq x →
      (∑ i : Fin 3, partialDeriv (partialDeriv u i) i x) + eigenvalue * u x = 0)
    (m : ℝ) {r : ℝ} (hr : R < r) :
    HasDerivAt (sphQ eigenvalue u m) (sphQ' eigenvalue u m r) r := by
  have hderiv_raw := rellich_Q_deriv_raw hR hu_smooth (eigenvalue := eigenvalue) m hr
  suffices hEq : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), sphF' eigenvalue u m r θ φ) =
      sphQ' eigenvalue u m r by
    rwa [hEq] at hderiv_raw
  have hOpen : IsOpen {x : Space | R ^ 2 < normSq x} := isOpen_lt continuous_const continuous_normSq
  have hR_pos : 0 < R := by linarith
  have hr_pos : 0 < r := by linarith
  have hsph_mem : ∀ θ φ, sph r θ φ ∈ {x : Space | R ^ 2 < normSq x} :=
    fun θ φ => sph_mem_ext hR_pos hr θ φ
  have hu_diff : ∀ θ φ, DifferentiableAt ℝ u (sph r θ φ) := fun θ φ =>
    (hu_smooth.contDiffAt (hOpen.mem_nhds (hsph_mem θ φ))).differentiableAt (by simp)
  have hdu_diff : ∀ θ φ i, DifferentiableAt ℝ (partialDeriv u i) (sph r θ φ) := fun θ φ i =>
    ((contDiffOn_partialDeriv hOpen (n := ∞) hu_smooth i).contDiffAt
      (hOpen.mem_nhds (hsph_mem θ φ))).differentiableAt (by simp)
  have hU_θ : ∀ θ φ, HasDerivAt (fun t => sphU u r t φ) (r * sphUθ u r θ φ) θ :=
    fun θ φ => hasDerivAt_comp_sph_theta (hu_diff θ φ)
  have hU_φ : ∀ θ φ, HasDerivAt (fun t => sphU u r θ t) (r * Real.sin θ * sphUφ u r θ φ) φ :=
    fun θ φ => hasDerivAt_comp_sph_phi (hu_diff θ φ)
  have h_sph_pde := rellich_sph_pde hR hu_smooth hpde m hr
  have hVr_θ : ∀ θ φ, HasDerivAt (fun t => sphVr u m r t φ)
      ((m + 2) * r ^ (m + 1) * sphUθ u r θ φ + r ^ (m + 2) * sphUθ_r u r θ φ) θ := by
    intro θ φ
    have hUr_θ : HasDerivAt (fun t => sphUr u r t φ) (r * sphUθ_r u r θ φ + sphUθ u r θ φ) θ := by
      have h := HasDerivAt.sum (u := Finset.univ) fun i _ =>
        (hasDerivAt_comp_sph_theta (hdu_diff θ φ i)).mul (hasDerivAt_eR_theta θ φ i)
      refine h.congr_deriv ?_
      simp only [sphUθ, sphUθ_r, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hsym := partialDeriv_comm
        ((hu_smooth.contDiffAt (hOpen.mem_nhds (hsph_mem θ φ))).of_le (m := 2)
          (WithTop.coe_le_coe.mpr le_top)) i j
      rw [hsym]; ring
    have h1 := (hUr_θ.const_mul (r ^ (m + 1))).add ((hU_θ θ φ).const_mul ((m + 1) * r ^ m))
    refine h1.congr_deriv ?_
    have hpow1 : r ^ (m + 2) = r * r ^ (m + 1) := by
      rw [show m + 2 = 1 + (m + 1) by ring, Real.rpow_add hr_pos, Real.rpow_one]
    have hpow2 : r ^ (m + 1) = r * r ^ m := by
      rw [show m + 1 = 1 + m by ring, Real.rpow_add hr_pos, Real.rpow_one]
    rw [hpow1, hpow2]; ring
  have hVr_φ : ∀ θ φ, HasDerivAt (fun t => sphVr u m r θ t)
      (Real.sin θ * ((m + 2) * r ^ (m + 1) * sphUφ u r θ φ + r ^ (m + 2) * sphUφ_r u r θ φ)) φ := by
    intro θ φ
    have hUr_φ : HasDerivAt (fun t => sphUr u r θ t)
        (r * Real.sin θ * sphUφ_r u r θ φ + Real.sin θ * sphUφ u r θ φ) φ := by
      have h := HasDerivAt.sum (u := Finset.univ) fun i _ =>
        (hasDerivAt_comp_sph_phi (hdu_diff θ φ i)).mul (hasDerivAt_eR_phi θ φ i)
      refine h.congr_deriv ?_
      simp only [sphUφ, sphUφ_r, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hsym := partialDeriv_comm
          ((hu_smooth.contDiffAt (hOpen.mem_nhds (hsph_mem θ φ))).of_le (m := 2)
            (WithTop.coe_le_coe.mpr le_top)) i j
        rw [hsym]; ring
      · refine Finset.sum_congr rfl fun i _ => ?_; ring
    have h1 := (hUr_φ.const_mul (r ^ (m + 1))).add ((hU_φ θ φ).const_mul ((m + 1) * r ^ m))
    refine h1.congr_deriv ?_
    have hpow1 : r ^ (m + 2) = r * r ^ (m + 1) := by
      rw [show m + 2 = 1 + (m + 1) by ring, Real.rpow_add hr_pos, Real.rpow_one]
    have hpow2 : r ^ (m + 1) = r * r ^ m := by
      rw [show m + 1 = 1 + m by ring, Real.rpow_add hr_pos, Real.rpow_one]
    rw [hpow1, hpow2]; ring
  let Aθ : ℝ → ℝ → ℝ := fun θ φ => 2 * (Real.sin θ * r ^ (m + 2) * sphUθ u r θ φ * sphVr u m r θ φ)
  let Aφ : ℝ → ℝ → ℝ := fun θ φ => 2 * (r ^ (m + 2) * sphUφ u r θ φ * sphVr u m r θ φ)
  let Bθ : ℝ → ℝ → ℝ := fun θ φ =>
    2 * (sphDθ u m r θ φ * sphVr u m r θ φ +
      Real.sin θ * r ^ (m + 2) * sphUθ u r θ φ *
        ((m + 2) * r ^ (m + 1) * sphUθ u r θ φ + r ^ (m + 2) * sphUθ_r u r θ φ))
  let Bφ : ℝ → ℝ → ℝ := fun θ φ =>
    2 * (sphDφ u m r θ φ * sphVr u m r θ φ +
      r ^ (m + 2) * sphUφ u r θ φ *
        (Real.sin θ * ((m + 2) * r ^ (m + 1) * sphUφ u r θ φ + r ^ (m + 2) * sphUφ_r u r θ φ)))
  have hpt : ∀ θ φ, sphF' eigenvalue u m r θ φ =
      Real.sin θ * (2 * (2 * m + 1) * r * (sphVr u m r θ φ) ^ 2 +
        2 * eigenvalue * r * (sphV u m r θ φ) ^ 2) - Bθ θ φ - Bφ θ φ := by
    intro θ φ
    have hpde_sph := (h_sph_pde θ φ).2.2
    have hp1 : r ^ (2 * m + 3) = r ^ (m + 2) * r ^ (m + 1) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    have hp2 : r ^ (2 * m + 4) = r ^ (m + 2) * r ^ (m + 2) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    dsimp only [sphF', Bθ, Bφ]
    rw [hp1, hp2]
    linear_combination 2 * sphVr u m r θ φ * hpde_sph
  -- Continuity of everything on ℝ × ℝ (in (θ, φ))
  have hsph_c : Continuous (fun p : ℝ × ℝ => sph r p.1 p.2) := by
    refine continuous_pi fun i => ?_; fin_cases i <;> simp [sph, eR] <;> fun_prop
  have hc0 : Continuous (fun p : ℝ × ℝ => sphU u r p.1 p.2) :=
    hu_smooth.continuousOn.comp_continuous hsph_c (fun p => hsph_mem p.1 p.2)
  have hc1 : ∀ i, Continuous (fun p : ℝ × ℝ => partialDeriv u i (sph r p.1 p.2)) := fun i =>
    (contDiffOn_partialDeriv hOpen (n := ∞) hu_smooth i).continuousOn.comp_continuous
      hsph_c (fun p => hsph_mem p.1 p.2)
  have hc2 : ∀ i j, Continuous (fun p : ℝ × ℝ => partialDeriv (partialDeriv u i) j (sph r p.1 p.2)) := fun i j =>
    (contDiffOn_partialDeriv hOpen (n := ∞)
      (contDiffOn_partialDeriv hOpen (n := ∞) hu_smooth i) j).continuousOn.comp_continuous
      hsph_c (fun p => hsph_mem p.1 p.2)
  have heRc : ∀ i, Continuous (fun p : ℝ × ℝ => eR p.1 p.2 i) := fun i => by fin_cases i <;> simp [eR] <;> fun_prop
  have heThc : ∀ i, Continuous (fun p : ℝ × ℝ => eTheta p.1 p.2 i) := fun i => by fin_cases i <;> simp [eTheta] <;> fun_prop
  have hePhc : ∀ i, Continuous (fun p : ℝ × ℝ => ePhi p.2 i) := fun i => by fin_cases i <;> simp [ePhi] <;> fun_prop
  have hUrc : Continuous (fun p : ℝ × ℝ => sphUr u r p.1 p.2) := continuous_finsetSum _ fun i _ => (hc1 i).mul (heRc i)
  have hUθc : Continuous (fun p : ℝ × ℝ => sphUθ u r p.1 p.2) := continuous_finsetSum _ fun i _ => (hc1 i).mul (heThc i)
  have hUφc : Continuous (fun p : ℝ × ℝ => sphUφ u r p.1 p.2) := continuous_finsetSum _ fun i _ => (hc1 i).mul (hePhc i)
  have hVc : Continuous (fun p : ℝ × ℝ => sphV u m r p.1 p.2) := continuous_const.mul hc0
  have hVrc : Continuous (fun p : ℝ × ℝ => sphVr u m r p.1 p.2) :=
    (continuous_const.mul hUrc).add (continuous_const.mul hc0)
  have hUθrc : Continuous (fun p : ℝ × ℝ => sphUθ_r u r p.1 p.2) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ((hc2 i j).mul (heRc j)).mul (heThc i)
  have hUφrc : Continuous (fun p : ℝ × ℝ => sphUφ_r u r p.1 p.2) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ((hc2 i j).mul (heRc j)).mul (hePhc i)
  have hcos : Continuous (fun p : ℝ × ℝ => Real.cos p.1) := Real.continuous_cos.comp continuous_fst
  have hsin : Continuous (fun p : ℝ × ℝ => Real.sin p.1) := Real.continuous_sin.comp continuous_fst
  have hDθc : Continuous (fun p : ℝ × ℝ => sphDθ u m r p.1 p.2) := by
    have hsumc : Continuous (fun p : ℝ × ℝ => ∑ i : Fin 3, ∑ j : Fin 3,
        partialDeriv (partialDeriv u i) j (sph r p.1 p.2) * eTheta p.1 p.2 j * eTheta p.1 p.2 i) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ((hc2 i j).mul (heThc j)).mul (heThc i)
    exact ((hcos.mul continuous_const).mul hUθc).add
      ((hsin.mul continuous_const).mul ((continuous_const.mul hsumc).sub hUrc))
  have hDφc : Continuous (fun p : ℝ × ℝ => sphDφ u m r p.1 p.2) := by
    have hsumc : Continuous (fun p : ℝ × ℝ => ∑ i : Fin 3, ∑ j : Fin 3,
        partialDeriv (partialDeriv u i) j (sph r p.1 p.2) * ePhi p.2 j * ePhi p.2 i) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ((hc2 i j).mul (hePhc j)).mul (hePhc i)
    exact continuous_const.mul
      (((continuous_const.mul hsin).mul hsumc).add ((hsin.neg.mul hUrc).sub (hcos.mul hUθc)))
  have hBθ_cont2 : Continuous (fun p : ℝ × ℝ => Bθ p.1 p.2) :=
    continuous_const.mul ((hDθc.mul hVrc).add
      (((hsin.mul continuous_const).mul hUθc).mul ((continuous_const.mul hUθc).add (continuous_const.mul hUθrc))))
  have hBφ_cont2 : Continuous (fun p : ℝ × ℝ => Bφ p.1 p.2) :=
    continuous_const.mul ((hDφc.mul hVrc).add
      ((continuous_const.mul hUφc).mul (hsin.mul ((continuous_const.mul hUφc).add (continuous_const.mul hUφrc)))))
  have hQ'c2 : Continuous (fun p : ℝ × ℝ =>
      Real.sin p.1 * (2 * (2 * m + 1) * r * (sphVr u m r p.1 p.2) ^ 2 +
        2 * eigenvalue * r * (sphV u m r p.1 p.2) ^ 2)) :=
    hsin.mul ((continuous_const.mul (hVrc.pow 2)).add (continuous_const.mul (hVc.pow 2)))
  have hBφ_zero : ∀ θ, ∫ φ in (0 : ℝ)..(2 * Real.pi), Bφ θ φ = 0 := by
    intro θ
    have hdiff_φ : ∀ φ ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun t => Aφ θ t) (Bφ θ φ) φ :=
      fun φ _ => (((h_sph_pde θ φ).2.1).mul (hVr_φ θ φ)).const_mul 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff_φ
      ((hBφ_cont2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi))]
    have hper : Aφ θ (2 * Real.pi) = Aφ θ 0 := by
      have heR2 : eR θ (2 * Real.pi) = eR θ 0 := by funext i; fin_cases i <;> simp [eR]
      have hePhi2 : ePhi (2 * Real.pi) = ePhi 0 := by funext i; fin_cases i <;> simp [ePhi]
      have hsph2 : sph r θ (2 * Real.pi) = sph r θ 0 := by simp [sph, heR2]
      simp [Aφ, sphUφ, sphVr, sphUr, sphU, hsph2, heR2, hePhi2]
    linarith
  have hBθ_zero : ∀ φ, ∫ θ in (0 : ℝ)..Real.pi, Bθ θ φ = 0 := by
    intro φ
    have hdiff_θ : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt (fun t => Aθ t φ) (Bθ θ φ) θ :=
      fun θ _ => (((h_sph_pde θ φ).1).mul (hVr_θ θ φ)).const_mul 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff_θ
      ((hBθ_cont2.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 Real.pi)]
    simp [Aθ]
  have hBθ_double : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), Bθ θ φ) = 0 := by
    have hint_box : IntegrableOn (fun p : ℝ × ℝ => Bθ p.1 p.2)
        (Ioc 0 Real.pi ×ˢ Ioc 0 (2 * Real.pi)) (volume.prod volume) :=
      (hBθ_cont2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hint_prod : Integrable (fun p : ℝ × ℝ => Bθ p.1 p.2)
        ((volume.restrict (Ioc 0 Real.pi)).prod (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
      rwa [Measure.prod_restrict]
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    rw [← integral_prod _ hint_prod, integral_prod_symm _ hint_prod]
    simp_rw [← intervalIntegral.integral_of_le Real.pi_pos.le, hBθ_zero, integral_zero]
  have hinner_eq : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), sphF' eigenvalue u m r θ φ) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sin θ * (2 * (2 * m + 1) * r * (sphVr u m r θ φ) ^ 2 +
          2 * eigenvalue * r * (sphV u m r θ φ) ^ 2)) -
      (∫ φ in (0 : ℝ)..(2 * Real.pi), Bθ θ φ) := by
    intro θ _
    simp_rw [hpt θ]
    have hint_Q' : IntervalIntegrable (fun φ => Real.sin θ * (2 * (2 * m + 1) * r * (sphVr u m r θ φ) ^ 2 +
        2 * eigenvalue * r * (sphV u m r θ φ) ^ 2)) volume 0 (2 * Real.pi) :=
      (hQ'c2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
    have hint_Bθ : IntervalIntegrable (fun φ => Bθ θ φ) volume 0 (2 * Real.pi) :=
      (hBθ_cont2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
    have hint_Bφ : IntervalIntegrable (fun φ => Bφ θ φ) volume 0 (2 * Real.pi) :=
      (hBφ_cont2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_sub (hint_Q'.sub hint_Bθ) hint_Bφ, hBφ_zero θ, sub_zero,
      intervalIntegral.integral_sub hint_Q' hint_Bθ]
  have hEq_outer : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), sphF' eigenvalue u m r θ φ) =
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sin θ * (2 * (2 * m + 1) * r * (sphVr u m r θ φ) ^ 2 +
          2 * eigenvalue * r * (sphV u m r θ φ) ^ 2)) -
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), Bθ θ φ) := by
    have hcongr : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), sphF' eigenvalue u m r θ φ) =
        ∫ θ in (0 : ℝ)..Real.pi,
          ((∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.sin θ * (2 * (2 * m + 1) * r * (sphVr u m r θ φ) ^ 2 +
              2 * eigenvalue * r * (sphV u m r θ φ) ^ 2)) -
           (∫ φ in (0 : ℝ)..(2 * Real.pi), Bθ θ φ)) :=
      intervalIntegral.integral_congr fun θ hθ => hinner_eq θ hθ
    rw [hcongr, intervalIntegral.integral_sub]
    · exact (continuous_intervalIntegral_prod hQ'c2).intervalIntegrable 0 Real.pi
    · exact (continuous_intervalIntegral_prod hBθ_cont2).intervalIntegrable 0 Real.pi
  rw [hEq_outer, hBθ_double, sub_zero]
  rfl

lemma rellich_Q'_eq {R : ℝ} (hR : 1 ≤ R) {eigenvalue : ℝ} {u : Space → ℝ}
    (hu_smooth : ContDiffOn ℝ ∞ u {x | R ^ 2 < normSq x})
    (m : ℝ) {r : ℝ} (hr : R < r) :
    sphQ' eigenvalue u m r = 2 * (2 * m + 1) * r * sphJ1 u m r + 2 * eigenvalue * r * sphJ0 u m r := by
  have hOpen : IsOpen {x : Space | R ^ 2 < normSq x} := isOpen_lt continuous_const continuous_normSq
  have hR_pos : 0 < R := by linarith
  have hsph_c : Continuous (fun p : ℝ × ℝ => sph r p.1 p.2) := by
    refine continuous_pi fun i => ?_; fin_cases i <;> simp [sph, eR] <;> fun_prop
  have hc0 : Continuous (fun p : ℝ × ℝ => sphU u r p.1 p.2) :=
    hu_smooth.continuousOn.comp_continuous hsph_c (fun p => sph_mem_ext hR_pos hr p.1 p.2)
  have hc1 : ∀ i, Continuous (fun p : ℝ × ℝ => partialDeriv u i (sph r p.1 p.2)) := fun i =>
    (contDiffOn_partialDeriv hOpen (n := ∞) hu_smooth i).continuousOn.comp_continuous
      hsph_c (fun p => sph_mem_ext hR_pos hr p.1 p.2)
  have heRc : ∀ i, Continuous (fun p : ℝ × ℝ => eR p.1 p.2 i) := fun i => by fin_cases i <;> simp [eR] <;> fun_prop
  have hUrc : Continuous (fun p : ℝ × ℝ => sphUr u r p.1 p.2) := continuous_finsetSum _ fun i _ => (hc1 i).mul (heRc i)
  have hVc : Continuous (fun p : ℝ × ℝ => sphV u m r p.1 p.2) := continuous_const.mul hc0
  have hVrc : Continuous (fun p : ℝ × ℝ => sphVr u m r p.1 p.2) :=
    (continuous_const.mul hUrc).add (continuous_const.mul hc0)
  have hinner : ∀ θ,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sin θ * (2 * (2 * m + 1) * r * (sphVr u m r θ φ) ^ 2 +
          2 * eigenvalue * r * (sphV u m r θ φ) ^ 2)) =
      2 * (2 * m + 1) * r * (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * (sphVr u m r θ φ) ^ 2) +
      2 * eigenvalue * r * (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * (sphV u m r θ φ) ^ 2) := by
    intro θ
    have h1 : (fun φ => Real.sin θ * (2 * (2 * m + 1) * r * (sphVr u m r θ φ) ^ 2 +
          2 * eigenvalue * r * (sphV u m r θ φ) ^ 2)) =
        fun φ => (2 * (2 * m + 1) * r) * (Real.sin θ * (sphVr u m r θ φ) ^ 2) +
          (2 * eigenvalue * r) * (Real.sin θ * (sphV u m r θ φ) ^ 2) := by funext φ; ring
    rw [h1, intervalIntegral.integral_add]
    · simp_rw [intervalIntegral.integral_const_mul]
    · exact (continuous_const.mul (continuous_const.mul ((hVrc.comp (continuous_const.prodMk continuous_id)).pow 2))).intervalIntegrable 0 (2 * Real.pi)
    · exact (continuous_const.mul (continuous_const.mul ((hVc.comp (continuous_const.prodMk continuous_id)).pow 2))).intervalIntegrable 0 (2 * Real.pi)
  dsimp only [sphQ', sphJ0, sphJ1]
  simp_rw [hinner]
  have hcont_J1 : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * (sphVr u m r θ φ) ^ 2) :=
    continuous_intervalIntegral_prod ((Real.continuous_sin.comp continuous_fst).mul (hVrc.pow 2))
  have hcont_J0 : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * (sphV u m r θ φ) ^ 2) :=
    continuous_intervalIntegral_prod ((Real.continuous_sin.comp continuous_fst).mul (hVc.pow 2))
  rw [intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · exact (continuous_const.mul hcont_J1).intervalIntegrable 0 Real.pi
  · exact (continuous_const.mul hcont_J0).intervalIntegrable 0 Real.pi

lemma rellich_Q_le {R : ℝ} (hR : 1 ≤ R) {eigenvalue : ℝ} {u : Space → ℝ}
    (hu_smooth : ContDiffOn ℝ ∞ u {x | R ^ 2 < normSq x})
    (m : ℝ) {r : ℝ} (hr : R < r) :
    sphQ eigenvalue u m r ≤ r ^ 2 * sphJ1 u m r + (eigenvalue * r ^ 2 + m * (m + 1)) * sphJ0 u m r := by
  have hOpen : IsOpen {x : Space | R ^ 2 < normSq x} := isOpen_lt continuous_const continuous_normSq
  have hR_pos : 0 < R := by linarith
  have hsph_c : Continuous (fun p : ℝ × ℝ => sph r p.1 p.2) := by
    refine continuous_pi fun i => ?_; fin_cases i <;> simp [sph, eR] <;> fun_prop
  have hc0 : Continuous (fun p : ℝ × ℝ => sphU u r p.1 p.2) :=
    hu_smooth.continuousOn.comp_continuous hsph_c (fun p => sph_mem_ext hR_pos hr p.1 p.2)
  have hc1 : ∀ i, Continuous (fun p : ℝ × ℝ => partialDeriv u i (sph r p.1 p.2)) := fun i =>
    (contDiffOn_partialDeriv hOpen (n := ∞) hu_smooth i).continuousOn.comp_continuous
      hsph_c (fun p => sph_mem_ext hR_pos hr p.1 p.2)
  have heRc : ∀ i, Continuous (fun p : ℝ × ℝ => eR p.1 p.2 i) := fun i => by fin_cases i <;> simp [eR] <;> fun_prop
  have heThc : ∀ i, Continuous (fun p : ℝ × ℝ => eTheta p.1 p.2 i) := fun i => by fin_cases i <;> simp [eTheta] <;> fun_prop
  have hePhc : ∀ i, Continuous (fun p : ℝ × ℝ => ePhi p.2 i) := fun i => by fin_cases i <;> simp [ePhi] <;> fun_prop
  have hUrc : Continuous (fun p : ℝ × ℝ => sphUr u r p.1 p.2) := continuous_finsetSum _ fun i _ => (hc1 i).mul (heRc i)
  have hUθc : Continuous (fun p : ℝ × ℝ => sphUθ u r p.1 p.2) := continuous_finsetSum _ fun i _ => (hc1 i).mul (heThc i)
  have hUφc : Continuous (fun p : ℝ × ℝ => sphUφ u r p.1 p.2) := continuous_finsetSum _ fun i _ => (hc1 i).mul (hePhc i)
  have hVc : Continuous (fun p : ℝ × ℝ => sphV u m r p.1 p.2) := continuous_const.mul hc0
  have hVrc : Continuous (fun p : ℝ × ℝ => sphVr u m r p.1 p.2) :=
    (continuous_const.mul hUrc).add (continuous_const.mul hc0)
  have hsin : Continuous (fun p : ℝ × ℝ => Real.sin p.1) := Real.continuous_sin.comp continuous_fst
  have hLHS_c : Continuous (fun p : ℝ × ℝ =>
      Real.sin p.1 * (r ^ 2 * (sphVr u m r p.1 p.2) ^ 2 -
        r ^ (2 * m + 4) * ((sphUθ u r p.1 p.2) ^ 2 + (sphUφ u r p.1 p.2) ^ 2) +
        (eigenvalue * r ^ 2 + m * (m + 1)) * (sphV u m r p.1 p.2) ^ 2)) :=
    hsin.mul ((((continuous_const.mul (hVrc.pow 2)).sub
      (continuous_const.mul ((hUθc.pow 2).add (hUφc.pow 2)))).add
      (continuous_const.mul (hVc.pow 2))))
  have hRHS_c : Continuous (fun p : ℝ × ℝ =>
      Real.sin p.1 * (r ^ 2 * (sphVr u m r p.1 p.2) ^ 2 +
        (eigenvalue * r ^ 2 + m * (m + 1)) * (sphV u m r p.1 p.2) ^ 2)) :=
    hsin.mul ((continuous_const.mul (hVrc.pow 2)).add (continuous_const.mul (hVc.pow 2)))
  have hRHS_eq : r ^ 2 * sphJ1 u m r + (eigenvalue * r ^ 2 + m * (m + 1)) * sphJ0 u m r =
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sin θ * (r ^ 2 * (sphVr u m r θ φ) ^ 2 +
          (eigenvalue * r ^ 2 + m * (m + 1)) * (sphV u m r θ φ) ^ 2) := by
    have h1 : ∀ θ,
        r ^ 2 * (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * (sphVr u m r θ φ) ^ 2) +
        (eigenvalue * r ^ 2 + m * (m + 1)) * (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * (sphV u m r θ φ) ^ 2) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Real.sin θ * (r ^ 2 * (sphVr u m r θ φ) ^ 2 +
            (eigenvalue * r ^ 2 + m * (m + 1)) * (sphV u m r θ φ) ^ 2) := by
      intro θ
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add]
      · congr 1; funext φ; ring
      · exact (continuous_const.mul (continuous_const.mul ((hVrc.comp (continuous_const.prodMk continuous_id)).pow 2))).intervalIntegrable 0 (2 * Real.pi)
      · exact (continuous_const.mul (continuous_const.mul ((hVc.comp (continuous_const.prodMk continuous_id)).pow 2))).intervalIntegrable 0 (2 * Real.pi)
    have hcont_J1 : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * (sphVr u m r θ φ) ^ 2) :=
      continuous_intervalIntegral_prod (hsin.mul (hVrc.pow 2))
    have hcont_J0 : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * (sphV u m r θ φ) ^ 2) :=
      continuous_intervalIntegral_prod (hsin.mul (hVc.pow 2))
    dsimp only [sphJ0, sphJ1]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add]
    · exact intervalIntegral.integral_congr fun θ _ => h1 θ
    · exact (continuous_const.mul hcont_J1).intervalIntegrable 0 Real.pi
    · exact (continuous_const.mul hcont_J0).intervalIntegrable 0 Real.pi
  rw [hRHS_eq]
  refine intervalIntegral.integral_mono_on Real.pi_pos.le
    ((continuous_intervalIntegral_prod hLHS_c).intervalIntegrable 0 Real.pi)
    ((continuous_intervalIntegral_prod hRHS_c).intervalIntegrable 0 Real.pi)
    fun θ hθ => ?_
  refine intervalIntegral.integral_mono_on (by positivity)
    ((hLHS_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi))
    ((hRHS_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)) fun φ _ => ?_
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  have hpow : 0 ≤ r ^ (2 * m + 4) := Real.rpow_nonneg (by linarith) _
  refine mul_le_mul_of_nonneg_left ?_ hsin_nn
  have hnonneg : 0 ≤ r ^ (2 * m + 4) * ((sphUθ u r θ φ) ^ 2 + (sphUφ u r θ φ) ^ 2) := by positivity
  linarith

lemma continuousOn_sphJ {R : ℝ} (hR : 1 ≤ R) {u : Space → ℝ}
    (hu_smooth : ContDiffOn ℝ ∞ u {x | R ^ 2 < normSq x}) (k : ℝ) :
    ContinuousOn (sphJ0 u k) (Ioi R) ∧ ContinuousOn (sphJ1 u k) (Ioi R) := by
  have hOpen : IsOpen {x : Space | R ^ 2 < normSq x} := isOpen_lt continuous_const continuous_normSq
  have hR_pos : 0 < R := by linarith
  have hbuild : ∀ r, R < r →
      ∃ δ > 0, Icc (r - δ) (r + δ) ⊆ Ioi R ∧
        ContinuousOn (fun p : ℝ × ℝ × ℝ => Real.sin p.2.1 * (sphV u k p.1 p.2.1 p.2.2) ^ 2)
          (Icc (r - δ) (r + δ) ×ˢ (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi))) ∧
        ContinuousOn (fun p : ℝ × ℝ × ℝ => Real.sin p.2.1 * (sphVr u k p.1 p.2.1 p.2.2) ^ 2)
          (Icc (r - δ) (r + δ) ×ˢ (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi))) := by
    intro r hr
    have hsub : Icc (r - (r - R) / 2) (r + (r - R) / 2) ⊆ Ioi R :=
      fun s hs => mem_Ioi.mpr (by linarith [hs.1])
    refine ⟨(r - R) / 2, by linarith, hsub, ?_, ?_⟩
    · have h0 : ContinuousOn (fun p : ℝ × ℝ × ℝ => sphU u p.1 p.2.1 p.2.2)
          (Icc (r - (r - R) / 2) (r + (r - R) / 2) ×ˢ (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi))) :=
        hu_smooth.continuousOn.comp continuous_sph_tuple.continuousOn
          fun p hp => sph_mem_ext hR_pos (hsub hp.1) p.2.1 p.2.2
      have hrp : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.1 ^ (k + 1))
          (Icc (r - (r - R) / 2) (r + (r - R) / 2) ×ˢ (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi))) :=
        continuousOn_fst.rpow_const fun p hp => Or.inl (by linarith [mem_Ioi.mp (hsub hp.1)])
      exact (Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).continuousOn.mul
        ((hrp.mul h0).pow 2)
    · have h0 : ContinuousOn (fun p : ℝ × ℝ × ℝ => sphU u p.1 p.2.1 p.2.2)
          (Icc (r - (r - R) / 2) (r + (r - R) / 2) ×ˢ (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi))) :=
        hu_smooth.continuousOn.comp continuous_sph_tuple.continuousOn
          fun p hp => sph_mem_ext hR_pos (hsub hp.1) p.2.1 p.2.2
      have h1 : ∀ i, ContinuousOn (fun p : ℝ × ℝ × ℝ => partialDeriv u i (sph p.1 p.2.1 p.2.2))
          (Icc (r - (r - R) / 2) (r + (r - R) / 2) ×ˢ (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi))) := fun i =>
        (contDiffOn_partialDeriv hOpen (n := ∞) hu_smooth i).continuousOn.comp
          continuous_sph_tuple.continuousOn fun p hp => sph_mem_ext hR_pos (hsub hp.1) p.2.1 p.2.2
      have heRc : ∀ i, Continuous (fun p : ℝ × ℝ × ℝ => eR p.2.1 p.2.2 i) := fun i => by
        fin_cases i <;> simp [eR] <;> fun_prop
      have hUrc : ContinuousOn (fun p : ℝ × ℝ × ℝ => sphUr u p.1 p.2.1 p.2.2) _ :=
        continuousOn_finsetSum _ fun i _ => (h1 i).mul (heRc i).continuousOn
      have hrp : ∀ c : ℝ, ContinuousOn (fun p : ℝ × ℝ × ℝ => p.1 ^ c)
          (Icc (r - (r - R) / 2) (r + (r - R) / 2) ×ˢ (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi))) := fun c =>
        continuousOn_fst.rpow_const fun p hp => Or.inl (by linarith [mem_Ioi.mp (hsub hp.1)])
      have hVrc : ContinuousOn (fun p : ℝ × ℝ × ℝ => sphVr u k p.1 p.2.1 p.2.2) _ :=
        ((hrp (k + 1)).mul hUrc).add ((continuousOn_const.mul (hrp k)).mul h0)
      exact (Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).continuousOn.mul (hVrc.pow 2)
  exact ⟨continuousOn_double_intervalIntegral_Ioi fun r hr => by
      rcases hbuild r hr with ⟨δ, hδ, hsub, hc0, _⟩; exact ⟨δ, hδ, hsub, hc0⟩,
    continuousOn_double_intervalIntegral_Ioi fun r hr => by
      rcases hbuild r hr with ⟨δ, hδ, hsub, _, hc1⟩; exact ⟨δ, hδ, hsub, hc1⟩⟩

lemma rellich_base {R : ℝ} (hR : 1 ≤ R) {u : Space → ℝ}
    (hu_smooth : ContDiffOn ℝ ∞ u {x | R ^ 2 < normSq x})
    (hu_Lp : MemLp u 2 (volume.restrict {x | R ^ 2 < normSq x}))
    (hdu_Lp : ∀ i : Fin 3, MemLp (partialDeriv u i) 2 (volume.restrict {x | R ^ 2 < normSq x})) :
    IntegrableOn (sphJ0 u 0) (Ioi R) volume ∧ IntegrableOn (sphJ1 u 0) (Ioi R) volume := by
  have hOpen : IsOpen {x : Space | R ^ 2 < normSq x} := isOpen_lt continuous_const continuous_normSq
  have hR_pos : 0 < R := by linarith
  have hu2_int : IntegrableOn (fun x => (u x) ^ 2) {x | R ^ 2 < normSq x} volume :=
    hu_Lp.integrable_sq
  have hdu2_int : ∀ i : Fin 3, IntegrableOn (fun x => (partialDeriv u i x) ^ 2)
      {x | R ^ 2 < normSq x} volume := fun i => (hdu_Lp i).integrable_sq
  have hJ0_0 : IntegrableOn (sphJ0 u 0) (Ioi R) volume := by
    have h := integrableOn_sph_of_integrableOn_ext hR_pos hu2_int
    refine h.congr_fun (fun r hr => ?_) measurableSet_Ioi
    dsimp only [sphJ0, sphV, sphU]
    refine intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_congr fun φ _ => ?_
    simp [Real.rpow_one]; ring
  have hUr2_int : IntegrableOn (fun r => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      r ^ 2 * Real.sin θ * (sphUr u r θ φ) ^ 2) (Ioi R) volume := by
    have hdom : IntegrableOn (fun x => 3 * ∑ i : Fin 3, (partialDeriv u i x) ^ 2)
        {x | R ^ 2 < normSq x} volume :=
      (integrable_finsetSum _ fun i _ => hdu2_int i).const_mul 3
    have hdom_sph := integrableOn_sph_of_integrableOn_ext hR_pos hdom
    refine hdom_sph.mono' ?_ ?_
    · have hcont : ContinuousOn (fun r => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          r ^ 2 * Real.sin θ * (sphUr u r θ φ) ^ 2) (Ioi R) := by
        refine continuousOn_double_intervalIntegral_Ioi fun r hr => ?_
        have hsub : Icc (r - (r - R) / 2) (r + (r - R) / 2) ⊆ Ioi R :=
          fun s hs => mem_Ioi.mpr (by linarith [hs.1])
        refine ⟨(r - R) / 2, by linarith, hsub, ?_⟩
        have h1 : ∀ i, ContinuousOn (fun p : ℝ × ℝ × ℝ => partialDeriv u i (sph p.1 p.2.1 p.2.2))
            (Icc (r - (r - R) / 2) (r + (r - R) / 2) ×ˢ (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi))) := fun i =>
          (contDiffOn_partialDeriv hOpen (n := ∞) hu_smooth i).continuousOn.comp
            continuous_sph_tuple.continuousOn fun p hp => sph_mem_ext hR_pos (hsub hp.1) p.2.1 p.2.2
        have heRc : ∀ i, Continuous (fun p : ℝ × ℝ × ℝ => eR p.2.1 p.2.2 i) := fun i => by
          fin_cases i <;> simp [eR] <;> fun_prop
        have hUrc : ContinuousOn (fun p : ℝ × ℝ × ℝ => sphUr u p.1 p.2.1 p.2.2) _ :=
          continuousOn_finsetSum _ fun i _ => (h1 i).mul (heRc i).continuousOn
        exact ((continuousOn_fst.pow 2).mul
          (Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).continuousOn).mul (hUrc.pow 2)
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg Real.pi_pos.le fun θ hθ =>
        intervalIntegral.integral_nonneg (by positivity) fun φ _ =>
          mul_nonneg (mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_mem_Icc hθ)) (sq_nonneg _))]
      have hsph_c : Continuous (fun p : ℝ × ℝ => sph r p.1 p.2) := by
        refine continuous_pi fun i => ?_; fin_cases i <;> simp [sph, eR] <;> fun_prop
      have hc1 : ∀ i, Continuous (fun p : ℝ × ℝ => partialDeriv u i (sph r p.1 p.2)) := fun i =>
        (contDiffOn_partialDeriv hOpen (n := ∞) hu_smooth i).continuousOn.comp_continuous
          hsph_c (fun p => sph_mem_ext hR_pos hr p.1 p.2)
      have heRc : ∀ i, Continuous (fun p : ℝ × ℝ => eR p.1 p.2 i) := fun i => by fin_cases i <;> simp [eR] <;> fun_prop
      have hUrc : Continuous (fun p : ℝ × ℝ => sphUr u r p.1 p.2) := continuous_finsetSum _ fun i _ => (hc1 i).mul (heRc i)
      have hsin : Continuous (fun p : ℝ × ℝ => Real.sin p.1) := Real.continuous_sin.comp continuous_fst
      have hLc : Continuous (fun p : ℝ × ℝ => r ^ 2 * Real.sin p.1 * (sphUr u r p.1 p.2) ^ 2) :=
        (continuous_const.mul hsin).mul (hUrc.pow 2)
      have hRc : Continuous (fun p : ℝ × ℝ =>
          r ^ 2 * Real.sin p.1 * (3 * ∑ i : Fin 3, (partialDeriv u i (sph r p.1 p.2)) ^ 2)) :=
        (continuous_const.mul hsin).mul
          (continuous_const.mul (continuous_finsetSum _ fun i _ => (hc1 i).pow 2))
      refine intervalIntegral.integral_mono_on Real.pi_pos.le
        ((continuous_intervalIntegral_prod hLc).intervalIntegrable 0 Real.pi)
        ((continuous_intervalIntegral_prod hRc).intervalIntegrable 0 Real.pi)
        fun θ hθ => intervalIntegral.integral_mono_on (by positivity)
          ((hLc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi))
          ((hRc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)) fun φ _ => ?_
      have hcs : (sphUr u r θ φ) ^ 2 ≤ 3 * ∑ i : Fin 3, (partialDeriv u i (sph r θ φ)) ^ 2 := by
        dsimp only [sphUr]
        have h1 := normSq_eR θ φ
        simp only [Fin.sum_univ_three, normSq] at h1 ⊢
        nlinarith [sq_nonneg (partialDeriv u 0 (sph r θ φ) * eR θ φ 1 - partialDeriv u 1 (sph r θ φ) * eR θ φ 0),
          sq_nonneg (partialDeriv u 0 (sph r θ φ) * eR θ φ 2 - partialDeriv u 2 (sph r θ φ) * eR θ φ 0),
          sq_nonneg (partialDeriv u 1 (sph r θ φ) * eR θ φ 2 - partialDeriv u 2 (sph r θ φ) * eR θ φ 1),
          sq_nonneg (partialDeriv u 0 (sph r θ φ)), sq_nonneg (partialDeriv u 1 (sph r θ φ)),
          sq_nonneg (partialDeriv u 2 (sph r θ φ))]
      exact mul_le_mul_of_nonneg_left hcs (mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_mem_Icc hθ))
  refine ⟨hJ0_0, (hUr2_int.add hJ0_0).const_mul 2 |>.mono'
    ((continuousOn_sphJ hR hu_smooth 0).2.aestronglyMeasurable measurableSet_Ioi) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (sphJ1_nonneg u 0 r)]
  have hsph_c : Continuous (fun p : ℝ × ℝ => sph r p.1 p.2) := by
    refine continuous_pi fun i => ?_; fin_cases i <;> simp [sph, eR] <;> fun_prop
  have hc0 : Continuous (fun p : ℝ × ℝ => sphU u r p.1 p.2) :=
    hu_smooth.continuousOn.comp_continuous hsph_c (fun p => sph_mem_ext hR_pos hr p.1 p.2)
  have hc1 : ∀ i, Continuous (fun p : ℝ × ℝ => partialDeriv u i (sph r p.1 p.2)) := fun i =>
    (contDiffOn_partialDeriv hOpen (n := ∞) hu_smooth i).continuousOn.comp_continuous
      hsph_c (fun p => sph_mem_ext hR_pos hr p.1 p.2)
  have heRc : ∀ i, Continuous (fun p : ℝ × ℝ => eR p.1 p.2 i) := fun i => by fin_cases i <;> simp [eR] <;> fun_prop
  have hUrc : Continuous (fun p : ℝ × ℝ => sphUr u r p.1 p.2) := continuous_finsetSum _ fun i _ => (hc1 i).mul (heRc i)
  have hVrc : Continuous (fun p : ℝ × ℝ => sphVr u 0 r p.1 p.2) :=
    (continuous_const.mul hUrc).add (continuous_const.mul hc0)
  have hVc : Continuous (fun p : ℝ × ℝ => sphV u 0 r p.1 p.2) := continuous_const.mul hc0
  have hsin : Continuous (fun p : ℝ × ℝ => Real.sin p.1) := Real.continuous_sin.comp continuous_fst
  have hUr2c : Continuous (fun p : ℝ × ℝ => r ^ 2 * Real.sin p.1 * (sphUr u r p.1 p.2) ^ 2) :=
    (continuous_const.mul hsin).mul (hUrc.pow 2)
  have hV2c : Continuous (fun p : ℝ × ℝ => Real.sin p.1 * (sphV u 0 r p.1 p.2) ^ 2) :=
    hsin.mul (hVc.pow 2)
  have hVr2c : Continuous (fun p : ℝ × ℝ => Real.sin p.1 * (sphVr u 0 r p.1 p.2) ^ 2) :=
    hsin.mul (hVrc.pow 2)
  have hRHS_rew : 2 * ((∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        r ^ 2 * Real.sin θ * (sphUr u r θ φ) ^ 2) + sphJ0 u 0 r) =
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        2 * (r ^ 2 * Real.sin θ * (sphUr u r θ φ) ^ 2 + Real.sin θ * (sphV u 0 r θ φ) ^ 2) := by
    dsimp only [sphJ0]
    rw [← intervalIntegral.integral_add
      ((continuous_intervalIntegral_prod hUr2c).intervalIntegrable 0 Real.pi)
      ((continuous_intervalIntegral_prod hV2c).intervalIntegrable 0 Real.pi),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← intervalIntegral.integral_add, ← intervalIntegral.integral_const_mul]
    · exact (hUr2c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
    · exact (hV2c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
  simp only [Pi.add_apply]
  rw [hRHS_rew]
  refine intervalIntegral.integral_mono_on Real.pi_pos.le
    ((continuous_intervalIntegral_prod hVr2c).intervalIntegrable 0 Real.pi)
    ((continuous_intervalIntegral_prod (continuous_const.mul (hUr2c.add hV2c))).intervalIntegrable 0 Real.pi)
    fun θ hθ => intervalIntegral.integral_mono_on (by positivity)
      ((hVr2c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi))
      (((continuous_const.mul (hUr2c.add hV2c)).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi))
      fun φ _ => ?_
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  have hr1 : 1 ≤ r := by linarith [mem_Ioi.mp hr]
  dsimp only [sphVr, sphV]
  simp only [zero_add, Real.rpow_one, Real.rpow_zero, mul_one, one_mul]
  have h1 : (r * sphUr u r θ φ + sphU u r θ φ) ^ 2 ≤
      2 * (r ^ 2 * (sphUr u r θ φ) ^ 2 + (r * sphU u r θ φ) ^ 2) := by
    have hr2 : 1 ≤ r ^ 2 := by nlinarith
    have hU2 : (sphU u r θ φ) ^ 2 ≤ (r * sphU u r θ φ) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (sphU u r θ φ)]
    nlinarith [sq_nonneg (r * sphUr u r θ φ - sphU u r θ φ)]
  have h2 := mul_le_mul_of_nonneg_left h1 hsin_nn
  linarith

set_option maxHeartbeats 800000 in
lemma rellich_step {R : ℝ} (hR : 1 ≤ R) {eigenvalue : ℝ} (hlam : 0 < eigenvalue)
    {u : Space → ℝ}
    (hu_smooth : ContDiffOn ℝ ∞ u {x | R ^ 2 < normSq x})
    (hpde : ∀ x, R ^ 2 < normSq x →
      (∑ i : Fin 3, partialDeriv (partialDeriv u i) i x) + eigenvalue * u x = 0)
    (m : ℝ) (hm : 0 ≤ m)
    (hJ0_int : IntegrableOn (sphJ0 u m) (Ioi R) volume)
    (hJ1_int : IntegrableOn (sphJ1 u m) (Ioi R) volume) :
    (∀ r, R < r → sphQ eigenvalue u m r ≤ 0) ∧
    IntegrableOn (sphJ0 u (m + 1 / 2)) (Ioi R) volume ∧
    IntegrableOn (sphJ1 u (m + 1 / 2)) (Ioi R) volume := by
  have hOpen : IsOpen {x : Space | R ^ 2 < normSq x} := isOpen_lt continuous_const continuous_normSq
  have hR_pos : 0 < R := by linarith
  have hQ_deriv : ∀ {r : ℝ}, R < r → HasDerivAt (sphQ eigenvalue u m) (sphQ' eigenvalue u m r) r :=
    fun hr => rellich_Q_deriv hR hu_smooth hpde m hr
  have hQ'_eq : ∀ {r : ℝ}, R < r →
      sphQ' eigenvalue u m r = 2 * (2 * m + 1) * r * sphJ1 u m r + 2 * eigenvalue * r * sphJ0 u m r :=
    fun hr => rellich_Q'_eq hR hu_smooth m hr
  have hQ_le : ∀ {r : ℝ}, R < r →
      sphQ eigenvalue u m r ≤ r ^ 2 * sphJ1 u m r + (eigenvalue * r ^ 2 + m * (m + 1)) * sphJ0 u m r :=
    fun hr => rellich_Q_le hR hu_smooth m hr
  have hQ_nonpos : ∀ r, R < r → sphQ eigenvalue u m r ≤ 0 := by
    intro r₀ hr₀
    by_contra hpos
    push Not at hpos
    have hQ_mono : MonotoneOn (sphQ eigenvalue u m) (Ioi R) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
      · exact fun r hr => (hQ_deriv hr).continuousAt.continuousWithinAt
      · exact fun r hr => (hQ_deriv (by rw [interior_Ioi] at hr; exact hr)).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [interior_Ioi] at hr
        rw [(hQ_deriv hr).deriv, hQ'_eq hr]
        have hr_pos : 0 < r := by linarith [mem_Ioi.mp hr]
        exact add_nonneg (mul_nonneg (by nlinarith) (sphJ1_nonneg u m r))
          (mul_nonneg (by positivity) (sphJ0_nonneg u m r))
    set r₁ := max r₀ (Real.sqrt (2 * m * (m + 1) / eigenvalue) + 1) with hr₁_def
    have hr₁_gt_R : R < r₁ := lt_of_lt_of_le hr₀ (le_max_left _ _)
    have hr₁_pos : 0 < r₁ := by linarith
    have hQr₁_pos : 0 < sphQ eigenvalue u m r₁ :=
      lt_of_lt_of_le hpos (hQ_mono hr₀ hr₁_gt_R (le_max_left _ _))
    have hgrow : ∀ r, r₁ ≤ r → sphQ eigenvalue u m r₁ * (r / r₁) ^ ((4 : ℝ) / 3) ≤ sphQ eigenvalue u m r := by
      intro r hr
      let G : ℝ → ℝ := fun s => s ^ (-(4 : ℝ) / 3) * sphQ eigenvalue u m s
      have hG_mono : MonotoneOn G (Ici r₁) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici r₁)
        · intro s hs
          have hs_pos : 0 < s := by linarith [mem_Ici.mp hs]
          exact ((Real.continuousAt_rpow_const s _ (Or.inl hs_pos.ne')).mul
            (hQ_deriv (lt_of_lt_of_le hr₁_gt_R hs)).continuousAt).continuousWithinAt
        · intro s hs
          rw [interior_Ici] at hs
          have hs_pos : 0 < s := by linarith [mem_Ioi.mp hs]
          exact ((Real.hasDerivAt_rpow_const (p := -(4 : ℝ) / 3) (Or.inl hs_pos.ne')).differentiableAt.mul
            (hQ_deriv (lt_trans hr₁_gt_R hs)).differentiableAt).differentiableWithinAt
        · intro s hs
          rw [interior_Ici] at hs
          have hs_gt_R : R < s := lt_trans hr₁_gt_R hs
          have hs_pos : 0 < s := by linarith [mem_Ioi.mp hs]
          have hd : HasDerivAt G
              ((-(4 : ℝ) / 3) * s ^ (-(4 : ℝ) / 3 - 1) * sphQ eigenvalue u m s +
                s ^ (-(4 : ℝ) / 3) * sphQ' eigenvalue u m s) s :=
            (Real.hasDerivAt_rpow_const (p := -(4 : ℝ) / 3) (Or.inl hs_pos.ne')).mul (hQ_deriv hs_gt_R)
          rw [hd.deriv]
          have hpow : s ^ (-(4 : ℝ) / 3) = s * s ^ (-(4 : ℝ) / 3 - 1) := by
            conv_lhs => rw [show -(4 : ℝ) / 3 = 1 + (-(4 : ℝ) / 3 - 1) by ring]
            rw [Real.rpow_add hs_pos, Real.rpow_one]
          rw [hpow]
          have hfac : (-(4 : ℝ) / 3) * s ^ (-(4 : ℝ) / 3 - 1) * sphQ eigenvalue u m s +
              s * s ^ (-(4 : ℝ) / 3 - 1) * sphQ' eigenvalue u m s =
              s ^ (-(4 : ℝ) / 3 - 1) * (s * sphQ' eigenvalue u m s - (4 / 3) * sphQ eigenvalue u m s) := by ring
          rw [hfac]
          refine mul_nonneg (Real.rpow_nonneg hs_pos.le _) ?_
          have hm_le : m * (m + 1) ≤ (1 / 2) * eigenvalue * s ^ 2 := by
            have h1 : Real.sqrt (2 * m * (m + 1) / eigenvalue) < s :=
              lt_of_le_of_lt (by linarith [le_max_right r₀ (Real.sqrt (2 * m * (m + 1) / eigenvalue) + 1), hr₁_def]) hs
            have h2 : 2 * m * (m + 1) / eigenvalue ≤ s ^ 2 := by
              have := Real.sq_sqrt (show 0 ≤ 2 * m * (m + 1) / eigenvalue by positivity)
              nlinarith [Real.sqrt_nonneg (2 * m * (m + 1) / eigenvalue)]
            have h3 := (div_le_iff₀ hlam).mp h2
            linarith
          have hQle := hQ_le hs_gt_R
          rw [hQ'_eq hs_gt_R]
          have hJ0_nn := sphJ0_nonneg u m s
          have hJ1_nn := sphJ1_nonneg u m s
          have h1 : m * (m + 1) * sphJ0 u m s ≤ (1 / 2) * eigenvalue * s ^ 2 * sphJ0 u m s :=
            mul_le_mul_of_nonneg_right hm_le hJ0_nn
          have h2 : 0 ≤ m * (s ^ 2 * sphJ1 u m s) := mul_nonneg hm (mul_nonneg (sq_nonneg s) hJ1_nn)
          have h3 : 0 ≤ s ^ 2 * sphJ1 u m s := mul_nonneg (sq_nonneg s) hJ1_nn
          linarith
      have h1 := hG_mono (mem_Ici.mpr le_rfl) hr hr
      dsimp only [G] at h1
      have hr_pos : 0 < r := by linarith
      have hdiv : (r / r₁) ^ ((4 : ℝ) / 3) = r ^ ((4 : ℝ) / 3) * r₁ ^ (-(4 : ℝ) / 3) := by
        rw [Real.div_rpow hr_pos.le hr₁_pos.le, div_eq_mul_inv, ← Real.rpow_neg hr₁_pos.le]
        ring_nf
      rw [hdiv]
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr_pos.le ((4 : ℝ) / 3))
      have hcancel : r ^ ((4 : ℝ) / 3) * (r ^ (-(4 : ℝ) / 3) * sphQ eigenvalue u m r) = sphQ eigenvalue u m r := by
        rw [← mul_assoc, ← Real.rpow_add hr_pos]
        simp [show (4 : ℝ) / 3 + -(4 : ℝ) / 3 = 0 by ring]
      rw [hcancel] at hmul
      linarith
    have hint_comb : IntegrableOn (fun r => sphJ1 u m r + 2 * eigenvalue * sphJ0 u m r) (Ioi r₁) volume :=
      (hJ1_int.mono_set (Ioi_subset_Ioi hr₁_gt_R.le)).add
        ((hJ0_int.mono_set (Ioi_subset_Ioi hr₁_gt_R.le)).const_mul (2 * eigenvalue))
    have hnot_int : ¬ IntegrableOn (fun r : ℝ => (sphQ eigenvalue u m r₁ / r₁ ^ ((4 : ℝ) / 3)) * r ^ (-(2 : ℝ) / 3))
        (Ioi r₁) volume := by
      intro hint_pow
      have hconst_pos : 0 < sphQ eigenvalue u m r₁ / r₁ ^ ((4 : ℝ) / 3) :=
        div_pos hQr₁_pos (Real.rpow_pos_of_pos hr₁_pos _)
      have hpow_int : IntegrableOn (fun r : ℝ => r ^ (-(2 : ℝ) / 3)) (Ioi r₁) volume := by
        have h_int : IntegrableOn (fun r : ℝ => (sphQ eigenvalue u m r₁ / r₁ ^ ((4 : ℝ) / 3))⁻¹ *
            ((sphQ eigenvalue u m r₁ / r₁ ^ ((4 : ℝ) / 3)) * r ^ (-(2 : ℝ) / 3))) (Ioi r₁) volume :=
          hint_pow.const_mul (sphQ eigenvalue u m r₁ / r₁ ^ ((4 : ℝ) / 3))⁻¹
        refine h_int.congr_fun (fun r _ => ?_) measurableSet_Ioi
        dsimp only
        rw [← mul_assoc, inv_mul_cancel₀ hconst_pos.ne', one_mul]
      have := integrableOn_Ioi_rpow_iff hr₁_pos |>.mp hpow_int
      norm_num at this
    apply hnot_int
    refine hint_comb.mono' ?_ ?_
    · exact (continuousOn_const.mul (continuousOn_id.rpow_const fun r hr =>
        Or.inl (by dsimp; linarith [mem_Ioi.mp hr]))).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : 0 < r := by linarith [mem_Ioi.mp hr]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (div_nonneg hQr₁_pos.le (Real.rpow_nonneg hr₁_pos.le _)) (Real.rpow_nonneg hr_pos.le _))]
      have h1 := hgrow r (le_of_lt hr)
      have h2 := hQ_le (lt_trans hr₁_gt_R hr)
      have hm_le : m * (m + 1) ≤ eigenvalue * r ^ 2 := by
        have h3 : Real.sqrt (2 * m * (m + 1) / eigenvalue) < r :=
          lt_of_le_of_lt (by linarith [le_max_right r₀ (Real.sqrt (2 * m * (m + 1) / eigenvalue) + 1), hr₁_def]) hr
        have h4 : 2 * m * (m + 1) / eigenvalue ≤ r ^ 2 := by
          have := Real.sq_sqrt (show 0 ≤ 2 * m * (m + 1) / eigenvalue by positivity)
          nlinarith [Real.sqrt_nonneg (2 * m * (m + 1) / eigenvalue)]
        have h5 := (div_le_iff₀ hlam).mp h4
        have h6 : 0 ≤ m * (m + 1) := by positivity
        linarith
      have h3 : sphQ eigenvalue u m r ≤ r ^ 2 * (sphJ1 u m r + 2 * eigenvalue * sphJ0 u m r) := by
        have := mul_le_mul_of_nonneg_right hm_le (sphJ0_nonneg u m r)
        linarith
      have hdiv_pow : (sphQ eigenvalue u m r₁ / r₁ ^ ((4 : ℝ) / 3)) * r ^ (-(2 : ℝ) / 3) =
          (sphQ eigenvalue u m r₁ * (r / r₁) ^ ((4 : ℝ) / 3)) / r ^ 2 := by
        rw [Real.div_rpow hr_pos.le hr₁_pos.le]
        have hpow_r : r ^ (-(2 : ℝ) / 3) = r ^ ((4 : ℝ) / 3) / r ^ 2 := by
          rw [← Real.rpow_two r, ← Real.rpow_sub hr_pos]; congr 1; ring
        rw [hpow_r]; ring
      rw [hdiv_pow, div_le_iff₀ (sq_pos_of_pos hr_pos)]
      linarith
  have hR1_gt : R < R + 1 := by linarith
  have hQ'_int : IntegrableOn (sphQ' eigenvalue u m) (Ioi (R + 1)) volume := by
    have hcont_J := continuousOn_sphJ hR hu_smooth m
    have hQ'_cont : ContinuousOn (sphQ' eigenvalue u m) (Ioi R) :=
      (((continuousOn_const.mul continuousOn_id).mul hcont_J.2).add
        ((continuousOn_const.mul continuousOn_id).mul hcont_J.1)).congr fun r hr => hQ'_eq hr
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (-sphQ eigenvalue u m (R + 1)) (R + 1)
      (fun T => (hQ'_cont.mono (fun s hs => mem_Ioi.mpr (by linarith [hs.1]))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
      Filter.tendsto_id ?_
    filter_upwards [Filter.eventually_ge_atTop (R + 1)] with T hT
    have hnorm : ∫ r in (R + 1)..T, ‖sphQ' eigenvalue u m r‖ = ∫ r in (R + 1)..T, sphQ' eigenvalue u m r := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      have hr1 : R + 1 ≤ r := (uIcc_of_le hT ▸ hr).1
      rw [Real.norm_eq_abs, abs_of_nonneg]
      rw [hQ'_eq (by linarith)]
      have hr_pos : 0 < r := by linarith
      exact add_nonneg (mul_nonneg (by nlinarith) (sphJ1_nonneg u m r))
        (mul_nonneg (by positivity) (sphJ0_nonneg u m r))
    dsimp only [id]
    rw [hnorm, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hQ_deriv (by linarith [(uIcc_of_le hT ▸ hr).1]))
      ((hQ'_cont.mono (fun r hr => mem_Ioi.mpr (by linarith [(uIcc_of_le hT ▸ hr).1]))).intervalIntegrable)]
    linarith [hQ_nonpos T (by linarith)]
  have hrJ0_tail : IntegrableOn (fun r => r * sphJ0 u m r) (Ioi (R + 1)) volume := by
    refine (hQ'_int.const_mul (2 * eigenvalue)⁻¹).mono' ?_ ?_
    · exact (continuousOn_id.aestronglyMeasurable measurableSet_Ioi).mul
        (hJ0_int.mono_set (Ioi_subset_Ioi (by linarith))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : 0 < r := by linarith [mem_Ioi.mp hr]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr_pos.le (sphJ0_nonneg u m r))]
      rw [hQ'_eq (lt_trans hR1_gt hr)]
      have h1 : 0 ≤ 2 * (2 * m + 1) * r * sphJ1 u m r := mul_nonneg (by nlinarith) (sphJ1_nonneg u m r)
      have h2 : 2 * eigenvalue * (r * sphJ0 u m r) ≤
          2 * (2 * m + 1) * r * sphJ1 u m r + 2 * eigenvalue * r * sphJ0 u m r := by linarith
      have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * eigenvalue))
      rwa [inv_mul_cancel_left₀ (by positivity)] at this
  have hrJ1_tail : IntegrableOn (fun r => r * sphJ1 u m r) (Ioi (R + 1)) volume := by
    refine (hQ'_int.const_mul (2 * (2 * m + 1))⁻¹).mono' ?_ ?_
    · exact (continuousOn_id.aestronglyMeasurable measurableSet_Ioi).mul
        (hJ1_int.mono_set (Ioi_subset_Ioi (by linarith))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : 0 < r := by linarith [mem_Ioi.mp hr]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr_pos.le (sphJ1_nonneg u m r))]
      rw [hQ'_eq (lt_trans hR1_gt hr)]
      have h1 : 0 ≤ 2 * eigenvalue * r * sphJ0 u m r := mul_nonneg (by positivity) (sphJ0_nonneg u m r)
      have h2 : 2 * (2 * m + 1) * (r * sphJ1 u m r) ≤
          2 * (2 * m + 1) * r * sphJ1 u m r + 2 * eigenvalue * r * sphJ0 u m r := by linarith
      have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (by nlinarith : (0 : ℝ) ≤ 2 * (2 * m + 1)))
      rwa [inv_mul_cancel_left₀ (by nlinarith)] at this
  have hrJ0_all : IntegrableOn (fun r => r * sphJ0 u m r) (Ioi R) volume := by
    rw [show Ioi R = Ioc R (R + 1) ∪ Ioi (R + 1) from (Ioc_union_Ioi_eq_Ioi hR1_gt.le).symm]
    refine IntegrableOn.union ?_ hrJ0_tail
    refine (hJ0_int.mono_set Ioc_subset_Ioi_self |>.const_mul (R + 1)).mono' ?_ ?_
    · exact (continuousOn_id.aestronglyMeasurable measurableSet_Ioc).mul
        (hJ0_int.mono_set Ioc_subset_Ioi_self).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr_pos : 0 < r := by linarith [hr.1]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr_pos.le (sphJ0_nonneg u m r))]
      exact mul_le_mul_of_nonneg_right hr.2 (sphJ0_nonneg u m r)
  have hrJ1_all : IntegrableOn (fun r => r * sphJ1 u m r) (Ioi R) volume := by
    rw [show Ioi R = Ioc R (R + 1) ∪ Ioi (R + 1) from (Ioc_union_Ioi_eq_Ioi hR1_gt.le).symm]
    refine IntegrableOn.union ?_ hrJ1_tail
    refine (hJ1_int.mono_set Ioc_subset_Ioi_self |>.const_mul (R + 1)).mono' ?_ ?_
    · exact (continuousOn_id.aestronglyMeasurable measurableSet_Ioc).mul
        (hJ1_int.mono_set Ioc_subset_Ioi_self).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr_pos : 0 < r := by linarith [hr.1]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr_pos.le (sphJ1_nonneg u m r))]
      exact mul_le_mul_of_nonneg_right hr.2 (sphJ1_nonneg u m r)
  have hJ0_next : IntegrableOn (sphJ0 u (m + 1 / 2)) (Ioi R) volume := by
    refine hrJ0_all.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hr_pos : 0 < r := by linarith [mem_Ioi.mp hr]
    dsimp only [sphJ0]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    dsimp only [sphV]
    have hp : (r ^ (m + 1 / 2 + 1)) ^ 2 = r * (r ^ (m + 1)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hr_pos.le, ← Real.rpow_one_add' hr_pos.le (by positivity)]
      congr 1; push_cast; ring
    rw [mul_pow, mul_pow, hp]; ring
  have hJ1_next : IntegrableOn (sphJ1 u (m + 1 / 2)) (Ioi R) volume := by
    refine ((hrJ1_all.const_mul 2).add hJ0_int).mono'
      ((continuousOn_sphJ hR hu_smooth (m + 1 / 2)).2.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_pos : 0 < r := by linarith [mem_Ioi.mp hr]
    have hr1 : 1 ≤ r := by linarith [mem_Ioi.mp hr]
    rw [Real.norm_eq_abs, abs_of_nonneg (sphJ1_nonneg u (m + 1 / 2) r)]
    have hsph_c : Continuous (fun p : ℝ × ℝ => sph r p.1 p.2) := by
      refine continuous_pi fun i => ?_; fin_cases i <;> simp [sph, eR] <;> fun_prop
    have hc0 : Continuous (fun p : ℝ × ℝ => sphU u r p.1 p.2) :=
      hu_smooth.continuousOn.comp_continuous hsph_c (fun p => sph_mem_ext hR_pos hr p.1 p.2)
    have hc1 : ∀ i, Continuous (fun p : ℝ × ℝ => partialDeriv u i (sph r p.1 p.2)) := fun i =>
      (contDiffOn_partialDeriv hOpen (n := ∞) hu_smooth i).continuousOn.comp_continuous
        hsph_c (fun p => sph_mem_ext hR_pos hr p.1 p.2)
    have heRc : ∀ i, Continuous (fun p : ℝ × ℝ => eR p.1 p.2 i) := fun i => by fin_cases i <;> simp [eR] <;> fun_prop
    have hUrc : Continuous (fun p : ℝ × ℝ => sphUr u r p.1 p.2) := continuous_finsetSum _ fun i _ => (hc1 i).mul (heRc i)
    have hVc : Continuous (fun p : ℝ × ℝ => sphV u m r p.1 p.2) := continuous_const.mul hc0
    have hVrc : Continuous (fun p : ℝ × ℝ => sphVr u m r p.1 p.2) :=
      (continuous_const.mul hUrc).add (continuous_const.mul hc0)
    have hVrc2 : Continuous (fun p : ℝ × ℝ => sphVr u (m + 1 / 2) r p.1 p.2) :=
      (continuous_const.mul hUrc).add (continuous_const.mul hc0)
    have hsin : Continuous (fun p : ℝ × ℝ => Real.sin p.1) := Real.continuous_sin.comp continuous_fst
    have hA_c : Continuous (fun p : ℝ × ℝ => 2 * r * (Real.sin p.1 * (sphVr u m r p.1 p.2) ^ 2)) :=
      continuous_const.mul (hsin.mul (hVrc.pow 2))
    have hB_c : Continuous (fun p : ℝ × ℝ => Real.sin p.1 * (sphV u m r p.1 p.2) ^ 2) :=
      hsin.mul (hVc.pow 2)
    have hL_c : Continuous (fun p : ℝ × ℝ => Real.sin p.1 * (sphVr u (m + 1 / 2) r p.1 p.2) ^ 2) :=
      hsin.mul (hVrc2.pow 2)
    have hRHS_rew : 2 * (r * sphJ1 u m r) + sphJ0 u m r =
        ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (2 * r * (Real.sin θ * (sphVr u m r θ φ) ^ 2) + Real.sin θ * (sphV u m r θ φ) ^ 2) := by
      dsimp only [sphJ0, sphJ1]
      rw [← mul_assoc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
        · exact (hA_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
        · exact (hB_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
      · exact (continuous_const.mul (continuous_intervalIntegral_prod (hsin.mul (hVrc.pow 2)))).intervalIntegrable 0 Real.pi
      · exact (continuous_intervalIntegral_prod hB_c).intervalIntegrable 0 Real.pi
    simp only [Pi.add_apply]
    rw [hRHS_rew]
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      ((continuous_intervalIntegral_prod hL_c).intervalIntegrable 0 Real.pi)
      ((continuous_intervalIntegral_prod (hA_c.add hB_c)).intervalIntegrable 0 Real.pi)
      fun θ hθ => intervalIntegral.integral_mono_on (by positivity)
        ((hL_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi))
        (((hA_c.add hB_c).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)) fun φ _ => ?_
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
    have hVr_rel : sphVr u (m + 1 / 2) r θ φ =
        r ^ ((1 : ℝ) / 2) * sphVr u m r θ φ + (1 / 2) * r ^ (-(1 : ℝ) / 2) * sphV u m r θ φ := by
      dsimp only [sphVr, sphV]
      have hp1 : r ^ (m + 1 / 2 + 1) = r ^ ((1 : ℝ) / 2) * r ^ (m + 1) := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      have hp2 : r ^ (m + 1 / 2) = r ^ ((1 : ℝ) / 2) * r ^ m := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      have hp3 : r ^ (m + 1 / 2) = r ^ (-(1 : ℝ) / 2) * r ^ (m + 1) := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      have hp4 : r ^ (-(1 : ℝ) / 2) * r ^ (m + 1) = r ^ ((1 : ℝ) / 2) * r ^ m := by
        rw [← hp3, hp2]
      rw [hp1, hp2]
      linear_combination -((1 / 2) * sphU u r θ φ) * hp4
    have hsq_bound : (sphVr u (m + 1 / 2) r θ φ) ^ 2 ≤
        2 * r * (sphVr u m r θ φ) ^ 2 + (sphV u m r θ φ) ^ 2 := by
      rw [hVr_rel]
      have h1 : (r ^ ((1 : ℝ) / 2)) ^ 2 = r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; norm_num
      have h2 : (r ^ (-(1 : ℝ) / 2)) ^ 2 = r⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; norm_num [Real.rpow_neg_one]
      have h3 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
      nlinarith [sq_nonneg (r ^ ((1 : ℝ) / 2) * sphVr u m r θ φ - (1 / 2) * r ^ (-(1 : ℝ) / 2) * sphV u m r θ φ),
        sq_nonneg (sphV u m r θ φ)]
    nlinarith
  exact ⟨hQ_nonpos, hJ0_next, hJ1_next⟩

lemma eq_zero_of_sph_integral_eq_zero {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hint : ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * (f θ φ) ^ 2 = 0)
    {θ₀ φ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc (0 : ℝ) Real.pi) (hφ₀ : φ₀ ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    f θ₀ φ₀ = 0 := by
  have hfc2 : Continuous (fun p : ℝ × ℝ => Real.sin p.1 * (f p.1 p.2) ^ 2) :=
    (Real.continuous_sin.comp continuous_fst).mul (hf.pow 2)
  have hcont_outer : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * (f θ φ) ^ 2) :=
    continuous_intervalIntegral_prod hfc2
  have hzero_Ioo : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, f θ φ₀ = 0 := by
    intro θ hθ
    by_contra hne
    have hV_pos : 0 < Real.sin θ * (f θ φ₀) ^ 2 :=
      mul_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) (sq_pos_of_ne_zero hne)
    have hinner_pos : 0 < ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * (f θ φ) ^ 2 := by
      have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (f := fun _ => (0 : ℝ)) (g := fun φ => Real.sin θ * (f θ φ) ^ 2)
        (by positivity : (0 : ℝ) < 2 * Real.pi) continuousOn_const
        (hfc2.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun φ _ => mul_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2.le⟩) (sq_nonneg _))
        ⟨φ₀, hφ₀, hV_pos⟩
      rw [intervalIntegral.integral_zero] at h
      exact h
    have hJ0_pos : 0 < ∫ t in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin t * (f t φ) ^ 2 := by
      have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (f := fun _ => (0 : ℝ))
        (g := fun t => ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin t * (f t φ) ^ 2)
        Real.pi_pos continuousOn_const hcont_outer.continuousOn
        (fun t ht => intervalIntegral.integral_nonneg (by positivity) fun φ _ =>
          mul_nonneg (Real.sin_nonneg_of_mem_Icc ⟨ht.1.le, ht.2⟩) (sq_nonneg _))
        ⟨θ, ⟨hθ.1.le, hθ.2.le⟩, hinner_pos⟩
      rw [intervalIntegral.integral_zero] at h
      exact h
    linarith
  have hclosed : IsClosed {θ : ℝ | f θ φ₀ = 0} :=
    isClosed_eq (hf.comp (continuous_id.prodMk continuous_const)) continuous_const
  have hsub : Icc (0 : ℝ) Real.pi ⊆ {θ : ℝ | f θ φ₀ = 0} := by
    rw [← closure_Ioo Real.pi_pos.ne]
    exact closure_minimal hzero_Ioo hclosed
  exact hsub hθ₀

lemma eq_zero_of_sphJ0_eq_zero {R r : ℝ} (hR : 1 ≤ R) (hr_gt_R : R < r)
    {u : Space → ℝ} (hu_smooth : ContDiffOn ℝ ∞ u {x | R ^ 2 < normSq x})
    (hJ0_zero : sphJ0 u 0 r = 0) {θ₀ φ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Icc (0 : ℝ) Real.pi) (hφ₀ : φ₀ ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    u (sph r θ₀ φ₀) = 0 := by
  have hR_pos : 0 < R := by linarith
  have hr_pos : 0 < r := by linarith
  have hsph_c : Continuous (fun p : ℝ × ℝ => sph r p.1 p.2) := by
    refine continuous_pi fun i => ?_; fin_cases i <;> simp [sph, eR] <;> fun_prop
  have hc0 : Continuous (fun p : ℝ × ℝ => sphU u r p.1 p.2) :=
    hu_smooth.continuousOn.comp_continuous hsph_c (fun p => sph_mem_ext hR_pos hr_gt_R p.1 p.2)
  have hV0c : Continuous (fun p : ℝ × ℝ => sphV u 0 r p.1 p.2) := continuous_const.mul hc0
  have hV0_zero : sphV u 0 r θ₀ φ₀ = 0 :=
    eq_zero_of_sph_integral_eq_zero hV0c hJ0_zero hθ₀ hφ₀
  simp only [sphV, zero_add, Real.rpow_one, mul_eq_zero, hr_pos.ne', false_or] at hV0_zero
  exact hV0_zero

set_option maxHeartbeats 800000 in
lemma rellich_3d {R : ℝ} (hR : 1 ≤ R) {eigenvalue : ℝ} (hlam : 0 < eigenvalue)
    {u : Space → ℝ}
    (hu_smooth : ContDiffOn ℝ ∞ u {x | R ^ 2 < normSq x})
    (hu_Lp : MemLp u 2 (volume.restrict {x | R ^ 2 < normSq x}))
    (hdu_Lp : ∀ i : Fin 3, MemLp (partialDeriv u i) 2 (volume.restrict {x | R ^ 2 < normSq x}))
    (hpde : ∀ x, R ^ 2 < normSq x →
      (∑ i : Fin 3, partialDeriv (partialDeriv u i) i x) + eigenvalue * u x = 0) :
    ∀ x, R ^ 2 < normSq x → u x = 0 := by
  have hOpen : IsOpen {x : Space | R ^ 2 < normSq x} := isOpen_lt continuous_const continuous_normSq
  have hR_pos : 0 < R := by linarith
  have hBase := rellich_base hR hu_smooth hu_Lp hdu_Lp
  have hInd : ∀ n : ℕ, IntegrableOn (sphJ0 u ((n : ℝ) / 2)) (Ioi R) volume ∧
      IntegrableOn (sphJ1 u ((n : ℝ) / 2)) (Ioi R) volume := by
    intro n
    induction n with
    | zero => simpa using hBase
    | succ k ih =>
      have hk := (rellich_step hR hlam hu_smooth hpde ((k : ℝ) / 2) (by positivity) ih.1 ih.2).2
      simpa [Nat.cast_succ, add_div] using hk
  have hQ_all : ∀ (n : ℕ) {r : ℝ}, R < r → sphQ eigenvalue u ((n : ℝ) / 2) r ≤ 0 := fun n r hr =>
    (rellich_step hR hlam hu_smooth hpde ((n : ℝ) / 2) (by positivity) (hInd n).1 (hInd n).2).1 r hr
  intro x hx
  set r := Real.sqrt (normSq x) with hr_def
  have hr_gt_R : R < r := by
    rw [hr_def, Real.lt_sqrt hR_pos.le]; exact hx
  have hr_pos : 0 < r := by linarith
  have hJ0_zero : sphJ0 u 0 r = 0 := by
    let B : ℝ := ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * (r ^ 4 * ((sphUθ u r θ φ) ^ 2 + (sphUφ u r θ φ) ^ 2))
    have hbound_n : ∀ n : ℕ, ((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) * sphJ0 u 0 r ≤ B := by
      intro n
      set m : ℝ := (n : ℝ) / 2 with hm_def
      have hm_nn : 0 ≤ m := by positivity
      have hQn : sphQ eigenvalue u m r ≤ 0 := hQ_all n hr_gt_R
      have hsph_c : Continuous (fun p : ℝ × ℝ => sph r p.1 p.2) := by
        refine continuous_pi fun i => ?_; fin_cases i <;> simp [sph, eR] <;> fun_prop
      have hc0 : Continuous (fun p : ℝ × ℝ => sphU u r p.1 p.2) :=
        hu_smooth.continuousOn.comp_continuous hsph_c (fun p => sph_mem_ext hR_pos hr_gt_R p.1 p.2)
      have hc1 : ∀ i, Continuous (fun p : ℝ × ℝ => partialDeriv u i (sph r p.1 p.2)) := fun i =>
        (contDiffOn_partialDeriv hOpen (n := ∞) hu_smooth i).continuousOn.comp_continuous
          hsph_c (fun p => sph_mem_ext hR_pos hr_gt_R p.1 p.2)
      have heRc : ∀ i, Continuous (fun p : ℝ × ℝ => eR p.1 p.2 i) := fun i => by fin_cases i <;> simp [eR] <;> fun_prop
      have heThc : ∀ i, Continuous (fun p : ℝ × ℝ => eTheta p.1 p.2 i) := fun i => by fin_cases i <;> simp [eTheta] <;> fun_prop
      have hePhc : ∀ i, Continuous (fun p : ℝ × ℝ => ePhi p.2 i) := fun i => by fin_cases i <;> simp [ePhi] <;> fun_prop
      have hUrc : Continuous (fun p : ℝ × ℝ => sphUr u r p.1 p.2) := continuous_finsetSum _ fun i _ => (hc1 i).mul (heRc i)
      have hUθc : Continuous (fun p : ℝ × ℝ => sphUθ u r p.1 p.2) := continuous_finsetSum _ fun i _ => (hc1 i).mul (heThc i)
      have hUφc : Continuous (fun p : ℝ × ℝ => sphUφ u r p.1 p.2) := continuous_finsetSum _ fun i _ => (hc1 i).mul (hePhc i)
      have hVc : Continuous (fun p : ℝ × ℝ => sphV u m r p.1 p.2) := continuous_const.mul hc0
      have hV0c : Continuous (fun p : ℝ × ℝ => sphV u 0 r p.1 p.2) := continuous_const.mul hc0
      have hVrc : Continuous (fun p : ℝ × ℝ => sphVr u m r p.1 p.2) :=
        (continuous_const.mul hUrc).add (continuous_const.mul hc0)
      have hsin : Continuous (fun p : ℝ × ℝ => Real.sin p.1) := Real.continuous_sin.comp continuous_fst
      have hTerm1_c : Continuous (fun p : ℝ × ℝ => m * (m + 1) * (Real.sin p.1 * (sphV u 0 r p.1 p.2) ^ 2)) :=
        continuous_const.mul (hsin.mul (hV0c.pow 2))
      have hTerm2_c : Continuous (fun p : ℝ × ℝ =>
          Real.sin p.1 * (r ^ 4 * ((sphUθ u r p.1 p.2) ^ 2 + (sphUφ u r p.1 p.2) ^ 2))) :=
        hsin.mul (continuous_const.mul ((hUθc.pow 2).add (hUφc.pow 2)))
      have hLHS_c : Continuous (fun p : ℝ × ℝ =>
          Real.sin p.1 * (m * (m + 1) * (sphV u m r p.1 p.2) ^ 2 -
            r ^ (2 * m + 4) * ((sphUθ u r p.1 p.2) ^ 2 + (sphUφ u r p.1 p.2) ^ 2))) :=
        hsin.mul ((continuous_const.mul (hVc.pow 2)).sub
          (continuous_const.mul ((hUθc.pow 2).add (hUφc.pow 2))))
      have hQ_c : Continuous (fun p : ℝ × ℝ =>
          Real.sin p.1 * (r ^ 2 * (sphVr u m r p.1 p.2) ^ 2 -
            r ^ (2 * m + 4) * ((sphUθ u r p.1 p.2) ^ 2 + (sphUφ u r p.1 p.2) ^ 2) +
            (eigenvalue * r ^ 2 + m * (m + 1)) * (sphV u m r p.1 p.2) ^ 2)) :=
        hsin.mul ((((continuous_const.mul (hVrc.pow 2)).sub
          (continuous_const.mul ((hUθc.pow 2).add (hUφc.pow 2)))).add
          (continuous_const.mul (hVc.pow 2))))
      have hr2m_pos : 0 < r ^ (2 * m) := Real.rpow_pos_of_pos hr_pos _
      have hle : r ^ (2 * m) * (m * (m + 1) * sphJ0 u 0 r - B) ≤ sphQ eigenvalue u m r := by
        have hLHS : r ^ (2 * m) * (m * (m + 1) * sphJ0 u 0 r - B) =
            ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
              Real.sin θ * (m * (m + 1) * (sphV u m r θ φ) ^ 2 -
                r ^ (2 * m + 4) * ((sphUθ u r θ φ) ^ 2 + (sphUφ u r θ φ) ^ 2)) := by
          dsimp only [sphJ0, B]
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub,
            ← intervalIntegral.integral_const_mul]
          · refine intervalIntegral.integral_congr fun θ _ => ?_
            rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub,
              ← intervalIntegral.integral_const_mul]
            · refine intervalIntegral.integral_congr fun φ _ => ?_
              dsimp only [sphV]
              have hp1 : r ^ (2 * m) * (r ^ (0 + 1 : ℝ) * sphU u r θ φ) ^ 2 = (r ^ (m + 1) * sphU u r θ φ) ^ 2 := by
                have hbase : r ^ (2 * m) * (r ^ (0 + 1 : ℝ)) ^ 2 = (r ^ (m + 1)) ^ 2 := by
                  rw [← Real.rpow_natCast (r ^ (0 + 1 : ℝ)), ← Real.rpow_mul hr_pos.le,
                    ← Real.rpow_natCast (r ^ (m + 1)), ← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
                  congr 1; push_cast; ring
                rw [mul_pow, mul_pow, ← mul_assoc, hbase]
              have hp2 : r ^ (2 * m) * r ^ 4 = r ^ (2 * m + 4) := by
                rw [← Real.rpow_natCast, ← Real.rpow_add hr_pos]; push_cast; rfl
              rw [← hp1, ← hp2]; ring
            · exact (hTerm1_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
            · exact (hTerm2_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
          · exact (continuous_const.mul (continuous_intervalIntegral_prod (hsin.mul (hV0c.pow 2)))).intervalIntegrable 0 Real.pi
          · exact (continuous_intervalIntegral_prod hTerm2_c).intervalIntegrable 0 Real.pi
        rw [hLHS]
        refine intervalIntegral.integral_mono_on Real.pi_pos.le
          ((continuous_intervalIntegral_prod hLHS_c).intervalIntegrable 0 Real.pi)
          ((continuous_intervalIntegral_prod hQ_c).intervalIntegrable 0 Real.pi)
          fun θ hθ => intervalIntegral.integral_mono_on (by positivity)
            ((hLHS_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi))
            ((hQ_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)) fun φ _ => ?_
        have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
        refine mul_le_mul_of_nonneg_left ?_ hsin_nn
        have h1 : 0 ≤ r ^ 2 * (sphVr u m r θ φ) ^ 2 := by positivity
        have h2 : 0 ≤ eigenvalue * r ^ 2 * (sphV u m r θ φ) ^ 2 := by positivity
        linarith
      have hsub : m * (m + 1) * sphJ0 u 0 r - B ≤ 0 := by nlinarith
      linarith
    apply le_antisymm _ (sphJ0_nonneg u 0 r)
    by_contra hpos; push Not at hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * (|B| + 1) / sphJ0 u 0 r)
    have h1 := hbound_n n
    have h2 : (n : ℝ) / 2 ≤ ((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) := by nlinarith
    have h3 : (n : ℝ) / 2 * sphJ0 u 0 r > |B| + 1 := by
      have := (div_lt_iff₀ hpos).mp hn
      linarith
    nlinarith [le_abs_self B]
  rcases exists_sph_eq x with ⟨θ₀, hθ₀, φ₀, hφ₀, hsph_x⟩
  change sph r θ₀ φ₀ = x at hsph_x
  rw [← hsph_x]
  exact eq_zero_of_sphJ0_eq_zero hR hr_gt_R hu_smooth hJ0_zero hθ₀ hφ₀

/-! ## Section 5: Carleman Estimate and Unique Continuation -/

noncomputable def divOp (A : Space → Fin 3 → Fin 3 → ℝ) (v : Space → ℝ) (x : Space) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, partialDeriv (fun y => A y i j * partialDeriv v j y) i x

lemma hasCompactSupport_partialDeriv {f : Space → ℝ} (hf : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (partialDeriv f i) := by
  refine HasCompactSupport.of_support_subset_isCompact hf ?_
  intro x hx
  by_contra hnot
  have hev : f =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem
    ((isOpen_compl_iff.mpr isClosed_closure).mem_nhds hnot)
    (fun y hy => Function.notMem_support.mp (fun h => hy (subset_closure h)))
  exact hx (by unfold partialDeriv; rw [hev.fderiv_eq]; simp)

lemma integral_sum2 {f : Fin 3 → Fin 3 → Space → ℝ}
    (hf : ∀ i j, Integrable (f i j) volume) :
    ∫ x, (∑ i : Fin 3, ∑ j : Fin 3, f i j x) = ∑ i : Fin 3, ∑ j : Fin 3, ∫ x, f i j x := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hf i j]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hf i j

lemma integral_sum3 {f : Fin 3 → Fin 3 → Fin 3 → Space → ℝ}
    (hf : ∀ i j k, Integrable (f i j k) volume) :
    ∫ x, (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, f i j k x) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∫ x, f i j k x := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => hf i j k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hf i j k]
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun k _ => hf i j k

lemma carleman_ibp {A : Space → Fin 3 → Fin 3 → ℝ}
    (hA_smooth : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j))
    (hA_symm : ∀ x i j, A x i j = A x j i)
    {φ α : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (hα : ContDiff ℝ ∞ α)
    (τ : ℝ) {v : Space → ℝ} (hv : ContDiff ℝ ∞ v) (hv_supp : HasCompactSupport v) :
    let b : Fin 3 → Space → ℝ := fun j x => ∑ i : Fin 3, A x i j * partialDeriv φ i x
    let divb : Space → ℝ := fun x => ∑ j : Fin 3, partialDeriv (b j) j x
    let q : Space → ℝ := fun x => ∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv φ i x * partialDeriv φ j x
    let Ptau : Space → ℝ := fun x => Real.exp (τ * φ x) * divOp A (fun y => Real.exp (-τ * φ y) * v y) x
    (τ ^ 3 * ∫ x, (2 * (∑ j : Fin 3, b j x * partialDeriv q j x) + 2 * α x * q x) * (v x) ^ 2) +
    (τ * ∫ x, (4 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        A x i j * partialDeriv (b k) i x * partialDeriv v j x * partialDeriv v k x) -
      2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        b k x * partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x) -
      2 * α x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv v j x))) +
    (2 * τ * ∫ x, v x * ∑ i : Fin 3, ∑ j : Fin 3,
      A x i j * partialDeriv v j x * partialDeriv (fun y => divb y - α y) i x) -
    (2 * τ ^ 2 * ∫ x, ((∑ j : Fin 3, b j x * partialDeriv α j x) + (α x) ^ 2) * (v x) ^ 2) ≤
    ∫ x, (Ptau x) ^ 2 := by
  intro b divb q Ptau
  have hb_smooth : ∀ j, ContDiff ℝ ∞ (b j) := fun j =>
    ContDiff.sum fun i _ => (hA_smooth i j).mul (contDiff_partialDeriv hφ i)
  have hdivb_smooth : ContDiff ℝ ∞ divb :=
    ContDiff.sum fun j _ => contDiff_partialDeriv (hb_smooth j) j
  have hq_smooth : ContDiff ℝ ∞ q :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      ((hA_smooth i j).mul (contDiff_partialDeriv hφ i)).mul (contDiff_partialDeriv hφ j)
  have hdv_smooth : ∀ i, ContDiff ℝ ∞ (partialDeriv v i) := fun i => contDiff_partialDeriv hv i
  have hdv_supp : ∀ i, HasCompactSupport (partialDeriv v i) := fun i => hasCompactSupport_partialDeriv hv_supp i
  have hd2v_smooth : ∀ i j, ContDiff ℝ ∞ (partialDeriv (partialDeriv v j) i) := fun i j =>
    contDiff_partialDeriv (hdv_smooth j) i
  have hd2v_supp : ∀ i j, HasCompactSupport (partialDeriv (partialDeriv v j) i) := fun i j =>
    hasCompactSupport_partialDeriv (hdv_supp j) i
  let Pv : Space → ℝ := divOp A v
  have hPv_smooth : ContDiff ℝ ∞ Pv :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      contDiff_partialDeriv ((hA_smooth i j).mul (hdv_smooth j)) i
  have hPv_supp : HasCompactSupport Pv := by
    refine hasCompactSupport_finset_sum fun i _ => hasCompactSupport_finset_sum fun j _ => ?_
    exact hasCompactSupport_partialDeriv (hdv_supp j).mul_left i
  let S : Space → ℝ := fun x => Pv x + τ ^ 2 * q x * v x
  let B : Space → ℝ := fun x => -2 * τ * (∑ j : Fin 3, b j x * partialDeriv v j x) - τ * divb x * v x
  have hS_smooth : ContDiff ℝ ∞ S :=
    hPv_smooth.add ((contDiff_const.mul hq_smooth).mul hv)
  have hS_supp : HasCompactSupport S := hPv_supp.add hv_supp.mul_left
  have hB_smooth : ContDiff ℝ ∞ B :=
    (contDiff_const.mul (ContDiff.sum fun j _ => (hb_smooth j).mul (hdv_smooth j))).sub
      ((contDiff_const.mul hdivb_smooth).mul hv)
  have hB_supp : HasCompactSupport B :=
    (hasCompactSupport_finset_sum fun j _ => (hdv_supp j).mul_left).mul_left.sub hv_supp.mul_left
  -- Pointwise identity: Ptau x = S x + B x
  have hPtau_eq : ∀ x, Ptau x = S x + B x := by
    intro x
    let eNeg : Space → ℝ := fun y => Real.exp (-τ * φ y)
    have heNeg_smooth : ContDiff ℝ ∞ eNeg :=
      Real.contDiff_exp.comp (contDiff_const.mul hφ)
    have hdeNeg : ∀ y j, partialDeriv eNeg j y = -τ * partialDeriv φ j y * eNeg y := by
      intro y j
      dsimp only [eNeg]
      rw [partialDeriv_exp ((contDiff_const.mul hφ).differentiable (by simp) y),
        partialDeriv_const_mul (-τ) (hφ.differentiable (by simp) y) j]
      ring
    have hd1 : ∀ y j, partialDeriv (fun z => eNeg z * v z) j y =
        eNeg y * (partialDeriv v j y - τ * partialDeriv φ j y * v y) := by
      intro y j
      rw [partialDeriv_mul (heNeg_smooth.differentiable (by simp) y) (hv.differentiable (by simp) y) j,
        hdeNeg y j]
      ring
    have hterm : ∀ i j, partialDeriv (fun y => A y i j * partialDeriv (fun z => eNeg z * v z) j y) i x =
        eNeg x * (partialDeriv (fun y => A y i j * partialDeriv v j y) i x -
          τ * partialDeriv φ i x * A x i j * partialDeriv v j x -
          τ * partialDeriv (fun y => A y i j * partialDeriv φ j y * v y) i x +
          τ ^ 2 * A x i j * partialDeriv φ i x * partialDeriv φ j x * v x) := by
      intro i j
      have hfun : (fun y => A y i j * partialDeriv (fun z => eNeg z * v z) j y) =
          fun y => eNeg y * (A y i j * partialDeriv v j y - τ * (A y i j * partialDeriv φ j y * v y)) := by
        funext y; rw [hd1 y j]; ring
      rw [hfun]
      have hf1 : ContDiff ℝ ∞ (fun y => A y i j * partialDeriv v j y) :=
        (hA_smooth i j).mul (hdv_smooth j)
      have hf2 : ContDiff ℝ ∞ (fun y => A y i j * partialDeriv φ j y * v y) :=
        ((hA_smooth i j).mul (contDiff_partialDeriv hφ j)).mul hv
      rw [partialDeriv_mul (heNeg_smooth.differentiable (by simp) x)
          ((hf1.sub (contDiff_const.mul hf2)).differentiable (by simp) x) i,
        hdeNeg x i,
        partialDeriv_sub (hf1.differentiable (by simp) x)
          ((contDiff_const.mul hf2).differentiable (by simp) x) i,
        partialDeriv_const_mul τ (hf2.differentiable (by simp) x) i]
      ring
    dsimp only [Ptau, divOp]
    change Real.exp (τ * φ x) * (∑ i : Fin 3, ∑ j : Fin 3,
      partialDeriv (fun y => A y i j * partialDeriv (fun z => eNeg z * v z) j y) i x) = _
    simp_rw [hterm]
    have hcancel : Real.exp (τ * φ x) * eNeg x = 1 := by
      dsimp only [eNeg]
      rw [← Real.exp_add]
      simp
    have hpull : Real.exp (τ * φ x) *
        (∑ i : Fin 3, ∑ j : Fin 3, eNeg x * (partialDeriv (fun y => A y i j * partialDeriv v j y) i x -
          τ * partialDeriv φ i x * A x i j * partialDeriv v j x -
          τ * partialDeriv (fun y => A y i j * partialDeriv φ j y * v y) i x +
          τ ^ 2 * A x i j * partialDeriv φ i x * partialDeriv φ j x * v x)) =
        ∑ i : Fin 3, ∑ j : Fin 3, (partialDeriv (fun y => A y i j * partialDeriv v j y) i x -
          τ * partialDeriv φ i x * A x i j * partialDeriv v j x -
          τ * partialDeriv (fun y => A y i j * partialDeriv φ j y * v y) i x +
          τ ^ 2 * A x i j * partialDeriv φ i x * partialDeriv φ j x * v x) := by
      simp_rw [Finset.mul_sum, ← mul_assoc, hcancel, one_mul]
    rw [hpull]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin 3, ∑ j : Fin 3, partialDeriv (fun y => A y i j * partialDeriv v j y) i x) = Pv x := rfl
    have h2 : (∑ i : Fin 3, ∑ j : Fin 3, τ * partialDeriv φ i x * A x i j * partialDeriv v j x) =
        τ * ∑ j : Fin 3, b j x * partialDeriv v j x := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [b]; rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h3 : (∑ i : Fin 3, ∑ j : Fin 3, τ * partialDeriv (fun y => A y i j * partialDeriv φ j y * v y) i x) =
        τ * divb x * v x + τ * ∑ j : Fin 3, b j x * partialDeriv v j x := by
      have hsum_i : ∀ i : Fin 3,
          (∑ j : Fin 3, τ * partialDeriv (fun y => A y i j * partialDeriv φ j y * v y) i x) =
          τ * partialDeriv (fun y => b i y * v y) i x := by
        intro i
        rw [← Finset.mul_sum]
        congr 1
        have hbi : (fun y => b i y * v y) = fun y => ∑ j : Fin 3, A y i j * partialDeriv φ j y * v y := by
          funext y; dsimp only [b]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by rw [hA_symm y i j]
        rw [hbi, partialDeriv_sum Finset.univ (fun j _ =>
          (((hA_smooth i j).mul (contDiff_partialDeriv hφ j)).mul hv).differentiable (by simp) x) i]
      simp_rw [hsum_i]
      have hprod : ∀ i : Fin 3, partialDeriv (fun y => b i y * v y) i x =
          partialDeriv (b i) i x * v x + b i x * partialDeriv v i x := fun i =>
        partialDeriv_mul ((hb_smooth i).differentiable (by simp) x) (hv.differentiable (by simp) x) i
      simp_rw [hprod, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp only [divb]; rw [← Finset.sum_mul, mul_assoc]
    have h4 : (∑ i : Fin 3, ∑ j : Fin 3, τ ^ 2 * A x i j * partialDeriv φ i x * partialDeriv φ j x * v x) =
        τ ^ 2 * q x * v x := by
      dsimp only [q]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [h1, h2, h3, h4]
    dsimp only [S, B]; ring
  -- Pointwise lower bound: (Ptau x)^2 ≥ 2 * (S x - τ * α x * v x) * (B x + τ * α x * v x)
  have hpt_le : ∀ x,
      2 * S x * B x + 2 * τ * α x * v x * S x - 2 * τ * α x * v x * B x -
        2 * τ ^ 2 * (α x) ^ 2 * (v x) ^ 2 ≤ (Ptau x) ^ 2 := by
    intro x
    rw [hPtau_eq x]
    nlinarith [sq_nonneg (S x - τ * α x * v x), sq_nonneg (B x + τ * α x * v x)]
  -- Helper: integrability of any continuous compactly supported function
  have hint_of : ∀ {f : Space → ℝ}, Continuous f → HasCompactSupport f → Integrable f volume :=
    fun hc hs => hc.integrable_of_hasCompactSupport hs
  -- Compute each of the 3 integrals by integration by parts!
  -- (I) 2 * ∫ (τ^2 * q * v) * B = 2 * τ^3 * ∫ (∑ b_j ∂_j q) * v^2
  have hI_qB : 2 * ∫ x, (τ ^ 2 * q x * v x) * B x =
      2 * τ ^ 3 * ∫ x, (∑ j : Fin 3, b j x * partialDeriv q j x) * (v x) ^ 2 := by
    have hrew : (fun x => 2 * ((τ ^ 2 * q x * v x) * B x)) =
        fun x => -2 * τ ^ 3 * ∑ j : Fin 3, q x * partialDeriv (fun y => b j y * (v y) ^ 2) j x := by
      funext x
      have hdiv : ∀ j : Fin 3, partialDeriv (fun y => b j y * (v y) ^ 2) j x =
          partialDeriv (b j) j x * (v x) ^ 2 + 2 * b j x * v x * partialDeriv v j x := by
        intro j
        rw [partialDeriv_mul ((hb_smooth j).differentiable (by simp) x)
            ((hv.pow 2).differentiable (by simp) x) j]
        have hv2 : partialDeriv (fun y => (v y) ^ 2) j x = 2 * v x * partialDeriv v j x := by
          have : (fun y => (v y) ^ 2) = fun y => v y * v y := by funext y; ring
          rw [this, partialDeriv_mul (hv.differentiable (by simp) x) (hv.differentiable (by simp) x) j]
          ring
        rw [hv2]; ring
      simp_rw [hdiv]
      dsimp only [B, divb]
      simp only [Fin.sum_univ_three]
      ring
    rw [← integral_const_mul, hrew, integral_const_mul]
    have hsum_j1 : (∫ x, ∑ j : Fin 3, q x * partialDeriv (fun y => b j y * (v y) ^ 2) j x) =
        ∑ j : Fin 3, ∫ x, q x * partialDeriv (fun y => b j y * (v y) ^ 2) j x :=
      integral_finsetSum _ fun j _ =>
        hint_of (hq_smooth.continuous.mul (contDiff_partialDeriv ((hb_smooth j).mul (hv.pow 2)) j).continuous)
          (hasCompactSupport_partialDeriv (hasCompactSupport_sq hv_supp).mul_left j).mul_left
    rw [hsum_j1]
    have hibp_j : ∀ j : Fin 3,
        ∫ x, q x * partialDeriv (fun y => b j y * (v y) ^ 2) j x =
        - ∫ x, partialDeriv q j x * (b j x * (v x) ^ 2) := fun j =>
      integral_mul_partialDeriv (hq_smooth.of_le (by simp))
        (((hb_smooth j).mul (hv.pow 2)).of_le (by simp)) (Or.inr (hasCompactSupport_sq hv_supp).mul_left) j
    simp_rw [hibp_j, Finset.sum_neg_distrib, mul_neg, neg_mul, neg_neg]
    have hsum_j2 : (∑ j : Fin 3, ∫ x, partialDeriv q j x * (b j x * (v x) ^ 2)) =
        ∫ x, ∑ j : Fin 3, partialDeriv q j x * (b j x * (v x) ^ 2) :=
      (integral_finsetSum _ fun j _ =>
        hint_of ((contDiff_partialDeriv hq_smooth j).continuous.mul ((hb_smooth j).continuous.mul (hv.pow 2).continuous))
          ((hasCompactSupport_sq hv_supp).mul_left.mul_left)).symm
    rw [hsum_j2]
    congr 2; funext x; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- (II) -2 * τ * ∫ α * v * B = -2 * τ^2 * ∫ (∑ b_j ∂_j α) * v^2
  have hI_aB : -2 * τ * ∫ x, α x * v x * B x =
      -2 * τ ^ 2 * ∫ x, (∑ j : Fin 3, b j x * partialDeriv α j x) * (v x) ^ 2 := by
    have hrew : (fun x => (-2 * τ) * (α x * v x * B x)) =
        fun x => 2 * τ ^ 2 * ∑ j : Fin 3, α x * partialDeriv (fun y => b j y * (v y) ^ 2) j x := by
      funext x
      have hdiv : ∀ j : Fin 3, partialDeriv (fun y => b j y * (v y) ^ 2) j x =
          partialDeriv (b j) j x * (v x) ^ 2 + 2 * b j x * v x * partialDeriv v j x := by
        intro j
        rw [partialDeriv_mul ((hb_smooth j).differentiable (by simp) x)
            ((hv.pow 2).differentiable (by simp) x) j]
        have hv2 : partialDeriv (fun y => (v y) ^ 2) j x = 2 * v x * partialDeriv v j x := by
          have : (fun y => (v y) ^ 2) = fun y => v y * v y := by funext y; ring
          rw [this, partialDeriv_mul (hv.differentiable (by simp) x) (hv.differentiable (by simp) x) j]
          ring
        rw [hv2]; ring
      simp_rw [hdiv]
      dsimp only [B, divb]
      simp only [Fin.sum_univ_three]
      ring
    rw [← integral_const_mul, hrew, integral_const_mul]
    have hsum_j1 : (∫ x, ∑ j : Fin 3, α x * partialDeriv (fun y => b j y * (v y) ^ 2) j x) =
        ∑ j : Fin 3, ∫ x, α x * partialDeriv (fun y => b j y * (v y) ^ 2) j x :=
      integral_finsetSum _ fun j _ =>
        hint_of (hα.continuous.mul (contDiff_partialDeriv ((hb_smooth j).mul (hv.pow 2)) j).continuous)
          (hasCompactSupport_partialDeriv (hasCompactSupport_sq hv_supp).mul_left j).mul_left
    rw [hsum_j1]
    have hibp_j : ∀ j : Fin 3,
        ∫ x, α x * partialDeriv (fun y => b j y * (v y) ^ 2) j x =
        - ∫ x, partialDeriv α j x * (b j x * (v x) ^ 2) := fun j =>
      integral_mul_partialDeriv (hα.of_le (by simp))
        (((hb_smooth j).mul (hv.pow 2)).of_le (by simp)) (Or.inr (hasCompactSupport_sq hv_supp).mul_left) j
    simp_rw [hibp_j, Finset.sum_neg_distrib, mul_neg]
    have hsum_j2 : (∑ j : Fin 3, ∫ x, partialDeriv α j x * (b j x * (v x) ^ 2)) =
        ∫ x, ∑ j : Fin 3, partialDeriv α j x * (b j x * (v x) ^ 2) :=
      (integral_finsetSum _ fun j _ =>
        hint_of ((contDiff_partialDeriv hα j).continuous.mul ((hb_smooth j).continuous.mul (hv.pow 2).continuous))
          ((hasCompactSupport_sq hv_supp).mul_left.mul_left)).symm
    rw [hsum_j2]
    have hsign : -(2 * τ ^ 2 * ∫ x, ∑ j : Fin 3, partialDeriv α j x * (b j x * (v x) ^ 2)) =
        -2 * τ ^ 2 * ∫ x, ∑ j : Fin 3, partialDeriv α j x * (b j x * (v x) ^ 2) := by ring
    rw [hsign]; congr 2; funext x; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- (III) 2 * τ * ∫ α * v * Pv = -2 * τ * ∫ α * (∑ A_{ij} ∂_i v ∂_j v) - 2 * τ * ∫ v * ∑ A_{ij} ∂_j v ∂_i α
  have hI_aPv : 2 * τ * ∫ x, α x * v x * Pv x =
      -2 * τ * (∫ x, α x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv v j x)) -
      2 * τ * (∫ x, v x * ∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v j x * partialDeriv α i x) := by
    have h1 : ∫ x, α x * v x * Pv x =
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, (α x * v x) * partialDeriv (fun y => A y i j * partialDeriv v j y) i x := by
      have hfun : (fun x => α x * v x * Pv x) =
          fun x => ∑ i : Fin 3, ∑ j : Fin 3,
            (α x * v x) * partialDeriv (fun y => A y i j * partialDeriv v j y) i x := by
        funext x; dsimp only [Pv, divOp]; simp only [Finset.mul_sum]
      rw [hfun]
      exact integral_sum2 fun i j =>
        hint_of ((hα.continuous.mul hv.continuous).mul
            (contDiff_partialDeriv ((hA_smooth i j).mul (hdv_smooth j)) i).continuous)
          (hv_supp.mul_left.mul_right)
    have hibp : ∀ i j : Fin 3,
        ∫ x, (α x * v x) * partialDeriv (fun y => A y i j * partialDeriv v j y) i x =
        - ∫ x, (partialDeriv α i x * v x + α x * partialDeriv v i x) * (A x i j * partialDeriv v j x) := by
      intro i j
      rw [integral_mul_partialDeriv ((hα.mul hv).of_le (by simp))
        (((hA_smooth i j).mul (hdv_smooth j)).of_le (by simp)) (Or.inl hv_supp.mul_left) i]
      congr 1; congr 1; funext x
      rw [partialDeriv_mul (hα.differentiable (by simp) x) (hv.differentiable (by simp) x) i]
    rw [h1]
    simp_rw [hibp, Finset.sum_neg_distrib]
    have hsum_ij : (∑ i : Fin 3, ∑ j : Fin 3,
        ∫ x, (partialDeriv α i x * v x + α x * partialDeriv v i x) * (A x i j * partialDeriv v j x)) =
        ∫ x, ∑ i : Fin 3, ∑ j : Fin 3,
          (partialDeriv α i x * v x + α x * partialDeriv v i x) * (A x i j * partialDeriv v j x) :=
      (integral_sum2 fun i j =>
        hint_of ((((contDiff_partialDeriv hα i).continuous.mul hv.continuous).add
            (hα.continuous.mul (hdv_smooth i).continuous)).mul ((hA_smooth i j).continuous.mul (hdv_smooth j).continuous))
          ((hdv_supp j).mul_left.mul_left)).symm
    rw [hsum_ij]
    have hsplit : (∫ x, ∑ i : Fin 3, ∑ j : Fin 3,
        (partialDeriv α i x * v x + α x * partialDeriv v i x) * (A x i j * partialDeriv v j x)) =
        (∫ x, α x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv v j x)) +
        (∫ x, v x * ∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v j x * partialDeriv α i x) := by
      rw [← integral_add]
      · congr 1; funext x
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · exact hint_of (hα.continuous.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
            ((hA_smooth i j).continuous.mul (hdv_smooth i).continuous).mul (hdv_smooth j).continuous))
          ((hasCompactSupport_finset_sum fun i _ => hasCompactSupport_finset_sum fun j _ =>
            (hdv_supp j).mul_left).mul_left)
      · exact hint_of (hv.continuous.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
            ((hA_smooth i j).continuous.mul (hdv_smooth j).continuous).mul (contDiff_partialDeriv hα i).continuous))
          hv_supp.mul_right
    rw [hsplit]; ring
  -- (IV) 2 * ∫ Pv * B
  have hI_PvB : 2 * ∫ x, Pv x * B x =
      τ * (∫ x, (4 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          A x i j * partialDeriv (b k) i x * partialDeriv v j x * partialDeriv v k x) -
        2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          b k x * partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x))) +
      2 * τ * (∫ x, v x * ∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v j x * partialDeriv divb i x) := by
    -- Subterm IVa: -4 * τ * ∫ Pv * (∑ b_k ∂_k v)
    have hIVa : ∫ x, Pv x * (∑ k : Fin 3, b k x * partialDeriv v k x) =
        -(∫ x, (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            A x i j * partialDeriv (b k) i x * partialDeriv v j x * partialDeriv v k x)) +
        (1 / 2) * (∫ x, (divb x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv v j x) +
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              b k x * partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x)) := by
      have h1 : ∫ x, Pv x * (∑ k : Fin 3, b k x * partialDeriv v k x) =
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            ∫ x, (b k x * partialDeriv v k x) * partialDeriv (fun y => A y i j * partialDeriv v j y) i x := by
        have hfun : (fun x => Pv x * (∑ k : Fin 3, b k x * partialDeriv v k x)) =
            fun x => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              (b k x * partialDeriv v k x) * partialDeriv (fun y => A y i j * partialDeriv v j y) i x := by
          funext x; dsimp only [Pv, divOp]
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hfun]
        exact integral_sum3 fun i j k =>
          hint_of (((hb_smooth k).continuous.mul (hdv_smooth k).continuous).mul
              (contDiff_partialDeriv ((hA_smooth i j).mul (hdv_smooth j)) i).continuous)
            ((hdv_supp k).mul_left.mul_right)
      have hibp1 : ∀ i j k : Fin 3,
          ∫ x, (b k x * partialDeriv v k x) * partialDeriv (fun y => A y i j * partialDeriv v j y) i x =
          - ∫ x, (partialDeriv (b k) i x * partialDeriv v k x + b k x * partialDeriv (partialDeriv v k) i x) *
            (A x i j * partialDeriv v j x) := fun i j k => by
        rw [integral_mul_partialDeriv (((hb_smooth k).mul (hdv_smooth k)).of_le (by simp))
          (((hA_smooth i j).mul (hdv_smooth j)).of_le (by simp)) (Or.inl (hdv_supp k).mul_left) i]
        congr 1; congr 1; funext x
        rw [partialDeriv_mul ((hb_smooth k).differentiable (by simp) x)
          ((hdv_smooth k).differentiable (by simp) x) i]
      -- Second IBP for the b_k * A_{ij} * ∂_j v * ∂_i ∂_k v term!
      have hsec : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          ∫ x, b k x * partialDeriv (partialDeriv v k) i x * (A x i j * partialDeriv v j x)) =
          -(1 / 2) * ∫ x, (divb x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv v j x) +
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              b k x * partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x) := by
        -- Use 2 * ∑ A_{ij} ∂_j v ∂_i ∂_k v = ∂_k (∑ A_{ij} ∂_i v ∂_j v) - ∑ (∂_k A_{ij}) ∂_i v ∂_j v
        have hderiv_quad : ∀ x k,
            partialDeriv (fun y => ∑ i : Fin 3, ∑ j : Fin 3, A y i j * partialDeriv v i y * partialDeriv v j y) k x =
            (∑ i : Fin 3, ∑ j : Fin 3, partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x) +
            2 * ∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v j x * partialDeriv (partialDeriv v k) i x := by
          intro x k
          rw [partialDeriv_sum Finset.univ (fun i _ =>
            (ContDiff.sum fun j _ => ((hA_smooth i j).mul (hdv_smooth i)).mul (hdv_smooth j)).differentiable (by simp) x) k]
          have hinner : ∀ i : Fin 3,
              partialDeriv (fun y => ∑ j : Fin 3, A y i j * partialDeriv v i y * partialDeriv v j y) k x =
              ∑ j : Fin 3, (partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x +
                A x i j * partialDeriv (partialDeriv v k) i x * partialDeriv v j x +
                A x i j * partialDeriv v i x * partialDeriv (partialDeriv v k) j x) := by
            intro i
            rw [partialDeriv_sum Finset.univ (fun j _ =>
              (((hA_smooth i j).mul (hdv_smooth i)).mul (hdv_smooth j)).differentiable (by simp) x) k]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [partialDeriv_mul (((hA_smooth i j).mul (hdv_smooth i)).differentiable (by simp) x)
                ((hdv_smooth j).differentiable (by simp) x) k,
              partialDeriv_mul ((hA_smooth i j).differentiable (by simp) x)
                ((hdv_smooth i).differentiable (by simp) x) k,
              partialDeriv_comm ((hv.contDiffAt (x := x)).of_le (m := 2) (WithTop.coe_le_coe.mpr le_top)) k i,
              partialDeriv_comm ((hv.contDiffAt (x := x)).of_le (m := 2) (WithTop.coe_le_coe.mpr le_top)) k j]
            ring
          simp_rw [hinner, Finset.sum_add_distrib]
          have hsym_sum : (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv (partialDeriv v k) j x) =
              ∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v j x * partialDeriv (partialDeriv v k) i x := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [hA_symm x j i]
          have hsym_sum2 : (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv (partialDeriv v k) i x * partialDeriv v j x) =
              ∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v j x * partialDeriv (partialDeriv v k) i x :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [hsym_sum, hsym_sum2]; ring
        have hquad_ibp : ∀ k : Fin 3,
            ∫ x, b k x * partialDeriv (fun y => ∑ i : Fin 3, ∑ j : Fin 3, A y i j * partialDeriv v i y * partialDeriv v j y) k x =
            - ∫ x, partialDeriv (b k) k x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv v j x) :=
          fun k => integral_mul_partialDeriv ((hb_smooth k).of_le (by simp))
            ((ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
              ((hA_smooth i j).mul (hdv_smooth i)).mul (hdv_smooth j)).of_le (by simp))
            (Or.inr (hasCompactSupport_finset_sum fun i _ => hasCompactSupport_finset_sum fun j _ =>
              (hdv_supp j).mul_left)) k
        have hsum_k : (∑ k : Fin 3, ∫ x, b k x *
            (2 * ∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v j x * partialDeriv (partialDeriv v k) i x)) =
            - ∫ x, (divb x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv v j x) +
              ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
                b k x * partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x) := by
          have hk_eq : ∀ k : Fin 3,
              ∫ x, b k x * (2 * ∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v j x * partialDeriv (partialDeriv v k) i x) =
              - (∫ x, partialDeriv (b k) k x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv v j x)) -
              ∫ x, b k x * ∑ i : Fin 3, ∑ j : Fin 3, partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x := by
            intro k
            have h1k := hquad_ibp k
            have hrew_k : (fun x => b k x * partialDeriv (fun y => ∑ i : Fin 3, ∑ j : Fin 3, A y i j * partialDeriv v i y * partialDeriv v j y) k x) =
                fun x => b k x * (∑ i : Fin 3, ∑ j : Fin 3, partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x) +
                  b k x * (2 * ∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v j x * partialDeriv (partialDeriv v k) i x) := by
              funext x; rw [hderiv_quad x k, mul_add]
            rw [hrew_k] at h1k
            rw [integral_add] at h1k
            · linarith
            · exact hint_of ((hb_smooth k).continuous.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
                  ((contDiff_partialDeriv (hA_smooth i j) k).continuous.mul (hdv_smooth i).continuous).mul (hdv_smooth j).continuous))
                ((hasCompactSupport_finset_sum fun i _ => hasCompactSupport_finset_sum fun j _ =>
                  (hdv_supp j).mul_left).mul_left)
            · exact hint_of ((hb_smooth k).continuous.mul (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
                  ((hA_smooth i j).continuous.mul (hdv_smooth j).continuous).mul (hd2v_smooth i k).continuous)))
                ((hasCompactSupport_finset_sum fun i _ => hasCompactSupport_finset_sum fun j _ =>
                  (hd2v_supp i k).mul_left).mul_left.mul_left)
          simp_rw [hk_eq, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
          have hsum1 : (∑ k : Fin 3, ∫ x, partialDeriv (b k) k x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv v j x)) =
              ∫ x, ∑ k : Fin 3, partialDeriv (b k) k x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv v j x) :=
            (integral_finsetSum _ fun k _ =>
              hint_of ((contDiff_partialDeriv (hb_smooth k) k).continuous.mul
                  (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
                    ((hA_smooth i j).continuous.mul (hdv_smooth i).continuous).mul (hdv_smooth j).continuous))
                ((hasCompactSupport_finset_sum fun i _ => hasCompactSupport_finset_sum fun j _ =>
                  (hdv_supp j).mul_left).mul_left)).symm
          have hsum2 : (∑ k : Fin 3, ∫ x, b k x * ∑ i : Fin 3, ∑ j : Fin 3, partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x) =
              ∫ x, ∑ k : Fin 3, b k x * ∑ i : Fin 3, ∑ j : Fin 3, partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x :=
            (integral_finsetSum _ fun k _ =>
              hint_of ((hb_smooth k).continuous.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
                  ((contDiff_partialDeriv (hA_smooth i j) k).continuous.mul (hdv_smooth i).continuous).mul (hdv_smooth j).continuous))
                ((hasCompactSupport_finset_sum fun i _ => hasCompactSupport_finset_sum fun j _ =>
                  (hdv_supp j).mul_left).mul_left)).symm
          rw [hsum1, hsum2, show ∀ a b : ℝ, -a - b = -(a + b) from fun a b => by ring]
          congr 1
          rw [← integral_add]
          · congr 1; funext x
            dsimp only [divb]
            rw [Finset.sum_mul]
            congr 1
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
          · exact hint_of (continuous_finsetSum _ fun k _ => (contDiff_partialDeriv (hb_smooth k) k).continuous.mul
                (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
                  ((hA_smooth i j).continuous.mul (hdv_smooth i).continuous).mul (hdv_smooth j).continuous))
              (hasCompactSupport_finset_sum fun k _ => (hasCompactSupport_finset_sum fun i _ => hasCompactSupport_finset_sum fun j _ =>
                (hdv_supp j).mul_left).mul_left)
          · exact hint_of (continuous_finsetSum _ fun k _ => (hb_smooth k).continuous.mul
                (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
                  ((contDiff_partialDeriv (hA_smooth i j) k).continuous.mul (hdv_smooth i).continuous).mul (hdv_smooth j).continuous))
              (hasCompactSupport_finset_sum fun k _ => (hasCompactSupport_finset_sum fun i _ => hasCompactSupport_finset_sum fun j _ =>
                (hdv_supp j).mul_left).mul_left)
        have hLHS_eq : (∑ k : Fin 3, ∫ x, b k x *
            (2 * ∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v j x * partialDeriv (partialDeriv v k) i x)) =
            2 * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              ∫ x, b k x * partialDeriv (partialDeriv v k) i x * (A x i j * partialDeriv v j x) := by
          have hk2 : ∀ k : Fin 3,
              ∫ x, b k x * (2 * ∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v j x * partialDeriv (partialDeriv v k) i x) =
              2 * ∑ i : Fin 3, ∑ j : Fin 3,
                ∫ x, b k x * partialDeriv (partialDeriv v k) i x * (A x i j * partialDeriv v j x) := by
            intro k
            have hfun : (fun x => b k x * (2 * ∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v j x * partialDeriv (partialDeriv v k) i x)) =
                fun x => 2 * ∑ i : Fin 3, ∑ j : Fin 3, b k x * partialDeriv (partialDeriv v k) i x * (A x i j * partialDeriv v j x) := by
              funext x; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            rw [hfun, integral_const_mul]
            congr 1
            exact integral_sum2 fun i j =>
              hint_of (((hb_smooth k).continuous.mul (hd2v_smooth i k).continuous).mul
                  ((hA_smooth i j).continuous.mul (hdv_smooth j).continuous))
                ((hdv_supp j).mul_left.mul_left)
          simp_rw [hk2, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        linarith [hsum_k, hLHS_eq]
      rw [h1]
      simp_rw [hibp1]
      have hsplit_ijk : ∀ i j k : Fin 3,
          - ∫ x, (partialDeriv (b k) i x * partialDeriv v k x + b k x * partialDeriv (partialDeriv v k) i x) *
            (A x i j * partialDeriv v j x) =
          - (∫ x, A x i j * partialDeriv (b k) i x * partialDeriv v j x * partialDeriv v k x) -
          (∫ x, b k x * partialDeriv (partialDeriv v k) i x * (A x i j * partialDeriv v j x)) := by
        intro i j k
        have hfun : (fun x => (partialDeriv (b k) i x * partialDeriv v k x + b k x * partialDeriv (partialDeriv v k) i x) *
            (A x i j * partialDeriv v j x)) =
            fun x => A x i j * partialDeriv (b k) i x * partialDeriv v j x * partialDeriv v k x +
              b k x * partialDeriv (partialDeriv v k) i x * (A x i j * partialDeriv v j x) := by
          funext x; ring
        rw [hfun, integral_add]
        · ring
        · exact hint_of ((((hA_smooth i j).continuous.mul (contDiff_partialDeriv (hb_smooth k) i).continuous).mul
              (hdv_smooth j).continuous).mul (hdv_smooth k).continuous) (hdv_supp k).mul_left
        · exact hint_of (((hb_smooth k).continuous.mul (hd2v_smooth i k).continuous).mul
              ((hA_smooth i j).continuous.mul (hdv_smooth j).continuous)) ((hdv_supp j).mul_left.mul_left)
      simp_rw [hsplit_ijk, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      have hsum_int : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          ∫ x, A x i j * partialDeriv (b k) i x * partialDeriv v j x * partialDeriv v k x) =
          ∫ x, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            A x i j * partialDeriv (b k) i x * partialDeriv v j x * partialDeriv v k x :=
        (integral_sum3 fun i j k =>
          hint_of ((((hA_smooth i j).continuous.mul (contDiff_partialDeriv (hb_smooth k) i).continuous).mul
              (hdv_smooth j).continuous).mul (hdv_smooth k).continuous) (hdv_supp k).mul_left).symm
      rw [hsec, hsum_int]
      ring
    -- Subterm IVb: -2 * τ * ∫ Pv * (divb * v)
    have hIVb : ∫ x, Pv x * (divb x * v x) =
        -(∫ x, divb x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv v j x)) -
        (∫ x, v x * ∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v j x * partialDeriv divb i x) := by
      have h1 : ∫ x, Pv x * (divb x * v x) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ x, (divb x * v x) * partialDeriv (fun y => A y i j * partialDeriv v j y) i x := by
        have hfun : (fun x => Pv x * (divb x * v x)) =
            fun x => ∑ i : Fin 3, ∑ j : Fin 3,
              (divb x * v x) * partialDeriv (fun y => A y i j * partialDeriv v j y) i x := by
          funext x; dsimp only [Pv, divOp]; simp only [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
        rw [hfun]
        exact integral_sum2 fun i j =>
          hint_of ((hdivb_smooth.continuous.mul hv.continuous).mul
              (contDiff_partialDeriv ((hA_smooth i j).mul (hdv_smooth j)) i).continuous)
            (hv_supp.mul_left.mul_right)
      have hibp : ∀ i j : Fin 3,
          ∫ x, (divb x * v x) * partialDeriv (fun y => A y i j * partialDeriv v j y) i x =
          - ∫ x, (partialDeriv divb i x * v x + divb x * partialDeriv v i x) * (A x i j * partialDeriv v j x) := by
        intro i j
        rw [integral_mul_partialDeriv ((hdivb_smooth.mul hv).of_le (by simp))
          (((hA_smooth i j).mul (hdv_smooth j)).of_le (by simp)) (Or.inl hv_supp.mul_left) i]
        congr 1; congr 1; funext x
        rw [partialDeriv_mul (hdivb_smooth.differentiable (by simp) x) (hv.differentiable (by simp) x) i]
      rw [h1]
      simp_rw [hibp, Finset.sum_neg_distrib]
      have hpull : (∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, (partialDeriv divb i x * v x + divb x * partialDeriv v i x) * (A x i j * partialDeriv v j x)) =
          (∫ x, divb x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv v j x)) +
          (∫ x, v x * ∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v j x * partialDeriv divb i x) := by
        have hsum_l : (∑ i : Fin 3, ∑ j : Fin 3,
            ∫ x, (partialDeriv divb i x * v x + divb x * partialDeriv v i x) * (A x i j * partialDeriv v j x)) =
            ∫ x, ∑ i : Fin 3, ∑ j : Fin 3,
              (partialDeriv divb i x * v x + divb x * partialDeriv v i x) * (A x i j * partialDeriv v j x) :=
          (integral_sum2 fun i j =>
            hint_of ((((contDiff_partialDeriv hdivb_smooth i).continuous.mul hv.continuous).add
                (hdivb_smooth.continuous.mul (hdv_smooth i).continuous)).mul ((hA_smooth i j).continuous.mul (hdv_smooth j).continuous))
              ((hdv_supp j).mul_left.mul_left)).symm
        rw [hsum_l, ← integral_add]
        · congr 1; funext x
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        · exact hint_of (hdivb_smooth.continuous.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
              ((hA_smooth i j).continuous.mul (hdv_smooth i).continuous).mul (hdv_smooth j).continuous))
            ((hasCompactSupport_finset_sum fun i _ => hasCompactSupport_finset_sum fun j _ =>
              (hdv_supp j).mul_left).mul_left)
        · exact hint_of (hv.continuous.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
              ((hA_smooth i j).continuous.mul (hdv_smooth j).continuous).mul (contDiff_partialDeriv hdivb_smooth i).continuous))
            hv_supp.mul_right
      rw [hpull]; ring
    -- Combine IVa and IVb: 2 * ∫ Pv * B = -4*τ * IVa - 2*τ * IVb (divb * (∇v · A ∇v) cancels!)
    have hsplit_PvB : 2 * ∫ x, Pv x * B x =
        -4 * τ * (∫ x, Pv x * (∑ k : Fin 3, b k x * partialDeriv v k x)) -
        2 * τ * (∫ x, Pv x * (divb x * v x)) := by
      have hfun : (fun x => Pv x * B x) =
          fun x => (-2 * τ) * (Pv x * (∑ k : Fin 3, b k x * partialDeriv v k x)) -
            τ * (Pv x * (divb x * v x)) := by
        funext x; dsimp only [B]; ring
      rw [hfun, integral_sub]
      · rw [integral_const_mul, integral_const_mul]; ring
      · exact hint_of (continuous_const.mul (hPv_smooth.continuous.mul (continuous_finsetSum _ fun k _ =>
            (hb_smooth k).continuous.mul (hdv_smooth k).continuous))) (hPv_supp.mul_right.mul_left)
      · exact hint_of (continuous_const.mul (hPv_smooth.continuous.mul (hdivb_smooth.continuous.mul hv.continuous)))
          (hPv_supp.mul_right.mul_left)
    rw [hsplit_PvB, hIVa, hIVb]
    -- Split the (1/2) integral in hIVa
    have hsplit_div : (∫ x, (divb x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv v j x) +
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          b k x * partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x)) =
        (∫ x, divb x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv v j x)) +
        (∫ x, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          b k x * partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x) := by
      rw [integral_add]
      · exact hint_of (hdivb_smooth.continuous.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
            ((hA_smooth i j).continuous.mul (hdv_smooth i).continuous).mul (hdv_smooth j).continuous))
          ((hasCompactSupport_finset_sum fun i _ => hasCompactSupport_finset_sum fun j _ => (hdv_supp j).mul_left).mul_left)
      · exact hint_of (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
            (((hb_smooth k).continuous.mul (contDiff_partialDeriv (hA_smooth i j) k).continuous).mul
              (hdv_smooth i).continuous).mul (hdv_smooth j).continuous)
          (hasCompactSupport_finset_sum fun i _ => hasCompactSupport_finset_sum fun j _ =>
            hasCompactSupport_finset_sum fun k _ => (hdv_supp j).mul_left)
    have hsplit_rhs : (∫ x, (4 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          A x i j * partialDeriv (b k) i x * partialDeriv v j x * partialDeriv v k x) -
        2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          b k x * partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x))) =
        4 * (∫ x, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          A x i j * partialDeriv (b k) i x * partialDeriv v j x * partialDeriv v k x) -
        2 * (∫ x, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          b k x * partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x) := by
      rw [integral_sub]
      · rw [integral_const_mul, integral_const_mul]
      · exact hint_of (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
            continuous_finsetSum _ fun k _ => (((hA_smooth i j).continuous.mul
              (contDiff_partialDeriv (hb_smooth k) i).continuous).mul (hdv_smooth j).continuous).mul (hdv_smooth k).continuous))
          ((hasCompactSupport_finset_sum fun i _ => hasCompactSupport_finset_sum fun j _ =>
            hasCompactSupport_finset_sum fun k _ => (hdv_supp k).mul_left).mul_left)
      · exact hint_of (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
            continuous_finsetSum _ fun k _ => (((hb_smooth k).continuous.mul
              (contDiff_partialDeriv (hA_smooth i j) k).continuous).mul (hdv_smooth i).continuous).mul (hdv_smooth j).continuous))
          ((hasCompactSupport_finset_sum fun i _ => hasCompactSupport_finset_sum fun j _ =>
            hasCompactSupport_finset_sum fun k _ => (hdv_supp j).mul_left).mul_left)
    rw [hsplit_div, hsplit_rhs]; ring
  -- Now integrate hpt_le and assemble!
  have hPtau_smooth : ContDiff ℝ ∞ Ptau := by
    have : Ptau = fun x => S x + B x := funext hPtau_eq
    rw [this]; exact hS_smooth.add hB_smooth
  have hPtau_supp : HasCompactSupport Ptau := by
    have : Ptau = fun x => S x + B x := funext hPtau_eq
    rw [this]; exact hS_supp.add hB_supp
  have hLHS_int : Integrable (fun x =>
      2 * S x * B x + 2 * τ * α x * v x * S x - 2 * τ * α x * v x * B x -
        2 * τ ^ 2 * (α x) ^ 2 * (v x) ^ 2) volume :=
    hint_of ((((((continuous_const.mul hS_smooth.continuous).mul hB_smooth.continuous).add
      ((((continuous_const.mul hα.continuous).mul hv.continuous).mul hS_smooth.continuous))).sub
      ((((continuous_const.mul hα.continuous).mul hv.continuous).mul hB_smooth.continuous))).sub
      (((continuous_const.mul (hα.continuous.pow 2)).mul (hv.continuous.pow 2)))))
      ((((hS_supp.mul_left.mul_right).add (hv_supp.mul_left.mul_right)).sub
        (hv_supp.mul_left.mul_right)).sub ((hasCompactSupport_sq hv_supp).mul_left))
  have hle_int := integral_mono hLHS_int (hint_of (hPtau_smooth.continuous.pow 2) (hasCompactSupport_sq hPtau_supp)) hpt_le
  -- Express the integral of the LHS of hpt_le using hI_qB, hI_aB, hI_aPv, hI_PvB
  have hLHS_eq : (∫ x, (2 * S x * B x + 2 * τ * α x * v x * S x - 2 * τ * α x * v x * B x -
        2 * τ ^ 2 * (α x) ^ 2 * (v x) ^ 2)) =
      (τ ^ 3 * ∫ x, (2 * (∑ j : Fin 3, b j x * partialDeriv q j x) + 2 * α x * q x) * (v x) ^ 2) +
      (τ * ∫ x, (4 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          A x i j * partialDeriv (b k) i x * partialDeriv v j x * partialDeriv v k x) -
        2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          b k x * partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x) -
        2 * α x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv v j x))) +
      (2 * τ * ∫ x, v x * ∑ i : Fin 3, ∑ j : Fin 3,
        A x i j * partialDeriv v j x * partialDeriv (fun y => divb y - α y) i x) -
      (2 * τ ^ 2 * ∫ x, ((∑ j : Fin 3, b j x * partialDeriv α j x) + (α x) ^ 2) * (v x) ^ 2) := by
    have hsplit1 : (∫ x, (2 * S x * B x + 2 * τ * α x * v x * S x - 2 * τ * α x * v x * B x -
          2 * τ ^ 2 * (α x) ^ 2 * (v x) ^ 2)) =
        2 * (∫ x, Pv x * B x) + 2 * (∫ x, (τ ^ 2 * q x * v x) * B x) +
        2 * τ * (∫ x, α x * v x * Pv x) + 2 * τ ^ 3 * (∫ x, α x * q x * (v x) ^ 2) +
        (-2 * τ * ∫ x, α x * v x * B x) - 2 * τ ^ 2 * (∫ x, (α x) ^ 2 * (v x) ^ 2) := by
      have hfun : (fun x => 2 * S x * B x + 2 * τ * α x * v x * S x - 2 * τ * α x * v x * B x -
            2 * τ ^ 2 * (α x) ^ 2 * (v x) ^ 2) =
          fun x => (2 * (Pv x * B x) + 2 * ((τ ^ 2 * q x * v x) * B x)) +
            (2 * τ * (α x * v x * Pv x) + 2 * τ ^ 3 * (α x * q x * (v x) ^ 2)) +
            ((-2 * τ) * (α x * v x * B x) - 2 * τ ^ 2 * ((α x) ^ 2 * (v x) ^ 2)) := by
        funext x; dsimp only [S]; ring
      rw [hfun]
      have hi1 : Integrable (fun x => Pv x * B x) volume :=
        hint_of (hPv_smooth.continuous.mul hB_smooth.continuous) hPv_supp.mul_right
      have hi2 : Integrable (fun x => (τ ^ 2 * q x * v x) * B x) volume :=
        hint_of (((continuous_const.mul hq_smooth.continuous).mul hv.continuous).mul hB_smooth.continuous)
          (hv_supp.mul_left.mul_right)
      have hi3 : Integrable (fun x => α x * v x * Pv x) volume :=
        hint_of ((hα.continuous.mul hv.continuous).mul hPv_smooth.continuous) (hv_supp.mul_left.mul_right)
      have hi4 : Integrable (fun x => α x * q x * (v x) ^ 2) volume :=
        hint_of ((hα.continuous.mul hq_smooth.continuous).mul (hv.continuous.pow 2)) (hasCompactSupport_sq hv_supp).mul_left
      have hi5 : Integrable (fun x => α x * v x * B x) volume :=
        hint_of ((hα.continuous.mul hv.continuous).mul hB_smooth.continuous) (hv_supp.mul_left.mul_right)
      have hi6 : Integrable (fun x => (α x) ^ 2 * (v x) ^ 2) volume :=
        hint_of ((hα.continuous.pow 2).mul (hv.continuous.pow 2)) (hasCompactSupport_sq hv_supp).mul_left
      rw [integral_add]
      · rw [integral_add]
        · rw [integral_add]
          · rw [integral_add]
            · rw [integral_sub]
              · simp_rw [integral_const_mul]; ring
              · exact hi5.const_mul (-2 * τ)
              · exact hi6.const_mul (2 * τ ^ 2)
            · exact hi3.const_mul (2 * τ)
            · exact hi4.const_mul (2 * τ ^ 3)
          · exact hi1.const_mul 2
          · exact hi2.const_mul 2
        · exact (hi1.const_mul 2).add (hi2.const_mul 2)
        · exact (hi3.const_mul (2 * τ)).add (hi4.const_mul (2 * τ ^ 3))
      · exact ((hi1.const_mul 2).add (hi2.const_mul 2)).add ((hi3.const_mul (2 * τ)).add (hi4.const_mul (2 * τ ^ 3)))
      · exact (hi5.const_mul (-2 * τ)).sub (hi6.const_mul (2 * τ ^ 2))
    rw [hsplit1, hI_PvB, hI_qB, hI_aPv, hI_aB]
    -- Combine matching integrals on RHS!
    have hcomb1 : (∫ x, (2 * (∑ j : Fin 3, b j x * partialDeriv q j x) + 2 * α x * q x) * (v x) ^ 2) =
        2 * (∫ x, (∑ j : Fin 3, b j x * partialDeriv q j x) * (v x) ^ 2) +
        2 * ∫ x, α x * q x * (v x) ^ 2 := by
      have hfun : (fun x => (2 * (∑ j : Fin 3, b j x * partialDeriv q j x) + 2 * α x * q x) * (v x) ^ 2) =
          fun x => 2 * ((∑ j : Fin 3, b j x * partialDeriv q j x) * (v x) ^ 2) + 2 * (α x * q x * (v x) ^ 2) := by
        funext x; ring
      rw [hfun, integral_add]
      · rw [integral_const_mul, integral_const_mul]
      · exact hint_of (continuous_const.mul ((continuous_finsetSum _ fun j _ => (hb_smooth j).continuous.mul (contDiff_partialDeriv hq_smooth j).continuous).mul
            (hv.continuous.pow 2))) ((hasCompactSupport_sq hv_supp).mul_left.mul_left)
      · exact hint_of (continuous_const.mul ((hα.continuous.mul hq_smooth.continuous).mul (hv.continuous.pow 2)))
          ((hasCompactSupport_sq hv_supp).mul_left.mul_left)
    have hcomb2 : (∫ x, (4 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            A x i j * partialDeriv (b k) i x * partialDeriv v j x * partialDeriv v k x) -
          2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            b k x * partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x) -
          2 * α x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv v j x))) =
        (∫ x, (4 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            A x i j * partialDeriv (b k) i x * partialDeriv v j x * partialDeriv v k x) -
          2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            b k x * partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x))) -
        2 * ∫ x, α x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv v j x) := by
      have hfun : (fun x => 4 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            A x i j * partialDeriv (b k) i x * partialDeriv v j x * partialDeriv v k x) -
          2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            b k x * partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x) -
          2 * α x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv v j x)) =
          fun x => (4 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            A x i j * partialDeriv (b k) i x * partialDeriv v j x * partialDeriv v k x) -
          2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            b k x * partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x)) -
          2 * (α x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv v j x)) := by
        funext x; ring
      rw [hfun, integral_sub]
      · rw [integral_const_mul]
      · exact hint_of ((continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
            continuous_finsetSum _ fun k _ => (((hA_smooth i j).continuous.mul
              (contDiff_partialDeriv (hb_smooth k) i).continuous).mul (hdv_smooth j).continuous).mul (hdv_smooth k).continuous)).sub
          (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
            continuous_finsetSum _ fun k _ => (((hb_smooth k).continuous.mul
              (contDiff_partialDeriv (hA_smooth i j) k).continuous).mul (hdv_smooth i).continuous).mul (hdv_smooth j).continuous)))
          (((hasCompactSupport_finset_sum fun i _ => hasCompactSupport_finset_sum fun j _ =>
              hasCompactSupport_finset_sum fun k _ => (hdv_supp k).mul_left).mul_left).sub
            ((hasCompactSupport_finset_sum fun i _ => hasCompactSupport_finset_sum fun j _ =>
              hasCompactSupport_finset_sum fun k _ => (hdv_supp j).mul_left).mul_left))
      · exact hint_of (continuous_const.mul (hα.continuous.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
            ((hA_smooth i j).continuous.mul (hdv_smooth i).continuous).mul (hdv_smooth j).continuous)))
          (((hasCompactSupport_finset_sum fun i _ => hasCompactSupport_finset_sum fun j _ =>
            (hdv_supp j).mul_left).mul_left).mul_left)
    have hcomb3 : (∫ x, v x * ∑ i : Fin 3, ∑ j : Fin 3,
          A x i j * partialDeriv v j x * partialDeriv (fun y => divb y - α y) i x) =
        (∫ x, v x * ∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v j x * partialDeriv divb i x) -
        (∫ x, v x * ∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v j x * partialDeriv α i x) := by
      have hfun : (fun x => v x * ∑ i : Fin 3, ∑ j : Fin 3,
            A x i j * partialDeriv v j x * partialDeriv (fun y => divb y - α y) i x) =
          fun x => v x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v j x * partialDeriv divb i x) -
            v x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v j x * partialDeriv α i x) := by
        funext x
        have hpd : ∀ i : Fin 3, partialDeriv (fun y => divb y - α y) i x =
            partialDeriv divb i x - partialDeriv α i x := fun i =>
          partialDeriv_sub (hdivb_smooth.differentiable (by simp) x) (hα.differentiable (by simp) x) i
        simp_rw [hpd, mul_sub, Finset.sum_sub_distrib, mul_sub]
      rw [hfun, integral_sub]
      · exact hint_of (hv.continuous.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
            ((hA_smooth i j).continuous.mul (hdv_smooth j).continuous).mul (contDiff_partialDeriv hdivb_smooth i).continuous))
          hv_supp.mul_right
      · exact hint_of (hv.continuous.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
            ((hA_smooth i j).continuous.mul (hdv_smooth j).continuous).mul (contDiff_partialDeriv hα i).continuous))
          hv_supp.mul_right
    have hcomb4 : (∫ x, ((∑ j : Fin 3, b j x * partialDeriv α j x) + (α x) ^ 2) * (v x) ^ 2) =
        (∫ x, (∑ j : Fin 3, b j x * partialDeriv α j x) * (v x) ^ 2) +
        (∫ x, (α x) ^ 2 * (v x) ^ 2) := by
      have hfun : (fun x => ((∑ j : Fin 3, b j x * partialDeriv α j x) + (α x) ^ 2) * (v x) ^ 2) =
          fun x => (∑ j : Fin 3, b j x * partialDeriv α j x) * (v x) ^ 2 + (α x) ^ 2 * (v x) ^ 2 := by
        funext x; ring
      rw [hfun, integral_add]
      · exact hint_of ((continuous_finsetSum _ fun j _ => (hb_smooth j).continuous.mul (contDiff_partialDeriv hα j).continuous).mul
            (hv.continuous.pow 2)) (hasCompactSupport_sq hv_supp).mul_left
      · exact hint_of ((hα.continuous.pow 2).mul (hv.continuous.pow 2)) (hasCompactSupport_sq hv_supp).mul_left
    rw [hcomb1, hcomb2, hcomb3, hcomb4]; ring
  simpa [hLHS_eq] using hle_int

lemma young_aux (c M a b : ℝ) (hc : 0 < c) :
    2 * |a| * (M * |b|) ≤ c * b ^ 2 + (2 * M ^ 2 / c) * a ^ 2 := by
  have h1 : 0 ≤ (c * |b| - M * |a|) ^ 2 := sq_nonneg _
  have hs1 : |b| ^ 2 = b ^ 2 := sq_abs b
  have hs2 : |a| ^ 2 = a ^ 2 := sq_abs a
  have hexp : (c * |b| - M * |a|) ^ 2 =
      c ^ 2 * b ^ 2 - 2 * c * |a| * (M * |b|) + M ^ 2 * a ^ 2 := by
    rw [← hs1, ← hs2]; ring
  have h2 : 0 ≤ M ^ 2 * a ^ 2 := by positivity
  have h3 : (2 * |a| * (M * |b|)) * c ≤ c ^ 2 * b ^ 2 + 2 * M ^ 2 * a ^ 2 := by linarith
  have hdiv : (c ^ 2 * b ^ 2 + 2 * M ^ 2 * a ^ 2) / c = c * b ^ 2 + (2 * M ^ 2 / c) * a ^ 2 := by
    field_simp [hc.ne']
  rw [← hdiv, le_div_iff₀ hc]
  exact h3

set_option maxHeartbeats 800000 in
lemma carleman_annulus {A : Space → Fin 3 → Fin 3 → ℝ}
    (hA_smooth : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j))
    (hA_symm : ∀ x i j, A x i j = A x j i)
    {cA : ℝ} (hcA : 0 < cA)
    (hA_ell : ∀ x (v : Space), cA * normSq v ≤ ∑ i : Fin 3, ∑ j : Fin 3, A x i j * v i * v j)
    (x₀ : Space) {r₀ r₂ : ℝ} (hr₀ : 0 < r₀) (hr₀₂ : r₀ < r₂) :
    ∃ (lam c₁ τ₀ : ℝ), 1 ≤ lam ∧ 0 < c₁ ∧ 1 ≤ τ₀ ∧
      ∀ (τ : ℝ), τ₀ ≤ τ →
      ∀ (u : Space → ℝ), ContDiff ℝ ∞ u → HasCompactSupport u →
        (∀ x, u x ≠ 0 → r₀ ^ 2 ≤ normSq (x - x₀) ∧ normSq (x - x₀) ≤ r₂ ^ 2) →
        c₁ * τ ^ 3 * ∫ x, (Real.exp (τ * Real.exp (lam * (-normSq (x - x₀)))) * u x) ^ 2 ≤
          ∫ x, (Real.exp (τ * Real.exp (lam * (-normSq (x - x₀)))) * divOp A u x) ^ 2 := by
  let K_ann : Set Space := {x | r₀ ^ 2 ≤ normSq (x - x₀) ∧ normSq (x - x₀) ≤ r₂ ^ 2}
  have hK_ann_compact : IsCompact K_ann := by
    have hcl : IsClosed K_ann :=
      (isClosed_le continuous_const (continuous_normSq.comp (continuous_id.sub continuous_const))).inter
        (isClosed_le (continuous_normSq.comp (continuous_id.sub continuous_const)) continuous_const)
    have hbdd : Bornology.IsBounded K_ann := by
      rw [Metric.isBounded_iff_subset_closedBall x₀]
      refine ⟨r₂, fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 := norm_sq_le_normSq (x - x₀)
      have h2 := hx.2
      nlinarith [norm_nonneg (x - x₀)]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbdd
  let ψ : Space → ℝ := fun x => -normSq (x - x₀)
  have hψ_smooth : ContDiff ℝ ∞ ψ := (contDiff_normSq.comp (contDiff_id.sub contDiff_const)).neg
  have hdψ : ∀ x i, partialDeriv ψ i x = -2 * (x i - x₀ i) := by
    intro x i
    have hfun : ψ = fun y => ∑ j : Fin 3, -((y j - x₀ j) ^ 2) := by
      funext y; simp [ψ, normSq, Finset.sum_neg_distrib]
    rw [hfun, partialDeriv_sum Finset.univ (fun j _ =>
      ((((contDiff_apply ℝ ℝ j (n := 1)).sub contDiff_const).pow 2).neg).differentiable one_ne_zero x) i]
    have hterm : ∀ j : Fin 3, partialDeriv (fun y => -((y j - x₀ j) ^ 2)) i x =
        if j = i then -2 * (x i - x₀ i) else 0 := by
      intro j
      have h1 : HasFDerivAt (fun y : Space => -((y j - x₀ j) ^ 2))
          ((-2 * (x j - x₀ j)) • ContinuousLinearMap.proj (R := ℝ) j) x := by
        have hp : HasFDerivAt (fun y : Space => y j - x₀ j)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) x :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt.sub_const (x₀ j)
        have hsq := (hp.mul hp).neg
        have hfeq : (fun y : Space => -((y j - x₀ j) ^ 2)) =
            -((fun y : Space => y j - x₀ j) * (fun y : Space => y j - x₀ j)) := by
          funext y; simp [sq]
        have hdeq : (-2 * (x j - x₀ j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j =
            -((x j - x₀ j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j +
              (x j - x₀ j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) := by
          ext v; simp; ring
        rw [hfeq, hdeq]
        exact hsq
      unfold partialDeriv
      rw [h1.fderiv]
      simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Pi.single_apply]
      split_ifs with h
      · subst h; ring
      · simp
    simp_rw [hterm]
    simp
  let b0 : Fin 3 → Space → ℝ := fun j x => ∑ i : Fin 3, A x i j * partialDeriv ψ i x
  let q0 : Space → ℝ := fun x => ∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv ψ i x * partialDeriv ψ j x
  have hb0_smooth : ∀ j, ContDiff ℝ ∞ (b0 j) := fun j =>
    ContDiff.sum fun i _ => (hA_smooth i j).mul (contDiff_partialDeriv hψ_smooth i)
  have hq0_smooth : ContDiff ℝ ∞ q0 :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      ((hA_smooth i j).mul (contDiff_partialDeriv hψ_smooth i)).mul (contDiff_partialDeriv hψ_smooth j)
  -- Lower bound on q0 on K_ann: q0 x ≥ 4 * cA * r₀^2 =: c0 > 0
  set c0 := 4 * cA * r₀ ^ 2
  have hc0 : 0 < c0 := by positivity
  have hq0_ge : ∀ x ∈ K_ann, c0 ≤ q0 x := by
    intro x hx
    have h1 := hA_ell x (fun i => partialDeriv ψ i x)
    have hns : normSq (fun i => partialDeriv ψ i x) = 4 * normSq (x - x₀) := by
      simp only [normSq, hdψ, Pi.sub_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hns] at h1
    nlinarith [hx.1]
  -- Bound |∑ b0_j * ∂_j q0| ≤ M1 on K_ann
  have hM1_ex : ∃ M1 : ℝ, 0 ≤ M1 ∧ ∀ x ∈ K_ann, |∑ j : Fin 3, b0 j x * partialDeriv q0 j x| ≤ M1 := by
    have hc : Continuous (fun x => ∑ j : Fin 3, b0 j x * partialDeriv q0 j x) :=
      continuous_finsetSum _ fun j _ => (hb0_smooth j).continuous.mul (contDiff_partialDeriv hq0_smooth j).continuous
    rcases hK_ann_compact.exists_bound_of_continuousOn hc.continuousOn with ⟨M, hM⟩
    exact ⟨max M 0, le_max_right _ _, fun x hx => le_trans (by simpa [Real.norm_eq_abs] using hM x hx) (le_max_left _ _)⟩
  rcases hM1_ex with ⟨M1, hM1_nn, hM1⟩
  -- Bound for the O(lam) gradient terms on K_ann:
  -- |4 * ∑ A_{ij} ∂_i b0_k w_j w_k - 2 * ∑ b0_k ∂_k A_{ij} w_i w_j| ≤ M2 * normSq w
  have hM2_ex : ∃ M2 : ℝ, 0 ≤ M2 ∧ ∀ x ∈ K_ann, ∀ w : Space,
      |4 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, A x i j * partialDeriv (b0 k) i x * w j * w k) -
        2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, b0 k x * partialDeriv (fun y => A y i j) k x * w i * w j)| ≤
      M2 * normSq w := by
    have hbdd_c : ∀ i j k : Fin 3, ∃ C : ℝ, 0 ≤ C ∧
        ∀ x ∈ K_ann, |A x i j * partialDeriv (b0 k) i x| ≤ C ∧
          |b0 k x * partialDeriv (fun y => A y i j) k x| ≤ C := by
      intro i j k
      have hc1 : Continuous (fun x => A x i j * partialDeriv (b0 k) i x) :=
        (hA_smooth i j).continuous.mul (contDiff_partialDeriv (hb0_smooth k) i).continuous
      have hc2 : Continuous (fun x => b0 k x * partialDeriv (fun y => A y i j) k x) :=
        (hb0_smooth k).continuous.mul (contDiff_partialDeriv (hA_smooth i j) k).continuous
      rcases hK_ann_compact.exists_bound_of_continuousOn hc1.continuousOn with ⟨C1, hC1⟩
      rcases hK_ann_compact.exists_bound_of_continuousOn hc2.continuousOn with ⟨C2, hC2⟩
      exact ⟨max 0 (max C1 C2), le_max_left _ _, fun x hx =>
        ⟨le_trans (by simpa [Real.norm_eq_abs] using hC1 x hx) (le_trans (le_max_left _ _) (le_max_right _ _)),
         le_trans (by simpa [Real.norm_eq_abs] using hC2 x hx) (le_trans (le_max_right _ _) (le_max_right _ _))⟩⟩
    choose C hC_nn hC using hbdd_c
    refine ⟨6 * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, C i j k,
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hC_nn i j k),
      fun x hx w => ?_⟩
    have hww : ∀ a b : Fin 3, |w a * w b| ≤ normSq w := fun a b => by
      rw [abs_mul]
      have ha : |w a| ^ 2 ≤ normSq w := by rw [sq_abs]; exact sq_le_normSq w a
      have hb : |w b| ^ 2 ≤ normSq w := by rw [sq_abs]; exact sq_le_normSq w b
      nlinarith [sq_nonneg (|w a| - |w b|)]
    have h1 : |∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, A x i j * partialDeriv (b0 k) i x * w j * w k| ≤
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, C i j k) * normSq w := by
      calc |∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, A x i j * partialDeriv (b0 k) i x * w j * w k|
          ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, |A x i j * partialDeriv (b0 k) i x * w j * w k| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, C i j k * normSq w := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
            rw [show A x i j * partialDeriv (b0 k) i x * w j * w k =
              (A x i j * partialDeriv (b0 k) i x) * (w j * w k) by ring, abs_mul]
            exact mul_le_mul (hC i j k x hx).1 (hww j k) (abs_nonneg _) (hC_nn i j k)
        _ = (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, C i j k) * normSq w := by
            simp only [Finset.sum_mul]
    have h2 : |∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, b0 k x * partialDeriv (fun y => A y i j) k x * w i * w j| ≤
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, C i j k) * normSq w := by
      calc |∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, b0 k x * partialDeriv (fun y => A y i j) k x * w i * w j|
          ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, |b0 k x * partialDeriv (fun y => A y i j) k x * w i * w j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, C i j k * normSq w := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
            rw [show b0 k x * partialDeriv (fun y => A y i j) k x * w i * w j =
              (b0 k x * partialDeriv (fun y => A y i j) k x) * (w i * w j) by ring, abs_mul]
            exact mul_le_mul (hC i j k x hx).2 (hww i j) (abs_nonneg _) (hC_nn i j k)
        _ = (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, C i j k) * normSq w := by
            simp only [Finset.sum_mul]
    calc |4 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, A x i j * partialDeriv (b0 k) i x * w j * w k) -
          2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, b0 k x * partialDeriv (fun y => A y i j) k x * w i * w j)|
        ≤ |4 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, A x i j * partialDeriv (b0 k) i x * w j * w k)| +
          |2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, b0 k x * partialDeriv (fun y => A y i j) k x * w i * w j)| :=
          abs_sub _ _
      _ = 4 * |∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, A x i j * partialDeriv (b0 k) i x * w j * w k| +
          2 * |∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, b0 k x * partialDeriv (fun y => A y i j) k x * w i * w j| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ _ := by linarith
  rcases hM2_ex with ⟨M2, hM2_nn, hM2⟩
  -- Choose lam large enough!
  set lam := max 1 (max (2 * M1 / c0 ^ 2) (2 * M2 / (c0 * cA)))
  have hlam1 : 1 ≤ lam := le_max_left _ _
  have hlam_pos : 0 < lam := by linarith
  have hlam_M1 : 2 * M1 ≤ lam * c0 ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hc0)).mp (le_trans (le_max_left _ _) (le_max_right _ _))
  have hlam_M2 : 2 * M2 ≤ lam * c0 * cA := by
    have h : 2 * M2 ≤ lam * (c0 * cA) :=
      (div_le_iff₀ (mul_pos hc0 hcA)).mp (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith
  -- Fix φ, b, divb, q, α for this lam!
  let φ : Space → ℝ := fun x => Real.exp (lam * ψ x)
  have hφ_smooth : ContDiff ℝ ∞ φ := Real.contDiff_exp.comp (contDiff_const.mul hψ_smooth)
  have hφ_pos : ∀ x, 0 < φ x := fun x => Real.exp_pos _
  set φMin := Real.exp (-lam * r₂ ^ 2)
  have hφMin_pos : 0 < φMin := Real.exp_pos _
  have hφ_ge : ∀ x ∈ K_ann, φMin ≤ φ x := fun x hx => by
    apply Real.exp_le_exp.mpr
    dsimp only [ψ]
    nlinarith [hx.2]
  have hdφ : ∀ x i, partialDeriv φ i x = lam * φ x * partialDeriv ψ i x := fun x i => by
    dsimp only [φ]
    rw [partialDeriv_exp ((contDiff_const.mul hψ_smooth).differentiable (by simp) x),
      partialDeriv_const_mul lam (hψ_smooth.differentiable (by simp) x) i]
    ring
  let b : Fin 3 → Space → ℝ := fun j x => ∑ i : Fin 3, A x i j * partialDeriv φ i x
  let divb : Space → ℝ := fun x => ∑ j : Fin 3, partialDeriv (b j) j x
  let q : Space → ℝ := fun x => ∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv φ i x * partialDeriv φ j x
  let α : Space → ℝ := fun x => -(1 / 2) * lam ^ 2 * φ x * q0 x
  have hb_eq : ∀ j x, b j x = lam * φ x * b0 j x := fun j x => by
    dsimp only [b, b0]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [hdφ x i]; ring
  have hq_eq : ∀ x, q x = lam ^ 2 * (φ x) ^ 2 * q0 x := fun x => by
    dsimp only [q, q0]; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hdφ x i, hdφ x j]; ring
  have hb_smooth : ∀ j, ContDiff ℝ ∞ (b j) := fun j =>
    ContDiff.sum fun i _ => (hA_smooth i j).mul (contDiff_partialDeriv hφ_smooth i)
  have hdivb_smooth : ContDiff ℝ ∞ divb :=
    ContDiff.sum fun j _ => contDiff_partialDeriv (hb_smooth j) j
  have hα_smooth : ContDiff ℝ ∞ α :=
    ((contDiff_const.mul hφ_smooth).mul hq0_smooth)
  -- Bound the fixed-lam lower-order terms on K_ann
  have hM3_ex : ∃ M3 : ℝ, 0 ≤ M3 ∧ ∀ x ∈ K_ann, ∀ j : Fin 3,
      |∑ i : Fin 3, A x i j * partialDeriv (fun y => divb y - α y) i x| ≤ M3 := by
    have h1 : ∀ j : Fin 3, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K_ann,
        |∑ i : Fin 3, A x i j * partialDeriv (fun y => divb y - α y) i x| ≤ M := fun j => by
      have hc : Continuous (fun x => ∑ i : Fin 3, A x i j * partialDeriv (fun y => divb y - α y) i x) :=
        continuous_finsetSum _ fun i _ =>
          (hA_smooth i j).continuous.mul (contDiff_partialDeriv (hdivb_smooth.sub hα_smooth) i).continuous
      rcases hK_ann_compact.exists_bound_of_continuousOn hc.continuousOn with ⟨M, hM⟩
      exact ⟨max M 0, le_max_right _ _, fun x hx => le_trans (by simpa [Real.norm_eq_abs] using hM x hx) (le_max_left _ _)⟩
    choose M hM_nn hM using h1
    refine ⟨∑ j : Fin 3, M j, Finset.sum_nonneg fun j _ => hM_nn j, fun x hx j =>
      le_trans (hM j x hx) (Finset.single_le_sum (fun k _ => hM_nn k) (Finset.mem_univ j))⟩
  rcases hM3_ex with ⟨M3, hM3_nn, hM3⟩
  have hM4_ex : ∃ M4 : ℝ, 0 ≤ M4 ∧ ∀ x ∈ K_ann,
      |(∑ j : Fin 3, b j x * partialDeriv α j x) + (α x) ^ 2| ≤ M4 := by
    have hc : Continuous (fun x => (∑ j : Fin 3, b j x * partialDeriv α j x) + (α x) ^ 2) :=
      (continuous_finsetSum _ fun j _ => (hb_smooth j).continuous.mul (contDiff_partialDeriv hα_smooth j).continuous).add
        (hα_smooth.continuous.pow 2)
    rcases hK_ann_compact.exists_bound_of_continuousOn hc.continuousOn with ⟨M, hM⟩
    exact ⟨max M 0, le_max_right _ _, fun x hx => le_trans (by simpa [Real.norm_eq_abs] using hM x hx) (le_max_left _ _)⟩
  rcases hM4_ex with ⟨M4, hM4_nn, hM4⟩
  -- Constants for final Carleman bound
  set cLead := (1 / 2) * lam ^ 4 * φMin ^ 3 * c0 ^ 2
  have hcLead : 0 < cLead := by positivity
  set cGrad := (1 / 2) * lam ^ 2 * φMin * c0 * cA
  have hcGrad : 0 < cGrad := by positivity
  set M5 := 6 * M3 ^ 2 / cGrad + 2 * M4
  have hM5_nn : 0 ≤ M5 := by positivity
  set τ₀ := max 1 (2 * M5 / cLead + 1)
  have hτ₀1 : 1 ≤ τ₀ := le_max_left _ _
  refine ⟨lam, cLead / 2, τ₀, hlam1, half_pos hcLead, hτ₀1, ?_⟩
  intro τ hτ u hu hu_supp hu_ann
  have hτ_pos : 0 < τ := by linarith
  have hτ1 : 1 ≤ τ := le_trans hτ₀1 hτ
  let v : Space → ℝ := fun x => Real.exp (τ * φ x) * u x
  have hv_smooth : ContDiff ℝ ∞ v := (Real.contDiff_exp.comp (contDiff_const.mul hφ_smooth)).mul hu
  have hv_supp : HasCompactSupport v := hu_supp.mul_left
  have hv_ann : ∀ x, x ∉ K_ann → v x = 0 := fun x hx => by
    have hu0 : u x = 0 := by
      by_contra hne; exact hx (hu_ann x hne)
    simp [v, hu0]
  have hdv_ann : ∀ x, x ∉ K_ann → ∀ i : Fin 3, partialDeriv v i x = 0 := fun x hx i => by
    have hopen_compl : IsOpen K_annᶜ := hK_ann_compact.isClosed.isOpen_compl
    have hev : v =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (hopen_compl.mem_nhds hx) hv_ann
    unfold partialDeriv; rw [hev.fderiv_eq]; simp
  have hv_back : (fun y => Real.exp (-τ * φ y) * v y) = u := by
    funext y; dsimp only [v]
    rw [← mul_assoc, ← Real.exp_add]
    simp
  have hibp := carleman_ibp hA_smooth hA_symm hφ_smooth hα_smooth τ hv_smooth hv_supp
  dsimp only at hibp
  rw [hv_back] at hibp
  -- Pointwise lower bounds on each of the 4 integrals in hibp!
  -- 1. Coefficient of τ^3 * v^2 ≥ cLead on K_ann
  have hpt1 : ∀ x, cLead * (v x) ^ 2 ≤ (2 * (∑ j : Fin 3, b j x * partialDeriv q j x) + 2 * α x * q x) * (v x) ^ 2 := by
    intro x
    by_cases hx : x ∈ K_ann
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hdq : ∀ j : Fin 3, partialDeriv q j x =
          2 * lam ^ 3 * (φ x) ^ 2 * q0 x * partialDeriv ψ j x +
          lam ^ 2 * (φ x) ^ 2 * partialDeriv q0 j x := by
        intro j
        have hfun : q = fun y => (lam ^ 2 * (φ y) ^ 2) * q0 y := funext hq_eq
        rw [hfun, partialDeriv_mul ((contDiff_const.mul (hφ_smooth.pow 2)).differentiable (by simp) x)
            (hq0_smooth.differentiable (by simp) x) j]
        have hdφ2 : partialDeriv (fun y => lam ^ 2 * (φ y) ^ 2) j x =
            2 * lam ^ 3 * (φ x) ^ 2 * partialDeriv ψ j x := by
          have : (fun y => lam ^ 2 * (φ y) ^ 2) = fun y => lam ^ 2 * (φ y * φ y) := by funext y; ring
          rw [this, partialDeriv_const_mul (lam ^ 2) ((hφ_smooth.mul hφ_smooth).differentiable (by simp) x) j,
            partialDeriv_mul (hφ_smooth.differentiable (by simp) x) (hφ_smooth.differentiable (by simp) x) j,
            hdφ x j]
          ring
        rw [hdφ2]; ring
      have hsum_bq : (∑ j : Fin 3, b j x * partialDeriv q j x) =
          2 * lam ^ 4 * (φ x) ^ 3 * (q0 x) ^ 2 +
          lam ^ 3 * (φ x) ^ 3 * (∑ j : Fin 3, b0 j x * partialDeriv q0 j x) := by
        simp_rw [hb_eq, hdq]
        have hq0_b0 : (∑ j : Fin 3, b0 j x * partialDeriv ψ j x) = q0 x := by
          dsimp only [b0, q0]
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
        calc (∑ j : Fin 3, lam * φ x * b0 j x *
              (2 * lam ^ 3 * (φ x) ^ 2 * q0 x * partialDeriv ψ j x +
                lam ^ 2 * (φ x) ^ 2 * partialDeriv q0 j x))
            = (2 * lam ^ 4 * (φ x) ^ 3 * q0 x) * (∑ j : Fin 3, b0 j x * partialDeriv ψ j x) +
              (lam ^ 3 * (φ x) ^ 3) * (∑ j : Fin 3, b0 j x * partialDeriv q0 j x) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ = _ := by rw [hq0_b0]; ring
      have h2aq : 2 * α x * q x = - lam ^ 4 * (φ x) ^ 3 * (q0 x) ^ 2 := by
        rw [hq_eq x]; dsimp only [α]; ring
      rw [hsum_bq, h2aq]
      have hcomb : 2 * (2 * lam ^ 4 * (φ x) ^ 3 * (q0 x) ^ 2 +
          lam ^ 3 * (φ x) ^ 3 * (∑ j : Fin 3, b0 j x * partialDeriv q0 j x)) +
          -lam ^ 4 * (φ x) ^ 3 * (q0 x) ^ 2 =
          lam ^ 3 * (φ x) ^ 3 * (3 * lam * (q0 x) ^ 2 + 2 * ∑ j : Fin 3, b0 j x * partialDeriv q0 j x) := by ring
      rw [hcomb]
      have hq0_ge_x : c0 ≤ q0 x := hq0_ge x hx
      have hM1_x : -M1 ≤ ∑ j : Fin 3, b0 j x * partialDeriv q0 j x := (abs_le.mp (hM1 x hx)).1
      have hinner_ge : (1 / 2) * lam * c0 ^ 2 ≤ 3 * lam * (q0 x) ^ 2 + 2 * ∑ j : Fin 3, b0 j x * partialDeriv q0 j x := by
        have hsq : c0 ^ 2 ≤ (q0 x) ^ 2 := by nlinarith
        nlinarith [hlam_M1]
      have hφ3 : φMin ^ 3 ≤ (φ x) ^ 3 := pow_le_pow_left₀ hφMin_pos.le (hφ_ge x hx) 3
      calc cLead = lam ^ 3 * φMin ^ 3 * ((1 / 2) * lam * c0 ^ 2) := by dsimp only [cLead]; ring
        _ ≤ lam ^ 3 * (φ x) ^ 3 * (3 * lam * (q0 x) ^ 2 + 2 * ∑ j : Fin 3, b0 j x * partialDeriv q0 j x) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hφ3 (by positivity)) hinner_ge (by positivity) (by positivity)
    · simp [hv_ann x hx]
  -- 2. Gradient term ≥ cGrad * normSq (∇v)
  have hpt2 : ∀ x, cGrad * normSq (fun i => partialDeriv v i x) ≤
      4 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          A x i j * partialDeriv (b k) i x * partialDeriv v j x * partialDeriv v k x) -
        2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          b k x * partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x) -
        2 * α x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv v j x) := by
    intro x
    by_cases hx : x ∈ K_ann
    · let w : Space := fun i => partialDeriv v i x
      have hdb : ∀ k i : Fin 3, partialDeriv (b k) i x =
          lam ^ 2 * φ x * partialDeriv ψ i x * b0 k x + lam * φ x * partialDeriv (b0 k) i x := by
        intro k i
        have hfun : b k = fun y => (lam * φ y) * b0 k y := funext (hb_eq k)
        rw [hfun, partialDeriv_mul ((contDiff_const.mul hφ_smooth).differentiable (by simp) x)
            ((hb0_smooth k).differentiable (by simp) x) i,
          partialDeriv_const_mul lam (hφ_smooth.differentiable (by simp) x) i, hdφ x i]
        ring
      have hlead_sq : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          A x i j * (lam ^ 2 * φ x * partialDeriv ψ i x * b0 k x) * w j * w k) =
          lam ^ 2 * φ x * (∑ j : Fin 3, b0 j x * w j) ^ 2 := by
        rw [sq (∑ j : Fin 3, b0 j x * w j), Finset.sum_mul]
        simp only [Finset.mul_sum]
        have h1 : ∀ j : Fin 3, b0 j x = ∑ i : Fin 3, A x i j * partialDeriv ψ i x := fun _ => rfl
        have hswap : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            A x i j * (lam ^ 2 * φ x * partialDeriv ψ i x * b0 k x) * w j * w k) =
            ∑ j : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3,
              A x i j * (lam ^ 2 * φ x * partialDeriv ψ i x * b0 k x) * w j * w k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        rw [hswap]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [h1 j, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hsplit_4 : 4 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            A x i j * partialDeriv (b k) i x * w j * w k) -
          2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            b k x * partialDeriv (fun y => A y i j) k x * w i * w j) =
          4 * lam ^ 2 * φ x * (∑ j : Fin 3, b0 j x * w j) ^ 2 +
          lam * φ x * (4 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, A x i j * partialDeriv (b0 k) i x * w j * w k) -
            2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, b0 k x * partialDeriv (fun y => A y i j) k x * w i * w j)) := by
        simp_rw [hdb, hb_eq]
        have hA_sum : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            A x i j * (lam ^ 2 * φ x * partialDeriv ψ i x * b0 k x + lam * φ x * partialDeriv (b0 k) i x) * w j * w k) =
            lam ^ 2 * φ x * (∑ j : Fin 3, b0 j x * w j) ^ 2 +
            lam * φ x * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, A x i j * partialDeriv (b0 k) i x * w j * w k) := by
          rw [← hlead_sq]
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => by ring
        have hB_sum : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            lam * φ x * b0 k x * partialDeriv (fun y => A y i j) k x * w i * w j) =
            lam * φ x * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              b0 k x * partialDeriv (fun y => A y i j) k x * w i * w j) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => by ring
        rw [hA_sum, hB_sum]; ring
      change cGrad * normSq w ≤ _
      rw [hsplit_4]
      have hα_term : 2 * α x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * w i * w j) =
          -(lam ^ 2 * φ x * q0 x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * w i * w j)) := by
        dsimp only [α]; ring
      rw [hα_term, sub_neg_eq_add]
      have hell : c0 * cA * normSq w ≤ q0 x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * w i * w j) := by
        have h1 := hA_ell x w
        have h2 := hq0_ge x hx
        calc c0 * cA * normSq w = c0 * (cA * normSq w) := by ring
          _ ≤ q0 x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * w i * w j) :=
            mul_le_mul h2 h1 (mul_nonneg hcA.le (normSq_nonneg w)) (le_trans hc0.le h2)
      have hM2_x := (abs_le.mp (hM2 x hx w)).1
      have hsq_nn : 0 ≤ 4 * lam ^ 2 * φ x * (∑ j : Fin 3, b0 j x * w j) ^ 2 := by
        have := hφ_pos x; positivity
      have hcomb_ge : (1 / 2) * lam ^ 2 * φ x * c0 * cA * normSq w ≤
          lam ^ 2 * φ x * q0 x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * w i * w j) +
          lam * φ x * (4 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, A x i j * partialDeriv (b0 k) i x * w j * w k) -
            2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, b0 k x * partialDeriv (fun y => A y i j) k x * w i * w j)) := by
        have hφp := hφ_pos x
        have h1 : lam ^ 2 * φ x * (c0 * cA * normSq w) ≤
            lam ^ 2 * φ x * (q0 x * ∑ i : Fin 3, ∑ j : Fin 3, A x i j * w i * w j) :=
          mul_le_mul_of_nonneg_left hell (by positivity)
        have h2 : -lam * φ x * (M2 * normSq w) ≤
            lam * φ x * (4 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, A x i j * partialDeriv (b0 k) i x * w j * w k) -
              2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, b0 k x * partialDeriv (fun y => A y i j) k x * w i * w j)) := by
          have := mul_le_mul_of_nonneg_left hM2_x (by positivity : 0 ≤ lam * φ x)
          linarith
        have h3 : (1 / 2) * lam ^ 2 * c0 * cA ≤ lam ^ 2 * c0 * cA - lam * M2 := by
          nlinarith [hlam_M2]
        have h4 : ((1 / 2) * lam ^ 2 * c0 * cA) * (φ x * normSq w) ≤
            (lam ^ 2 * c0 * cA - lam * M2) * (φ x * normSq w) :=
          mul_le_mul_of_nonneg_right h3 (mul_nonneg hφp.le (normSq_nonneg w))
        have hr1 : ((1 / 2) * lam ^ 2 * c0 * cA) * (φ x * normSq w) =
            (1 / 2) * lam ^ 2 * φ x * c0 * cA * normSq w := by ring
        have hr2 : (lam ^ 2 * c0 * cA - lam * M2) * (φ x * normSq w) =
            lam ^ 2 * φ x * (c0 * cA * normSq w) + (-lam * φ x * (M2 * normSq w)) := by ring
        have hr3 : lam ^ 2 * φ x * (q0 x * ∑ i : Fin 3, ∑ j : Fin 3, A x i j * w i * w j) =
            lam ^ 2 * φ x * q0 x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * w i * w j) := by ring
        linarith
      have hφ_le := hφ_ge x hx
      have hfinal : cGrad * normSq w ≤ (1 / 2) * lam ^ 2 * φ x * c0 * cA * normSq w := by
        dsimp only [cGrad]
        have h1 := mul_le_mul_of_nonneg_right hφ_le (mul_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) * lam ^ 2 * c0 * cA) (normSq_nonneg w))
        linarith
      linarith
    · simp [normSq, hdv_ann x hx]
  -- 3. Cross term: 2 * v * ∑ A_{ij} ∂_j v ∂_i (divb - α) ≥ -cGrad * normSq (∇v) - (6 * M3^2 / cGrad) * v^2
  have hpt3 : ∀ x, -cGrad * normSq (fun i => partialDeriv v i x) - (6 * M3 ^ 2 / cGrad) * (v x) ^ 2 ≤
      2 * (v x * ∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v j x * partialDeriv (fun y => divb y - α y) i x) := by
    intro x
    by_cases hx : x ∈ K_ann
    · have hswap : (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v j x * partialDeriv (fun y => divb y - α y) i x) =
          ∑ j : Fin 3, partialDeriv v j x * (∑ i : Fin 3, A x i j * partialDeriv (fun y => divb y - α y) i x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hswap]
      have habs : |2 * (v x * ∑ j : Fin 3, partialDeriv v j x * (∑ i : Fin 3, A x i j * partialDeriv (fun y => divb y - α y) i x))| ≤
          cGrad * normSq (fun i => partialDeriv v i x) + (6 * M3 ^ 2 / cGrad) * (v x) ^ 2 := by
        have hsum_le : |∑ j : Fin 3, partialDeriv v j x * (∑ i : Fin 3, A x i j * partialDeriv (fun y => divb y - α y) i x)| ≤
            ∑ j : Fin 3, M3 * |partialDeriv v j x| := by
          calc _ ≤ ∑ j : Fin 3, |partialDeriv v j x * (∑ i : Fin 3, A x i j * partialDeriv (fun y => divb y - α y) i x)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin 3, M3 * |partialDeriv v j x| := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul, mul_comm]
                exact mul_le_mul_of_nonneg_right (hM3 x hx j) (abs_nonneg _)
        have hyoung : ∀ j : Fin 3, 2 * |v x| * (M3 * |partialDeriv v j x|) ≤
            cGrad * (partialDeriv v j x) ^ 2 + (2 * M3 ^ 2 / cGrad) * (v x) ^ 2 := fun j =>
          young_aux cGrad M3 (v x) (partialDeriv v j x) hcGrad
        calc |2 * (v x * ∑ j : Fin 3, partialDeriv v j x * (∑ i : Fin 3, A x i j * partialDeriv (fun y => divb y - α y) i x))|
            = 2 * |v x| * |∑ j : Fin 3, partialDeriv v j x * (∑ i : Fin 3, A x i j * partialDeriv (fun y => divb y - α y) i x)| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
          _ ≤ 2 * |v x| * ∑ j : Fin 3, M3 * |partialDeriv v j x| :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = ∑ j : Fin 3, 2 * |v x| * (M3 * |partialDeriv v j x|) := Finset.mul_sum _ _ _
          _ ≤ ∑ j : Fin 3, (cGrad * (partialDeriv v j x) ^ 2 + (2 * M3 ^ 2 / cGrad) * (v x) ^ 2) :=
              Finset.sum_le_sum fun j _ => hyoung j
          _ = cGrad * normSq (fun i => partialDeriv v i x) + (6 * M3 ^ 2 / cGrad) * (v x) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [normSq]; ring
      linarith [(abs_le.mp habs).1]
    · simp [hv_ann x hx, normSq, hdv_ann x hx]
  -- 4. τ^2 term: -2 * τ^2 * ((∑ b_j ∂_j α) + α^2) * v^2 ≥ -2 * M4 * τ^2 * v^2
  have hpt4 : ∀ x, ((∑ j : Fin 3, b j x * partialDeriv α j x) + (α x) ^ 2) * (v x) ^ 2 ≤ M4 * (v x) ^ 2 := by
    intro x
    by_cases hx : x ∈ K_ann
    · exact mul_le_mul_of_nonneg_right (abs_le.mp (hM4 x hx)).2 (sq_nonneg _)
    · simp [hv_ann x hx]
  -- Integrate hpt1, hpt2, hpt3, hpt4!
  have hint_v2 : Integrable (fun x => (v x) ^ 2) volume :=
    (hv_smooth.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hv_supp)
  have hint_dv2 : Integrable (fun x => normSq (fun i => partialDeriv v i x)) volume :=
    (continuous_finsetSum _ fun i _ => (contDiff_partialDeriv hv_smooth i).continuous.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_finset_sum fun i _ => (hasCompactSupport_sq (hasCompactSupport_partialDeriv hv_supp i)))
  have hint1 : cLead * (∫ x, (v x) ^ 2) ≤
      ∫ x, (2 * (∑ j : Fin 3, b j x * partialDeriv q j x) + 2 * α x * q x) * (v x) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono (hint_v2.const_mul cLead) ?_ hpt1
    exact (((continuous_const.mul (continuous_finsetSum _ fun j _ => (hb_smooth j).continuous.mul
        (contDiff_partialDeriv (ContDiff.sum fun i _ => ContDiff.sum fun k _ =>
          ((hA_smooth i k).mul (contDiff_partialDeriv hφ_smooth i)).mul (contDiff_partialDeriv hφ_smooth k)) j).continuous)).add
      ((continuous_const.mul hα_smooth.continuous).mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((hA_smooth i j).continuous.mul (contDiff_partialDeriv hφ_smooth i).continuous).mul (contDiff_partialDeriv hφ_smooth j).continuous))).mul
      (hv_smooth.continuous.pow 2)).integrable_of_hasCompactSupport (hasCompactSupport_sq hv_supp).mul_left
  have hint2 : cGrad * (∫ x, normSq (fun i => partialDeriv v i x)) ≤
      ∫ x, (4 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          A x i j * partialDeriv (b k) i x * partialDeriv v j x * partialDeriv v k x) -
        2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          b k x * partialDeriv (fun y => A y i j) k x * partialDeriv v i x * partialDeriv v j x) -
        2 * α x * (∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v i x * partialDeriv v j x)) := by
    rw [← integral_const_mul]
    refine integral_mono (hint_dv2.const_mul cGrad) ?_ hpt2
    exact ((((continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_finsetSum _ fun k _ => (((hA_smooth i j).continuous.mul
          (contDiff_partialDeriv (hb_smooth k) i).continuous).mul (contDiff_partialDeriv hv_smooth j).continuous).mul
          (contDiff_partialDeriv hv_smooth k).continuous)).sub
      (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_finsetSum _ fun k _ => (((hb_smooth k).continuous.mul
          (contDiff_partialDeriv (hA_smooth i j) k).continuous).mul (contDiff_partialDeriv hv_smooth i).continuous).mul
          (contDiff_partialDeriv hv_smooth j).continuous))).sub
      ((continuous_const.mul hα_smooth.continuous).mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((hA_smooth i j).continuous.mul (contDiff_partialDeriv hv_smooth i).continuous).mul
          (contDiff_partialDeriv hv_smooth j).continuous))).integrable_of_hasCompactSupport
      ((((hasCompactSupport_finset_sum fun i _ => hasCompactSupport_finset_sum fun j _ =>
          hasCompactSupport_finset_sum fun k _ => (hasCompactSupport_partialDeriv hv_supp k).mul_left).mul_left).sub
        ((hasCompactSupport_finset_sum fun i _ => hasCompactSupport_finset_sum fun j _ =>
          hasCompactSupport_finset_sum fun k _ => (hasCompactSupport_partialDeriv hv_supp j).mul_left).mul_left)).sub
        ((hasCompactSupport_finset_sum fun i _ => hasCompactSupport_finset_sum fun j _ =>
          (hasCompactSupport_partialDeriv hv_supp j).mul_left).mul_left)))
  have hint3' : (-cGrad) * (∫ x, normSq (fun i => partialDeriv v i x)) -
      (6 * M3 ^ 2 / cGrad) * (∫ x, (v x) ^ 2) ≤
      2 * ∫ x, v x * ∑ i : Fin 3, ∑ j : Fin 3, A x i j * partialDeriv v j x * partialDeriv (fun y => divb y - α y) i x := by
    have hsub3 : (∫ x, (-cGrad * normSq (fun i => partialDeriv v i x) - (6 * M3 ^ 2 / cGrad) * (v x) ^ 2)) =
        (-cGrad) * (∫ x, normSq (fun i => partialDeriv v i x)) - (6 * M3 ^ 2 / cGrad) * (∫ x, (v x) ^ 2) := by
      rw [integral_sub]
      · rw [integral_const_mul, integral_const_mul]
      · exact hint_dv2.const_mul (-cGrad)
      · exact hint_v2.const_mul (6 * M3 ^ 2 / cGrad)
    rw [← hsub3, ← integral_const_mul]
    refine integral_mono ((hint_dv2.const_mul (-cGrad)).sub (hint_v2.const_mul (6 * M3 ^ 2 / cGrad))) ?_ hpt3
    exact ((continuous_const.mul (hv_smooth.continuous.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((hA_smooth i j).continuous.mul (contDiff_partialDeriv hv_smooth j).continuous).mul
          (contDiff_partialDeriv (hdivb_smooth.sub hα_smooth) i).continuous))).integrable_of_hasCompactSupport
      (hv_supp.mul_right.mul_left))
  have hint4 : (∫ x, ((∑ j : Fin 3, b j x * partialDeriv α j x) + (α x) ^ 2) * (v x) ^ 2) ≤
      M4 * (∫ x, (v x) ^ 2) := by
    rw [← integral_const_mul]
    refine integral_mono ?_ (hint_v2.const_mul M4) hpt4
    exact ((((continuous_finsetSum _ fun j _ => (hb_smooth j).continuous.mul (contDiff_partialDeriv hα_smooth j).continuous).add
        (hα_smooth.continuous.pow 2)).mul (hv_smooth.continuous.pow 2)).integrable_of_hasCompactSupport (hasCompactSupport_sq hv_supp).mul_left)
  have hv2_nn : 0 ≤ ∫ x, (v x) ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hτ_dom : M5 * τ ^ 2 ≤ (cLead / 2) * τ ^ 3 := by
    have h1 : 2 * M5 / cLead ≤ τ := le_trans (by linarith [le_max_right (1 : ℝ) (2 * M5 / cLead + 1)]) hτ
    have h2 : 2 * M5 ≤ cLead * τ := by
      have := (div_le_iff₀ hcLead).mp h1; linarith
    nlinarith [sq_nonneg τ]
  have hτ_le_sq : τ ≤ τ ^ 2 := by nlinarith
  have hM5_split : (6 * M3 ^ 2 / cGrad) * τ + 2 * M4 * τ ^ 2 ≤ M5 * τ ^ 2 := by
    dsimp only [M5]
    nlinarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg M3)) hcGrad.le]
  have hfinal : (cLead / 2) * τ ^ 3 * ∫ x, (v x) ^ 2 ≤
      ∫ x, (Real.exp (τ * φ x) * divOp A u x) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hint1 (by positivity : 0 ≤ τ ^ 3)
    have h2 := mul_le_mul_of_nonneg_left hint2 hτ_pos.le
    have h3 := mul_le_mul_of_nonneg_left hint3' hτ_pos.le
    have h4 := mul_le_mul_of_nonneg_left hint4 (by positivity : 0 ≤ 2 * τ ^ 2)
    have h5 : (cLead / 2) * τ ^ 3 * ∫ x, (v x) ^ 2 ≤
        (cLead * τ ^ 3 - (6 * M3 ^ 2 / cGrad) * τ - 2 * M4 * τ ^ 2) * ∫ x, (v x) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hv2_nn
    dsimp only [b, divb, q] at h1 h2 h3 h4
    linarith
  exact hfinal

set_option maxHeartbeats 800000 in
lemma unique_continuation_ball {A : Space → Fin 3 → Fin 3 → ℝ}
    (hA_smooth : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j))
    (hA_symm : ∀ x i j, A x i j = A x j i)
    {cA : ℝ} (hcA : 0 < cA)
    (hA_ell : ∀ x (v : Space), cA * normSq v ≤ ∑ i : Fin 3, ∑ j : Fin 3, A x i j * v i * v j)
    {w : Space → ℝ} (hw_cont : Continuous w) {eigenvalue : ℝ}
    {Ω : Set Space} (hΩ : IsOpen Ω) {u : Space → ℝ}
    (hu_smooth : ContDiffOn ℝ ∞ u Ω)
    (hpde : ∀ x ∈ Ω, divOp A u x + eigenvalue * w x * u x = 0)
    (x₀ : Space) {r₀ r₁ r₂ : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (hr₁₂ : r₁ < r₂)
    (hsub : {x | normSq (x - x₀) ≤ r₂ ^ 2} ⊆ Ω)
    (hzero : ∀ x, normSq (x - x₀) < r₀ ^ 2 → u x = 0) :
    ∀ x, normSq (x - x₀) < r₁ ^ 2 → u x = 0 := by
  -- Obtain Carleman constants on annulus [r₀/2, r₂]
  rcases carleman_annulus hA_smooth hA_symm hcA hA_ell x₀ (r₀ := r₀ / 2) (r₂ := r₂)
    (half_pos hr₀) (by linarith) with
    ⟨lam, c₁, τ₀, hlam1, hc₁, hτ₀1, hCarl⟩
  let φ : Space → ℝ := fun x => Real.exp (lam * (-normSq (x - x₀)))
  -- Smooth radial cutoff χ = 1 for normSq(x - x₀) ≤ r₁^2, 0 for normSq(x - x₀) ≥ r_mid^2
  have hr₁ : 0 < r₁ := by linarith
  set rMid := (r₁ + r₂) / 2 with hrMid_def
  have hr₁_mid : r₁ < rMid := by linarith
  have hmid_r₂ : rMid < r₂ := by linarith
  let b : ContDiffBump (0 : ℝ) := ⟨r₁ ^ 2, rMid ^ 2, by positivity, by nlinarith⟩
  let χ : Space → ℝ := fun x => b (normSq (x - x₀))
  have hχ_smooth : ContDiff ℝ ∞ χ :=
    b.contDiff.comp (contDiff_normSq.comp (contDiff_id.sub contDiff_const))
  have hχ_one : ∀ x, normSq (x - x₀) ≤ r₁ ^ 2 → χ x = 1 := fun x hx =>
    b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (normSq_nonneg _)]
      exact hx)
  have hχ_zero : ∀ x, rMid ^ 2 ≤ normSq (x - x₀) → χ x = 0 := fun x hx => by
    by_contra hne
    have hmem : normSq (x - x₀) ∈ Metric.ball (0 : ℝ) (rMid ^ 2) :=
      b.support_eq ▸ Function.mem_support.mpr hne
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (normSq_nonneg _)] at hmem
    linarith
  have hχ_supp_sub : tsupport χ ⊆ {x | normSq (x - x₀) ≤ rMid ^ 2} :=
    closure_minimal (fun x hx => by
      by_contra hnot
      simp only [mem_ofPred_eq, not_le] at hnot
      exact hx (hχ_zero x hnot.le))
      (isClosed_le (continuous_normSq.comp (continuous_id.sub continuous_const)) continuous_const)
  have hχ_supp_Ω : tsupport χ ⊆ Ω := fun x hx =>
    hsub (show normSq (x - x₀) ≤ r₂ ^ 2 from le_trans (hχ_supp_sub hx) (by nlinarith))
  have hχ_cs : HasCompactSupport χ := by
    have hK_mid : IsCompact {x : Space | normSq (x - x₀) ≤ rMid ^ 2} :=
      Metric.isCompact_of_isClosed_isBounded
        (isClosed_le (continuous_normSq.comp (continuous_id.sub continuous_const)) continuous_const)
        (Metric.isBounded_iff_subset_closedBall x₀ |>.mpr ⟨rMid, fun x hx => by
          rw [Metric.mem_closedBall, dist_eq_norm]
          nlinarith [norm_sq_le_normSq (x - x₀), norm_nonneg (x - x₀), mem_ofPred_eq.mp hx]⟩)
    exact HasCompactSupport.of_support_subset_isCompact hK_mid (subset_trans subset_closure hχ_supp_sub)
  let v : Space → ℝ := fun x => χ x * u x
  have hv_smooth : ContDiff ℝ ∞ v := contDiff_ext_of_contDiffOn hΩ hu_smooth hχ_smooth hχ_supp_Ω
  have hv_cs : HasCompactSupport v := hχ_cs.mul_right
  have hv_ann : ∀ x, v x ≠ 0 → (r₀ / 2) ^ 2 ≤ normSq (x - x₀) ∧ normSq (x - x₀) ≤ r₂ ^ 2 := by
    intro x hx
    constructor
    · by_contra hlt; push Not at hlt
      have hu0 : u x = 0 := hzero x (by nlinarith)
      exact hx (by simp [v, hu0])
    · by_contra hgt; push Not at hgt
      have hχ0 : χ x = 0 := hχ_zero x (by nlinarith)
      exact hx (by simp [v, hχ0])
  -- Bound w on the closed ball {normSq(x - x₀) ≤ r₂^2}
  have hK₂ : IsCompact {x : Space | normSq (x - x₀) ≤ r₂ ^ 2} :=
    Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (continuous_normSq.comp (continuous_id.sub continuous_const)) continuous_const)
      (Metric.isBounded_iff_subset_closedBall x₀ |>.mpr ⟨r₂, fun x hx => by
        rw [Metric.mem_closedBall, dist_eq_norm]
        nlinarith [norm_sq_le_normSq (x - x₀), norm_nonneg (x - x₀), mem_ofPred_eq.mp hx]⟩)
  rcases hK₂.exists_bound_of_continuousOn hw_cont.continuousOn with ⟨MW, hMW⟩
  -- For x with normSq(x - x₀) < r₁^2, divOp A v x = -eigenvalue * w x * v x!
  have hdiv_in : ∀ x, normSq (x - x₀) < r₁ ^ 2 → divOp A v x = -eigenvalue * w x * v x := by
    intro x hx
    have hopen1 : IsOpen {y : Space | normSq (y - x₀) < r₁ ^ 2} :=
      isOpen_lt (continuous_normSq.comp (continuous_id.sub continuous_const)) continuous_const
    have hveq : EqOn v u {y : Space | normSq (y - x₀) < r₁ ^ 2} := fun y hy => by
      simp [v, hχ_one y hy.le]
    have hdiv_eq : divOp A v x = divOp A u x := by
      dsimp only [divOp]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact partialDeriv_eq_of_eqOn_open hopen1
        (fun y hy => by rw [partialDeriv_eq_of_eqOn_open hopen1 hveq hy j]) hx i
    rw [hdiv_eq, hveq hx]
    linarith [hpde x (hsub (show normSq (x - x₀) ≤ r₂ ^ 2 by nlinarith))]
  -- Define C_out = ∫_{normSq(x - x₀) ≥ r₁^2} (divOp A v x)^2 (finite, since divOp A v has compact support!)
  have hdiv_smooth : ContDiff ℝ ∞ (divOp A v) :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      contDiff_partialDeriv ((hA_smooth i j).mul (contDiff_partialDeriv hv_smooth j)) i
  have hdiv_cs : HasCompactSupport (divOp A v) :=
    hasCompactSupport_finset_sum fun i _ => hasCompactSupport_finset_sum fun j _ =>
      hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hv_cs j).mul_left i
  let M_out : ℝ := ∫ x, (divOp A v x) ^ 2
  have hM_out_nn : 0 ≤ M_out := integral_nonneg fun x => sq_nonneg _
  -- For every τ ≥ τ₁, (c₁/2) * τ^3 * ∫ (exp(τ*φ)*v)^2 ≤ exp(2*τ*exp(-lam*r₁^2)) * M_out
  set τ₁ := max τ₀ (2 * (eigenvalue * max MW 0) ^ 2 / c₁ + 1)
  have hτ₁_ge : τ₀ ≤ τ₁ := le_max_left _ _
  have hdecay : ∀ τ : ℝ, τ₁ ≤ τ →
      (c₁ / 2) * τ ^ 3 * ∫ x, (Real.exp (τ * φ x) * v x) ^ 2 ≤
        Real.exp (2 * τ * Real.exp (lam * (-r₁ ^ 2))) * M_out := by
    intro τ hτ
    have hτ_ge₀ : τ₀ ≤ τ := le_trans hτ₁_ge hτ
    have hτ_pos : 0 < τ := by linarith
    have h1 := hCarl τ hτ_ge₀ v hv_smooth hv_cs hv_ann
    have hpt_split : ∀ x,
        (Real.exp (τ * φ x) * divOp A v x) ^ 2 ≤
        (eigenvalue * max MW 0) ^ 2 * (Real.exp (τ * φ x) * v x) ^ 2 +
        Real.exp (2 * τ * Real.exp (lam * (-r₁ ^ 2))) * (divOp A v x) ^ 2 := by
      intro x
      by_cases hx : normSq (x - x₀) < r₁ ^ 2
      · rw [hdiv_in x hx]
        have hxK : x ∈ {y : Space | normSq (y - x₀) ≤ r₂ ^ 2} := by
          show normSq (x - x₀) ≤ r₂ ^ 2; nlinarith
        have hw_le : |w x| ≤ max MW 0 := le_trans (by simpa [Real.norm_eq_abs] using hMW x hxK) (le_max_left _ _)
        have hsq : (-eigenvalue * w x) ^ 2 ≤ (eigenvalue * max MW 0) ^ 2 := by
          rw [neg_mul, neg_sq, mul_pow, mul_pow]
          exact mul_le_mul_of_nonneg_left (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw_le 2) (sq_nonneg _)
        have hrew : (Real.exp (τ * φ x) * (-eigenvalue * w x * v x)) ^ 2 =
            (-eigenvalue * w x) ^ 2 * (Real.exp (τ * φ x) * v x) ^ 2 := by ring
        rw [hrew]
        have hnn : 0 ≤ Real.exp (2 * τ * Real.exp (lam * (-r₁ ^ 2))) * (-eigenvalue * w x * v x) ^ 2 := by positivity
        nlinarith [sq_nonneg (Real.exp (τ * φ x) * v x)]
      · push Not at hx
        have hφ_le : φ x ≤ Real.exp (lam * (-r₁ ^ 2)) := by
          apply Real.exp_le_exp.mpr; nlinarith
        have hexp_le : (Real.exp (τ * φ x)) ^ 2 ≤ Real.exp (2 * τ * Real.exp (lam * (-r₁ ^ 2))) := by
          rw [sq, ← Real.exp_add]
          apply Real.exp_le_exp.mpr; nlinarith
        rw [mul_pow]
        have hnn : 0 ≤ (eigenvalue * max MW 0) ^ 2 * (Real.exp (τ * φ x) * v x) ^ 2 := by positivity
        nlinarith [sq_nonneg (divOp A v x)]
    have hint_div : Integrable (fun x => (Real.exp (τ * φ x) * divOp A v x) ^ 2) volume :=
      (((Real.continuous_exp.comp (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        (continuous_normSq.comp (continuous_id.sub continuous_const)).neg)))).mul hdiv_smooth.continuous).pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_sq hdiv_cs.mul_left)
    have hint_ev : Integrable (fun x => (Real.exp (τ * φ x) * v x) ^ 2) volume :=
      (((Real.continuous_exp.comp (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        (continuous_normSq.comp (continuous_id.sub continuous_const)).neg)))).mul hv_smooth.continuous).pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_sq hv_cs.mul_left)
    have hint_div2 : Integrable (fun x => (divOp A v x) ^ 2) volume :=
      (hdiv_smooth.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hdiv_cs)
    have h2 : (∫ x, (Real.exp (τ * φ x) * divOp A v x) ^ 2) ≤
        (eigenvalue * max MW 0) ^ 2 * (∫ x, (Real.exp (τ * φ x) * v x) ^ 2) +
        Real.exp (2 * τ * Real.exp (lam * (-r₁ ^ 2))) * M_out := by
      have hsum : (∫ x, ((eigenvalue * max MW 0) ^ 2 * (Real.exp (τ * φ x) * v x) ^ 2 +
            Real.exp (2 * τ * Real.exp (lam * (-r₁ ^ 2))) * (divOp A v x) ^ 2)) =
          (eigenvalue * max MW 0) ^ 2 * (∫ x, (Real.exp (τ * φ x) * v x) ^ 2) +
          Real.exp (2 * τ * Real.exp (lam * (-r₁ ^ 2))) * M_out := by
        rw [integral_add]
        · rw [integral_const_mul, integral_const_mul]
        · exact hint_ev.const_mul _
        · exact hint_div2.const_mul _
      rw [← hsum]
      exact integral_mono hint_div ((hint_ev.const_mul _).add (hint_div2.const_mul _)) hpt_split
    have hτ_dom : (eigenvalue * max MW 0) ^ 2 ≤ (c₁ / 2) * τ ^ 3 := by
      have hle : 2 * (eigenvalue * max MW 0) ^ 2 / c₁ ≤ τ :=
        le_trans (by linarith [le_max_right τ₀ (2 * (eigenvalue * max MW 0) ^ 2 / c₁ + 1)]) hτ
      have hle2 : 2 * (eigenvalue * max MW 0) ^ 2 ≤ c₁ * τ := by
        have := (div_le_iff₀ hc₁).mp hle; linarith
      have hτ1 : 1 ≤ τ := le_trans hτ₀1 hτ_ge₀
      have hτ2 : 1 ≤ τ ^ 2 := by nlinarith
      have hτ3 : τ ≤ τ ^ 3 := by nlinarith
      nlinarith
    have hev_nn : 0 ≤ ∫ x, (Real.exp (τ * φ x) * v x) ^ 2 := integral_nonneg fun x => sq_nonneg _
    have h3 := mul_le_mul_of_nonneg_right hτ_dom hev_nn
    dsimp only [φ] at h2 h3 ⊢
    linarith
  -- Now prove u x = 0 for every x with normSq (x - x₀) < r₁^2!
  intro x hx
  by_contra hu_ne
  set r' := (Real.sqrt (normSq (x - x₀)) + r₁) / 2 with hr'_def
  have hx_lt_r' : normSq (x - x₀) < r' ^ 2 := by
    have hsqrt : Real.sqrt (normSq (x - x₀)) < r₁ := by
      rw [Real.sqrt_lt' (by linarith)]; exact hx
    have hsq := Real.sq_sqrt (normSq_nonneg (x - x₀))
    nlinarith [Real.sqrt_nonneg (normSq (x - x₀))]
  have hr'_lt_r₁ : r' < r₁ := by
    have hsqrt : Real.sqrt (normSq (x - x₀)) < r₁ := by
      rw [Real.sqrt_lt' (by linarith)]; exact hx
    linarith
  have hr'_pos : 0 < r' := by linarith [Real.sqrt_nonneg (normSq (x - x₀))]
  have hopen_r' : IsOpen {y : Space | normSq (y - x₀) < r' ^ 2} :=
    isOpen_lt (continuous_normSq.comp (continuous_id.sub continuous_const)) continuous_const
  -- Since u x ≠ 0 and u is continuous on Ω, ∫_{normSq (y - x₀) < r'^2} (v y)^2 > 0!
  have hI_pos : 0 < ∫ y in {y : Space | normSq (y - x₀) < r' ^ 2}, (v y) ^ 2 := by
    have hvx : v x = u x := by simp [v, hχ_one x hx.le]
    have hv2_pos : 0 < (v x) ^ 2 := sq_pos_of_ne_zero (hvx ▸ hu_ne)
    have hnhds : {y : Space | (v x) ^ 2 / 2 < (v y) ^ 2} ∈ 𝓝 x :=
      (hv_smooth.continuous.continuousAt.pow 2).eventually (Ioi_mem_nhds (half_lt_self hv2_pos))
    rcases Metric.mem_nhds_iff.mp (Filter.inter_mem (hopen_r'.mem_nhds hx_lt_r') hnhds) with ⟨δ, hδ, hδ_sub⟩
    have hint_v2 : IntegrableOn (fun y => (v y) ^ 2) {y : Space | normSq (y - x₀) < r' ^ 2} volume :=
      ((hv_smooth.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hv_cs)).integrableOn
    have hle1 : (∫ _y in Metric.ball x δ, (v x) ^ 2 / 2) ≤ ∫ y in Metric.ball x δ, (v y) ^ 2 :=
      setIntegral_mono_on (integrableOn_const (by simp [measure_ball_lt_top.ne]))
        (hint_v2.mono_set fun y hy => (hδ_sub hy).1) measurableSet_ball fun y hy => le_of_lt (hδ_sub hy).2
    have hle2 : (∫ y in Metric.ball x δ, (v y) ^ 2) ≤
        ∫ y in {y : Space | normSq (y - x₀) < r' ^ 2}, (v y) ^ 2 :=
      setIntegral_mono_set hint_v2 (Filter.Eventually.of_forall fun y => sq_nonneg _)
        (Filter.Eventually.of_forall fun y hy => (hδ_sub hy).1)
    have hball_pos : 0 < ∫ _y in Metric.ball x δ, (v x) ^ 2 / 2 := by
      rw [setIntegral_const, smul_eq_mul]
      exact mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume x hδ).ne'
        measure_ball_lt_top.ne) (half_pos hv2_pos)
    linarith
  -- Compare exp(2 * τ * exp(-lam * r'^2)) * I_pos with exp(2 * τ * exp(-lam * r₁^2)) * M_out!
  set Δ := Real.exp (lam * (-r' ^ 2)) - Real.exp (lam * (-r₁ ^ 2))
  have hΔ_pos : 0 < Δ := by
    apply sub_pos.mpr
    apply Real.exp_lt_exp.mpr
    have hsq : r' ^ 2 < r₁ ^ 2 := by nlinarith
    nlinarith
  -- Pick τ ≥ τ₁ large enough that exp(2 * τ * Δ) > (2 * (M_out + 1)) / (c₁ * I_pos)
  set τ := max τ₁ (Real.log (2 * (M_out + 1) / (c₁ * (∫ y in {y : Space | normSq (y - x₀) < r' ^ 2}, (v y) ^ 2)) + 1) / (2 * Δ) + 1)
  have hτ_ge₁ : τ₁ ≤ τ := le_max_left _ _
  have hτ_ge₀ : τ₀ ≤ τ := le_trans hτ₁_ge hτ_ge₁
  have hτ1 : 1 ≤ τ := le_trans hτ₀1 hτ_ge₀
  have hdec := hdecay τ hτ_ge₁
  have hint_ev : Integrable (fun y => (Real.exp (τ * φ y) * v y) ^ 2) volume :=
    (((Real.continuous_exp.comp (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_normSq.comp (continuous_id.sub continuous_const)).neg)))).mul hv_smooth.continuous).pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq hv_cs.mul_left)
  have hlow : Real.exp (2 * τ * Real.exp (lam * (-r' ^ 2))) *
      (∫ y in {y : Space | normSq (y - x₀) < r' ^ 2}, (v y) ^ 2) ≤
      ∫ y, (Real.exp (τ * φ y) * v y) ^ 2 := by
    have h1 : Real.exp (2 * τ * Real.exp (lam * (-r' ^ 2))) *
        (∫ y in {y : Space | normSq (y - x₀) < r' ^ 2}, (v y) ^ 2) =
        ∫ y in {y : Space | normSq (y - x₀) < r' ^ 2},
          Real.exp (2 * τ * Real.exp (lam * (-r' ^ 2))) * (v y) ^ 2 :=
      (integral_const_mul _ _).symm
    rw [h1]
    have h2 : (∫ y in {y : Space | normSq (y - x₀) < r' ^ 2},
          Real.exp (2 * τ * Real.exp (lam * (-r' ^ 2))) * (v y) ^ 2) ≤
        ∫ y in {y : Space | normSq (y - x₀) < r' ^ 2}, (Real.exp (τ * φ y) * v y) ^ 2 := by
      refine setIntegral_mono_on
        (((hv_smooth.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hv_cs)).integrableOn.const_mul _)
        hint_ev.integrableOn hopen_r'.measurableSet fun y hy => ?_
      rw [mul_pow (Real.exp (τ * φ y)) (v y), sq (Real.exp (τ * φ y)), ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      have hφ_ge : Real.exp (lam * (-r' ^ 2)) ≤ φ y :=
        Real.exp_le_exp.mpr (by nlinarith [mem_ofPred_eq.mp hy])
      nlinarith
    have h3 : (∫ y in {y : Space | normSq (y - x₀) < r' ^ 2}, (Real.exp (τ * φ y) * v y) ^ 2) ≤
        ∫ y, (Real.exp (τ * φ y) * v y) ^ 2 :=
      setIntegral_le_integral hint_ev (Filter.Eventually.of_forall fun y => sq_nonneg _)
    linarith
  have hcomb : (c₁ / 2) * Real.exp (2 * τ * Real.exp (lam * (-r' ^ 2))) *
      (∫ y in {y : Space | normSq (y - x₀) < r' ^ 2}, (v y) ^ 2) ≤
      Real.exp (2 * τ * Real.exp (lam * (-r₁ ^ 2))) * M_out := by
    have hτ3 : 1 ≤ τ ^ 3 := one_le_pow₀ hτ1
    have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ (c₁ / 2) * τ ^ 3)
    have hle1 : (c₁ / 2) * (Real.exp (2 * τ * Real.exp (lam * (-r' ^ 2))) *
        ∫ y in {y : Space | normSq (y - x₀) < r' ^ 2}, (v y) ^ 2) ≤
        (c₁ / 2) * τ ^ 3 * (Real.exp (2 * τ * Real.exp (lam * (-r' ^ 2))) *
        ∫ y in {y : Space | normSq (y - x₀) < r' ^ 2}, (v y) ^ 2) := by
      have hnn : 0 ≤ Real.exp (2 * τ * Real.exp (lam * (-r' ^ 2))) *
          ∫ y in {y : Space | normSq (y - x₀) < r' ^ 2}, (v y) ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hτ3 (half_pos hc₁).le]) hnn
    linarith
  have hexp_split : Real.exp (2 * τ * Real.exp (lam * (-r' ^ 2))) =
      Real.exp (2 * τ * Δ) * Real.exp (2 * τ * Real.exp (lam * (-r₁ ^ 2))) := by
    rw [← Real.exp_add]; congr 1; dsimp only [Δ]; ring
  rw [hexp_split] at hcomb
  have hcancel : (c₁ / 2) * Real.exp (2 * τ * Δ) *
      (∫ y in {y : Space | normSq (y - x₀) < r' ^ 2}, (v y) ^ 2) ≤ M_out := by
    have hepos : 0 < Real.exp (2 * τ * Real.exp (lam * (-r₁ ^ 2))) := Real.exp_pos _
    have hcomb' : ((c₁ / 2) * Real.exp (2 * τ * Δ) *
        (∫ y in {y : Space | normSq (y - x₀) < r' ^ 2}, (v y) ^ 2)) *
        Real.exp (2 * τ * Real.exp (lam * (-r₁ ^ 2))) ≤
        M_out * Real.exp (2 * τ * Real.exp (lam * (-r₁ ^ 2))) := by linarith
    exact le_of_mul_le_mul_right hcomb' hepos
  have hexp_big : 2 * (M_out + 1) / (c₁ * (∫ y in {y : Space | normSq (y - x₀) < r' ^ 2}, (v y) ^ 2)) <
      Real.exp (2 * τ * Δ) := by
    have h1 : Real.log (2 * (M_out + 1) / (c₁ * (∫ y in {y : Space | normSq (y - x₀) < r' ^ 2}, (v y) ^ 2)) + 1) <
        2 * τ * Δ := by
      have hτ_gt : Real.log (2 * (M_out + 1) / (c₁ * (∫ y in {y : Space | normSq (y - x₀) < r' ^ 2}, (v y) ^ 2)) + 1) / (2 * Δ) < τ :=
        lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have := (div_lt_iff₀ (by positivity : 0 < 2 * Δ)).mp hτ_gt
      linarith
    have h2 := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log (by positivity)] at h2
    linarith
  have hcontra : M_out + 1 < (c₁ / 2) * Real.exp (2 * τ * Δ) *
      (∫ y in {y : Space | normSq (y - x₀) < r' ^ 2}, (v y) ^ 2) := by
    have hmul := mul_lt_mul_of_pos_left hexp_big (by positivity : 0 < (c₁ / 2) * (∫ y in {y : Space | normSq (y - x₀) < r' ^ 2}, (v y) ^ 2))
    have hsimp : (c₁ / 2) * (∫ y in {y : Space | normSq (y - x₀) < r' ^ 2}, (v y) ^ 2) *
        (2 * (M_out + 1) / (c₁ * (∫ y in {y : Space | normSq (y - x₀) < r' ^ 2}, (v y) ^ 2))) = M_out + 1 := by
      field_simp [hc₁.ne', hI_pos.ne']
    linarith
  linarith

lemma unique_continuation_connected {A : Space → Fin 3 → Fin 3 → ℝ}
    (hA_smooth : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j))
    (hA_symm : ∀ x i j, A x i j = A x j i)
    {cA : ℝ} (hcA : 0 < cA)
    (hA_ell : ∀ x (v : Space), cA * normSq v ≤ ∑ i : Fin 3, ∑ j : Fin 3, A x i j * v i * v j)
    {w : Space → ℝ} (hw_cont : Continuous w) {eigenvalue : ℝ}
    {Ω : Set Space} (hΩ : IsOpen Ω) (hΩ_conn : IsConnected Ω) {u : Space → ℝ}
    (hu_smooth : ContDiffOn ℝ ∞ u Ω)
    (hpde : ∀ x ∈ Ω, divOp A u x + eigenvalue * w x * u x = 0)
    {U : Set Space} (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hU_sub : U ⊆ Ω)
    (hU_zero : ∀ x ∈ U, u x = 0) :
    ∀ x ∈ Ω, u x = 0 := by
  let Z : Set Space := interior {x ∈ Ω | u x = 0}
  have hZ_open : IsOpen Z := isOpen_interior
  have hZ_sub : Z ⊆ Ω := fun x hx => (interior_subset hx).1
  have hZ_zero : ∀ x ∈ Z, u x = 0 := fun x hx => (interior_subset hx).2
  have hZ_ne : Z.Nonempty := by
    rcases hU_ne with ⟨x, hx⟩
    exact ⟨x, mem_interior.mpr ⟨U, fun y hy => ⟨hU_sub hy, hU_zero y hy⟩, hU_open, hx⟩⟩
  -- Show Ω ⊆ Z by connectedness: if not, frontier Z ∩ Ω is nonempty!
  suffices hΩ_sub_Z : Ω ⊆ Z from fun x hx => hZ_zero x (hΩ_sub_Z hx)
  by_contra hnot
  have hW_ne : (Ω \ Z).Nonempty := Set.nonempty_of_not_subset hnot
  -- Show frontier Z ∩ Ω is nonempty using IsPreconnected
  have hfr_ne : (frontier Z ∩ Ω).Nonempty := by
    by_contra hfr_empty
    rw [Set.not_nonempty_iff_eq_empty] at hfr_empty
    have hΩ_sub_union : Ω ⊆ Z ∪ (closure Z)ᶜ := by
      intro x hx
      by_cases hxZ : x ∈ Z
      · exact Or.inl hxZ
      · right
        intro hxcl
        have hxfr : x ∈ frontier Z := ⟨hxcl, by rwa [hZ_open.interior_eq]⟩
        exact Set.eq_empty_iff_forall_notMem.mp hfr_empty x ⟨hxfr, hx⟩
    have hdisj : Disjoint Z (closure Z)ᶜ :=
      Set.disjoint_left.mpr fun x hxZ hxc => hxc (subset_closure hxZ)
    have h1 := hΩ_conn.isPreconnected.subset_left_of_subset_union hZ_open isClosed_closure.isOpen_compl
      hdisj hΩ_sub_union (by rcases hZ_ne with ⟨x, hx⟩; exact ⟨x, hZ_sub hx, hx⟩)
    exact hnot h1
  rcases hfr_ne with ⟨y₀, hy₀_fr, hy₀_Ω⟩
  rcases Metric.isOpen_iff.mp hΩ y₀ hy₀_Ω with ⟨ρ, hρ, hball_ρ⟩
  set δ := ρ / 5 with hδ_def
  have hδ : 0 < δ := by positivity
  -- Since y₀ ∈ closure Z, there is x₀ ∈ Z with normSq (x₀ - y₀) < δ^2!
  have hopen_δ : IsOpen {x : Space | normSq (x - y₀) < δ ^ 2} :=
    isOpen_lt (continuous_normSq.comp (continuous_id.sub continuous_const)) continuous_const
  have hne_inter : (Z ∩ {x : Space | normSq (x - y₀) < δ ^ 2}).Nonempty := by
    have := mem_closure_iff.mp hy₀_fr.1 {x : Space | normSq (x - y₀) < δ ^ 2} hopen_δ (by simp [normSq]; positivity)
    rwa [Set.inter_comm]
  rcases hne_inter with ⟨x₀, hx₀_Z, hx₀_dist⟩
  -- Since x₀ ∈ Z and Z is open, there is r₀ ∈ (0, δ) with {normSq (x - x₀) < r₀^2} ⊆ Z!
  rcases Metric.isOpen_iff.mp hZ_open x₀ hx₀_Z with ⟨ε, hε, hball_ε⟩
  set r₀ := min (δ / 2) (ε / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hr₀_sub : ∀ x, normSq (x - x₀) < r₀ ^ 2 → u x = 0 := fun x hx => by
    apply hZ_zero x
    apply hball_ε
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 := norm_sq_le_normSq (x - x₀)
    have h2 : r₀ < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    nlinarith [norm_nonneg (x - x₀)]
  -- Show {normSq (x - x₀) ≤ (3 * δ)^2} ⊆ Ω
  have hball3_sub : {x : Space | normSq (x - x₀) ≤ (3 * δ) ^ 2} ⊆ Ω := fun x hx => by
    apply hball_ρ
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖x - x₀‖ ≤ 3 * δ := by
      have := norm_sq_le_normSq (x - x₀)
      nlinarith [norm_nonneg (x - x₀), mem_ofPred_eq.mp hx]
    have h2 : ‖x₀ - y₀‖ < δ := by
      have := norm_sq_le_normSq (x₀ - y₀)
      nlinarith [norm_nonneg (x₀ - y₀), mem_ofPred_eq.mp hx₀_dist]
    have h3 : ‖x - y₀‖ ≤ ‖x - x₀‖ + ‖x₀ - y₀‖ := by
      simpa using norm_add_le (x - x₀) (x₀ - y₀)
    linarith
  -- Apply unique_continuation_ball with r₀ < 2*δ < 3*δ!
  have huc := unique_continuation_ball hA_smooth hA_symm hcA hA_ell hw_cont hΩ hu_smooth hpde
    x₀ (r₁ := 2 * δ) (r₂ := 3 * δ) hr₀_pos (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (by linarith) hball3_sub hr₀_sub
  -- Then {normSq (x - x₀) < (2*δ)^2} is an open neighborhood of y₀ inside Z!
  have hy₀_in_Z : y₀ ∈ Z := by
    refine mem_interior.mpr ⟨{x : Space | normSq (x - x₀) < (2 * δ) ^ 2}, fun x hx =>
      ⟨hball3_sub (show normSq (x - x₀) ≤ (3 * δ) ^ 2 by nlinarith [mem_ofPred_eq.mp hx]), huc x hx⟩,
      isOpen_lt (continuous_normSq.comp (continuous_id.sub continuous_const)) continuous_const, ?_⟩
    simp only [mem_ofPred_eq]
    have hsym : normSq (y₀ - x₀) = normSq (x₀ - y₀) := by
      simp only [normSq, Pi.sub_apply]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsym]
    nlinarith [mem_ofPred_eq.mp hx₀_dist]
  exact hy₀_fr.2 (by rwa [hZ_open.interior_eq])

/-! ## Section 6: Main theorem assembly -/

lemma no_nonzero_eigenfunction {K : Set Space} (hK : IsCompact K)
    {g : Space → MetricMatrix}
    (hgs : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hg : ∀ x, (g x).PosDef) (hg1 : ∀ x ∉ K, g x = 1)
    {p : Space} (_hKp : K ⊆ extBall p)
    {eigenvalue : ℝ} {u : Space → ℝ}
    (heig : EigenEquation g (extBall p) eigenvalue u) :
    ∀ x ∈ extBall p, u x = 0 := by
  by_cases hle : eigenvalue ≤ 0
  · exact eq_zero_of_eigenvalue_nonpos hK hgs hg hg1 hle heig
  · push Not at hle
    have hΩ := isOpen_extBall p
    have hpde := pointwise_pde_of_eigenEquation hgs hg hΩ heig
    -- Choose R ≥ 1 large enough that K ∪ {normSq (x - p) ≤ 1} ⊆ {normSq x < R^2}
    rcases hK.isBounded.subset_closedBall 0 with ⟨RK, hRK⟩
    set R := max 1 (max (Real.sqrt (3 * (max RK 0) ^ 2) + 1) (Real.sqrt (normSq p) + 3))
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR_pos : 0 < R := by linarith
    have hExt_sub_Ω : {x : Space | R ^ 2 < normSq x} ⊆ extBall p := fun x hx => by
      simp only [extBall, mem_ofPred_eq]
      have h1 : Real.sqrt (normSq p) + 3 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
      have h2 : normSq x ≤ 2 * normSq (x - p) + 2 * normSq p := by
        simpa [sub_add_cancel] using normSq_sub_le (x - p) (-p) |> fun h => by
          have hneg : normSq (-p) = normSq p := by simp [normSq]
          simpa [sub_neg_eq_add, hneg] using h
      -- Tighter: use triangle inequality in √(normSq)
      have htri : Real.sqrt (normSq x) ≤ Real.sqrt (normSq (x - p)) + Real.sqrt (normSq p) := by
        have hcs : ∑ i : Fin 3, (x i - p i) * p i ≤ Real.sqrt (normSq (x - p)) * Real.sqrt (normSq p) := by
          have hsq : (∑ i : Fin 3, (x i - p i) * p i) ^ 2 ≤ normSq (x - p) * normSq p := by
            simp only [normSq, Fin.sum_univ_three, Pi.sub_apply]
            nlinarith [sq_nonneg ((x 0 - p 0) * p 1 - (x 1 - p 1) * p 0),
              sq_nonneg ((x 0 - p 0) * p 2 - (x 2 - p 2) * p 0),
              sq_nonneg ((x 1 - p 1) * p 2 - (x 2 - p 2) * p 1)]
          have hsq2 : (Real.sqrt (normSq (x - p)) * Real.sqrt (normSq p)) ^ 2 = normSq (x - p) * normSq p := by
            rw [mul_pow, Real.sq_sqrt (normSq_nonneg _), Real.sq_sqrt (normSq_nonneg _)]
          nlinarith [mul_nonneg (Real.sqrt_nonneg (normSq (x - p))) (Real.sqrt_nonneg (normSq p))]
        have hexp : normSq x = normSq (x - p) + normSq p + 2 * ∑ i : Fin 3, (x i - p i) * p i := by
          simp only [normSq, Fin.sum_univ_three, Pi.sub_apply]; ring
        have hsq_rhs : (Real.sqrt (normSq (x - p)) + Real.sqrt (normSq p)) ^ 2 =
            normSq (x - p) + normSq p + 2 * (Real.sqrt (normSq (x - p)) * Real.sqrt (normSq p)) := by
          rw [add_sq, Real.sq_sqrt (normSq_nonneg _), Real.sq_sqrt (normSq_nonneg _)]; ring
        have hle_sq : normSq x ≤ (Real.sqrt (normSq (x - p)) + Real.sqrt (normSq p)) ^ 2 := by linarith
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hle_sq⟩
      have hRx : R < Real.sqrt (normSq x) := by rw [Real.lt_sqrt hR_pos.le]; exact hx
      have hxp : 3 < Real.sqrt (normSq (x - p)) := by linarith
      have hsq := Real.sq_sqrt (normSq_nonneg (x - p))
      nlinarith
    have hExt_disj_K : ∀ x, R ^ 2 < normSq x → x ∉ K := fun x hx hxK => by
      have hnorm : ‖x‖ ≤ max RK 0 := le_trans (by simpa using hRK hxK) (le_max_left _ _)
      have hns : normSq x ≤ 3 * (max RK 0) ^ 2 :=
        le_trans (normSq_le_three_mul_norm_sq x)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hnorm 2) (by norm_num))
      have hR_ge : Real.sqrt (3 * (max RK 0) ^ 2) + 1 ≤ R :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hsq := Real.sq_sqrt (show 0 ≤ 3 * (max RK 0) ^ 2 by positivity)
      nlinarith [Real.sqrt_nonneg (3 * (max RK 0) ^ 2)]
    -- On {R^2 < normSq x}, g = 1, so PDE reduces to ∑ ∂_i ∂_i u + eigenvalue * u = 0
    have hOpen_ext : IsOpen {x : Space | R ^ 2 < normSq x} := isOpen_lt continuous_const continuous_normSq
    have hLap_ext : ∀ x, R ^ 2 < normSq x →
        (∑ i : Fin 3, partialDeriv (partialDeriv u i) i x) + eigenvalue * u x = 0 := by
      intro x hx
      have hp := hpde x (hExt_sub_Ω hx)
      have h1 : ∀ y ∈ {z : Space | R ^ 2 < normSq z}, wFun g y = 1 := fun y hy => by
        simp [wFun, hg1 y (hExt_disj_K y hy)]
      have h2 : ∀ y ∈ {z : Space | R ^ 2 < normSq z}, ∀ i j : Fin 3,
          aFun g y i j = if i = j then 1 else 0 := fun y hy i j => by
        simp [aFun, wFun, hg1 y (hExt_disj_K y hy), Matrix.one_apply]
      have hsum_eq : (∑ i : Fin 3, ∑ j : Fin 3,
          partialDeriv (fun y => aFun g y i j * partialDeriv u j y) i x) =
          ∑ i : Fin 3, partialDeriv (partialDeriv u i) i x := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hinner : ∀ j : Fin 3,
            partialDeriv (fun y => aFun g y i j * partialDeriv u j y) i x =
            if i = j then partialDeriv (partialDeriv u j) i x else 0 := fun j => by
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte]
            exact partialDeriv_eq_of_eqOn_open hOpen_ext
              (fun y hy => by simp [h2 y hy i i]) hx i
          · simp only [hij, ↓reduceIte]
            rw [partialDeriv_eq_of_eqOn_open hOpen_ext (g := fun _ => 0)
              (fun y hy => by simp [h2 y hy i j, hij]) hx i, partialDeriv_const]
        simp_rw [hinner]
        simp
      rw [hsum_eq, h1 x hx, mul_one] at hp
      exact hp
    -- Apply Rellich's theorem on {R^2 < normSq x}!
    rcases memLp_of_zeroDirichlet hΩ heig.1 heig.2.1 with ⟨hu_Lp, hdu_Lp⟩
    have hRellich : ∀ x, R ^ 2 < normSq x → u x = 0 :=
      rellich_3d hR1 hle (heig.1.mono hExt_sub_Ω)
        (hu_Lp.mono_measure (Measure.restrict_mono hExt_sub_Ω le_rfl))
        (fun i => (hdu_Lp i).mono_measure (Measure.restrict_mono hExt_sub_Ω le_rfl))
        hLap_ext
    -- Apply unique continuation on connected open extBall p!
    rcases exists_uniform_bounds hK hgs hg hg1 with ⟨_, ⟨cA, _, hcA, hA⟩⟩
    exact unique_continuation_connected (contDiff_aFun hgs hg) (aFun_symm hg) hcA
      (fun x v => (hA x v).1) (contDiff_wFun hgs hg).continuous hΩ (isConnected_extBall p)
      heig.1 hpde hOpen_ext ⟨Pi.single 0 (R + 1), by simp [normSq, Fin.sum_univ_three]; nlinarith⟩
      hExt_sub_Ω hRellich

end OMA.P_mo_444803

theorem OMA.solution : type_of% @OMA.S_mo_444803.main := by
  intro K hK g hgs hg hg1
  rcases OMA.P_mo_444803.exists_extBall_superset hK with ⟨p, hKp⟩
  refine ⟨OMA.P_mo_444803.extBall p, OMA.P_mo_444803.isOpen_extBall p,
    OMA.P_mo_444803.isConnected_extBall p, OMA.P_mo_444803.extBall_ne_univ p, hKp,
    OMA.P_mo_444803.smoothBoundary_extBall p, ?_⟩
  intro eigenvalue u v heig_u _ ⟨x, hx, hux⟩
  exact absurd (OMA.P_mo_444803.no_nonzero_eigenfunction hK hgs hg hg1 hKp heig_u x hx) hux
