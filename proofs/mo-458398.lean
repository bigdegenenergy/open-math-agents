import OMAStatements.S_mo_458398

open OMA.S_mo_458398

namespace OMA.P_mo_458398

open scoped ContDiff Topology

lemma contDiff_deriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  have hf' : ContDiff ℝ ((∞ : WithTop ℕ∞) + 1) f := by simpa using hf
  exact hf'.deriv'

noncomputable def h (t : ℝ) : ℝ :=
  t ^ 2 * expNegInvGlue t

lemma h_contDiff : ContDiff ℝ ∞ h :=
  (contDiff_id.pow 2).mul expNegInvGlue.contDiff

lemma h_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : h t = 0 := by
  simp [h, expNegInvGlue.zero_of_nonpos ht]

lemma h_nonneg (t : ℝ) : 0 ≤ h t :=
  mul_nonneg (sq_nonneg t) (expNegInvGlue.nonneg t)

lemma h_eventuallyEq_pos {t : ℝ} (ht : 0 < t) :
    h =ᶠ[𝓝 t] fun x => x ^ 2 * Real.exp (-x⁻¹) := by
  filter_upwards [Ioi_mem_nhds ht] with x hx
  simp [h, expNegInvGlue, not_le.mpr (Set.mem_Ioi.mp hx)]

lemma h_eventuallyEq_neg {t : ℝ} (ht : t < 0) :
    h =ᶠ[𝓝 t] fun _ => 0 := by
  filter_upwards [Iio_mem_nhds ht] with x hx
  exact h_zero_of_nonpos hx.le

lemma hasDerivAt_pos_aux {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => x ^ 2 * Real.exp (-x⁻¹)) ((2 * t + 1) * Real.exp (-t⁻¹)) t := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x⁻¹)) (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) t := by
    have hinv : HasDerivAt (fun x : ℝ => -x⁻¹) (t ^ 2)⁻¹ t := by
      simpa using (hasDerivAt_inv ht.ne').fun_neg
    simpa [mul_comm] using hinv.exp
  have h3 := h1.fun_mul h2
  refine h3.congr_deriv ?_
  have ht0 : t ≠ 0 := ht.ne'
  field_simp [ht0]

lemma deriv_h_pos {t : ℝ} (ht : 0 < t) :
    deriv h t = (2 * t + 1) * Real.exp (-t⁻¹) := by
  rw [(h_eventuallyEq_pos ht).deriv_eq]
  exact (hasDerivAt_pos_aux ht).deriv

lemma deriv_h_neg {t : ℝ} (ht : t < 0) : deriv h t = 0 := by
  rw [(h_eventuallyEq_neg ht).deriv_eq]
  exact deriv_const t 0

lemma deriv_h_zero : deriv h 0 = 0 := by
  have hcont : Continuous (deriv h) := (contDiff_deriv_infty h_contDiff).continuous
  have hlim : Filter.Tendsto (deriv h) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (deriv_h_neg hx).symm
  exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim

lemma deriv_h_nonneg (t : ℝ) : 0 ≤ deriv h t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [deriv_h_neg ht]
  · rw [deriv_h_zero]
  · rw [deriv_h_pos ht]
    positivity

lemma deriv_h_ge_one {t : ℝ} (ht : 1 ≤ t) : 1 ≤ deriv h t := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  rw [deriv_h_pos htpos]
  have h1 : 3 ≤ 2 * t + 1 := by linarith
  have h2 : Real.exp (-1) ≤ Real.exp (-t⁻¹) := by
    apply Real.exp_le_exp.mpr
    have : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
    linarith
  have h3 : (1 : ℝ) ≤ 3 * Real.exp (-1) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos 1)]
    have := Real.exp_one_lt_d9
    linarith
  nlinarith [Real.exp_pos (-1)]

lemma hasDerivAt_deriv_h_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => (2 * x + 1) * Real.exp (-x⁻¹))
      ((2 + (2 * t + 1) / t ^ 2) * Real.exp (-t⁻¹)) t := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * x + 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).add_const 1
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x⁻¹)) (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) t := by
    have hinv : HasDerivAt (fun x : ℝ => -x⁻¹) (t ^ 2)⁻¹ t := by
      simpa using (hasDerivAt_inv ht.ne').fun_neg
    simpa [mul_comm] using hinv.exp
  have h3 := h1.fun_mul h2
  refine h3.congr_deriv ?_
  rw [div_eq_mul_inv]
  ring

lemma deriv_deriv_h_pos {t : ℝ} (ht : 0 < t) :
    deriv (deriv h) t = (2 + (2 * t + 1) / t ^ 2) * Real.exp (-t⁻¹) := by
  have heq : deriv h =ᶠ[𝓝 t] fun x => (2 * x + 1) * Real.exp (-x⁻¹) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact deriv_h_pos hx
  rw [heq.deriv_eq]
  exact (hasDerivAt_deriv_h_pos ht).deriv

lemma deriv_deriv_h_neg {t : ℝ} (ht : t < 0) : deriv (deriv h) t = 0 := by
  have heq : deriv h =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds ht] with x hx
    exact deriv_h_neg hx
  rw [heq.deriv_eq]
  exact deriv_const t 0

lemma deriv_deriv_h_zero : deriv (deriv h) 0 = 0 := by
  have hcont : Continuous (deriv (deriv h)) :=
    (contDiff_deriv_infty (contDiff_deriv_infty h_contDiff)).continuous
  have hlim : Filter.Tendsto (deriv (deriv h)) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (deriv_deriv_h_neg hx).symm
  exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim

lemma deriv_deriv_h_nonneg (t : ℝ) : 0 ≤ deriv (deriv h) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [deriv_deriv_h_neg ht]
  · rw [deriv_deriv_h_zero]
  · rw [deriv_deriv_h_pos ht]
    positivity

noncomputable def buildF (c : ℕ → ℝ) (r : ℝ) : ℝ :=
  r + ∑' n : ℕ, c n * h (r - (n : ℝ) + 1)

lemma buildF_eq_finset_sum (c : ℕ → ℝ) {N : ℕ} {r : ℝ} (hr : r < (N : ℝ)) :
    buildF c r = r + ∑ n ∈ Finset.range (N + 1), c n * h (r - (n : ℝ) + 1) := by
  unfold buildF
  congr 1
  apply tsum_eq_sum
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  have hle : r - (n : ℝ) + 1 ≤ 0 := by
    have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [h_zero_of_nonpos hle, mul_zero]

lemma buildF_eventuallyEq (c : ℕ → ℝ) (N : ℕ) {r : ℝ} (hr : r < (N : ℝ)) :
    buildF c =ᶠ[𝓝 r] fun x => x + ∑ n ∈ Finset.range (N + 1), c n * h (x - (n : ℝ) + 1) := by
  filter_upwards [Iio_mem_nhds hr] with x hx
  exact buildF_eq_finset_sum c hx

lemma buildF_contDiff (c : ℕ → ℝ) : ContDiff ℝ ∞ (buildF c) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  obtain ⟨N, hN⟩ := exists_nat_gt r
  refine ContDiffAt.congr_of_eventuallyEq ?_ (buildF_eventuallyEq c N hN)
  refine contDiffAt_id.add ?_
  refine ContDiffAt.sum fun n _ => ?_
  exact contDiffAt_const.mul
    (h_contDiff.contDiffAt.comp r ((contDiffAt_id.sub contDiffAt_const).add contDiffAt_const))

lemma buildF_ge_id (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (r : ℝ) : r ≤ buildF c r := by
  obtain ⟨N, hN⟩ := exists_nat_gt r
  rw [buildF_eq_finset_sum c hN]
  have hsum : 0 ≤ ∑ n ∈ Finset.range (N + 1), c n * h (r - (n : ℝ) + 1) :=
    Finset.sum_nonneg fun n _ => mul_nonneg (hc n) (h_nonneg _)
  linarith

lemma hasDerivAt_term (c : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    HasDerivAt (fun x : ℝ => c n * h (x - (n : ℝ) + 1)) (c n * deriv h (r - (n : ℝ) + 1)) r := by
  have h1 : HasDerivAt (fun x : ℝ => x - (n : ℝ) + 1) 1 r := by
    simpa using ((hasDerivAt_id r).sub_const (n : ℝ)).add_const 1
  have h2 : HasDerivAt h (deriv h (r - (n : ℝ) + 1)) (r - (n : ℝ) + 1) :=
    (h_contDiff.differentiable (by simp) _).hasDerivAt
  simpa using (h2.comp r h1).const_mul (c n)

lemma deriv_buildF_eq (c : ℕ → ℝ) {N : ℕ} {r : ℝ} (hr : r < (N : ℝ)) :
    deriv (buildF c) r = 1 + ∑ n ∈ Finset.range (N + 1), c n * deriv h (r - (n : ℝ) + 1) := by
  rw [(buildF_eventuallyEq c N hr).deriv_eq]
  have hd : HasDerivAt (fun x : ℝ => x + ∑ n ∈ Finset.range (N + 1), c n * h (x - (n : ℝ) + 1))
      (1 + ∑ n ∈ Finset.range (N + 1), c n * deriv h (r - (n : ℝ) + 1)) r :=
    (hasDerivAt_id r).add (HasDerivAt.fun_sum fun n _ => hasDerivAt_term c n r)
  exact hd.deriv

lemma deriv_buildF_ge (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (n : ℕ) {r : ℝ} (hn : (n : ℝ) ≤ r) :
    c n ≤ deriv (buildF c) r := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max r (n : ℝ))
  have hrN : r < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hnN : n < N + 1 := by
    have : (n : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    exact Nat.lt_succ_of_lt (by exact_mod_cast this)
  rw [deriv_buildF_eq c hrN]
  have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr hnN
  have hle_sum : c n * deriv h (r - (n : ℝ) + 1) ≤
      ∑ k ∈ Finset.range (N + 1), c k * deriv h (r - (k : ℝ) + 1) :=
    Finset.single_le_sum (f := fun k => c k * deriv h (r - (k : ℝ) + 1))
      (fun k _ => mul_nonneg (hc k) (deriv_h_nonneg _)) hmem
  have hge1 : 1 ≤ deriv h (r - (n : ℝ) + 1) := deriv_h_ge_one (by linarith)
  have hcn : c n ≤ c n * deriv h (r - (n : ℝ) + 1) := by nlinarith [hc n]
  linarith

lemma deriv_deriv_buildF_nonneg (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (r : ℝ) :
    0 ≤ deriv (deriv (buildF c)) r := by
  obtain ⟨N, hN⟩ := exists_nat_gt r
  have heq : deriv (buildF c) =ᶠ[𝓝 r]
      fun x => 1 + ∑ n ∈ Finset.range (N + 1), c n * deriv h (x - (n : ℝ) + 1) := by
    filter_upwards [Iio_mem_nhds hN] with x hx
    exact deriv_buildF_eq c hx
  rw [heq.deriv_eq]
  have hd_h : ContDiff ℝ ∞ (deriv h) := contDiff_deriv_infty h_contDiff
  have hterm : ∀ n ∈ Finset.range (N + 1),
      HasDerivAt (fun x : ℝ => c n * deriv h (x - (n : ℝ) + 1))
        (c n * deriv (deriv h) (r - (n : ℝ) + 1)) r := by
    intro n _
    have h1 : HasDerivAt (fun x : ℝ => x - (n : ℝ) + 1) 1 r := by
      simpa using ((hasDerivAt_id r).sub_const (n : ℝ)).add_const 1
    have h2 : HasDerivAt (deriv h) (deriv (deriv h) (r - (n : ℝ) + 1)) (r - (n : ℝ) + 1) :=
      (hd_h.differentiable (by simp) _).hasDerivAt
    simpa using (h2.comp r h1).const_mul (c n)
  have htotal : HasDerivAt (fun x : ℝ => 1 + ∑ n ∈ Finset.range (N + 1), c n * deriv h (x - (n : ℝ) + 1))
      (0 + ∑ n ∈ Finset.range (N + 1), c n * deriv (deriv h) (r - (n : ℝ) + 1)) r :=
    (hasDerivAt_const r (1 : ℝ)).add (HasDerivAt.fun_sum hterm)
  rw [htotal.deriv, zero_add]
  exact Finset.sum_nonneg fun n _ => mul_nonneg (hc n) (deriv_deriv_h_nonneg _)

lemma hasDerivAt_comp_mul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} {g' : E} {c : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' ((t : ℂ) * c)) :
    HasDerivAt (fun s : ℝ => g ((s : ℂ) * c)) (c • g') t := by
  have ht : HasDerivAt (fun s : ℝ => (s : ℂ) * c) c t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const c
  have hf := (hg.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t ht
  simpa [Function.comp_def] using hf

lemma hasDerivAt_norm_sq_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {α : ℝ → E} {α' : E} {t : ℝ} (hα : HasDerivAt α α' t) :
    HasDerivAt (fun s : ℝ => ‖α s‖ ^ 2) (2 * Complex.re (inner ℂ (α t) α')) t := by
  have hinner : HasDerivAt (fun s : ℝ => inner ℂ (α s) (α s))
      (inner ℂ (α t) α' + inner ℂ α' (α t)) t :=
    hα.inner ℂ hα
  have hre : HasDerivAt (fun s : ℝ => Complex.re (inner ℂ (α s) (α s)))
      (Complex.re (inner ℂ (α t) α' + inner ℂ α' (α t))) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hinner
  have heq : (fun s : ℝ => Complex.re (inner ℂ (α s) (α s))) = (fun s : ℝ => ‖α s‖ ^ 2) := by
    ext s
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (α s)
  rw [heq] at hre
  convert hre using 1
  rw [Complex.add_re, ← inner_conj_symm (α t) α', Complex.conj_re]
  ring

lemma second_deriv_radial_along_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E]
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {γ : ℂ → E} (hγ : AnalyticAt ℂ γ 0) (c : ℂ) :
    deriv (deriv (fun t : ℝ => f (‖γ ((t : ℂ) * c)‖ ^ 2))) 0 =
      deriv (deriv f) (‖γ 0‖ ^ 2) * (2 * Complex.re (inner ℂ (γ 0) (c • deriv γ 0))) ^ 2 +
      deriv f (‖γ 0‖ ^ 2) *
        (2 * ‖c • deriv γ 0‖ ^ 2 + 2 * Complex.re (inner ℂ (γ 0) ((c * c) • deriv (deriv γ) 0))) := by
  set α : ℝ → E := fun t => γ ((t : ℂ) * c)
  set u : ℝ → ℝ := fun t => ‖α t‖ ^ 2
  set β : ℝ → E := fun t => c • deriv γ ((t : ℂ) * c)
  set u' : ℝ → ℝ := fun t => 2 * Complex.re (inner ℂ (α t) (β t))
  have hcont_line : Continuous (fun t : ℝ => (t : ℂ) * c) :=
    Complex.continuous_ofReal.mul continuous_const
  have hline0 : ((0 : ℝ) : ℂ) * c = 0 := by simp
  have hev_diff : ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℂ γ ((t : ℂ) * c) := by
    have h1 : ∀ᶠ z : ℂ in 𝓝 0, DifferentiableAt ℂ γ z := by
      filter_upwards [hγ.eventually_analyticAt] with z hz
      exact hz.differentiableAt
    exact (hcont_line.tendsto 0).eventually (by simpa [hline0] using h1)
  have hev_u : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt u (u' t) t := by
    filter_upwards [hev_diff] with t ht
    exact hasDerivAt_norm_sq_complex (hasDerivAt_comp_mul_real ht.hasDerivAt)
  have hev_comp : deriv (fun t : ℝ => f (u t)) =ᶠ[𝓝 0] fun t => deriv f (u t) * u' t := by
    filter_upwards [hev_u] with t ht
    have hfd : HasDerivAt f (deriv f (u t)) (u t) := (hf.differentiable (by simp) _).hasDerivAt
    exact (hfd.comp t ht).deriv
  rw [hev_comp.deriv_eq]
  have hα0 : HasDerivAt α (c • deriv γ 0) 0 := by
    have h0 : HasDerivAt γ (deriv γ 0) (((0 : ℝ) : ℂ) * c) := by
      simpa [hline0] using hγ.differentiableAt.hasDerivAt
    exact hasDerivAt_comp_mul_real h0
  have hu0 : HasDerivAt u (u' 0) 0 := by
    simpa [u', β] using hasDerivAt_norm_sq_complex hα0
  have hβ0 : HasDerivAt β ((c * c) • deriv (deriv γ) 0) 0 := by
    have hd0 : HasDerivAt (deriv γ) (deriv (deriv γ) 0) (((0 : ℝ) : ℂ) * c) := by
      simpa [hline0] using hγ.deriv.differentiableAt.hasDerivAt
    have hcomp := hasDerivAt_comp_mul_real hd0
    have hsmul : HasDerivAt (fun t : ℝ => c • deriv γ ((t : ℂ) * c))
        (c • (c • deriv (deriv γ) 0)) 0 := hcomp.const_smul c
    simpa [mul_smul] using hsmul
  have hu'0 : HasDerivAt u'
      (2 * Complex.re (inner ℂ (α 0) ((c * c) • deriv (deriv γ) 0) + inner ℂ (c • deriv γ 0) (β 0))) 0 := by
    have hinner := hα0.inner ℂ hβ0
    have hre : HasDerivAt (fun t => Complex.re (inner ℂ (α t) (β t)))
        (Complex.re (inner ℂ (α 0) ((c * c) • deriv (deriv γ) 0) + inner ℂ (c • deriv γ 0) (β 0))) 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hinner
    exact hre.const_mul 2
  have hdf_cd : ContDiff ℝ ∞ (deriv f) := contDiff_deriv_infty hf
  have hdf0 : HasDerivAt (fun t => deriv f (u t)) (deriv (deriv f) (u 0) * u' 0) 0 :=
    ((hdf_cd.differentiable (by simp) _).hasDerivAt).comp 0 hu0
  have hprod := hdf0.fun_mul hu'0
  rw [hprod.deriv]
  have hα0_val : α 0 = γ 0 := by simp [α]
  have hβ0_val : β 0 = c • deriv γ 0 := by simp [β]
  have hu0_val : u 0 = ‖γ 0‖ ^ 2 := by simp [u, α]
  have hu'0_val : u' 0 = 2 * Complex.re (inner ℂ (γ 0) (c • deriv γ 0)) := by simp [u', α, β]
  have hself : Complex.re (inner ℂ (c • deriv γ 0) (c • deriv γ 0)) = ‖c • deriv γ 0‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (c • deriv γ 0)
  rw [hα0_val, hβ0_val, hu0_val, hu'0_val, Complex.add_re, hself]
  ring

lemma diskLevi_radial_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E]
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf'' : ∀ r, 0 ≤ deriv (deriv f) r)
    {γ : ℂ → E} (hγ : AnalyticAt ℂ γ 0) :
    deriv f (‖γ 0‖ ^ 2) * ‖deriv γ 0‖ ^ 2 ≤ diskLevi (fun x => f (‖x‖ ^ 2)) γ := by
  unfold diskLevi
  have h1 := second_deriv_radial_along_line hf hγ 1
  have hI := second_deriv_radial_along_line hf hγ Complex.I
  have h1' : deriv (deriv (fun t : ℝ => f (‖γ (t : ℂ)‖ ^ 2))) 0 =
      deriv (deriv f) (‖γ 0‖ ^ 2) * (2 * Complex.re (inner ℂ (γ 0) (deriv γ 0))) ^ 2 +
      deriv f (‖γ 0‖ ^ 2) *
        (2 * ‖deriv γ 0‖ ^ 2 + 2 * Complex.re (inner ℂ (γ 0) (deriv (deriv γ) 0))) := by
    simpa using h1
  have hI' : deriv (deriv (fun t : ℝ => f (‖γ ((t : ℂ) * Complex.I)‖ ^ 2))) 0 =
      deriv (deriv f) (‖γ 0‖ ^ 2) * (2 * Complex.re (inner ℂ (γ 0) (Complex.I • deriv γ 0))) ^ 2 +
      deriv f (‖γ 0‖ ^ 2) *
        (2 * ‖deriv γ 0‖ ^ 2 - 2 * Complex.re (inner ℂ (γ 0) (deriv (deriv γ) 0))) := by
    have hII : Complex.I * Complex.I = (-1 : ℂ) := Complex.I_mul_I
    have hnormI : ‖Complex.I • deriv γ 0‖ = ‖deriv γ 0‖ := by
      rw [norm_smul, Complex.norm_I, one_mul]
    have hneg : Complex.re (inner ℂ (γ 0) ((-1 : ℂ) • deriv (deriv γ) 0)) =
        -Complex.re (inner ℂ (γ 0) (deriv (deriv γ) 0)) := by
      rw [neg_one_smul, inner_neg_right, Complex.neg_re]
    rw [hII, hnormI, hneg] at hI
    linarith
  rw [h1', hI']
  have hnn : 0 ≤ deriv (deriv f) (‖γ 0‖ ^ 2) *
      ((2 * Complex.re (inner ℂ (γ 0) (deriv γ 0))) ^ 2 +
        (2 * Complex.re (inner ℂ (γ 0) (Complex.I • deriv γ 0))) ^ 2) / 4 := by
    have := hf'' (‖γ 0‖ ^ 2)
    positivity
  linarith

lemma diskTangents_smul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} {γ : ℂ → E} (hγ : AnalyticAt ℂ γ 0) {x : S} (hx : γ 0 = x.val)
    (hS : ∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ S) (r : ℝ) :
    (x, r • deriv γ 0) ∈ diskTangents S := by
  refine ⟨fun z => γ ((r : ℂ) * z), ?_, ?_, ?_, ?_⟩
  · have hm : AnalyticAt ℂ (fun z : ℂ => (r : ℂ) * z) 0 :=
      analyticAt_const.mul analyticAt_id
    exact hγ.comp_of_eq hm (by simp)
  · simp [hx]
  · have hcont : Continuous (fun z : ℂ => (r : ℂ) * z) := continuous_const.mul continuous_id
    exact (hcont.tendsto 0).eventually (by simpa using hS)
  · have h1 : HasDerivAt (fun z : ℂ => (r : ℂ) * z) (r : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
    have h2 : HasDerivAt γ (deriv γ 0) ((r : ℂ) * 0) := by
      simpa using hγ.differentiableAt.hasDerivAt
    have h3 : HasDerivAt (fun z : ℂ => γ ((r : ℂ) * z)) ((r : ℂ) • deriv γ 0) 0 :=
      h2.scomp 0 h1
    simp [h3.deriv, Complex.real_smul]

end OMA.P_mo_458398

theorem OMA.solution : type_of% @OMA.S_mo_458398.main := by
  intro E _ _ _ S q hS_closed hDT_closed hq_cont hq_hom
  have hK_compact : ∀ n : ℕ, IsCompact {p : diskTangents S | ‖p.1.1.val‖ ^ 2 ≤ (n : ℝ) + 1 ∧ ‖p.1.2‖ = 1} := by
    intro n
    let emb : diskTangents S → E × E := fun p => (p.1.1.val, p.1.2)
    have hemb : Topology.IsClosedEmbedding emb := by
      have h1 : Topology.IsClosedEmbedding (Subtype.val : diskTangents S → S × E) :=
        hDT_closed.isClosedEmbedding_subtypeVal
      have h2 : Topology.IsClosedEmbedding (Prod.map (Subtype.val : S → E) (id : E → E)) :=
        hS_closed.isClosedEmbedding_subtypeVal.prodMap Topology.IsClosedEmbedding.id
      exact h2.comp h1
    have hclosed : IsClosed {p : diskTangents S | ‖p.1.1.val‖ ^ 2 ≤ (n : ℝ) + 1 ∧ ‖p.1.2‖ = 1} := by
      refine IsClosed.inter ?_ ?_
      · exact isClosed_le
          ((continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).pow 2)
          continuous_const
      · exact isClosed_eq (continuous_norm.comp (continuous_snd.comp continuous_subtype_val)) continuous_const
    have hsub : emb '' {p : diskTangents S | ‖p.1.1.val‖ ^ 2 ≤ (n : ℝ) + 1 ∧ ‖p.1.2‖ = 1} ⊆
        Metric.closedBall (0 : E) (Real.sqrt ((n : ℝ) + 1)) ×ˢ Metric.closedBall (0 : E) 1 := by
      rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact Real.le_sqrt_of_sq_le h1
      · rw [Metric.mem_closedBall, dist_zero_right, h2]
    have hcomp_img : IsCompact (emb '' {p : diskTangents S | ‖p.1.1.val‖ ^ 2 ≤ (n : ℝ) + 1 ∧ ‖p.1.2‖ = 1}) :=
      ((isCompact_closedBall (0 : E) _).prod (isCompact_closedBall (0 : E) _)).of_isClosed_subset
        (hemb.isClosedMap _ hclosed) hsub
    exact hemb.isInducing.isCompact_iff.mpr hcomp_img
  have hbound : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : diskTangents S, ‖p.1.1.val‖ ^ 2 ≤ (n : ℝ) + 1 → ‖p.1.2‖ = 1 → q p ≤ C := by
    intro n
    obtain ⟨C, hC⟩ := ((hK_compact n).image hq_cont).bddAbove
    refine ⟨max C 0, le_max_right _ _, fun p h1 h2 => ?_⟩
    exact (hC ⟨p, ⟨h1, h2⟩, rfl⟩).trans (le_max_left _ _)
  choose c hc_nonneg hc_bound using hbound
  let f : ℝ → ℝ := OMA.P_mo_458398.buildF c
  refine ⟨fun x => f (‖x‖ ^ 2), ?_, ?_, ?_⟩
  · exact (OMA.P_mo_458398.buildF_contDiff c).comp (contDiff_norm_sq ℂ)
  · intro a
    have hemb : Topology.IsClosedEmbedding (Subtype.val : S → E) :=
      hS_closed.isClosedEmbedding_subtypeVal
    have hcont : Continuous (fun x : S => f (‖x.val‖ ^ 2)) :=
      ((OMA.P_mo_458398.buildF_contDiff c).continuous).comp
        ((continuous_norm.comp continuous_subtype_val).pow 2)
    have hclosed : IsClosed {x : S | f (‖x.val‖ ^ 2) ≤ a} :=
      isClosed_le hcont continuous_const
    have hsub : Subtype.val '' {x : S | f (‖x.val‖ ^ 2) ≤ a} ⊆
        Metric.closedBall (0 : E) (Real.sqrt (max a 0)) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖x.val‖ ^ 2 ≤ f (‖x.val‖ ^ 2) := OMA.P_mo_458398.buildF_ge_id c hc_nonneg _
      exact Real.le_sqrt_of_sq_le ((h1.trans hx).trans (le_max_left _ _))
    have hcomp_img : IsCompact (Subtype.val '' {x : S | f (‖x.val‖ ^ 2) ≤ a}) :=
      (isCompact_closedBall (0 : E) _).of_isClosed_subset (hemb.isClosedMap _ hclosed) hsub
    exact hemb.isInducing.isCompact_iff.mpr hcomp_img
  · intro γ hγ x hx hS
    have hlevi := OMA.P_mo_458398.diskLevi_radial_ge
      (OMA.P_mo_458398.buildF_contDiff c)
      (OMA.P_mo_458398.deriv_deriv_buildF_nonneg c hc_nonneg) hγ
    by_cases hv : deriv γ 0 = 0
    · let p : diskTangents S := ⟨(x, deriv γ 0), γ, hγ, hx, hS, rfl⟩
      have hp0 : q p = 0 := by
        have := hq_hom p p 0 (by simp [p, hv])
        linarith
      have h0 : 0 ≤ deriv f (‖γ 0‖ ^ 2) * ‖deriv γ 0‖ ^ 2 := by
        simp [hv]
      exact hp0.le.trans (h0.trans hlevi)
    · have hnorm_pos : 0 < ‖deriv γ 0‖ := norm_pos_iff.mpr hv
      let r : ℝ := ‖deriv γ 0‖⁻¹
      have hw_mem : (x, r • deriv γ 0) ∈ diskTangents S :=
        OMA.P_mo_458398.diskTangents_smul_real hγ hx hS r
      let w : diskTangents S := ⟨(x, r • deriv γ 0), hw_mem⟩
      let p : diskTangents S := ⟨(x, deriv γ 0), γ, hγ, hx, hS, rfl⟩
      have hw_norm : ‖w.1.2‖ = 1 := by
        change ‖r • deriv γ 0‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
          inv_mul_cancel₀ hnorm_pos.ne']
      let n : ℕ := Nat.floor (‖x.val‖ ^ 2)
      have hn_le : (n : ℝ) ≤ ‖x.val‖ ^ 2 := Nat.floor_le (sq_nonneg _)
      have hn_lt : ‖x.val‖ ^ 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      have hqw : q w ≤ c n := hc_bound n w hn_lt.le hw_norm
      have hcn_le : c n ≤ deriv f (‖γ 0‖ ^ 2) := by
        rw [hx]
        exact OMA.P_mo_458398.deriv_buildF_ge c hc_nonneg n hn_le
      have hqp : q p = ‖deriv γ 0‖ ^ 2 * q w := by
        refine hq_hom w p ‖deriv γ 0‖ ?_
        change (x, deriv γ 0) = (x, ‖deriv γ 0‖ • (‖deriv γ 0‖⁻¹ • deriv γ 0))
        rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      have hmul : q p ≤ deriv f (‖γ 0‖ ^ 2) * ‖deriv γ 0‖ ^ 2 := by
        rw [hqp]
        nlinarith [sq_nonneg ‖deriv γ 0‖, hqw.trans hcn_le]
      exact hmul.trans hlevi
