import OMAStatements.S_mo_171524

open OMA.S_mo_171524
open MeasureTheory Set Filter Polynomial
open scoped BigOperators Topology

namespace OMA.P_mo_171524

noncomputable def termK (u : ℝ) (j : ℕ) : ℝ :=
  let a : ℝ := Real.pi * ((j + 1 : ℕ) : ℝ) ^ 2
  (4 * a ^ 2 * Real.exp (9 * u / 2) - 6 * a * Real.exp (5 * u / 2)) *
    Real.exp (-a * Real.exp (2 * u))

lemma term_bounds {u : ℝ} (hu : 0 ≤ u) (j : ℕ) :
    0 < termK u j ∧ termK u j ≤ (24 * Real.exp (-u)) * (1 / ((j + 1 : ℕ) : ℝ)^2) := by
  let b : ℝ := ((j + 1 : ℕ) : ℝ)^2
  let a := Real.pi * b
  let x := a * Real.exp (2*u)
  have hb : 1 ≤ b := by
    dsimp [b]
    norm_cast
    exact Nat.one_le_pow _ _ (by omega)
  have ha : b ≤ a := by
    dsimp [a]
    nlinarith [mul_nonneg (show 0 ≤ Real.pi - 1 by linarith [Real.pi_gt_three]) (show 0 ≤ b by linarith)]
  have hx : 3 < x := by
    have h : a ≤ x := by
      dsimp [x]
      exact le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by positivity))
    have h' : Real.pi ≤ a := by
      dsimp [a]
      exact le_mul_of_one_le_right Real.pi_pos.le hb
    linarith [Real.pi_gt_three]
  have he : Real.exp (2*u) = Real.exp u ^ 2 := by
    rw [show 2*u = u+u by ring, Real.exp_add, pow_two]
  have h9 : Real.exp (9*u/2) = Real.exp (2*u)^2 * Real.exp (u/2) := by
    rw [show 9*u/2 = (2*u+2*u)+u/2 by ring, Real.exp_add, Real.exp_add, pow_two]
  have h5 : Real.exp (5*u/2) = Real.exp (2*u) * Real.exp (u/2) := by
    rw [show 5*u/2 = 2*u+u/2 by ring, Real.exp_add]
  have ht : termK u j = (4*x^2-6*x)*Real.exp (u/2)*Real.exp (-x) := by
    unfold termK
    change (4*a^2*Real.exp (9*u/2)-6*a*Real.exp (5*u/2))*Real.exp (-a*Real.exp (2*u)) = _
    rw [h9,h5]
    dsimp [x]
    rw [neg_mul]
    ring
  have hcube := Real.pow_div_factorial_le_exp x (show 0 ≤ x by linarith) 3
  norm_num at hcube
  have hsmall : x^3 * Real.exp (-x) ≤ 6 := by
    rw [Real.exp_neg]
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos x)).2 (by linarith)
  have hmain : termK u j ≤ 24 * Real.exp (u/2) / x := by
    rw [ht]
    apply (le_div_iff₀ (show 0 < x by linarith)).2
    calc
      (4*x^2-6*x)*Real.exp (u/2)*Real.exp (-x)*x ≤
          (4*x^2)*Real.exp (u/2)*Real.exp (-x)*x := by gcongr; linarith
      _ = 4*Real.exp (u/2)*(x^3*Real.exp (-x)) := by ring
      _ ≤ 24*Real.exp (u/2) := by nlinarith [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 4*Real.exp (u/2) by positivity)]
  constructor
  · rw [ht]
    exact mul_pos (mul_pos (by nlinarith) (Real.exp_pos _)) (Real.exp_pos _)
  · apply hmain.trans
    rw [show ((j + 1 : ℕ) : ℝ)^2 = b by rfl, Real.exp_neg]
    have hxb : b * Real.exp u ^ 2 ≤ x := by
      dsimp [x]
      rw [he]
      gcongr
    have hhalf : Real.exp (u/2) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
    have hbpos : 0 < b := by linarith
    calc
      24 * Real.exp (u/2) / x ≤ 24 * Real.exp u / (b * Real.exp u ^ 2) := by
        gcongr
      _ = 24 * (Real.exp u)⁻¹ * (1 / b) := by
        field_simp [hbpos.ne', (Real.exp_pos u).ne']

lemma seq_sum : Summable (fun j : ℕ => (1 : ℝ) / ((j+1 : ℕ) : ℝ)^2) := by
  exact (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

lemma kernel_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 < kernel u ∧ kernel u ≤ (24 * Real.exp (-u)) * ∑' j : ℕ, 1 / ((j+1 : ℕ) : ℝ)^2 := by
  have hs := seq_sum.mul_left (24 * Real.exp (-u))
  have h := Summable.of_nonneg_of_le (fun j => (term_bounds hu j).1.le) (fun j => (term_bounds hu j).2) hs
  change 0 < ∑' j, termK u j ∧ _
  have h0 := h.le_tsum 0 (fun j _ => (term_bounds hu j).1.le)
  exact ⟨(term_bounds hu 0).1.trans_le h0, (h.tsum_le_tsum (fun j => (term_bounds hu j).2) hs).trans_eq (tsum_mul_left)⟩

lemma moment_int (n : ℕ) : IntegrableOn (fun u : ℝ => u^n * kernel u) (Ioi 0) := by
  have hg := Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
  simp only [add_sub_cancel_right, Real.rpow_natCast] at hg
  let C : ℝ := 24 * ∑' j : ℕ, 1 / ((j+1 : ℕ) : ℝ)^2
  have hm : Measurable kernel := by
    change Measurable (fun u => ∑' j, termK u j)
    exact Measurable.tsum (fun j => by unfold termK; fun_prop)
  refine (hg.const_mul C).mono_nonneg ((measurable_id.pow_const n).mul hm).aestronglyMeasurable ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (pow_nonneg hu.le _) (kernel_bounds hu.le).1.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    calc
      u^n * kernel u ≤ u^n * (24 * Real.exp (-u) * ∑' j : ℕ, 1 / ((j+1 : ℕ) : ℝ)^2) :=
        mul_le_mul_of_nonneg_left (kernel_bounds hu.le).2 (pow_nonneg hu.le _)
      _ = _ := by dsimp [C]; ring

lemma tail_pos (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    0 < ∫ u in Ioi t, u^n * kernel u := by
  have hh : ∀ u ∈ Ioi t, 0 < u^n * kernel u := fun u hu =>
    mul_pos (pow_pos (ht.trans_lt hu) _) (kernel_bounds (ht.trans hu.le)).1
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ ((moment_int n).mono_set (Ioi_subset_Ioi ht))).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using (hh u hu).le
  · have he : Function.support (fun u => u^n * kernel u) ∩ Ioi t = Ioi t := by
      ext u
      simp only [mem_inter_iff, Function.mem_support]
      exact ⟨And.right, fun hu => ⟨(hh u hu).ne', hu⟩⟩
    rw [he, Real.volume_Ioi]
    simp

lemma growth {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    2 * (∫ u in Ioi t, u^0 * kernel u) * t^n ≤ moment n := by
  have hm := moment_int n
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun u : ℝ => u^n * kernel u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (pow_nonneg hu.le _) (kernel_bounds hu.le).1.le
  have hle := setIntegral_mono_set hm hnon (ae_of_all _ (Ioi_subset_Ioi ht))
  have hh := (moment_int 0).mono_set (Ioi_subset_Ioi ht)
  have hi := integral_mono_ae (hh.const_mul (t^n)) (hm.mono_set (Ioi_subset_Ioi ht)) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp only [pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hu.le _) (kernel_bounds (ht.trans hu.le)).1.le)
  rw [integral_const_mul] at hi
  unfold moment
  calc
    _ = 2 * (t^n * ∫ u in Ioi t, u^0 * kernel u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hi.trans hle) (by norm_num)

lemma moment_positive (n : ℕ) : 0 < moment n := by
  unfold moment
  exact mul_pos (by norm_num) (tail_pos 0 le_rfl n)

lemma ecoeff {n k : ℕ} (hk : k ≤ n) : (eSection n).coeff k = coeffE k := by
  classical
  unfold eSection
  rw [finset_sum_coeff, Finset.sum_eq_single k]
  · simp
  · intro j hj hjk
    simp [coeff_monomial, hjk]
  · simp [Finset.mem_range, Nat.lt_succ_of_le hk]

lemma coeff_norm (n : ℕ) : ‖coeffE n‖ = moment n / n.factorial := by
  unfold coeffE
  simp [norm_div, abs_of_pos (moment_positive n)]

lemma cluster_zero : 0 ∈ zeroCluster eSection (fun _ => True) := by
  classical
  rw [zeroCluster, mem_iInter]
  intro N
  apply Metric.mem_closure_iff.mpr
  intro eps heps
  let t : ℝ := 2 / eps
  have ht : 0 < t := by positivity
  let c : ℝ := 2 * ∫ u in Ioi t, u^0 * kernel u
  have hc : 0 < c := mul_pos (by norm_num) (tail_pos t ht.le 0)
  have hlim := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).const_mul_atTop hc
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hlim.eventually_gt_atTop (moment 0))
  let n := max (max N M) 1
  have hn : 0 < n := by dsimp [n]; omega
  have hbig : moment 0 < c * 2^n := hM n (by dsimp [n]; omega)
  have hgrowth := growth ht.le n
  change c * t^n ≤ moment n at hgrowth
  have hcn : coeffE n ≠ 0 := by
    intro h
    have := coeff_norm n
    rw [h, norm_zero] at this
    have : 0 < moment n / (n.factorial : ℝ) := div_pos (moment_positive n) (by positivity)
    linarith
  let p := eSection n
  have hd : p.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · unfold p eSection
      apply natDegree_sum_le_of_forall_le
      intro k hk
      exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    · simpa [p, ecoeff le_rfl] using hcn
  have hlc : p.leadingCoeff = coeffE n := by
    rw [leadingCoeff, hd]
    exact ecoeff le_rfl
  have hz : ∃ r ∈ p.roots, ‖r‖ < eps * n := by
    by_contra! h
    have hprod := Multiset.prod_map_le_prod_map₀ (s := p.roots) (fun _ => eps * (n:ℝ)) norm
      (fun _ _ => by positivity) (fun r hr => h r hr)
    simp only [Multiset.map_const', Multiset.prod_replicate, ← (IsAlgClosed.splits p).natDegree_eq_card_roots, hd] at hprod
    have hnorm : ‖p.roots.prod‖ = (p.roots.map norm).prod :=
      map_multiset_prod (normHom.toMonoidHom : ℂ →* ℝ) _
    rw [← hnorm] at hprod
    have heq := congrArg norm (IsAlgClosed.splits p).coeff_zero_eq_leadingCoeff_mul_prod_roots
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hlc, coeff_norm] at heq
    rw [show p.coeff 0 = coeffE 0 from ecoeff (Nat.zero_le _), coeff_norm] at heq
    norm_num at heq
    have hf : (n.factorial : ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    have hpos : 0 < (n:ℝ)^n := by positivity
    have hpos' : 0 < (n.factorial : ℝ) := by positivity
    have hb : moment n * eps^n ≤ moment 0 := by
      rw [mul_pow] at hprod
      have hh := mul_le_mul_of_nonneg_left hprod (show 0 ≤ moment n / (n.factorial:ℝ) from div_nonneg (moment_positive n).le (by positivity))
      rw [← heq] at hh
      have hh' : moment n * (eps^n * (n:ℝ)^n) ≤ moment 0 * n.factorial := by
        apply (div_le_iff₀ hpos').mp
        convert hh using 1 <;> ring
      have hh'' := mul_le_mul_of_nonneg_left hf (moment_positive 0).le
      exact (mul_le_mul_iff_right₀ hpos).mp (by nlinarith only [hh',hh''])
    have ht' : t * eps = 2 := by dsimp [t]; field_simp
    have hh := mul_le_mul_of_nonneg_right hgrowth (pow_nonneg heps.le n)
    rw [mul_assoc, ← mul_pow, ht'] at hh
    exact (not_lt_of_ge (hh.trans hb)) hbig
  obtain ⟨r,hr,hrsmall⟩ := hz
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨r / (n:ℂ), ⟨n, by dsimp [n]; omega, trivial, ?_⟩, ?_⟩
  · have harg : (n:ℂ) * (r / (n:ℂ)) = r := by field_simp
    rw [harg]
    exact isRoot_of_mem_roots hr
  · rw [dist_zero_left, norm_div, Complex.norm_natCast]
    exact (div_lt_iff₀ (by positivity)).2 hrsmall

end OMA.P_mo_171524

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_171524.main) := by
  intro h
  have h1 : questionOne := by simpa using h false
  have hz := OMA.P_mo_171524.cluster_zero
  rw [h1] at hz
  simp [eLocus] at hz
