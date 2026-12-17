import OMAStatements.S_mo_302814

open Set MeasureTheory
open OMA.S_mo_302814

namespace OMA.P_mo_302814

lemma middle_estimate {d : ℕ} {Ω ω : Set (Space d)} {T : ℝ}
    (hΩ : IsCompact (closure Ω)) (hω : ω ⊆ Ω) (hT : 0 < T) :
    MiddleEstimate Ω ω T := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro u hu
  rw [one_mul]
  unfold observation
  have hfun : ContinuousOn (fun z : Space d × ℝ => u z.1 z.2 ^ 2)
      (closure Ω ×ˢ Icc 0 T) := hu.1.pow 2
  have hi : IntegrableOn (fun z : Space d × ℝ => u z.1 z.2 ^ 2)
      (ω ×ˢ Ioo 0 T) volume :=
    (hfun.integrableOn_compact (hΩ.prod isCompact_Icc)).mono_set
      (Set.prod_mono (hω.trans subset_closure) Ioo_subset_Icc_self)
  have hsub : ω ×ˢ Ioo (T / 4) (3 * T / 4) ⊆ ω ×ˢ Ioo 0 T := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  exact setIntegral_mono_set hi
    (Filter.Eventually.of_forall fun z => sq_nonneg (u z.1 z.2))
    (Filter.Eventually.of_forall hsub)

def coord : Space 1 ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ

def domain : Set (Space 1) := coord ⁻¹' Ioo 0 Real.pi

def sensor : Set (Space 1) := coord ⁻¹' Ioo (Real.pi / 4) (Real.pi / 2)

lemma domain_open : IsOpen domain := isOpen_Ioo.preimage coord.continuous

lemma domain_connected : IsConnected domain :=
  coord.isConnected_preimage.mpr (isConnected_Ioo Real.pi_pos)

lemma domain_compact : IsCompact (closure domain) := by
  unfold domain
  rw [← coord.preimage_closure, closure_Ioo Real.pi_pos.ne]
  exact coord.isCompact_preimage.mpr isCompact_Icc

lemma sensor_open : IsOpen sensor := isOpen_Ioo.preimage coord.continuous

lemma sensor_nonempty : sensor.Nonempty := by
  obtain ⟨y, hy⟩ := nonempty_Ioo.mpr (show Real.pi / 4 < Real.pi / 2 by linarith [Real.pi_pos])
  exact ⟨coord.symm y, by simpa [sensor] using hy⟩

lemma sensor_subset : sensor ⊆ domain := by
  intro x hx
  change coord x ∈ Ioo (Real.pi / 4) (Real.pi / 2) at hx
  exact ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩

noncomputable def profile (n : ℕ) (y : ℝ) : ℝ := Real.sin ((n : ℝ) * y)

noncomputable def timeFactor (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp ((n : ℝ) ^ 2 * (t - 1))

noncomputable def mode (n : ℕ) (x : Space 1) (t : ℝ) : ℝ :=
  profile n (x 0) * timeFactor n t

lemma mode_time (n : ℕ) (x : Space 1) (t : ℝ) :
    HasDerivAt (mode n x) ((n : ℝ) ^ 2 * mode n x t) t := by
  have h : HasDerivAt (mode n x)
      (profile n (x 0) * (timeFactor n t * (n : ℝ) ^ 2)) t := by
    change HasDerivAt (fun y => profile n (x 0) * timeFactor n y) _ t
    simpa only [timeFactor, id, mul_one] using
      ((((hasDerivAt_id t).sub_const 1).const_mul ((n : ℝ) ^ 2)).exp.const_mul
        (profile n (x 0)))
  convert h using 1
  unfold mode
  ring

lemma profile_second (n : ℕ) (A y : ℝ) :
    deriv (deriv (fun z => profile n z * A)) y = -((n : ℝ) ^ 2) * (profile n y * A) := by
  have first (z : ℝ) :
      deriv (fun w => profile n w * A) z = Real.cos ((n : ℝ) * z) * ((n : ℝ) * A) := by
    have h : HasDerivAt (fun w => profile n w * A)
        ((Real.cos ((n : ℝ) * z) * (n : ℝ)) * A) z := by
      simpa only [profile, id, mul_one] using
        (((hasDerivAt_id z).const_mul (n : ℝ)).sin.mul_const A)
    rw [h.deriv, mul_assoc]
  rw [show deriv (fun z => profile n z * A) = _ from funext first]
  have h : HasDerivAt (fun z => Real.cos ((n : ℝ) * z) * ((n : ℝ) * A))
      ((-profile n y * (n : ℝ)) * ((n : ℝ) * A)) y := by
    simpa only [profile, id, mul_one] using
      (((hasDerivAt_id y).const_mul (n : ℝ)).cos.mul_const ((n : ℝ) * A))
  rw [h.deriv]
  ring

lemma mode_solution (n : ℕ) : IsSolution domain 1 (mode n) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold mode profile timeFactor
    fun_prop
  · intro x hx t _
    rw [domain, ← coord.preimage_frontier, frontier_Ioo Real.pi_pos] at hx
    change x 0 ∈ ({0, Real.pi} : Set ℝ) at hx
    rcases (show x 0 = 0 ∨ x 0 = Real.pi by simpa using hx) with h | h
    · simp [mode, profile, h]
    · simp [mode, profile, h, Real.sin_nat_mul_pi]
  · intro x _ t _
    have hspace : (fun y => mode n (Function.update x 0 y) t) =
        fun y => profile n y * timeFactor n t := by
      funext y
      simp [mode, Function.update_self]
    refine ⟨(mode_time n x t).differentiableAt, ?_, ?_⟩
    · intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rw [hspace]
      unfold profile
      fun_prop
    · rw [Fin.sum_univ_one, hspace, (mode_time n x t).deriv, profile_second, mode]
      ring

lemma spatial_integral (n : ℕ) (s : Set ℝ) :
    (∫ x in coord ⁻¹' s, profile n (x 0) ^ 2) = ∫ y in s, profile n y ^ 2 :=
  (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding (fun y => profile n y ^ 2) s

lemma full_profile_energy (n : ℕ) (hn : 0 < n) :
    (∫ y in Ioo 0 Real.pi, profile n y ^ 2) = Real.pi / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hscale :
      (n : ℝ) * (∫ y in (0 : ℝ)..Real.pi, profile n y ^ 2) =
        (n : ℝ) * (Real.pi / 2) := by
    unfold profile
    rw [intervalIntegral.mul_integral_comp_mul_left (f := fun y => Real.sin y ^ 2)]
    simp [Real.sin_nat_mul_pi]
    ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  exact mul_left_cancel₀ hn'.ne' hscale

lemma terminal_energy (n : ℕ) (hn : 0 < n) :
    sliceEnergy domain (mode n) 1 = Real.pi / 2 := by
  unfold sliceEnergy domain
  simp only [mode, timeFactor, sub_self, mul_zero, Real.exp_zero, mul_one]
  rw [spatial_integral, full_profile_energy n hn]

lemma time_integral_bound (n : ℕ) (hn : 0 < n) :
    (∫ t in Ioo (0 : ℝ) 1, timeFactor n t ^ 2) ≤ (2 * (n : ℝ) ^ 2)⁻¹ := by
  let a : ℝ := 2 * (n : ℝ) ^ 2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < a := by dsimp [a]; positivity
  have heq :
      (∫ t in Ioo (0 : ℝ) 1, timeFactor n t ^ 2) =
        ∫ t in (0 : ℝ)..1, Real.exp (a * t + -a) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t _
    change timeFactor n t ^ 2 = Real.exp (a * t + -a)
    unfold timeFactor
    rw [sq, ← Real.exp_add]
    congr 1
    dsimp [a]
    ring
  have hscale : a * (∫ t in (0 : ℝ)..1, Real.exp (a * t + -a)) = 1 - Real.exp (-a) := by
    rw [intervalIntegral.mul_integral_comp_mul_add (f := Real.exp), integral_exp]
    simp
  rw [heq, ← one_div]
  apply (le_div_iff₀ ha).mpr
  rw [mul_comm, hscale]
  linarith [Real.exp_pos (-a)]

lemma mode_observation_bound (n : ℕ) (hn : 0 < n) :
    observation sensor (mode n) 0 1 ≤ Real.pi / 2 * (2 * (n : ℝ) ^ 2)⁻¹ := by
  unfold observation mode
  simp only [mul_pow]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun x : Space 1 => profile n (x 0) ^ 2)
    (fun t => timeFactor n t ^ 2) sensor (Ioo 0 1), sensor, spatial_integral]
  have hprofile :
      (∫ y in Ioo (Real.pi / 4) (Real.pi / 2), profile n y ^ 2) ≤
        ∫ y in Ioo 0 Real.pi, profile n y ^ 2 := by
    have hcont : Continuous (fun y => profile n y ^ 2) := by
      unfold profile
      fun_prop
    apply setIntegral_mono_set
      ((hcont.continuousOn.integrableOn_Icc (a := 0) (b := Real.pi)).mono_set Ioo_subset_Icc_self)
    · exact Filter.Eventually.of_forall (fun _ => sq_nonneg _)
    · apply Filter.Eventually.of_forall
      intro y hy
      exact ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, Real.pi_pos]⟩
  rw [full_profile_energy n hn] at hprofile
  exact mul_le_mul hprofile (time_integral_bound n hn)
    (integral_nonneg fun _ => sq_nonneg _) (by positivity)

lemma terminal_estimate_false : ¬ EndpointEstimate domain sensor 1 1 := by
  rintro ⟨C, hC, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (C + 1)
  have hn' : (0 : ℝ) < n := by linarith
  have hn0 : 0 < n := by exact_mod_cast hn'
  have hlarge : C < 2 * (n : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hlt : C / (2 * (n : ℝ) ^ 2) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    simpa using hlarge
  have hm := h (mode n) (mode_solution n)
  rw [terminal_energy n hn0] at hm
  apply (not_lt_of_ge hm)
  calc
    C * observation sensor (mode n) 0 1 ≤ C * (Real.pi / 2 * (2 * (n : ℝ) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left (mode_observation_bound n hn0) hC.le
    _ = Real.pi / 2 * (C / (2 * (n : ℝ) ^ 2)) := by rw [div_eq_mul_inv C]; ring
    _ < Real.pi / 2 := by
      simpa using mul_lt_mul_of_pos_left hlt (show 0 < Real.pi / 2 by positivity)

end OMA.P_mo_302814

open OMA.P_mo_302814

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302814.main) := by
  intro h
  have hequiv := (h 1 (by decide) domain sensor 1 domain_open domain_connected domain_compact
    sensor_open sensor_nonempty sensor_subset zero_lt_one).2
  exact terminal_estimate_false (hequiv.mpr (middle_estimate domain_compact sensor_subset zero_lt_one))
