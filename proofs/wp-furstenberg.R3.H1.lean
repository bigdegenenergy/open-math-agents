import OMAReductions.R_wp_furstenberg_R3

open OMA.S_wp_furstenberg MeasureTheory

namespace OMA.FurstR3H1

lemma ia (g : C(Circle1, ℂ)) (ν : Measure Circle1) [IsFiniteMeasure ν] :
    Integrable (fun x => g x) ν :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma hvol : (volume : Measure Circle1) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

instance : IsProbabilityMeasure (volume : Measure Circle1) := by
  rw [hvol]; infer_instance

lemma vol_fourier (k : ℤ) (hk : k ≠ 0) : ∫ x : Circle1, fourier k x = 0 := by
  have h := integral_add_right_eq_self (μ := (volume : Measure Circle1))
    (fun x => fourier k x) (((1 : ℝ) / 2 / k : ℝ) : Circle1)
  simp only [fourier_add_half_inv_index hk one_pos, integral_neg] at h
  linear_combination (-1 / 2 : ℂ) * h

lemma cont (ν : Measure Circle1) [IsProbabilityMeasure ν] :
    Continuous (fun g : C(Circle1, ℂ) => ∫ x, g x ∂ν) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun g h => ?_)
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (ia g ν) (ia h ν)]
  have := norm_integral_le_of_norm_le_const (μ := ν) (C := ‖g - h‖)
    (f := fun x => g x - h x)
    (Filter.Eventually.of_forall fun x => by
      have := (g - h).norm_coe_le_norm x
      simpa using this)
  rw [probReal_univ, mul_one] at this
  simpa using this

theorem main : OMA.R_wp_furstenberg_R3.H1 := by
  intro μ hμ hF
  let S : Submodule ℂ C(Circle1, ℂ) :=
    { carrier := {g | ∫ x, g x ∂μ = ∫ x, g x}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, ContinuousMap.add_apply] at *
        rw [integral_add (ia a μ) (ia b μ), integral_add (ia a volume) (ia b volume), ha, hb]
      zero_mem' := by simp
      smul_mem' := by
        intro c a ha
        simp only [Set.mem_ofPred_eq, ContinuousMap.smul_apply, smul_eq_mul] at *
        rw [integral_const_mul, integral_const_mul, ha] }
  have hclosed : IsClosed (S : Set C(Circle1, ℂ)) := isClosed_eq (cont μ) (cont volume)
  have hspan : Submodule.span ℂ (Set.range (@fourier 1)) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    show ∫ x, fourier k x ∂μ = ∫ x, fourier k x
    by_cases hk : k = 0
    · subst hk
      simp
    · rw [hF k hk, vol_fourier k hk]
  have htop := Submodule.topologicalClosure_minimal _ hspan hclosed
  rw [span_fourier_closure_eq_top] at htop
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(Circle1, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hg : g ∈ S := htop Submodule.mem_top
  have h2 : ∫ x, (f x : ℂ) ∂μ = ∫ x, (f x : ℂ) := hg
  rw [integral_complex_ofReal, integral_complex_ofReal] at h2
  exact_mod_cast h2

end OMA.FurstR3H1

theorem OMA.solution : OMA.R_wp_furstenberg_R3.H1 := OMA.FurstR3H1.main
