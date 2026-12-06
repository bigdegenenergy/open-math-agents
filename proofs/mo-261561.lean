import OMAStatements.S_mo_261561

open OMA.S_mo_261561 MeasureTheory Set

namespace OMA.P_mo_261561

lemma indicator_int (a d : ℝ) (ha : 0 ≤ a) :
    IntegrableOn ((Ioc (0 : ℝ) a).indicator (fun _ => d)) (Ioi (0 : ℝ)) ∧
    (∫ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) a).indicator (fun _ => d) t) = a * d := by
  have hs : Ioc (0 : ℝ) a ⊆ Ioi (0 : ℝ) := fun t ht => ht.1
  have hfin : (volume : Measure ℝ) (Ioc (0 : ℝ) a) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  constructor
  · have h : IntegrableOn (fun _ : ℝ => d) (Ioc 0 a) volume :=
      integrableOn_const hfin
    exact (h.integrable_indicator measurableSet_Ioc).integrableOn
  · rw [integral_indicator_const d measurableSet_Ioc, measureReal_restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr hs]
    simp [Measure.real, Real.volume_Ioc, ha, smul_eq_mul]

lemma ray_le {L : Type*} [Order.Frame L] (μ : ProbabilityValuation L)
    (hfaith : ∀ U V, μ.mass U = μ.mass (U ⊓ V) → U ≤ V)
    (f g : LowerRealMap L) (hf : IsProbabilityDensity μ f)
    (hg : IsProbabilityDensity μ g)
    (he : ∀ U, densityMass μ f U = densityMass μ g U) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a < b) : f.ray b ≤ g.ray a := by
  classical
  let U := f.ray b
  let V := U ⊓ g.ray a
  let d := μ.mass U - μ.mass V
  have hv : V ≤ U := inf_le_left
  have hd : 0 ≤ d := sub_nonneg.mpr (μ.monotone_mass hv)
  let D (h : LowerRealMap L) (t : ℝ) := profile μ h U t - profile μ h V t
  have hbounds (h : LowerRealMap L) (t : ℝ) : 0 ≤ D h t ∧ D h t ≤ d := by
    have h1 : V ⊓ h.ray t ≤ U ⊓ h.ray t := inf_le_inf_right _ hv
    have h2 : (U ⊓ h.ray t) ⊔ V ≤ U := sup_le inf_le_left hv
    have hm := μ.modular (U ⊓ h.ray t) V
    have hi : (U ⊓ h.ray t) ⊓ V = V ⊓ h.ray t := by
      calc
        _ = (U ⊓ V) ⊓ h.ray t := by ac_rfl
        _ = _ := by rw [inf_eq_right.mpr hv]
    rw [hi] at hm
    have hn := μ.monotone_mass h1
    have hp := μ.monotone_mass h2
    dsimp [D, profile, d]
    exact ⟨by linarith, by linarith⟩
  have hfi : IntegrableOn (D f) (Ioi (0 : ℝ)) := (hf.1 U).sub (hf.1 V)
  have hgi : IntegrableOn (D g) (Ioi (0 : ℝ)) := (hg.1 U).sub (hg.1 V)
  have hint (h : LowerRealMap L) (hh : IsProbabilityDensity μ h) :
      (∫ t in Ioi (0 : ℝ), D h t) = densityMass μ h U - densityMass μ h V :=
    integral_sub (hh.1 U) (hh.1 V)
  have hEq : (∫ t in Ioi (0 : ℝ), D f t) = (∫ t in Ioi (0 : ℝ), D g t) := by
    rw [hint f hf, hint g hg, he U, he V]
  have hb : 0 ≤ b := ha.trans hab.le
  have hl : b * d ≤ ∫ t in Ioi (0 : ℝ), D f t := by
    rw [← (indicator_int b d hb).2]
    apply setIntegral_mono_on (indicator_int b d hb).1 hfi measurableSet_Ioi
    intro t ht
    by_cases hmem : t ∈ Ioc (0 : ℝ) b
    · rw [indicator_of_mem hmem]
      have hU : U ≤ f.ray t := f.antitone_ray hmem.2
      have hV : V ≤ f.ray t := hv.trans hU
      simp [D, profile, inf_eq_left.mpr hU, inf_eq_left.mpr hV, d]
    · rw [indicator_of_notMem hmem]
      exact (hbounds f t).1
  have hu : (∫ t in Ioi (0 : ℝ), D g t) ≤ a * d := by
    rw [← (indicator_int a d ha).2]
    apply setIntegral_mono_on hgi (indicator_int a d ha).1 measurableSet_Ioi
    intro t ht
    by_cases hmem : t ∈ Ioc (0 : ℝ) a
    · rw [indicator_of_mem hmem]
      exact (hbounds g t).2
    · rw [indicator_of_notMem hmem]
      have hat : a ≤ t := by
        by_contra! hn
        exact hmem ⟨ht, hn.le⟩
      have hgt : g.ray t ≤ g.ray a := g.antitone_ray hat
      have hi : V ⊓ g.ray t = U ⊓ g.ray t := by
        dsimp [V]
        rw [inf_assoc, inf_eq_right.mpr hgt]
      simp [D, profile, hi]
  have hzero : d = 0 := by
    by_contra hn
    have hpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hn)
    have hlt := mul_lt_mul_of_pos_right hab hpos
    linarith [hEq]
  apply hfaith U (g.ray a)
  change μ.mass U = μ.mass V
  exact sub_eq_zero.mp hzero

lemma all_rays_le {L : Type*} [Order.Frame L] (μ : ProbabilityValuation L)
    (hfaith : ∀ U V, μ.mass U = μ.mass (U ⊓ V) → U ≤ V)
    (f g : LowerRealMap L) (hf : IsProbabilityDensity μ f)
    (hg : IsProbabilityDensity μ g)
    (he : ∀ U, densityMass μ f U = densityMass μ g U) :
    ∀ a, f.ray a ≤ g.ray a := by
  intro a
  by_cases ha : a < 0
  · rw [g.negative_ray a ha]
    exact le_top
  · rw [f.rounded a]
    exact iSup_le fun b => ray_le μ hfaith f g hf hg he a b (le_of_not_gt ha) b.property

end OMA.P_mo_261561

open OMA.P_mo_261561

theorem OMA.solution : type_of% @OMA.S_mo_261561.main := by
  intro L inst μ hfaith f g hf hg he
  have h : f.ray = g.ray := funext fun a => le_antisymm
    (all_rays_le μ hfaith f g hf hg he a)
    (all_rays_le μ hfaith g f hg hf (fun U => (he U).symm) a)
  cases f
  cases g
  cases h
  rfl
