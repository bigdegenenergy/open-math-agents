import OMAStatements.S_mo_126556

open OMA.S_mo_126556

namespace OMA.P_mo_126556

lemma reaction_derivative : HasDerivAt reaction 1 1 := by
  change HasDerivAt (fun u : ℝ => u * Real.log u) 1 1
  have hlog := Real.hasDerivAt_log (show (1 : ℝ) ≠ 0 by norm_num)
  simpa using (hasDerivAt_id' (1 : ℝ)).fun_mul hlog

lemma characteristic_derivative {u : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry u)) (y t : ℝ) :
    HasDerivAt (fun s => u s (y + s))
      (fderiv ℝ (Function.uncurry u) (t, y + t) (1, 1)) t := by
  have hline := (hasDerivAt_id' t).prodMk ((hasDerivAt_id' t).const_add y)
  exact (hu (t, y + t)).hasFDerivAt.comp_hasDerivAt t hline

lemma transport_along_characteristic {g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : SolvesTransport g u) (y t : ℝ) :
    HasDerivAt (fun s => u s (y + s)) (g (u t (y + t))) t := by
  rw [← hu.2 t (y + t)]
  exact characteristic_derivative hu.1 y t

lemma transport_of_characteristics {g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry u))
    (hchar : ∀ y t, HasDerivAt (fun s => u s (y + s)) (g (u t (y + t))) t) :
    SolvesTransport g u := by
  refine ⟨hu, fun t x => ?_⟩
  have h := (characteristic_derivative hu (x - t) t).unique (hchar (x - t) t)
  rwa [sub_add_cancel] at h

lemma exp_growth {z : ℝ → ℝ} (hz : ∀ t, HasDerivAt z (z t) t) (t : ℝ) :
    z t = Real.exp t * z 0 := by
  have hconst (s : ℝ) : HasDerivAt (fun r => Real.exp (-r) * z r) 0 s := by
    have hneg : HasDerivAt (fun r : ℝ => -r) (-1) s := (hasDerivAt_id' s).neg
    have hzero : Real.exp (-s) * (-1) * z s + Real.exp (-s) * z s = 0 := by ring
    simpa only [hzero] using hneg.exp.fun_mul (hz s)
  have h := is_const_of_deriv_eq_zero (fun s => (hconst s).differentiableAt)
    (fun s => (hconst s).deriv) t 0
  simp only [neg_zero, Real.exp_zero, one_mul] at h
  calc
    z t = Real.exp t * (Real.exp (-t) * z t) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp t * z 0 := by rw [h]

lemma evolution_solves {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hpos : ∀ x, 0 < f x) :
    SolvesTransport reaction (evolution f) := by
  apply transport_of_characteristics
  · have hlog := hf.log (fun x => (hpos x).ne')
    have hsub : Differentiable ℝ (fun p : ℝ × ℝ => p.2 - p.1) :=
      differentiable_snd.sub differentiable_fst
    exact (differentiable_fst.exp.mul (hlog.comp hsub)).exp
  · intro y t
    have h := ((Real.hasDerivAt_exp t).mul_const (Real.log (f y))).exp
    simpa [evolution, reaction, add_sub_cancel_right, Real.log_exp] using h

lemma equilibrium_solves : SolvesTransport reaction (fun _ _ => 1) := by
  have h := evolution_solves (f := fun _ => 1) (differentiable_const 1) (fun _ => zero_lt_one)
  have heq : evolution (fun _ => 1) = fun _ _ => 1 := by
    funext t x
    simp [evolution]
  rwa [heq] at h

lemma evolution_iff {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hpos : ∀ x, 0 < f x) (u : ℝ → ℝ → ℝ) :
    (SolvesTransport reaction u ∧ (∀ t x, 0 < u t x) ∧ u 0 = f) ↔ u = evolution f := by
  constructor
  · rintro ⟨hu, hup, hinit⟩
    funext t x
    have hlog (y s : ℝ) :
        HasDerivAt (fun r => Real.log (u r (y + r))) (Real.log (u s (y + s))) s := by
      have h := (transport_along_characteristic hu y s).log (hup s (y + s)).ne'
      simpa [reaction, mul_comm (u s (y + s)), (hup s (y + s)).ne'] using h
    have h := exp_growth (hlog (x - t)) t
    simp only [sub_add_cancel, add_zero, hinit] at h
    rw [← Real.exp_log (hup t x), h]
    rfl
  · rintro rfl
    refine ⟨evolution_solves hf hpos, fun _ _ => Real.exp_pos _, ?_⟩
    funext x
    simp [evolution, Real.exp_log (hpos x)]

lemma tangent_solves {v : ℝ → ℝ} (hv : Differentiable ℝ v) :
    SolvesTransport id (tangentEvolution v) := by
  apply transport_of_characteristics
  · have hsub : Differentiable ℝ (fun p : ℝ × ℝ => p.2 - p.1) :=
      differentiable_snd.sub differentiable_fst
    exact differentiable_fst.exp.mul (hv.comp hsub)
  · intro y t
    simpa [tangentEvolution, add_sub_cancel_right] using
      (Real.hasDerivAt_exp t).mul_const (v y)

lemma tangent_iff {v : ℝ → ℝ} (hv : Differentiable ℝ v) (w : ℝ → ℝ → ℝ) :
    (SolvesTransport (fun z => deriv reaction 1 * z) w ∧ w 0 = v) ↔
      w = tangentEvolution v := by
  rw [reaction_derivative.deriv]
  simp only [one_mul]
  constructor
  · rintro ⟨hw, hinit⟩
    funext t x
    have h (s : ℝ) := transport_along_characteristic hw (x - t) s
    have hval := exp_growth h t
    simpa [tangentEvolution, hinit] using hval
  · rintro rfl
    refine ⟨tangent_solves hv, ?_⟩
    funext x
    simp [tangentEvolution]

lemma variation_derivative (v : ℝ → ℝ) (t x : ℝ) :
    HasDerivAt (fun ε => evolution (fun y => Real.exp (ε * v y)) t x)
      (tangentEvolution v t x) 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (v (x - t))).const_mul (Real.exp t)).exp
  simpa [evolution, tangentEvolution] using h

lemma abs_tangent (v : ℝ → ℝ) (t x : ℝ) :
    |tangentEvolution v t x| = Real.exp t * |v (x - t)| := by
  rw [tangentEvolution, abs_mul, abs_of_pos (Real.exp_pos t)]

lemma tangent_norm {v : ℝ → ℝ} (hv : BoundedProfile v) (t : ℝ) :
    BoundedProfile (tangentEvolution v t) ∧
      supNorm (tangentEvolution v t) = Real.exp t * supNorm v := by
  have hup (x : ℝ) : |tangentEvolution v t x| ≤ Real.exp t * supNorm v := by
    rw [abs_tangent]
    exact mul_le_mul_of_nonneg_left (le_csSup hv ⟨x - t, rfl⟩) (Real.exp_pos t).le
  have hb : BoundedProfile (tangentEvolution v t) := by
    refine ⟨Real.exp t * supNorm v, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hup x
  refine ⟨hb, le_antisymm ?_ ?_⟩
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x, rfl⟩
    exact hup x
  · rw [mul_comm]
    apply (le_div_iff₀ (Real.exp_pos t)).mp
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x, rfl⟩
    apply (le_div_iff₀ (Real.exp_pos t)).mpr
    have hx : |tangentEvolution v t (x + t)| ≤ supNorm (tangentEvolution v t) :=
      le_csSup hb ⟨x + t, rfl⟩
    simpa [abs_tangent, add_sub_cancel_right, mul_comm] using hx

lemma tangent_exponent {v : ℝ → ℝ} (hv : BoundedProfile v) (hne : v ≠ 0) :
    (∀ t, supNorm (tangentEvolution v t) = Real.exp t * supNorm v) ∧
      HasLyapunovExponent (tangentEvolution v) 1 := by
  obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  have hpos : 0 < supNorm v := (abs_pos.mpr hx).trans_le (le_csSup hv ⟨x, rfl⟩)
  have hnorm (t : ℝ) := (tangent_norm hv t).2
  refine ⟨hnorm, fun t => ⟨(tangent_norm hv t).1, ?_⟩, ?_⟩
  · rw [hnorm]
    exact mul_pos (Real.exp_pos t) hpos
  · apply Filter.Tendsto.congr' _ (tendsto_const_nhds (x := (1 : ℝ)))
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [hnorm t, hnorm 0, Real.exp_zero, one_mul, mul_div_cancel_right₀ _ hpos.ne',
      Real.log_exp, div_self ht.ne']

end OMA.P_mo_126556

open OMA.P_mo_126556

theorem OMA.solution : type_of% @OMA.S_mo_126556.main := by
  refine ⟨?_, equilibrium_solves, reaction_derivative, fun _ => evolution_iff,
    fun _ => tangent_iff, variation_derivative, fun _ _ => tangent_exponent⟩
  simpa [reaction] using (mul_pos (by norm_num : 0 < (2 : ℝ))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))).ne'
