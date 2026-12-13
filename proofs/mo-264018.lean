import OMAStatements.S_mo_264018

open OMA.S_mo_264018

namespace OMA.P_mo_264018

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

instance : StarOrderedRing M.toStarSubalgebra := by
  refine StarOrderedRing.of_nonneg_iff' (fun {x y} h z => ?_) (fun x => ?_)
  · change (z : H →L[ℂ] H) + (x : H →L[ℂ] H) ≤
      (z : H →L[ℂ] H) + (y : H →L[ℂ] H)
    exact add_le_add_right (show (x : H →L[ℂ] H) ≤ (y : H →L[ℂ] H) from h) _
  · constructor
    · intro hx
      have hpos : (0 : H →L[ℂ] H) ≤ (x : H →L[ℂ] H) := hx
      let b : M.toStarSubalgebra :=
        ⟨CFC.sqrt (x : H →L[ℂ] H), by
          rw [CFC.sqrt_eq_real_sqrt _ hpos]
          exact cfcₙ_mem (𝕜' := ℂ) Real.sqrt x.property⟩
      refine ⟨b, Subtype.ext ?_⟩
      change (x : H →L[ℂ] H) = star (CFC.sqrt (x : H →L[ℂ] H)) * CFC.sqrt (x : H →L[ℂ] H)
      rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ hpos]
    · rintro ⟨b, rfl⟩
      change (0 : H →L[ℂ] H) ≤ star (b : H →L[ℂ] H) * (b : H →L[ℂ] H)
      exact star_mul_self_nonneg _

lemma trace_mono (τ : FaithfulNormalTracialState M) :
    Monotone (fun x => (τ.toLinearMap x).re) := by
  intro x y h
  have hp := (τ.positive (y - x) (sub_nonneg.mpr h)).1
  rw [map_sub, Complex.sub_re] at hp
  exact sub_nonneg.mp hp

lemma trace_log_rescale (τ : FaithfulNormalTracialState M)
    (x : M.toStarSubalgebra) (hx : IsStrictlyPositive x) {s : ℝ} (hs : 0 < s) :
    (τ.toLinearMap (CFC.log ((s / Real.exp (τ.toLinearMap (CFC.log x)).re) • x))).re =
      Real.log s := by
  have he := Real.exp_pos (τ.toLinearMap (CFC.log x)).re
  rw [CFC.log_smul' x (div_pos hs he) hx, map_add, Complex.add_re,
    Algebra.algebraMap_eq_smul_one, τ.toLinearMap.map_smul_of_tower,
    τ.normalized, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one,
    Real.log_div hs.ne' he.ne', Real.log_exp]
  ring

lemma exp_trace_log_add (τ : FaithfulNormalTracialState M)
    (x y : M.toStarSubalgebra) (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y) :
    Real.exp (τ.toLinearMap (CFC.log x)).re + Real.exp (τ.toLinearMap (CFC.log y)).re ≤
      Real.exp (τ.toLinearMap (CFC.log (x + y))).re := by
  let u := Real.exp (τ.toLinearMap (CFC.log x)).re
  let v := Real.exp (τ.toLinearMap (CFC.log y)).re
  let s := u + v
  have hu : 0 < u := Real.exp_pos _
  have hv : 0 < v := Real.exp_pos _
  have hs : 0 < s := add_pos hu hv
  have hw : u / s + v / s = 1 := by
    rw [← add_div]
    exact div_self hs.ne'
  have hmix : (u / s) • ((s / u) • x) + (v / s) • ((s / v) • y) = x + y := by
    rw [smul_smul, smul_smul]
    have hux : u / s * (s / u) = 1 := by field_simp
    have hvy : v / s * (s / v) = 1 := by field_simp
    rw [hux, hvy, one_smul, one_smul]
  have hc := (CFC.concaveOn_log (A := M.toStarSubalgebra)).2
    (x := (s / u) • x) (y := (s / v) • y)
    (hx.smul (div_pos hs hu)) (hy.smul (div_pos hs hv))
    (div_pos hu hs).le (div_pos hv hs).le hw
  rw [hmix] at hc
  have ht := trace_mono τ hc
  dsimp only at ht
  rw [map_add, Complex.add_re, τ.toLinearMap.map_smul_of_tower,
    τ.toLinearMap.map_smul_of_tower, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul] at ht
  have htx : (τ.toLinearMap (CFC.log ((s / u) • x))).re = Real.log s :=
    trace_log_rescale τ x hx hs
  have hty : (τ.toLinearMap (CFC.log ((s / v) • y))).re = Real.log s :=
    trace_log_rescale τ y hy hs
  rw [htx, hty, ← add_mul, hw, one_mul] at ht
  change s ≤ _
  rw [← Real.exp_log hs]
  exact Real.exp_le_exp.mpr ht

lemma determinant_le_shift (τ : FaithfulNormalTracialState M) (x : M.toStarSubalgebra)
    {r : ℝ} (hr : 0 < r) :
    fugledeKadisonDet τ x ≤ Real.exp (τ.toLinearMap (CFC.log (x + r • 1))).re := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    exact (Real.exp_pos _).le
  · exact ⟨r, hr, rfl⟩

lemma strictlyPositive_shift (x : M.toStarSubalgebra) (hx : 0 ≤ x)
    {r : ℝ} (hr : 0 < r) : IsStrictlyPositive (x + r • 1) :=
  IsStrictlyPositive.nonneg_add hx (isStrictlyPositive_one.smul hr)

end OMA.P_mo_264018

open OMA.P_mo_264018

theorem OMA.solution : type_of% @OMA.S_mo_264018.main := by
  intro H _ _ _ M _ _ τ A B hA hB
  unfold fugledeKadisonDet at ⊢
  change fugledeKadisonDet τ A + fugledeKadisonDet τ B ≤ _
  apply le_csInf
  · exact (Set.nonempty_Ioi (a := (0 : ℝ))).image _
  · rintro _ ⟨ε, hε, rfl⟩
    have hr : 0 < ε / 2 := half_pos hε
    have hsum : (A + (ε / 2) • 1) + (B + (ε / 2) • 1) = A + B + ε • 1 := by
      rw [add_add_add_comm, ← add_smul, add_halves]
    refine (add_le_add (determinant_le_shift τ A hr) (determinant_le_shift τ B hr)).trans ?_
    simpa only [hsum] using exp_trace_log_add τ _ _
      (strictlyPositive_shift A hA hr) (strictlyPositive_shift B hB hr)
