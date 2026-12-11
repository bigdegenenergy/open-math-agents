import OMAStatements.S_arxiv_2410_16075

open OMA.S_arxiv_2410_16075

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_16075.main := by
  intro ι ρ₀ f T α t r hf ht hα hα' hr _
  let I := Set.Icc (t - r ^ 2) t
  let M := sSup ((fun s => |f s|) '' I)
  let D := sSup ((fun s => |deriv f s|) '' I)
  change timeHolder f α t r ≤ r ^ 2 * D ∧
    timeHolder f α t r ≤ (2 * M) ^ (1 - α) * (r ^ 2 * D) ^ α
  have hr2 : 0 < r ^ 2 := pow_pos hr _
  have htI : t ∈ I := ⟨by linarith, le_rfl⟩
  have hsub : I ⊆ Set.Iio T := fun _ hx => lt_of_le_of_lt hx.2 ht
  have hM : BddAbove ((fun s => |f s|) '' I) :=
    isCompact_Icc.bddAbove_image ((hf.continuousOn.mono hsub).abs)
  have hd := hf.continuousOn_deriv_of_isOpen isOpen_Iio le_rfl
  have hD : BddAbove ((fun s => |deriv f s|) '' I) :=
    isCompact_Icc.bddAbove_image ((hd.mono hsub).abs)
  have f_le (s : ℝ) (hs : s ∈ I) : |f s| ≤ M :=
    le_csSup hM ⟨s, hs, rfl⟩
  have d_le (s : ℝ) (hs : s ∈ I) : |deriv f s| ≤ D :=
    le_csSup hD ⟨s, hs, rfl⟩
  have hB : 0 ≤ r ^ 2 * D :=
    mul_nonneg hr2.le ((abs_nonneg _).trans (d_le t htI))
  have hβ : 0 ≤ 1 - α := by linarith
  have diff (s : ℝ) (hs : s ∈ I) : DifferentiableAt ℝ f s :=
    ((hf.differentiableOn (by simp)) s (hsub hs)).differentiableAt
      (isOpen_Iio.mem_nhds (hsub hs))
  have hb (s : ℝ) (hs : s ∈ Set.Ico (t - r ^ 2) t) :
      |f s - f t| / ((t - s) / r ^ 2) ^ α ≤ r ^ 2 * D ∧
      |f s - f t| / ((t - s) / r ^ 2) ^ α ≤
        (2 * M) ^ (1 - α) * (r ^ 2 * D) ^ α := by
    have hsI : s ∈ I := ⟨hs.1, hs.2.le⟩
    let x := (t - s) / r ^ 2
    have hx : 0 < x := div_pos (sub_pos.mpr hs.2) hr2
    have hx1 : x ≤ 1 := (div_le_one hr2).2 (by linarith [hs.1])
    have hxp : 0 < x ^ α := Real.rpow_pos_of_pos hx _
    have hA' : |f s - f t| ≤ 2 * M := by
      calc
        |f s - f t| ≤ |f s| + |f t|  := by simpa using (abs_sub_le (f s) 0 (f t))
        _ ≤ 2 * M := by linarith [f_le s hsI, f_le t htI]
    have hmv : ‖f s - f t‖ ≤ D * ‖s - t‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le diff
        (fun u hu => by simpa only [Real.norm_eq_abs] using d_le u hu)
        (convex_Icc _ _) htI hsI
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm s t,
      abs_of_nonneg (sub_nonneg.mpr hs.2.le)] at hmv
    have hscale : r ^ 2 * D * x = D * (t - s) := by
      dsimp [x]
      field_simp [ne_of_gt hr2]
      <;> ring
    have hB' : |f s - f t| ≤ r ^ 2 * D * x := hscale ▸ hmv
    change |f s - f t| / x ^ α ≤ r ^ 2 * D ∧
      |f s - f t| / x ^ α ≤ (2 * M) ^ (1 - α) * (r ^ 2 * D) ^ α
    constructor
    · apply (div_le_iff₀ hxp).2
      apply hB'.trans
      apply mul_le_mul_of_nonneg_left _ hB
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_ge hx hx1 (show α ≤ 1 by linarith))
    · apply (div_le_iff₀ hxp).2
      have hpow := mul_le_mul
        (Real.rpow_le_rpow (abs_nonneg _) hA' hβ)
        (Real.rpow_le_rpow (abs_nonneg _) hB' hα.le)
        (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg ((abs_nonneg _).trans hA') (1 - α))
      rw [← Real.rpow_add_of_nonneg (abs_nonneg _) hβ hα.le,
        show 1 - α + α = 1 by ring, Real.rpow_one,
        Real.mul_rpow hB hx.le, ← mul_assoc] at hpow
      exact hpow
  have hne : (Set.Ico (t - r ^ 2) t).Nonempty :=
    ⟨t - r ^ 2, le_rfl, by linarith⟩
  unfold timeHolder
  constructor <;> apply csSup_le (hne.image _)
  · rintro _ ⟨s, hs, rfl⟩
    exact (hb s hs).1
  · rintro _ ⟨s, hs, rfl⟩
    exact (hb s hs).2
