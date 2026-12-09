import OMAStatements.S_mo_347449

open OMA.S_mo_347449
open Set Filter Asymptotics NormedSpace
open scoped Topology

namespace OMA.P_mo_347449

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma growth {f f' : ℝ → E} {K r t : ℝ}
    (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hd : ∀ s, HasDerivAt f (f' s) s)
    (hb : ∀ s, ‖f s‖ < r → ‖f' s‖ ≤ K * ‖f s‖)
    (h0 : ‖f 0‖ * Real.exp (K*t) < r) :
    ∀ s ∈ Icc 0 t, ‖f s‖ ≤ ‖f 0‖ * Real.exp (K*t) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hbound (b : ℝ) (hb0 : 0 ≤ b) (hbt : b ≤ t)
      (hs : ∀ s ∈ Ico 0 b, ‖f s‖ < r) : ‖f b‖ ≤ ‖f 0‖ * Real.exp (K*t) := by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (K := K) (ε := 0) hc.continuousOn
      (fun s _ => (hd s).hasDerivWithinAt) (le_refl ‖f 0‖)
      (fun s hs' => by simpa using hb s (hs s hs')) b (show b ∈ Icc 0 b from ⟨hb0, le_rfl⟩)
    rw [gronwallBound_ε0, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbt hK)) (norm_nonneg _))
  have hsmall : ∀ s ∈ Icc 0 t, ‖f s‖ < r := by
    by_contra! hn
    obtain ⟨s, hs, hrs⟩ := hn
    let S := Icc (0 : ℝ) t ∩ {s | r ≤ ‖f s‖}
    have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const hc.norm)
    obtain ⟨b, hb, hmin⟩ := hS.exists_isLeast ⟨s, hs, hrs⟩
    have h := hbound b hb.1.1 hb.1.2 (fun u hu => by
      by_contra! hru
      exact (not_le_of_gt hu.2) (hmin (show u ∈ S from ⟨⟨hu.1, hu.2.le.trans hb.1.2⟩, hru⟩)))
    exact (not_le_of_gt (h.trans_lt h0)) hb.2
  intro s hs
  exact hbound s hs.1 hs.2 (fun u hu => hsmall u ⟨hu.1, hu.2.le.trans hs.2⟩)

variable [CompleteSpace E]

lemma positive_time (v : E → E) (p : E) (A : E →L[ℝ] E)
    (hv : HasFDerivAt v A p) (hp : v p = 0)
    (φ : ℝ → E → E) (hφ0 : ∀ x, φ 0 x = x)
    (hφ : ∀ x t, HasDerivAt (fun s => φ s x) (v (φ t x)) t)
    (t : ℝ) (ht : 0 ≤ t) :
    HasFDerivAt (φ t) (exp (t • A)) p := by
  let K := ‖A‖ + 1
  let C := Real.exp (K*t)
  have hK : 1 ≤ K := by dsimp [K]; linarith [norm_nonneg A]
  have hC : 0 < C := Real.exp_pos _
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  let η := min 1 (ε / (C*C))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (mul_pos hC hC))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η * (C*C) ≤ ε := (le_div_iff₀ (mul_pos hC hC)).mp (min_le_right _ _)
  obtain ⟨r, hr, hrem⟩ := Metric.eventually_nhds_iff.mp (isLittleO_iff.mp hv.isLittleO hη)
  have hrem' (x : E) (hx : ‖x-p‖ < r) : ‖v x - A (x-p)‖ ≤ η * ‖x-p‖ := by
    simpa [hp] using hrem (show dist x p < r by simpa [dist_eq_norm] using hx)
  have htraj (x : E) (hx : ‖x-p‖ * C < r) :
      ∀ s ∈ Icc 0 t, ‖φ s x - p‖ ≤ ‖x-p‖ * C := by
    have hb (s : ℝ) (hs : ‖φ s x - p‖ < r) : ‖v (φ s x)‖ ≤ K * ‖φ s x-p‖ := by
      have hh := hrem' (φ s x) hs
      calc
        ‖v (φ s x)‖ ≤ ‖v (φ s x) - A (φ s x - p)‖ + ‖A (φ s x - p)‖ := norm_le_norm_sub_add _ _
        _ ≤ η * ‖φ s x - p‖ + ‖A‖ * ‖φ s x - p‖ := add_le_add hh (A.le_opNorm _)
        _ ≤ K * ‖φ s x - p‖ := by dsimp [K]; nlinarith [mul_nonneg (sub_nonneg.mpr hη1) (norm_nonneg (φ s x-p))]
    simpa [hφ0, C] using growth ht (by linarith : 0 ≤ K)
      (fun s => (hφ x s).sub_const p) hb (by simpa [hφ0, C] using hx)
  have hfix : φ t p = p := by
    have h := htraj p (by simpa using hr) t ⟨ht, le_rfl⟩
    simp only [sub_self, norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    exact h
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨r / C, div_pos hr hC, ?_⟩
  intro x hx
  have hx' : ‖x-p‖ * C < r := (lt_div_iff₀ hC).mp (by simpa [dist_eq_norm] using hx)
  let g := fun s : ℝ => (exp (s • A)) (x-p)
  have hg (s : ℝ) : HasDerivAt g (A (g s)) s := by
    simpa [g] using (hasDerivAt_exp_smul_const' A s).clm_apply (hasDerivAt_const s (x-p))
  let f := fun s : ℝ => φ s x - p - g s
  have hf (s : ℝ) : HasDerivAt f (v (φ s x) - A (g s)) s :=
    ((hφ x s).sub_const p).sub (hg s)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  have h0 : f 0 = 0 := by simp [f, g, hφ0]
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hfc.continuousOn
    (fun s _ => (hf s).hasDerivWithinAt) (show ‖f 0‖ ≤ 0 by simp [h0])
    (K := K) (ε := η * (‖x-p‖ * C)) (a := 0) (b := t) (by
      intro s hs
      have hs' := htraj x hx' s ⟨hs.1, hs.2.le⟩
      have hr' := hrem' (φ s x) (hs'.trans_lt hx')
      have he : v (φ s x) - A (g s) = (v (φ s x) - A (φ s x-p)) + A (f s) := by
        simp only [f, map_sub]; abel
      rw [he]
      calc
        _ ≤ ‖v (φ s x) - A (φ s x-p)‖ + ‖A (f s)‖ := norm_add_le _ _
        _ ≤ η * (‖x-p‖ * C) + ‖A‖ * ‖f s‖ :=
          add_le_add (hr'.trans (mul_le_mul_of_nonneg_left hs' hη.le)) (A.le_opNorm _)
        _ ≤ K * ‖f s‖ + η * (‖x-p‖ * C) := by
          dsimp [K]; nlinarith [norm_nonneg (f s)]) t ⟨ht, le_rfl⟩
  simp only [gronwallBound_of_K_ne_0 (by linarith : K ≠ 0), sub_zero, zero_mul, zero_add] at h
  change ‖f t‖ ≤ η * (‖x-p‖ * C) / K * (C-1) at h
  have hD : 0 ≤ η * (‖x-p‖ * C) := by positivity
  have hd : η * (‖x-p‖ * C) / K ≤ η * (‖x-p‖ * C) :=
    (div_le_self hD hK)
  have hE : 0 ≤ C-1 := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (by linarith) ht))
  have hF := h.trans (mul_le_mul_of_nonneg_right hd hE)
  have hG := hF.trans (mul_le_mul_of_nonneg_left (sub_le_self C zero_le_one) hD)
  rw [hfix]
  change ‖f t‖ ≤ ε * ‖x-p‖
  calc
    _ ≤ η * (‖x-p‖ * C) * C := hG
    _ = (η * (C*C)) * ‖x-p‖ := by ring
    _ ≤ ε * ‖x-p‖ := mul_le_mul_of_nonneg_right hηε (norm_nonneg _)

end OMA.P_mo_347449

theorem OMA.solution : type_of% @OMA.S_mo_347449.main := by
  intro E _ _ _ v hv p hp φ hφ0 hφ t
  let A := fderiv ℝ v p
  have hA : HasFDerivAt v A p := (hv.differentiable (by norm_num) p).hasFDerivAt
  by_cases ht : 0 ≤ t
  · exact OMA.P_mo_347449.positive_time v p A hA hp φ hφ0 hφ t ht
  · have h := OMA.P_mo_347449.positive_time (fun x => -v x) p (-A) hA.neg
      (by simp [hp]) (fun s x => φ (-s) x) (by simpa using hφ0)
      (fun x s => by simpa [Function.comp_def] using (hφ x (-s)).scomp s (hasDerivAt_neg s)) (-t) (by linarith)
    simpa using h
