import OMAStatements.S_mo_467738

open OMA.S_mo_467738

namespace OMA.P_mo_467738

lemma mvt_lower (φ φ' : ℝ → ℝ) (a b m : ℝ) (hab : a < b)
    (hd : ∀ z, HasDerivAt φ (φ' z) z)
    (hm : ∀ z ∈ Set.Icc a b, m ≤ |φ' z|) :
    m * (b - a) ≤ |φ b - φ a| := by
  have hcont : ContinuousOn φ (Set.Icc a b) :=
    fun z _ => (hd z).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope φ φ' hab hcont (fun z _ => hd z)
  have hpos : 0 < b - a := sub_pos.mpr hab
  have h1 : φ b - φ a = φ' c * (b - a) := by
    rw [hceq]; field_simp
  rw [h1, abs_mul, abs_of_pos hpos]
  exact mul_le_mul_of_nonneg_right (hm c ⟨hc.1.le, hc.2.le⟩) hpos.le

lemma comp_deriv (F : ℝ × ℝ → ℝ) (D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ))
    (hF : ∀ p, HasFDerivAt F (D p) p) (x v : ℝ → ℝ) (t : ℝ)
    (hx : HasDerivAt x (v t) t) :
    HasDerivAt (fun s => F (x s, s)) (D (x t, t) (v t, 1)) t := by
  have h2 : HasDerivAt (fun s : ℝ => (x s, s)) (v t, (1:ℝ)) t :=
    hx.prodMk (hasDerivAt_id t)
  exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (x s, s)) t (hF (x t, t)) h2

lemma slice_deriv (F : ℝ × ℝ → ℝ) (D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ))
    (hF : ∀ p, HasFDerivAt F (D p) p) (T z : ℝ) :
    HasDerivAt (fun s => F (s, T)) (D (z, T) (1, 0)) z := by
  have h2 : HasDerivAt (fun s : ℝ => (s, T)) ((1:ℝ), (0:ℝ)) z :=
    (hasDerivAt_id z).prodMk (hasDerivAt_const z T)
  exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, T)) z (hF (z, T)) h2

end OMA.P_mo_467738

theorem OMA.solution : type_of% @OMA.S_mo_467738.main := by
  intro F D hF x v y w T ε m hT hε hm hx hy hrx hry hslope
  have h0 : (0:ℝ) ∈ Set.Icc 0 T := ⟨le_refl _, hT⟩
  have hTT : T ∈ Set.Icc 0 T := ⟨hT, le_refl _⟩
  have hg : ‖(fun s => F (x s, s)) T - (fun s => F (x s, s)) 0‖ ≤ 0 * ‖T - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun t => D (x t, t) (v t, 1))
      (fun t ht => (OMA.P_mo_467738.comp_deriv F D hF x v t (hx t ht)).hasDerivWithinAt)
      (fun t ht => by
        have h := hrx t ht
        unfold residualDefect at h
        show ‖D (x t, t) (v t, 1)‖ ≤ 0
        rw [h, norm_zero])
      (convex_Icc 0 T) h0 hTT
  have hh : ‖(fun s => F (y s, s)) T - (fun s => F (y s, s)) 0‖ ≤ ε * ‖T - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun t => D (y t, t) (w t, 1))
      (fun t ht => (OMA.P_mo_467738.comp_deriv F D hF y w t (hy t ht)).hasDerivWithinAt)
      (fun t ht => by
        have h := hry t ht
        unfold residualDefect at h
        show ‖D (y t, t) (w t, 1)‖ ≤ ε
        rw [Real.norm_eq_abs]
        exact h)
      (convex_Icc 0 T) h0 hTT
  have hg' : |F (x T, T) - F (x 0, 0)| ≤ 0 := by
    have h := hg
    simp only [Real.norm_eq_abs, zero_mul] at h
    exact h
  have hh' : |F (y T, T) - F (y 0, 0)| ≤ ε * T := by
    have h := hh
    simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT] at h
    exact h
  have hgeq : F (x T, T) = F (x 0, 0) := by
    have h := abs_nonpos_iff.mp hg'
    linarith
  have key : m * |y T - x T| ≤ |F (y T, T) - F (x T, T)| := by
    rcases lt_trichotomy (x T) (y T) with h | h | h
    · have h3 := OMA.P_mo_467738.mvt_lower (fun z => F (z, T))
        (fun z => D (z, T) (1, 0)) (x T) (y T) m h
        (fun z => OMA.P_mo_467738.slice_deriv F D hF T z)
        (fun z hz => hslope z (by rw [Set.uIcc_of_le h.le]; exact hz))
      rw [abs_of_pos (sub_pos.mpr h)]
      exact h3
    · rw [h]
      simp
    · have h3 := OMA.P_mo_467738.mvt_lower (fun z => F (z, T))
        (fun z => D (z, T) (1, 0)) (y T) (x T) m h
        (fun z => OMA.P_mo_467738.slice_deriv F D hF T z)
        (fun z hz => hslope z (by rw [Set.uIcc_of_ge h.le]; exact hz))
      rw [abs_sub_comm (y T), abs_sub_comm (F (y T, T)), abs_of_pos (sub_pos.mpr h)]
      exact h3
  have tri : |F (y T, T) - F (x T, T)|
      ≤ |F (y T, T) - F (y 0, 0)| + |F (y 0, 0) - F (x 0, 0)| := by
    rw [hgeq]
    exact abs_sub_le (F (y T, T)) (F (y 0, 0)) (F (x 0, 0))
  linarith
