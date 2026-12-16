import OMAStatements.S_mo_363298
import Mathlib

open OMA.S_mo_363298

namespace OMA.P_mo_363298

open MeasureTheory Set Real

lemma lIoi (a c : ℝ) (ha : a < 0) :
    ∫⁻ x in Ioi c, ENNReal.ofReal (exp (a * x)) = ENNReal.ofReal (exp (a * c) / (-a)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi ha c)
    (Filter.Eventually.of_forall (fun x => (exp_pos _).le)), integral_exp_mul_Ioi ha, neg_div,
    div_neg]

lemma lIic (a c : ℝ) (ha : 0 < a) :
    ∫⁻ x in Iic c, ENNReal.ofReal (exp (a * x)) = ENNReal.ofReal (exp (a * c) / a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic ha c)
    (Filter.Eventually.of_forall (fun x => (exp_pos _).le)), integral_exp_mul_Iic ha]

lemma lIoo (f : ℝ → ℝ) (hf : Continuous f) (hpos : ∀ x, 0 ≤ f x) (a b : ℝ) (hab : a ≤ b) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal ((hf.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
      (Filter.Eventually.of_forall hpos)]

lemma iexp (c T : ℝ) (hc : c ≠ 0) :
    ∫ x in (0:ℝ)..T, exp (c * x) = (exp (c * T) - 1) / c := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => exp x) hc, integral_exp]
  simp only [mul_zero, exp_zero, smul_eq_mul]
  field_simp

lemma split (g : ℝ → ENNReal) (T : ℝ) (hT : 0 < T) :
    ∫⁻ s in Ioi 0, g s ≤ (∫⁻ s in Ioo 0 T, g s) + ∫⁻ s in Ioi T, g s := by
  calc ∫⁻ s in Ioi 0, g s ≤ ∫⁻ s in (Ioo 0 T ∪ {T}) ∪ Ioi T, g s := by
        apply lintegral_mono_set
        intro x hx
        rcases lt_trichotomy x T with h | h | h
        · exact Or.inl (Or.inl ⟨hx, h⟩)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    _ ≤ (∫⁻ s in Ioo 0 T ∪ {T}, g s) + ∫⁻ s in Ioi T, g s := lintegral_union_le _ _ _
    _ ≤ ((∫⁻ s in Ioo 0 T, g s) + ∫⁻ s in ({T} : Set ℝ), g s) + ∫⁻ s in Ioi T, g s := by
        gcongr; exact lintegral_union_le _ _ _
    _ = (∫⁻ s in Ioo 0 T, g s) + ∫⁻ s in Ioi T, g s := by
        rw [lintegral_singleton, Real.volume_singleton, mul_zero, add_zero]

lemma labs (k y : ℝ) (hk : 0 < k) (S : Set ℝ) :
    ∫⁻ x in S, ENNReal.ofReal (exp (-k * |y - x|)) ≤ ENNReal.ofReal (2 / k) := by
  have h1 : exp (-k * y) * exp (k * y) = 1 := by rw [← exp_add]; simp
  calc ∫⁻ x in S, ENNReal.ofReal (exp (-k * |y - x|))
      ≤ ∫⁻ x, ENNReal.ofReal (exp (-k * |y - x|)) := setLIntegral_le_lintegral _ _
    _ ≤ (∫⁻ x in Iic y, ENNReal.ofReal (exp (-k * |y - x|))) +
        ∫⁻ x in Ioi y, ENNReal.ofReal (exp (-k * |y - x|)) := by
        rw [← setLIntegral_univ, ← Set.Iic_union_Ioi (a := y)]
        exact lintegral_union_le _ _ _
    _ = ENNReal.ofReal (exp (-k * y)) * ENNReal.ofReal (exp (k * y) / k) +
        ENNReal.ofReal (exp (k * y)) * ENNReal.ofReal (exp (-k * y) / (- -k)) := by
        congr 1
        · rw [setLIntegral_congr_fun measurableSet_Iic
            (g := fun x => ENNReal.ofReal (exp (-k * y)) * ENNReal.ofReal (exp (k * x)))
            (fun x hx => ?_), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lIic k y hk]
          simp only
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add,
            abs_of_nonneg (sub_nonneg.2 (show x ≤ y from hx))]
          congr 2; ring
        · rw [setLIntegral_congr_fun measurableSet_Ioi
            (g := fun x => ENNReal.ofReal (exp (k * y)) * ENNReal.ofReal (exp (-k * x)))
            (fun x hx => ?_), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lIoi (-k) y (by linarith)]
          simp only
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add,
            abs_of_neg (sub_neg.2 (show y < x from hx))]
          congr 2; ring
    _ = ENNReal.ofReal (2 / k) := by
        rw [neg_neg, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [show exp (-k * y) * (exp (k * y) / k) + exp (k * y) * (exp (-k * y) / k)
          = (exp (-k * y) * exp (k * y)) * (2 / k) by ring, h1, one_mul]

lemma oe (a b : ℝ) :
    ENNReal.ofReal (exp a * |b|) = ENNReal.ofReal (exp a) * ENNReal.ofReal |b| :=
  ENNReal.ofReal_mul (exp_pos a).le

end OMA.P_mo_363298

open MeasureTheory Set Real OMA.P_mo_363298 in
theorem OMA.solution : type_of% @OMA.S_mo_363298.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k T lam0 M N hk hT hM hN hbound
    have hexp1 : ∀ s, 0 < s → exp (-k * s) ≤ 1 := fun s hs =>
      exp_le_one_iff.2 (by nlinarith)
    -- bound on A
    have hA : ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (exp (-k * s) * |N s|) ≤
        l1NormReal T N + ENNReal.ofReal (M / k) := by
      calc ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (exp (-k * s) * |N s|)
          ≤ (∫⁻ s in Ioo 0 T, ENNReal.ofReal (exp (-k * s) * |N s|)) +
            ∫⁻ s in Ioi T, ENNReal.ofReal (exp (-k * s) * |N s|) := split _ T hT
        _ ≤ l1NormReal T N + ∫⁻ s in Ioi T, ENNReal.ofReal M * ENNReal.ofReal (exp (-k * s)) := by
          apply add_le_add
          · apply setLIntegral_mono (by fun_prop)
            intro s hs
            apply ENNReal.ofReal_le_ofReal
            exact mul_le_of_le_one_left (abs_nonneg _) (hexp1 s hs.1)
          · apply setLIntegral_mono (by fun_prop)
            intro s hs
            rw [← ENNReal.ofReal_mul hM]
            apply ENNReal.ofReal_le_ofReal
            rw [mul_comm M]
            exact mul_le_mul_of_nonneg_left (hbound s hs) (exp_pos _).le
        _ = l1NormReal T N + ENNReal.ofReal M * ENNReal.ofReal (exp (-k * T) / k) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lIoi (-k) T (by linarith), neg_neg]
        _ ≤ l1NormReal T N + ENNReal.ofReal (M / k) := by
          gcongr
          rw [← ENNReal.ofReal_mul hM]
          apply ENNReal.ofReal_le_ofReal
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hM (hexp1 T hT)) hk.le
    refine ⟨?_, ?_⟩
    · -- L1 bound
      have I1 : ∫⁻ t in Ioo (0:ℝ) T, ENNReal.ofReal (exp (-k * t)) ≤ ENNReal.ofReal (1 / k) := by
        calc ∫⁻ t in Ioo (0:ℝ) T, ENNReal.ofReal (exp (-k * t))
            ≤ ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (exp (-k * t)) :=
              lintegral_mono_set Ioo_subset_Ioi_self
          _ = ENNReal.ofReal (1 / k) := by
              rw [lIoi (-k) 0 (by linarith)]; simp
      have hm : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (exp (-k * |p.1 - p.2|) * |N p.2|)) := by fun_prop
      have hF : ∫⁻ t in Ioo (0:ℝ) T, ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (exp (-k * |t - s|) * |N s|)
          ≤ ENNReal.ofReal (2 / k) * l1NormReal T N + ENNReal.ofReal (M / k ^ 2) := by
        rw [lintegral_lintegral_swap hm.aemeasurable]
        have hx : exp (k * T) * exp (-k * T) = 1 := by rw [← exp_add]; simp
        calc ∫⁻ s in Ioi (0:ℝ), ∫⁻ t in Ioo (0:ℝ) T, ENNReal.ofReal (exp (-k * |t - s|) * |N s|)
            ≤ (∫⁻ s in Ioo 0 T, ∫⁻ t in Ioo (0:ℝ) T, ENNReal.ofReal (exp (-k * |t - s|) * |N s|)) +
              ∫⁻ s in Ioi T, ∫⁻ t in Ioo (0:ℝ) T, ENNReal.ofReal (exp (-k * |t - s|) * |N s|) :=
              split _ T hT
          _ ≤ (∫⁻ s in Ioo 0 T, ENNReal.ofReal (2 / k) * ENNReal.ofReal |N s|) +
              ∫⁻ s in Ioi T, ENNReal.ofReal (M * exp (k * T) / k) *
                ENNReal.ofReal (exp (-k * s)) := by
            apply add_le_add
            · apply setLIntegral_mono (by fun_prop)
              intro s hs
              simp_rw [oe]
              rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
              gcongr
              calc ∫⁻ t in Ioo (0:ℝ) T, ENNReal.ofReal (exp (-k * |t - s|))
                  = ∫⁻ t in Ioo (0:ℝ) T, ENNReal.ofReal (exp (-k * |s - t|)) := by
                    simp_rw [abs_sub_comm]
                _ ≤ _ := labs k s hk _
            · apply setLIntegral_mono (by fun_prop)
              intro s hs
              calc ∫⁻ t in Ioo (0:ℝ) T, ENNReal.ofReal (exp (-k * |t - s|) * |N s|)
                  ≤ ∫⁻ t in Ioo (0:ℝ) T, ENNReal.ofReal (M * exp (-k * s)) *
                      ENNReal.ofReal (exp (k * t)) := by
                    apply setLIntegral_mono (by fun_prop)
                    intro t ht
                    rw [← ENNReal.ofReal_mul (by positivity)]
                    apply ENNReal.ofReal_le_ofReal
                    have hs' : T < s := hs
                    rw [abs_of_neg (by linarith [ht.2] : t - s < 0),
                      show M * exp (-k * s) * exp (k * t) = exp (-k * -(t - s)) * M by
                        rw [mul_assoc, ← exp_add]; ring_nf]
                    exact mul_le_mul_of_nonneg_left (hbound s hs') (exp_pos _).le
                _ ≤ ∫⁻ t in Iic T, ENNReal.ofReal (M * exp (-k * s)) *
                      ENNReal.ofReal (exp (k * t)) := lintegral_mono_set (fun x hx => (show x ≤ T from hx.2.le))
                _ = ENNReal.ofReal (M * exp (k * T) / k) * ENNReal.ofReal (exp (-k * s)) := by
                    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lIic k T hk,
                      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                    congr 1; ring
          _ = ENNReal.ofReal (2 / k) * l1NormReal T N +
              ENNReal.ofReal (M * exp (k * T) / k) * ENNReal.ofReal (exp (-k * T) / k) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lIoi (-k) T (by linarith), neg_neg]
            rfl
          _ = ENNReal.ofReal (2 / k) * l1NormReal T N + ENNReal.ofReal (M / k ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 2
            rw [show M * exp (k * T) / k * (exp (-k * T) / k) =
              M * (exp (k * T) * exp (-k * T)) / k ^ 2 by ring, hx, mul_one]
      simp only [lpMagnitude]
      rw [lintegral_add_left (Measurable.mul_const (by fun_prop) _),
        lintegral_mul_const _ (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have e1 : ENNReal.ofReal (1 / k) * ENNReal.ofReal (1 / (2 * k)) +
          ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (2 / k) =
          ENNReal.ofReal (3 / (2 * k ^ 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; field_simp; ring
      have e2 : ENNReal.ofReal (1 / k) * ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (M / k) +
          ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (M / k ^ 2) =
          ENNReal.ofReal (M / k ^ 3) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; field_simp; ring
      calc _ ≤ ENNReal.ofReal (1 / k) * (ENNReal.ofReal |lam0| + ENNReal.ofReal (1 / (2 * k)) *
              (l1NormReal T N + ENNReal.ofReal (M / k))) +
            ENNReal.ofReal (1 / (2 * k)) *
              (ENNReal.ofReal (2 / k) * l1NormReal T N + ENNReal.ofReal (M / k ^ 2)) := by
            gcongr
        _ = ENNReal.ofReal (1 / k) * ENNReal.ofReal |lam0| +
            (ENNReal.ofReal (1 / k) * ENNReal.ofReal (1 / (2 * k)) +
              ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (2 / k)) * l1NormReal T N +
            (ENNReal.ofReal (1 / k) * ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (M / k) +
              ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (M / k ^ 2)) := by ring
        _ = _ := by rw [e1, e2]
    · -- Linfty bound
      intro t ht
      have ht0 : 0 < t := hT.trans ht
      have hF : ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (exp (-k * |t - s|) * |N s|) ≤
          l1NormReal T N + ENNReal.ofReal M * ENNReal.ofReal (2 / k) := by
        calc ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (exp (-k * |t - s|) * |N s|)
            ≤ (∫⁻ s in Ioo 0 T, ENNReal.ofReal (exp (-k * |t - s|) * |N s|)) +
              ∫⁻ s in Ioi T, ENNReal.ofReal (exp (-k * |t - s|) * |N s|) := split _ T hT
          _ ≤ l1NormReal T N + ∫⁻ s in Ioi T, ENNReal.ofReal M *
                ENNReal.ofReal (exp (-k * |t - s|)) := by
            apply add_le_add
            · apply setLIntegral_mono (by fun_prop)
              intro s hs
              apply ENNReal.ofReal_le_ofReal
              have := abs_nonneg (t - s)
              exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.2 (by nlinarith))
            · apply setLIntegral_mono (by fun_prop)
              intro s hs
              rw [← ENNReal.ofReal_mul hM]
              apply ENNReal.ofReal_le_ofReal
              rw [mul_comm M]
              exact mul_le_mul_of_nonneg_left (hbound s hs) (exp_pos _).le
          _ ≤ l1NormReal T N + ENNReal.ofReal M * ENNReal.ofReal (2 / k) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            gcongr
            exact labs k t hk _
      have hE : ENNReal.ofReal (exp (-k * t)) ≤ 1 := ENNReal.ofReal_le_one.2 (hexp1 t ht0)
      have e3 : ENNReal.ofReal (1 / (2 * k)) + ENNReal.ofReal (1 / (2 * k)) =
          ENNReal.ofReal (1 / k) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; field_simp; ring
      have e4 : ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (M / k) +
          ENNReal.ofReal (1 / (2 * k)) * (ENNReal.ofReal M * ENNReal.ofReal (2 / k)) =
          ENNReal.ofReal (3 * M / (2 * k ^ 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; field_simp; ring
      simp only [lpMagnitude]
      calc _ ≤ 1 * (ENNReal.ofReal |lam0| + ENNReal.ofReal (1 / (2 * k)) *
              (l1NormReal T N + ENNReal.ofReal (M / k))) +
            ENNReal.ofReal (1 / (2 * k)) *
              (l1NormReal T N + ENNReal.ofReal M * ENNReal.ofReal (2 / k)) := by
            gcongr
        _ = ENNReal.ofReal |lam0| +
            (ENNReal.ofReal (1 / (2 * k)) + ENNReal.ofReal (1 / (2 * k))) * l1NormReal T N +
            (ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (M / k) +
              ENNReal.ofReal (1 / (2 * k)) * (ENNReal.ofReal M * ENNReal.ofReal (2 / k))) := by
            ring
        _ = _ := by rw [e3, e4]
  · -- (2a)
    intro T q C₀ ν a b hC₀ hν0 hν1 ha hb hab hbb
    have hK : 0 ≤ (6 * |q| * C₀ + 4 * C₀ ^ 2) * ν := by positivity
    unfold l1NormReal
    rw [← lintegral_add_left (by fun_prop), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro t
    simp only
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_mul hK]
    apply ENNReal.ofReal_le_ofReal
    unfold cubicNonlin
    have hw : |a t + b t| ≤ |a t| + |b t| := abs_add_le _ _
    have hu : |a t| + |b t| ≤ 2 * C₀ * ν := by linarith [hab t, hbb t]
    have hw0 := abs_nonneg (a t + b t)
    have hu0 : 0 ≤ |a t| + |b t| := by positivity
    have h1 : |3 * q * (a t + b t) ^ 2 + (a t + b t) ^ 3| ≤
        3 * |q| * |a t + b t| ^ 2 + |a t + b t| ^ 3 := by
      calc _ ≤ |3 * q * (a t + b t) ^ 2| + |(a t + b t) ^ 3| := abs_add_le _ _
        _ = _ := by simp [abs_mul, abs_pow]
    have hw2 : |a t + b t| ^ 2 ≤ (|a t| + |b t|) * (2 * C₀ * ν) := by
      rw [sq]; exact mul_le_mul hw (hw.trans hu) hw0 hu0
    have hw3 : |a t + b t| ^ 3 ≤ (2 * C₀ * ν) * ((|a t| + |b t|) * (2 * C₀ * ν)) := by
      rw [pow_succ']; exact mul_le_mul (hw.trans hu) hw2 (by positivity) (by positivity)
    have hν2 : ν * ν ≤ ν := by nlinarith
    have hq := abs_nonneg q
    nlinarith [mul_le_mul_of_nonneg_left hw2 (by positivity : (0:ℝ) ≤ 3 * |q|),
      mul_le_mul_of_nonneg_left hν2 (by positivity : (0:ℝ) ≤ 4 * C₀ ^ 2 * (|a t| + |b t|))]
  · -- (2b)
    intro X C₁ C₂ C₃ C₄ ν hX hX0 hC₁ hC₂ hC₃ hC₄ hν hXi hsmall hboot T hT
    by_contra hcon
    push_neg at hcon
    have hcont : ContinuousOn X (Icc 0 T) := hX.mono Icc_subset_Ici_self
    have hmem : 2 * C₁ * ν ∈ Icc (X 0) (X T) := ⟨by nlinarith, hcon.le⟩
    obtain ⟨s, hs, hXs⟩ := intermediate_value_Icc hT hcont hmem
    have h := hboot s hs.1
    rw [hXs] at h
    have hp : 0 < 2 * C₁ * ν := by positivity
    nlinarith [mul_lt_mul_of_pos_left hsmall hp]
  · -- (3)
    intro k T M hk hT hM N
    have hNin : ∀ s, T < s → N s = M := fun s hs => Set.indicator_of_mem (show s ∈ Ioi T from hs) _
    have hNout : ∀ s, ¬ T < s → N s = 0 := fun s hs => by
      simp only [N, Set.indicator_apply, Set.mem_Ioi, hs, if_false]
    have hA0 : ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (exp (-k * s) * |N s|) =
        ENNReal.ofReal M * ENNReal.ofReal (exp (-k * T) / k) := by
      have : ∀ s, ENNReal.ofReal (exp (-k * s) * |N s|) =
          (Ioi T).indicator (fun s => ENNReal.ofReal M * ENNReal.ofReal (exp (-k * s))) s := by
        intro s
        by_cases h : T < s
        · rw [Set.indicator_of_mem (show s ∈ Ioi T from h), hNin s h, abs_of_pos hM, mul_comm,
            ENNReal.ofReal_mul hM.le]
        · rw [Set.indicator_apply, if_neg (show s ∉ Ioi T from h), hNout s h]; simp
      rw [lintegral_congr this, setLIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi,
        sup_eq_left.2 hT.le, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lIoi (-k) T (by linarith), neg_neg]
    have hF0 : ∀ t ∈ Ioo (0:ℝ) T, ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (exp (-k * |t - s|) * |N s|) =
        ENNReal.ofReal (M * exp (k * t)) * ENNReal.ofReal (exp (-k * T) / k) := by
      intro t ht
      have : ∀ s, ENNReal.ofReal (exp (-k * |t - s|) * |N s|) =
          (Ioi T).indicator (fun s => ENNReal.ofReal (M * exp (k * t)) *
            ENNReal.ofReal (exp (-k * s))) s := by
        intro s
        by_cases h : T < s
        · rw [Set.indicator_of_mem (show s ∈ Ioi T from h), hNin s h, abs_of_pos hM,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [abs_of_neg (by linarith [ht.2] : t - s < 0),
            show -k * -(t - s) = k * t + -k * s by ring, exp_add]
          ring
        · rw [Set.indicator_apply, if_neg (show s ∉ Ioi T from h), hNout s h]; simp
      rw [lintegral_congr this, setLIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi,
        sup_eq_left.2 hT.le, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lIoi (-k) T (by linarith), neg_neg]
    let f : ℝ → ℝ := fun t => M / (2 * k ^ 2) * exp (-k * T) * (exp (-k * t) + exp (k * t))
    have hfc : Continuous f := by fun_prop
    have hfp : ∀ t, 0 ≤ f t := fun t => by positivity
    have hpt : ∀ t ∈ Ioo (0:ℝ) T, lpMagnitude k 0 N t = ENNReal.ofReal (f t) := by
      intro t ht
      simp only [lpMagnitude]
      rw [hA0, hF0 t ht, abs_zero, ENNReal.ofReal_zero, zero_add,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      simp only [f]
      field_simp
      try ring
    have hval : ∫⁻ t in Ioo (0:ℝ) T, lpMagnitude k 0 N t =
        ENNReal.ofReal (M * (1 - exp (-2 * k * T)) / (2 * k ^ 3)) := by
      rw [setLIntegral_congr_fun measurableSet_Ioo hpt, lIoo f hfc hfp 0 T hT.le]
      congr 1
      simp only [f]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun t => exp (-k * t)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t => exp (k * t)).intervalIntegrable _ _),
        iexp (-k) T (neg_ne_zero.2 hk.ne'), iexp k T hk.ne',
        show -2 * k * T = -k * T + -k * T by ring, exp_add]
      have h1 : exp (-k * T) * exp (k * T) = 1 := by rw [← exp_add]; simp
      have hk0 : k ≠ 0 := hk.ne'
      linear_combination (M / (2 * k ^ 3)) * h1
    refine ⟨?_, hval, ?_⟩
    · unfold l1NormReal
      rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0) (fun t ht => ?_)]
      · simp
      · simp only
        rw [hNout t (not_lt.2 ht.2.le)]; simp
    · rw [hval]
      apply ENNReal.ofReal_pos.2
      have : exp (-2 * k * T) < 1 := exp_lt_one_iff.2 (by nlinarith)
      exact div_pos (mul_pos hM (by linarith)) (by positivity)
