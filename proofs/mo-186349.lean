import OMAStatements.S_mo_186349
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open OMA.S_mo_186349
open MeasureTheory Set Metric Encodable
open scoped ENNReal NNReal

namespace OMA.P_mo_186349

lemma density (X : Type*) [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (E : Set X) (s : ℝ) (hs : 0 < s)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      ∃ μ : Measure X, μ univ < ENNReal.ofReal ε ∧
        ∀ x ∈ E, ∃ r : ℝ, 0 < r ∧ r < δ ∧
          ENNReal.ofReal (c * r ^ s) ≤ μ (closedBall x r)) : μH[s] E = 0 := by
  classical
  obtain ⟨c, hc, h⟩ := h
  let K : ℝ := (8 : ℝ) ^ s / c
  have hK : 0 < K := by dsimp [K]; positivity
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) (by positivity)
  rw [zero_add, Measure.hausdorffMeasure_apply]
  refine iSup₂_le fun ρ hρ => ?_
  obtain ⟨δ, hδ, hδρ⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal (8 * δ) ≤ ρ := by
    by_cases ht : ρ = ⊤
    · exact ⟨1, zero_lt_one, ht ▸ le_top⟩
    · refine ⟨ρ.toReal / 8, div_pos (ENNReal.toReal_pos hρ.ne' ht) (by norm_num), ?_⟩
      rw [show 8 * (ρ.toReal / 8) = ρ.toReal by ring, ENNReal.ofReal_toReal ht]
  obtain ⟨μ, hμ, hballs⟩ := h ((ε : ℝ) / K) (div_pos (by exact_mod_cast hε) hK) δ hδ
  choose r hr hrδ hrμ using fun x : E => hballs x x.property
  obtain ⟨u, _, hud, hu⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (univ : Set E) Subtype.val r δ (fun x _ => (hrδ x).le) 4 (by norm_num)
  letI : Countable u := (hud.countable_of_nonempty_interior fun x _ =>
    ⟨x.val, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (hr x))⟩).to_subtype
  letI : Encodable u := Encodable.ofCountable u
  let B (i : u) := closedBall i.val.val (4 * r i.val)
  have hcover : E ⊆ ⋃ i, B i := by
    intro x hx
    obtain ⟨b, hb, hsub⟩ := hu ⟨x, hx⟩ (mem_univ _)
    exact mem_iUnion.mpr ⟨⟨b, hb⟩, hsub (mem_closedBall_self (hr ⟨x, hx⟩).le)⟩
  have hdiam (i : u) : ediam (B i) ≤ ENNReal.ofReal (8 * r i.val) := by
    refine ediam_le fun x hx y hy => ?_
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have hx' := mem_closedBall.mp hx
    have hy' := mem_closedBall.mp hy
    linarith [dist_triangle_right x y i.val.val]
  let t (j : ℕ) := ⋃ i ∈ decode₂ u j, B i
  refine iInf₂_le_of_le t (by simpa only [t, iUnion_decode₂] using hcover) ?_
  refine iInf_le_of_le (fun j => ?_) ?_
  · rw [show t j = _ from rfl, ediam_iUnion_mem_option]
    exact iSup₂_le fun i _ =>
      (hdiam i).trans ((ENNReal.ofReal_le_ofReal (by linarith [hrδ i.val])).trans hδρ)
  calc
    (∑' j, ⨆ _ : (t j).Nonempty, ediam (t j) ^ s) =
        ∑' i : u, ⨆ _ : (B i).Nonempty, ediam (B i) ^ s :=
      tsum_iUnion_decode₂ (fun A : Set X => ⨆ _ : A.Nonempty, ediam A ^ s) (by simp) B
    _ ≤ ∑' i : u, ENNReal.ofReal K * μ (closedBall i.val.val (r i.val)) := by
      apply ENNReal.tsum_le_tsum
      intro i
      refine iSup_le fun _ => (ENNReal.rpow_le_rpow (hdiam i) hs.le).trans ?_
      rw [ENNReal.ofReal_rpow_of_pos (mul_pos (by norm_num : (0 : ℝ) < 8) (hr i.val)),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (hr i.val).le]
      calc
        _ = ENNReal.ofReal K * ENNReal.ofReal (c * r i.val ^ s) := by
          rw [← ENNReal.ofReal_mul hK.le]
          congr 1
          dsimp [K]
          field_simp
        _ ≤ _ := mul_le_mul_right (hrμ i.val) _
    _ ≤ (ε : ENNReal) := by
      rw [ENNReal.tsum_mul_left, ← measure_iUnion (hud.subtype _ _)
        (fun _ => isClosed_closedBall.measurableSet)]
      calc
        _ ≤ ENNReal.ofReal K * ENNReal.ofReal ((ε : ℝ) / K) :=
          mul_le_mul_right ((measure_mono (subset_univ _)).trans hμ.le) _
        _ = _ := by rw [← ENNReal.ofReal_mul hK.le, mul_div_cancel₀ _ hK.ne',
          ENNReal.ofReal_coe_nnreal]

end OMA.P_mo_186349

open OMA.P_mo_186349

theorem OMA.solution : type_of% @OMA.S_mo_186349.main := by
  refine ⟨⟨density, ?_⟩, ?_, ?_⟩
  · intro X _ _ _ _ E d h
    refine dimH_le fun s hs => ENNReal.coe_le_coe.mpr (le_of_not_gt fun hds => ?_)
    have hz := density X E (s : ℝ) (by exact_mod_cast lt_of_le_of_lt (by positivity : 0 ≤ d) hds) (h s hds)
    rw [hz] at hs
    exact ENNReal.zero_ne_top hs
  · intro n q s C r hq hns hC hr hsmall E hE hsum hlarge
    let a := (s - (n - q)) / q
    let z := (2 : ℝ) ^ (-a)
    have ha : 0 < a := div_pos (sub_pos.mpr hns) hq
    have hz : 0 < z := by dsimp [z]; positivity
    have hz1 : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha)
    by_contra! h
    have hbound (k : ℕ) :
        (E k / ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ (n - q)) ^ (1 / q) ≤
          (C ^ (1 / q) * r ^ a) * z ^ k := by
      let b := (2 : ℝ) ^ (-(k : ℤ)) * r
      have hb : 0 < b := by dsimp [b]; positivity
      change (E k / b ^ (n - q)) ^ (1 / q) ≤ _
      calc
        _ ≤ (C * b ^ s / b ^ (n - q)) ^ (1 / q) :=
          Real.rpow_le_rpow (div_nonneg (hE k) (Real.rpow_nonneg hb.le _))
            (div_le_div_of_nonneg_right (h k) (Real.rpow_nonneg hb.le _))
            (by positivity)
        _ = _ := by
          rw [mul_div_assoc, ← Real.rpow_sub hb, Real.mul_rpow hC.le (by positivity),
            ← Real.rpow_mul hb.le, mul_one_div, ← show a = _ from rfl]
          change C ^ (1 / q) * (((2 : ℝ) ^ (-(k : ℤ)) * r) ^ a) = _
          rw [Real.mul_rpow (by positivity) hr.le, ← Real.rpow_zpow_comm (by norm_num),
            zpow_neg, zpow_natCast]
          dsimp [z]
          rw [Real.rpow_neg (by norm_num), inv_pow]
          ring
    have hle := hsum.tsum_le_tsum hbound ((summable_geometric_of_lt_one hz.le hz1).mul_left _)
    rw [tsum_mul_left, tsum_geometric_of_lt_one hz.le hz1] at hle
    have H := hlarge.trans hle
    rw [← div_eq_mul_inv] at H
    have H' := (le_div_iff₀ (sub_pos.mpr hz1)).mp H
    have h' : r ^ a < (1 - z) / (2 * C ^ (1 / q)) := hsmall
    have H'' := (lt_div_iff₀ (by positivity : 0 < 2 * C ^ (1 / q))).mp h'
    linarith
  · intro n q r R hq hn hr hrR
    let a := (n - q) / (q - 1)
    let D := r ^ (-a) - R ^ (-a)
    change 0 < D ∧ (∫ t in r..R, -(a * t ^ (-a - 1)) / D) = -1 ∧
      (∫ t in r..R, |-(a * t ^ (-a - 1)) / D| ^ q * t ^ (n - 1)) =
      a ^ (q - 1) * D ^ (-(q - 1)) ∧
      a ^ (q - 1) * r ^ (n - q) < a ^ (q - 1) * D ^ (-(q - 1))
    have ha : 0 < a := div_pos (sub_pos.mpr hn) (sub_pos.mpr hq)
    have hR := hr.trans hrR
    have hD : 0 < D := sub_pos.mpr (Real.rpow_lt_rpow_of_neg hr hrR (neg_neg_of_pos ha))
    have han : a * (q - 1) = n - q := div_mul_cancel₀ _ (sub_pos.mpr hq).ne'
    have hI : (∫ t in r..R, t ^ (-a - 1)) = D / a := by
      rw [integral_rpow (Or.inr ⟨by linarith, by rw [uIcc_of_le hrR.le]; simp [hr.not_ge]⟩),
        sub_add_cancel]
      dsimp [D]
      ring
    refine ⟨hD, ?_, ?_, ?_⟩
    · simp_rw [← neg_mul, intervalIntegral.integral_div, intervalIntegral.integral_const_mul, hI]
      field_simp
    · calc
        _ = ∫ t in r..R, (a / D) ^ q * t ^ (-a - 1) := by
          apply intervalIntegral.integral_congr
          intro t ht
          have ht0 : 0 < t := hr.trans_le ((uIcc_of_le hrR.le ▸ ht).1)
          dsimp only
          rw [abs_div, abs_neg, abs_of_pos (mul_pos ha (Real.rpow_pos_of_pos ht0 _)),
            abs_of_pos hD, mul_div_right_comm, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul ht0.le, mul_assoc, ← Real.rpow_add ht0]
          congr 2
          nlinarith [han]
        _ = _ := by
          rw [intervalIntegral.integral_const_mul, hI, Real.div_rpow ha.le hD.le,
            Real.rpow_neg hD.le, Real.rpow_sub ha, Real.rpow_one, Real.rpow_sub hD,
            Real.rpow_one]
          field_simp
    · apply mul_lt_mul_of_pos_left _ (by positivity)
      have hlt : D < r ^ (-a) := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
      have hp : (r ^ (-a)) ^ (-(q - 1)) = r ^ (n - q) := by
        rw [← Real.rpow_mul hr.le, neg_mul_neg, han]
      rw [← hp]
      exact Real.rpow_lt_rpow_of_neg hD hlt (neg_neg_of_pos (sub_pos.mpr hq))
