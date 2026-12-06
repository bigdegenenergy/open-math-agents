import OMAStatements.S_mo_432194

open OMA.S_mo_432194
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace OMA.P_mo_432194

lemma pos_event : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e :=
  eventually_mem_nhdsWithin

lemma slope_limit (V : ℝ → ℝ → ℝ) (P a : ℝ → ℝ)
    (hV : ∀ t, Tendsto (fun e => V e t) (𝓝[>] 0) (𝓝 (P t)))
    (hs : ∀ e > 0, ∀ t, V e 1 + (t-1)*a e ≤ V e t)
    (hd : DifferentiableAt ℝ P 1) :
    Tendsto a (𝓝[>] 0) (𝓝 (deriv P 1)) := by
  have hh := hd.hasDerivAt.tendsto_slope
  have hl : Tendsto (slope P 1) (𝓝[<] 1) (𝓝 (deriv P 1)) :=
    hh.mono_left (nhdsLT_le_nhdsNE 1)
  have hr : Tendsto (slope P 1) (𝓝[>] 1) (𝓝 (deriv P 1)) :=
    hh.mono_left (nhdsGT_le_nhdsNE 1)
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨t, ht, hbt⟩ := ((show ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 from
      eventually_mem_nhdsWithin).and ((tendsto_order.1 hl).1 b hb)).exists
    rw [slope_def_field] at hbt
    have ht' : t - 1 < 0 := sub_neg.mpr ht
    have hc := ((hV t).sub (hV 1)).div_const (t-1)
    filter_upwards [pos_event, (tendsto_order.1 hc).1 b hbt] with e he hbe
    have hh' := hs e he t
    have hle : (V e t - V e 1) / (t-1) ≤ a e :=
      (div_le_iff_of_neg ht').2 (by linarith)
    exact hbe.trans_le hle
  · intro b hb
    obtain ⟨t, ht, htb⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t from
      eventually_mem_nhdsWithin).and ((tendsto_order.1 hr).2 b hb)).exists
    rw [slope_def_field] at htb
    have ht' : 0 < t - 1 := sub_pos.mpr ht
    have hc := ((hV t).sub (hV 1)).div_const (t-1)
    filter_upwards [pos_event, (tendsto_order.1 hc).2 b htb] with e he heb
    have hh' := hs e he t
    have hle : a e ≤ (V e t - V e 1) / (t-1) :=
      (le_div_iff₀ ht').2 (by linarith)
    exact hle.trans_lt heb

lemma general : generalAnswer := by
  intro Ω _ ν μ f I hb hfin hp hgreat hlim hopt
  have hs (e : ℝ) (he : 0 < e) (t : ℝ) :
      logMoment (ν e) f e 1 + (t-1) * expectation f (μ e) ≤ logMoment (ν e) f e t := by
    have h := (hgreat e he t).2 (mem_range_self (⟨μ e, (hopt e he).1⟩ :
      {P // Admissible (ν e) P}))
    change objective (ν e) f e t (μ e) ≤ _ at h
    rw [← (hopt e he).2]
    unfold objective at *
    linarith
  have heq : ∀ᶠ e : ℝ in 𝓝[>] 0,
      cost (ν e) (μ e) e = expectation f (μ e) - logMoment (ν e) f e 1 := by
    filter_upwards [pos_event] with e he
    have h := (hopt e he).2
    unfold objective at h
    linarith
  have hc (m : ℝ) :
      Tendsto (fun e => expectation f (μ e)) (𝓝[>] 0) (𝓝 m) ↔
      Tendsto (fun e => cost (ν e) (μ e) e) (𝓝[>] 0)
        (𝓝 (m - limitingPressure f I 1)) := by
    constructor
    · intro h
      apply (h.sub (hlim 1)).congr'
      filter_upwards [heq] with e he using he.symm
    · intro h
      have hh := h.add (hlim 1)
      rw [sub_add_cancel] at hh
      apply hh.congr'
      filter_upwards [heq] with e he
      linarith
  refine ⟨?_, hc, ?_, ?_⟩
  · intro t
    apply (hlim t).congr'
    filter_upwards [pos_event] with e he
    exact (hgreat e he t).csSup_eq.symm
  · intro m hm t
    apply le_of_tendsto_of_tendsto ((hlim 1).add (tendsto_const_nhds.mul hm)) (hlim t)
    filter_upwards [pos_event] with e he using hs e he t
  · intro x hx hmax hd
    have hbound (t : ℝ) : BddAbove (range (fun y : {y // I y ≠ ⊤} =>
        t * f y - (I y).toReal)) := by
      obtain ⟨u, hu⟩ := hb.bddAbove
      obtain ⟨l, hl⟩ := hb.bddBelow
      refine ⟨max (t*l) (t*u), ?_⟩
      rintro _ ⟨y, rfl⟩
      have h1 := hu (mem_range_self (f := f) y.1)
      have h2 := hl (mem_range_self (f := f) y.1)
      have h3 := ENNReal.toReal_nonneg (a := I y)
      by_cases ht : 0 ≤ t
      · exact (sub_le_self _ h3).trans ((mul_le_mul_of_nonneg_left h1 ht).trans (le_max_right _ _))
      · exact (sub_le_self _ h3).trans ((mul_le_mul_of_nonpos_left h2 (le_of_not_ge ht)).trans (le_max_left _ _))
    have hsx (t : ℝ) : limitingPressure f I 1 + (t-1)*f x ≤ limitingPressure f I t := by
      have h := le_csSup (hbound t) (mem_range_self (f := fun y : {y // I y ≠ ⊤} =>
        t * f y - (I y).toReal) ⟨x,hx⟩)
      change t * f x - (I x).toReal ≤ limitingPressure f I t at h
      rw [← hmax]
      linarith
    have h1 := slope_limit (fun e t => logMoment (ν e) f e t) _ _ hlim hs hd
    have h2 := slope_limit (fun (_ : ℝ) t => limitingPressure f I t) _ (fun _ => f x)
      (fun _ => tendsto_const_nhds) (fun _ _ => hsx) hd
    have hder := tendsto_nhds_unique h2 tendsto_const_nhds
    rw [hder] at h1
    refine ⟨h1, ?_⟩
    have hh := (hc _).1 h1
    have hv : f x - limitingPressure f I 1 = (I x).toReal := by linarith
    rwa [hv] at hh

lemma ref_pos (e : ℝ) : referenceMass e ∈ Ioo 0 1 := by
  unfold referenceMass
  have h := Real.exp_pos (-1 / e)
  constructor
  · positivity
  · exact (div_lt_one (by positivity)).2 (by linarith)

lemma score_eq (e p : ℝ) (hp : p ∈ Ioo 0 1) (he : 0 < e) :
    binaryScore e p = e * (-(1-p)*Real.log (1-p) - p*Real.log p -
      Real.log (1 + Real.exp (-1/e))) := by
  have hpos := Real.exp_pos (-1/e)
  have hd : 0 < 1 + Real.exp (-1/e) := by positivity
  have hq := ref_pos e
  have hq' : 1-referenceMass e = 1 / (1+Real.exp (-1/e)) := by
    unfold referenceMass
    field_simp
    <;> ring
  have h1 : Real.log (1-referenceMass e) = -Real.log (1+Real.exp (-1/e)) := by
    rw [hq', Real.log_div one_ne_zero hd.ne', Real.log_one, zero_sub]
  have h2 : Real.log (referenceMass e) = -1/e - Real.log (1+Real.exp (-1/e)) := by
    unfold referenceMass
    rw [Real.log_div hpos.ne' hd.ne', Real.log_exp]
  unfold binaryScore binaryKL binaryExpectation binaryRate
  simp only [Bool.false_eq_true, if_false, if_true, mul_zero, mul_one, zero_add]
  rw [Real.log_div (sub_pos.mpr hp.2).ne' (sub_pos.mpr hq.2).ne',
      Real.log_div hp.1.ne' hq.1.ne', h1, h2]
  field_simp
  <;> ring

lemma ent_le (p : ℝ) (hp : p ∈ Ioo 0 1) :
    -(1-p)*Real.log (1-p) - p*Real.log p ≤ Real.log 2 := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (1/2 : ℝ)/(1-p) by
    exact div_pos (by norm_num) (sub_pos.mpr hp.2))
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (1/2 : ℝ)/p by exact div_pos (by norm_num) hp.1)
  rw [Real.log_div (by norm_num) (sub_pos.mpr hp.2).ne',
      Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h1
  rw [Real.log_div (by norm_num) hp.1.ne',
      Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h2
  have a := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp.2.le)
  have b := mul_le_mul_of_nonneg_left h2 hp.1.le
  have ha : (1-p)*(1/2/(1-p)-1) = 1/2-(1-p) := by
    field_simp [(sub_pos.mpr hp.2).ne']
    <;> ring
  have hb : p*(1/2/p-1) = 1/2-p := by
    field_simp [hp.1.ne']
    <;> ring
  rw [ha] at a
  rw [hb] at b
  nlinarith

lemma pressure_eq (e : ℝ) (g : Bool → ℝ) (he : 0 < e) :
    binaryPressure e g =
      e * (Real.log (Real.exp (g false/e) + Real.exp ((g true-1)/e)) -
      Real.log (1+Real.exp (-1/e))) := by
  have hd : 0 < 1+Real.exp (-1/e) := by positivity
  have hq : 1-referenceMass e = 1/(1+Real.exp (-1/e)) := by
    unfold referenceMass
    field_simp
    <;> ring
  unfold binaryPressure binaryExpectation
  rw [hq]
  unfold referenceMass
  have h : Real.exp (-1/e) * Real.exp (g true/e) = Real.exp ((g true-1)/e) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [show 1/(1+Real.exp (-1/e))*Real.exp (g false/e) +
      Real.exp (-1/e)/(1+Real.exp (-1/e))*Real.exp (g true/e) =
      (Real.exp (g false/e)+Real.exp ((g true-1)/e))/(1+Real.exp (-1/e)) by
        rw [← h]
        ring]
  rw [Real.log_div (by positivity) hd.ne']

lemma pressure_limit (g : Bool → ℝ) : Tendsto (fun e => binaryPressure e g) (𝓝[>] 0)
    (𝓝 (max (g false - binaryRate false) (g true - binaryRate true))) := by
  let m := max (g false) (g true-1)
  simp only [binaryRate, Bool.false_eq_true, if_false, if_true, sub_zero]
  change Tendsto _ _ (𝓝 m)
  have hb (e : ℝ) (he : 0 < e) :
      m - e * Real.log 2 ≤ binaryPressure e g ∧ binaryPressure e g ≤ m + e * Real.log 2 := by
    have hp := Real.exp_pos (m/e)
    have hsum : 0 < Real.exp (g false/e) + Real.exp ((g true-1)/e) := by positivity
    have ha := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_left (g false) (g true-1)) he.le)
    have hc := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_right (g false) (g true-1)) he.le)
    have hlo : Real.exp (m/e) ≤ Real.exp (g false/e) + Real.exp ((g true-1)/e) := by
      dsimp [m]
      rcases le_total (g false) (g true-1) with h|h
      · rw [max_eq_right h]; linarith [Real.exp_pos (g false/e)]
      · rw [max_eq_left h]; linarith [Real.exp_pos ((g true-1)/e)]
    have hhi : Real.exp (g false/e) + Real.exp ((g true-1)/e) ≤ 2 * Real.exp (m/e) := by
      dsimp [m]
      linarith
    have hl := (Real.log_le_log_iff hp hsum).2 hlo
    have hu := (Real.log_le_log_iff hsum (by positivity : 0 < 2*Real.exp (m/e))).2 hhi
    rw [Real.log_exp] at hl
    rw [Real.log_mul (by norm_num) hp.ne', Real.log_exp] at hu
    have hd0 : 0 ≤ Real.log (1+Real.exp (-1/e)) := Real.log_nonneg (by linarith [Real.exp_pos (-1/e)])
    have hd1 : Real.log (1+Real.exp (-1/e)) ≤ Real.log 2 := by
      apply (Real.log_le_log_iff (by positivity) (by norm_num)).2
      have h := Real.exp_le_one_iff.mpr (by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) he.le : -1/e ≤ 0)
      linarith
    rw [pressure_eq e g he]
    have hm : e*(m/e) = m := by field_simp
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hl he.le,
      mul_le_mul_of_nonneg_left hu he.le, mul_le_mul_of_nonneg_left hd0 he.le,
      mul_le_mul_of_nonneg_left hd1 he.le]
  have hzero : Tendsto (fun e : ℝ => e * Real.log 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).mul_const (Real.log 2)
  apply Filter.Tendsto.squeeze' (show Tendsto (fun e => m-e*Real.log 2) _ _ by simpa using tendsto_const_nhds.sub hzero)
    (show Tendsto (fun e => m+e*Real.log 2) _ _ by simpa using tendsto_const_nhds.add hzero)
  · filter_upwards [pos_event] with e he using (hb e he).1
  · filter_upwards [pos_event] with e he using (hb e he).2

lemma half_mem : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num

lemma half_score (e : ℝ) (he : 0 < e) :
    binaryScore e (1/2) = binaryPressure e binaryRate := by
  rw [score_eq e _ half_mem he, pressure_eq e _ he]
  norm_num [binaryRate, Real.log_div, Real.log_exp, he.ne']
  ring

lemma counter : counterexample := by
  have hcost : Tendsto (fun e => e * binaryKL (1/2) (referenceMass e)) (𝓝[>] 0) (𝓝 (1/2)) := by
    have h := pressure_limit binaryRate
    simp only [sub_self, max_self] at h
    have hh := tendsto_const_nhds (x := (1/2 : ℝ)) |>.sub h
    simp only [sub_zero] at hh
    apply hh.congr'
    filter_upwards [pos_event] with e he
    rw [← half_score e he]
    norm_num [binaryScore, binaryExpectation, binaryRate]
  refine ⟨?_, pressure_limit, ?_, hcost, ?_⟩
  · intro e he
    refine ⟨ref_pos e, ⟨mem_range_self (⟨1/2, half_mem⟩ : Ioo (0:ℝ) 1), ?_⟩, half_score e he⟩
    rintro _ ⟨p, rfl⟩
    change binaryScore e p ≤ binaryScore e (1/2)
    rw [score_eq e _ p.2 he, score_eq e _ half_mem he]
    have h := ent_le p p.2
    have hh : -(1-(1/2:ℝ))*Real.log (1-1/2) - (1/2:ℝ)*Real.log (1/2) = Real.log 2 := by
      norm_num [Real.log_div]
      ring
    rw [hh]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right h _) he.le
  · norm_num [binaryExpectation, binaryRate]
  · intro x
    refine ⟨by simp, ?_, ?_⟩
    · intro h
      have h' := tendsto_nhds_unique h (tendsto_const_nhds (x := binaryExpectation (1/2) binaryRate))
      cases x <;> norm_num [binaryExpectation, binaryRate] at h'
    · intro h
      have h' := tendsto_nhds_unique h hcost
      cases x <;> norm_num [binaryRate] at h'

end OMA.P_mo_432194

theorem OMA.solution : type_of% @OMA.S_mo_432194.main :=
  ⟨OMA.P_mo_432194.general, OMA.P_mo_432194.counter⟩
