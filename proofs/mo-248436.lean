import OMAStatements.S_mo_248436
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open OMA.S_mo_248436
open MeasureTheory Filter Set
open scoped Topology Interval

namespace OMA.P_mo_248436

lemma coercive (c : ℝ) (f u v : ℝ → ℝ) (hc : 0 < c) (hf : Continuous f)
    (M : ℝ) (hM : ∀ x, |f x| ≤ M)
    (hs : (∀ x, c ≤ f x) ∨ (∀ x, f x ≤ -c))
    (hu : ∀ x, HasDerivAt u (v x) x) (hv : Continuous v)
    (ht : Tendsto u atTop (𝓝 0)) (hb : Tendsto u atBot (𝓝 0))
    (hi : Integrable fun x => u x ^ 2)
    (hr : Integrable fun x => (v x + f x * u x) ^ 2) :
    c ^ 2 * ∫ x, u x ^ 2 ≤ ∫ x, (v x + f x * u x) ^ 2 := by
  let q : ℝ → ℝ := fun x => 2 * u x * v x
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hq : Integrable q := by
    refine (hr.add (hi.const_mul (1 + 2 * M))).mono' (by dsimp [q]; fun_prop) ?_
    filter_upwards with x
    change |2 * u x * v x| ≤ (v x + f x * u x)^2 + (1 + 2 * M) * u x^2
    obtain ⟨hl, hh⟩ := abs_le.mp (hM x)
    apply abs_le.mpr
    constructor <;>
      nlinarith [sq_nonneg (v x + f x * u x + u x),
        sq_nonneg (v x + f x * u x - u x),
        mul_nonneg (show 0 ≤ M + f x by linarith) (sq_nonneg (u x)),
        mul_nonneg (show 0 ≤ M - f x by linarith) (sq_nonneg (u x))]
  have hz : ∫ x, q x = 0 := by
    have hd (x : ℝ) : HasDerivAt (fun y => u y ^ 2) (q x) x := by
      change HasDerivAt (u ^ 2) (2 * u x * v x) x
      simpa using (hu x).pow 2
    have hbot : Tendsto (fun x => u x ^ 2) atBot (𝓝 0) := by simpa using hb.pow 2
    have htop : Tendsto (fun x => u x ^ 2) atTop (𝓝 0) := by simpa using ht.pow 2
    simpa only [sub_self] using integral_of_hasDerivAt_of_tendsto hd hq hbot htop
  have bound (d : ℝ) (hd : d ^ 2 = c ^ 2) (hsd : ∀ x, 0 ≤ d * (f x - d)) :
      c ^ 2 * ∫ x, u x ^ 2 ≤ ∫ x, (v x + f x * u x) ^ 2 := by
    have h := integral_mono ((hi.const_mul (c ^ 2)).add (hq.const_mul d)) hr
      (fun x => show c ^ 2 * u x ^ 2 + d * q x ≤ (v x + f x * u x) ^ 2 by
        rw [← hd]
        dsimp [q]
        nlinarith [sq_nonneg (v x + (f x - d) * u x), mul_nonneg (hsd x) (sq_nonneg (u x))])
    simpa only [Pi.add_apply, Pi.mul_apply, integral_add (hi.const_mul (c ^ 2)) (hq.const_mul d),
      integral_const_mul, hz, mul_zero, add_zero] using h
  rcases hs with hp | hn
  · exact bound c rfl fun x => mul_nonneg hc.le (sub_nonneg.mpr (hp x))
  · exact bound (-c) (by ring) fun x => mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (sub_nonpos.mpr (hn x))

noncomputable def U (x : ℝ) : ℝ := (4 + x ^ 2)⁻¹
noncomputable def F (x : ℝ) : ℝ := 2 * x / (4 + x ^ 2)
noncomputable def D (x : ℝ) : ℝ := -F x * U x

lemma den (x : ℝ) : 0 < 4 + x ^ 2 := by positivity
lemma Upos (x : ℝ) : 0 < U x := inv_pos.mpr (den x)
lemma Fabs (x : ℝ) : |F x| < 1 := by
  rw [abs_lt]
  unfold F
  constructor
  · rw [lt_div_iff₀ (den x)]
    nlinarith [sq_nonneg (x + 1)]
  · rw [div_lt_iff₀ (den x)]
    nlinarith [sq_nonneg (x - 1)]

lemma Uder (x : ℝ) : HasDerivAt U (D x) x := by
  have h := ((hasDerivAt_const x (4 : ℝ)).add ((hasDerivAt_id x).pow 2)).inv (den x).ne'
  change HasDerivAt U _ x at h
  convert h using 2
  simp only [D, F, U, Pi.add_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub,
    pow_one, mul_one, zero_add, div_eq_mul_inv, inv_pow]
  field_simp [(den x).ne'] <;> ring

lemma Ucont : Continuous U := continuous_iff_continuousAt.mpr fun x => (Uder x).continuousAt
lemma Fcont : Continuous F := by
  unfold F
  exact (by fun_prop : Continuous fun x : ℝ => 2 * x).div (by fun_prop) fun x => (den x).ne'

lemma Utop : Tendsto U atTop (𝓝 0) := by
  refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono' atTop ?_ tendsto_id)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  show x ≤ 4 + x ^ 2
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x by linarith)]

lemma Ubot : Tendsto U atBot (𝓝 0) := by
  unfold U
  simpa [Function.comp_def, U] using Utop.comp tendsto_neg_atBot_atTop

lemma Uint : Integrable fun x => U x ^ 2 := by
  refine integrable_inv_one_add_sq.mono' (Ucont.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h : U x ≤ (1 + x ^ 2)⁻¹ := by
    exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg x])
  have h' : U x ≤ 1 := (inv_le_one₀ (den x)).mpr (by nlinarith [sq_nonneg x])
  nlinarith [mul_nonneg (Upos x).le (sub_nonneg.mpr h')]

lemma small (C : ℝ) : ∃ a : ℝ, 0 < a ∧ |C| * a ^ 2 < 1 := by
  obtain ⟨a, ha, h⟩ := exists_pos_mul_lt (zero_lt_one : (0 : ℝ) < 1) (|C| + 1)
  have ha' : a < 1 := by nlinarith [mul_nonneg (abs_nonneg C) ha.le]
  refine ⟨a, ha, ?_⟩
  nlinarith [mul_nonneg (abs_nonneg C) (mul_nonneg ha.le (sub_nonneg.mpr ha'.le))]

lemma strictBound (C a : ℝ) (hC : |C| * a ^ 2 < 1) {p q : ℝ → ℝ}
    (hp : Integrable p) (hq : Integrable q) (hq0 : 0 ≤ q)
    (hp0 : 0 < ∫ x, p x) (h : ∀ x, q x ≤ a ^ 2 * p x) :
    C * ∫ x, q x < ∫ x, p x := by
  have hm := integral_mono hq (hp.const_mul (a ^ 2)) h
  rw [integral_const_mul] at hm
  calc
    _ ≤ |C| * ∫ x, q x := mul_le_mul_of_nonneg_right (le_abs_self C) (integral_nonneg hq0)
    _ ≤ |C| * (a ^ 2 * ∫ x, p x) := mul_le_mul_of_nonneg_left hm (abs_nonneg C)
    _ < _ := by rw [← mul_assoc]; simpa using mul_lt_mul_of_pos_right hC hp0

end OMA.P_mo_248436

open OMA.P_mo_248436

theorem OMA.solution : type_of% @OMA.S_mo_248436.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro c f u v hc hf ⟨M, hM⟩ hs hu hv ht hb hi hr
    exact coercive c f u v hc hf M hM hs hu hv ht hb hi hr
  · intro f g u v hf hg hu he x₀ x
    let A : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..y, f t
    have hd (y : ℝ) : HasDerivAt A (f y) y :=
      intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
        hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    have hAc : Continuous A := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
    have hh (y : ℝ) : HasDerivAt (fun t => Real.exp (A t) * u t) (Real.exp (A y) * g y) y := by
      rw [← he y, mul_add, add_comm (Real.exp (A y) * v y), ← mul_assoc]
      exact (hd y).exp.mul (hu y)
    have hc : Continuous fun y => Real.exp (A y) * g y := by fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hh y)
      (hc.intervalIntegrable x₀ x)
    change u x = Real.exp (-A x) * (Real.exp (A x₀) * u x₀ + ∫ t in x₀..x, Real.exp (A t) * g t)
    rw [h, show Real.exp (A x₀) * u x₀ + (Real.exp (A x) * u x - Real.exp (A x₀) * u x₀) =
      Real.exp (A x) * u x by ring, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · intro C
    obtain ⟨a, ha, hC⟩ := small C
    let u : ℝ → ℝ := fun x => U (a * x)
    let v : ℝ → ℝ := fun x => D (a * x) * a
    have hs : Continuous fun x : ℝ => a * x := by fun_prop
    have hu : Continuous u := Ucont.comp hs
    have hv : Continuous v := (((Fcont.comp hs).neg.mul hu).mul continuous_const)
    have hi : Integrable fun x => u x ^ 2 := Uint.comp_mul_left' ha.ne'
    have hb (x : ℝ) : v x ^ 2 ≤ a ^ 2 * u x ^ 2 := by
      have hF : F (a * x) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Fabs (a * x)).le 2
      dsimp [u, v, D]
      nlinarith [mul_nonneg (sub_nonneg.mpr hF) (mul_nonneg (sq_nonneg a) (sq_nonneg (U (a*x))))]
    have hj : Integrable fun x => v x ^ 2 :=
      (hi.const_mul (a ^ 2)).mono' (by fun_prop) (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb x)
    have hp : 0 < ∫ x, u x ^ 2 :=
      integral_pos_of_integrable_nonneg_nonzero (hu.pow 2) hi (fun x => sq_nonneg _)
        (x := 0) (pow_ne_zero _ (Upos _).ne')
    refine ⟨u, v, fun x => ?_, hv, Utop.comp (tendsto_id.const_mul_atTop ha),
      Ubot.comp (tendsto_id.const_mul_atBot ha), hi, hj,
      strictBound C a hC hi hj (fun x => sq_nonneg _) hp hb⟩
    simpa [u, v, Function.comp_def, mul_comm a] using (Uder (a * x)).scomp x ((hasDerivAt_id x).const_mul a)
  · refine ⟨F, U, D, Fcont, Fabs, Uder, Fcont.neg.mul Ucont, Utop, Ubot, Uint, ?_, ?_⟩
    · exact integral_pos_of_integrable_nonneg_nonzero (Ucont.pow 2) Uint (fun x => sq_nonneg _)
        (x := 0) (pow_ne_zero _ (Upos 0).ne')
    · intro x
      simp [D]
  · intro c w hc hi
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hi
      (Eventually.of_forall fun x => ?_)
    change c ^ 2 * ‖w x‖ ^ 2 ≤ ‖((|x| + c : ℝ) : ℂ) * w x‖ ^ 2
    rw [norm_mul, Complex.norm_of_nonneg (by positivity), mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hc.le (by linarith [abs_nonneg x]) 2) (sq_nonneg _)
  · intro C
    obtain ⟨a, ha, hC⟩ := small C
    let w : ℝ → ℂ := fun x => (max (a - |x|) 0 : ℝ)
    let p : ℝ → ℝ := fun x => ‖w x‖ ^ 2
    let q : ℝ → ℝ := fun x => ‖((|x| : ℝ) : ℂ) * w x‖ ^ 2
    have hw : Continuous w := by dsimp [w]; fun_prop
    have hzero (x : ℝ) (h : x ∉ Icc (-a) a) : w x = 0 := by
      have hx : ¬ |x| ≤ a := fun hh => h (abs_le.mp hh)
      simp [w, max_eq_right (sub_nonpos.mpr (le_of_not_ge hx))]
    have hp : Integrable p := (by dsimp [p]; fun_prop : Continuous p).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := -a) (b := a)) fun x hx => by simp [p, hzero x hx])
    have hq : Integrable q := (by dsimp [q]; fun_prop : Continuous q).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := -a) (b := a)) fun x hx => by simp [q, hzero x hx])
    refine ⟨w, hw, hp, hq, strictBound C a hC hp hq (fun x => sq_nonneg _) ?_ ?_⟩
    · refine integral_pos_of_integrable_nonneg_nonzero (by fun_prop) hp
        (fun x => sq_nonneg _) (x := 0) ?_
      simpa [p, w, max_eq_left ha.le, Complex.norm_of_nonneg ha.le] using pow_ne_zero 2 ha.ne'
    · intro x
      by_cases hx : x ∈ Icc (-a) a
      · rw [norm_mul, Complex.norm_of_nonneg (abs_nonneg x), mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2) (sq_nonneg _)
      · simp [p, q, hzero x hx]
