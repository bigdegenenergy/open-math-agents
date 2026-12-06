import OMAStatements.S_mo_78862
import Mathlib.Analysis.Complex.RealDeriv

open OMA.S_mo_78862
open Complex MeasureTheory

namespace OMA.P_mo_78862

lemma const_of_zero (f : ℝ → ℂ) (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (f := f) (f' := fun _ => (0 : ℂ))
    (fun t _ => h t) (continuous_const.intervalIntegrable 0 t)
  apply sub_eq_zero.mp
  simpa using he.symm

lemma exp_der (a : ℂ) (t : ℝ) :
    HasDerivAt (expPath a) (a * expPath a t) t := by
  have h : HasDerivAt (fun z : ℂ => a * z) a (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).const_mul a
  have h' := (Complex.hasDerivAt_exp (a * (t : ℂ))).comp (t : ℂ) h
  change HasDerivAt (fun s : ℝ => Complex.exp (a * (s : ℂ))) (a * Complex.exp (a * (t : ℂ))) t
  rw [mul_comm]
  exact h'.comp_ofReal

lemma period_end : expPath period 1 = 1 := by
  simpa [expPath, period] using Complex.exp_two_pi_mul_I

lemma period_neg_end : expPath (-period) 1 = 1 := by
  simp [expPath, Complex.exp_neg, period, Complex.exp_two_pi_mul_I]

lemma period_sol (x : ℂ) :
    Solves (scalar period) (fun t => expPath period t * x) := by
  intro t
  simpa [scalar, mul_assoc] using (exp_der period t).mul_const x

lemma period_same (v : ℝ → ℂ) (hv : Solves (scalar period) v) :
    v 1 = v 0 := by
  have h : ∀ t, HasDerivAt (fun s => expPath (-period) s * v s) 0 t := by
    intro t
    have hh := (exp_der (-period) t).mul (hv t)
    have hz : -period * expPath (-period) t * v t +
        expPath (-period) t * scalar period t (v t) = 0 := by
      unfold scalar
      ring
    rw [hz] at hh
    exact hh
  have he := const_of_zero _ h 1
  rw [period_neg_end] at he
  simpa [expPath] using he

lemma zero_sol (x : ℂ) : Solves (scalar 0) (fun _ => x) := by
  intro t
  simpa [scalar] using hasDerivAt_const t x

lemma zero_same (v : ℝ → ℂ) (hv : Solves (scalar 0) v) (t : ℝ) :
    v t = v 0 := const_of_zero v (fun t => by simpa [scalar] using hv t) t

lemma lift_linear (x : ℂ × ℂ) :
    ∀ t, HasDerivAt (fun s : ℝ => x.1 + period * x.2 * (s : ℂ)) (period * x.2) t := by
  intro t
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    exact Complex.ofRealCLM.hasDerivAt (x := t)
  simpa using (h.const_mul (period * x.2)).const_add x.1

lemma lift_zero (x y : ℂ × ℂ) :
    LiftedTransport (fun _ => period) id (scalar 0) x y ↔
      y = (x.1 + period * x.2, x.2) := by
  constructor
  · rintro ⟨u, v, hu, hv, h0, h1⟩
    have hvc : ∀ t, v t = x.2 := fun t => (zero_same v hv t).trans (congrArg Prod.snd h0)
    have hd : ∀ t, HasDerivAt (fun s => u s - (x.1 + period * x.2 * (s : ℂ))) 0 t := by
      intro t
      have hh := (hu t).sub (lift_linear x t)
      change HasDerivAt (u - fun s : ℝ => x.1 + period * x.2 * (s : ℂ)) 0 t
      simpa [hvc, id] using hh
    have he := const_of_zero _ hd 1
    have h0u := congrArg Prod.fst h0
    have h1u := congrArg Prod.fst h1
    have h1v := congrArg Prod.snd h1
    apply Prod.ext
    · simp at he h0u h1u
      rw [h0u, sub_self] at he
      exact h1u.symm.trans (sub_eq_zero.mp he)
    · exact h1v.symm.trans (hvc 1)
  · rintro rfl
    refine ⟨fun t => x.1 + period * x.2 * (t : ℂ), fun _ => x.2, ?_, zero_sol _, ?_, ?_⟩
    · simpa using lift_linear x
    · simp
    · simp

lemma lift_period (x y : ℂ × ℂ) :
    LiftedTransport (fun _ => period) id (scalar period) x y ↔ y = x := by
  constructor
  · rintro ⟨u, v, hu, hv, h0, h1⟩
    have hh : ∀ t, HasDerivAt (fun s => u s - v s) 0 t := by
      intro t
      change HasDerivAt (u - v) 0 t
      simpa [id, scalar] using (hu t).sub (hv t)
    have he := const_of_zero _ hh 1
    have hv' := period_same v hv
    rw [hv'] at he
    have hU : u 1 = u 0 := by linear_combination he
    rw [← h1, ← h0, hU, hv']
  · intro h
    subst y
    refine ⟨fun t => x.1 - x.2 + expPath period t * x.2,
      fun t => expPath period t * x.2, ?_, period_sol _, ?_, ?_⟩
    · intro t
      simpa [scalar, id] using ((period_sol x.2) t).const_add (x.1 - x.2)
    · simp [expPath]
    · simp [period_end]

end OMA.P_mo_78862

open OMA.P_mo_78862

theorem OMA.solution : type_of% @OMA.S_mo_78862.main := by
  refine ⟨?_, ?_, lift_zero, lift_period, ?_⟩
  · intro n α ha coeff x y
    have hc (v : ℝ → Fin (n + 1) → ℂ)
        (hv : Solves (fun t v => α t • companion coeff t v) v) :
        Continuous (fun t => α t * v t 0) :=
      ha.mul ((continuous_apply 0).comp (continuous_iff_continuousAt.mpr
        (fun t => (hv t).continuousAt)))
    constructor
    · rintro ⟨u, v, hu, hv, h0, h1⟩
      refine ⟨v, hv, congrArg Prod.snd h0, congrArg Prod.snd h1, ?_⟩
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hu t)
        ((hc v hv).intervalIntegrable 0 1)
      rw [h]
      rw [← congrArg Prod.fst h0, ← congrArg Prod.fst h1]
      simp
    · rintro ⟨v, hv, h0, h1, hi⟩
      refine ⟨fun t => x.1 + ∫ s in (0 : ℝ)..t, α s * v s 0, v, ?_, hv, ?_, ?_⟩
      · intro t
        have hh := hc v hv
        exact (intervalIntegral.integral_hasDerivAt_right
          (hh.intervalIntegrable 0 t) (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt).const_add _
      · simp [h0]
      · exact Prod.ext hi.symm h1
  · intro x y
    have h0 : Transport (scalar 0) x y ↔ y = x := by
      constructor
      · rintro ⟨v, hv, h0, h1⟩
        rw [← h1, ← h0, zero_same v hv 1]
      · intro h
        subst y
        exact ⟨fun _ => x, zero_sol x, rfl, rfl⟩
    have hp : Transport (scalar period) x y ↔ y = x := by
      constructor
      · rintro ⟨v, hv, h0, h1⟩
        rw [← h1, ← h0, period_same v hv]
      · intro h
        subst y
        exact ⟨fun t => expPath period t * x, period_sol x, by simp [expPath], by simp [period_end]⟩
    exact h0.trans hp.symm
  · refine ⟨(0, 1), (period, 1), (lift_zero _ _).mpr (by simp), ?_⟩
    rw [lift_period]
    intro h
    have h' : period = 0 := congrArg Prod.fst h
    have hn : period ≠ 0 := by
      unfold period
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    exact hn h'
