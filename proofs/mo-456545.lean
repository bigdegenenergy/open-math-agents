import OMAStatements.S_mo_456545
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_456545

namespace OMA.P_mo_456545

lemma avoid {s : Set ℝ} (hs : s.Countable) (R : ℝ) :
    ∃ r : ℝ, R < r ∧ 0 < r ∧ r ∉ s := by
  classical
  let b := max R 0
  by_contra! h
  have hsub : Set.Ioo b (b + 1) ⊆ s := by
    intro r hr
    exact h r (lt_of_le_of_lt (le_max_left R 0) hr.1)
      (lt_of_le_of_lt (le_max_right R 0) hr.1)
  have hle := Cardinal.Real.Ioo_countable_iff.mp (hs.mono hsub)
  linarith

lemma constant_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f 0 x) (x y : ℝ) : f x = f y :=
  is_const_of_deriv_eq_zero (fun z => (hf z).differentiableAt)
    (fun z => (hf z).deriv) x y

end OMA.P_mo_456545

open OMA.P_mo_456545

theorem OMA.solution : type_of% @OMA.S_mo_456545.main := by
  constructor
  · intro μ lam R hlam
    let s : Set ℝ := {r | 0 < r ∧ ∃ k : ℕ, μ k / r ^ 2 = lam}
    have hc : s.Countable := by
      apply (Set.countable_range (fun k : ℕ => Real.sqrt (μ k / lam))).mono
      intro r hr
      change 0 < r ∧ (∃ k : ℕ, μ k / r ^ 2 = lam) at hr
      obtain ⟨hr, k, hk⟩ := hr
      refine ⟨k, ?_⟩
      have hsq : μ k / lam = r ^ 2 :=
        (div_eq_iff hlam.ne').2 <| by
          rw [mul_comm]
          exact (div_eq_iff (pow_ne_zero 2 hr.ne')).1 hk
      change Real.sqrt (μ k / lam) = r
      rw [hsq, Real.sqrt_sq_eq_abs, abs_of_pos hr]
    refine ⟨hc, ?_⟩
    obtain ⟨r, hR, hr, hn⟩ := avoid hc R
    exact ⟨r, hR, hr, fun k hk => hn ⟨hr, k, hk⟩⟩
  · intro lam R hlam
    let a := Real.sqrt lam
    have ha : 0 < a := Real.sqrt_pos.2 hlam
    have ha2 : a ^ 2 = lam := Real.sq_sqrt hlam.le
    obtain ⟨r, hR, hr, hnr⟩ :=
      avoid (Set.countable_range (fun n : ℤ => (n : ℝ) * Real.pi / a)) R
    have hs : Real.sin (a * r) ≠ 0 := by
      intro hz
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hz
      exact hnr ⟨n, (div_eq_iff ha.ne').2 (hn.trans (mul_comm a r))⟩
    refine ⟨r, hR, hr, ?_⟩
    intro u hu hdu hode h0 hr'
    have hU (x : ℝ) : HasDerivAt u (deriv u x) x :=
      (hu x).hasDerivAt
    have hV (x : ℝ) : HasDerivAt (deriv u) (-lam * u x) x := by
      rw [← hode x]
      exact (hdu x).hasDerivAt
    let phase (x : ℝ) := a * u x * Real.sin (a * x) + deriv u x * Real.cos (a * x)
    have hp (x : ℝ) : HasDerivAt phase 0 x := by
      have hax : HasDerivAt (fun y : ℝ => a * y) a x := hasDerivAt_const_mul a
      have hd : HasDerivAt phase
          (a * deriv u x * Real.sin (a * x) + a * u x * (Real.cos (a * x) * a) +
            (-lam * u x * Real.cos (a * x) + deriv u x * (-Real.sin (a * x) * a))) x :=
        (((hU x).const_mul a).mul hax.sin).add ((hV x).mul hax.cos)
      convert hd using 1
      rw [← ha2]
      ring
    have hp0 : phase r = phase 0 := constant_of_hasDerivAt_zero hp r 0
    have hmul : a * u r * Real.sin (a * r) = 0 := by
      simpa [phase, hr', h0] using hp0
    have hur : u r = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hs)).resolve_left ha.ne'
    let energy (x : ℝ) := deriv u x ^ 2 + lam * u x ^ 2
    have he (x : ℝ) : HasDerivAt energy 0 x := by
      have hd : HasDerivAt energy
          ((-lam * u x * deriv u x + deriv u x * (-lam * u x)) +
            lam * (deriv u x * u x + u x * deriv u x)) x := by
        simp only [energy, pow_two]
        exact ((hV x).fun_mul (hV x)).fun_add (((hU x).fun_mul (hU x)).const_mul lam)
      convert hd using 1
      ring
    intro x
    have hex : energy x = energy r := constant_of_hasDerivAt_zero he x r
    have hz : deriv u x ^ 2 + lam * u x ^ 2 = 0 := by
      simpa [energy, hr', hur] using hex
    by_contra hne
    have hpos : 0 < lam * u x ^ 2 :=
      mul_pos hlam (sq_pos_of_ne_zero hne)
    linarith [sq_nonneg (deriv u x)]
