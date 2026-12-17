import OMAStatements.S_mo_225366
import Mathlib.Tactic.NormNum

open OMA.S_mo_225366 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_225366.main := by
  intro M T F g scale hzero hcompose hdiagonal hdifferentiable
  have hmixed (z : PairAt T) :
      deriv (fun t => deriv (fun s => g (F s (F t z))) 0) 0 =
        deriv (deriv (fun t => g (F t z))) 0 := by
    have h : (fun t => deriv (fun s => g (F s (F t z))) 0) =ᶠ[𝓝 (0 : ℝ)]
        deriv (fun t => g (F t z)) := by
      filter_upwards [hcompose z] with t ht
      have hs : (fun s => g (F s (F t z))) =ᶠ[𝓝 (0 : ℝ)] (fun s => g (F (t + s) z)) :=
        ht.mono fun s hs => congrArg g hs
      calc
        deriv (fun s => g (F s (F t z))) 0 = deriv (fun s => g (F (t + s) z)) 0 :=
          hs.deriv_eq
        _ = deriv (fun s => g (F s z)) t := by
          simpa only [add_zero] using deriv_comp_const_add (fun s => g (F s z)) t 0
    exact h.deriv_eq
  have hlie (z : PairAt T) :
      lie F (lie F g) z = deriv (deriv (fun t => g (F t z))) 0 := hmixed z
  refine ⟨⟨?_, ?_⟩, hmixed, ?_⟩
  · intro h z
    apply (hdifferentiable z).hasDerivAt.congr_deriv
    rw [← hlie z, h z, hzero z]
  · intro h z
    rw [hlie z, (h z).deriv, hzero z]
  · intro z
    let f : ℝ → ℝ := fun t => g (F t z)
    have h : (fun t => g (F t (F t z))) =ᶠ[𝓝 (0 : ℝ)] (fun t => f (2 * t)) :=
      (hdiagonal z).mono fun t ht => by simpa only [f, two_mul] using congrArg g ht
    have hscale : deriv (fun t => f (2 * t)) = fun t => 2 * deriv f (2 * t) := by
      funext t
      simpa only [smul_eq_mul] using deriv_comp_mul_left (2 : ℝ) f t
    calc
      deriv (deriv (fun t => g (F t (F t z)))) 0 =
          deriv (deriv (fun t => f (2 * t))) 0 := h.deriv.deriv_eq
      _ = 4 * lie F (lie F g) z := by
        rw [hscale, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, mul_zero,
          ← mul_assoc, hlie z]
        norm_num [f]
