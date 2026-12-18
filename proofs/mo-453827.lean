import OMAStatements.S_mo_453827

open OMA.S_mo_453827
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_453827.main := by
  intro x hx
  have hx' := abs_lt.mp hx
  have hden : 1 - x ^ 2 ≠ 0 := by nlinarith [sq_lt_sq' hx'.1 hx'.2]
  have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hnum : HasDerivAt (fun _ : ℝ => (-1 : ℝ)) 0 x := hasDerivAt_const ..
  have hexp := (hnum.fun_div (hpow.const_sub 1) hden).exp
  have hbranch : mollifier =ᶠ[𝓝 x] (fun y => Real.exp (-1 / (1 - y ^ 2))) := by
    filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with y hy
    exact if_pos (abs_lt.mpr hy)
  have hcoef : (0 * (1 - x ^ 2) - (-1 : ℝ) * (-(2 * x))) / (1 - x ^ 2) ^ 2 =
      (-2 * x) / (1 - x ^ 2) ^ 2 := by ring
  simp only [hcoef] at hexp
  rw [show mollifier x = Real.exp (-1 / (1 - x ^ 2)) from if_pos hx, mul_comm]
  exact hexp.congr_of_eventuallyEq hbranch
