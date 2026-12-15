import OMAStatements.S_mo_172931
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions

open OMA.S_mo_172931

theorem OMA.solution : type_of% @OMA.S_mo_172931.main := by
  intro E _ _ _ _ _ hdim U ho hc ω hn s hs hw
  refine fun p hp q hq => ho.is_const_of_fderiv_eq_zero hc hs ?_ hp hq
  intro p hp
  apply ContinuousLinearMap.ext
  intro x
  change fderiv ℝ s p x = 0
  by_contra hx
  let d := fderiv ℝ s p
  let l : E →ₗ[ℝ] ℝ := (ω p).toMultilinearMap.toLinearMap ![x, x] 1
  have hl (y : E) : l y = ω p ![x, y] := by
    change (ω p).toMultilinearMap (Function.update ![x, x] 1 y) = ω p ![x, y]
    have he : (Function.update ![x, x] 1 y : Fin 2 → E) = ![x, y] := by
      funext i
      fin_cases i <;> simp [Function.update]
    exact congrArg (ω p).toMultilinearMap he
  let L : E →ₗ[ℝ] ℝ × ℝ := d.toLinearMap.prod l
  have hL : Function.Injective L := by
    intro a b hab
    have hdab : d a = d b := congrArg Prod.fst hab
    have hlab : l a = l b := congrArg Prod.snd hab
    have hd : d (a - b) = 0 := by rw [map_sub, hdab, sub_self]
    have hl' : ω p ![x, a - b] = 0 := by
      rw [← hl, map_sub, hlab, sub_self]
    apply sub_eq_zero.mp
    apply hn p hp (a - b)
    intro z
    have hz := hw p hp x (a - b) z
    change d x * ω p ![a - b, z] + d (a - b) * ω p ![z, x] +
      d z * ω p ![x, a - b] = 0 at hz
    rw [hd, hl'] at hz
    simp only [zero_mul, add_zero, mul_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left hx
  have hle := LinearMap.finrank_le_finrank_of_injective hL
  rw [Module.finrank_prod, Module.finrank_self, ← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex] at hle
  omega
