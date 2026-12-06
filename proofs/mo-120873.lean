import OMAStatements.S_mo_120873
import Mathlib.LinearAlgebra.TensorProduct.Associator

open OMA.S_mo_120873
open scoped TensorProduct

namespace OMA.P_mo_120873

def eval (q : Fin 3 → Fin 3) : Cube →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin 3) ℂ).compLinearMap
    (fun i => LinearMap.proj (q i)))

lemma eval_tprod (q : Fin 3 → Fin 3) (v : Fin 3 → V) :
    eval q (PiTensorProduct.tprod ℂ v) = ∏ i, v i (q i) := by
  simp [eval]

def s (i : Fin 3) : Fin 3 := if i = 2 then 1 else 0

def t (i : Fin 3) : Fin 3 := if i = 0 then 1 else 0

def v (i : Fin 3) : V := fun j => if j = s i then 1 else 0

lemma left_val :
    eval s (young (Equiv.swap 0 1) (Equiv.swap 0 2) v) = 2 := by
  simp only [young, map_add, map_sub, eval_tprod, Fin.prod_univ_three, v, s,
    Function.comp_apply, Equiv.swap_apply_def, if_true, if_false, eq_self,
    show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide]
  <;> norm_num

lemma right_val :
    eval t (young (Equiv.swap 0 2) (Equiv.swap 0 1) v) = 1 := by
  simp only [young, map_add, map_sub, eval_tprod, Fin.prod_univ_three, v, s, t,
    Function.comp_apply, Equiv.swap_apply_def, if_true, if_false, eq_self,
    show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide]
  <;> norm_num

end OMA.P_mo_120873

open OMA.P_mo_120873

theorem OMA.solution : type_of% @OMA.S_mo_120873.main := by
  rintro ⟨f,hf⟩
  have hz : f (fun i => v i ⊗ₜ[ℂ] v i) = 0 :=
    f.map_eq_zero_of_eq _ (i := 0) (j := 1) (by
      have hv : v 0 = v 1 := by funext j; simp [v, s]
      simp [hv]) (by decide)
  have hc : component v v = 0 := (hf v v).symm.trans hz
  have he := congrArg (fun x => TensorProduct.lid ℂ ℂ
    (TensorProduct.map (eval s) (eval t) x)) hc
  simpa [component, left_val, right_val, TensorProduct.lid_tmul] using he
