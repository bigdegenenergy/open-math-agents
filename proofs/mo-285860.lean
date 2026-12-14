import OMAStatements.S_mo_285860
import Mathlib

open OMA.S_mo_285860

namespace OMA.P_mo_285860

variable {n : ℕ} {k : Type} [Field k]

theorem tensorUnits (a b i j : Fin n) (T : Fin n × Fin n → k) :
    tensorAct (matUnit k a b) (matUnit k b a) T (i, j) =
      if i = a then if j = b then T (b, a) else 0 else 0 := by
  by_cases hi : i = a <;> by_cases hj : j = b <;>
    simp [tensorAct, matUnit, hi, hj, ite_mul]

theorem glSwap : glSplitCasimir n k = swapOp2 n k := by
  funext T p
  rcases p with ⟨i, j⟩
  simp [glSplitCasimir, tensorUnits, swapOp2, Finset.sum_ite_eq']

theorem unitProduct (a b i j : Fin n) :
    matMul (matUnit k a b) (matUnit k b a) i j =
      if i = a then if j = a then (1 : k) else 0 else 0 := by
  by_cases hi : i = a <;> by_cases hj : j = a <;>
    simp [matMul, matUnit, hi, hj, ite_mul]

theorem quad (hn : (n : k) ≠ 0) (i j : Fin n) :
    slQuadCasimir n k i j = (((n : k) * (n : k) - 1) * (n : k)⁻¹) * matId n k i j := by
  have hh := mul_inv_cancel₀ hn
  by_cases h : i = j
  · subst j
    simp [slQuadCasimir, unitProduct, matId, Finset.sum_ite_eq', Finset.sum_ite_irrel]
    linear_combination -(n : k) * hh
  · have h' : j ≠ i := Ne.symm h
    simp [slQuadCasimir, unitProduct, matId, h, h', Finset.sum_ite_irrel, Finset.sum_ite_eq']

theorem diagFormula (X : Mat n k) (T : Fin n × Fin n → k) (i j : Fin n) :
    diagAct X T (i, j) = (∑ a : Fin n, X i a * T (a, j)) +
      ∑ a : Fin n, X j a * T (i, a) := by
  have right :
      tensorAct (matId n k) X T (i, j) = ∑ a : Fin n, X j a * T (i, a) := by
    unfold tensorAct
    rw [Finset.sum_comm]
    simp [matId, ite_mul, Finset.sum_ite_eq']
  simp [diagAct, op2Add, right, tensorAct, matId, mul_ite, ite_mul, Finset.sum_ite_eq']

theorem diagLinear (X : Mat n k) (T : Fin n × Fin n → k) (a b : k) (i j : Fin n) :
    diagAct X (fun q => a * T q + b * T (q.2, q.1)) (i, j) =
      a * diagAct X T (i, j) + b * diagAct X T (j, i) := by
  simp only [diagFormula, mul_add, Finset.mul_sum]
  have first (l : Fin n) :
      X i l * (a * T (l, j)) + X i l * (b * T (j, l)) =
        a * (X i l * T (l, j)) + b * (X i l * T (j, l)) := by ring
  have second (l : Fin n) :
      X j l * (a * T (i, l)) + X j l * (b * T (l, i)) =
        a * (X j l * T (i, l)) + b * (X j l * T (l, i)) := by ring
  simp_rw [first, second, Finset.sum_add_distrib]
  ring

end OMA.P_mo_285860

open OMA.P_mo_285860

theorem OMA.solution : type_of% @OMA.S_mo_285860.main := by
  constructor
  · intro n k _
    have hs : slSplitCasimir n k = op2Sub (swapOp2 n k) (op2Smul ((n : k)⁻¹) (idOp2 n k)) := by
      unfold slSplitCasimir
      rw [glSwap]
    have hr (u : k) : yangR n k u = op2Add (idOp2 n k) (op2Smul u⁻¹ (swapOp2 n k)) := by
      unfold yangR
      rw [hs]
      funext T p
      simp [op2Add, op2Sub, op2Smul]
    have hp (u : k) : yangRPoly n k u = op2Add (op2Smul u (idOp2 n k)) (swapOp2 n k) := by
      unfold yangRPoly
      rw [hs]
      funext T p
      simp only [op2Add, op2Sub, op2Smul, idOp2]
      ring
    refine ⟨glSwap, hs, quad, ?_, ?_, fun u => ⟨hr u, hp u⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro X T p
      rcases p with ⟨i, j⟩
      have hfun (S : Fin n × Fin n → k) :
          slSplitCasimir n k S = fun q => (-(n : k)⁻¹) * S q + 1 * S (q.2, q.1) := by
        rw [hs]
        funext q
        simp only [op2Sub, swapOp2, op2Smul, idOp2]
        ring
      simp only [op2Comm, hfun, diagLinear, sub_self]
    · intro u X T p
      rcases p with ⟨i, j⟩
      simp only [op2Comm, hr, op2Add, idOp2, op2Smul, swapOp2]
      change diagAct X T (i, j) + u⁻¹ * diagAct X T (j, i) -
        diagAct X (fun q => T q + u⁻¹ * T (q.2, q.1)) (i, j) = 0
      have h := diagLinear X T 1 u⁻¹ i j
      simp only [one_mul] at h
      rw [h, sub_self]
    · intro u v T p
      simp only [hp, embed12, embed13, embed23, op2Add, op2Smul, idOp2, swapOp2]
      ring
    · intro u v hu hv huv T p
      have hd : u - v ≠ 0 := sub_ne_zero.mpr huv
      simp only [hr, embed12, embed13, embed23, op2Add, op2Smul, idOp2, swapOp2]
      field_simp [hu, hv, hd] <;> ring
    · intro u T p
      simp only [hr, op2Add, op2Smul, idOp2, swapOp2, inv_neg, Prod.mk.eta]
      ring
    · intro T p
      constructor <;>
        simp only [hs, op3Comm, op3Add, embed12, embed13, embed23, op2Sub, op2Smul, idOp2, swapOp2] <;>
        ring
    · intro u v hu hv huv T p
      have hd : u - v ≠ 0 := sub_ne_zero.mpr huv
      simp only [classicalR, hs, op3Comm, embed12, embed13, embed23, op2Sub, op2Smul, idOp2, swapOp2]
      field_simp [hu, hv, hd] <;> ring
  · intro k _ htwo
    have hh := mul_inv_cancel₀ htwo
    constructor
    · rw [slSplitCasimir, glSwap]
      funext T p
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        norm_num [sl2ChevalleySplitCasimir, sl2E, sl2F, sl2H, op2Add, op2Sub, op2Smul,
          idOp2, swapOp2, tensorAct, matUnit, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination T (0, 0) * hh | linear_combination T (1, 1) * hh
    · intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [sl2ChevalleyQuadCasimir, sl2E, sl2F, sl2H, matMul, matUnit, matId,
          Fin.sum_univ_two] <;> first | ring1 | linear_combination -hh
