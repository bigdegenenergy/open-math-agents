import OMAStatements.S_mo_207100
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic

open OMA.S_mo_207100
open scoped BigOperators

namespace OMA.P_mo_207100

abbrev G := Zsqrtd (-1)

def lift (z : CInt) : G := ⟨z.re, z.im⟩

theorem lift_inj : Function.Injective lift := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  cases Zsqrtd.mk.inj h with
  | intro h₁ h₂ => cases h₁; cases h₂; rfl

@[simp] theorem lift_zero : lift CInt.zero = 0 := rfl
@[simp] theorem lift_one : lift CInt.one = 1 := rfl
@[simp] theorem lift_int (a : Int) : lift (CInt.ofInt a) = (a : G) := rfl
@[simp] theorem lift_add (a b : CInt) : lift (a.add b) = lift a + lift b := rfl
@[simp] theorem lift_mul (a b : CInt) : lift (a.mul b) = lift a * lift b := by
  apply Zsqrtd.ext <;> simp [lift, CInt.mul] <;> ring

theorem conj_mul (z : CInt) : CInt.mul z z.conj = CInt.ofInt z.normSq := by
  cases z
  congr 1 <;> simp [CInt.mul, CInt.conj, CInt.ofInt, CInt.normSq] <;> ring

@[simp] theorem lift_sum (n : Nat) (f : Fin n → CInt) :
    lift (sumCInt n f) = ∑ i, lift (f i) := by
  induction n with
  | zero => simp [sumCInt]
  | succ n ih => rw [sumCInt, lift_add, ih, Fin.sum_univ_castSucc]; rfl

def M {n : Nat} (A : Mat n) : Matrix (Fin n) (Fin n) G := fun i j => lift (A i j)

@[simp] theorem M_mul {n : Nat} (A B : Mat n) : M (matMul A B) = M A * M B := by
  funext i j
  simp [M, matMul, Matrix.mul_apply]

@[simp] theorem M_one (n : Nat) : M (matOne n) = 1 := by
  funext i j
  by_cases h : i = j <;> simp [M, matOne, Matrix.one_apply, h]

@[simp] theorem M_smul {n : Nat} (s : CInt) (A : Mat n) :
    M (matSmul s A) = lift s • M A := by
  funext i j
  simp [M, matSmul, Matrix.smul_apply, smul_eq_mul]

@[simp] theorem M_diag {n : Nat} (A : Mat n) :
    M (expDiag A) = Matrix.diagonal (M A).diag := by
  funext i j
  by_cases h : i = j <;> simp [M, expDiag, Matrix.diagonal_apply, h]

@[simp] theorem lift_trace {n : Nat} (A : Mat n) :
    lift (matTrace A) = (M A).trace := by
  simp [matTrace, Matrix.trace, M]

theorem part1 : Part1CommutingSquare := by
  intro n c H A h
  let B := matMul (matAdj H) (matMul A H)
  have hc : M H * M (matAdj H) = (↑((n : Int) * c) : G) • (1 : Matrix (Fin n) (Fin n) G) := by
    calc
      M H * M (matAdj H) = M (matMul H (matAdj H)) := (M_mul ..).symm
      _ = M (matSmul (CInt.ofInt ((n : Int) * c)) (matOne n)) :=
        congrArg M (funext fun i => funext fun j => h.2 i j)
      _ = _ := by simp only [M_smul, lift_int, M_one]
  have ht : (M B).trace = (↑((n : Int) * c) : G) * (M A).trace := by
    simp only [B, M_mul]
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hc, Matrix.mul_smul, mul_one, Matrix.trace_smul]
    rfl
  constructor
  · apply lift_inj
    simpa only [lift_trace, lift_mul, lift_int] using ht
  · intro j k
    change expDiag (matMul H (matMul (expDiag B) (matAdj H))) j k = _
    by_cases e : j = k
    · subst k
      apply lift_inj
      simp only [expDiag, if_pos rfl, matSmul, matOne, lift_mul, lift_one, mul_one, lift_int, lift_trace]
      change M (matMul H (matMul (expDiag B) (matAdj H))) j j = _
      rw [M_mul, M_mul, M_diag, Matrix.mul_apply]
      simp only [Matrix.diagonal_mul, Matrix.diag_apply]
      have hn (r : Fin n) : M H j r * M (matAdj H) r j = (c : G) := by
        change lift (H j r) * lift ((H j r).conj) = _
        rw [← lift_mul, conj_mul, h.1, lift_int]
      calc
        _ = ∑ r : Fin n, (c : G) * M B r r := by
          apply Finset.sum_congr rfl
          intro r _
          rw [mul_left_comm, hn]
          exact mul_comm _ _
        _ = _ := by
          rw [← Finset.mul_sum]
          change (c : G) * (M B).trace = _
          rw [ht]
          simp only [Int.cast_mul, if_true, lift_one, mul_one]
          ring
    · apply lift_inj
      simp [expDiag, matOne, matSmul, e]

@[simp] theorem lift_list (l : List CInt) : lift (listSumCInt l) = (l.map lift).sum := by
  induction l <;> simp [listSumCInt, *]

theorem list_flat_sum {α : Type*} (l : List α) (f : α → List G) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l <;> simp [List.flatMap_cons, List.sum_append, *]

theorem list_fin_sum (n : Nat) (f : Fin n → G) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last, List.map_append, List.sum_append, Fin.sum_univ_castSucc]
    simp [List.map_map, Function.comp_def, ih]

@[simp] theorem M_pow {n : Nat} (W : Mat n) (L : Nat) : M (matPow W L) = M W ^ L := by
  induction L <;> simp [matPow, pow_succ, *]

theorem chain {n : Nat} (W : Mat n) (L : Nat) (a b : Fin n) :
    lift (chainPartFn W L a b) = (M W ^ (L + 1)) a b := by
  induction L generalizing a with
  | zero => simp [chainPartFn, allSpins, chainWeight, M]
  | succ L ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [chainPartFn, allSpins, lift_list, List.map_map, List.map_flatMap, list_flat_sum,
      Function.comp_def, chainWeight, lift_mul]
    simp_rw [List.sum_map_mul_left]
    rw [list_fin_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (M W a i * ·)
    simpa only [chainPartFn, lift_list, List.map_map, Function.comp_def] using ih i

theorem part2 : Part2StatMechBridge := by
  have h (n L : Nat) (W : Mat n) (a b : Fin n) :
      chainPartFn W L a b = matPow W (L + 1) a b := by
    apply lift_inj
    change _ = M (matPow W (L + 1)) a b
    rw [M_pow, chain]
  exact ⟨h, fun n L W => congrArg (sumCInt n) (funext fun a => h n L W a a)⟩

theorem part3 : Part3TypeIIAndConcreteModels := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n c H
    simp only [IsComplexHadamard, IsTypeIISpinModel, matAdj, conj_mul, CInt.ofInt, CInt.mk.injEq, and_true]
  · constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide
  · constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide
  · intro x y
    constructor <;> apply lift_inj <;> apply Zsqrtd.ext <;>
      (simp [cyclePartFn, sumCInt, chainPartFn, allSpins, List.finRange_succ, listSumCInt,
        chainWeight, isingMat, lift, CInt.zero, CInt.mul, CInt.add, CInt.ofInt, Fin.succ] <;> ring)

theorem part4 : Part4JonesProjection := by
  have h (n : Nat) : ∀ (i j : Fin n), M (jonesProj n) i j = 1 := fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro n i j
    apply lift_inj
    change M (matMul (jonesProj n) (jonesProj n)) i j = M (matSmul (CInt.ofInt n) (jonesProj n)) i j
    simp [M_mul, M_smul, Matrix.mul_apply, Matrix.smul_apply, h, smul_eq_mul]
  · intro n
    apply lift_inj
    simp [Matrix.trace, h]
  · intro n A i j
    apply lift_inj
    change M (matMul (jonesProj n) (matMul (expDiag A) (jonesProj n))) i j =
      M (matSmul (matTrace A) (jonesProj n)) i j
    rw [M_mul, M_mul, M_diag, Matrix.mul_apply]
    simp [Matrix.diagonal_mul, Matrix.smul_apply, h, smul_eq_mul, Matrix.trace]

end OMA.P_mo_207100

theorem OMA.solution : type_of% @OMA.S_mo_207100.main :=
  ⟨OMA.P_mo_207100.part1, OMA.P_mo_207100.part2, OMA.P_mo_207100.part3, OMA.P_mo_207100.part4⟩
