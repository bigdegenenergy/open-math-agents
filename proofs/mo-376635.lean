import OMAStatements.S_mo_376635
import Mathlib.Tactic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Matrix.Mul

open scoped BigOperators Matrix

open OMA.S_mo_376635

namespace OMA.P_mo_376635

lemma sumEight (f : Fin 8 → Int) :
    intFinSum f = 0 + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := rfl

lemma sumFin {n : Nat} (f : Fin n → Int) : intFinSum f = ∑ i, f i := by
  induction n with
  | zero => simp [intFinSum]
  | succ n ih => rw [intFinSum, Fin.sum_univ_castSucc, ih]; rfl

lemma mulVecEq {n : Nat} (A : Matrix (Fin n) (Fin n) Int) (v : Fin n → Int) :
    matVec A v = A *ᵥ v := by
  funext i
  change intFinSum (fun j => A i j * v j) = (A *ᵥ v) i
  rw [Matrix.mulVec_apply_eq_sum]
  exact sumFin _

lemma matMulEq {n : Nat} (A B : Matrix (Fin n) (Fin n) Int) :
    matMul A B = A * B := by
  funext i j
  change intFinSum (fun k => A i k * B k j) = (A * B) i j
  rw [Matrix.mul_apply]
  exact sumFin _

lemma matIdEq (n : Nat) : matId n = (1 : Matrix (Fin n) (Fin n) Int) := by
  funext i j
  rw [matId, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · have hv : i.val ≠ j.val := fun he => h (Fin.ext he)
    simp [h, hv]

lemma invVec (A B : Matrix (Fin 8) (Fin 8) Int)
    (h : matMul A B = matId 8) (v : Fin 8 → Int) :
    matVec A (matVec B v) = v := by
  rw [matMulEq, matIdEq] at h
  rw [mulVecEq, mulVecEq, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

lemma evenQ (v : Fin 8 → Int) : ∃ k : Int, quadForm e8Mat v = 2 * k := by
  refine ⟨v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 +
    v 6 ^ 2 + v 7 ^ 2 - v 0 * v 1 - v 1 * v 2 - v 2 * v 3 - v 3 * v 4 -
    v 4 * v 5 - v 5 * v 6 - v 4 * v 7, ?_⟩
  norm_num [quadForm, matVec, sumEight, e8Mat, e8Adj, Fin.val_ofNat] <;>
    simp [Fin.reduceFinMk] <;> ring

lemma scaledQ (v : Fin 8 → Int) : 840 * quadForm e8Mat v = e8ScaledSOS v := by
  norm_num [quadForm, matVec, sumEight, e8Mat, e8Adj, e8ScaledSOS, Fin.val_ofNat] <;>
    simp [Fin.reduceFinMk] <;> ring

lemma squareBounds (q a b c d e f g h : Int)
    (hs : 840 * q =
      420 * (a * a) + 140 * (b * b) + 70 * (c * c) + 42 * (d * d) +
      28 * (e * e) + 20 * (f * f) + 15 * (g * g) + 105 * (h * h)) :
    0 ≤ q ∧ (q = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0) := by
  have ha := mul_self_nonneg a
  have hb := mul_self_nonneg b
  have hc := mul_self_nonneg c
  have hd := mul_self_nonneg d
  have he := mul_self_nonneg e
  have hf := mul_self_nonneg f
  have hg := mul_self_nonneg g
  have hh := mul_self_nonneg h
  constructor
  · linarith only [hs, ha, hb, hc, hd, he, hf, hg, hh]
  · intro hz
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply mul_self_eq_zero.mp <;>
      linarith only [hs, hz, ha, hb, hc, hd, he, hf, hg, hh]

lemma boundsQ (v : Fin 8 → Int) :
    0 ≤ quadForm e8Mat v ∧ (quadForm e8Mat v = 0 → v = fun _ => 0) := by
  have H := squareBounds (quadForm e8Mat v)
    (2 * v 0 - v 1) (3 * v 1 - 2 * v 2) (4 * v 2 - 3 * v 3)
    (5 * v 3 - 4 * v 4) (6 * v 4 - 5 * v 5 - 5 * v 7)
    (7 * v 5 - 6 * v 6 - 5 * v 7) (8 * v 6 - 5 * v 7) (v 7)
    (by simpa only [e8ScaledSOS, mul_assoc, Fin.reduceFinMk] using scaledQ v)
  refine ⟨H.1, fun hz => ?_⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := H.2 hz
  funext i
  fin_cases i
  · exact (show v 0 = 0 by omega)
  · exact (show v 1 = 0 by omega)
  · exact (show v 2 = 0 by omega)
  · exact (show v 3 = 0 by omega)
  · exact (show v 4 = 0 by omega)
  · exact (show v 5 = 0 by omega)
  · exact (show v 6 = 0 by omega)
  · exact h7

lemma trivialImage {A : Type} (AG : AbelianGroupData A) (a b c : A)
    (h : IsPoincareAbelianImage AG a b c) : a = AG.one ∧ b = AG.one ∧ c = AG.one := by
  letI : Add A := ⟨AG.mul⟩
  letI : Zero A := ⟨AG.one⟩
  letI : Neg A := ⟨AG.inv⟩
  letI : AddCommGroup A :=
    { AddGroup.ofLeftAxioms AG.mul_assoc AG.one_mul AG.mul_left_inv with add_comm := AG.mul_comm }
  obtain ⟨ha, hb, hc⟩ := h
  change 0 + a + a = a + b + c at ha
  change 0 + b + b + b = a + b + c at hb
  change 0 + c + c + c + c + c = a + b + c at hc
  change a = 0 ∧ b = 0 ∧ c = 0
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (norm := abel) -((7 : Int) • ha) - (5 : Int) • hb - (3 : Int) • hc
  · linear_combination (norm := abel) -((5 : Int) • ha) - (3 : Int) • hb - (2 : Int) • hc
  · linear_combination (norm := abel) -((3 : Int) • ha) - (2 : Int) • hb - hc

end OMA.P_mo_376635

open OMA.P_mo_376635

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_376635.main := by
  have hAB : matMul e8Mat e8Inv = matId 8 := by
    funext i j
    fin_cases i <;> fin_cases j <;> decide
  have hBA : matMul e8Inv e8Mat = matId 8 := by
    funext i j
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨⟨?_, hAB, hBA, ?_, ?_, ?_⟩, ⟨evenQ, scaledQ, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨trivialImage, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · funext i j
    fin_cases i <;> fin_cases j <;> decide
  · intro w
    exact ⟨matVec e8Inv w, invVec e8Mat e8Inv hAB w⟩
  · intro v w h
    calc v = matVec e8Inv (matVec e8Mat v) := (invVec e8Inv e8Mat hBA v).symm
      _ = matVec e8Inv (matVec e8Mat w) := congrArg (matVec e8Inv) h
      _ = w := invVec e8Inv e8Mat hBA w
  · funext i j
    fin_cases i <;> fin_cases j <;> decide
  · exact fun v => (boundsQ v).1
  · intro v
    refine ⟨(boundsQ v).2, ?_⟩
    rintro rfl
    decide
  · intro v hv
    have hn := (boundsQ v).1
    have hz : quadForm e8Mat v ≠ 0 := fun he => hv ((boundsQ v).2 he)
    obtain ⟨k, hk⟩ := evenQ v
    omega
  · rintro ⟨P, hP⟩
    have h := congrFun (congrFun hP 0) 0
    have he : quadForm e8Mat (fun i => P i 0) = 1 := by
      change intFinSum (fun j => intFinSum (fun k => P k 0 * e8Mat k j) * P j 0) = 1 at h
      rw [← h]
      simp only [quadForm, matVec, sumEight]
      ring
    obtain ⟨k, hk⟩ := evenQ (fun i => P i 0)
    omega
  · decide
  · funext i
    fin_cases i <;> decide
  · funext i
    fin_cases i <;> decide
  · funext i
    fin_cases i <;> decide
  · funext i
    fin_cases i <;> decide
  · intro h
    exact (by decide : a5GenA 0 ≠ id 0) (congrFun h 0)
  · intro h
    exact (by decide : a5GenB 0 ≠ id 0) (congrFun h 0)
  · intro h
    exact (by decide : a5GenC 0 ≠ id 0) (congrFun h 0)
