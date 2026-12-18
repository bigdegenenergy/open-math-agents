import OMAStatements.S_mo_362613
import Mathlib.Tactic

open OMA.S_mo_362613

namespace OMA.P_mo_362613

lemma entries {M N : Mat2} (ha : M.a = N.a) (hb : M.b = N.b)
    (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M
  cases N
  simp_all

lemma assoc (A B C : Mat2) : (A.mul B).mul C = A.mul (B.mul C) := by
  apply entries <;> simp only [Mat2.mul] <;> ring

lemma leftId (A : Mat2) : Mat2.id.mul A = A := by
  apply entries <;> simp [Mat2.mul, Mat2.id]

lemma rightId (A : Mat2) : A.mul Mat2.id = A := by
  apply entries <;> simp [Mat2.mul, Mat2.id]

lemma rightZero (A : Mat2) : A.mul Mat2.zero = Mat2.zero := by
  apply entries <;> simp [Mat2.mul, Mat2.zero]

lemma leftZero (A : Mat2) : Mat2.zero.mul A = Mat2.zero := by
  apply entries <;> simp [Mat2.mul, Mat2.zero]

lemma diagonalizes (M P : Mat2) (x y : Int) (hn : P.det ≠ 0)
    (he : M.mul P = P.mul (Mat2.diag (x : Rat) (y : Rat))) : IsHodgeTate M := by
  let Q : Mat2 := ⟨P.d / P.det, -P.b / P.det, -P.c / P.det, P.a / P.det⟩
  have hpq : P.mul Q = Mat2.id := by
    apply entries <;> simp only [Q, Mat2.mul, Mat2.id]
    all_goals field_simp [hn] <;> unfold Mat2.det <;> ring
  have hqp : Q.mul P = Mat2.id := by
    apply entries <;> simp only [Q, Mat2.mul, Mat2.id]
    all_goals field_simp [hn] <;> unfold Mat2.det <;> ring
  refine ⟨P, Q, x, y, hpq, hqp, ?_⟩
  rw [assoc, he, ← assoc, hqp, leftId]

lemma distinctWeights (k : Nat) (M : Mat2) (hk : 1 < k)
    (h : HasHodgeTateSenWeights M k) : IsHodgeTate M := by
  obtain ⟨ht, hd⟩ := h
  simp only [Mat2.trace, Mat2.det] at ht hd
  have hkq : (1 : Rat) < (k : Rat) := by exact_mod_cast hk
  have hs : M.a + M.d ≠ 0 := by linarith
  by_cases ha : M.a = 0
  · have hdn : M.d ≠ 0 := by simpa [ha] using hs
    apply diagonalizes M ⟨M.d, M.b, -M.c, M.d⟩ 0 ((k : Int) - 1)
    · simp only [Mat2.det]
      have he : M.d * M.d - M.b * -M.c = M.d * (M.a + M.d) := by
        linear_combination -hd
      rw [he]
      exact mul_ne_zero hdn hs
    · apply entries <;> simp [Mat2.mul, Mat2.diag, ← ht]
      all_goals first | linear_combination hd | linear_combination -hd | ring
  · apply diagonalizes M ⟨-M.b, M.a, M.a, M.c⟩ 0 ((k : Int) - 1)
    · simp only [Mat2.det]
      have he : -M.b * M.c - M.a * M.a = -(M.a * (M.a + M.d)) := by
        linear_combination hd
      rw [he]
      exact neg_ne_zero.mpr (mul_ne_zero ha hs)
    · apply entries <;> simp [Mat2.mul, Mat2.diag, ← ht]
      all_goals first | linear_combination hd | linear_combination -hd | ring

lemma squareZero (M : Mat2) (h : HasHodgeTateSenWeights M 1) :
    M.mul M = Mat2.zero := by
  have ht : M.a + M.d = 0 := by simpa [Mat2.trace] using h.1
  have hd : M.a * M.d - M.b * M.c = 0 := h.2
  have he : M.d = -M.a := by linarith
  rw [he] at hd
  apply entries <;> simp only [Mat2.mul, Mat2.zero, he]
  all_goals first | linear_combination -hd | ring

lemma zeroIff (M : Mat2) (hm : M.mul M = Mat2.zero) :
    IsHodgeTate M ↔ M = Mat2.zero := by
  constructor
  · rintro ⟨P, Q, x, y, hpq, hqp, he⟩
    have hd : (Mat2.diag (x : Rat) (y : Rat)).mul
        (Mat2.diag (x : Rat) (y : Rat)) = Mat2.zero := by
      rw [← he, assoc (Q.mul M) P, ← assoc P (Q.mul M), ← assoc P Q,
        hpq, leftId, ← assoc (Q.mul M) M, assoc Q M M, hm, rightZero, leftZero]
    have hx : (x : Rat) = 0 := by
      simpa [Mat2.mul, Mat2.diag, Mat2.zero, mul_eq_zero] using congrArg Mat2.a hd
    have hy : (y : Rat) = 0 := by
      simpa [Mat2.mul, Mat2.diag, Mat2.zero, mul_eq_zero] using congrArg Mat2.d hd
    rw [hx, hy] at he
    have hz : Mat2.diag 0 0 = Mat2.zero := rfl
    rw [hz] at he
    calc
      M = (Mat2.id.mul M).mul Mat2.id := by rw [leftId, rightId]
      _ = P.mul (((Q.mul M).mul P).mul Q) := by rw [← hpq]; simp only [assoc]
      _ = Mat2.zero := by rw [he, leftZero, rightZero]
  · rintro rfl
    exact ⟨Mat2.id, Mat2.id, 0, 0, leftId _, leftId _, by
      rw [leftId, leftZero]
      rfl⟩

lemma unipotentPow (M : Mat2) (hm : M.mul M = Mat2.zero) (n : Nat) :
    (Mat2.id.add M).pow n =
      ⟨1 + (n : Rat) * M.a, (n : Rat) * M.b, (n : Rat) * M.c, 1 + (n : Rat) * M.d⟩ := by
  induction n with
  | zero =>
    apply entries <;> simp [Mat2.pow, Mat2.id]
  | succ n ih =>
    rw [Mat2.pow, ih]
    have ha := congrArg Mat2.a hm
    have hb := congrArg Mat2.b hm
    have hc := congrArg Mat2.c hm
    have hd := congrArg Mat2.d hm
    simp only [Mat2.mul, Mat2.zero] at ha hb hc hd
    apply entries <;> simp [Mat2.mul, Mat2.add, Mat2.id, Nat.cast_succ]
    · linear_combination (n : Rat) * ha
    · linear_combination (n : Rat) * hb
    · linear_combination (n : Rat) * hc
    · linear_combination (n : Rat) * hd

end OMA.P_mo_362613

open OMA.P_mo_362613

theorem OMA.solution : type_of% @OMA.S_mo_362613.main := by
  refine ⟨distinctWeights, ?_, fun M h => zeroIff M (squareZero M h), ?_⟩
  · intro M h
    rintro ⟨n, hn, hp⟩
    rw [unipotentPow M (squareZero M h)] at hp
    have hnq : (n : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    apply (zeroIff M (squareZero M h)).2
    apply entries <;> simp only [Mat2.zero]
    · have ha : 1 + (n : Rat) * M.a = 1 := congrArg Mat2.a hp
      exact (mul_eq_zero.mp (by linear_combination ha)).resolve_left hnq
    · exact (mul_eq_zero.mp (congrArg Mat2.b hp)).resolve_left hnq
    · exact (mul_eq_zero.mp (congrArg Mat2.c hp)).resolve_left hnq
    · have hd : 1 + (n : Rat) * M.d = 1 := congrArg Mat2.d hp
      exact (mul_eq_zero.mp (by linear_combination hd)).resolve_left hnq
  · intro h
    let M : Mat2 := ⟨0, 1, 0, 0⟩
    have hw : HasHodgeTateSenWeights M 1 := by norm_num [HasHodgeTateSenWeights, M, Mat2.trace, Mat2.det]
    have ht : IsTriangulineWeight1 M := by unfold IsTriangulineWeight1; decide
    have hz := (zeroIff M (squareZero M hw)).1 (h M hw ht)
    exact (by decide : (1 : Rat) ≠ 0) (congrArg Mat2.b hz)
