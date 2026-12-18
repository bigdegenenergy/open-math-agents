import OMAStatements.S_mo_210945
import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_210945

namespace OMA.P_mo_210945

private theorem prod_ne_zero (xs : List Int) (h : ∀ x ∈ xs, x ≠ 0) :
    listProd xs ≠ 0 := by
  induction xs with
  | nil => simp [listProd]
  | cons x xs ih =>
    rw [listProd]
    exact mul_ne_zero (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem prod_zero (xs : List Int) (h : 0 ∈ xs) : listProd xs = 0 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rcases h with h | h
    · simp [listProd, ← h]
    · simp [listProd, ih h]

private theorem real_good (xs ys : List Int)
    (hx : ∀ x ∈ xs, x = 0) (hy : ∀ y ∈ ys, y = 1) :
    ∀ z ∈ realTensorSummands xs ys, z ≠ 0 := by
  induction xs with
  | nil => simp [realTensorSummands]
  | cons x xs ih =>
    intro z hz
    simp only [realTensorSummands, List.mem_append, List.mem_map] at hz
    rcases hz with ⟨y, hy', rfl⟩ | hz
    · norm_num [hx x (by simp), hy y hy']
    · exact ih (fun a ha => hx a (by simp [ha])) z hz

private theorem complex_good (xs ys : List Int)
    (hx : ∀ x ∈ xs, x = 0) (hy : ∀ y ∈ ys, y = 1) :
    ∀ z ∈ complexTensorSummands xs ys, z ≠ 0 := by
  induction xs with
  | nil => simp [complexTensorSummands]
  | cons x xs ih =>
    intro z hz
    simp only [complexTensorSummands, List.mem_append, List.mem_map] at hz
    rcases hz with ⟨y, hy', rfl⟩ | hz
    · norm_num [hx x (by simp), hy y hy']
    · exact ih (fun a ha => hx a (by simp [ha])) z hz

private theorem sym_good (xs : List Int) (h : ∀ x ∈ xs, x = 1 ∨ x = -4) :
    ∀ z ∈ complexSym2Summands xs, z ≠ 0 := by
  induction xs with
  | nil => simp [complexSym2Summands]
  | cons x xs ih =>
    intro z hz
    simp only [complexSym2Summands, List.mem_cons, List.mem_append, List.mem_map] at hz
    rcases hz with (rfl | ⟨y, hy, rfl⟩) | hz
    · rcases h x (by simp) with hx | hx <;> norm_num [hx]
    · rcases h x (by simp) with hx | hx <;>
        rcases h y (by simp [hy]) with hy' | hy' <;> norm_num [hx, hy']
    · exact ih (fun a ha => h a (by simp [ha])) z hz

end OMA.P_mo_210945

open OMA.P_mo_210945

theorem OMA.solution : type_of% @OMA.S_mo_210945.main := by
  refine ⟨?_, ⟨fun x y => y*y-x*x, ?_⟩, ⟨(· + ·), ?_⟩, ⟨(2 * ·), ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intros
    simp [w1Tensor, w1Sym2]
  · intros
    simp [eulerRealTensor, realTensorSummands, eulerClass, listProd]
  · intros
    simp [eulerComplexTensor, complexTensorSummands, eulerClass, listProd]
  · intros
    simp [eulerComplexSym2, complexSym2Summands, eulerClass, listProd]
  · intro xs h
    cases xs with
    | nil => exact (h rfl).elim
    | cons => simp [eulerRealSym2, realSym2Summands, listProd]
  · intro x y
    simp [eulerComplexSym2, complexSym2Summands, eulerClass, listProd, c1]
    ring
  · intro m n hm hn ⟨f, hf⟩
    let xs := List.replicate (m - 2) (0 : Int)
    let ys := List.replicate (n - 1) (1 : Int)
    have hl : (1 :: ys).length = n := by simp [ys]; omega
    have bad := hf (0 :: 1 :: xs) (1 :: ys) (by simp [xs]; omega) hl
    have good := hf (0 :: 0 :: xs) (1 :: ys) (by simp [xs]; omega) hl
    have hz : eulerRealTensor (0 :: 1 :: xs) (1 :: ys) = 0 := by
      apply prod_zero
      simp [realTensorSummands]
    have hnz : eulerRealTensor (0 :: 0 :: xs) (1 :: ys) ≠ 0 := by
      apply prod_ne_zero
      apply real_good <;> simp [xs, ys, List.mem_replicate] <;> aesop
    have he : eulerClass (0 :: 1 :: xs) = eulerClass (0 :: 0 :: xs) := by
      simp [eulerClass, listProd]
    exact hnz (good.trans ((congrArg (fun a => f a (eulerClass (1 :: ys))) he).symm.trans
      (bad.symm.trans hz)))
  · intro m n hm hn ⟨f, hf⟩
    let xs := List.replicate (m - 2) (0 : Int)
    let ys := List.replicate (n - 1) (1 : Int)
    have hl : (1 :: ys).length = n := by simp [ys]; omega
    have bad := hf (0 :: -1 :: xs) (1 :: ys) (by simp [xs]; omega) hl
    have good := hf (0 :: 0 :: xs) (1 :: ys) (by simp [xs]; omega) hl
    have hz : eulerComplexTensor (0 :: -1 :: xs) (1 :: ys) = 0 := by
      apply prod_zero
      simp [complexTensorSummands]
    have hnz : eulerComplexTensor (0 :: 0 :: xs) (1 :: ys) ≠ 0 := by
      apply prod_ne_zero
      apply complex_good <;> simp [xs, ys, List.mem_replicate] <;> aesop
    have he : eulerClass (0 :: -1 :: xs) = eulerClass (0 :: 0 :: xs) := by
      simp [eulerClass, listProd]
    exact hnz (good.trans ((congrArg (fun a => f a (eulerClass (1 :: ys))) he).symm.trans
      (bad.symm.trans hz)))
  · intro m hm ⟨f, hf⟩
    let xs := List.replicate (m - 2) (1 : Int)
    have bad := hf (2 :: -2 :: xs) (by simp [xs]; omega)
    have good := hf (1 :: -4 :: xs) (by simp [xs]; omega)
    have hz : eulerComplexSym2 (2 :: -2 :: xs) = 0 := by
      apply prod_zero
      simp [complexSym2Summands]
    have hnz : eulerComplexSym2 (1 :: -4 :: xs) ≠ 0 := by
      apply prod_ne_zero
      apply sym_good
      simp [xs, List.mem_replicate]
    have he : eulerClass (2 :: -2 :: xs) = eulerClass (1 :: -4 :: xs) := by
      simp [eulerClass, listProd]
      ring
    exact hnz (good.trans ((congrArg f he).symm.trans (bad.symm.trans hz)))
