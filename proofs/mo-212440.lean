import OMAStatements.S_mo_212440
import Mathlib.Algebra.Group.Subgroup.Pointwise

open OMA.S_mo_212440

theorem OMA.solution : type_of% @OMA.S_mo_212440.main := by
  intro H _ H_gr _
  have hmul (i j : ℕ) (x y : H)
      (hx : x ∈ shiftedDiag H_gr i) (hy : y ∈ shiftedDiag H_gr j) :
      x * y ∈ shiftedDiag H_gr (i + j) := by
    refine AddSubgroup.iSup_induction (fun q => H_gr (q, q + i))
      (C := fun a => a * y ∈ shiftedDiag H_gr (i + j)) hx ?_ ?_ ?_
    · intro p a ha
      refine AddSubgroup.iSup_induction (fun q => H_gr (q, q + j))
        (C := fun b => a * b ∈ shiftedDiag H_gr (i + j)) hy ?_ ?_ ?_
      · intro q b hb
        change a * b ∈ ⨆ r : ℕ, H_gr (r, r + (i + j))
        apply (le_iSup (fun r : ℕ => H_gr (r, r + (i + j))) (p + q))
        have hab := SetLike.mul_mem_graded ha hb
        change a * b ∈ H_gr (p + q, (p + i) + (q + j)) at hab
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hab
      · rw [mul_zero]
        exact (shiftedDiag H_gr (i + j)).zero_mem
      · intro b c hb hc
        rw [mul_add]
        exact (shiftedDiag H_gr (i + j)).add_mem hb hc
    · rw [zero_mul]
      exact (shiftedDiag H_gr (i + j)).zero_mem
    · intro a b ha hb
      rw [add_mul]
      exact (shiftedDiag H_gr (i + j)).add_mem ha hb
  have hone : (1 : H) ∈ shiftedDiag H_gr 0 := by
    change (1 : H) ∈ ⨆ r : ℕ, H_gr (r, r + 0)
    exact (le_iSup (fun r : ℕ => H_gr (r, r + 0)) 0)
      (SetLike.one_mem_graded H_gr)
  refine ⟨hmul, ?_, ?_⟩
  · let S : Subring H :=
      { shiftedDiag H_gr 0 with
        one_mem' := hone
        mul_mem' := fun ha hb => hmul 0 0 _ _ ha hb }
    exact ⟨S, rfl⟩
  · intro j a x ha hx
    exact ⟨by simpa only [Nat.zero_add] using hmul 0 j a x ha hx,
      by simpa only [Nat.add_zero] using hmul j 0 x a hx ha⟩
