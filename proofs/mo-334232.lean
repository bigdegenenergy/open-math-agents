import OMAStatements.S_mo_334232
import Mathlib

open OMA.S_mo_334232

namespace OMA.P_mo_334232

lemma finSum_eq (n : Nat) (f : Fin n → Int) : finSum n f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => simp [finSum, Fin.sum_univ_castSucc, ih]

lemma spineMul_eq (r : Nat) (A B : (Fin r × Fin r × Fin r) → (Fin r × Fin r × Fin r) → Int)
    (x z : Fin r × Fin r × Fin r) : spineMul r A B x z = ∑ y, A x y * B y z := by
  simp [spineMul, finSum_eq, Fintype.sum_prod_type]

lemma spineTrace_eq (r : Nat) (M : (Fin r × Fin r × Fin r) → (Fin r × Fin r × Fin r) → Int) :
    spineTrace r M = ∑ x, M x x := by
  simp [spineTrace, finSum_eq, Fintype.sum_prod_type]

lemma mul_spineId (r : Nat) (N : Fin r → Fin r → Fin r → Nat)
    (A : (Fin r × Fin r × Fin r) → (Fin r × Fin r × Fin r) → Int) (x : Fin r × Fin r × Fin r) :
    ∑ y, A x y * spineId r N y x = if N x.1 x.2.1 x.2.2 = 1 then A x x else 0 := by
  rw [Finset.sum_eq_single x]
  · by_cases h : N x.1 x.2.1 x.2.2 = 1 <;> simp [spineId, h]
  · intro b _ hb; simp [spineId, hb]
  · simp

lemma tr2 (r : Nat) (dual : Fin r → Fin r) (N : Fin r → Fin r → Fin r → Nat) :
    spineTrace r (spineMul r (hypInv2 r dual N) (spineId r N)) =
      ∑ x : Fin r × Fin r × Fin r,
        if N x.1 x.2.1 x.2.2 = 1 ∧ (dual x.1, dual x.2.1, dual x.2.2) = x then 1 else 0 := by
  rw [spineTrace_eq]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [spineMul_eq, mul_spineId]
  by_cases h : N x.1 x.2.1 x.2.2 = 1 <;> simp [hypInv2, h]

lemma trId2 (r : Nat) (N : Fin r → Fin r → Fin r → Nat) :
    spineTrace r (spineId r N) =
      ∑ x : Fin r × Fin r × Fin r, if N x.1 x.2.1 x.2.2 = 1 then 1 else 0 := by
  rw [spineTrace_eq]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp [spineId]

lemma tr1 (r : Nat) (dual : Fin r → Fin r) :
    wrtTrace r (matMul r (hypInv1 r dual) (matId r)) =
      ∑ a : Fin r, if dual a = a then 1 else 0 := by
  simp only [wrtTrace, matMul, finSum_eq]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_eq_single (dual a)]
  · simp [hypInv1, matId]
  · intro b _ hb; simp [hypInv1, matId, Ne.symm hb]
  · simp

lemma trId1 (r : Nat) : wrtTrace r (matId r) = ∑ _a : Fin r, (1 : Int) := by
  simp [wrtTrace, finSum_eq, matId]

end OMA.P_mo_334232

open OMA.P_mo_334232 in
theorem OMA.solution : type_of% @OMA.S_mo_334232.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro r dual N hF ⟨a, ha⟩
    obtain ⟨hinv, ⟨e, he, hN⟩, _⟩ := hF
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [tr1]
      have := Finset.single_le_sum (f := fun a : Fin r => if dual a = a then (1:Int) else 0)
        (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ e)
      simpa [he] using this
    · rw [tr1, trId1]
      apply Finset.sum_lt_sum
      · intro i _; split_ifs <;> norm_num
      · exact ⟨a, Finset.mem_univ _, by simp [ha]⟩
    · rw [tr2]
      have := Finset.single_le_sum
        (f := fun x : Fin r × Fin r × Fin r =>
          if N x.1 x.2.1 x.2.2 = 1 ∧ (dual x.1, dual x.2.1, dual x.2.2) = x then (1:Int) else 0)
        (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ (e, e, e))
      have h1 : N e e e = 1 := by rw [hN]; simp [he]
      simpa [he, h1] using this
    · rw [tr2, trId2]
      apply Finset.sum_lt_sum
      · intro i _; split_ifs <;> simp_all
      · refine ⟨(a, dual a, e), Finset.mem_univ _, ?_⟩
        have h1 : N a (dual a) e = 1 := by rw [hN]; simp
        simp [h1, ha]
  · intro r dual N _ hd
    refine ⟨?_, ?_⟩
    · intro U
      simp only [wrtTrace, matMul, finSum_eq]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_eq_single a]
      · simp [hypInv1, hd]
      · intro b _ hb; simp [hypInv1, hd, Ne.symm hb]
      · simp
    · intro U hU
      have : hypInv2 r dual N = spineId r N := by
        funext x y; simp [hypInv2, spineId, hd]
      rw [this, hU]
  · refine ⟨fun a => -a, fun a b c => if a + b + c = 0 then 1 else 0, ?_, ?_⟩
    · refine ⟨fun a => by simp, ⟨0, by simp, ?_⟩, ?_⟩
      · intro a b; simp [add_eq_zero_iff_neg_eq]
      · intro a b c
        have : -a + -b + -c = -(a + b + c) := by abel
        show (if -a + -b + -c = 0 then (1:Nat) else 0) = _
        simp only [this, neg_eq_zero]
    · decide +kernel
