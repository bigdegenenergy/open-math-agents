import OMAStatements.S_mo_390387
import Mathlib

open OMA.S_mo_390387

namespace OMA.P_mo_390387

lemma shift_val {n : Nat} (i : Fin (n + 1)) :
    (cycShift i).val = if i.val = n then 0 else i.val + 1 := by
  show (i.val + 1) % (n + 1) = _
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma coface_val {n : Nat} (j : Fin (n + 2)) (i : Fin (n + 1)) :
    (coface j i).val = if i.val < j.val then i.val else i.val + 1 := by
  unfold coface; split_ifs <;> rfl

lemma codeg_val {n : Nat} (j : Fin (n + 1)) (i : Fin (n + 2)) :
    (codeg j i).val = if i.val ≤ j.val then i.val else i.val - 1 := by
  unfold codeg; split_ifs <;> rfl

lemma refl_val {n : Nat} (i : Fin (n + 1)) : (reflOp i).val = n - i.val := rfl

end OMA.P_mo_390387

open OMA.P_mo_390387 in
theorem OMA.solution : type_of% @OMA.S_mo_390387.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n a b i
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply Fin.ext
      show (i.val + (a + 1)) % (n + 1) = ((i.val + a) % (n + 1) + 1) % (n + 1)
      rw [Nat.mod_add_mod, Nat.add_assoc]
    · apply Fin.ext
      show ((i.val + b) % (n + 1) + a) % (n + 1) = (i.val + (a + b)) % (n + 1)
      rw [Nat.mod_add_mod]
      congr 1
      omega
    · apply Fin.ext
      show (i.val + (n + 1)) % (n + 1) = i.val
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · intro j
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      simp only [shift_val, coface_val]
      split_ifs <;> omega
    · apply Fin.ext
      have hi := i.isLt
      simp only [shift_val, coface_val]
      split_ifs <;> omega
  · intro n i
    have hi := i.isLt
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Fin.ext
      simp only [refl_val]
      omega
    · apply Fin.ext
      simp only [refl_val, shift_val]
      split_ifs <;> omega
    · intro j
      have hj := j.isLt
      apply Fin.ext
      rw [refl_val, coface_val, coface_val]
      split_ifs <;> simp only [refl_val] at * <;> omega
    · intro j k
      have hj := j.isLt
      have hk := k.isLt
      apply Fin.ext
      rw [refl_val, codeg_val, codeg_val]
      split_ifs <;> simp only [refl_val] at * <;> omega
  · intro S G mulS eS mulG eG actS actG hSa hSe hGa hGe h5 h6 h7 h8 hE1 hE2
    refine ⟨?_, ?_⟩
    · rintro ⟨s1, g1⟩ ⟨s2, g2⟩ ⟨s3, g3⟩
      simp only [zsMul]
      congr 1
      · rw [h7, h5, hSa]
      · rw [h8, h6, hGa]
    · rintro ⟨s, g⟩
      simp only [zsMul]
      refine ⟨?_, ?_⟩
      · rw [(hE1 s).1, (hE1 s).2, (hSe s).1, (hGe g).1]
      · rw [(hE2 g).1, (hE2 g).2, (hSe s).2, (hGe g).2]
  · intro n
    have hc : orderCyclic n ∣ orderSym n := by
      cases n with
      | zero => exact dvd_refl 1
      | succ m => exact ⟨orderSym m, rfl⟩
    refine ⟨rfl, hc, ⟨2 ^ (n + 1), Nat.mul_comm _ _⟩, ?_⟩
    show 2 * (n + 1) ∣ 2 ^ (n + 1) * orderSym n
    exact Nat.mul_dvd_mul (dvd_pow_self 2 (by omega)) hc
