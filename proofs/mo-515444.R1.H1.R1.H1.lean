import OMAReductions.R_mo_515444_R1_H1_R1

/-!
Complementary Bell numbers modulo 3.  For `f : ℕ → ZMod 3` put
`phi n f = ∑_{j ≤ n} f j * S(n, j)`.  The Stirling recursion gives
`phi (n+1) f = phi n (fun j => j * f j + f (j+1))`.  When `f` factors through `ZMod 6`
this is a step `Tm` on the finite set `ZMod 6 → ZMod 3`, so `B̃_n mod 3 = (Tm^[n] F0) 0`
with `F0 x = (-1)^x`.  The orbit of `F0` under `Tm` has period 26 (checked step by step),
and the value at `0` is nonzero for every residue `m % 26` coming from the nine classes.
-/

open Finset

namespace OMA.Mo515444Leaf

def phi (n : ℕ) (f : ℕ → ZMod 3) : ZMod 3 :=
  ∑ j ∈ range (n + 1), f j * (Nat.stirlingSecond n j : ZMod 3)

theorem shift_sum (n : ℕ) (g : ℕ → ZMod 3) (h0 : g 0 = 0) (hn : g (n + 1) = 0) :
    ∑ j ∈ range (n + 1), g (j + 1) = ∑ j ∈ range (n + 1), g j := by
  have e1 := sum_range_succ' g (n + 1)
  have e2 := sum_range_succ g (n + 1)
  rw [h0, add_zero] at e1
  rw [hn, add_zero] at e2
  rw [← e1, e2]

theorem phi_succ (n : ℕ) (f : ℕ → ZMod 3) :
    phi (n + 1) f = phi n (fun j => (j : ZMod 3) * f j + f (j + 1)) := by
  unfold phi
  have hz : Nat.stirlingSecond (n + 1) 0 = 0 := rfl
  rw [sum_range_succ', hz, Nat.cast_zero, mul_zero, add_zero]
  have hs := shift_sum n (fun i => (i : ZMod 3) * f i * (Nat.stirlingSecond n i : ZMod 3))
    (by simp) (by simp [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)])
  calc ∑ j ∈ range (n + 1), f (j + 1) * (Nat.stirlingSecond (n + 1) (j + 1) : ZMod 3)
      = ∑ j ∈ range (n + 1), (((j + 1 : ℕ) : ZMod 3) * f (j + 1) *
            (Nat.stirlingSecond n (j + 1) : ZMod 3))
        + ∑ j ∈ range (n + 1), f (j + 1) * (Nat.stirlingSecond n j : ZMod 3) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl (fun j _ => ?_)
        rw [Nat.stirlingSecond_succ_succ]
        push_cast
        ring
    _ = ∑ j ∈ range (n + 1), (j : ZMod 3) * f j * (Nat.stirlingSecond n j : ZMod 3)
        + ∑ j ∈ range (n + 1), f (j + 1) * (Nat.stirlingSecond n j : ZMod 3) :=
        congrArg (· + ∑ j ∈ range (n + 1), f (j + 1) * (Nat.stirlingSecond n j : ZMod 3)) hs
    _ = ∑ j ∈ range (n + 1), ((j : ZMod 3) * f j + f (j + 1)) *
          (Nat.stirlingSecond n j : ZMod 3) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl (fun j _ => ?_)
        ring

def liftF (F : ZMod 6 → ZMod 3) (j : ℕ) : ZMod 3 := F (j : ZMod 6)

def Tm (F : ZMod 6 → ZMod 3) (x : ZMod 6) : ZMod 3 := ((x.val : ℕ) : ZMod 3) * F x + F (x + 1)

theorem cast_mod6 (j : ℕ) : (((j % 6 : ℕ)) : ZMod 3) = (j : ZMod 3) := by
  rw [ZMod.natCast_eq_natCast_iff']
  omega

theorem liftF_Tm (F : ZMod 6 → ZMod 3) :
    (fun j : ℕ => (j : ZMod 3) * liftF F j + liftF F (j + 1)) = liftF (Tm F) := by
  funext j
  simp only [liftF, Tm, Nat.cast_succ, ZMod.val_natCast]
  rw [cast_mod6]

theorem phi_liftF : ∀ (n : ℕ) (F : ZMod 6 → ZMod 3), phi n (liftF F) = (Tm^[n] F) 0
  | 0, F => by simp [phi, liftF]
  | n + 1, F => by
    rw [phi_succ, liftF_Tm, phi_liftF n, Function.iterate_succ_apply]

def tab (a0 a1 a2 a3 a4 a5 : ZMod 3) (x : ZMod 6) : ZMod 3 :=
  match x.val with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | _ => a5

def F0 : ZMod 6 → ZMod 3 := tab 1 2 1 2 1 2

theorem F0_succ : ∀ x : ZMod 6, F0 (x + 1) = -F0 x := by decide

theorem liftF0 (j : ℕ) : liftF F0 j = (-1 : ZMod 3) ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    unfold liftF at ih ⊢
    rw [Nat.cast_succ, F0_succ, ih, pow_succ]
    ring

theorem step0 : Tm (tab 1 2 1 2 1 2) = tab 2 0 1 1 0 2 := by
  funext x
  revert x
  decide

theorem step1 : Tm (tab 2 0 1 1 0 2) = tab 0 1 0 0 2 0 := by
  funext x
  revert x
  decide

theorem step2 : Tm (tab 0 1 0 0 2 0) = tab 1 1 0 2 2 0 := by
  funext x
  revert x
  decide

theorem step3 : Tm (tab 1 1 0 2 2 0) = tab 1 1 2 2 2 1 := by
  funext x
  revert x
  decide

theorem step4 : Tm (tab 1 1 2 2 2 1) = tab 1 0 0 2 0 0 := by
  funext x
  revert x
  decide

theorem step5 : Tm (tab 1 0 0 2 0 0) = tab 0 0 2 0 0 1 := by
  funext x
  revert x
  decide

theorem step6 : Tm (tab 0 0 2 0 0 1) = tab 0 2 1 0 1 2 := by
  funext x
  revert x
  decide

theorem step7 : Tm (tab 0 2 1 0 1 2) = tab 2 0 2 1 0 1 := by
  funext x
  revert x
  decide

theorem step8 : Tm (tab 2 0 2 1 0 1) = tab 0 2 2 0 1 1 := by
  funext x
  revert x
  decide

theorem step9 : Tm (tab 0 2 2 0 1 1) = tab 2 1 1 1 2 2 := by
  funext x
  revert x
  decide

theorem step10 : Tm (tab 2 1 1 1 2 2) = tab 1 2 0 2 1 0 := by
  funext x
  revert x
  decide

theorem step11 : Tm (tab 1 2 0 2 1 0) = tab 2 2 2 1 1 1 := by
  funext x
  revert x
  decide

theorem step12 : Tm (tab 2 2 2 1 1 1) = tab 2 1 2 1 2 1 := by
  funext x
  revert x
  decide

theorem step13 : Tm (tab 2 1 2 1 2 1) = tab 1 0 2 2 0 1 := by
  funext x
  revert x
  decide

theorem step14 : Tm (tab 1 0 2 2 0 1) = tab 0 2 0 0 1 0 := by
  funext x
  revert x
  decide

theorem step15 : Tm (tab 0 2 0 0 1 0) = tab 2 2 0 1 1 0 := by
  funext x
  revert x
  decide

theorem step16 : Tm (tab 2 2 0 1 1 0) = tab 2 2 1 1 1 2 := by
  funext x
  revert x
  decide

theorem step17 : Tm (tab 2 2 1 1 1 2) = tab 2 0 0 1 0 0 := by
  funext x
  revert x
  decide

theorem step18 : Tm (tab 2 0 0 1 0 0) = tab 0 0 1 0 0 2 := by
  funext x
  revert x
  decide

theorem step19 : Tm (tab 0 0 1 0 0 2) = tab 0 1 2 0 2 1 := by
  funext x
  revert x
  decide

theorem step20 : Tm (tab 0 1 2 0 2 1) = tab 1 0 1 2 0 2 := by
  funext x
  revert x
  decide

theorem step21 : Tm (tab 1 0 1 2 0 2) = tab 0 1 1 0 2 2 := by
  funext x
  revert x
  decide

theorem step22 : Tm (tab 0 1 1 0 2 2) = tab 1 2 2 2 1 1 := by
  funext x
  revert x
  decide

theorem step23 : Tm (tab 1 2 2 2 1 1) = tab 2 1 0 1 2 0 := by
  funext x
  revert x
  decide

theorem step24 : Tm (tab 2 1 0 1 2 0) = tab 1 1 1 2 2 2 := by
  funext x
  revert x
  decide

theorem step25 : Tm (tab 1 1 1 2 2 2) = tab 1 2 1 2 1 2 := by
  funext x
  revert x
  decide

theorem iter0 : Tm^[0] F0 = tab 1 2 1 2 1 2 := rfl

theorem iter1 : Tm^[1] F0 = tab 2 0 1 1 0 2 := by
  rw [Function.iterate_succ_apply', iter0, step0]

theorem iter2 : Tm^[2] F0 = tab 0 1 0 0 2 0 := by
  rw [Function.iterate_succ_apply', iter1, step1]

theorem iter3 : Tm^[3] F0 = tab 1 1 0 2 2 0 := by
  rw [Function.iterate_succ_apply', iter2, step2]

theorem iter4 : Tm^[4] F0 = tab 1 1 2 2 2 1 := by
  rw [Function.iterate_succ_apply', iter3, step3]

theorem iter5 : Tm^[5] F0 = tab 1 0 0 2 0 0 := by
  rw [Function.iterate_succ_apply', iter4, step4]

theorem iter6 : Tm^[6] F0 = tab 0 0 2 0 0 1 := by
  rw [Function.iterate_succ_apply', iter5, step5]

theorem iter7 : Tm^[7] F0 = tab 0 2 1 0 1 2 := by
  rw [Function.iterate_succ_apply', iter6, step6]

theorem iter8 : Tm^[8] F0 = tab 2 0 2 1 0 1 := by
  rw [Function.iterate_succ_apply', iter7, step7]

theorem iter9 : Tm^[9] F0 = tab 0 2 2 0 1 1 := by
  rw [Function.iterate_succ_apply', iter8, step8]

theorem iter10 : Tm^[10] F0 = tab 2 1 1 1 2 2 := by
  rw [Function.iterate_succ_apply', iter9, step9]

theorem iter11 : Tm^[11] F0 = tab 1 2 0 2 1 0 := by
  rw [Function.iterate_succ_apply', iter10, step10]

theorem iter12 : Tm^[12] F0 = tab 2 2 2 1 1 1 := by
  rw [Function.iterate_succ_apply', iter11, step11]

theorem iter13 : Tm^[13] F0 = tab 2 1 2 1 2 1 := by
  rw [Function.iterate_succ_apply', iter12, step12]

theorem iter14 : Tm^[14] F0 = tab 1 0 2 2 0 1 := by
  rw [Function.iterate_succ_apply', iter13, step13]

theorem iter15 : Tm^[15] F0 = tab 0 2 0 0 1 0 := by
  rw [Function.iterate_succ_apply', iter14, step14]

theorem iter16 : Tm^[16] F0 = tab 2 2 0 1 1 0 := by
  rw [Function.iterate_succ_apply', iter15, step15]

theorem iter17 : Tm^[17] F0 = tab 2 2 1 1 1 2 := by
  rw [Function.iterate_succ_apply', iter16, step16]

theorem iter18 : Tm^[18] F0 = tab 2 0 0 1 0 0 := by
  rw [Function.iterate_succ_apply', iter17, step17]

theorem iter19 : Tm^[19] F0 = tab 0 0 1 0 0 2 := by
  rw [Function.iterate_succ_apply', iter18, step18]

theorem iter20 : Tm^[20] F0 = tab 0 1 2 0 2 1 := by
  rw [Function.iterate_succ_apply', iter19, step19]

theorem iter21 : Tm^[21] F0 = tab 1 0 1 2 0 2 := by
  rw [Function.iterate_succ_apply', iter20, step20]

theorem iter22 : Tm^[22] F0 = tab 0 1 1 0 2 2 := by
  rw [Function.iterate_succ_apply', iter21, step21]

theorem iter23 : Tm^[23] F0 = tab 1 2 2 2 1 1 := by
  rw [Function.iterate_succ_apply', iter22, step22]

theorem iter24 : Tm^[24] F0 = tab 2 1 0 1 2 0 := by
  rw [Function.iterate_succ_apply', iter23, step23]

theorem iter25 : Tm^[25] F0 = tab 1 1 1 2 2 2 := by
  rw [Function.iterate_succ_apply', iter24, step24]

theorem iter26 : Tm^[26] F0 = tab 1 2 1 2 1 2 := by
  rw [Function.iterate_succ_apply', iter25, step25]

theorem iter26' : Tm^[26] F0 = F0 := iter26

theorem iter_mod (m : ℕ) : Tm^[m] F0 = Tm^[m % 26] F0 := by
  conv_lhs => rw [← Nat.mod_add_div m 26]
  rw [Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed iter26']

theorem bell_cast (m : ℕ) :
    ((∑ j ∈ range (m + 1), (-1 : ℤ) ^ j * (Nat.stirlingSecond m j : ℤ) : ℤ) : ZMod 3)
      = (Tm^[m] F0) 0 := by
  rw [← phi_liftF]
  unfold phi
  push_cast
  refine sum_congr rfl (fun j _ => ?_)
  rw [liftF0]

theorem nonzero (m : ℕ)
    (hm : m % 156 ∈ ({14, 26, 38, 50, 62, 86, 122, 134, 146} : Finset ℕ)) :
    ((∑ j ∈ range (m + 1), (-1 : ℤ) ^ j * (Nat.stirlingSecond m j : ℤ) : ℤ) : ZMod 3) ≠ 0 := by
  rw [bell_cast, iter_mod]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  have h26 : m % 26 = 14 ∨ m % 26 = 0 ∨ m % 26 = 12 ∨ m % 26 = 24 ∨ m % 26 = 10 ∨
      m % 26 = 8 ∨ m % 26 = 18 ∨ m % 26 = 4 ∨ m % 26 = 16 := by omega
  rcases h26 with h | h | h | h | h | h | h | h | h <;> rw [h]

  · rw [iter14]
    decide

  · rw [iter0]
    decide

  · rw [iter12]
    decide

  · rw [iter24]
    decide

  · rw [iter10]
    decide

  · rw [iter8]
    decide

  · rw [iter18]
    decide

  · rw [iter4]
    decide

  · rw [iter16]
    decide


end OMA.Mo515444Leaf

theorem OMA.solution : OMA.R_mo_515444_R1_H1_R1.H1 := by
  intro m _ _ _ hmem h
  exact OMA.Mo515444Leaf.nonzero m hmem (by rw [h, Int.cast_zero])
