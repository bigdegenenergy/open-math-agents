import OMAStatements.S_mo_287146
import Mathlib

open OMA.S_mo_287146
open scoped BigOperators

namespace OMA.P_mo_287146

lemma sumSq_nonneg (ms : List Nat) : 0 ≤ sumSq ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    exact add_nonneg (mul_self_nonneg _) ih

lemma mem_zero {ms : List Nat} (h : sumSq ms = 0) (m : Nat) (hm : m ∈ ms) : m = 0 := by
  induction ms with
  | nil => simp at hm
  | cons k ks ih =>
    change (k : Int) * (k : Int) + sumSq ks = 0 at h
    have hks := sumSq_nonneg ks
    have hk := mul_self_nonneg (k : Int)
    rcases List.mem_cons.mp hm with rfl | hm
    · have : (m : Int) * (m : Int) = 0 := by omega
      exact_mod_cast (mul_eq_zero.mp this).elim id id
    · exact ih (by omega) hm

lemma sum_eq {n : Nat} (f : Fin n → Int) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, Fin.sum_univ_castSucc, ih]

lemma prod_pos {n : Nat} (a : Fin n → Nat) (ha : ∀ i, 0 < a i) : 0 < finProd a := by
  induction n with
  | zero => exact Int.zero_lt_one
  | succ n ih =>
    exact mul_pos (ih _ fun i => ha i.castSucc) (by exact_mod_cast ha (Fin.last n))

lemma prod_split {n : Nat} (a : Fin n → Nat) (i : Fin n) :
    prodExcept a i * (a i : Int) = finProd a := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [prodExcept, finProd]
    · simp only [prodExcept, Fin.val_castSucc, j.isLt, dif_pos, finProd]
      rw [mul_right_comm]
      exact congrArg (fun t : Int => t * (a (Fin.last n) : Int)) (ih _ j)

end OMA.P_mo_287146

open OMA.P_mo_287146

theorem OMA.solution : type_of% @OMA.S_mo_287146.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S C
    have addR (x y z : S.Div) :
        S.intPair x (S.add y z) = S.intPair x y + S.intPair x z := by
      rw [S.int_symm x (S.add y z), S.int_add_left, S.int_symm y x, S.int_symm z x]
    have smulR (x y : S.Div) (k : Int) :
        S.intPair x (S.smul k y) = k * S.intPair x y := by
      rw [S.int_symm x (S.smul k y), S.int_smul_left, S.int_symm y x]
    have dK := (S.int_symm C.D C.K).trans C.K_D
    have d'K := (S.int_symm C.D' C.K).trans C.K_D'
    have d'D := (S.int_symm C.D' C.D).trans C.D_D'
    refine ⟨?_, ?_⟩
    · intro c
      simp only [deltaDiv, S.int_smul_left, S.int_add_left]
      exact mul_nonneg (by decide) (add_nonneg (C.K_nef c) (add_nonneg (C.D_nef c) (C.D'_nef c)))
    · simp [deltaDiv, S.int_smul_left, S.int_add_left, addR, smulR,
        C.K_sq, C.D_sq, C.D'_sq, C.K_D, C.K_D', C.D_D', dK, d'K, d'D]
  · intro S d
    have hdelta := d.delta_eq d.Delta
    rw [d.delta_sq_zero, S.int_symm d.M d.Delta, S.int_symm d.Phi d.Delta,
      d.delta_eq d.M, S.int_symm d.Phi d.M] at hdelta
    have hphi := d.delta_eq d.Phi
    have hbl := d.blowup_formula
    rw [d.mtilde_sq_zero, zero_add] at hbl
    have hsum := sumSq_nonneg d.mults
    have hM := d.M_nef_Phi
    have hD := d.delta_nef_Phi
    refine ⟨by omega, by omega, by omega, by omega, fun m hm => mem_zero (by omega) m hm, ?_⟩
    intro x hx hm hp
    rw [S.int_symm x d.Delta, d.delta_eq x, S.int_symm d.M x, S.int_symm d.Phi x] at hx
    omega
  · intro n w a z hw hnon ha hrow
    let A (i : Fin n) : Int := a i
    let u (i : Fin n) : Int := prodExcept a i * z i
    let P := finProd a
    have hP : 0 < P := prod_pos a ha
    have hA (i) : 0 < A i := by
      change 0 < (a i : Int)
      exact_mod_cast ha i
    have hu (i) : A i * u i = P * z i := by
      unfold u A P
      rw [← mul_assoc, mul_comm (↑(a i) : Int), prod_split]
    have row (i) : ∑ j, w i j * A j = 0 := by
      simpa only [sum_eq] using hrow i
    have sqrow : (∑ i, ∑ j, w i j * A i * A j * (u i)^2) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      calc
        (∑ j, w i j * A i * A j * (u i)^2) =
            (A i * (u i)^2) * ∑ j, w i j * A j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [row, mul_zero]
    have sqcol : (∑ i, ∑ j, w i j * A i * A j * (u j)^2) = 0 := by
      rw [Finset.sum_comm, ← sqrow]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hw j i]; ring
    let e (i j : Fin n) : Int := w i j * A i * A j * (u i - u j) * (u i - u j)
    have he : fibEnergy w a z = ∑ i, ∑ j, e i j := by
      simp only [fibEnergy, sum_eq, e, A, u]
    have hself : fibSelf w z = ∑ i, ∑ j, w i j * z i * z j := by
      simp only [fibSelf, sum_eq]
    have ident : 2 * P * P * fibSelf w z = -(fibEnergy w a z) := by
      have expand (i j) : e i j =
          w i j * A i * A j * (u i)^2 + w i j * A i * A j * (u j)^2 -
          (2 * P * P) * (w i j * z i * z j) := by
        dsimp [e]
        have cross : w i j * A i * A j * u i * u j = P * P * (w i j * z i * z j) := by
          calc
            _ = w i j * (A i * u i) * (A j * u j) := by ring
            _ = _ := by rw [hu, hu]; ring
        calc
          _ = w i j * A i * A j * (u i)^2 + w i j * A i * A j * (u j)^2 -
              2 * (w i j * A i * A j * u i * u j) := by ring
          _ = _ := by rw [cross]; ring
      simp only [he, hself, expand, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, sqrow, sqcol, zero_add, zero_sub, neg_neg]
    have e_nonneg (i j) : 0 ≤ e i j := by
      by_cases hij : i = j
      · subst j
        simp [e]
      · simpa only [e, pow_two, mul_assoc] using
          mul_nonneg (hnon i j hij) (mul_nonneg (hA i).le (mul_nonneg (hA j).le (sq_nonneg (u i - u j))))
    have e_bound (i j) : e i j ≤ fibEnergy w a z := by
      rw [he]
      exact (Finset.single_le_sum (fun k _ => e_nonneg i k) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => e_nonneg k l) (Finset.mem_univ i))
    refine ⟨ident, ?_, ?_⟩
    · have h : 0 ≤ fibEnergy w a z := by
        rw [he]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => e_nonneg i j
      have hp : 0 < 2 * P * P := by positivity
      by_contra hn
      have := mul_pos hp (lt_of_not_ge hn)
      omega
    · intro hz i j _ hwpos
      have hez : fibEnergy w a z = 0 := by rw [hz, mul_zero] at ident; omega
      have hterm : e i j = 0 := le_antisymm (hez ▸ e_bound i j) (e_nonneg i j)
      have huv : u i = u j := by
        have hp := mul_pos (mul_pos hwpos (hA i)) (hA j)
        have hh : (u i - u j) * (u i - u j) = 0 := by
          rw [show e i j = (w i j * A i * A j) * ((u i - u j) * (u i - u j)) by dsimp [e]; ring] at hterm
          exact (mul_eq_zero.mp hterm).resolve_left hp.ne'
        exact sub_eq_zero.mp ((mul_eq_zero.mp hh).elim id id)
      change A j * z i = A i * z j
      apply mul_left_cancel₀ hP.ne'
      calc
        P * (A j * z i) = A j * (P * z i) := by ring
        _ = A i * (P * z j) := by rw [← hu i, ← hu j, huv]; ring
        _ = P * (A i * z j) := by ring
