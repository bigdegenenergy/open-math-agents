import OMAStatements.S_mo_442780
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

open OMA.S_mo_442780

theorem OMA.solution : type_of% @OMA.S_mo_442780.main := by
  intro θ
  dsimp only
  let rot (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    !![Real.cos x, -Real.sin x; Real.sin x, Real.cos x]
  let r : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
  let s : Matrix (Fin 2) (Fin 2) ℝ :=
    !![Real.cos (2 * θ), Real.sin (2 * θ); Real.sin (2 * θ), -Real.cos (2 * θ)]
  have hrdef : (fun i j : Fin 2 =>
      if i = 0 ∧ j = 0 then (1 : ℝ) else if i = 1 ∧ j = 1 then -1 else 0) = r := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hsdef : (fun i j : Fin 2 =>
      if i = 0 ∧ j = 0 then Real.cos (2 * θ)
      else if i = 0 ∧ j = 1 then Real.sin (2 * θ)
      else if i = 1 ∧ j = 0 then Real.sin (2 * θ)
      else -Real.cos (2 * θ)) = s := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hrdef, hsdef]
  have hr : r * r = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [r, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hs : s * s = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [s, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      nlinarith only [Real.sin_sq_add_cos_sq (2 * θ)]
  have hsr : s * r = rot (2 * θ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [s, r, rot, Matrix.mul_apply, Fin.sum_univ_two]
  have hzero : rot 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rot, Matrix.one_apply]
  have hadd (x y : ℝ) : rot x * rot y = rot (x + y) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot, Matrix.mul_apply, Fin.sum_univ_two, Real.sin_add, Real.cos_add] <;> ring
  have hpow (n : ℕ) : (s * r) ^ n = rot ((n : ℝ) * (2 * θ)) := by
    induction n with
    | zero => simpa using hzero.symm
    | succ n ih => rw [pow_succ, ih, hsr, hadd, Nat.cast_succ, add_mul, one_mul]
  have horder : (∃ n : ℕ, 0 < n ∧ (s * r) ^ n = 1) ↔
      ∃ q : ℚ, θ = (q : ℝ) * Real.pi := by
    constructor
    · rintro ⟨n, hn, hnEq⟩
      rw [hpow] at hnEq
      have hc : Real.cos ((n : ℝ) * (2 * θ)) = 1 := by
        simpa [rot] using congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m 0 0) hnEq
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hc
      refine ⟨(k : ℚ) / (n : ℚ), ?_⟩
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      push_cast
      field_simp
      nlinarith only [hk]
    · rintro ⟨q, hθ⟩
      refine ⟨q.den, q.den_pos, ?_⟩
      have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
        exact_mod_cast (Rat.num_div_den q).symm
      have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
      have ha : (q.den : ℝ) * (2 * θ) = (q.num : ℝ) * (2 * Real.pi) := by
        rw [hθ, hq]
        field_simp
        <;> ring
      have hc := Real.cos_int_mul_two_pi q.num
      have hz := Real.sin_eq_zero_iff_cos_eq.2 (Or.inl hc)
      rw [hpow, ha, ← hzero]
      simp [rot, hc, hz]
  refine ⟨hr, hs, ?_, horder⟩
  rw [← horder, ← isOfFinOrder_iff_pow_eq_one]
  constructor
  · intro h
    have hu : IsUnit (s * r) := by
      refine ⟨⟨s * r, r * s, ?_, ?_⟩, rfl⟩
      · rw [mul_assoc, ← mul_assoc r, hr, one_mul, hs]
      · rw [mul_assoc, ← mul_assoc s, hs, one_mul, hr]
    obtain ⟨m, n, hmn, heq⟩ :=
      h.exists_lt_map_eq_of_forall_mem (fun n => Set.mem_range_self n)
    apply isOfFinOrder_iff_pow_eq_one.2
    refine ⟨n - m, Nat.sub_pos_of_lt hmn, (hu.pow m).mul_right_inj.1 ?_⟩
    rw [← pow_add, Nat.add_sub_of_le hmn.le, mul_one, heq]
  · exact IsOfFinOrder.finite_powers
