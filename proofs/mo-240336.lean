import OMAStatements.S_mo_240336
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic

open OMA.S_mo_240336

namespace OMA.P_mo_240336

open Matrix

abbrev G := Matrix.GeneralLinearGroup (Fin 2) ℂ
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev q := QuotientGroup.mk' (Subgroup.center G)
abbrev sc : ℂˣ →* G := Matrix.GeneralLinearGroup.scalar (Fin 2)

lemma qscalar (z : ℂˣ) : q (sc z) = 1 := by
  apply (QuotientGroup.eq_one_iff _).2
  rw [GeneralLinearGroup.center_eq_range_scalar]
  exact ⟨z, rfl⟩

lemma scalar_inj_units {z w : ℂˣ} (h : sc z = sc w) : z = w := by
  apply Units.ext
  apply Matrix.scalar_inj (n := Fin 2) |>.mp
  exact congrArg (fun v : G => v.val) h

lemma no_conj_square (X B : G) (hx : X ^ 5 = 1) (hd : X.det = 1)
    (hc : q (B * X * B⁻¹) = q (X ^ 2)) : X = 1 := by
  have hm : B * X * B⁻¹ / X ^ 2 ∈ Subgroup.center G :=
    QuotientGroup.eq_iff_div_mem.mp hc
  rw [GeneralLinearGroup.center_eq_range_scalar] at hm
  obtain ⟨z, hz⟩ := hm
  have he : B * X * B⁻¹ = sc z * X ^ 2 := by
    rw [hz, div_mul_cancel]
  have hz2 : z ^ 2 = 1 := by
    simpa [hd, GeneralLinearGroup.det_scalar] using
      (congrArg GeneralLinearGroup.det he).symm
  have hcomm : Commute (sc z) (X ^ 2) := GeneralLinearGroup.scalar_commute z _
  have hx25 : (X ^ 2) ^ 5 = 1 := by
    rw [← pow_mul, show 2 * 5 = 5 * 2 by decide, pow_mul, hx, one_pow]
  have hconj5 : (B * X * B⁻¹) ^ 5 = 1 := by
    rw [conj_pow, hx, mul_one, mul_inv_cancel]
  have hz5 : z ^ 5 = 1 := by
    rw [he, hcomm.mul_pow, hx25, mul_one, ← map_pow, ← map_one sc] at hconj5
    exact scalar_inj_units hconj5
  have hz1 : z = 1 := by
    rw [show (5 : ℕ) = 2 * 2 + 1 by decide, pow_succ, pow_mul, hz2, one_pow, one_mul] at hz5
    exact hz5
  have ht : (X.val ^ 2).trace = X.val.trace := by
    have hv : B.val * X.val * (B⁻¹).val = X.val ^ 2 := by
      simpa [hz1, Units.val_pow_eq_pow_val] using congrArg (fun v : G => v.val) he
    rw [← hv, trace_mul_cycle, B.inv_mul, one_mul]
  have hdv : X.val.det = 1 := by
    exact congrArg (fun u : ℂˣ => u.val) hd
  have hch : X.val ^ 2 = X.val.trace • X.val - 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two]
    all_goals rw [det_fin_two] at hdv
    all_goals first | (ring; done) | linear_combination -hdv
  have ht' : X.val.trace = X.val.trace * X.val.trace - 2 := by
    rw [hch, trace_sub, trace_smul, trace_one] at ht
    simpa using ht.symm
  have ht0 : (X.val.trace - 2) * (X.val.trace + 1) = 0 := by
    linear_combination -ht'
  have hv5 : X.val ^ 5 = 1 := congrArg (fun v : G => v.val) hx
  apply Units.ext
  rcases mul_eq_zero.mp ht0 with h | h
  · have ht2 : X.val.trace = 2 := sub_eq_zero.mp h
    have hs : (X.val - 1) ^ 2 = 0 := by
      rw [ht2, two_smul] at hch
      calc
        (X.val - 1) ^ 2 = X.val ^ 2 - (X.val + X.val - 1) := by noncomm_ring
        _ = 0 := by rw [hch, sub_self]
    have hh : X.val ^ 5 - 1 =
        (5 : M) * (X.val - 1) +
          (X.val - 1) ^ 2 * (X.val ^ 3 + 2 * X.val ^ 2 + 3 * X.val + 4) := by
      noncomm_ring
    rw [hv5, sub_self, hs, zero_mul, add_zero] at hh
    have hn : (5 : ℂ) • (X.val - 1) = 0 := by
      rw [show (5 : ℂ) = ((5 : ℕ) : ℂ) by norm_num, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
      exact hh.symm
    exact sub_eq_zero.mp ((smul_eq_zero.mp hn).resolve_left (by norm_num))
  · have ht1 : X.val.trace = -1 := eq_neg_of_add_eq_zero_left h
    rw [ht1, neg_one_smul] at hch
    have h3 : X.val ^ 3 = 1 := by
      calc
        X.val ^ 3 = X.val ^ 2 * X.val := by rw [pow_succ]
        _ = -(X.val ^ 2) - X.val := by nth_rw 1 [hch]; rw [sub_mul, neg_mul, ← pow_two, one_mul]
        _ = 1 := by rw [hch]; abel
    have h6 : X.val ^ 6 = 1 := by
      rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, h3, one_pow]
    simpa [pow_succ _ 5, hv5] using h6

end OMA.P_mo_240336

open OMA.P_mo_240336

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240336.main) := by
  rintro ⟨φ, hi⟩
  let g : Equiv.Perm (Fin 5) :=
    Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
  let b : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 4 3
  have hg : g ^ 5 = 1 := by decide
  have hbg : b * g ^ 2 * b⁻¹ = (g ^ 2) ^ 2 := by decide
  obtain ⟨A, ha⟩ := QuotientGroup.mk'_surjective _ (φ g)
  obtain ⟨B, hb⟩ := QuotientGroup.mk'_surjective _ (φ b)
  have ha5 : A ^ 5 ∈ Subgroup.center G := by
    apply (QuotientGroup.eq_one_iff _).1
    change q (A ^ 5) = 1
    rw [map_pow, ha, ← map_pow, hg, map_one]
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at ha5
  obtain ⟨z, hz⟩ := ha5
  have hzd : z ^ 2 = A.det ^ 5 := by
    simpa [Matrix.GeneralLinearGroup.det_scalar] using congrArg Matrix.GeneralLinearGroup.det hz
  let X : G := A ^ 2 * sc A.det⁻¹
  have hxq : q X = φ (g ^ 2) := by
    change q (A ^ 2 * sc A.det⁻¹) = φ (g ^ 2)
    rw [map_mul, map_pow, ha, qscalar, mul_one, map_pow]
  have hd : X.det = 1 := by
    simp [X, Matrix.GeneralLinearGroup.det_scalar, inv_pow]
  have hcomm : Commute (A ^ 2) (sc A.det⁻¹) :=
    (Matrix.GeneralLinearGroup.scalar_commute A.det⁻¹ _).symm
  have hx : X ^ 5 = 1 := by
    change (A ^ 2 * sc A.det⁻¹) ^ 5 = 1
    rw [hcomm.mul_pow, ← pow_mul, show 2 * 5 = 5 * 2 by decide, pow_mul, ← hz,
      ← map_pow, ← map_pow, ← map_mul, inv_pow, hzd, mul_inv_cancel, map_one]
  have hc : q (B * X * B⁻¹) = q (X ^ 2) := by
    rw [map_mul, map_mul, map_inv, map_pow, hxq, hb]
    simpa only [map_mul, map_inv, map_pow] using congrArg (fun v => φ v) hbg
  have h1 := no_conj_square X B hx hd hc
  have h2 : g ^ 2 = 1 := hi (by simpa [h1] using hxq.symm)
  exact (by decide : g ^ 2 ≠ 1) h2
