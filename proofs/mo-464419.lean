import OMAStatements.S_mo_464419
import Mathlib.Analysis.Normed.Operator.LinearIsometry

open OMA.S_mo_464419
open unitInterval ENNReal

namespace OMA.P_mo_464419

abbrev E := lp (fun _ : ℕ => ℝ) 2
abbrev S := Metric.sphere (0 : E) 1

def shifted (x : E) : ℕ → ℝ
  | 0 => 0
  | n + 1 => x n

theorem exponent_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

theorem shifted_summable (x : E) :
    Summable (fun n => ‖shifted x n‖ ^ (2 : ℝ≥0∞).toReal) :=
  (summable_nat_add_iff 1).mp ((lp.memℓp x).summable exponent_pos)

noncomputable def shift : E →ₗᵢ[ℝ] E where
  toFun x := ⟨shifted x, memℓp_gen (shifted_summable x)⟩
  map_add' x y := by
    apply lp.ext
    funext n
    cases n with
    | zero => change (0 : ℝ) = 0 + 0; simp
    | succ n => rfl
  map_smul' a x := by
    apply lp.ext
    funext n
    cases n with
    | zero => change (0 : ℝ) = a * 0; simp
    | succ n => rfl
  norm_map' x := by
    let y : E := ⟨shifted x, memℓp_gen (shifted_summable x)⟩
    change ‖y‖ = ‖x‖
    rw [lp.norm_eq_tsum_rpow exponent_pos y, lp.norm_eq_tsum_rpow exponent_pos x]
    congr 1
    change (∑' n, ‖shifted x n‖ ^ (2 : ℝ≥0∞).toReal) = _
    rw [(shifted_summable x).tsum_eq_zero_add]
    change ‖(0 : ℝ)‖ ^ (2 : ℝ≥0∞).toReal +
      (∑' n, ‖x n‖ ^ (2 : ℝ≥0∞).toReal) = _
    simp [Real.zero_rpow exponent_pos.ne']

theorem unit_norm (x : S) : ‖(x : E)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.property

noncomputable def first : S :=
  ⟨lp.single 2 0 1, mem_sphere_zero_iff_norm.mpr (by
    rw [lp.norm_single (by norm_num)]
    exact norm_one)⟩

noncomputable def shiftedSphere : C(S, S) where
  toFun x := ⟨shift x, mem_sphere_zero_iff_norm.mpr (by rw [shift.norm_map, unit_norm x])⟩
  continuous_toFun := (shift.continuous.comp continuous_subtype_val).subtype_mk _

theorem eq_zero_of_coords {x : E} (h : ∀ n, x n = 0) : x = 0 :=
  lp.ext (funext h)

theorem blend_shift_ne (t : ℝ) (x : S) :
    (1 - t) • (x : E) + t • shift x ≠ 0 := by
  intro h
  by_cases ht : t = 1
  · have hn := congrArg norm h
    simp [ht, shift.norm_map, unit_norm] at hn
  · have hx : (x : E) = 0 := by
      apply eq_zero_of_coords
      intro n
      induction n with
      | zero =>
        have hc := congrArg (fun y : E => y 0) h
        change (1 - t) * (x : E) 0 + t * 0 = 0 at hc
        exact (mul_eq_zero.mp (by simpa using hc)).resolve_left (sub_ne_zero.mpr (Ne.symm ht))
      | succ n ih =>
        have hc := congrArg (fun y : E => y (n + 1)) h
        change (1 - t) * (x : E) (n + 1) + t * (x : E) n = 0 at hc
        rw [ih, mul_zero, add_zero] at hc
        exact (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr (Ne.symm ht))
    have hn := unit_norm x
    simp [hx] at hn

theorem blend_first_ne (t : ℝ) (x : S) :
    (1 - t) • shift x + t • (first : E) ≠ 0 := by
  intro h
  have hc := congrArg (fun y : E => y 0) h
  change (1 - t) * 0 + t * (first : E) 0 = 0 at hc
  have ht : t = 0 := by simpa only [mul_zero, zero_add, first, lp.single_apply_self, mul_one] using hc
  have hn := congrArg norm h
  simp [ht, shift.norm_map, unit_norm] at hn

noncomputable def blend (a b : C(S, S)) (h : ∀ (t : ℝ) (x : S),
    (1 - t) • (a x : E) + t • (b x : E) ≠ 0) : a.Homotopy b := by
  let w : I × S → E := fun p =>
    (1 - (p.1 : ℝ)) • (a p.2 : E) + (p.1 : ℝ) • (b p.2 : E)
  have ht : Continuous (fun p : I × S => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hw : Continuous w :=
    ((continuous_const.sub ht).smul (continuous_subtype_val.comp
      (a.continuous.comp continuous_snd))).add
      (ht.smul (continuous_subtype_val.comp (b.continuous.comp continuous_snd)))
  have hm (p : I × S) : ‖w p‖⁻¹ • w p ∈ S := by
    have hn : ‖w p‖ ≠ 0 := norm_ne_zero_iff.mpr (h p.1 p.2)
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv,
      Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn]
  refine
    { toFun := fun p => ⟨‖w p‖⁻¹ • w p, hm p⟩
      continuous_toFun := ((hw.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (h p.1 p.2))).smul
        hw).subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_ }
  · intro x
    apply Subtype.ext
    change ‖w (0, x)‖⁻¹ • w (0, x) = _
    have hz : w (0, x) = (a x : E) := by simp [w]
    rw [hz, unit_norm, inv_one, one_smul]
  · intro x
    apply Subtype.ext
    change ‖w (1, x)‖⁻¹ • w (1, x) = _
    have ho : w (1, x) = (b x : E) := by simp [w]
    rw [ho, unit_norm, inv_one, one_smul]

end OMA.P_mo_464419

open OMA.P_mo_464419

theorem OMA.solution : type_of% @OMA.S_mo_464419.main := by
  apply (contractible_iff_id_nullhomotopic S).mpr
  exact ⟨first, ⟨(blend (ContinuousMap.id S) shiftedSphere blend_shift_ne).trans
    (blend shiftedSphere (ContinuousMap.const S first) blend_first_ne)⟩⟩
