import OMAStatements.S_mo_499570
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_499570
open unitInterval

namespace OMA.P_mo_499570

lemma rotation_mem {n : ℕ} (p : Stiefel2 n) (c s : ℝ) (h : s ^ 2 + c ^ 2 = 1) :
    ‖c • p.val.1 + s • p.val.2‖ = 1 ∧
    ‖(-s) • p.val.1 + c • p.val.2‖ = 1 ∧
    inner ℝ (c • p.val.1 + s • p.val.2) ((-s) • p.val.1 + c • p.val.2) = 0 := by
  have huv := p.property.2.2
  have hvu : inner ℝ p.val.2 p.val.1 = 0 := (real_inner_comm _ _).trans huv
  have huu : inner ℝ p.val.1 p.val.1 = 1 := by
    simp [real_inner_self_eq_norm_sq, p.property.1]
  have hvv : inner ℝ p.val.2 p.val.2 = 1 := by
    simp [real_inner_self_eq_norm_sq, p.property.2.1]
  have dot (a b d e : ℝ) :
      inner ℝ (a • p.val.1 + b • p.val.2) (d • p.val.1 + e • p.val.2) =
        a * d + b * e := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      huu, hvv, huv, hvu]
    ring
  have norm_eq (a b : ℝ) (hab : a * a + b * b = 1) :
      ‖a • p.val.1 + b • p.val.2‖ = 1 := by
    have hs : ‖a • p.val.1 + b • p.val.2‖ ^ 2 = (1 : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, dot, hab, one_pow]
    simpa [abs_of_nonneg (norm_nonneg _)] using (sq_eq_sq_iff_abs_eq_abs _ _).mp hs
  refine ⟨norm_eq c s ?_, norm_eq (-s) c ?_, ?_⟩
  · rw [add_comm]
    simpa only [pow_two] using h
  · simpa using (show s * s + c * c = 1 by simpa only [pow_two] using h)
  · rw [dot]
    ring

end OMA.P_mo_499570

theorem OMA.solution : type_of% @OMA.S_mo_499570.main := by
  intro n
  let angle : I × Stiefel2 n → ℝ := fun q => Real.pi * (q.1 : ℝ)
  let c : I × Stiefel2 n → ℝ := fun q => Real.cos (angle q)
  let s : I × Stiefel2 n → ℝ := fun q => Real.sin (angle q)
  let u : I × Stiefel2 n → EuclideanSpace ℝ (Fin n) := fun q => q.2.val.1
  let v : I × Stiefel2 n → EuclideanSpace ℝ (Fin n) := fun q => q.2.val.2
  have ha : Continuous angle := continuous_const.mul (continuous_subtype_val.comp continuous_fst)
  have hc : Continuous c := Real.continuous_cos.comp ha
  have hs : Continuous s := Real.continuous_sin.comp ha
  have hu : Continuous u := (continuous_subtype_val.comp continuous_snd).fst
  have hv : Continuous v := (continuous_subtype_val.comp continuous_snd).snd
  refine ⟨{
    toFun := fun q => ⟨(c q • u q + s q • v q, (-s q) • u q + c q • v q),
      OMA.P_mo_499570.rotation_mem q.2 (c q) (s q) (Real.sin_sq_add_cos_sq (angle q))⟩
    continuous_toFun := (((hc.smul hu).add (hs.smul hv)).prodMk
      ((hs.neg.smul hu).add (hc.smul hv))).subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro p
    apply Subtype.ext
    have ht : ((0 : I) : ℝ) = 0 := rfl
    change (c (0, p) • u (0, p) + s (0, p) • v (0, p),
      (-s (0, p)) • u (0, p) + c (0, p) • v (0, p)) = p.val
    simp [c, s, angle, u, v, ht]
  · intro p
    apply Subtype.ext
    have ht : ((1 : I) : ℝ) = 1 := rfl
    change (c (1, p) • u (1, p) + s (1, p) • v (1, p),
      (-s (1, p)) • u (1, p) + c (1, p) • v (1, p)) = (-p.val.1, -p.val.2)
    simp [c, s, angle, u, v, ht, Real.cos_pi, Real.sin_pi]
