import OMAStatements.S_mo_424095
import Mathlib.Topology.Constructions.SumProd

open OMA.S_mo_424095
open scoped ComplexConjugate

namespace OMA.P_mo_424095

lemma unit_norm (z : U) : ‖z.val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp z.property

lemma disc_norm (z : D) : ‖z.val‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp z.property

lemma rotate (a z : ℂ) (hz : ‖z‖ = 1) : a * z * conj z = a := by
  rw [mul_assoc, Complex.mul_conj', hz]
  simp

lemma unrotate (a z : ℂ) (hz : ‖z‖ = 1) : a * conj z * z = a := by
  rw [mul_assoc, mul_comm (conj z), ← mul_assoc, rotate a z hz]

def left (x : D × U) : S3 :=
  ⟨(x.1.val * conj x.2.val, x.2.val), mem_sphere_zero_iff_norm.mpr (by
    rw [Prod.norm_def]
    change max ‖x.1.val * conj x.2.val‖ ‖x.2.val‖ = 1
    rw [norm_mul, Complex.norm_conj, unit_norm, mul_one, max_eq_right (disc_norm x.1)])⟩

def right (y : U × D) : S3 :=
  ⟨(y.1.val, y.2.val * conj y.1.val), mem_sphere_zero_iff_norm.mpr (by
    rw [Prod.norm_def]
    change max ‖y.1.val‖ ‖y.2.val * conj y.1.val‖ = 1
    rw [norm_mul, Complex.norm_conj, unit_norm, mul_one, max_eq_left (disc_norm y.2)])⟩

lemma continuous_left : Continuous left := by
  have ha : Continuous (fun x : D × U => x.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hb : Continuous (fun x : D × U => x.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact ((ha.mul (Complex.continuous_conj.comp hb)).prodMk hb).subtype_mk _

lemma continuous_right : Continuous right := by
  have hc : Continuous (fun y : U × D => y.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hd : Continuous (fun y : U × D => y.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact (hc.prodMk (hd.mul (Complex.continuous_conj.comp hc))).subtype_mk _

lemma onto : Function.Surjective (Sum.elim left right) := by
  rintro ⟨⟨p, q⟩, h⟩
  have hm : max ‖p‖ ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp h
  obtain hp | hq := le_total ‖p‖ ‖q‖
  · rw [max_eq_right hp] at hm
    have ha : ‖p * q‖ ≤ 1 := by rwa [norm_mul, hm, mul_one, ← hm]
    refine ⟨Sum.inl (⟨p * q, mem_closedBall_zero_iff.mpr ha⟩,
      ⟨q, mem_sphere_zero_iff_norm.mpr hm⟩), Subtype.ext (Prod.ext ?_ rfl)⟩
    exact rotate p q hm
  · rw [max_eq_left hq] at hm
    have hd : ‖q * p‖ ≤ 1 := by rwa [norm_mul, hm, mul_one, ← hm]
    refine ⟨Sum.inr (⟨p, mem_sphere_zero_iff_norm.mpr hm⟩,
      ⟨q * p, mem_closedBall_zero_iff.mpr hd⟩), Subtype.ext (Prod.ext rfl ?_)⟩
    exact rotate q p hm

lemma left_injective : Function.Injective left := by
  intro x x' h
  have hb : x.2.val = x'.2.val := congrArg (fun v : S3 => v.val.2) h
  have ha : x.1.val * conj x.2.val = x'.1.val * conj x'.2.val :=
    congrArg (fun v : S3 => v.val.1) h
  rw [← hb] at ha
  have he := congrArg (fun z : ℂ => z * x.2.val) ha
  rw [unrotate _ _ (unit_norm x.2), unrotate _ _ (unit_norm x.2)] at he
  exact Prod.ext (Subtype.ext he) (Subtype.ext hb)

lemma right_injective : Function.Injective right := by
  intro y y' h
  have hc : y.1.val = y'.1.val := congrArg (fun v : S3 => v.val.1) h
  have hd : y.2.val * conj y.1.val = y'.2.val * conj y'.1.val :=
    congrArg (fun v : S3 => v.val.2) h
  rw [← hc] at hd
  have he := congrArg (fun z : ℂ => z * y.1.val) hd
  rw [unrotate _ _ (unit_norm y.1), unrotate _ _ (unit_norm y.1)] at he
  exact Prod.ext (Subtype.ext hc) (Subtype.ext he)

lemma d_eq (x : D × U) (y : U × D)
    (hc : y.1.val = x.1.val * conj x.2.val) : x.2.val * y.1.val = x.1.val := by
  rw [hc, mul_comm x.2.val, unrotate _ _ (unit_norm x.2)]

end OMA.P_mo_424095

open OMA.P_mo_424095

theorem OMA.solution : type_of% @OMA.S_mo_424095.main := by
  have hf := continuous_left.sumElim continuous_right
  refine ⟨Sum.elim left right, hf.isClosedMap.isQuotientMap hf onto,
    left_injective, right_injective, ?_⟩
  intro x y
  change left x = right y ↔ _
  constructor
  · intro h
    have hc : y.1.val = x.1.val * conj x.2.val :=
      (congrArg (fun v : S3 => v.val.1) h).symm
    have hb : x.2.val = y.2.val * conj y.1.val := congrArg (fun v : S3 => v.val.2) h
    have hn := congrArg norm hc
    rw [unit_norm, norm_mul, Complex.norm_conj, unit_norm, mul_one] at hn
    have hd := congrArg (fun z : ℂ => z * y.1.val) hb
    rw [d_eq x y hc, unrotate _ _ (unit_norm y.1)] at hd
    exact ⟨hn.symm, hc, hd.symm⟩
  · rintro ⟨_, hc, hd⟩
    refine Subtype.ext (Prod.ext hc.symm ?_)
    change x.2.val = y.2.val * conj y.1.val
    rw [hd, ← d_eq x y hc, rotate _ _ (unit_norm y.1)]
