import OMAStatements.S_mo_208854
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

open OMA.S_mo_208854
open scoped BigOperators

namespace OMA.P_mo_208854

def sign (x y : Bool) : ℝ := if (x && y) then -1 else 1

def chi {k : ℕ} (x y : Fin k → Bool) : ℝ := ∏ i, sign (x i) (y i)

lemma abs_sign (x y : Bool) : |sign x y| = 1 := by
  cases x <;> cases y <;> norm_num [sign]

lemma abs_chi {k : ℕ} (x y : Fin k → Bool) : |chi x y| = 1 := by
  simp [chi, Finset.abs_prod, abs_sign]

lemma local_sum (a b : Bool) :
    ∑ z : Bool × Bool, sign z.1 z.2 * sign a z.1 * sign b z.2 = 2 * sign a b := by
  have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
  cases a <;> cases b <;>
    norm_num [Fintype.sum_prod_type, hu, Finset.sum_insert, sign]

lemma transform_sum {k : ℕ} (a b : Fin k → Bool) :
    (∑ q : (Fin k → Bool) × (Fin k → Bool), chi q.1 q.2 * chi a q.1 * chi b q.2) =
      (2 : ℝ) ^ k * chi a b := by
  let e := Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Bool) (fun _ => Bool)
  rw [← e.sum_comp (fun q => chi q.1 q.2 * chi a q.1 * chi b q.2)]
  simp only [e, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk, chi, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (z : Bool × Bool) => sign z.1 z.2 * sign (a i) z.1 * sign (b i) z.2)]
  simp [local_sum, Finset.prod_mul_distrib]

end OMA.P_mo_208854

open OMA.P_mo_208854

theorem OMA.solution : type_of% @OMA.S_mo_208854.main := by
  intro θ hθ hθ₁
  dsimp only
  let r : ℝ := 2 / (2 - θ)
  let p : ℝ := 2 / θ
  have hd : 0 < 2 - θ := by linarith
  have hr₁ : 1 < r := by
    apply (lt_div_iff₀ hd).2
    linarith
  have hr₂ : r < 2 := by
    apply (div_lt_iff₀ hd).2
    linarith
  have hp : 2 < p := by
    apply (lt_div_iff₀ hθ).2
    linarith
  have hir : 1 / r = (2 - θ) / 2 := by simp [r, one_div_div]
  have hip : 1 / p = θ / 2 := by simp [p, one_div_div]
  refine ⟨⟨hr₁, hr₂, hp, ?_, ?_⟩, ?_, ?_⟩
  · change 1 / r = _
    rw [hir]
    ring
  · change 1 / r + 1 / p = _
    rw [hir, hip]
    ring
  · intro k
    let G := (Fin k → Bool) × (Fin k → Bool)
    let A : ℝ := 2 ^ k
    have hA : 0 < A := by positivity
    have h4 : (4 : ℝ) ^ k = A ^ 2 := by
      dsimp [A]
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm 2 k]
    have hcard : (Fintype.card G : ℝ) = A ^ 2 := by
      simp [G, Fintype.card_prod, Fintype.card_fun, A, pow_two]
    let hat : G → ℝ := fun ξ =>
      ((4 : ℝ) ^ k)⁻¹ * ∑ q : G, chi q.1 q.2 * chi ξ.1 q.1 * chi ξ.2 q.2
    have hhat (ξ : G) : |hat ξ| = A⁻¹ := by
      dsimp [hat]
      rw [transform_sum, h4, abs_mul, abs_mul, abs_chi,
        abs_of_pos hA, abs_of_pos (inv_pos.mpr (pow_pos hA _)), mul_one]
      field_simp
    change (((4 : ℝ) ^ k)⁻¹ * ∑ q : G, |chi q.1 q.2| ^ p) ^ (1 / p) = 1 ∧
      (∑ ξ : G, |hat ξ| ^ (2 : ℕ)) = ((4 : ℝ) ^ k)⁻¹ * ∑ q : G, |chi q.1 q.2| ^ (2 : ℕ) ∧
      (∑ ξ : G, |hat ξ| ^ r) ^ (1 / r) = (2 : ℝ) ^ ((k : ℝ) * (1 - θ))
    simp only [abs_chi, hhat, Real.one_rpow, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, h4, hcard]
    have hnorm : (A ^ 2)⁻¹ * A ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hA.ne')
    rw [hnorm, Real.one_rpow]
    refine ⟨rfl, ?_, ?_⟩
    · field_simp
    · rw [← Real.rpow_two, ← Real.rpow_neg_one, ← Real.rpow_mul hA.le,
        ← Real.rpow_add hA, ← Real.rpow_mul hA.le]
      have hexp : (2 + -1 * r) * (1 / r) = 1 - θ := by
        have hrr : r * (1 / r) = 1 := by
          field_simp [show r ≠ 0 by linarith]
        linarith only [hir, hrr, show (2 + -1 * r) * (1 / r) =
          2 * (1 / r) - r * (1 / r) by ring]
      rw [hexp]
      dsimp [A]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  · intro C
    let D := max C 1
    have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hbase : (0 : ℝ) < 2 := by norm_num
    have hm : 0 < (1 - θ) * Real.log 2 :=
      mul_pos (sub_pos.mpr hθ₁) (Real.log_pos (by norm_num))
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.log D / ((1 - θ) * Real.log 2))
    refine ⟨k, (le_max_left C 1).trans_lt ((Real.lt_rpow_iff_log_lt hD hbase).2 ?_)⟩
    have hk' := (div_lt_iff₀ hm).1 hk
    rwa [mul_assoc]
