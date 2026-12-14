import OMAStatements.S_mo_208549
import Mathlib.RingTheory.Trace.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

open OMA.S_mo_208549
open scoped BigOperators

namespace OMA.P_mo_208549

lemma ultraSum {L : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (hu : ∀ x y : L, v (x + y) ≤ max (v x) (v y))
    {ι : Type*} (s : Finset ι) (f : ι → L) {e : ℝ} (he : 0 ≤ e)
    (hf : ∀ i ∈ s, v (f i) ≤ e) : v (∑ i ∈ s, f i) ≤ e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using he
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hu _ _).trans (max_le (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma quadratic (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (α : ℝ) (c : ℚ), α ^ 2 = (c : ℝ) ∧ (∀ r : ℚ, (r : ℝ) ≠ α) ∧
      |(-α) - α| < ε ∧ ∀ q ∈ S, ∃ a b : ℤ, b ≠ 0 ∧
        (4 * c : ℚ) = (a : ℚ) / (b : ℚ) ∧
        (q : ℤ) ^ (2 * N) ∣ a ∧ ¬ ((q : ℤ) ∣ b) := by
  let M : ℤ := ∏ q ∈ S, (q : ℤ) ^ (N + 1)
  have hM : 0 < M := Finset.prod_pos fun q hq =>
    pow_pos (by exact_mod_cast (hS q hq).pos) _
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * Real.sqrt 2 / ε)
  let D : ℤ := (k : ℤ) * M + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  let t : ℚ := (M : ℚ) / (D : ℚ)
  have ht : 0 < t := div_pos (by exact_mod_cast hM) (by exact_mod_cast hD)
  have htr : (t : ℝ) = (M : ℝ) / (D : ℝ) := by simp [t]
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨(t : ℝ) * Real.sqrt 2, t ^ 2 * 2, ?_, ?_, ?_, ?_⟩
  · rw [mul_pow, hs]
    push_cast
    rfl
  · intro r hr
    exact (irrational_sqrt_two.ratCast_mul ht.ne') ⟨r, hr⟩
  · rw [abs_of_nonpos (by
          have : (0 : ℝ) ≤ (t : ℝ) * Real.sqrt 2 :=
            mul_nonneg (by exact_mod_cast ht.le) (Real.sqrt_nonneg _)
          linarith), htr]
    calc
      -(-(↑M / ↑D * Real.sqrt 2) - ↑M / ↑D * Real.sqrt 2) =
          2 * Real.sqrt 2 * (M : ℝ) / (D : ℝ) := by ring
      _ < ε := by
        apply (div_lt_iff₀ hDr).mpr
        have hk' := (div_lt_iff₀ hε).mp hk
        have h := mul_lt_mul_of_pos_right hk' hMr
        change _ < ε * ((↑((k : ℤ) * M + 1) : ℝ))
        push_cast
        nlinarith
  · intro q hq
    have hm : (q : ℤ) ^ (N + 1) ∣ M :=
      Finset.dvd_prod_of_mem (fun i : ℕ => (i : ℤ) ^ (N + 1)) hq
    refine ⟨8 * M ^ 2, D ^ 2, pow_ne_zero _ hD.ne', ?_, ?_, ?_⟩
    · push_cast
      dsimp [t]
      rw [div_pow]
      ring
    · have h := pow_dvd_pow_of_dvd
        ((pow_dvd_pow (q : ℤ) (Nat.le_succ N)).trans hm) 2
      rw [← pow_mul, Nat.mul_comm N 2] at h
      exact h.trans (dvd_mul_left _ _)
    · intro hb
      have hqp : Prime (q : ℤ) := Int.prime_ofNat_iff.mpr (hS q hq)
      have hqd : (q : ℤ) ∣ D := hqp.dvd_of_dvd_pow hb
      have hqm : (q : ℤ) ∣ (k : ℤ) * M :=
        ((dvd_pow_self (q : ℤ) (Nat.succ_ne_zero N)).trans hm).trans (dvd_mul_left _ _)
      have h1 := dvd_sub hqd hqm
      have hEq : D - (k : ℤ) * M = 1 := by dsimp [D]; ring
      exact hqp.not_dvd_one (hEq ▸ h1)

end OMA.P_mo_208549

open OMA.P_mo_208549

theorem OMA.solution : type_of% @OMA.S_mo_208549.main := by
  classical
  refine ⟨?_, ?_, ?_, quadratic⟩
  · intro K L _ _ _ _ _ _ n p
    let d := Module.finrank K L
    have hd : 0 < d := Module.finrank_pos
    letI : CharZero L := Algebra.charZero_of_charZero K L
    have hdL : (d : L) ≠ 0 := by exact_mod_cast hd.ne'
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hc : Fintype.card (L ≃ₐ[K] L) = d :=
      Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank K L)
    let q (j : Fin n) := Algebra.trace K L (p j) / (d : K)
    have heq (j : Fin n) : (d : L) * (p j - algebraMap K L (q j)) =
        ∑ σ : L ≃ₐ[K] L, (p j - σ (p j)) := by
      simp only [q, map_div₀, map_natCast, trace_eq_sum_automorphisms,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
      field_simp
    refine ⟨q, ?_, ?_, ?_⟩
    · intro v e hv h j
      change v (d : L) = (d : ℝ) at hv
      apply (mul_le_mul_iff_right₀ hdR).mp
      rw [← hv, ← map_mul, heq, hv]
      exact (v.sum_le _ _).trans (by
        simpa [hc] using (Finset.sum_le_sum (s := Finset.univ)
          (fun σ _ => (v.map_sub _ _).trans_le (h σ j))))
    · intro v hu hv
      have bound (e : ℝ) (he : 0 ≤ e)
          (h : ∀ (σ : L ≃ₐ[K] L) (j : Fin n), v (σ (p j) - p j) ≤ e)
          (j : Fin n) : v (p j - algebraMap K L (q j)) ≤ e := by
        change v (d : L) = 1 at hv
        rw [← one_mul (v _), ← hv, ← map_mul, heq]
        exact ultraSum v hu _ _ he fun σ _ => (v.map_sub _ _).trans_le (h σ j)
      refine ⟨bound, ?_⟩
      intro hi r j
      have hσ (σ : L ≃ₐ[K] L) (j : Fin n) :
          v (σ (p j) - algebraMap K L (r j)) = v (p j - algebraMap K L (r j)) := by
        simpa only [map_sub, AlgEquiv.commutes] using hi σ (p j - algebraMap K L (r j))
      have horbit (σ : L ≃ₐ[K] L) (j : Fin n) :
          v (σ (p j) - p j) ≤ v (p j - algebraMap K L (r j)) := by
        let a := algebraMap K L (r j)
        rw [show σ (p j) - p j = (σ (p j) - a) + (a - p j) by ring]
        exact (hu _ _).trans (by simpa [a, hσ, v.map_sub a (p j)] using
          (le_refl (v (p j - a))))
      rw [← one_mul (v _), ← hv, ← map_mul, heq]
      exact ultraSum v hu _ _ (v.nonneg _) fun σ _ =>
        (v.map_sub _ _).trans_le (horbit σ j)
    · intro v r e hi h
      have hσ (σ : L ≃ₐ[K] L) (j : Fin n) :
          v (σ (p j) - algebraMap K L (r j)) ≤ e := by
        simpa only [map_sub, AlgEquiv.commutes] using
          (hi σ (p j - algebraMap K L (r j))).trans_le (h j)
      constructor
      · intro σ j
        have H := v.sub_le (σ (p j)) (algebraMap K L (r j)) (p j)
        rw [v.map_sub (algebraMap K L (r j)) (p j)] at H
        linarith [hσ σ j, h j]
      · intro hu σ j
        let a := algebraMap K L (r j)
        rw [show σ (p j) - p j = (σ (p j) - a) + (a - p j) by ring]
        exact (hu _ _).trans (max_le (hσ σ j) ((v.map_sub _ _).trans_le (h j)))
  · intro K L _ _ _ _ _ v hu hi x y h
    let E := IntermediateField.adjoin K ({y} : Set L)
    change x ∈ E
    rw [← IsGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have hy := (IntermediateField.mem_fixingSubgroup_iff E σ).mp hσ y
      (IntermediateField.mem_adjoin_simple_self K y)
    by_contra hn
    have hv : v (σ x - y) = v (y - x) := by
      rw [v.map_sub y x]
      simpa only [map_sub, hy] using hi σ (x - y)
    have H := hu (σ x - y) (y - x)
    rw [sub_add_sub_cancel, hv, max_self] at H
    exact (not_lt_of_ge H) (h σ hn)
  · intro K L _ _ _ _ _ v x
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    constructor
    · intro h e he σ
      simpa [h σ] using he
    · intro h σ
      by_contra hn
      have hp : 0 < v (σ x - x) :=
        lt_of_le_of_ne (v.nonneg _) (Ne.symm (fun he => hn ((v.map_sub_eq_zero_iff _ _).mp he)))
      exact (lt_irrefl _) (h _ hp σ)
