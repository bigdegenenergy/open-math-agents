import OMAStatements.S_mo_468945
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_468945

namespace OMA.P_mo_468945

noncomputable def E (j : ℤ) (t : ℝ) : ℂ := Complex.exp (Complex.I * j * t)

theorem E_add (i j : ℤ) (t : ℝ) : E (i + j) t = E i t * E j t := by
  unfold E
  rw [Int.cast_add, mul_add, add_mul, Complex.exp_add]

theorem add_mem (n : ℕ) {i j : ℤ} (hi : i ∈ symIcc n) (hj : j ∈ symIcc n) :
    i + j ∈ symIcc (2 * n) := by
  simp only [symIcc, Finset.mem_Icc, Nat.cast_mul, Nat.cast_ofNat] at *
  omega

theorem neg_mem (n : ℕ) {i : ℤ} (hi : i ∈ symIcc n) : -i ∈ symIcc n := by
  simp only [symIcc, Finset.mem_Icc] at *
  omega

theorem collect (n : ℕ) (F : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℂ) :
    (∑ J ∈ symIcc (2 * n), ∑ L ∈ symIcc (2 * n),
      ∑ i ∈ symIcc n, ∑ j ∈ symIcc n, ∑ u ∈ symIcc n, ∑ v ∈ symIcc n,
        if i + j = J ∧ u + v = L then F i j u v J L else 0) =
    ∑ i ∈ symIcc n, ∑ j ∈ symIcc n, ∑ u ∈ symIcc n, ∑ v ∈ symIcc n,
      F i j u v (i + j) (u + v) := by
  let s := symIcc n
  let r := symIcc (2 * n)
  let q := s ×ˢ (s ×ˢ (s ×ˢ s))
  let G (p : ℤ × ℤ) (x : ℤ × ℤ × ℤ × ℤ) :=
    if (x.1 + x.2.1, x.2.2.1 + x.2.2.2) = p
    then F x.1 x.2.1 x.2.2.1 x.2.2.2 p.1 p.2 else 0
  calc
    _ = ∑ p ∈ r ×ˢ r, ∑ x ∈ q, G p x := by
      simp only [q, s, r, Finset.sum_product, G, Prod.mk.injEq]
    _ = ∑ x ∈ q, ∑ p ∈ r ×ˢ r, G p x := Finset.sum_comm
    _ = ∑ x ∈ q, F x.1 x.2.1 x.2.2.1 x.2.2.2
          (x.1 + x.2.1) (x.2.2.1 + x.2.2.2) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [q, Finset.mem_product] at hx
      have hp : (x.1 + x.2.1, x.2.2.1 + x.2.2.2) ∈ r ×ˢ r :=
        Finset.mem_product.mpr ⟨add_mem n hx.1 hx.2.1, add_mem n hx.2.2.1 hx.2.2.2⟩
      simp only [G, Finset.sum_ite_eq, if_pos hp]
    _ = _ := by simp only [q, s, Finset.sum_product]

theorem slice (a : ℤ → ℤ → ℤ → ℂ) (b : ℤ → ℤ → ℂ) (n : ℕ) (J k : ℤ) :
    coeffC a b n J k 0 =
      ∑ i ∈ symIcc n, ∑ u ∈ symIcc n,
        if J - i ∈ symIcc n then a i k u * b (J - i) (-u) else 0 := by
  unfold coeffC
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  have h (j : ℤ) :
      (∑ v ∈ symIcc n, if i + j = J ∧ u + v = 0 then a i k u * b j v else 0) =
      if j = J - i then a i k u * b j (-u) else 0 := by
    have hj : i + j = J ↔ j = J - i := by omega
    have hv (v : ℤ) : u + v = 0 ↔ v = -u := by omega
    by_cases hji : i + j = J
    · rw [if_pos (hj.mp hji)]
      simp only [hji, hv, true_and, Finset.sum_ite_eq', if_pos (neg_mem n hu)]
    · rw [if_neg (mt hj.mpr hji)]
      simp only [hji, false_and, if_false, Finset.sum_const_zero]
  simp_rw [h]
  exact Finset.sum_ite_eq' _ _ _

end OMA.P_mo_468945

open OMA.P_mo_468945

theorem OMA.solution : type_of% @OMA.S_mo_468945.main := by
  intro a b n
  refine ⟨?_, slice a b n⟩
  intro t₁ t₂ t₃
  let s := symIcc n
  let r := symIcc (2 * n)
  let F (k i j u v J L : ℤ) :=
    (a i k u * b j v) * (E J t₁ * E k t₂ * E L t₃)
  let H (k i j u v : ℤ) := F k i j u v (i + j) (u + v)
  change polyA a n t₁ t₂ t₃ * polyB b n t₁ t₃ =
    ∑ J ∈ r, ∑ k ∈ s, ∑ L ∈ r, coeffC a b n J k L * (E J t₁ * E k t₂ * E L t₃)
  calc
    _ = ∑ i ∈ s, ∑ k ∈ s, ∑ u ∈ s, ∑ j ∈ s, ∑ v ∈ s, H k i j u v := by
      unfold polyA polyB
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun v _ => ?_
      simp only [H, F, E_add]
      change (a i k u * (E i t₁ * E k t₂ * E u t₃)) *
        (b j v * (E j t₁ * E v t₃)) =
        a i k u * b j v * (E i t₁ * E j t₁ * E k t₂ * (E u t₃ * E v t₃))
      ac_rfl
    _ = ∑ k ∈ s, ∑ i ∈ s, ∑ j ∈ s, ∑ u ∈ s, ∑ v ∈ s, H k i j u v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_comm
    _ = ∑ k ∈ s, ∑ J ∈ r, ∑ L ∈ r,
        ∑ i ∈ s, ∑ j ∈ s, ∑ u ∈ s, ∑ v ∈ s,
          if i + j = J ∧ u + v = L then F k i j u v J L else 0 := by
      exact Finset.sum_congr rfl fun k _ => (collect n (F k)).symm
    _ = _ := by
      rw [Finset.sum_comm]
      unfold coeffC
      simp only [Finset.sum_mul, ite_mul, zero_mul, F, s]
