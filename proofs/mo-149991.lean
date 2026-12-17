import OMAStatements.S_mo_149991
import Mathlib

open OMA.S_mo_149991

namespace OMA.P_mo_149991

lemma sumUpTo_eq (F : Nat → Nat) (n : Nat) :
    sumUpTo F n = ∑ k ∈ Finset.range (n + 1), F k := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => rw [sumUpTo, ih, Finset.sum_range_succ _ (n + 1)]

lemma sumUpToZ_eq (F : Nat → Int) (n : Nat) :
    sumUpToZ F n = ∑ k ∈ Finset.range (n + 1), F k := by
  induction n with
  | zero => simp [sumUpToZ]
  | succ n ih => rw [sumUpToZ, ih, Finset.sum_range_succ _ (n + 1)]

lemma hasse_mul (p : Nat) (f : Nat → Nat) (n : Nat) :
    mulSeries p (hasseQ p) f n = f n % p := by
  unfold mulSeries
  rw [sumUpTo_eq, Finset.sum_eq_single 0]
  · simp only [hasseQ, if_true, Nat.sub_zero]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, one_mul]
  · intro b _ hb
    simp [hasseQ, hb]
  · intro h
    simp at h

def Qf (A H : Nat → Int) (u : Int) : Nat → Int
  | m => u * (H (m + 1) -
      ∑ j ∈ Finset.range m, if h : j < m then A (m + 1 - j) * Qf A H u j else 0)
decreasing_by all_goals (simp_wf; omega)

lemma Qf_eq (A H : Nat → Int) (u : Int) (m : Nat) :
    Qf A H u m = u * (H (m + 1) - ∑ j ∈ Finset.range m, A (m + 1 - j) * Qf A H u j) := by
  conv_lhs => rw [Qf]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  simp [hj]

lemma conv_succ (A Q : Nat → Int) (m : Nat) :
    ∑ k ∈ Finset.range (m + 1 + 1), A k * Q (m + 1 - k) =
      A 0 * Q (m + 1) + A 1 * Q m + ∑ j ∈ Finset.range m, A (m + 1 - j) * Q j := by
  have hS : ∑ j ∈ Finset.range m, A (m + 1 - j) * Q j =
      ∑ k ∈ Finset.range m, A (k + 1 + 1) * Q (m + 1 - (k + 1 + 1)) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have e1 : m + 1 - (m - 1 - k) = k + 1 + 1 := by omega
    have e2 : m + 1 - (k + 1 + 1) = m - 1 - k := by omega
    simp only [e1, e2]
  rw [hS, Finset.sum_range_succ', Finset.sum_range_succ']
  have e3 : m + 1 - (0 + 1) = m := by omega
  simp only [e3, Nat.sub_zero, zero_add]
  ring

end OMA.P_mo_149991

open OMA.P_mo_149991 in
theorem OMA.solution : type_of% @OMA.S_mo_149991.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp f n
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold Up Vp
      simp [Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp]
    · exact hasse_mul p f n
    · unfold Up
      rw [hasse_mul]
      simp
    · unfold thetaOp Vp
      split_ifs with h
      · rw [Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod]
      · simp
    · unfold Up thetaOp
      simp [Nat.mul_assoc, Nat.mul_mod_right]
  · intro p hp f g n
    unfold Up mulSeries
    rw [Nat.mod_mod, sumUpTo_eq, sumUpTo_eq]
    have key : ∑ k ∈ Finset.range (p * n + 1), f k * Vp p g (p * n - k) =
        ∑ j ∈ Finset.range (n + 1), f (p * j) * (g (n - j) % p) := by
      calc ∑ k ∈ Finset.range (p * n + 1), f k * Vp p g (p * n - k)
          = ∑ k ∈ (Finset.range (n + 1)).image (fun j => p * j),
              f k * Vp p g (p * n - k) := by
            symm
            apply Finset.sum_subset
            · intro k hk
              simp only [Finset.mem_image, Finset.mem_range] at hk
              obtain ⟨j, hj, rfl⟩ := hk
              have : p * j ≤ p * n := Nat.mul_le_mul_left p (by omega)
              simp only [Finset.mem_range]
              omega
            · intro k hk hk'
              simp only [Finset.mem_range] at hk
              unfold Vp
              split_ifs with h
              · exfalso
                apply hk'
                have hd : p ∣ p * n - k := Nat.dvd_of_mod_eq_zero h
                have hpk : p ∣ k := by
                  have := Nat.dvd_sub (dvd_mul_right p n) hd
                  rwa [Nat.sub_sub_self (by omega)] at this
                simp only [Finset.mem_image, Finset.mem_range]
                refine ⟨k / p, ?_, Nat.mul_div_cancel' hpk⟩
                have : k / p ≤ n := Nat.div_le_of_le_mul (by omega)
                omega
              · simp
        _ = ∑ j ∈ Finset.range (n + 1), f (p * j) * Vp p g (p * n - p * j) := by
            apply Finset.sum_image
            intro x _ y _ h
            exact Nat.eq_of_mul_eq_mul_left hp h
        _ = ∑ j ∈ Finset.range (n + 1), f (p * j) * (g (n - j) % p) := by
            apply Finset.sum_congr rfl
            intro j _
            unfold Vp
            rw [← Nat.mul_sub, Nat.mul_mod_right, if_pos rfl, Nat.mul_div_cancel_left _ hp]
    rw [key, ← ZMod.natCast_eq_natCast_iff']
    simp [Nat.cast_sum, Nat.cast_mul]
  · intro p hp f df n
    have h : Up p (mulSeries p (hasseQ p) f) n = Up p f n := by
      unfold Up
      rw [hasse_mul]
      simp
    rw [h]
  · intro p hp A H hA0 hunit
    constructor
    · rintro ⟨Q, hQ⟩
      rw [← hQ 0]
      simp [mulSeriesZ, sumUpToZ, Int.mul_emod, hA0]
    · intro hH0
      obtain ⟨u, hu⟩ := hunit
      refine ⟨Qf A H u, ?_⟩
      intro n
      cases n with
      | zero =>
        rw [hH0]
        simp [mulSeriesZ, sumUpToZ, Int.mul_emod, hA0]
      | succ m =>
        unfold mulSeriesZ
        rw [sumUpToZ_eq, conv_succ, Qf_eq A H u m]
        obtain ⟨a, ha⟩ : (p : Int) ∣ A 0 := Int.dvd_of_emod_eq_zero hA0
        have hu' : Int.ModEq (p : Int) (u * A 1) 1 := hu
        obtain ⟨b, hb⟩ : (p : Int) ∣ 1 - u * A 1 := hu'.dvd
        set S := ∑ j ∈ Finset.range m, A (m + 1 - j) * Qf A H u j
        show Int.ModEq (p : Int) _ (H (m + 1))
        apply Int.modEq_iff_dvd.mpr
        refine ⟨b * (H (m + 1) - S) - a * Qf A H u (m + 1), ?_⟩
        linear_combination (H (m + 1) - S) * hb - Qf A H u (m + 1) * ha
