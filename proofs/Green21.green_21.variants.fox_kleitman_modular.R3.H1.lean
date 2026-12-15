import OMAReductions.R_Green21_green_21_variants_fox_kleitman_modular_R3
import Mathlib.Algebra.Field.ZMod

/- Credit: @bigdegenenergy -/

open Finset

/-- Each colour forces the sum of the representatives to lie strictly between
    two consecutive multiples of the modulus. -/
theorem OMA.solution : OMA.R_Green21_green_21_variants_fox_kleitman_modular_R3.H1 := by
  intro k p hk hp hkp
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let col : (ZMod p)ˣ → Fin k := fun u =>
    ⟨k * (u : ZMod p).val / p, (Nat.div_lt_iff_lt_mul hp.pos).2
      (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (u : ZMod p)) hk)⟩
  refine ⟨col, ?_⟩
  intro x hmono hzero
  let i₀ : Fin k := ⟨0, hk⟩
  let q : ℕ := (col (x i₀)).val
  let v : Fin k → ℕ := fun i => (x i : ZMod p).val
  have hq (i : Fin k) : k * v i / p = q := congrArg Fin.val (hmono i i₀)
  have hlo (i : Fin k) : q * p < k * v i := by
    apply lt_of_le_of_ne
    · rw [← hq i]
      exact Nat.div_mul_le_self _ _
    · intro heq
      have hcast := congrArg (fun n : ℕ => (n : ZMod p)) heq
      have hz : (k : ZMod p) * (x i : ZMod p) = 0 := by
        simpa only [Nat.cast_mul, ZMod.natCast_self, mul_zero, v, ZMod.natCast_zmod_val]
          using hcast.symm
      exact mul_ne_zero hkp (Units.ne_zero _) hz
  have hhi (i : Fin k) : k * v i < (q + 1) * p := by
    apply (Nat.div_lt_iff_lt_mul hp.pos).1
    rw [hq i]
    exact Nat.lt_succ_self q
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨i₀, mem_univ _⟩
  have hsumlo : q * p < ∑ i, v i := by
    have h := sum_lt_sum_of_nonempty hne (fun i _ => hlo i)
    rw [← mul_sum univ v k] at h
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact (mul_lt_mul_iff_of_pos_left hk).1 h
  have hsumhi : ∑ i, v i < (q + 1) * p := by
    have h := sum_lt_sum_of_nonempty hne (fun i _ => hhi i)
    rw [← mul_sum univ v k] at h
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact (mul_lt_mul_iff_of_pos_left hk).1 h
  have hcast : ((∑ i, v i : ℕ) : ZMod p) = 0 := by
    simpa only [Nat.cast_sum, v, ZMod.natCast_zmod_val] using hzero
  obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff (∑ i, v i) p).1 hcast
  rw [hm, mul_comm p m] at hsumlo hsumhi
  have hmq := (mul_lt_mul_iff_of_pos_right hp.pos).1 hsumlo
  have hqm := (mul_lt_mul_iff_of_pos_right hp.pos).1 hsumhi
  omega
