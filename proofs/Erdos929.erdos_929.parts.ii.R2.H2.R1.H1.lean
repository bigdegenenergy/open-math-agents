import OMAReductions.R_Erdos929_erdos_929_parts_ii_R2_H2_R1
import Mathlib

/-!
Boundary gaps of the units modulo `primorial x`.

A prime `p > x` does not divide `primorial x`, so `p` and `primorial x - p` are units.
* If `a ≤ k`, Bertrand's postulate at `max a x` gives a prime `p` with `a < p < b`.
* If `primorial x ≤ b + k`, Bertrand's postulate at `max (primorial x - b) x` gives a prime `p`
  whose reflection `primorial x - p` lies strictly between `a` and `b`.
For `x = 1` the period is `primorial 1 = 1`, so `b - a ≤ 1`.
-/

theorem OMA.solution : OMA.R_Erdos929_erdos_929_parts_ii_R2_H2_R1.H1 := by
  intro x k a b hx hk ha hb hgap hend
  rw [Finset.mem_Icc] at ha
  rw [Finset.mem_Ioc] at hb
  by_contra hcon
  push_neg at hcon
  -- every prime above `x` is a unit modulo `primorial x`
  have cop : ∀ p : ℕ, p.Prime → x < p → Nat.Coprime p (primorial x) := by
    intro p hp hxp
    rw [Nat.Prime.coprime_iff_not_dvd hp, hp.dvd_primorial_iff]
    omega
  -- the case `x = 1`: the period is `1`
  rcases Nat.lt_or_ge x 2 with hx1 | hx2
  · have h1 : x = 1 := by omega
    subst h1
    rw [primorial_one] at ha hb
    omega
  have hP : 0 < primorial x := primorial_pos x
  rcases hend with hak | hbk
  · -- a unit just above `a`
    obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (max a x) (by omega)
    have hpa : a < p := lt_of_le_of_lt (le_max_left _ _) hlo
    have hpx : x < p := lt_of_le_of_lt (le_max_right _ _) hlo
    have hcase : p ≤ 2 * a ∨ p ≤ 2 * x := by
      rcases le_total a x with h | h
      · right; rwa [max_eq_right h] at hhi
      · left; rwa [max_eq_left h] at hhi
    exact hgap p (Finset.mem_Ioo.mpr ⟨hpa, by omega⟩) (cop p hp hpx)
  · -- a unit just below `b`, reflected from a prime above `primorial x - b`
    obtain ⟨p, hp, hlo, hhi⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (max (primorial x - b) x) (by omega)
    have hpd : primorial x - b < p := lt_of_le_of_lt (le_max_left _ _) hlo
    have hpx : x < p := lt_of_le_of_lt (le_max_right _ _) hlo
    have hp2x : p ≠ 2 * x := by
      intro h
      rcases hp.eq_one_or_self_of_dvd 2 ⟨x, h⟩ with h2 | h2 <;> omega
    have hcase : p ≤ 2 * (primorial x - b) ∨ p ≤ 2 * x := by
      rcases le_total (primorial x - b) x with h | h
      · right; rwa [max_eq_right h] at hhi
      · left; rwa [max_eq_left h] at hhi
    have hpP : p ≤ primorial x := by omega
    refine hgap (primorial x - p) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) ?_
    rw [Nat.coprime_self_sub_left hpP]
    exact cop p hp hpx
