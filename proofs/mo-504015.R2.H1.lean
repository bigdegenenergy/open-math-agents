import OMAReductions.R_mo_504015_R2
import Mathlib

-- Credit: @bigdegenenergy for the quadratic reciprocity argument.
theorem OMA.solution : OMA.R_mo_504015_R2.H1 := by
  intro q hq hq4 hp
  let p : ℕ := 2 * q + 1
  change p.Prime at hp
  change orderOf (q : ZMod p) = 2 * q
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hq2 := hq.two_le
  have hp4 : p % 4 = 3 := by dsimp [p]; omega
  have hc : ((p : ℤ) : ZMod q) = 1 := by
    push_cast
    simp [p, Nat.cast_add, Nat.cast_mul]
  have hs : legendreSym q p = 1 := by
    calc
      legendreSym q p = legendreSym q 1 := by
        unfold legendreSym
        rw [hc, Int.cast_one]
      _ = 1 := legendreSym.at_one q
  have hns : ¬ IsSquare (q : ZMod p) := by
    apply (legendreSym.eq_neg_one_iff' p).mp
    rw [legendreSym.quadratic_reciprocity_three_mod_four hq4 hp4, hs]
  have hz : ∀ n : ℕ, n < p → (n : ZMod p) = 0 → n = 0 := by
    intro n hn he
    simpa only [ZMod.val_natCast_of_lt hn, ZMod.val_zero] using congrArg ZMod.val he
  have h0 : (q : ZMod p) ≠ 0 := fun he => hq.ne_zero (hz q (by dsimp [p]; omega) he)
  have hnq : (q : ZMod p) ^ q ≠ 1 := by
    intro he
    apply hns
    apply (ZMod.euler_criterion p h0).2
    have hh : p / 2 = q := by dsimp [p]; omega
    rwa [hh]
  have hn2 : (q : ZMod p) ^ 2 ≠ 1 := by
    intro he
    have hh : (q : ZMod p) ^ 2 = (1 : ZMod p) ^ 2 := by simpa only [one_pow] using he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h | h
    · have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (show q < p by dsimp [p]; omega), ZMod.val_one] at hv
      omega
    · have hv : ((q + 1 : ℕ) : ZMod p) = 0 := by simp [h]
      have hn := hz (q + 1) (by dsimp [p]; omega) hv
      omega
  have hd := ZMod.orderOf_dvd_card_sub_one h0
  have hp' : p - 1 = 2 * q := by simp [p]
  rw [hp'] at hd
  obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl
  · have hdq : orderOf (q : ZMod p) ∣ q := by simpa [hab] using hb
    exact (hnq (orderOf_dvd_iff_pow_eq_one.mp hdq)).elim
  · rcases (Nat.dvd_prime hq).mp hb with rfl | rfl
    · have hd2 : orderOf (q : ZMod p) ∣ 2 := by simp [hab]
      exact (hn2 (orderOf_dvd_iff_pow_eq_one.mp hd2)).elim
    · exact hab
