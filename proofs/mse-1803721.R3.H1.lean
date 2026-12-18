import OMAReductions.R_mse_1803721_R3
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mse_1803721_R3.H1 := by
  intro p hp h
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hd : p ∣ 3 ^ p + 2 ^ p + 1 := by
    apply dvd_trans _ h
    rw [pow_two]
    exact dvd_mul_right p p
  have hz := (ZMod.natCast_eq_zero_iff _ p).2 hd
  push_cast at hz
  rw [ZMod.pow_card, ZMod.pow_card] at hz
  have h6 : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).1 (by
    convert hz using 1 <;> ring)
  have h23 : p ∣ 2 ∨ p ∣ 3 := hp.dvd_mul.mp (show p ∣ 2 * 3 from h6)
  rcases h23 with h2 | h3
  · have he : p = 2 := by
      have := Nat.le_of_dvd (by decide : 0 < 2) h2
      have := hp.two_le
      omega
    subst p
    norm_num at h
  · exact (Nat.prime_three.eq_one_or_self_of_dvd p h3).resolve_left hp.ne_one
