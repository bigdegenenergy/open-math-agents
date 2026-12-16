import OMAReductions.R_mo_80550_R2
import Mathlib

/- Credit: @bigdegenenergy. The logarithm of the binomial ratio to the
reciprocal-length power is a secant slope of the negative log of Pascal's row. -/

open scoped BigOperators

private lemma binom_pos {n k : ℕ} (hk : k ≤ n) : 0 < (n.choose k : ℝ) := by
  exact_mod_cast Nat.choose_pos hk

private lemma gap_pos {a b : ℕ} (h : a < b) : 0 < (b : ℝ) - a :=
  sub_pos.mpr (by exact_mod_cast h)

private lemma row_step {n k : ℕ} (hk : k < n) :
    -(Real.log (n.choose (k + 1))) - -(Real.log (n.choose k)) =
      Real.log (((k : ℝ) + 1) / ((n : ℝ) - k)) := by
  have h₀ := binom_pos hk.le
  have h₁ := binom_pos (show k + 1 ≤ n by omega)
  have h₂ := gap_pos hk
  have hr : (n.choose k : ℝ) / n.choose (k + 1) = ((k : ℝ) + 1) / ((n : ℝ) - k) := by
    apply (div_eq_div_iff h₁.ne' h₂.ne').2
    rw [← Nat.cast_sub hk.le, ← Nat.cast_one (R := ℝ), ← Nat.cast_add]
    exact_mod_cast (Nat.choose_succ_right_eq n k).symm.trans (mul_comm _ _)
  rw [← hr, Real.log_div h₀.ne' h₁.ne']
  ring

private lemma row_increases (n : ℕ) :
    StrictMonoOn (fun k : ℕ => -(Real.log (n.choose (k + 1))) - -(Real.log (n.choose k)))
      (Set.Iio n) := by
  intro i hi j hj hij
  change i < n at hi
  change j < n at hj
  dsimp only
  rw [row_step hi, row_step hj]
  have hi' := gap_pos hi
  have hj' := gap_pos hj
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  exact (Real.log_lt_log_iff (div_pos (by positivity) hi')
    (div_pos (by positivity) hj')).2
    (div_lt_div₀ (by linarith) (by linarith) (by positivity) hj')

/-- The slope on the whole interval is strictly between those on its two parts. -/
private lemma split_secant {g : ℕ → ℝ} {n a b c : ℕ}
    (hg : StrictMonoOn (fun k : ℕ => g (k + 1) - g k) (Set.Iio n))
    (hab : a < b) (hbc : b < c) (hc : c ≤ n) :
    (g b - g a) / ((b : ℝ) - a) < (g c - g a) / ((c : ℝ) - a) ∧
    (g c - g a) / ((c : ℝ) - a) < (g c - g b) / ((c : ℝ) - b) := by
  have hb : b < n := hbc.trans_le hc
  let t := g (b + 1) - g b
  have hL : (∑ k ∈ Finset.Ico a b, (g (k + 1) - g k)) < ∑ _k ∈ Finset.Ico a b, t := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Ico.mpr hab)
    intro k hk
    have hkb := (Finset.mem_Ico.mp hk).2
    exact hg (hkb.trans hb) hb hkb
  have hR : (∑ _k ∈ Finset.Ico b c, t) ≤ ∑ k ∈ Finset.Ico b c, (g (k + 1) - g k) := by
    apply Finset.sum_le_sum
    intro k hk
    obtain ⟨hbk, hkc⟩ := Finset.mem_Ico.mp hk
    rcases hbk.eq_or_lt with rfl | hbk
    · exact le_rfl
    · exact (hg hb (hkc.trans_le hc) hbk).le
  rw [Finset.sum_Ico_sub g hab.le] at hL
  rw [Finset.sum_Ico_sub g hbc.le] at hR
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hab.le,
    Nat.cast_sub hbc.le] at hL hR
  have h₁ := gap_pos hab
  have h₂ := gap_pos hbc
  have h₃ := gap_pos (hab.trans hbc)
  have h : (g b - g a) / ((b : ℝ) - a) < (g c - g b) / ((c : ℝ) - b) := by
    calc
      (g b - g a) / ((b : ℝ) - a) < t := (div_lt_iff₀ h₁).2 (by rwa [mul_comm])
      _ ≤ (g c - g b) / ((c : ℝ) - b) := (le_div_iff₀ h₂).2 (by rwa [mul_comm])
  have h' := (div_lt_div_iff₀ h₁ h₂).1 h
  exact ⟨(div_lt_div_iff₀ h₁ h₃).2 (by nlinarith only [h']),
    (div_lt_div_iff₀ h₃ h₂).2 (by nlinarith only [h'])⟩

private lemma log_binom_rpow {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    Real.log (((n.choose a : ℝ) / n.choose b) ^ (1 / ((b : ℝ) - a))) =
      (-Real.log (n.choose b) - -Real.log (n.choose a)) / ((b : ℝ) - a) := by
  rw [Real.log_rpow (div_pos (binom_pos ha) (binom_pos hb)),
    Real.log_div (binom_pos ha).ne' (binom_pos hb).ne']
  ring

theorem OMA.solution : OMA.R_mo_80550_R2.H1 := by
  intro n a b c d hab hb hcd hd hac hbd hstrict
  have ha := hab.le.trans hb
  have hc := hcd.le.trans hd
  apply (Real.log_lt_log_iff
    (Real.rpow_pos_of_pos (div_pos (binom_pos ha) (binom_pos hb)) _)
    (Real.rpow_pos_of_pos (div_pos (binom_pos hc) (binom_pos hd)) _)).1
  rw [log_binom_rpow ha hb, log_binom_rpow hc hd]
  have hsec {x y z : ℕ} (hxy : x < y) (hyz : y < z) (hz : z ≤ n) :=
    split_secant (g := fun k => -Real.log (n.choose k)) (row_increases n) hxy hyz hz
  rcases hac.eq_or_lt with rfl | hac'
  · exact (hsec hab (by omega) hd).1
  rcases hbd.eq_or_lt with rfl | hbd'
  · exact (hsec hac' hcd hd).2
  · exact (hsec hab hbd' hd).1.trans (hsec hac' hcd hd).2
