import OMAStatements.S_mo_107947
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

open OMA.S_mo_107947

namespace OMA.P_mo_107947

lemma alpha_def (d e f : ℕ) :
    alpha d e f = 1 / (d : ℝ) + 1 / (e : ℝ) + 1 / (f : ℝ) - 1 := rfl

lemma sorted_bound {d e f : ℕ} (hd : 0 < d) (hde : d ≤ e) (hef : e ≤ f)
    (h : 1 / (d : ℝ) + 1 / (e : ℝ) + 1 / (f : ℝ) < 1) :
    1 / (d : ℝ) + 1 / (e : ℝ) + 1 / (f : ℝ) ≤ 41 / 42 := by
  have he : 0 < e := lt_of_lt_of_le hd hde
  have hf : 0 < f := lt_of_lt_of_le he hef
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hfR : (0 : ℝ) < f := by exact_mod_cast hf
  have hfpos : 0 < 1 / (f : ℝ) := one_div_pos.mpr hfR
  have hepos : 0 < 1 / (e : ℝ) := one_div_pos.mpr heR
  have h1 : 1 / (e : ℝ) ≤ 1 / (d : ℝ) :=
    one_div_le_one_div_of_le hdR (by exact_mod_cast hde)
  have h2 : 1 / (f : ℝ) ≤ 1 / (e : ℝ) :=
    one_div_le_one_div_of_le heR (by exact_mod_cast hef)
  rcases Nat.lt_or_ge d 4 with hd4 | hd4
  · have hd123 : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd123 with hd1 | hd2 | hd3
    · have hx : 1 / (d : ℝ) = 1 := by rw [hd1]; norm_num
      linarith
    · have hx : 1 / (d : ℝ) = 1 / 2 := by rw [hd2]; norm_num
      rcases Nat.lt_or_ge e 5 with he5 | he5
      · have he234 : e = 2 ∨ e = 3 ∨ e = 4 := by omega
        rcases he234 with he2 | he3 | he4
        · have hy : 1 / (e : ℝ) = 1 / 2 := by rw [he2]; norm_num
          linarith
        · have hy : 1 / (e : ℝ) = 1 / 3 := by rw [he3]; norm_num
          have hf7 : 7 ≤ f := by
            by_contra hc
            have hf6 : f ≤ 6 := by omega
            have hz : 1 / (6 : ℝ) ≤ 1 / (f : ℝ) :=
              one_div_le_one_div_of_le hfR (by exact_mod_cast hf6)
            linarith
          have hz : 1 / (f : ℝ) ≤ 1 / 7 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hf7)
          linarith
        · have hy : 1 / (e : ℝ) = 1 / 4 := by rw [he4]; norm_num
          have hf5 : 5 ≤ f := by
            by_contra hc
            have hf4 : f ≤ 4 := by omega
            have hz : 1 / (4 : ℝ) ≤ 1 / (f : ℝ) :=
              one_div_le_one_div_of_le hfR (by exact_mod_cast hf4)
            linarith
          have hz : 1 / (f : ℝ) ≤ 1 / 5 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hf5)
          linarith
      · have hy : 1 / (e : ℝ) ≤ 1 / 5 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast he5)
        linarith
    · have hx : 1 / (d : ℝ) = 1 / 3 := by rw [hd3]; norm_num
      rcases Nat.lt_or_ge e 4 with he4 | he4
      · have he3 : e = 3 := by omega
        have hy : 1 / (e : ℝ) = 1 / 3 := by rw [he3]; norm_num
        have hf4 : 4 ≤ f := by
          by_contra hc
          have hf3 : f ≤ 3 := by omega
          have hz : 1 / (3 : ℝ) ≤ 1 / (f : ℝ) :=
            one_div_le_one_div_of_le hfR (by exact_mod_cast hf3)
          linarith
        have hz : 1 / (f : ℝ) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hf4)
        linarith
      · have hy : 1 / (e : ℝ) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast he4)
        linarith
  · have hx : 1 / (d : ℝ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd4)
    linarith

lemma sum_bound {d e f : ℕ} (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h : 1 / (d : ℝ) + 1 / (e : ℝ) + 1 / (f : ℝ) < 1) :
    1 / (d : ℝ) + 1 / (e : ℝ) + 1 / (f : ℝ) ≤ 41 / 42 := by
  rcases le_total d e with h1 | h1 <;> rcases le_total e f with h2 | h2 <;>
    rcases le_total d f with h3 | h3
  · have := sorted_bound hd h1 h2 (by linarith); linarith
  · have := sorted_bound hd h1 h2 (by linarith); linarith
  · have := sorted_bound hd h3 h2 (by linarith); linarith
  · have := sorted_bound hf h3 h1 (by linarith); linarith
  · have := sorted_bound he h1 h3 (by linarith); linarith
  · have := sorted_bound he h2 h3 (by linarith); linarith
  · have := sorted_bound hf h2 h1 (by linarith); linarith
  · have := sorted_bound hf h2 h1 (by linarith); linarith

lemma est_nonneg (C : ℝ) (hC : 0 < C) (d e f k : ℕ) : 0 ≤ estimate C d e f k := by
  unfold estimate
  split_ifs with hc
  · exact mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _)
  · exact le_refl _

lemma est_le (C : ℝ) (hC : 0 < C) (d e f k : ℕ) :
    estimate C d e f k ≤ C * ((10 : ℝ) ^ (-(1 : ℝ) / 546)) ^ (d + e + f + k) := by
  have hrpos : 0 < (10 : ℝ) ^ (-(1 : ℝ) / 546) := Real.rpow_pos_of_pos (by norm_num) _
  unfold estimate
  split_ifs with hc
  · obtain ⟨hd, he, hf, hα, hpow⟩ := hc
    rw [alpha_def] at hα
    have hsum : 1 / (d : ℝ) + 1 / (e : ℝ) + 1 / (f : ℝ) ≤ 41 / 42 :=
      sum_bound hd he hf (by linarith)
    have hα' : alpha d e f ≤ -(1 / 42) := by rw [alpha_def]; linarith
    have hM : max d (max e f) ≤ 4 * k := by
      have h16 : (10 : ℕ) ^ k ≤ 2 ^ (4 * k) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) k
      have h3 := le_trans hpow h16
      exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h3
    have hd4 : d ≤ 4 * k := le_trans (le_max_left _ _) hM
    have he4 : e ≤ 4 * k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
    have hf4 : f ≤ 4 * k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
    have hn : d + e + f + k ≤ 13 * k := by omega
    have hrn : ((10 : ℝ) ^ (-(1 : ℝ) / 546)) ^ (d + e + f + k)
        = (10 : ℝ) ^ (-(1 : ℝ) / 546 * ((d + e + f + k : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [hrn]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hkn : ((d + e + f + k : ℕ) : ℝ) ≤ 13 * (k : ℝ) := by exact_mod_cast hn
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hmul := mul_le_mul_of_nonneg_left hα' hk0
    linarith
  · exact mul_nonneg hC.le (pow_nonneg hrpos.le _)

end OMA.P_mo_107947

open OMA.P_mo_107947

theorem OMA.solution : type_of% @OMA.S_mo_107947.main := by
  intro C hC
  have hr0 : 0 < (10 : ℝ) ^ (-(1 : ℝ) / 546) := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : (10 : ℝ) ^ (-(1 : ℝ) / 546) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  refine ⟨?_, ⟨(10 : ℝ) ^ (-(1 : ℝ) / 546), hr0, hr1, fun d e f k => est_le C hC d e f k⟩, ?_⟩
  · intro hs
    have ht := hs.tendsto_atTop_zero
    have hge : ∀ n : ℕ, 10 * C ≤ 10 * C / (1 - (10 : ℝ) ^ alpha 4 4 (n + 3)) := by
      intro n
      have hα : alpha 4 4 (n + 3) < 0 := by
        rw [alpha_def]
        have h3 : 1 / (((n + 3 : ℕ)) : ℝ) ≤ 1 / 3 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast Nat.le_add_left 3 n)
        have h4 : 1 / (((4 : ℕ)) : ℝ) = 1 / 4 := by norm_num
        rw [h4]
        linarith
      have hlt : (10 : ℝ) ^ alpha 4 4 (n + 3) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hα
      have hpos : 0 < (10 : ℝ) ^ alpha 4 4 (n + 3) := Real.rpow_pos_of_pos (by norm_num) _
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_pos hC hpos]
    have h0 := ge_of_tendsto' ht hge
    linarith
  · have hg : Summable (fun n : ℕ => ((10 : ℝ) ^ (-(1 : ℝ) / 546)) ^ n) :=
      summable_geometric_of_lt_one hr0.le hr1
    have hgn : ∀ n : ℕ, 0 ≤ ((10 : ℝ) ^ (-(1 : ℝ) / 546)) ^ n := fun n => pow_nonneg hr0.le n
    have h2 : Summable (fun p : ℕ × ℕ => ((10 : ℝ) ^ (-(1 : ℝ) / 546)) ^ p.1
        * ((10 : ℝ) ^ (-(1 : ℝ) / 546)) ^ p.2) := hg.mul_of_nonneg hg hgn hgn
    have h3 : Summable (fun p : ℕ × ℕ × ℕ => ((10 : ℝ) ^ (-(1 : ℝ) / 546)) ^ p.1
        * (((10 : ℝ) ^ (-(1 : ℝ) / 546)) ^ p.2.1 * ((10 : ℝ) ^ (-(1 : ℝ) / 546)) ^ p.2.2)) :=
      hg.mul_of_nonneg h2 hgn (fun p => mul_nonneg (hgn _) (hgn _))
    have h4 : Summable (fun p : ℕ × ℕ × ℕ × ℕ => ((10 : ℝ) ^ (-(1 : ℝ) / 546)) ^ p.1
        * (((10 : ℝ) ^ (-(1 : ℝ) / 546)) ^ p.2.1 * (((10 : ℝ) ^ (-(1 : ℝ) / 546)) ^ p.2.2.1
          * ((10 : ℝ) ^ (-(1 : ℝ) / 546)) ^ p.2.2.2))) :=
      hg.mul_of_nonneg h3 hgn (fun p => mul_nonneg (hgn _) (mul_nonneg (hgn _) (hgn _)))
    refine Summable.of_nonneg_of_le ?_ ?_ (h4.mul_left C)
    · intro p
      exact est_nonneg C hC _ _ _ _
    · intro p
      have h5 := est_le C hC p.1 p.2.1 p.2.2.1 p.2.2.2
      have h6 : C * ((10 : ℝ) ^ (-(1 : ℝ) / 546)) ^ (p.1 + p.2.1 + p.2.2.1 + p.2.2.2)
          = C * (((10 : ℝ) ^ (-(1 : ℝ) / 546)) ^ p.1
            * (((10 : ℝ) ^ (-(1 : ℝ) / 546)) ^ p.2.1 * (((10 : ℝ) ^ (-(1 : ℝ) / 546)) ^ p.2.2.1
              * ((10 : ℝ) ^ (-(1 : ℝ) / 546)) ^ p.2.2.2))) := by
        rw [pow_add, pow_add, pow_add]; ring
      linarith
