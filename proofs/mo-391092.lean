import OMAStatements.S_mo_391092
import Mathlib

open OMA.S_mo_391092

namespace OMA.P_mo_391092

lemma character (p m : ℕ) (χ : ℤ → ℤ)
    (hmul : ∀ x y, χ (x * y) = χ x * χ y)
    (hneg : χ (-1) = -1) (hm : χ m = 1 ∨ χ m = -1) :
    χ (-((p * m * m : ℕ) : ℤ)) = -χ p := by
  push_cast
  rw [show -((p : ℤ) * m * m) = (-1 : ℤ) * (p * m * m) by ring]
  rw [hmul, hmul, hmul, hneg]
  rcases hm with hm | hm <;> rw [hm] <;> ring

lemma normBound (p h D : ℕ) (a b : ℤ) (hp : p.Prime) (hh : 1 ≤ h)
    (he : a * a + (D : ℤ) * (b * b) = 4 * ((p ^ h : ℕ) : ℤ))
    (hnd : ¬((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) :
    b ≠ 0 ∧ D ≤ 4 * p ^ h := by
  have hb : b ≠ 0 := by
    intro hz
    subst b
    simp only [mul_zero, add_zero, Nat.cast_pow] at he
    have hd : (p : ℤ) ∣ a * a := by
      rw [he]
      exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) 4
    have ha := (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd
    exact hnd ⟨ha.elim id id, dvd_zero _⟩
  have hbpos : 0 < b * b := mul_self_pos.mpr hb
  have hbone : 0 ≤ b * b - 1 := by omega
  have hD : (0 : ℤ) ≤ D := by positivity
  have hbound : (D : ℤ) ≤ 4 * ((p ^ h : ℕ) : ℤ) := by
    nlinarith [mul_nonneg hD hbone, mul_self_nonneg a]
  exact ⟨hb, by exact_mod_cast hbound⟩

lemma threshold (T : ℝ) : ∃ X : ℝ, Real.exp 1 < X ∧
    ∀ D : ℝ, X ≤ D → 0 < Real.log D ∧ T ≤ Real.log (Real.log D) := by
  let u := max 1 T
  have hu : (1 : ℝ) ≤ u := le_max_left _ _
  have heu : 1 < Real.exp u := by
    calc
      1 = Real.exp 0 := Real.exp_zero.symm
      _ < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
  refine ⟨Real.exp (Real.exp u), Real.exp_lt_exp.mpr heu, ?_⟩
  intro D hD
  have hlog := Real.log_le_log (Real.exp_pos _) hD
  rw [Real.log_exp] at hlog
  have hlogpos : 0 < Real.log D := lt_of_lt_of_le (Real.exp_pos _) hlog
  have ht := Real.log_le_log (Real.exp_pos u) hlog
  rw [Real.log_exp] at ht
  exact ⟨hlogpos, (le_max_right 1 T).trans ht⟩

lemma decay (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ X : ℝ, Real.exp 1 < X ∧ ∀ D : ℝ, X ≤ D → goldfeldBound c 3 2 D < ε := by
  let u := max 1 (1 - Real.log (ε / c))
  have hu : (1 : ℝ) ≤ u := le_max_left _ _
  have hul : 1 - Real.log (ε / c) ≤ u := le_max_right _ _
  obtain ⟨X, hX, hlarge⟩ := threshold (u ^ 2)
  refine ⟨X, hX, ?_⟩
  intro D hD
  have ht := (hlarge D hD).2
  have hs : u ≤ Real.sqrt (3 * Real.log (Real.log D)) := by
    apply (Real.le_sqrt (by linarith) (by nlinarith [sq_nonneg u])).2
    nlinarith [sq_nonneg u]
  have he : Real.exp (-21 * Real.sqrt (3 * Real.log (Real.log D))) < ε / c := by
    rw [← Real.exp_log (div_pos hε hc)]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hb := (lt_div_iff₀ hc).mp he
  norm_num [goldfeldBound]
  simpa [mul_comm] using hb

lemma growth (c M : ℝ) (hc : 0 < c) :
    ∃ X : ℝ, Real.exp 1 < X ∧ ∀ D : ℝ, X ≤ D → M < goldfeldBound c 3 1 D := by
  obtain ⟨X, hX, hlarge⟩ := threshold (max 5292 (2 * (M / c)))
  refine ⟨X, hX, ?_⟩
  intro D hD
  obtain ⟨hlog, hlargeD⟩ := hlarge D hD
  let t := Real.log (Real.log D)
  have ht : 5292 ≤ t := (le_max_left _ _).trans hlargeD
  have hM : 2 * (M / c) ≤ t := (le_max_right _ _).trans hlargeD
  have hs : Real.sqrt (3 * t) ≤ t / 42 := by
    apply (Real.sqrt_le_left (by linarith)).2
    nlinarith [mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ t - 5292 by linarith)]
  have he := Real.add_one_le_exp (t + -21 * Real.sqrt (3 * t))
  have hb : M < Real.exp (t + -21 * Real.sqrt (3 * t)) * c :=
    (div_lt_iff₀ hc).mp (by linarith)
  rw [Real.exp_add, show Real.exp t = Real.log D from Real.exp_log hlog] at hb
  norm_num [goldfeldBound]
  simpa [t, mul_left_comm, mul_assoc, mul_comm] using hb

end OMA.P_mo_391092

open OMA.P_mo_391092

theorem OMA.solution : type_of% @OMA.S_mo_391092.main := by
  refine ⟨character, ?_, decay, growth, ?_⟩
  · intro p h D a b hp hh _ he hnd
    obtain ⟨hb, hbound⟩ := normBound p h D a b hp hh he hnd
    refine ⟨hb, hbound, ?_⟩
    intro hD
    have hpR : 0 < Real.log (p : ℝ) := hp.log_pos
    have hDR : (4 : ℝ) < D := by exact_mod_cast hD
    have hle : (D : ℝ) ≤ 4 * (p : ℝ) ^ h := by exact_mod_cast hbound
    have hlog := Real.log_le_log (show 0 < (D : ℝ) / 4 by linarith)
      (show (D : ℝ) / 4 ≤ (p : ℝ) ^ h by linarith)
    rw [Real.log_pow] at hlog
    exact (div_le_iff₀ hpR).mpr hlog
  · intro p m n c D_min hp hn hc
    obtain ⟨X, _, hX⟩ := growth c (n : ℝ) hc
    refine ⟨max (4 * p ^ n) ⌈max X D_min⌉₊, ?_⟩
    intro D χ _ hmul hneg hm hsign hgold hnorm
    rcases hsign with hplus | hminus
    · obtain ⟨a, b, he, hnd⟩ := hnorm hplus
      exact (normBound p n D a b hp hn he hnd).2.trans (le_max_left _ _)
    · have hχ := character p m χ hmul hneg hm
      rw [hminus] at hχ
      norm_num at hχ
      by_contra! hh
      have hreal : max X D_min ≤ (D : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hh).le)
      exact (not_lt_of_ge (hX D ((le_max_left _ _).trans hreal)).le)
        (hgold hχ ((le_max_right _ _).trans hreal))
