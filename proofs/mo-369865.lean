import OMAStatements.S_mo_369865

open OMA.S_mo_369865
open Finset Filter

namespace OMA.P_mo_369865

lemma weighted (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ Icc 1 n, |a d| ≤ C * Real.sqrt n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, ∑ d ∈ Icc 1 n, |a d| / (d : ℝ) ≤ D := by
  let S (n : ℕ) := ∑ d ∈ Icc 1 n, |a d|
  let T (n : ℕ) := ∑ d ∈ Icc 1 n, |a d| / (d : ℝ)
  let p (i : ℕ) := 1 / ((i : ℝ) + 1) ^ (3/2 : ℝ)
  have hp : Summable p := by
    have h' := (Real.summable_one_div_nat_add_rpow 1 (3/2)).mpr (by norm_num)
    convert h' using 1
    ext i
    dsimp [p]
    rw [abs_of_nonneg (by positivity)]
  have hs (n : ℕ) : S (n+1) = S n + |a (n+1)| := by
    exact sum_Icc_succ_top (by omega) _
  have ht (n : ℕ) : T (n+1) = T n + |a (n+1)| / ((n+1 : ℕ) : ℝ) := by
    exact sum_Icc_succ_top (by omega) _
  have hi (n : ℕ) : T n ≤ S n / ((n : ℝ)+1) + C * ∑ i ∈ range n, p i := by
    induction n with
    | zero => simp [S, T]
    | succ n ih =>
      rw [ht, sum_range_succ, Nat.cast_succ, hs]
      have hu : 0 < (n : ℝ)+1 := by positivity
      have hv : 0 < (n : ℝ)+1+1 := by positivity
      have hsq := Real.sq_sqrt hu.le
      have hsp : 0 < Real.sqrt ((n : ℝ)+1) := Real.sqrt_pos.2 hu
      have he : ((n : ℝ)+1) ^ (3/2 : ℝ) = ((n : ℝ)+1) * Real.sqrt ((n : ℝ)+1) := by
        rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hu, Real.rpow_one, ← Real.sqrt_eq_rpow]
      have hm : S n + |a (n+1)| ≤ C * Real.sqrt ((n : ℝ)+1) := by
        rw [← hs, ← Nat.cast_succ]
        exact h _ (by omega)
      have hq : (1 / ((n : ℝ)+1) - 1 / ((n : ℝ)+1+1)) ≥ 0 := by
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hu (by linarith))
      have hterm : Real.sqrt ((n : ℝ)+1) * (1 / ((n : ℝ)+1) - 1 / ((n : ℝ)+1+1)) ≤ p n := by
        dsimp [p]
        rw [he]
        field_simp
        nlinarith
      have hmul := (mul_le_mul_of_nonneg_right hm hq).trans
        (show C * Real.sqrt ((n : ℝ)+1) * (1 / ((n : ℝ)+1) - 1 / ((n : ℝ)+1+1)) ≤ C * p n by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hterm hC)
      push_cast
      linarith [show S n / ((n : ℝ)+1) = S n * (1 / ((n : ℝ)+1)) by ring,
        show |a (n+1)| / ((n : ℝ)+1) = |a (n+1)| * (1 / ((n : ℝ)+1)) by ring,
        show (S n + |a (n+1)|) / ((n : ℝ)+1+1) =
          (S n + |a (n+1)|) * (1 / ((n : ℝ)+1+1)) by ring]
  refine ⟨C + C * ∑' i, p i, by positivity, fun n => (hi n).trans ?_⟩
  have hsbound : S n / ((n : ℝ)+1) ≤ C := by
    by_cases hn : n = 0
    · simp [hn, S, hC]
    · apply (div_le_iff₀ (by positivity)).2
      refine (h n (by omega)).trans (mul_le_mul_of_nonneg_left ?_ hC)
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩
  exact add_le_add hsbound (mul_le_mul_of_nonneg_left (hp.sum_le_tsum _ (fun i _ => by positivity)) hC)

end OMA.P_mo_369865

open OMA.P_mo_369865

theorem OMA.solution : type_of% @OMA.S_mo_369865.main := by
  intro c hc
  constructor
  · intro a F ha hF hb
    obtain ⟨C, hC⟩ := ha
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hb
    have hC0 : 0 ≤ C := by simpa using (abs_nonneg (a 1)).trans (by simpa using hC 1 (by decide))
    obtain ⟨D, hD, hd⟩ := weighted a C hC0 hC
    let L := max 0 A / (Real.log 2) ^ c + max 0 B
    have hL : 0 ≤ L := by positivity
    have hlin (t : ℝ) (ht : 1 ≤ t) : |F t| ≤ L * t := by
      by_cases ht2 : 2 ≤ t
      · calc
          |F t| ≤ A * t / Real.log t ^ c := hA t ht2
          _ ≤ max 0 A * t / Real.log 2 ^ c := by
            have hlt : 0 < Real.log t := Real.log_pos (by linarith)
            calc
              _ ≤ max 0 A * t / Real.log t ^ c := by gcongr; exact le_max_right _ _
              _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
                (Real.rpow_le_rpow (by positivity) (Real.log_le_log (by norm_num) ht2) (by linarith))
          _ ≤ L * t := by
            dsimp [L]
            rw [add_mul, show max 0 A * t / Real.log 2 ^ c = max 0 A / Real.log 2 ^ c * t by ring]
            exact le_add_of_nonneg_right (by positivity)
      · have := hB t ht (lt_of_not_ge ht2)
        calc
          |F t| ≤ max 0 B := this.trans (le_max_right _ _)
          _ ≤ L * t := by
            have hLB : max 0 B ≤ L := by dsimp [L]; exact le_add_of_nonneg_left (by positivity)
            nlinarith
    have hevent := (isLittleO_log_rpow_rpow_atTop c (s := (1/4 : ℝ)) (by norm_num)).bound (show (0:ℝ) < 1 by norm_num)
    obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hevent
    refine ⟨max 0 A * (4:ℝ)^c * D + L*C, max X 16, ?_⟩
    intro x hx
    have hx16 : 16 ≤ x := (le_max_right _ _).trans hx
    have hx0 : 0 < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hpow : Real.log x ^ c ≤ x ^ (1/4 : ℝ) := by
      have hh := hX x ((le_max_left _ _).trans hx)
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ Real.log x ^ c), Real.norm_of_nonneg (by positivity : 0 ≤ x ^ (1/4 : ℝ)), one_mul] at hh
      exact hh
    have hquarter : 2 ≤ x ^ (1/4 : ℝ) := by
      have hh := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 2^ (4:ℝ)) (show (2:ℝ)^(4:ℝ) ≤ x by norm_num [Real.rpow_natCast] at *; exact hx16) (show (0:ℝ) ≤ 1/4 by norm_num)
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), show (4:ℝ)*(1/4)=1 by norm_num, Real.rpow_one] at hh
      exact hh
    let M := max 0 A * (4:ℝ)^c * x / Real.log x ^ c
    have hM : 0 ≤ M := by positivity
    have hpw (d : ℕ) (hdm : d ∈ Icc 1 ⌊x⌋₊) : |F (x / d)| ≤ M / d + L * x ^ (1/4 : ℝ) := by
      have dd : 0 < (d : ℝ) := by exact_mod_cast (mem_Icc.mp hdm).1
      have dx : (d : ℝ) ≤ x := (Nat.cast_le.mpr (mem_Icc.mp hdm).2).trans (Nat.floor_le hx0.le)
      have ht : 1 ≤ x / (d : ℝ) := (le_div_iff₀ dd).2 (by simpa)
      by_cases hbig : x ^ (1/4 : ℝ) ≤ x / (d : ℝ)
      · have ht2 := hquarter.trans hbig
        have hlt : 0 < Real.log (x / (d : ℝ)) := Real.log_pos (by linarith)
        have hl := Real.log_le_log (by positivity : 0 < x ^ (1/4 : ℝ)) hbig
        rw [Real.log_rpow hx0] at hl
        have hden : ((1/4 : ℝ) * Real.log x) ^ c ≤ Real.log (x / d) ^ c :=
          Real.rpow_le_rpow (by positivity) hl (by linarith)
        have hdenpos : 0 < ((1/4 : ℝ) * Real.log x) ^ c := by positivity
        calc
          |F (x / d)| ≤ A * (x / d) / Real.log (x / d) ^ c := hA _ ht2
          _ ≤ max 0 A * (x / d) / ((1/4 : ℝ) * Real.log x) ^ c := by
            calc
              _ ≤ max 0 A * (x / d) / Real.log (x / d) ^ c := by
                gcongr
                exact le_max_right _ _
              _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hdenpos hden
          _ = M / d := by
            dsimp [M]
            rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/4) hlog.le, Real.div_rpow (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 4), Real.one_rpow]
            field_simp
            <;> ring
          _ ≤ _ := le_add_of_nonneg_right (by positivity)
      · exact (hlin _ ht).trans ((mul_le_mul_of_nonneg_left (le_of_not_ge hbig) hL).trans (le_add_of_nonneg_left (by positivity)))
    have hsum : ∑ d ∈ Icc 1 ⌊x⌋₊, |a d| ≤ C * Real.sqrt x := by
      apply (hC _ _).trans
      · gcongr
        exact Nat.floor_le hx0.le
      · exact (Nat.le_floor_iff (by linarith : 0 ≤ x)).2 (by norm_num; linarith)
    calc
      |∑ d ∈ Icc 1 ⌊x⌋₊, a d * F (x / d)| ≤ ∑ d ∈ Icc 1 ⌊x⌋₊, |a d * F (x / d)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Icc 1 ⌊x⌋₊, |a d| * (M / d + L * x ^ (1/4 : ℝ)) := by
        apply sum_le_sum
        intro d hm
        rw [abs_mul]
        gcongr
        exact hpw d hm
      _ = M * (∑ d ∈ Icc 1 ⌊x⌋₊, |a d| / d) + (L * x ^ (1/4 : ℝ)) * (∑ d ∈ Icc 1 ⌊x⌋₊, |a d|) := by
        simp_rw [mul_add, sum_add_distrib, mul_sum]
        congr 1 <;> apply sum_congr rfl <;> intro d hd <;> ring
      _ ≤ M * D + (L * x ^ (1/4 : ℝ)) * (C * Real.sqrt x) := by gcongr; exact hd _
      _ ≤ (max 0 A * 4^c * D + L*C) * x / Real.log x ^ c := by
        have htail : x ^ (1/4 : ℝ) * Real.sqrt x * Real.log x ^ c ≤ x := by
          calc
            _ ≤ x ^ (1/4 : ℝ) * Real.sqrt x * x ^ (1/4 : ℝ) := by gcongr
            _ = x := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
        have ht := mul_le_mul_of_nonneg_left htail (show 0 ≤ L*C by positivity)
        apply (le_div_iff₀ (by positivity)).2
        dsimp [M]
        field_simp
        nlinarith
  · refine ⟨fun d => if d = 1 then 1 else 0, fun t => if 2 ≤ t then t / Real.log t ^ c else 0, ?_, ?_, ?_, ?_⟩
    · refine ⟨1, fun N hN => ?_⟩
      rw [sum_eq_single 1]
      · simpa using hN
      · intro b hb hne
        simp [hne]
      · simp [hN]
    · refine ⟨1, fun N hN => ?_⟩
      have hlog : 0 < Real.log N := Real.log_pos (by linarith)
      simp [hN, abs_of_nonneg (by positivity : 0 ≤ N / Real.log N ^ c)]
    · exact ⟨0, fun N hN hN' => by simp [not_le.mpr hN']⟩
    · intro x hx
      rw [sum_eq_single 1]
      · simp [hx]
      · intro b hb hne
        simp [hne]
      · have hh : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ x)).2 (by norm_num; linarith)
        simp [hh]
