import OMAStatements.S_mo_153629

open OMA.S_mo_153629
open Real Finset Set Filter intervalIntegral

namespace OMA.P_mo_153629

noncomputable def integrand (t : ℝ) : ℝ := 1 / log t

lemma integrand_pos {t : ℝ} (ht : 2 ≤ t) : 0 < integrand t :=
  div_pos one_pos (log_pos (by linarith))

lemma integrand_cont {x y : ℝ} (hx : 2 ≤ x) : ContinuousOn integrand (Icc x y) :=
  continuousOn_const.div
    (continuousOn_log.mono fun t ht => show t ≠ 0 by linarith [ht.1])
    fun t ht => (log_pos (by linarith [ht.1])).ne'

lemma integrand_int {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable integrand MeasureTheory.volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hxy]
  exact integrand_cont hx

lemma li_add {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    li x + (∫ t in x..y, integrand t) = li y :=
  integral_add_adjacent_intervals (integrand_int le_rfl hx) (integrand_int hx hxy)

lemma li_step (n : ℕ) (hn : 2 ≤ n) : li (n : ℝ) < li ((n+1 : ℕ) : ℝ) := by
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hy : (n : ℝ) < ((n+1 : ℕ) : ℝ) := by norm_num
  have hp := intervalIntegral.integral_pos hy (integrand_cont hx)
    (fun t ht => (integrand_pos (hx.trans ht.1.le)).le)
    ⟨n, ⟨le_rfl, hy.le⟩, integrand_pos hx⟩
  linarith [li_add hx hy.le]

lemma pc_step (n : ℕ) : Nat.primeCounting (n+1) =
    Nat.primeCounting n + if (n+1).Prime then 1 else 0 := by
  rw [← Nat.primesLE_card_eq_primeCounting (n+1), Nat.primesLE_succ]
  split <;> simp [Nat.notMem_primesLE]

lemma diff_eq (a b : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    difference a b n = b + li n - (Nat.primeCounting n : ℝ) := by
  simp [difference, Nat.not_lt.mpr hn]

def event (f : ℕ → ℝ) (n : ℕ) : Prop :=
  Nat.Prime (n+1) ∧ f (n+1) < 0 ∧ (0 < f n ∨ (n+1 = 3 ∧ f 2 = 0 ∧ 0 < f 1))

lemma drops_step (f : ℕ → ℝ) (n : ℕ) [Decidable (event f n)] :
    (drops f (n+1)).card = (drops f n).card + if event f n then 1 else 0 := by
  classical
  unfold drops
  rw [Nat.primesLE_succ]
  by_cases hp : (n+1).Prime
  · rw [if_pos hp, filter_insert]
    split <;> simp_all [event, Nat.notMem_primesLE] <;> grind
  · simp [event, hp]

lemma zero_agree (f : ℕ → ℝ) (n : ℕ) : firstValue f n = 0 ↔ lastValue f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : f (n+1) = 0 <;> by_cases h' : firstValue f n = 0 <;>
      simp_all [firstValue, lastValue]

lemma last_succ (f : ℕ → ℝ) (n : ℕ) :
    lastValue f (n+1) = if f (n+1) = 0 then lastValue f n else f (n+1) := rfl

lemma event_iff (a b : ℝ) (n : ℕ) :
    event (difference a b) n ↔ 0 < lastValue (difference a b) n ∧ difference a b (n+1) < 0 := by
  let f := difference a b
  change event f n ↔ 0 < lastValue f n ∧ f (n+1) < 0
  rcases n with _ | _ | _ | n
  · simp [event, lastValue, Nat.not_prime_one]
  · by_cases h : f 1 = 0 <;> simp [event, Nat.prime_two, lastValue, h, and_comm]
  · by_cases h : f 2 = 0 <;> by_cases h' : f 1 = 0 <;>
      simp [event, Nat.prime_three, lastValue, h, h'] <;> grind
  · change event f (n+3) ↔ 0 < lastValue f (n+3) ∧ f (n+4) < 0
    by_cases hp : (n+4).Prime
    · have hnp : ¬ (n+3).Prime := fun h => by
        rcases hp.eq_two_or_odd with h₁ | h₁ <;>
          rcases h.eq_two_or_odd with h₂ | h₂ <;> omega
      have hs : f (n+2) < f (n+3) := by
        dsimp [f]
        rw [diff_eq a b (n+2) (by omega), diff_eq a b (n+3) (by omega),
          show Nat.primeCounting (n+3) = Nat.primeCounting (n+2) by
            simpa [hnp] using pc_step (n+2)]
        linarith [li_step (n+2) (by omega)]
      by_cases hz : f (n+3) = 0
      · have hn : f (n+2) < 0 := by linarith
        rw [last_succ f (n+2), if_pos hz, last_succ f (n+1), if_neg hn.ne]
        simp [event, hp, hz, not_lt.mpr hn.le, show n+3+1 ≠ 3 by omega]
      · rw [last_succ f (n+2), if_neg hz]
        simp [event, hp, show n+3+1 ≠ 3 by omega, and_comm]
    · have hs : f (n+3) < f (n+4) := by
        dsimp [f]
        rw [diff_eq a b (n+3) (by omega), diff_eq a b (n+4) (by omega),
          show Nat.primeCounting (n+4) = Nat.primeCounting (n+3) by
            simpa [hp] using pc_step (n+3)]
        linarith [li_step (n+3) (by omega)]
      simp only [event, show ¬ Nat.Prime (n+3+1) from hp, false_and, false_iff]
      intro ⟨hl, hn⟩
      have h : f (n+3) < 0 := hs.trans hn
      rw [last_succ f (n+2), if_neg h.ne] at hl
      exact (not_lt_of_ge h.le) hl

lemma balance (a b : ℝ) (C : ℕ) :
    let f := difference a b
    changes f C + posFlag (firstValue f C) = 2 * (drops f C).card + posFlag (lastValue f C) := by
  classical
  intro f
  induction C with
  | zero => simp [changes, firstValue, lastValue, posFlag, drops, Nat.primesLE]
  | succ n ih =>
    have hz := zero_agree f n
    rw [changes, drops_step, event_iff a b n]
    simp only [firstValue, lastValue, posFlag, mul_neg_iff] at *
    by_cases hp : 0 < f (n+1) <;> by_cases hn : f (n+1) < 0 <;>
      by_cases hq : 0 < lastValue f n <;> by_cases hm : lastValue f n < 0 <;> grind

lemma integral_bound {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    (∫ t in x..y, integrand t) ≤ (y-x) / log x := by
  rw [div_eq_mul_inv]
  simpa [intervalIntegral.integral_const, smul_eq_mul] using
    (intervalIntegral.integral_mono_on hxy (integrand_int hx hxy) (intervalIntegrable_const (c := (log x)⁻¹))
      fun t ht => by
        simpa [integrand] using (one_div_le_one_div_of_le (log_pos (by linarith : 1 < x))
          (log_le_log (by linarith : 0 < x) ht.1)))

lemma card_bound (a b : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    let f := difference a b
    let d := (drops f n).card
    (d : ℝ) ≤ li n + 2 ∧ (0 < d → (d : ℝ) ≤ li n + 1 - f n) := by
  classical
  induction n, hn using Nat.le_induction with
  | base =>
    have hzero : (drops (difference a b) 1).card = 0 := by
      simp [drops, show Nat.primesLE 1 = ∅ by decide]
    rw [show (2 : ℕ) = 1+1 by rfl]
    simp only [drops_step, hzero, zero_add, Nat.cast_ofNat, li, integral_same]
    split <;> simp_all [event] <;> grind
  | succ n hn ih =>
    dsimp only at ih ⊢
    rw [drops_step]
    have hx := li_step n hn
    have hpc := pc_step n
    have hprev := diff_eq a b n hn
    have hnext := diff_eq a b (n+1) (by omega)
    by_cases he : event (difference a b) n
    · have hp := he.1
      have hh : 0 ≤ difference a b n := by
        rcases he.2.2 with h | ⟨h, hz, _⟩
        · exact h.le
        · rw [show n = 2 by omega, hz]
      have hneg := he.2.1
      rw [if_pos he]
      rw [if_pos hp] at hpc
      have hpc' : (Nat.primeCounting (n+1) : ℝ) = Nat.primeCounting n + 1 := by exact_mod_cast hpc
      push_cast at hx hnext ⊢
      by_cases hd : 0 < (drops (difference a b) n).card
      · have h := ih.2 hd
        exact ⟨by linarith, fun _ => by linarith⟩
      · have hd' : (drops (difference a b) n).card = 0 := by omega
        have hl : 0 ≤ li (n : ℝ) := by
          exact intervalIntegral.integral_nonneg (by exact_mod_cast hn)
            fun x hx => (integrand_pos hx.1).le
        simp only [hd', Nat.cast_zero]
        exact ⟨by linarith, fun _ => by linarith⟩
    · simp only [he, if_false, add_zero]
      refine ⟨ih.1.trans (by linarith), fun hd => ?_⟩
      have hh := ih.2 hd
      have hm : (Nat.primeCounting n : ℝ) ≤ Nat.primeCounting (n+1) := by
        exact_mod_cast Nat.monotone_primeCounting (Nat.le_succ n)
      linarith

lemma finite_bounds (a b : ℝ) (C : ℕ) :
    let f := difference a b
    changes f C + posFlag (firstValue f C) =
      2 * (drops f C).card + posFlag (lastValue f C) ∧
    changes f C ≤ 2 * Nat.primeCounting C + 1 ∧
    ∀ T : ℝ, 2 ≤ T → T ≤ (C : ℝ) →
      (changes f C : ℝ) ≤ 2 * ((T-2) / log 2 + ((C:ℝ)-T) / log T) + 5 := by
  intro f
  have hb : changes f C + posFlag (firstValue f C) =
      2 * (drops f C).card + posFlag (lastValue f C) := balance a b C
  have hflag : posFlag (lastValue f C) ≤ 1 := by simp [posFlag]; split <;> omega
  have hc : changes f C ≤ 2 * (drops f C).card + 1 := by omega
  have hf := card_filter_le (s := C.primesLE)
    (p := fun p => f p < 0 ∧ (0 < f (p-1) ∨ (p = 3 ∧ f 2 = 0 ∧ 0 < f 1)))
  rw [Nat.primesLE_card_eq_primeCounting] at hf
  change (drops f C).card ≤ _ at hf
  refine ⟨hb, by omega, fun T hT hTC => ?_⟩
  have hn : 2 ≤ C := by exact_mod_cast hT.trans hTC
  have h := (card_bound a b C hn).1
  have hcr : (changes f C : ℝ) ≤ 2 * ((drops f C).card : ℝ) + 1 := by exact_mod_cast hc
  linarith [li_add hT hTC, integral_bound (le_refl (2 : ℝ)) hT,
    integral_bound hT hTC, show li T = ∫ t in (2:ℝ)..T, integrand t from rfl]

lemma asymptotic_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ C : ℕ, N ≤ C → ∀ a b : ℝ,
      (changes (difference a b) C : ℝ) ≤ (2+ε) * C / log C := by
  let r : ℝ := 2 / (2+ε/2)
  have hr : 0 < r := by positivity
  have hr' : r < 1 := (div_lt_one (by linarith)).2 (by linarith)
  let K : ℝ := 2 / log 2 + 5
  have hK : 0 < K := by dsimp [K]; positivity
  have hl := (Asymptotics.isLittleO_iff.mp (isLittleO_log_rpow_atTop (sub_pos.mpr hr'))) (c := ε/2/K)
    (by positivity)
  have ht : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ r :=
    (tendsto_rpow_atTop hr).eventually_ge_atTop 2
  have hlarge : ∀ᶠ x : ℝ in atTop, 2 ≤ x := eventually_ge_atTop 2
  have hnat := tendsto_natCast_atTop_atTop.eventually (hl.and (ht.and hlarge))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnat
  refine ⟨N, fun C hC a b => ?_⟩
  obtain ⟨hh, hT, hx⟩ := hN C hC
  let x : ℝ := C
  change ‖log x‖ ≤ (ε/2/K) * ‖x ^ (1-r)‖ at hh
  change 2 ≤ x at hx
  change 2 ≤ x ^ r at hT
  have hxpos : 0 < x := by linarith
  have hlog : 0 < log x := log_pos (by linarith)
  have hpow : 0 < x ^ r := rpow_pos_of_pos hxpos _
  have hlogT : 0 < log (x ^ r) := log_pos (by linarith)
  have hTx := rpow_le_self_of_one_le (by linarith : 1 ≤ x) hr'.le
  have hf := (finite_bounds a b C).2.2 (x^r) hT hTx
  have hsmall : K * x ^ r ≤ (ε/2) * x / log x := by
    have heq : x ^ (1-r) * x ^ r = x := by rw [← rpow_add hxpos, sub_add_cancel, rpow_one]
    have hnorm : log x ≤ (ε/2/K) * x ^ (1-r) := by
      simpa [Real.norm_eq_abs, abs_of_pos hlog, abs_of_pos (rpow_pos_of_pos hxpos _)] using hh
    apply (le_div_iff₀ hlog).2
    have hh' := mul_le_mul_of_nonneg_right hnorm hpow.le
    rw [mul_assoc, heq] at hh'
    have hhh := mul_le_mul_of_nonneg_right hh' hK.le
    rw [mul_right_comm (ε/2/K), div_mul_cancel₀ _ hK.ne'] at hhh
    linarith only [show K * x ^ r * log x = log x * x ^ r * K by ring, hhh]
  have hmain : 2 * ((x-x^r) / log (x^r)) ≤ (2+ε/2) * x / log x := by
    calc
      _ ≤ 2 * (x / log (x^r)) := by gcongr; linarith
      _ = _ := by rw [log_rpow hxpos]; dsimp [r]; field_simp <;> ring
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hpart : 2 * ((x^r-2)/log 2) + 5 ≤ K * x^r := by
    have hh := div_le_div_of_nonneg_right (show x^r-2 ≤ x^r by linarith) hlog2.le
    dsimp [K]
    linarith [show (2/log 2 + 5) * x^r = 2 * (x^r/log 2) + 5 * x^r by ring]
  calc
    _ ≤ _ := hf
    _ ≤ (ε/2) * x / log x + (2+ε/2) * x / log x := by linarith
    _ = _ := by change _ = (2+ε) * x / log x; ring

end OMA.P_mo_153629

theorem OMA.solution : type_of% @OMA.S_mo_153629.main :=
  ⟨OMA.P_mo_153629.finite_bounds, OMA.P_mo_153629.asymptotic_bound⟩
