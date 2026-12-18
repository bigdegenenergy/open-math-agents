import OMAReductions.R_mo_515601_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_515601 (InG d)

private theorem sub_inG {f g : ℕ → ℝ} (hf : InG f) (hg : InG g) :
    InG (fun n => f n - g n) := by
  simpa only [sub_eq_add_neg] using InG.add hf (InG.neg hg)

private theorem comp_inG {s : ℕ → ℕ} (hs : InG (fun n => (s n : ℝ)))
    {f : ℕ → ℝ} (hf : InG f) : InG (fun n => f (s n)) := by
  induction hf with
  | const c => exact InG.const c
  | id => exact hs
  | add _ _ hf hg => exact InG.add hf hg
  | mul _ _ hf hg => exact InG.mul hf hg
  | neg _ hg => exact InG.neg hg
  | floor _ hg => exact InG.floor hg
  | inv _ h hg => exact InG.inv hg (fun n => h (s n))

private theorem q10_inG : InG (fun n : ℕ => ((n / 10 : ℕ) : ℝ)) := by
  have hf := InG.floor (InG.mul InG.id (InG.const (1 / 10)))
  convert hf using 1
  funext n
  have h₁ : (n / 10) * 10 ≤ n := by omega
  have h₂ : n < (n / 10 + 1) * 10 := by omega
  have h₁' : ((n / 10 : ℕ) : ℝ) * 10 ≤ (n : ℝ) := by exact_mod_cast h₁
  have h₂' : (n : ℝ) < (((n / 10 : ℕ) : ℝ) + 1) * 10 := by exact_mod_cast h₂
  have hfloor : ⌊(n : ℝ) * (1 / 10)⌋ = ((n / 10 : ℕ) : ℤ) := by
    apply Int.floor_eq_iff.mpr
    simp only [Int.cast_natCast]
    constructor <;> linarith
  rw [hfloor, Int.cast_natCast]

private theorem r10_inG : InG (fun n : ℕ => ((n % 10 : ℕ) : ℝ)) := by
  have hf := sub_inG InG.id (InG.mul (InG.const 10) q10_inG)
  convert hf using 1
  funext n
  apply eq_sub_iff_add_eq.mpr
  exact_mod_cast Nat.mod_add_div n 10

private theorem digitSeven_inG : InG (fun n : ℕ => if n % 10 = 7 then (1 : ℝ) else 0) := by
  have hshift (c : ℕ) : InG (fun n : ℕ => (((n % 10 + c) / 10 : ℕ) : ℝ)) := by
    apply comp_inG (s := fun n => n % 10 + c) _ q10_inG
    simpa only [Nat.cast_add] using InG.add r10_inG (InG.const (c : ℝ))
  convert sub_inG (hshift 3) (hshift 2) using 1
  funext n
  have hr : n % 10 < 10 := Nat.mod_lt _ (by decide)
  by_cases h : n % 10 = 7
  · norm_num [h]
  · have he : (n % 10 + 3) / 10 = (n % 10 + 2) / 10 := by omega
    simp [h, he]

private theorem d_step (n : ℕ) :
    d n = if n % 10 = 7 then d (n / 10) else 10 * d (n / 10) + n % 10 := by
  by_cases hn : n = 0
  · subst n
    simp [d]
  · unfold d
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn]
    by_cases hr : n % 10 = 7 <;> simp [hr, Nat.ofDigits_cons, Nat.add_comm]

/-- Strip off one suffix digit at a time, using a new expression for each fixed width. -/
theorem OMA.solution : OMA.R_mo_515601_R1.H1 := by
  unfold OMA.R_mo_515601_R1.H1
  intro k
  induction k with
  | zero =>
    refine ⟨fun n => (n : ℝ), InG.id, ?_⟩
    intro n hn
    have h : 7 ∉ Nat.digits 10 n := by simpa using hn
    have hh : (Nat.digits 10 n).filter (fun x => x ≠ 7) = Nat.digits 10 n := by
      apply List.filter_eq_self.mpr
      intro x hx
      exact decide_eq_true (fun he => h (he ▸ hx))
    rw [d, hh, Nat.ofDigits_digits]
  | succ k ih =>
    obtain ⟨f, hf, hcorrect⟩ := ih
    let e : ℕ → ℝ := fun n => if n % 10 = 7 then 1 else 0
    have he : InG e := digitSeven_inG
    refine ⟨fun n => e n * f (n / 10) + (1 - e n) * (10 * f (n / 10) + (n % 10 : ℕ)), ?_, ?_⟩
    · have hq := comp_inG q10_inG hf
      exact InG.add (InG.mul he hq)
        (InG.mul (sub_inG (InG.const 1) he)
          (InG.add (InG.mul (InG.const 10) hq) r10_inG))
    · intro n hn
      have hp : 7 ∉ Nat.digits 10 ((n / 10) / 10^k) := by
        simpa only [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm (10 : ℕ) (10^k)] using hn
      dsimp only
      rw [hcorrect _ hp, d_step n]
      by_cases hr : n % 10 = 7 <;> simp [e, hr]
