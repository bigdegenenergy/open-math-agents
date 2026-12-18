import OMAReductions.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R3
import Mathlib

/-! The homogeneous constant-coefficient case of the Lam–Litt implication. -/

-- Credit: @bigdegenenergy
open LamLitt PowerSeries

private lemma factorial_coeff_eq {f : PowerSeries ℚ} {a : ℚ}
    (h : derivative ℚ f = C a * f) (j : ℕ) :
    (j.factorial : ℚ) * coeff j f = coeff 0 f * a ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hc := congrArg (fun s : PowerSeries ℚ => coeff j s) h
    change coeff j (derivative ℚ f) = coeff j (C a * f) at hc
    rw [coeff_derivative, coeff_C_mul] at hc
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((j + 1 : ℕ) : ℚ), mul_assoc]
    calc
      _ = (j.factorial : ℚ) * (a * coeff j f) := by
        congr 1
        simpa [mul_comm, Nat.cast_succ] using hc
      _ = ((j.factorial : ℚ) * coeff j f) * a := by ring
      _ = _ := by rw [ih, pow_succ, mul_assoc]

private lemma den_mul_coprime {p : ℕ} {x y : ℚ}
    (hx : Nat.Coprime x.den p) (hy : Nat.Coprime y.den p) :
    Nat.Coprime (x * y).den p :=
  (hx.mul_left hy).coprime_dvd_left (Rat.mul_den_dvd _ _)

private lemma den_pow_coprime {p : ℕ} {x : ℚ} (hx : Nat.Coprime x.den p) (k : ℕ) :
    Nat.Coprime (x ^ k).den p := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; exact den_mul_coprime ih hx

private lemma den_inv_coprime {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : x ≠ 0)
    (hlt : x.num.natAbs < p) : Nat.Coprime (x⁻¹).den p := by
  rw [Rat.den_inv_of_ne_zero hx]
  exact (hp.coprime_iff_not_dvd.mpr fun hd =>
    (Nat.not_le_of_gt hlt) (Nat.le_of_dvd (Int.natAbs_pos.mpr (by
      intro hzero
      exact hx (Rat.zero_of_num_zero hzero))) hd)).symm

private lemma large_prime_bound {ω : Nat.Primes → ℤ} (hω : omegaSuperlinear ω) :
    ∃ B : ℕ, ∀ p : Nat.Primes, B ≤ (p : ℕ) → ((p : ℕ) : ℤ) ≤ ω p := by
  have he : ∀ᶠ p : Nat.Primes in Filter.comap (fun p : Nat.Primes => (p : ℕ)) Filter.atTop,
      (1 : ℝ) ≤ (ω p : ℝ) / (p : ℕ) := hω.eventually_ge_atTop 1
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp he)
  refine ⟨B, fun p hp => ?_⟩
  have hpos : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.property.pos
  have hh := (le_div_iff₀ hpos).mp (hB (p : ℕ) hp p rfl)
  rw [one_mul] at hh
  exact_mod_cast hh

private lemma scalar_or_initial_zero {f : PowerSeries ℚ} {a : ℚ} {ω : Nat.Primes → ℤ}
    (h : derivative ℚ f = C a * f) (hω : omegaSuperlinear ω)
    (hint : omegaIntegral ω (PowerSeries.coeff · f)) : a = 0 ∨ coeff 0 f = 0 := by
  by_contra! hne
  obtain ⟨B, hB⟩ := large_prime_bound hω
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes
    (max B (max a.num.natAbs (coeff 0 f).num.natAbs + 1))
  have ha : a.num.natAbs < p := by omega
  have hf : (coeff 0 f).num.natAbs < p := by omega
  have hc := hint ⟨p, hp⟩ p (hB ⟨p, hp⟩ (le_trans (le_max_left _ _) hpB))
  have ht : Nat.Coprime (coeff p f * ((coeff 0 f)⁻¹ * (a⁻¹)^p)).den p :=
    den_mul_coprime hc (den_mul_coprime (den_inv_coprime hp hne.2 hf)
      (den_pow_coprime (den_inv_coprime hp hne.1 ha) p))
  have heq : coeff p f * ((coeff 0 f)⁻¹ * (a⁻¹)^p) = (p.factorial : ℚ)⁻¹ := by
    have hcne : coeff p f ≠ 0 := by
      intro hz
      have hprod := factorial_coeff_eq h p
      rw [hz, mul_zero] at hprod
      exact (mul_ne_zero hne.2 (pow_ne_zero p hne.1)) hprod.symm
    rw [inv_pow, ← mul_inv, ← factorial_coeff_eq h p, mul_inv, ← mul_assoc,
      mul_comm (coeff p f), mul_assoc, mul_inv_cancel₀ hcne, mul_one]
  rw [heq, Rat.inv_natCast_den_of_pos (Nat.factorial_pos p)] at ht
  exact (hp.coprime_iff_not_dvd.mp ht.symm) (Nat.dvd_factorial hp.pos le_rfl)

private lemma mem_adjoin_own_den (x : ℚ) : x ∈ ℤAdjoinInvNat x.den := by
  have hgen : (1 / (x.den : ℚ)) ∈ ℤAdjoinInvNat x.den :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  have hnum : (x.num : ℚ) ∈ ℤAdjoinInvNat x.den := by
    simpa [algebraMap_int_eq] using (ℤAdjoinInvNat x.den).algebraMap_mem x.num
  convert (ℤAdjoinInvNat x.den).mul_mem hnum hgen using 1
  rw [← div_eq_mul_one_div, Rat.num_div_den]

theorem OMA.solution : OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R3.H1 := by
  intro f a ω h hω hint
  have hz := scalar_or_initial_zero h hω hint
  refine ⟨(coeff 0 f).den, ?_⟩
  intro j
  cases j with
  | zero => exact mem_adjoin_own_den _
  | succ j =>
    have he := factorial_coeff_eq h (j + 1)
    have hr : coeff 0 f * a ^ (j + 1) = 0 := by
      rcases hz with ha | hf
      · simp [ha]
      · simp [hf]
    rw [hr] at he
    have hfac : ((j + 1).factorial : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_ne_zero (j + 1))
    rw [(mul_eq_zero.mp he).resolve_left hfac]
    exact (ℤAdjoinInvNat (coeff 0 f).den).zero_mem
