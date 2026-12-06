import OMAStatements.S_mo_161705

open OMA.S_mo_161705
open scoped Polynomial

namespace OMA.P_mo_161705

theorem xpow_dvd (n : ℕ) : (Polynomial.X : ℤ[X]) ^ n ∣ cyclotomicProduct n := by
  induction n with
  | zero => simp [cyclotomicProduct]
  | succ n ih =>
    have h : (Polynomial.X : ℤ[X]) ∣ (1 + Polynomial.X) ^ (n + 1) - 1 := by
      have hh := sub_dvd_pow_sub_pow (1 + Polynomial.X : ℤ[X]) 1 (n + 1)
      have he : (1 + Polynomial.X : ℤ[X]) - 1 = Polynomial.X := by ring
      rwa [he, one_pow] at hh
    rw [cyclotomicProduct, pow_succ]
    exact mul_dvd_mul ih h

theorem reduce_mk (f : habiroRing) {n m : ℕ} (h : n ≤ m) (p : ℤ[X])
    (hp : Ideal.Quotient.mk (cyclotomicIdeal m) p = f.val m) :
    Ideal.Quotient.mk (cyclotomicIdeal n) p = f.val n := by
  have hh := f.property m n h
  rw [← hp] at hh
  exact hh

theorem representative_difference (f : habiroRing) {n m : ℕ} (h : n ≤ m)
    (p : ℤ[X]) (hp : Ideal.Quotient.mk (cyclotomicIdeal m) p = f.val m) :
    cyclotomicProduct n ∣ Quotient.out (f.val n) - p := by
  apply Ideal.mem_span_singleton.mp
  change Quotient.out (f.val n) - p ∈ cyclotomicIdeal n
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
  rw [Ideal.Quotient.mk_out, reduce_mk f h p hp]

theorem eval_product {A : Type} [CommRing A] (ζ : A) (n : ℕ)
    (hn : 0 < n) (hz : ζ ^ n = 1) :
    (cyclotomicProduct n).eval₂ (Int.castRingHom A) (ζ - 1) = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [cyclotomicProduct, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
      Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X]
    have he : 1 + (ζ - 1) = ζ := by ring
    rw [he, hz, sub_self, mul_zero]

theorem coeff_zero_mul {R : Type} [CommRing R] (g : PowerSeries R) :
    PowerSeries.coeff 0 ((1 + PowerSeries.X) * g) = PowerSeries.coeff 0 g := by
  rw [add_mul, one_mul, map_add]
  have h := PowerSeries.coeff_X_pow_mul' g 1 0
  simp only [pow_one] at h
  rw [h]
  simp

theorem coeff_succ_mul {R : Type} [CommRing R] (g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n+1) ((1 + PowerSeries.X) * g) =
      PowerSeries.coeff (n+1) g + PowerSeries.coeff n g := by
  rw [add_mul, one_mul, map_add]
  simpa only [pow_one] using congrArg (PowerSeries.coeff (n+1) g + ·)
    (PowerSeries.coeff_X_pow_mul g 1 n)

theorem int_no_log (g : PowerSeries ℤ) : ¬ IsLog g := by
  intro h
  have h0 := congrArg (PowerSeries.coeff 0) h.2
  have h1 := congrArg (PowerSeries.coeff 1) h.2
  rw [coeff_zero_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_one] at h0
  rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_mul,
    PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, PowerSeries.coeff_one] at h1
  norm_num at h0 h1
  omega

theorem rat_deriv (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.derivative ℚ rationalLog) = (-1 : ℚ)^n := by
  rw [PowerSeries.coeff_derivative]
  simp only [rationalLog, PowerSeries.coeff_mk, Nat.add_one_ne_zero, if_false,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have h : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp

theorem rat_log : IsLog rationalLog := by
  constructor
  · simp [rationalLog, PowerSeries.constantCoeff_mk]
  · apply PowerSeries.ext
    intro n
    cases n with
    | zero => rw [coeff_zero_mul, rat_deriv]; simp
    | succ n =>
      rw [coeff_succ_mul, rat_deriv, rat_deriv, PowerSeries.coeff_one, pow_succ]
      simp

theorem rat_unique (f : PowerSeries ℚ) (h : IsLog f) : f = rationalLog := by
  apply PowerSeries.derivative.ext
  · have hu : IsUnit (1 + PowerSeries.X : PowerSeries ℚ) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp
    exact hu.mul_left_cancel (h.2.trans rat_log.2.symm)
  · exact h.1.trans rat_log.1.symm

end OMA.P_mo_161705

open OMA.P_mo_161705

theorem OMA.solution : type_of% @OMA.S_mo_161705.main := by
  refine ⟨?_, ?_, ?_, rat_log, rat_unique⟩
  · intro f n m p h hp
    have hd := (xpow_dvd (n+1)).trans (representative_difference f h p hp)
    obtain ⟨r, hr⟩ := hd
    have hc := congrArg (fun q : ℤ[X] => q.coeff n) hr
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', if_neg (by omega)] at hc
    rw [taylorAtOne, PowerSeries.coeff_mk]
    exact sub_eq_zero.mp hc
  · intro f A _ ζ n m p hn h hz hp
    obtain ⟨r, hr⟩ := representative_difference f h p hp
    have he := congrArg (fun q : ℤ[X] => q.eval₂ (Int.castRingHom A) (ζ-1)) hr
    change (Quotient.out (f.val n) - p).eval₂ _ _ = (cyclotomicProduct n * r).eval₂ _ _ at he
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, eval_product ζ n hn hz, zero_mul] at he
    exact sub_eq_zero.mp he
  · rintro ⟨f, hf⟩
    exact int_no_log _ hf
