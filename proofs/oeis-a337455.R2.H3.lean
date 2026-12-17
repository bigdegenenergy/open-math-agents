import OMAReductions.R_oeis_a337455_R2
import Mathlib

namespace OMA.P_oeis_a337455_R2_H3

open Finset

/-- `h / φ h` is the product of `p / (p - 1)` over the prime factors. -/
private lemma ratio_eq (h : ℕ) (hh : 0 < h) :
    (h : ℝ) / (Nat.totient h : ℝ) =
      ∏ p ∈ h.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have key := Nat.totient_mul_prod_primeFactors h
  have hcast : ((Nat.totient h : ℝ) * ∏ p ∈ h.primeFactors, (p : ℝ)) =
      (h : ℝ) * ∏ p ∈ h.primeFactors, ((p : ℝ) - 1) := by
    have hc := congrArg (fun m : ℕ => (m : ℝ)) key
    simp only [Nat.cast_mul, Nat.cast_prod] at hc
    rw [hc]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hphi : (0 : ℝ) < Nat.totient h := by exact_mod_cast Nat.totient_pos.mpr hh
  have hpm : (0 : ℝ) < ∏ p ∈ h.primeFactors, ((p : ℝ) - 1) := by
    refine prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  rw [prod_div_distrib, div_eq_div_iff hphi.ne' hpm.ne']
  linarith [hcast]

/-- `p / (p - 1) ≤ (1 + 1/p)^2` for `p ≥ 2`. -/
private lemma local_le (p : ℝ) (hp : 2 ≤ p) : p / (p - 1) ≤ (1 + 1 / p) ^ 2 := by
  have h1 : 0 < p - 1 := by linarith
  have h0 : 0 < p := by linarith
  rw [div_le_iff₀ h1]
  have e : (1 + 1 / p) ^ 2 * (p - 1) = p + (p ^ 2 - p - 1) / p ^ 2 := by
    field_simp
    ring
  rw [e]
  have : 0 ≤ (p ^ 2 - p - 1) / p ^ 2 := by
    apply div_nonneg _ (by positivity)
    nlinarith
  linarith

/-- The product over prime factors of `1 + 1/p` is at most `σ(h)/h`. -/
private lemma prod_le_sigma (h : ℕ) (hh : 0 < h) :
    ∏ p ∈ h.primeFactors, (1 + 1 / (p : ℝ)) ≤ ∑ d ∈ h.divisors, 1 / (d : ℝ) := by
  rw [prod_one_add]
  have hterm : ∀ T ∈ h.primeFactors.powerset,
      ∏ p ∈ T, (1 / (p : ℝ)) = 1 / ((∏ p ∈ T, p : ℕ) : ℝ) := by
    intro T _
    rw [Nat.cast_prod, prod_div_distrib, prod_const_one]
  rw [sum_congr rfl hterm]
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (h.primeFactors.powerset : Set (Finset ℕ)) := by
    intro S hS T hT hST
    have hS' : ∀ p ∈ S, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors ((mem_powerset.mp (mem_coe.mp hS)) hp)
    have hT' : ∀ p ∈ T, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors ((mem_powerset.mp (mem_coe.mp hT)) hp)
    have := congrArg Nat.primeFactors hST
    simp only at this
    rwa [Nat.primeFactors_prod hS', Nat.primeFactors_prod hT'] at this
  rw [← sum_image (f := fun m : ℕ => 1 / (m : ℝ)) hinj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro m hm
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hm
    rw [Nat.mem_divisors]
    refine ⟨?_, hh.ne'⟩
    exact (prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hT)).trans (Nat.prod_primeFactors_dvd h)
  · intro m _ _
    positivity

/-- `h / φ h ≤ (σ(h)/h)^2`. -/
private lemma ratio_le (h : ℕ) (hh : 0 < h) :
    (h : ℝ) / (Nat.totient h : ℝ) ≤ (∑ d ∈ h.divisors, 1 / (d : ℝ)) ^ 2 := by
  rw [ratio_eq h hh]
  calc ∏ p ∈ h.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))
      ≤ ∏ p ∈ h.primeFactors, (1 + 1 / (p : ℝ)) ^ 2 := by
        apply prod_le_prod
        · intro p hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          apply div_nonneg <;> linarith
        · intro p hp
          exact local_le p (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
    _ = (∏ p ∈ h.primeFactors, (1 + 1 / (p : ℝ))) ^ 2 := prod_pow _ _ _
    _ ≤ (∑ d ∈ h.divisors, 1 / (d : ℝ)) ^ 2 := by
        apply pow_le_pow_left₀ (prod_nonneg fun p _ => by positivity) (prod_le_sigma h hh)

/-- `σ(h)/h ≥ 1`. -/
private lemma one_le_sigma (h : ℕ) (hh : 0 < h) : 1 ≤ ∑ d ∈ h.divisors, 1 / (d : ℝ) := by
  have h1 : (1 : ℕ) ∈ h.divisors := Nat.mem_divisors.mpr ⟨one_dvd h, hh.ne'⟩
  have := single_le_sum (f := fun d : ℕ => 1 / (d : ℝ)) (fun d _ => by positivity) h1
  simpa using this

/-- The divisor sum written over a fixed range. -/
private lemma sigma_range (t h : ℕ) (hh : h ∈ Icc 1 t) :
    ∑ d ∈ h.divisors, 1 / (d : ℝ) =
      ∑ d ∈ Icc 1 t, (if d ∣ h then 1 / (d : ℝ) else 0) := by
  rw [← sum_filter]
  congr 1
  ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  have := mem_Icc.mp hh
  constructor
  · rintro ⟨hd, -⟩
    refine ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans this.2⟩, hd⟩
  · rintro ⟨-, hd⟩
    exact ⟨hd, by omega⟩

/-- The count of common multiples, weighted. -/
private lemma count_bound (M : ℕ) (hM : 0 < M) (t : ℕ) (v : Fin M → ℕ) :
    (((Icc 1 t).filter (fun h => ∀ i, v i ∣ h)).card : ℝ) *
        ∏ i, ((v i : ℝ) ^ ((M : ℝ)⁻¹)) ≤ t := by
  set c : ℝ := (((Icc 1 t).filter (fun h => ∀ i, v i ∣ h)).card : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hci : ∀ i, c * (v i : ℝ) ≤ t := by
    intro i
    have hsub : ((Icc 1 t).filter (fun h => ∀ i, v i ∣ h)) ⊆ (Ioc 0 t).filter (fun h => v i ∣ h) := by
      intro h hh
      simp only [mem_filter, mem_Icc, mem_Ioc] at hh ⊢
      exact ⟨⟨by omega, hh.1.2⟩, hh.2 i⟩
    have hcard := card_le_card hsub
    rw [Nat.Ioc_filter_dvd_card_eq_div] at hcard
    have : c ≤ ((t / v i : ℕ) : ℝ) := by simp only [c]; exact_mod_cast hcard
    have hdiv : ((t / v i : ℕ) : ℝ) * (v i : ℝ) ≤ t := by
      exact_mod_cast Nat.div_mul_le_self t (v i)
    have hvpos : (0 : ℝ) ≤ v i := by positivity
    nlinarith
  have hw : ∀ i, ((v i : ℝ) ^ ((M : ℝ)⁻¹)) ^ M = v i := fun i =>
    Real.rpow_inv_natCast_pow (by positivity) hM.ne'
  have hpow : (c * ∏ i, ((v i : ℝ) ^ ((M : ℝ)⁻¹))) ^ M ≤ (t : ℝ) ^ M := by
    rw [mul_pow, ← prod_pow, prod_congr rfl (fun i _ => hw i)]
    have : c ^ M * ∏ i, (v i : ℝ) = ∏ i : Fin M, (c * (v i : ℝ)) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [this]
    calc ∏ i : Fin M, (c * (v i : ℝ)) ≤ ∏ _i : Fin M, (t : ℝ) :=
          prod_le_prod (fun i _ => by positivity) (fun i _ => hci i)
      _ = (t : ℝ) ^ M := by rw [prod_const, card_univ, Fintype.card_fin]
  have hnn : 0 ≤ c * ∏ i, ((v i : ℝ) ^ ((M : ℝ)⁻¹)) :=
    mul_nonneg hc0 (prod_nonneg fun i _ => by positivity)
  exact (pow_le_pow_iff_left₀ hnn (by positivity) hM.ne').mp hpow

/-- The p-series weight. -/
private noncomputable def f (M : ℕ) (j : ℕ) : ℝ := 1 / (j : ℝ) * ((j : ℝ) ^ ((M : ℝ)⁻¹))⁻¹

private lemma f_nonneg (M j : ℕ) : 0 ≤ f M j := by unfold f; positivity

private lemma f_summable (M : ℕ) (hM : 0 < M) : Summable (f M) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-1 - (M : ℝ)⁻¹)) := by
    apply Real.summable_nat_rpow.mpr
    have : 0 < (M : ℝ)⁻¹ := by positivity
    linarith
  refine hs.congr fun j => ?_
  unfold f
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [Nat.cast_zero, div_zero, zero_mul]
    rw [Real.zero_rpow]
    have : 0 < (M : ℝ)⁻¹ := by positivity
    linarith
  · have hjr : (0 : ℝ) < j := by exact_mod_cast hj
    rw [Real.rpow_sub hjr, Real.rpow_neg_one]
    ring

/-- Bounded mean of `(σ(h)/h)^M`. -/
private lemma sigma_mean (M : ℕ) (hM : 0 < M) (t : ℕ) :
    ∑ h ∈ Icc 1 t, (∑ d ∈ h.divisors, 1 / (d : ℝ)) ^ M ≤ (∑' j, f M j) ^ M * t := by
  classical
  set D := Icc 1 t
  have step1 : ∀ h ∈ D, (∑ d ∈ h.divisors, 1 / (d : ℝ)) ^ M =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin M => D),
        ∏ i, (if v i ∣ h then 1 / (v i : ℝ) else 0) := by
    intro h hh
    rw [sigma_range t h hh, ← Fin.prod_const, prod_univ_sum]
  rw [sum_congr rfl step1, sum_comm]
  have step2 : ∀ v ∈ Fintype.piFinset (fun _ : Fin M => D),
      ∑ h ∈ D, ∏ i, (if v i ∣ h then 1 / (v i : ℝ) else 0) ≤ t * ∏ i, f M (v i) := by
    intro v hv
    have hv1 : ∀ i, 1 ≤ v i := fun i => (mem_Icc.mp (Fintype.mem_piFinset.mp hv i)).1
    have e : ∀ h ∈ D, ∏ i, (if v i ∣ h then 1 / (v i : ℝ) else 0) =
        if (∀ i, v i ∣ h) then ∏ i, 1 / (v i : ℝ) else 0 := by
      intro h _
      split_ifs with hall
      · exact prod_congr rfl fun i _ => if_pos (hall i)
      · simp only [not_forall] at hall
        obtain ⟨i, hi⟩ := hall
        exact prod_eq_zero (mem_univ i) (if_neg hi)
    rw [sum_congr rfl e, ← sum_filter, sum_const, nsmul_eq_mul]
    have hcb := count_bound M hM t v
    have hf : ∏ i, f M (v i) = (∏ i, 1 / (v i : ℝ)) * (∏ i, ((v i : ℝ) ^ ((M : ℝ)⁻¹)))⁻¹ := by
      unfold f
      rw [prod_mul_distrib, prod_inv_distrib]
    rw [hf]
    have hP : 0 < ∏ i, ((v i : ℝ) ^ ((M : ℝ)⁻¹)) := prod_pos fun i _ => by
      have : (0 : ℝ) < v i := by exact_mod_cast hv1 i
      positivity
    have hQ : 0 ≤ ∏ i, 1 / (v i : ℝ) := prod_nonneg fun i _ => by positivity
    set c : ℝ := (((Icc 1 t).filter (fun h => ∀ i, v i ∣ h)).card : ℝ)
    set P := ∏ i, ((v i : ℝ) ^ ((M : ℝ)⁻¹))
    set Q := ∏ i, 1 / (v i : ℝ)
    have hc : c ≤ t * P⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hP]
      exact hcb
    calc c * Q ≤ (t * P⁻¹) * Q := mul_le_mul_of_nonneg_right hc hQ
      _ = t * (Q * P⁻¹) := by ring
  refine (sum_le_sum step2).trans ?_
  rw [← mul_sum, ← prod_univ_sum (fun _ : Fin M => D) (fun _ j => f M j), Fin.prod_const, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (sum_nonneg fun j _ => f_nonneg M j)
  exact (f_summable M hM).sum_le_tsum _ (fun j _ => f_nonneg M j)

end OMA.P_oeis_a337455_R2_H3

theorem OMA.solution : OMA.R_oeis_a337455_R2.H3 := by
  intro K
  set M := 2 * K + 2 with hMdef
  have hM : 0 < M := by omega
  set Z := (∑' j, OMA.P_oeis_a337455_R2_H3.f M j) ^ M
  refine ⟨⌈Z⌉₊ + 1, fun t => ?_⟩
  have hreal : ∀ h ∈ Finset.Icc 1 t,
      ((⌈((h : ℝ) / Nat.totient h) ^ K⌉₊ : ℕ) : ℝ) ≤
        (∑ d ∈ h.divisors, 1 / (d : ℝ)) ^ M + 1 := by
    intro h hh
    have hpos : 0 < h := (Finset.mem_Icc.mp hh).1
    have hr0 : 0 ≤ (h : ℝ) / Nat.totient h := by positivity
    have hceil := Nat.ceil_lt_add_one (pow_nonneg hr0 K)
    have hs1 := OMA.P_oeis_a337455_R2_H3.one_le_sigma h hpos
    have hrl := OMA.P_oeis_a337455_R2_H3.ratio_le h hpos
    have h1 : ((h : ℝ) / Nat.totient h) ^ K ≤ ((∑ d ∈ h.divisors, 1 / (d : ℝ)) ^ 2) ^ K :=
      pow_le_pow_left₀ hr0 hrl K
    have h2 : ((∑ d ∈ h.divisors, 1 / (d : ℝ)) ^ 2) ^ K ≤ (∑ d ∈ h.divisors, 1 / (d : ℝ)) ^ M := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hs1 (by omega)
    linarith
  have hsum : (((∑ h ∈ Finset.Icc 1 t, ⌈((h : ℝ) / Nat.totient h) ^ K⌉₊ : ℕ)) : ℝ) ≤
      ((⌈Z⌉₊ + 1 : ℕ) : ℝ) * t := by
    push_cast
    calc ∑ h ∈ Finset.Icc 1 t, ((⌈((h : ℝ) / Nat.totient h) ^ K⌉₊ : ℕ) : ℝ)
        ≤ ∑ h ∈ Finset.Icc 1 t, ((∑ d ∈ h.divisors, 1 / (d : ℝ)) ^ M + 1) :=
          Finset.sum_le_sum hreal
      _ = ∑ h ∈ Finset.Icc 1 t, (∑ d ∈ h.divisors, 1 / (d : ℝ)) ^ M + t := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ Z * t + t := by
          have := OMA.P_oeis_a337455_R2_H3.sigma_mean M hM t
          linarith
      _ ≤ ((⌈Z⌉₊ : ℝ) + 1) * t := by
          have := Nat.le_ceil Z
          have ht : (0 : ℝ) ≤ t := by positivity
          nlinarith
  exact_mod_cast hsum
