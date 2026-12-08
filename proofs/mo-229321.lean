import OMAStatements.S_mo_229321

open OMA.S_mo_229321
open Finset

namespace OMA.P_mo_229321

lemma psum (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 0 < e) (he' : e < 2*(p-1)) :
    (∑ x : ZMod p, x^e) = if e = p-1 then -1 else 0 := by
  classical
  have hp := (Fact.out : p.Prime).two_le
  rcases lt_trichotomy e (p-1) with h | h | h
  · rw [if_neg h.ne]
    apply FiniteField.sum_pow_lt_card_sub_one
    simpa [ZMod.card] using h
  · subst e
    rw [if_pos rfl]
    have hh : ∀ x : ZMod p, x^(p-1) = if x = 0 then 0 else 1 := by
      intro x
      split_ifs with hx
      · simp [hx, show p-1 ≠ 0 by omega]
      · exact ZMod.pow_card_sub_one_eq_one hx
    simp_rw [hh]
    rw [Finset.sum_ite]
    simp only [Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilter : (univ.filter fun x : ZMod p => ¬x = 0) = univ \ {0} := by
      ext x
      simp
    rw [hfilter, card_sdiff_of_subset (Finset.subset_univ _), card_singleton, card_univ, ZMod.card, Nat.cast_sub (by omega : 1 ≤ p)]
    simp
  · rw [if_neg h.ne']
    calc
      (∑ x : ZMod p, x^e) = ∑ x : ZMod p, x^(e-(p-1)) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x = 0
        · simp [hx, he.ne', show e-(p-1) ≠ 0 by omega]
        · have hh : e = (e-(p-1))+(p-1) := by omega
          conv_lhs => rw [hh, pow_add, ZMod.pow_card_sub_one_eq_one hx, mul_one]
      _ = 0 := by
        apply FiniteField.sum_pow_lt_card_sub_one
        rw [ZMod.card]
        omega

lemma trace_nonzero (p : ℕ) (hp : p.Prime) (hm : p % 4 = 1) : (a p : ZMod p) ≠ 0 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  let k := p / 4
  have hk : 0 < k := by omega
  have hpk : p = 4*k+1 := by omega
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hcount : (Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - xy.1} : ZMod p) =
      ∑ x : ZMod p, ((x^3-x)^(2*k)+1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun x y : ZMod p => y^2=x^3-x)), Fintype.card_sigma, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    have h := quadraticChar_card_sqrts hc (x^3-x)
    rw [Set.toFinset_card] at h
    have hh := congrArg (fun n : ℤ => (n : ZMod p)) h
    push_cast at hh
    rw [quadraticChar_eq_pow_of_char_ne_two' hc, ZMod.card, show p/2=2*k by omega] at hh
    exact hh
  have hsum : ∑ x : ZMod p, (x^3-x)^(2*k) =
      -(((-1 : ZMod p)^k) * (Nat.choose (2*k) k : ZMod p)) := by
    have hfun : ∀ x : ZMod p, (x^3-x)^(2*k) =
        ∑ i ∈ range (2*k+1), ((-1 : ZMod p)^(2*k-i) * (Nat.choose (2*k) i : ZMod p)) * x^(2*k+2*i) := by
      intro x
      rw [show x^3-x=x*(x^2+(-1)) by ring, mul_pow, add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← pow_mul, pow_add]
      ring
    simp_rw [hfun]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_eq_single k]
    · rw [psum p _ (by omega) (by omega), if_pos (by omega), show 2*k-k=k by omega]
      ring
    · intro i hi hik
      rw [Finset.mem_range] at hi
      rw [psum p _ (by omega) (by omega), if_neg (by omega), mul_zero]
    · intro h
      exfalso
      apply h
      simp
      omega
  have hn : (Nat.choose (2*k) k : ZMod p) ≠ 0 := by
    intro hz
    have hh := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.choose_mul_factorial_mul_factorial (show k ≤ 2*k by omega))
    push_cast at hh
    rw [hz, zero_mul, zero_mul] at hh
    exact (Nat.not_le_of_gt (show 2*k < p by omega)) (hp.dvd_factorial.mp ((ZMod.natCast_eq_zero_iff _ _).mp hh.symm))
  unfold a
  push_cast
  rw [ZMod.natCast_self, hcount, Finset.sum_add_distrib, hsum]
  simp [ZMod.card, hn, pow_ne_zero]

lemma normrel (p : ℕ) (hp : p.Prime) (z : ℂ)
    (hz : z^2-(a p : ℂ)*z+(p : ℂ)=0) :
    let w := z / (Real.sqrt p : ℂ)
    w ≠ 0 ∧ (w+w⁻¹)^2 * (p : ℂ) = (a p : ℂ)^2 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hs : (Real.sqrt p : ℂ)^2 = (p : ℂ) := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ p by positivity)
  have hs0 : (Real.sqrt p : ℂ) ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hs
    exact hp0 hs.symm
  have hz0 : z ≠ 0 := by
    intro h
    simp [h, hp0] at hz
  dsimp
  constructor
  · exact div_ne_zero hz0 hs0
  · have hh : (z / (Real.sqrt p : ℂ) + (z / (Real.sqrt p : ℂ))⁻¹) * (Real.sqrt p : ℂ) = (a p : ℂ) := by
      rw [inv_div]
      field_simp
      linear_combination hz + hs
    rw [← hs, ← mul_pow, hh]

end OMA.P_mo_229321

open OMA.P_mo_229321

theorem OMA.solution : type_of% @OMA.S_mo_229321.main := by
  classical
  constructor
  · intro p hp hm n hn z hz h
    obtain ⟨hw, hwrel⟩ := normrel p hp z hz
    let w := z / (Real.sqrt p : ℂ)
    change w^n = 1 at h
    have hi : IsIntegral ℤ w := IsIntegral.of_pow hn (h.symm ▸ isIntegral_one)
    have hi' : IsIntegral ℤ w⁻¹ := IsIntegral.of_pow hn (by rw [inv_pow, h, inv_one]; exact isIntegral_one)
    have hsum := (hi.add hi').pow 2
    change (w+w⁻¹)^2 * (p : ℂ) = (a p : ℂ)^2 at hwrel
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [(eq_div_iff hp0).2 hwrel] at hsum
    have hrat : IsIntegral ℤ ((a p : ℚ)^2 / (p : ℚ)) := by
      apply (isIntegral_algebraMap_iff (R := ℤ) (algebraMap ℚ ℂ).injective).mp
      simpa using hsum
    obtain ⟨j, hj⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hj' : (j : ℤ) * (p : ℤ) = (a p)^2 := by
      exact_mod_cast (eq_div_iff hpq).1 (show (j : ℚ) = (a p : ℚ)^2 / (p : ℚ) from hj)
    letI : Fact p.Prime := ⟨hp⟩
    have hh := congrArg (fun x : ℤ => (x : ZMod p)) hj'
    push_cast at hh
    simp at hh
    exact (pow_ne_zero 2 (trace_nonzero p hp hm)) hh.symm
  · let S := {p : ℕ | p.Prime ∧ p % 4 = 1}
    have hinf : S.Infinite := by
      simpa [S, Nat.ModEq] using Nat.infinite_setOfPred_prime_modEq_one (k := 4) (by decide)
    have hex : ∀ p : ℕ, ∃ z : ℂ, z^2-(a p : ℂ)*z+(p : ℂ)=0 := by
      intro p
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq ((a p : ℂ)^2-4*(p : ℂ)) (n := 2) (by decide)
      refine ⟨((a p : ℂ)+t)/2, ?_⟩
      linear_combination ht / 4
    choose z hz using hex
    let f := fun p : ℕ => z p / (Real.sqrt p : ℂ)
    refine Set.Infinite.mono (s := f '' S) ?_ ?_
    · rintro w ⟨p, hp, rfl⟩
      exact ⟨p, hp.1, hp.2, z p, hz p, rfl⟩
    · apply hinf.image
      
      intro p hp q hq he
      obtain ⟨hp', hm⟩ := hp
      obtain ⟨hq', hm'⟩ := hq
      have h1 := (normrel p hp' (z p) (hz p)).2
      have h2 := (normrel q hq' (z q) (hz q)).2
      change (f p + (f p)⁻¹)^2 * (p : ℂ) = (a p : ℂ)^2 at h1
      change (f q + (f q)⁻¹)^2 * (q : ℂ) = (a q : ℂ)^2 at h2
      rw [he] at h1
      have hh : (q : ℤ) * (a p)^2 = (p : ℤ) * (a q)^2 := by
        exact_mod_cast (show (q : ℂ) * (a p : ℂ)^2 = (p : ℂ) * (a q : ℂ)^2 by linear_combination - (q : ℂ)*h1 + (p : ℂ)*h2)
      letI : Fact p.Prime := ⟨hp'⟩
      have hmz := congrArg (fun x : ℤ => (x : ZMod p)) hh
      push_cast at hmz
      simp only [ZMod.natCast_self, zero_mul, mul_eq_zero, pow_eq_zero_iff two_ne_zero] at hmz
      have hd : p ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (hmz.resolve_right (trace_nonzero p hp' hm))
      exact (hq'.eq_one_or_self_of_dvd p hd).resolve_left hp'.ne_one

