import OMAStatements.S_mo_277367

open OMA.S_mo_277367
open Finset Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_277367.main := by
  classical
  intro p hp htwo G _ _ hG hnc
  have hp' : p.Prime := hp.out
  let H : Subgroup G := closure {x : G | orderOf x ≠ p}
  change IsCyclic H ↔ _
  constructor
  · intro hc x
    obtain ⟨a, ha⟩ := H.isCyclic_iff_exists_zpowers_eq_top.mp hc
    have haH : a ∈ H := by rw [← ha]; exact mem_zpowers a
    have hpow : ∀ y ∈ H, ∃ n : ℕ, a ^ n = y := by
      intro y hy
      rw [← ha, ← mem_powers_iff_mem_zpowers] at hy
      exact hy
    have hout : ∀ y : G, y ∉ H → y ^ p = 1 := by
      intro y hy
      have he : orderOf y = p := by
        by_contra he
        exact hy (subset_closure he)
      rw [← he, pow_orderOf_eq_one]
    by_contra hx
    have hxH : x ∈ H := by
      by_contra hh
      exact hx (hout x hh)
    obtain ⟨n, hn⟩ := hpow x hxH
    have hap : a ^ p ≠ 1 := by
      intro h
      apply hx
      rw [← hn, pow_right_comm, h, one_pow]
    have hdiv : p ^ 2 ∣ orderOf a := by
      obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hG) a
      have hk2 : 2 ≤ k := by
        by_contra h
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl
        · simp at hk
          exact hap (by simp [hk])
        · simp at hk
          exact hap (by rw [← hk, pow_orderOf_eq_one])
      rw [hk]
      exact pow_dvd_pow p hk2
    obtain ⟨b, hb⟩ : ∃ b : G, b ∉ H := by
      by_contra! hh
      obtain ⟨u, v, huv⟩ := hnc
      obtain ⟨i, rfl⟩ := hpow u (hh u)
      obtain ⟨j, rfl⟩ := hpow v (hh v)
      exact huv (pow_mul_comm a i j)
    have hbp : b ^ p = 1 := hout b hb
    have habp : (a * b) ^ p = 1 := hout _ (fun hab => hb (by
      simpa using H.mul_mem (H.inv_mem haH) hab))
    have hnormal : (⊤ : Subgroup G) ≤ normalizer H := by
      apply le_normalizer_closure_iff.mpr
      intro g hg y hy
      apply Subgroup.subset_closure
      change orderOf (g * y * g⁻¹) ≠ p
      rw [← MulAut.conj_apply, MulEquiv.orderOf_eq]
      exact hy
    obtain ⟨r, hr⟩ := hpow _ ((mem_normalizer_iff.mp (hnormal (mem_top b)) a).mp haH)
    have hba : SemiconjBy b a (a ^ r) := by
      change b * a = a ^ r * b
      rw [hr, mul_assoc, inv_mul_cancel, mul_one]
    have hconj (m : ℕ) : b ^ m * a = a ^ (r ^ m) * b ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        calc
          b ^ (m + 1) * a = b * (b ^ m * a) := by rw [pow_succ', mul_assoc]
          _ = b * (a ^ (r ^ m) * b ^ m) := by rw [ih]
          _ = (b * a ^ (r ^ m)) * b ^ m := by rw [mul_assoc]
          _ = ((a ^ r) ^ (r ^ m) * b) * b ^ m := by rw [show b * a ^ (r ^ m) = (a ^ r) ^ (r ^ m) * b from hba.pow_right _]
          _ = a ^ (r ^ (m + 1)) * b ^ (m + 1) := by rw [mul_assoc, ← pow_mul, pow_succ' r, pow_succ' b]
    have hmod : r ^ p ≡ 1 [MOD p] := by
      have hd : p ∣ p ^ 2 := by simpa only [pow_one] using (pow_dvd_pow p (by decide : 1 ≤ 2))
      apply Nat.ModEq.of_dvd (hd.trans hdiv)
      apply (pow_eq_pow_iff_modEq (x := a)).mp
      simpa [hbp] using (hconj p).symm
    have hrp : (r : ZMod p) = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff (r ^ p) 1 p).mpr hmod
      simpa [Nat.cast_pow, ZMod.pow_card] using h
    have hrdiv : (p : ℤ) ∣ (r : ℤ) - 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      simp [hrp]
    obtain ⟨k, hk⟩ := hrdiv
    have hrk : (r : ℤ) = 1 + (p : ℤ) * k := by linarith
    have hprod (m : ℕ) : (a * b) ^ m = a ^ (∑ i ∈ range m, r ^ i) * b ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, mul_assoc, ← mul_assoc (b ^ m), hconj, mul_assoc,
          ← mul_assoc (a ^ _), ← pow_add, ← pow_succ, sum_range_succ]
    have hsum : p ^ 2 ∣ ∑ i ∈ range p, r ^ i := by
      apply hdiv.trans
      apply orderOf_dvd_of_pow_eq_one
      simpa [hbp, habp] using (hprod p).symm
    have hsumZ : (p : ℤ) ^ 2 ∣ ∑ i ∈ range p, (r : ℤ) ^ i := by
      exact_mod_cast hsum
    have hsub : (p : ℤ) ^ 2 ∣ (∑ i ∈ range p, (r : ℤ) ^ i) - p := by
      simpa only [← hrk, one_pow, mul_one] using
        (odd_sq_dvd_geom_sum₂_sub (1 : ℤ) k (hp'.odd_of_ne_two htwo))
    have hdZ : (p : ℤ) ^ 2 ∣ (p : ℤ) := (dvd_sub_right hsumZ).mp hsub
    have hd : p ^ 2 ∣ p := by exact_mod_cast hdZ
    have hle := Nat.le_of_dvd hp'.pos hd
    nlinarith [hp'.two_le]
  · intro he
    have hH : H = ⊥ := by
      apply le_antisymm _ bot_le
      apply (Subgroup.closure_le (⊥ : Subgroup G)).mpr
      intro x hx
      have ho := (Nat.dvd_prime hp').mp (orderOf_dvd_of_pow_eq_one (he x))
      exact mem_bot.mpr (orderOf_eq_one_iff.mp (ho.resolve_right hx))
    rw [hH]
    infer_instance
