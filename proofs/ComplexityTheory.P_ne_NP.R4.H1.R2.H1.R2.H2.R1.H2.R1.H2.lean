import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1_H2_R1

/-!
Map a failed coin `r` to the message `u = x * r % n`. Since `x` is a unit
mod `n`, the map is injective on `range n`. If `f` decrypts `u` correctly,
`f (u^e % n) = u`, then `g r = u * r⁻¹ % n = x`, so a failed coin gives a
failed message.
-/

theorem OMA.solution :
    OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1_H2_R1.H2 := by
  intro n x e f g hn hx hxn hg
  apply Finset.card_le_card_of_injOn (fun r => (x * r) % n)
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
      Set.mem_setOf_eq] at hr ⊢
    obtain ⟨hrn, hcop, hne⟩ := hr
    refine ⟨Nat.mod_lt _ hn, ?_⟩
    intro hfix
    apply hne
    rw [hg r hrn hcop]
    have hpow : (x * r % n) ^ e % n = x ^ e % n * (r ^ e % n) % n := by
      rw [← Nat.pow_mod, mul_pow, Nat.mul_mod]
    rw [← hpow, hfix]
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    have hA : (((Nat.gcdA r n % (n : ℤ)).toNat : ℕ) : ℤ) = Nat.gcdA r n % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hn')
    have h3 : (r : ℤ) * Nat.gcdA r n ≡ 1 [ZMOD n] := by
      have hb := Nat.gcd_eq_gcd_ab r n
      rw [hcop] at hb
      rw [Int.modEq_iff_dvd]
      exact ⟨Nat.gcdB r n, by push_cast at hb; linarith⟩
    have h1 : (x : ℤ) * r % n ≡ x * r [ZMOD n] := Int.mod_modEq _ _
    have h2 : Nat.gcdA r n % (n : ℤ) ≡ Nat.gcdA r n [ZMOD n] := Int.mod_modEq _ _
    have hM : (x : ℤ) * r % n * (Nat.gcdA r n % (n : ℤ)) ≡ x [ZMOD n] := by
      have h4 := h1.mul h2
      have h5 : (x : ℤ) * r * Nat.gcdA r n ≡ x * 1 [ZMOD n] := by
        rw [mul_assoc]
        exact h3.mul_left _
      rw [mul_one] at h5
      exact h4.trans h5
    have hxlt : (x : ℤ) % n = x := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hx)
    have key : (((x * r % n * (Nat.gcdA r n % (n : ℤ)).toNat % n : ℕ)) : ℤ) = x := by
      push_cast
      rw [hA]
      unfold Int.ModEq at hM
      rw [hM, hxlt]
    exact_mod_cast key
  · intro r1 hr1 r2 hr2 heq
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
      Set.mem_setOf_eq] at hr1 hr2
    have hm : x * r1 ≡ x * r2 [MOD n] := heq
    have h := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hxn) hm
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt hr1.1, Nat.mod_eq_of_lt hr2.1] at h
