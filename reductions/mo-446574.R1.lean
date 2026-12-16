import OMAStatements.S_mo_446574

namespace OMA.R_mo_446574_R1

-- Credit: @bigdegenenergy.

/-- A small divisor guarantees a progression, with repetitions allowed. -/
def H1 : Prop :=
  ∀ k N m : ℕ, 0 < N → 2 ≤ m → m ∣ N → 10 * m ≤ k →
    ∀ A : Finset (ZMod N), (1 - 10 / (k : ℝ)) * (N : ℝ) < (A.card : ℝ) →
      ∃ x d : ZMod N, d ≠ 0 ∧ ∀ j : ℕ, j < k → x + (j : ZMod N) * d ∈ A

/-- The remaining polynomial bound, restricted to moduli with no small prime factor. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 10 < K ∧ ∀ k : ℕ, K ≤ k →
    ∀ N : ℕ, (k : ℝ) ^ C < (N : ℝ) → (∀ p : ℕ, p.Prime → p ∣ N → k < 10 * p) →
      ∀ A : Finset (ZMod N), (1 - 10 / (k : ℝ)) * (N : ℝ) < (A.card : ℝ) →
        ∃ x d : ZMod N, d ≠ 0 ∧ ∀ j : ℕ, j < k → x + (j : ZMod N) * d ∈ A

/-- The reduction modulo the cofactor sends the complement to fewer than all residues. -/
theorem smallDivisor : H1 := by
  classical
  intro k N m hN hm hdiv hk A hA
  obtain ⟨q, hNq⟩ := hdiv
  have hq : 0 < q := by
    by_contra! h
    have : q = 0 := by omega
    simp [hNq, this] at hN
  have hqN : q < N := by
    have h := Nat.mul_lt_mul_of_pos_right (show 1 < m by omega) hq
    simpa [hNq] using h
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hqdiv : q ∣ N := ⟨m, hNq.trans (Nat.mul_comm m q)⟩
  let f : ZMod N →+* ZMod q := ZMod.castHom hqdiv (ZMod q)
  have hcount : A.card + (Aᶜ : Finset (ZMod N)).card = N := by
    simpa only [ZMod.card] using Finset.card_add_card_compl A
  have hcountR : (A.card : ℝ) + ((Aᶜ : Finset (ZMod N)).card : ℝ) = (N : ℝ) := by
    exact_mod_cast hcount
  have hkR : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (show 0 < k by omega)
  have hmq : (N : ℝ) = (m : ℝ) * (q : ℝ) := by
    exact_mod_cast hNq
  have hkm : 10 * (m : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast hk
  have hbound : (10 / (k : ℝ)) * (N : ℝ) ≤ (q : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hkR, hmq, ← mul_assoc, mul_comm (q : ℝ)]
    exact mul_le_mul_of_nonneg_right hkm (Nat.cast_nonneg q)
  have hcompl : (Aᶜ : Finset (ZMod N)).card < q := by
    have : ((Aᶜ : Finset (ZMod N)).card : ℝ) < (q : ℝ) := by
      rw [sub_mul, one_mul] at hA
      linarith
    exact_mod_cast this
  have himage : ((Aᶜ : Finset (ZMod N)).image f).card < (Finset.univ : Finset (ZMod q)).card := by
    rw [Finset.card_univ, ZMod.card]
    exact Finset.card_image_le.trans_lt hcompl
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card himage
  obtain ⟨x, hx⟩ := ZMod.castHom_surjective hqdiv y
  change f x = y at hx
  have hd : (q : ZMod N) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hqN, ZMod.val_zero] at hv
    omega
  have hfd : f (q : ZMod N) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  refine ⟨x, (q : ZMod N), hd, ?_⟩
  intro j _
  by_contra hj
  apply hy
  refine Finset.mem_image.mpr ⟨x + (j : ZMod N) * (q : ZMod N), Finset.mem_compl.mpr hj, ?_⟩
  rw [map_add, map_mul, hfd, mul_zero, add_zero, hx]

theorem main : H1 → H2 → type_of% @OMA.S_mo_446574.main := by
  intro hsmall hrough
  obtain ⟨C, hC, K, hK, hrough⟩ := hrough
  refine ⟨C, hC, fun ε hε => ⟨K, hK, ?_⟩⟩
  intro k hk N hN A hA
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (show 1 ≤ k by omega)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < k) _).trans hN
    exact_mod_cast this
  by_cases h : ∃ m : ℕ, 2 ≤ m ∧ m ∣ N ∧ 10 * m ≤ k
  · obtain ⟨m, hm, hdiv, hmk⟩ := h
    exact hsmall k N m hNpos hm hdiv hmk A hA
  · have hpow : (k : ℝ) ^ C ≤ (k : ℝ) ^ (C + ε) :=
      Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
    refine hrough k hk N (hpow.trans_lt hN) ?_ A hA
    intro p hp hpd
    by_contra! hpk
    exact h ⟨p, hp.two_le, hpd, hpk⟩

end OMA.R_mo_446574_R1
