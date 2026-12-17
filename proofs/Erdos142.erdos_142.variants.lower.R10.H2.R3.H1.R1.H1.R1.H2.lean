import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R3_H1_R1_H1_R1
import Mathlib

/-!
Block bound. Cut `Icc 1 N` into blocks of length `M`. A progression-free set meets each block
in a translate of a progression-free subset of `Icc 1 M`, so `r k N ≤ (N / M + 1) * r k M`.
For `2 ^ j ≤ N` this gives `r k N / (2 * N) ≤ r k (2 ^ j) / 2 ^ j`. The `m` terms of the block
`Ico m (2 * m)` are each at least `m ^ 3 * r k N / (2 * N)`, and `log N ≤ 4 * m`.
-/

theorem OMA.Cov.translate_free (A : Set ℕ) (k : ℕ) (hA : A.IsAPOfLengthFree k) (t : ℤ)
    (B : Set ℕ) (hB : ∀ x ∈ B, ∃ y ∈ A, (y : ℤ) = x + t) : B.IsAPOfLengthFree k := by
  intro s hs hAP
  obtain ⟨a', d', hcard, heq⟩ := hAP
  by_contra hk1
  push Not at hk1
  have hval : ∀ x ∈ s, 0 ≤ (x : ℤ) + t ∧ ((x : ℤ) + t).toNat ∈ A := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hB x (hs hx)
    have h0 : 0 ≤ (x : ℤ) + t := by omega
    have h1 : ((x : ℤ) + t).toNat = y := by omega
    exact ⟨h0, h1 ▸ hy⟩
  have ha' : a' ∈ s := by
    rw [heq]
    exact ⟨0, by exact_mod_cast lt_trans zero_lt_one hk1, by simp⟩
  have hinj : Set.InjOn (fun x : ℕ => ((x : ℤ) + t).toNat) s := by
    intro x hx y hy hxy
    have h1 := (hval x hx).1
    have h2 := (hval y hy).1
    have h3 : ((x : ℤ) + t).toNat = ((y : ℤ) + t).toNat := hxy
    omega
  have hsub : (fun x : ℕ => ((x : ℤ) + t).toNat) '' s ⊆ A := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hval x hx).2
  have h0 := (hval a' ha').1
  have key : ∀ n : ℕ, (((a' + n • d' : ℕ) : ℤ) + t).toNat = ((a' : ℤ) + t).toNat + n • d' := by
    intro n
    rw [smul_eq_mul]
    generalize n * d' = w
    push_cast
    omega
  have hAP' : ((fun x : ℕ => ((x : ℤ) + t).toNat) '' s).IsAPOfLength k := by
    refine ⟨((a' : ℤ) + t).toNat, d', ?_, ?_⟩
    · rw [ENat.card_image_of_injOn hinj]
      exact hcard
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [heq] at hx
        obtain ⟨n, hn, rfl⟩ := hx
        exact ⟨n, hn, (key n).symm⟩
      · rintro ⟨n, hn, rfl⟩
        refine ⟨a' + n • d', ?_, key n⟩
        rw [heq]
        exact ⟨n, hn, rfl⟩
  exact absurd (hA _ hsub hAP') (not_le.mpr hk1)

theorem OMA.Blk.fiber (k N M : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) (hM : 0 < M) (b : ℕ) :
    (S.filter (fun x => (x - 1) / M = b)).card ≤ Erdos142.r k M := by
  classical
  have hmem : ∀ x ∈ S.filter (fun x => (x - 1) / M = b), x ∈ S ∧ M * b + 1 ≤ x ∧ x ≤ M * b + M := by
    intro x hx
    obtain ⟨hxS, hxb⟩ := Finset.mem_filter.mp hx
    have h1 := (Finset.mem_Icc.mp (hS hxS)).1
    have h2 := Nat.div_add_mod (x - 1) M
    have h3 := Nat.mod_lt (x - 1) hM
    rw [hxb] at h2
    exact ⟨hxS, by omega, by omega⟩
  have hinj : Set.InjOn (fun x : ℕ => x - M * b) ↑(S.filter (fun x => (x - 1) / M = b)) := by
    intro x hx y hy hxy
    have h1 := (hmem x hx).2.1
    have h2 := (hmem y hy).2.1
    have h3 : x - M * b = y - M * b := hxy
    omega
  have hsub : (S.filter (fun x => (x - 1) / M = b)).image (fun x : ℕ => x - M * b) ⊆
      Finset.Icc 1 M := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have h1 := hmem x hx
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfreeT : (((S.filter (fun x => (x - 1) / M = b)).image (fun x : ℕ => x - M * b) :
      Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    apply OMA.Cov.translate_free (↑S) k hfree ((M * b : ℕ) : ℤ)
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    have h1 := hmem x hx
    refine ⟨x, Finset.mem_coe.mpr h1.1, ?_⟩
    rw [Nat.cast_sub (by omega)]
    ring
  have hbdd : BddAbove {Finset.card T | (T) (_ : T ⊆ Finset.Icc 1 M)
      (_ : (T : Set ℕ).IsAPOfLengthFree k)} := by
    refine ⟨M, ?_⟩
    rintro n ⟨T, hT, _, rfl⟩
    exact (Finset.card_le_card hT).trans_eq (by simp)
  rw [← Finset.card_image_of_injOn hinj]
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  exact le_csSup hbdd ⟨_, hsub, hfreeT, rfl⟩

theorem OMA.Blk.subadd (k N M : ℕ) (hM : 0 < M) :
    Erdos142.r k N ≤ (N / M + 1) * Erdos142.r k M := by
  classical
  have key : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree k →
      S.card ≤ (N / M + 1) * Erdos142.r k M := by
    intro S hS hfree
    have hmaps : ∀ x ∈ S, (x - 1) / M ∈ Finset.range (N / M + 1) := by
      intro x hx
      have h1 := (Finset.mem_Icc.mp (hS hx)).2
      have h2 : (x - 1) / M ≤ N / M := Nat.div_le_div_right (by omega)
      exact Finset.mem_range.mpr (by omega)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ b ∈ Finset.range (N / M + 1), (S.filter (fun x => (x - 1) / M = b)).card
        ≤ ∑ _b ∈ Finset.range (N / M + 1), Erdos142.r k M :=
          Finset.sum_le_sum (fun b _ => OMA.Blk.fiber k N M S hS hfree hM b)
      _ = (N / M + 1) * Erdos142.r k M := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hup : (N / M + 1) * Erdos142.r k M ∈ upperBounds {Finset.card T | (T)
      (_ : T ⊆ Finset.Icc 1 N) (_ : (T : Set ℕ).IsAPOfLengthFree k)} := by
    rintro n ⟨T, hT, hTfree, rfl⟩
    exact key T hT hTfree
  have hfin : Set.IsAPOfLengthFree.maxCard k N ≤ (N / M + 1) * Erdos142.r k M := by
    unfold Set.IsAPOfLengthFree.maxCard
    exact csSup_le' hup
  exact hfin

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R3_H1_R1_H1_R1.H2 := by
  intro k _
  filter_upwards [Filter.eventually_ge_atTop 4] with N hN
  show (Erdos142.r k N : ℝ) * Real.log (N : ℝ) ^ 4 ≤ (N : ℝ) * (1024 *
    ∑ j ∈ Finset.Ico (Nat.log 2 N / 2) (2 * (Nat.log 2 N / 2)),
      (j : ℝ) ^ 3 * (Erdos142.r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)
  have hL2 : 2 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hpow : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = Nat.log 2 N / 2 := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : 1 ≤ m := by omega
  have hmL : 2 * m ≤ Nat.log 2 N := by omega
  have hLm : Nat.log 2 N + 1 ≤ 4 * m := by omega
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hR : (0 : ℝ) ≤ (Erdos142.r k N : ℝ) := Nat.cast_nonneg _
  have hmr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlog : Real.log (N : ℝ) ≤ 4 * (m : ℝ) := by
    have h1 : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 N + 1) := by exact_mod_cast hlt.le
    have h2 : Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 N + 1)) :=
      Real.log_le_log hNr h1
    rw [Real.log_pow] at h2
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h4 : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hLm
    have h5 : (0 : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h6 : ((Nat.log 2 N + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left h3 h5
    linarith
  have hterm : ∀ j ∈ Finset.Ico m (2 * m),
      (m : ℝ) ^ 3 * ((Erdos142.r k N : ℝ) / (2 * (N : ℝ))) ≤
        (j : ℝ) ^ 3 * (Erdos142.r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
    have h2j : 2 ^ j ≤ N := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hpow
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hsub := OMA.Blk.subadd k N (2 ^ j) (Nat.pos_of_ne_zero (pow_ne_zero j (by norm_num)))
    have hsubR : (Erdos142.r k N : ℝ) ≤
        (((N / 2 ^ j : ℕ) : ℝ) + 1) * (Erdos142.r k (2 ^ j) : ℝ) := by exact_mod_cast hsub
    have hdiv : ((N / 2 ^ j : ℕ) : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ j := by
      have h := Nat.cast_div_le (α := ℝ) (m := N) (n := 2 ^ j)
      push_cast at h
      exact h
    have hone : (1 : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ j := by
      rw [le_div_iff₀ h2pos, one_mul]
      exact_mod_cast h2j
    have hrj : (0 : ℝ) ≤ (Erdos142.r k (2 ^ j) : ℝ) := Nat.cast_nonneg _
    have hA : (Erdos142.r k N : ℝ) / (2 * (N : ℝ)) ≤ (Erdos142.r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j := by
      rw [div_le_div_iff₀ (by positivity) h2pos]
      have h7 : (Erdos142.r k N : ℝ) ≤
          ((N : ℝ) / (2 : ℝ) ^ j + (N : ℝ) / (2 : ℝ) ^ j) * (Erdos142.r k (2 ^ j) : ℝ) :=
        hsubR.trans (mul_le_mul_of_nonneg_right (by linarith) hrj)
      calc (Erdos142.r k N : ℝ) * (2 : ℝ) ^ j
          ≤ (((N : ℝ) / (2 : ℝ) ^ j + (N : ℝ) / (2 : ℝ) ^ j) * (Erdos142.r k (2 ^ j) : ℝ))
              * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_right h7 h2pos.le
        _ = (Erdos142.r k (2 ^ j) : ℝ) * (2 * (N : ℝ)) := by
            field_simp
            ring
    have hB : (m : ℝ) ^ 3 ≤ (j : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hj1) 3
    calc (m : ℝ) ^ 3 * ((Erdos142.r k N : ℝ) / (2 * (N : ℝ)))
        ≤ (j : ℝ) ^ 3 * ((Erdos142.r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) :=
          mul_le_mul hB hA (div_nonneg hR (by positivity)) (by positivity)
      _ = (j : ℝ) ^ 3 * (Erdos142.r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j := (mul_div_assoc _ _ _).symm
  have hsum := Finset.card_nsmul_le_sum (Finset.Ico m (2 * m))
    (fun j : ℕ => (j : ℝ) ^ 3 * (Erdos142.r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)
    ((m : ℝ) ^ 3 * ((Erdos142.r k N : ℝ) / (2 * (N : ℝ)))) hterm
  rw [Nat.card_Ico, show 2 * m - m = m by omega, nsmul_eq_mul] at hsum
  have hpow4 : Real.log (N : ℝ) ^ 4 ≤ (4 * (m : ℝ)) ^ 4 := pow_le_pow_left₀ hlog0 hlog 4
  have hmR : (0 : ℝ) ≤ (m : ℝ) ^ 4 * (Erdos142.r k N : ℝ) := by positivity
  calc (Erdos142.r k N : ℝ) * Real.log (N : ℝ) ^ 4
      ≤ (Erdos142.r k N : ℝ) * (4 * (m : ℝ)) ^ 4 := mul_le_mul_of_nonneg_left hpow4 hR
    _ ≤ (N : ℝ) * (1024 * ((m : ℝ) * ((m : ℝ) ^ 3 * ((Erdos142.r k N : ℝ) / (2 * (N : ℝ)))))) := by
        have e : (N : ℝ) * (1024 * ((m : ℝ) * ((m : ℝ) ^ 3 *
            ((Erdos142.r k N : ℝ) / (2 * (N : ℝ)))))) = 512 * ((m : ℝ) ^ 4 * (Erdos142.r k N : ℝ)) := by
          field_simp
          ring
        rw [e]
        nlinarith
    _ ≤ (N : ℝ) * (1024 * ∑ j ∈ Finset.Ico m (2 * m),
          (j : ℝ) ^ 3 * (Erdos142.r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by norm_num)) hNr.le
