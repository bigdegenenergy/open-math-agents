import OMAStatements.S_mo_300275

open OMA.S_mo_300275

namespace OMA.P_mo_300275

lemma pow_four_le_two_pow : ∀ v : ℕ, 17 ≤ v → (v + 1) ^ 4 ≤ 2 ^ v := by
  intro v hv
  induction v, hv using Nat.le_induction with
  | base => norm_num
  | succ v hv ih =>
    have h1 : (v + 2) ^ 4 ≤ 2 * (v + 1) ^ 4 := by
      obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' hv
      have hEq : (w + 17 + 2) ^ 4 +
          (w ^ 4 + 68 * w ^ 3 + 1722 * w ^ 2 + 19220 * w + 79631) =
          2 * (w + 17 + 1) ^ 4 := by ring
      omega
    calc (v + 1 + 1) ^ 4 = (v + 2) ^ 4 := by ring
      _ ≤ 2 * (v + 1) ^ 4 := h1
      _ ≤ 2 * 2 ^ v := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (v + 1) := by ring

lemma base_repr_sum (b : ℕ) (hb : 2 ≤ b) :
    ∀ (L x : ℕ), x < b ^ L → x = ∑ i ∈ Finset.range L, ((x / b ^ i) % b) * b ^ i := by
  intro L
  induction L with
  | zero =>
    intro x hx
    simp only [pow_zero] at hx
    simp [Nat.lt_one_iff.mp hx]
  | succ L ih =>
    intro x hx
    rw [Finset.sum_range_succ']
    have hdiv : x / b < b ^ L := by
      apply Nat.div_lt_of_lt_mul
      simpa [pow_succ'] using hx
    have hih := ih (x / b) hdiv
    have hsum : ∑ i ∈ Finset.range L, ((x / b ^ (i + 1)) % b) * b ^ (i + 1) = (x / b) * b := by
      calc ∑ i ∈ Finset.range L, ((x / b ^ (i + 1)) % b) * b ^ (i + 1)
          = ∑ i ∈ Finset.range L, (((x / b) / b ^ i) % b) * b ^ i * b := by
            apply Finset.sum_congr rfl
            intro i _
            rw [pow_succ', ← Nat.div_div_eq_div_mul]
            ring
        _ = (∑ i ∈ Finset.range L, (((x / b) / b ^ i) % b) * b ^ i) * b := by
            rw [Finset.sum_mul]
        _ = (x / b) * b := by rw [← hih]
    rw [hsum]
    simp only [pow_zero, Nat.div_one, mul_one]
    rw [mul_comm]
    exact (Nat.div_add_mod x b).symm

lemma dvd_pow_sub_one (b : ℕ) (hb : 1 ≤ b) : ∀ i : ℕ, (b - 1) ∣ (b ^ i - 1) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have hbi : 1 ≤ b ^ i := Nat.one_le_pow i b (by omega)
    have hEq : b ^ (i + 1) - 1 = b * (b ^ i - 1) + (b - 1) := by
      zify [hb, hbi, Nat.one_le_pow (i + 1) b (by omega)]
      ring
    rw [hEq]
    exact dvd_add (dvd_mul_of_dvd_right ih b) (dvd_refl _)

lemma card_finset_sum_multiset {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) :
    (s.sum f).card = ∑ i ∈ s, (f i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.card_add, ih]

lemma sum_map_finset_sum_multiset {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) (g : ℕ → ℕ) :
    ((s.sum f).map g).sum = ∑ i ∈ s, ((f i).map g).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih]

lemma mem_finset_sum_multiset {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) (x : ℕ) :
    x ∈ s.sum f → ∃ i ∈ s, x ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.mem_add]
    rintro (h | h)
    · exact ⟨a, Finset.mem_insert_self a s, h⟩
    · rcases ih h with ⟨i, hi, hxi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hxi⟩

lemma exists_padding (s L r M : ℕ) (hs : 1 ≤ s) (hL : 1 ≤ L)
    (hr : 2 ^ s * L ≤ r) (hM_lo : r + paddingThreshold s ≤ M)
    (hM_hi : M < (2 ^ s) ^ L) :
    ∃ p : Multiset ℕ, p.card = r ∧ (∀ x ∈ p, 0 < x) ∧
      (∀ x ∈ p, x ≤ 2 ^ s ∨ Even x) ∧ (p.map (fun x => x ^ s)).sum = M := by
  set D := M - r
  have hD_add : D + r = M := by omega
  have hD_lo : paddingThreshold s ≤ D := by omega
  have hD_hi : D < (2 ^ s) ^ L := by omega
  set d := 2 ^ s - 1
  have h2s : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have hd_pos : 1 ≤ d := by omega
  set j := (d - D % d) % d
  have hj_lt : j < d := Nat.mod_lt _ (by omega)
  have hd_dvd_Dj : d ∣ D + j := by
    by_cases hmod : D % d = 0
    · have hj0 : j = 0 := by simp [j, hmod]
      rw [hj0, add_zero]
      exact Nat.dvd_of_mod_eq_zero hmod
    · have hlt : D % d < d := Nat.mod_lt D (by omega)
      have hj_eq : j = d - D % d := Nat.mod_eq_of_lt (by omega)
      refine ⟨D / d + 1, ?_⟩
      have hdm := Nat.div_add_mod D d
      rw [mul_add, mul_one]
      omega
  set c := d ^ s - 1
  have hds_pos : 1 ≤ d ^ s := Nat.one_le_pow s d (by omega)
  have hd_dvd_ds : d ∣ d ^ s := dvd_pow_self d (by omega)
  have hjc_le : j * c ≤ D := by
    calc j * c ≤ d * c := Nat.mul_le_mul_right c (le_of_lt hj_lt)
      _ = paddingThreshold s := rfl
      _ ≤ D := hD_lo
  set D' := D - j * c
  have hD'_add : D' + j * c = D := Nat.sub_add_cancel hjc_le
  have hD'_hi : D' < (2 ^ s) ^ L := by omega
  have hd_dvd_D' : d ∣ D' := by
    have h1 : D' + j * d ^ s = D + j := by
      have hds_eq : d ^ s = c + 1 := by omega
      rw [hds_eq, mul_add, mul_one, ← add_assoc, hD'_add]
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right hd_dvd_ds j)).mp (h1 ▸ hd_dvd_Dj)
  let dig : ℕ → ℕ := fun i => (D' / (2 ^ s) ^ i) % (2 ^ s)
  have hD'_repr : D' = ∑ i ∈ Finset.range L, dig i * (2 ^ s) ^ i :=
    base_repr_sum (2 ^ s) h2s L D' hD'_hi
  have hdig_le : ∀ i, dig i ≤ d := by
    intro i
    dsimp only [dig]
    have hlt := Nat.mod_lt (D' / (2 ^ s) ^ i) (by omega : 0 < 2 ^ s)
    omega
  have hpow_comm : ∀ i, (2 ^ s) ^ i = (2 ^ i) ^ s := by
    intro i
    rw [← pow_mul, mul_comm, pow_mul]
  have hD'_split :
      D' = (∑ i ∈ Finset.Ico 1 L, dig i * ((2 ^ i) ^ s - 1)) + ∑ i ∈ Finset.range L, dig i := by
    have h1 : ∑ i ∈ Finset.range L, dig i * (2 ^ s) ^ i =
        (∑ i ∈ Finset.range L, dig i * ((2 ^ i) ^ s - 1)) + ∑ i ∈ Finset.range L, dig i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hpow_comm i]
      have hpos : 1 ≤ (2 ^ i) ^ s := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by norm_num))
      zify [hpos]
      ring
    have h2 : ∑ i ∈ Finset.range L, dig i * ((2 ^ i) ^ s - 1) =
        ∑ i ∈ Finset.Ico 1 L, dig i * ((2 ^ i) ^ s - 1) := by
      have hrange : Finset.range L = insert 0 (Finset.Ico 1 L) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hrange, Finset.sum_insert (by simp)]
      simp
    rw [hD'_repr, h1, h2]
  set R1 := ∑ i ∈ Finset.range L, dig i
  have hd_dvd_sum : d ∣ ∑ i ∈ Finset.Ico 1 L, dig i * ((2 ^ i) ^ s - 1) := by
    apply Finset.dvd_sum
    intro i _
    rw [← hpow_comm i]
    exact dvd_mul_of_dvd_right (dvd_pow_sub_one (2 ^ s) (by omega) i) (dig i)
  have hd_dvd_R1 : d ∣ R1 := (Nat.dvd_add_right hd_dvd_sum).mp (hD'_split ▸ hd_dvd_D')
  set m := R1 / d
  have hm_mul : m * d = R1 := Nat.div_mul_cancel hd_dvd_R1
  have hR1_le : R1 ≤ L * d := by
    calc R1 = ∑ i ∈ Finset.range L, dig i := rfl
      _ ≤ ∑ _i ∈ Finset.range L, d := Finset.sum_le_sum (fun i _ => hdig_le i)
      _ = L * d := by simp
  have hm_le : m ≤ L := by
    have hmul : m * d ≤ L * d := by rw [hm_mul]; exact hR1_le
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  set S_dig := ∑ i ∈ Finset.Ico 1 L, dig i
  have hS_dig_le : S_dig ≤ (L - 1) * d := by
    calc S_dig = ∑ i ∈ Finset.Ico 1 L, dig i := rfl
      _ ≤ ∑ _i ∈ Finset.Ico 1 L, d := Finset.sum_le_sum (fun i _ => hdig_le i)
      _ = (L - 1) * d := by simp
  set used := j + S_dig + m
  have hused_le : used ≤ r := by
    have h1 : d + (L - 1) * d = L * d := by
      have hL1 : 1 + (L - 1) = L := by omega
      calc d + (L - 1) * d = (1 + (L - 1)) * d := by ring
        _ = L * d := by rw [hL1]
    have h2 : L * d + L = 2 ^ s * L := by
      have hd1 : d + 1 = 2 ^ s := by omega
      calc L * d + L = L * (d + 1) := by ring
        _ = L * 2 ^ s := by rw [hd1]
        _ = 2 ^ s * L := mul_comm _ _
    omega
  let p : Multiset ℕ :=
    Multiset.replicate j d +
    (Finset.Ico 1 L).sum (fun i => Multiset.replicate (dig i) (2 ^ i)) +
    Multiset.replicate m 2 +
    Multiset.replicate (r - used) 1
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · simp only [p, Multiset.card_add, Multiset.card_replicate, card_finset_sum_multiset]
    omega
  · intro x hx
    simp only [p, Multiset.mem_add] at hx
    rcases hx with (((h | h) | h) | h)
    · rw [Multiset.eq_of_mem_replicate h]; omega
    · rcases mem_finset_sum_multiset _ _ _ h with ⟨i, _, hxi⟩
      rw [Multiset.eq_of_mem_replicate hxi]
      exact Nat.one_le_pow i 2 (by norm_num)
    · rw [Multiset.eq_of_mem_replicate h]; omega
    · rw [Multiset.eq_of_mem_replicate h]; omega
  · intro x hx
    simp only [p, Multiset.mem_add] at hx
    rcases hx with (((h | h) | h) | h)
    · left; rw [Multiset.eq_of_mem_replicate h]; omega
    · right
      rcases mem_finset_sum_multiset _ _ _ h with ⟨i, hi, hxi⟩
      rw [Multiset.eq_of_mem_replicate hxi]
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      refine ⟨2 ^ (i - 1), ?_⟩
      have hiEq : i = (i - 1) + 1 := by omega
      conv_lhs => rw [hiEq]
      rw [pow_succ']
      ring
    · right; rw [Multiset.eq_of_mem_replicate h]; exact ⟨1, rfl⟩
    · left; rw [Multiset.eq_of_mem_replicate h]; omega
  · simp only [p, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
      Multiset.sum_replicate, smul_eq_mul, one_pow, mul_one, sum_map_finset_sum_multiset]
    have hterm1 : j * d ^ s = j * c + j := by
      have hds_eq : d ^ s = c + 1 := by omega
      rw [hds_eq]; ring
    have hterm2 : ∑ i ∈ Finset.Ico 1 L, dig i * (2 ^ i) ^ s =
        (∑ i ∈ Finset.Ico 1 L, dig i * ((2 ^ i) ^ s - 1)) + S_dig := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hpos : 1 ≤ (2 ^ i) ^ s := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by norm_num))
      zify [hpos]
      ring
    have hterm3 : m * 2 ^ s = m * d + m := by
      have hd1 : 2 ^ s = d + 1 := by omega
      rw [hd1]; ring
    rw [hterm1, hterm2, hterm3, hm_mul]
    have hsum_eq : j * c + (∑ i ∈ Finset.Ico 1 L, dig i * ((2 ^ i) ^ s - 1)) + R1 = D := by
      rw [← hD'_add, hD'_split]
      ring
    omega

lemma choose_add_sub_one_le_pow (M : ℕ) (hM : 1 ≤ M) :
    ∀ k : ℕ, (M + k - 1).choose k ≤ M ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (M + k) * (M + k - 1).choose k = (M + k).choose (k + 1) * (k + 1) := by
      have hEq : M + k - 1 + 1 = M + k := by omega
      simpa [hEq] using Nat.add_one_mul_choose_eq (M + k - 1) k
    have h2 : M + k ≤ M * (k + 1) := by
      have hk : k ≤ M * k := Nat.le_mul_of_pos_left k (by omega)
      linarith
    have h3 : (M + k).choose (k + 1) * (k + 1) ≤ M ^ (k + 1) * (k + 1) := by
      calc (M + k).choose (k + 1) * (k + 1)
          = (M + k) * (M + k - 1).choose k := h1.symm
        _ ≤ M * (k + 1) * M ^ k := Nat.mul_le_mul h2 ih
        _ = M ^ (k + 1) * (k + 1) := by ring
    exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos k)

lemma pow_le_pow_mul_choose (A m : ℕ) : A ^ m ≤ m ^ m * (A + m - 1).choose m := by
  cases m with
  | zero => simp
  | succ m =>
    have hdesc : A ^ (m + 1) ≤ (A + m).descFactorial (m + 1) := by
      rw [Nat.descFactorial_eq_prod_range]
      calc A ^ (m + 1) = ∏ _i ∈ Finset.range (m + 1), A := by simp
        _ ≤ ∏ i ∈ Finset.range (m + 1), (A + m - i) := by
            apply Finset.prod_le_prod'
            intro i hi
            rw [Finset.mem_range] at hi
            omega
    have hfac : (m + 1).factorial ≤ (m + 1) ^ (m + 1) := Nat.factorial_le_pow (m + 1)
    have hEq : (A + m).descFactorial (m + 1) = (m + 1).factorial * (A + m).choose (m + 1) :=
      Nat.descFactorial_eq_factorial_mul_choose (A + m) (m + 1)
    have hsub : A + (m + 1) - 1 = A + m := by omega
    rw [hsub]
    calc A ^ (m + 1) ≤ (A + m).descFactorial (m + 1) := hdesc
      _ = (m + 1).factorial * (A + m).choose (m + 1) := hEq
      _ ≤ (m + 1) ^ (m + 1) * (A + m).choose (m + 1) := Nat.mul_le_mul_right _ hfac

end OMA.P_mo_300275

open OMA.P_mo_300275

theorem OMA.solution : type_of% @OMA.S_mo_300275.main := by
  intro s hs
  constructor
  · refine ⟨max (max s 17) (paddingThreshold s + 3 * 2 ^ s), ?_⟩
    intro v hv
    have hvs : max s 5 ≤ v := by omega
    have hv17 : 17 ≤ v := by omega
    have hvc : paddingThreshold s + 3 * 2 ^ s ≤ v := by omega
    refine ⟨hvs, ?_, ?_⟩
    · refine ⟨(2 ^ s) ^ (v ^ 2), le_rfl, ?_⟩
      apply Nat.pow_lt_pow_right
      · calc 1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
      · nlinarith
    · refine ⟨(paddingThreshold s + 3 * 2 ^ s) * (v + 1) ^ 3, le_rfl, ?_⟩
      calc (paddingThreshold s + 3 * 2 ^ s) * (v + 1) ^ 3
          ≤ v * (v + 1) ^ 3 := Nat.mul_le_mul_right _ hvc
        _ ≤ (v + 1) * (v + 1) ^ 3 := Nat.mul_le_mul_right _ (Nat.le_succ v)
        _ = (v + 1) ^ 4 := by ring
        _ ≤ 2 ^ v := pow_four_le_two_pow v hv17
  · intro v n k hv hn_lo hn_hi hk_lo hk_hi
    have hvs : s ≤ v := le_trans (le_max_left s 5) hv
    have hv5 : 5 ≤ v := le_trans (le_max_right s 5) hv
    have h2s_ge : 2 ≤ 2 ^ s := by
      calc 2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    have hn_ge_pow : 2 ^ (s * v ^ 2) ≤ n := by
      simpa [← pow_mul] using hn_lo
    have hn_lt_pow : n < 2 ^ (s * (v + 1) ^ 2) := by
      simpa [← pow_mul] using hn_hi
    have hn_pos : 1 ≤ n := by
      calc 1 ≤ 2 ^ (s * v ^ 2) := Nat.one_le_pow _ _ (by norm_num)
        _ ≤ n := hn_ge_pow
    -- Upper bound M = max {x | x^s ≤ n}
    set M := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / (s : ℝ)))
    have hM_pow_le : M ^ s ≤ n := by
      have h1 : (M : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) := Nat.floor_le (by positivity)
      have h2 : ((M : ℝ)) ^ s ≤ ((n : ℝ) ^ ((1 : ℝ) / (s : ℝ))) ^ s :=
        pow_le_pow_left₀ (Nat.cast_nonneg M) h1 s
      have h3 : ((n : ℝ) ^ ((1 : ℝ) / (s : ℝ))) ^ s = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp [hs0]
      rw [h3] at h2
      exact_mod_cast h2
    have hM_pos : 1 ≤ M := by
      have h1 : ((1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        simpa using Real.one_le_rpow hn1 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (s : ℝ))
      exact Nat.le_floor h1
    have hx_le_M : ∀ x : ℕ, x ^ s ≤ n → x ≤ M := by
      intro x hx
      have hxR : ((x : ℝ) ^ s) ≤ (n : ℝ) := by exact_mod_cast hx
      have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : (x : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) := by
        calc (x : ℝ) = ((x : ℝ) ^ s) ^ ((1 : ℝ) / (s : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg x)]
              simp [hs0]
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) :=
              Real.rpow_le_rpow (by positivity) hxR (by positivity)
      exact Nat.le_floor h1
    -- Finiteness and upper bound via injection into Sym (Finset.Icc 1 M) k
    set U := Finset.Icc 1 M
    have hU_card : U.card = M := by simp [U]
    have hmem_U : ∀ p : partitions s n k, ∀ x ∈ p.val, x ∈ U := by
      intro p x hx
      rw [Finset.mem_Icc]
      refine ⟨p.2.2.1 x hx, hx_le_M x ?_⟩
      have hxsum : x ^ s ≤ (p.val.map (fun y => y ^ s)).sum :=
        Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun y => y ^ s) hx)
      exact le_trans hxsum (le_of_eq p.2.2.2)
    let toSym : partitions s n k → Sym ↥U k := fun p =>
      ⟨Multiset.pmap (fun x hx => (⟨x, hx⟩ : ↥U)) p.val (hmem_U p), by
        rw [Multiset.card_pmap]
        exact p.2.1⟩
    have htoSym_inj : Function.Injective toSym := by
      intro p₁ p₂ h
      have hval : (toSym p₁).val = (toSym p₂).val := congrArg Subtype.val h
      have hmap := congrArg (Multiset.map Subtype.val) hval
      simp only [toSym, Multiset.map_pmap, Multiset.pmap_eq_map, Multiset.map_id'] at hmap
      exact Subtype.ext hmap
    haveI : Finite (partitions s n k) := Finite.of_injective toSym htoSym_inj
    have hcount_le : partitionCount s n k ≤ M ^ k := by
      calc partitionCount s n k
          = Nat.card (partitions s n k) := rfl
        _ ≤ Nat.card (Sym ↥U k) := Nat.card_le_card_of_injective toSym htoSym_inj
        _ = Fintype.card (Sym ↥U k) := Nat.card_eq_fintype_card
        _ = (Fintype.card ↥U + k - 1).choose k := Sym.card_sym_eq_choose k
        _ = (M + k - 1).choose k := by simp [hU_card]
        _ ≤ M ^ k := choose_add_sub_one_le_pow M hM_pos k
    -- Lower bound construction
    set L := (v + 1) ^ 2
    have hL_pos : 1 ≤ L := Nat.one_le_pow 2 (v + 1) (Nat.succ_pos v)
    set r := 2 ^ s * L
    have hr_le_k : 3 * (v + 1) * r ≤ k := by
      calc 3 * (v + 1) * r = 3 * 2 ^ s * (v + 1) ^ 3 := by simp [r, L]; ring
        _ ≤ (paddingThreshold s + 3 * 2 ^ s) * (v + 1) ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
        _ ≤ k := hk_lo
    have hr_le_k' : r ≤ k :=
      le_trans (Nat.le_mul_of_pos_left r (by positivity)) hr_le_k
    set m := k - r
    have hm_add : m + r = k := Nat.sub_add_cancel hr_le_k'
    have hm_le_k : m ≤ k := Nat.sub_le k r
    have hm_le_pow : m ≤ 2 ^ v := le_trans hm_le_k hk_hi
    have hm_pos : 1 ≤ m := by
      have hr_pos : 1 ≤ r := Nat.mul_pos (by omega) hL_pos
      have h2r : 2 * r ≤ k :=
        le_trans (Nat.mul_le_mul_right r (by omega : 2 ≤ 3 * (v + 1))) hr_le_k
      omega
    have hv_sq : 2 * v + 3 ≤ v ^ 2 := by nlinarith only [hv5]
    set E := v ^ 2 - v - 2
    have hE_ge : s - 1 ≤ E - 1 := by omega
    have hE_sub : v ^ 2 - v - 1 = E + 1 := by omega
    set S := (Finset.Ico (2 ^ (s - 1)) (2 ^ E)).image (fun t => 2 * t + 1)
    have hS_card : S.card = 2 ^ E - 2 ^ (s - 1) := by
      rw [Finset.card_image_of_injective _ (fun a b h => by omega)]
      simp
    have hS_card_ge : 2 ^ (E - 1) ≤ S.card := by
      rw [hS_card]
      have h1 : 2 ^ (s - 1) ≤ 2 ^ (E - 1) := Nat.pow_le_pow_right (by norm_num) hE_ge
      have hE1 : 1 ≤ E := by omega
      have h2 : 2 ^ E = 2 ^ (E - 1) + 2 ^ (E - 1) := by
        have hEq : E = (E - 1) + 1 := by omega
        conv_lhs => rw [hEq]
        rw [pow_succ]
        ring
      omega
    set B := 2 ^ (v ^ 2 - v - 1)
    have hS_props : ∀ x ∈ S, 0 < x ∧ 2 ^ s < x ∧ ¬ Even x ∧ x ≤ B := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      rw [Finset.mem_Ico] at ht
      refine ⟨by omega, ?_, ?_, ?_⟩
      · have h2s_eq : 2 * 2 ^ (s - 1) = 2 ^ s := by
          have hs1 : (s - 1) + 1 = s := by omega
          conv_rhs => rw [← hs1, pow_succ']
        omega
      · intro ⟨u, hu⟩; omega
      · have hB_eq : B = 2 * 2 ^ E := by
          dsimp only [B]
          rw [hE_sub, pow_succ']
        omega
    have hbudget : m * B ^ s + r + paddingThreshold s ≤ n := by
      have hrp_le_k : r + paddingThreshold s ≤ k := by
        have h1 : r + paddingThreshold s ≤ (paddingThreshold s + 3 * 2 ^ s) * (v + 1) ^ 3 := by
          have hL3 : L ≤ (v + 1) ^ 3 := by
            calc L = (v + 1) ^ 2 * 1 := by simp [L]
              _ ≤ (v + 1) ^ 2 * (v + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos v)
              _ = (v + 1) ^ 3 := by ring
          have h3 : r ≤ 3 * 2 ^ s * (v + 1) ^ 3 := by
            calc r = 1 * 2 ^ s * L := by simp [r]
              _ ≤ 3 * 2 ^ s * (v + 1) ^ 3 := by
                  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) hL3
          have h4 : paddingThreshold s ≤ paddingThreshold s * (v + 1) ^ 3 :=
            Nat.le_mul_of_pos_right _ (by positivity)
          linarith
        exact le_trans h1 hk_lo
      have hrp_le_pow : r + paddingThreshold s ≤ 2 ^ v := le_trans hrp_le_k hk_hi
      have hexp1 : v + s * (v ^ 2 - v - 1) ≤ s * v ^ 2 - 1 := by
        have hv_add : (v ^ 2 - v - 1) + (v + 1) = v ^ 2 := by omega
        have hsv : s * (v ^ 2 - v - 1) + s * (v + 1) = s * v ^ 2 := by
          rw [← mul_add, hv_add]
        have hsv2 : v + 1 ≤ s * (v + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hexp2 : v ≤ s * v ^ 2 - 1 := by
        have h1 : v ^ 2 ≤ s * v ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hterm1 : m * B ^ s ≤ 2 ^ (s * v ^ 2 - 1) := by
        calc m * B ^ s ≤ 2 ^ v * (2 ^ (v ^ 2 - v - 1)) ^ s :=
              Nat.mul_le_mul_right _ hm_le_pow
          _ = 2 ^ (v + s * (v ^ 2 - v - 1)) := by
              rw [← pow_mul, mul_comm (v ^ 2 - v - 1) s, ← pow_add]
          _ ≤ 2 ^ (s * v ^ 2 - 1) := Nat.pow_le_pow_right (by norm_num) hexp1
      have hterm2 : r + paddingThreshold s ≤ 2 ^ (s * v ^ 2 - 1) :=
        le_trans hrp_le_pow (Nat.pow_le_pow_right (by norm_num) hexp2)
      have hsum_pow : 2 ^ (s * v ^ 2 - 1) + 2 ^ (s * v ^ 2 - 1) = 2 ^ (s * v ^ 2) := by
        have hpos : 1 ≤ s * v ^ 2 := Nat.mul_pos (by omega) (by nlinarith only [hv5])
        have hEq : (s * v ^ 2 - 1) + 1 = s * v ^ 2 := by omega
        conv_rhs => rw [← hEq, pow_succ]
        ring
      omega
    -- Construct injection from Sym ↥S m to partitions s n k
    have hex_pad : ∀ q : Sym ↥S m,
        ∃ p_pad : Multiset ℕ, p_pad.card = r ∧ (∀ x ∈ p_pad, 0 < x) ∧
          (∀ x ∈ p_pad, x ≤ 2 ^ s ∨ Even x) ∧
          (p_pad.map (fun x => x ^ s)).sum =
            n - ((q.val.map Subtype.val).map (fun x => x ^ s)).sum := by
      intro q
      set qNat := q.val.map Subtype.val
      have hq_sum_le : (qNat.map (fun x => x ^ s)).sum ≤ m * B ^ s := by
        calc (qNat.map (fun x => x ^ s)).sum
            ≤ (qNat.map (fun x => x ^ s)).card • B ^ s := by
              apply Multiset.sum_le_card_nsmul
              intro y hy
              rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
              rcases Multiset.mem_map.mp hx with ⟨⟨x', hx'⟩, _, rfl⟩
              exact Nat.pow_le_pow_left (hS_props x' hx').2.2.2 s
          _ = m * B ^ s := by
              simp [qNat, q.2, smul_eq_mul]
      exact exists_padding s L r (n - (qNat.map (fun x => x ^ s)).sum) hs hL_pos le_rfl
        (by omega) (by omega)
    let fromSym : Sym ↥S m → partitions s n k := fun q =>
      let qNat := q.val.map Subtype.val
      let p_pad := Classical.choose (hex_pad q)
      have hp := Classical.choose_spec (hex_pad q)
      ⟨qNat + p_pad, by
        have hq_sum_le : (qNat.map (fun x => x ^ s)).sum ≤ n := by
          have h1 : (qNat.map (fun x => x ^ s)).sum ≤ m * B ^ s := by
            calc (qNat.map (fun x => x ^ s)).sum
                ≤ (qNat.map (fun x => x ^ s)).card • B ^ s := by
                  apply Multiset.sum_le_card_nsmul
                  intro y hy
                  rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
                  rcases Multiset.mem_map.mp hx with ⟨⟨x', hx'⟩, _, rfl⟩
                  exact Nat.pow_le_pow_left (hS_props x' hx').2.2.2 s
              _ = m * B ^ s := by simp [qNat, q.2, smul_eq_mul]
          omega
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [qNat, p_pad]
          rw [Multiset.card_add, Multiset.card_map, q.2, hp.1, hm_add]
        · intro x hx
          rcases Multiset.mem_add.mp hx with h | h
          · rcases Multiset.mem_map.mp h with ⟨⟨x', hx'⟩, _, rfl⟩
            exact (hS_props x' hx').1
          · exact hp.2.1 x h
        · dsimp only [qNat, p_pad] at hq_sum_le ⊢
          rw [Multiset.map_add, Multiset.sum_add, hp.2.2.2]
          exact Nat.add_sub_of_le hq_sum_le⟩
    have hfromSym_inj : Function.Injective fromSym := by
      intro q₁ q₂ h
      have hval : (fromSym q₁).val = (fromSym q₂).val := congrArg Subtype.val h
      let P : ℕ → Prop := fun x => 2 ^ s < x ∧ ¬ Even x
      classical
      have hfilt := congrArg (Multiset.filter P) hval
      have hfilter_eq : ∀ q : Sym ↥S m,
          Multiset.filter P (fromSym q).val = q.val.map Subtype.val := by
        intro q
        dsimp only [fromSym]
        rw [Multiset.filter_add]
        have h1 : Multiset.filter P (q.val.map Subtype.val) = q.val.map Subtype.val := by
          rw [Multiset.filter_eq_self]
          intro x hx
          rcases Multiset.mem_map.mp hx with ⟨⟨x', hx'⟩, _, rfl⟩
          exact ⟨(hS_props x' hx').2.1, (hS_props x' hx').2.2.1⟩
        have h2 : Multiset.filter P (Classical.choose (hex_pad q)) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro x hx
          have hpad := (Classical.choose_spec (hex_pad q)).2.2.1 x hx
          intro ⟨hgt, hne⟩
          rcases hpad with hle | hev
          · omega
          · exact hne hev
        rw [h1, h2, add_zero]
      rw [hfilter_eq q₁, hfilter_eq q₂] at hfilt
      exact Subtype.ext (Multiset.map_injective Subtype.val_injective hfilt)
    have hcount_ge : (S.card + m - 1).choose m ≤ partitionCount s n k := by
      calc (S.card + m - 1).choose m
          = (Fintype.card ↥S + m - 1).choose m := by simp
        _ = Fintype.card (Sym ↥S m) := (Sym.card_sym_eq_choose m).symm
        _ = Nat.card (Sym ↥S m) := Nat.card_eq_fintype_card.symm
        _ ≤ Nat.card (partitions s n k) := Nat.card_le_card_of_injective fromSym hfromSym_inj
        _ = partitionCount s n k := rfl
    have hpow_le_mul_count : S.card ^ m ≤ m ^ m * partitionCount s n k :=
      le_trans (pow_le_pow_mul_choose S.card m) (Nat.mul_le_mul_left _ hcount_ge)
    have hS_pos : 1 ≤ S.card := le_trans (Nat.one_le_pow _ _ (by norm_num)) hS_card_ge
    have hcount_pos : 0 < partitionCount s n k := by
      by_contra h0
      push_neg at h0
      have hc0 : partitionCount s n k = 0 := Nat.eq_zero_of_le_zero h0
      rw [hc0, mul_zero] at hpow_le_mul_count
      have hpos : 0 < S.card ^ m := pow_pos (by omega) m
      omega
    refine ⟨hcount_pos, ?_⟩
    -- Logarithm bounds
    have hs_pos_R : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hv_pos_R : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_upper : Real.log (partitionCount s n k) ≤ (k : ℝ) / (s : ℝ) * Real.log (n : ℝ) := by
      have h1 : ((partitionCount s n k : ℝ) ^ s) ≤ (n : ℝ) ^ k := by
        have hc : (partitionCount s n k : ℝ) ≤ (M : ℝ) ^ k := by exact_mod_cast hcount_le
        have hMs : (M : ℝ) ^ s ≤ (n : ℝ) := by exact_mod_cast hM_pow_le
        calc (partitionCount s n k : ℝ) ^ s
            ≤ ((M : ℝ) ^ k) ^ s := pow_le_pow_left₀ (by positivity) hc s
          _ = ((M : ℝ) ^ s) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
          _ ≤ (n : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hMs k
      have h2 : Real.log ((partitionCount s n k : ℝ) ^ s) ≤ Real.log ((n : ℝ) ^ k) :=
        Real.log_le_log (pow_pos (Nat.cast_pos.mpr hcount_pos) s) h1
      rw [Real.log_pow, Real.log_pow] at h2
      rw [div_mul_eq_mul_div, le_div_iff₀ hs_pos_R]
      linarith
    rw [abs_le]
    constructor
    · -- Lower bound: - (8 / v) * (k / s * log n) ≤ log count - k / s * log n
      -- i.e. (1 - 8 / v) * (k / s * log n) ≤ log count
      by_cases hv8 : v ≤ 8
      · have h1 : 1 - 8 / (v : ℝ) ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ hv_pos_R, one_mul]
          exact_mod_cast hv8
        have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hn_pos)
        have hlogc_nonneg : 0 ≤ Real.log (partitionCount s n k : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hcount_pos)
        have hks_nonneg : 0 ≤ (k : ℝ) / (s : ℝ) * Real.log (n : ℝ) := by positivity
        nlinarith only [h1, hlogc_nonneg, hks_nonneg]
      · push_neg at hv8
        have h1_sub_pos : 0 < 1 - 8 / (v : ℝ) := by
          rw [sub_pos, div_lt_one hv_pos_R]
          exact_mod_cast hv8
        have hlogn_le : Real.log (n : ℝ) ≤ (s : ℝ) * ((v : ℝ) + 1) ^ 2 * Real.log 2 := by
          have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (s * (v + 1) ^ 2) := by
            exact_mod_cast le_of_lt hn_lt_pow
          calc Real.log (n : ℝ)
              ≤ Real.log ((2 : ℝ) ^ (s * (v + 1) ^ 2)) :=
                Real.log_le_log (Nat.cast_pos.mpr (by omega)) hn_le
            _ = ((s * (v + 1) ^ 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
            _ = (s : ℝ) * ((v : ℝ) + 1) ^ 2 * Real.log 2 := by push_cast; ring
        have hks_logn_le : (k : ℝ) / (s : ℝ) * Real.log (n : ℝ) ≤
            (k : ℝ) * ((v : ℝ) + 1) ^ 2 * Real.log 2 := by
          have hs0 : (s : ℝ) ≠ 0 := ne_of_gt hs_pos_R
          calc (k : ℝ) / (s : ℝ) * Real.log (n : ℝ)
              ≤ (k : ℝ) / (s : ℝ) * ((s : ℝ) * ((v : ℝ) + 1) ^ 2 * Real.log 2) :=
                mul_le_mul_of_nonneg_left hlogn_le (by positivity)
            _ = (k : ℝ) * ((v : ℝ) + 1) ^ 2 * Real.log 2 := by field_simp
        have hlog_from_pow :
            (m : ℝ) * (Real.log (S.card : ℝ) - Real.log (m : ℝ)) ≤
              Real.log (partitionCount s n k : ℝ) := by
          have hR : ((S.card : ℝ) ^ m) ≤ (m : ℝ) ^ m * (partitionCount s n k : ℝ) := by
            exact_mod_cast hpow_le_mul_count
          have hlog := Real.log_le_log (pow_pos (Nat.cast_pos.mpr (by omega)) m) hR
          rw [Real.log_pow, Real.log_mul (pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega)))
            (Nat.cast_ne_zero.mpr (by omega)), Real.log_pow] at hlog
          linarith
        have hlogS_ge : ((v : ℝ) ^ 2 - (v : ℝ) - 3) * Real.log 2 ≤ Real.log (S.card : ℝ) := by
          have hE1_eq : ((E - 1 : ℕ) : ℝ) = (v : ℝ) ^ 2 - (v : ℝ) - 3 := by
            have hNat : E - 1 + (v + 3) = v ^ 2 := by omega
            have hR : ((E - 1 : ℕ) : ℝ) + ((v : ℝ) + 3) = (v : ℝ) ^ 2 := by exact_mod_cast hNat
            linarith
          have hS_le : (2 : ℝ) ^ (E - 1) ≤ (S.card : ℝ) := by exact_mod_cast hS_card_ge
          calc ((v : ℝ) ^ 2 - (v : ℝ) - 3) * Real.log 2
              = ((E - 1 : ℕ) : ℝ) * Real.log 2 := by rw [hE1_eq]
            _ = Real.log ((2 : ℝ) ^ (E - 1)) := (Real.log_pow 2 (E - 1)).symm
            _ ≤ Real.log (S.card : ℝ) := Real.log_le_log (by positivity) hS_le
        have hlogm_le : Real.log (m : ℝ) ≤ (v : ℝ) * Real.log 2 := by
          have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ v := by exact_mod_cast hm_le_pow
          calc Real.log (m : ℝ)
              ≤ Real.log ((2 : ℝ) ^ v) := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hm_le
            _ = (v : ℝ) * Real.log 2 := Real.log_pow 2 v
        have hm_ge : (k : ℝ) * (1 - 1 / (3 * (v : ℝ))) ≤ (m : ℝ) := by
          have hkr : 3 * (v : ℝ) * (r : ℝ) ≤ (k : ℝ) := by
            have h1 : 3 * v * r ≤ k :=
              le_trans (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 3 (Nat.le_succ v))) hr_le_k
            exact_mod_cast h1
          have hmk : (m : ℝ) + (r : ℝ) = (k : ℝ) := by exact_mod_cast hm_add
          have hr_bound : (r : ℝ) ≤ (k : ℝ) / (3 * (v : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]
            linarith
          have hkr_eq : (k : ℝ) * (1 - 1 / (3 * (v : ℝ))) = (k : ℝ) - (k : ℝ) / (3 * (v : ℝ)) := by
            ring
          linarith
        have hquad_pos : 0 ≤ (v : ℝ) ^ 2 - 2 * (v : ℝ) - 3 := by
          have hvR : (5 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv5
          nlinarith only [hvR]
        have hlogc_ge :
            (k : ℝ) * (1 - 1 / (3 * (v : ℝ))) * ((v : ℝ) ^ 2 - 2 * (v : ℝ) - 3) * Real.log 2 ≤
              Real.log (partitionCount s n k : ℝ) := by
          have hdiff : ((v : ℝ) ^ 2 - 2 * (v : ℝ) - 3) * Real.log 2 ≤
              Real.log (S.card : ℝ) - Real.log (m : ℝ) := by linarith
          calc (k : ℝ) * (1 - 1 / (3 * (v : ℝ))) * ((v : ℝ) ^ 2 - 2 * (v : ℝ) - 3) * Real.log 2
              = ((k : ℝ) * (1 - 1 / (3 * (v : ℝ)))) * (((v : ℝ) ^ 2 - 2 * (v : ℝ) - 3) * Real.log 2) := by
                ring
            _ ≤ (m : ℝ) * (Real.log (S.card : ℝ) - Real.log (m : ℝ)) :=
                mul_le_mul hm_ge hdiff (by positivity) (Nat.cast_nonneg m)
            _ ≤ Real.log (partitionCount s n k : ℝ) := hlog_from_pow
        have hpoly :
            (1 - 8 / (v : ℝ)) * ((v : ℝ) + 1) ^ 2 ≤
              (1 - 1 / (3 * (v : ℝ))) * ((v : ℝ) ^ 2 - 2 * (v : ℝ) - 3) := by
          have h3v : (0 : ℝ) < 3 * (v : ℝ) := by positivity
          rw [← mul_le_mul_iff_right₀ h3v]
          have hv0 : (v : ℝ) ≠ 0 := ne_of_gt hv_pos_R
          have hL : 3 * (v : ℝ) * ((1 - 8 / (v : ℝ)) * ((v : ℝ) + 1) ^ 2) =
              3 * ((v : ℝ) - 8) * ((v : ℝ) + 1) ^ 2 := by field_simp
          have hR : 3 * (v : ℝ) * ((1 - 1 / (3 * (v : ℝ))) * ((v : ℝ) ^ 2 - 2 * (v : ℝ) - 3)) =
              (3 * (v : ℝ) - 1) * ((v : ℝ) ^ 2 - 2 * (v : ℝ) - 3) := by field_simp
          rw [hL, hR]
          nlinarith only [hv_pos_R]
        have hfinal :
            (1 - 8 / (v : ℝ)) * ((k : ℝ) / (s : ℝ) * Real.log (n : ℝ)) ≤
              Real.log (partitionCount s n k : ℝ) := by
          calc (1 - 8 / (v : ℝ)) * ((k : ℝ) / (s : ℝ) * Real.log (n : ℝ))
              ≤ (1 - 8 / (v : ℝ)) * ((k : ℝ) * ((v : ℝ) + 1) ^ 2 * Real.log 2) :=
                mul_le_mul_of_nonneg_left hks_logn_le (le_of_lt h1_sub_pos)
            _ = (k : ℝ) * ((1 - 8 / (v : ℝ)) * ((v : ℝ) + 1) ^ 2) * Real.log 2 := by ring
            _ ≤ (k : ℝ) * ((1 - 1 / (3 * (v : ℝ))) * ((v : ℝ) ^ 2 - 2 * (v : ℝ) - 3)) * Real.log 2 := by
                have hklog : 0 ≤ (k : ℝ) * Real.log 2 := by positivity
                nlinarith only [hpoly, hklog]
            _ = (k : ℝ) * (1 - 1 / (3 * (v : ℝ))) * ((v : ℝ) ^ 2 - 2 * (v : ℝ) - 3) * Real.log 2 := by
                ring
            _ ≤ Real.log (partitionCount s n k : ℝ) := hlogc_ge
        linarith
    · -- Upper bound: log count - k / s * log n ≤ (8 / v) * (k / s * log n)
      have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn_pos)
      have hks_nonneg : 0 ≤ (k : ℝ) / (s : ℝ) * Real.log (n : ℝ) := by positivity
      have hrhs_nonneg : 0 ≤ 8 / (v : ℝ) * ((k : ℝ) / (s : ℝ) * Real.log (n : ℝ)) := by positivity
      linarith
