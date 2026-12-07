import OMAStatements.S_mo_169123

open OMA.S_mo_169123

namespace OMA.P_mo_169123

open scoped BigOperators

/-! ### Part 1: Analytic and binomial inequalities -/

lemma choose_le_exp_mul_div_pow (a b : ℕ) (hb : 0 < b) :
    (a.choose b : ℝ) ≤ (Real.exp 1 * (a : ℝ) / (b : ℝ)) ^ b := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hfact_pos : (0 : ℝ) < (b.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos b)
  have h1 : (b : ℝ) ^ b / (b.factorial : ℝ) ≤ Real.exp (b : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg b) (b + 1)
    have hmem : b ∈ Finset.range (b + 1) := Finset.mem_range.mpr (Nat.lt_succ_self b)
    have hsingle : (b : ℝ) ^ b / (b.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (b + 1), (b : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (b : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => div_nonneg (pow_nonneg (Nat.cast_nonneg b) i) (Nat.cast_nonneg _)) hmem
    exact hsingle.trans hsum
  have h2 : Real.exp (b : ℝ) = (Real.exp 1) ^ b := by
    rw [← Real.exp_nat_mul, mul_one]
  have h3 : (b : ℝ) ^ b ≤ (Real.exp 1) ^ b * (b.factorial : ℝ) := by
    rw [h2] at h1
    exact (div_le_iff₀ hfact_pos).mp h1
  have h4 : (b.factorial : ℝ) * (a.choose b : ℝ) ≤ (a : ℝ) ^ b := by
    have hnat : b.factorial * a.choose b ≤ a ^ b := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow a b
    exact_mod_cast hnat
  have h5 : (a.choose b : ℝ) * (b : ℝ) ^ b ≤ (Real.exp 1 * (a : ℝ)) ^ b := by
    calc (a.choose b : ℝ) * (b : ℝ) ^ b
        ≤ (a.choose b : ℝ) * ((Real.exp 1) ^ b * (b.factorial : ℝ)) := by
          gcongr
      _ = (Real.exp 1) ^ b * ((b.factorial : ℝ) * (a.choose b : ℝ)) := by ring
      _ ≤ (Real.exp 1) ^ b * (a : ℝ) ^ b := by gcongr
      _ = (Real.exp 1 * (a : ℝ)) ^ b := by rw [mul_pow]
  rw [div_pow, le_div_iff₀ (pow_pos hb_pos b)]
  exact h5

lemma geom_half_sum_eq (k : ℕ) :
    ∑ s ∈ Finset.Icc 1 k, ((1 / 2 : ℝ) ^ s) = 1 - (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]
    ring

lemma geom_half_sum_lt_one (k : ℕ) :
    ∑ s ∈ Finset.Icc 1 k, ((1 / 2 : ℝ) ^ s) < 1 := by
  rw [geom_half_sum_eq]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  linarith

lemma term_le_half_pow {n k d m s r : ℕ} {ε : ℝ}
    (hk : 1 ≤ k) (hn : 2 * k ≤ n) (hε0 : 0 < ε)
    (hs1 : 1 ≤ s) (hsk : s ≤ k)
    (hd_lo : 8 * Real.log ((n : ℝ) / k) < ε * (d : ℝ))
    (hd_lt_m : d < m)
    (hmd : Real.exp 2 * (k : ℝ) * (d : ℝ) / ε ≤ (m : ℝ) - (d : ℝ))
    (hr_ge : ε * (d : ℝ) * (s : ℝ) ≤ (r : ℝ)) :
    (n.choose s : ℝ) * ((s * d).choose r : ℝ) *
      (((s * d : ℕ) : ℝ) / ((m - d : ℕ) : ℝ)) ^ r ≤ (1 / 2 : ℝ) ^ s := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_ge2 : (2 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast hn
  have hL_gt : (0.6931471803 : ℝ) < Real.log ((n : ℝ) / (k : ℝ)) := by
    calc (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      _ ≤ Real.log ((n : ℝ) / (k : ℝ)) := Real.log_le_log (by norm_num) hnk_ge2
  have hεd_gt5 : (5 : ℝ) < ε * (d : ℝ) := by linarith
  have hd_pos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst hd0
    simp at hεd_gt5
    linarith
  have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hr_pos : 0 < r := by
    have : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (by positivity) hr_ge
    exact Nat.cast_pos.mp this
  have hmd_cast : ((m - d : ℕ) : ℝ) = (m : ℝ) - (d : ℝ) := Nat.cast_sub (le_of_lt hd_lt_m)
  have hmd_pos : (0 : ℝ) < (m : ℝ) - (d : ℝ) := by
    rw [← hmd_cast]
    exact Nat.cast_pos.mpr (by omega)
  have hcho1 : (n.choose s : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s :=
    choose_le_exp_mul_div_pow n s (by omega)
  have hcho2 : ((s * d).choose r : ℝ) ≤ (Real.exp 1 * ((s * d : ℕ) : ℝ) / (r : ℝ)) ^ r :=
    choose_le_exp_mul_div_pow (s * d) r hr_pos
  have hbase_le : (Real.exp 1 * ((s * d : ℕ) : ℝ) / (r : ℝ)) *
      (((s * d : ℕ) : ℝ) / ((m - d : ℕ) : ℝ)) ≤ ((s : ℝ) / (k : ℝ)) * Real.exp (-1) := by
    rw [hmd_cast, Nat.cast_mul]
    have hstep1 : Real.exp 1 * ((s : ℝ) * (d : ℝ)) / (r : ℝ) ≤ Real.exp 1 / ε := by
      have h1 : Real.exp 1 * ((s : ℝ) * (d : ℝ)) / (r : ℝ) ≤
          Real.exp 1 * ((s : ℝ) * (d : ℝ)) / (ε * (d : ℝ) * (s : ℝ)) := by
        gcongr
      have h2 : Real.exp 1 * ((s : ℝ) * (d : ℝ)) / (ε * (d : ℝ) * (s : ℝ)) = Real.exp 1 / ε := by
        field_simp
      exact h1.trans_eq h2
    have hstep2 : ((s : ℝ) * (d : ℝ)) / ((m : ℝ) - (d : ℝ)) ≤
        ((s : ℝ) * (d : ℝ)) / (Real.exp 2 * (k : ℝ) * (d : ℝ) / ε) := by
      gcongr
    have hstep3 : (Real.exp 1 / ε) * (((s : ℝ) * (d : ℝ)) / (Real.exp 2 * (k : ℝ) * (d : ℝ) / ε)) =
        ((s : ℝ) / (k : ℝ)) * Real.exp (-1) := by
      have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have hexpm1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      rw [hexp2, hexpm1]
      have he1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp
    calc (Real.exp 1 * ((s : ℝ) * (d : ℝ)) / (r : ℝ)) * (((s : ℝ) * (d : ℝ)) / ((m : ℝ) - (d : ℝ)))
        ≤ (Real.exp 1 / ε) * (((s : ℝ) * (d : ℝ)) / (Real.exp 2 * (k : ℝ) * (d : ℝ) / ε)) := by
          gcongr
      _ = ((s : ℝ) / (k : ℝ)) * Real.exp (-1) := hstep3
  have hbase_pos : 0 < ((s : ℝ) / (k : ℝ)) * Real.exp (-1) := by positivity
  have hsk_le1 : (s : ℝ) / (k : ℝ) ≤ 1 := by
    rw [div_le_one hk_pos]
    exact_mod_cast hsk
  have hexpm1_le1 : Real.exp (-1) ≤ 1 := by
    rw [Real.exp_le_one_iff]; norm_num
  have hbase_le1 : ((s : ℝ) / (k : ℝ)) * Real.exp (-1) ≤ 1 := by
    calc ((s : ℝ) / (k : ℝ)) * Real.exp (-1) ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1
  have hpart2 : ((s * d).choose r : ℝ) * (((s * d : ℕ) : ℝ) / ((m - d : ℕ) : ℝ)) ^ r ≤
      (((s : ℝ) / (k : ℝ)) * Real.exp (-1)) ^ (ε * (d : ℝ) * (s : ℝ)) := by
    calc ((s * d).choose r : ℝ) * (((s * d : ℕ) : ℝ) / ((m - d : ℕ) : ℝ)) ^ r
        ≤ (Real.exp 1 * ((s * d : ℕ) : ℝ) / (r : ℝ)) ^ r *
            (((s * d : ℕ) : ℝ) / ((m - d : ℕ) : ℝ)) ^ r := by gcongr
      _ = ((Real.exp 1 * ((s * d : ℕ) : ℝ) / (r : ℝ)) *
            (((s * d : ℕ) : ℝ) / ((m - d : ℕ) : ℝ))) ^ r := by rw [← mul_pow]
      _ ≤ (((s : ℝ) / (k : ℝ)) * Real.exp (-1)) ^ r := by gcongr
      _ = (((s : ℝ) / (k : ℝ)) * Real.exp (-1)) ^ (r : ℝ) := (Real.rpow_natCast _ r).symm
      _ ≤ (((s : ℝ) / (k : ℝ)) * Real.exp (-1)) ^ (ε * (d : ℝ) * (s : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1 hr_ge
  have hpart2_pow : (((s : ℝ) / (k : ℝ)) * Real.exp (-1)) ^ (ε * (d : ℝ) * (s : ℝ)) =
      ((((s : ℝ) / (k : ℝ)) * Real.exp (-1)) ^ (ε * (d : ℝ))) ^ s := by
    rw [Real.rpow_mul hbase_pos.le, Real.rpow_natCast]
  have hinner : (Real.exp 1 * (n : ℝ) / (s : ℝ)) *
      (((s : ℝ) / (k : ℝ)) * Real.exp (-1)) ^ (ε * (d : ℝ)) ≤ 1 / 2 := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    have hsk_pow : ((s : ℝ) / (k : ℝ)) ^ (ε * (d : ℝ)) ≤ (s : ℝ) / (k : ℝ) := by
      have hsplit : ((s : ℝ) / (k : ℝ)) ^ (ε * (d : ℝ)) =
          ((s : ℝ) / (k : ℝ)) ^ (1 : ℝ) * ((s : ℝ) / (k : ℝ)) ^ (ε * (d : ℝ) - 1) := by
        rw [← Real.rpow_add (by positivity)]
        congr 1; ring
      rw [hsplit, Real.rpow_one]
      have hle1 : ((s : ℝ) / (k : ℝ)) ^ (ε * (d : ℝ) - 1) ≤ 1 :=
        Real.rpow_le_one (by positivity) hsk_le1 (by linarith)
      calc ((s : ℝ) / (k : ℝ)) * ((s : ℝ) / (k : ℝ)) ^ (ε * (d : ℝ) - 1)
          ≤ ((s : ℝ) / (k : ℝ)) * 1 := by gcongr
        _ = (s : ℝ) / (k : ℝ) := mul_one _
    have hexp_pow : (Real.exp (-1)) ^ (ε * (d : ℝ)) = Real.exp (-(ε * (d : ℝ))) := by
      rw [← Real.exp_mul]; ring_nf
    rw [hexp_pow]
    have h1 : (Real.exp 1 * (n : ℝ) / (s : ℝ)) *
        (((s : ℝ) / (k : ℝ)) ^ (ε * (d : ℝ)) * Real.exp (-(ε * (d : ℝ)))) ≤
        (Real.exp 1 * (n : ℝ) / (s : ℝ)) * (((s : ℝ) / (k : ℝ)) * Real.exp (-(ε * (d : ℝ)))) := by
      gcongr
    have h2 : (Real.exp 1 * (n : ℝ) / (s : ℝ)) * (((s : ℝ) / (k : ℝ)) * Real.exp (-(ε * (d : ℝ)))) =
        Real.exp (1 + Real.log ((n : ℝ) / (k : ℝ)) - ε * (d : ℝ)) := by
      have hnk_pos : (0 : ℝ) < (n : ℝ) / (k : ℝ) := by positivity
      have hlog : Real.exp (Real.log ((n : ℝ) / (k : ℝ))) = (n : ℝ) / (k : ℝ) :=
        Real.exp_log hnk_pos
      rw [show (1 : ℝ) + Real.log ((n : ℝ) / (k : ℝ)) - ε * (d : ℝ) =
        1 + Real.log ((n : ℝ) / (k : ℝ)) + -(ε * (d : ℝ)) by ring]
      rw [Real.exp_add, Real.exp_add, hlog]
      field_simp
    have h3 : Real.exp (1 + Real.log ((n : ℝ) / (k : ℝ)) - ε * (d : ℝ)) ≤ Real.exp (-1) := by
      apply Real.exp_le_exp.mpr
      linarith
    have h4 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      exact one_div_le_one_div_of_le (by norm_num) he.le
    exact h1.trans (h2.le.trans (h3.trans h4))
  calc (n.choose s : ℝ) * ((s * d).choose r : ℝ) *
        (((s * d : ℕ) : ℝ) / ((m - d : ℕ) : ℝ)) ^ r
      = (n.choose s : ℝ) * (((s * d).choose r : ℝ) *
          (((s * d : ℕ) : ℝ) / ((m - d : ℕ) : ℝ)) ^ r) := by ring
    _ ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s *
          ((((s : ℝ) / (k : ℝ)) * Real.exp (-1)) ^ (ε * (d : ℝ))) ^ s := by
        rw [← hpart2_pow]
        gcongr
    _ = ((Real.exp 1 * (n : ℝ) / (s : ℝ)) *
          (((s : ℝ) / (k : ℝ)) * Real.exp (-1)) ^ (ε * (d : ℝ))) ^ s := by rw [← mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ s := by gcongr

/-! ### Part 2: Finite counting of repeat-constrained prefixes -/

def ValidPrefix (d m : ℕ) (R : Finset ℕ) (k : ℕ) (p : Fin k → Fin m) : Prop :=
  (∀ i j : Fin k, i.val / d = j.val / d → p i = p j → i = j) ∧
  (∀ j : Fin k, j.val ∈ R → ∃ i : Fin k, i.val < j.val ∧ p i = p j)

lemma prod_range_sub_eq_descFactorial (m d : ℕ) :
    ∏ j ∈ Finset.range d, (m - j) = m.descFactorial d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, mul_comm]

lemma prod_range_mul_mod_eq_descFactorial_pow (m d s : ℕ) (hd : 0 < d) :
    ∏ j ∈ Finset.range (s * d), (m - j % d) = (m.descFactorial d) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
    congr 1
    calc ∏ x ∈ Finset.range d, (m - (s * d + x) % d)
        = ∏ x ∈ Finset.range d, (m - x) := by
          apply Finset.prod_congr rfl
          intro x hx
          have hxlt : x < d := Finset.mem_range.mp hx
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hxlt]
      _ = m.descFactorial d := prod_range_sub_eq_descFactorial m d

lemma card_block_indices (d k : ℕ) (hd : 0 < d) :
    (Finset.univ.filter (fun i : Fin k => i.val / d = k / d)).card = k % d := by
  let f : Fin (k % d) → Fin k := fun t =>
    ⟨(k / d) * d + t.val, by
      have h1 : t.val < k % d := t.isLt
      have h2 : d * (k / d) + k % d = k := Nat.div_add_mod k d
      rw [mul_comm]
      omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hval : (k / d) * d + a.val = (k / d) * d + b.val := congrArg Fin.val hab
    exact Fin.ext (by omega)
  have hrange : Finset.univ.image f = Finset.univ.filter (fun i : Fin k => i.val / d = k / d) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨t, rfl⟩
      show ((k / d) * d + t.val) / d = k / d
      have ht : t.val < d := lt_of_lt_of_le t.isLt (le_of_lt (Nat.mod_lt k hd))
      rw [mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt ht, add_zero]
    · intro hi
      have hmod : i.val % d < k % d := by
        have h1 : d * (i.val / d) + i.val % d = i.val := Nat.div_add_mod i.val d
        have h2 : d * (k / d) + k % d = k := Nat.div_add_mod k d
        have h3 : i.val < k := i.isLt
        rw [hi] at h1
        omega
      refine ⟨⟨i.val % d, hmod⟩, ?_⟩
      ext
      show (k / d) * d + i.val % d = i.val
      have h1 : d * (i.val / d) + i.val % d = i.val := Nat.div_add_mod i.val d
      rw [← hi, mul_comm]
      omega
  rw [← hrange, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

lemma card_validPrefix_succ_le (d m s : ℕ) (R : Finset ℕ) (k : ℕ)
    (hd : 0 < d) (hks : k < s * d) :
    letI := Classical.decPred (ValidPrefix d m R (k + 1))
    letI := Classical.decPred (ValidPrefix d m R k)
    (Finset.univ.filter (ValidPrefix d m R (k + 1))).card ≤
      (Finset.univ.filter (ValidPrefix d m R k)).card *
        (if k ∈ R then s * d else m - k % d) := by
  classical
  let A := Finset.univ.filter (ValidPrefix d m R (k + 1))
  let B := Finset.univ.filter (ValidPrefix d m R k)
  have hmaps : ∀ p ∈ A, Fin.init p ∈ B := by
    intro p hp
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, ValidPrefix] at hp ⊢
    refine ⟨?_, ?_⟩
    · intro i j hdiv hpeq
      have h := hp.1 i.castSucc j.castSucc hdiv hpeq
      exact Fin.castSucc_inj.mp h
    · intro j hj
      obtain ⟨i, hilt, hpeq⟩ := hp.2 j.castSucc hj
      have hi_lt_k : i.val < k := lt_trans hilt j.isLt
      exact ⟨⟨i.val, hi_lt_k⟩, hilt, hpeq⟩
  have hfiber : ∀ q ∈ B, (A.filter (fun p => Fin.init p = q)).card ≤
      (if k ∈ R then s * d else m - k % d) := by
    intro q hq
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, ValidPrefix] at hq
    let proj : (Fin (k + 1) → Fin m) → Fin m := fun p => p (Fin.last k)
    have hinj : Set.InjOn proj (A.filter (fun p => Fin.init p = q)) := by
      intro p₁ hp₁ p₂ hp₂ hlast
      simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      funext i
      refine Fin.lastCases ?_ ?_ i
      · exact hlast
      · intro j
        have h1 : p₁ j.castSucc = Fin.init p₁ j := rfl
        have h2 : p₂ j.castSucc = Fin.init p₂ j := rfl
        rw [h1, h2, hp₁.2, hp₂.2]
    rw [← Finset.card_image_of_injOn hinj]
    split_ifs with hkR
    · have hsub : (A.filter (fun p => Fin.init p = q)).image proj ⊆ Finset.univ.image q := by
        intro v hv
        simp only [Finset.mem_image, Finset.mem_filter] at hv
        obtain ⟨p, ⟨hpA, hinit⟩, rfl⟩ := hv
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, ValidPrefix] at hpA
        obtain ⟨i, hilt, hpeq⟩ := hpA.2 (Fin.last k) hkR
        have hilt' : i.val < k := hilt
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨⟨i.val, hilt'⟩, ?_⟩
        rw [← hinit]
        exact hpeq
      calc ((A.filter (fun p => Fin.init p = q)).image proj).card
          ≤ (Finset.univ.image q).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := by simp
        _ ≤ s * d := le_of_lt hks
    · let block := Finset.univ.filter (fun i : Fin k => i.val / d = k / d)
      let forbidden := block.image q
      have hsub : (A.filter (fun p => Fin.init p = q)).image proj ⊆ Finset.univ \ forbidden := by
        intro v hv
        simp only [Finset.mem_image, Finset.mem_filter] at hv
        obtain ⟨p, ⟨hpA, hinit⟩, rfl⟩ := hv
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, ValidPrefix] at hpA
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, forbidden, Finset.mem_image,
          block, Finset.mem_filter, not_exists, not_and]
        intro i hi hqi
        have hpeq : p i.castSucc = p (Fin.last k) := by
          have : p i.castSucc = Fin.init p i := rfl
          rw [this, hinit, hqi]
        have heq := hpA.1 i.castSucc (Fin.last k) hi hpeq
        have hval : i.val = k := congrArg Fin.val heq
        exact absurd hval (ne_of_lt i.isLt)
      have hq_inj : Set.InjOn q block := by
        intro i hi j hj hqeq
        simp only [Finset.mem_coe, block, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        exact hq.1 i j (hi.trans hj.symm) hqeq
      have hforb_card : forbidden.card = k % d := by
        rw [Finset.card_image_of_injOn hq_inj]
        exact card_block_indices d k hd
      calc ((A.filter (fun p => Fin.init p = q)).image proj).card
          ≤ (Finset.univ \ forbidden).card := Finset.card_le_card hsub
        _ = (Finset.univ : Finset (Fin m)).card - forbidden.card := by
            rw [Finset.card_sdiff, Finset.inter_univ]
        _ = m - k % d := by rw [Finset.card_univ, Fintype.card_fin, hforb_card]
  calc A.card = ∑ q ∈ B, (A.filter (fun p => Fin.init p = q)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _q ∈ B, (if k ∈ R then s * d else m - k % d) := Finset.sum_le_sum hfiber
    _ = B.card * (if k ∈ R then s * d else m - k % d) := by rw [Finset.sum_const, smul_eq_mul]

lemma card_validPrefix_mul_prod_le (d m s : ℕ) (R : Finset ℕ) (k : ℕ)
    (hd : 0 < d) (hks : k ≤ s * d) :
    letI := Classical.decPred (ValidPrefix d m R k)
    (Finset.univ.filter (ValidPrefix d m R k)).card *
      (∏ j ∈ (Finset.range k).filter (· ∈ R), (m - j % d)) ≤
      (s * d) ^ (((Finset.range k).filter (· ∈ R)).card) *
      (∏ j ∈ Finset.range k, (m - j % d)) := by
  classical
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.filter_empty, Finset.prod_empty, Finset.card_empty,
      pow_zero, mul_one, one_mul]
    calc (Finset.univ.filter (ValidPrefix d m R 0)).card
        ≤ (Finset.univ : Finset (Fin 0 → Fin m)).card := Finset.card_filter_le _ _
      _ = 1 := by simp
  | succ k ih =>
    have hstep := card_validPrefix_succ_le d m s R k hd (by omega)
    have hih := ih (by omega)
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs at hstep ⊢ with hkR
    · have hk_notmem : k ∉ (Finset.range k).filter (· ∈ R) := by
        simp [Finset.mem_range]
      rw [Finset.prod_insert hk_notmem, Finset.card_insert_of_notMem hk_notmem,
        pow_succ, Finset.prod_insert (by simp : k ∉ Finset.range k)]
      calc (Finset.univ.filter (ValidPrefix d m R (k + 1))).card *
            ((m - k % d) * ∏ j ∈ (Finset.range k).filter (· ∈ R), (m - j % d))
          ≤ ((Finset.univ.filter (ValidPrefix d m R k)).card * (s * d)) *
            ((m - k % d) * ∏ j ∈ (Finset.range k).filter (· ∈ R), (m - j % d)) := by
              exact Nat.mul_le_mul_right _ hstep
        _ = (s * d) * (m - k % d) *
            ((Finset.univ.filter (ValidPrefix d m R k)).card *
              ∏ j ∈ (Finset.range k).filter (· ∈ R), (m - j % d)) := by ring
        _ ≤ (s * d) * (m - k % d) *
            ((s * d) ^ ((Finset.range k).filter (· ∈ R)).card *
              ∏ j ∈ Finset.range k, (m - j % d)) := Nat.mul_le_mul_left _ hih
        _ = (s * d) ^ ((Finset.range k).filter (· ∈ R)).card * (s * d) *
            ((m - k % d) * ∏ j ∈ Finset.range k, (m - j % d)) := by ring
    · rw [Finset.prod_insert (by simp : k ∉ Finset.range k)]
      calc (Finset.univ.filter (ValidPrefix d m R (k + 1))).card *
            ∏ j ∈ (Finset.range k).filter (· ∈ R), (m - j % d)
          ≤ ((Finset.univ.filter (ValidPrefix d m R k)).card * (m - k % d)) *
            ∏ j ∈ (Finset.range k).filter (· ∈ R), (m - j % d) :=
              Nat.mul_le_mul_right _ hstep
        _ = (m - k % d) * ((Finset.univ.filter (ValidPrefix d m R k)).card *
            ∏ j ∈ (Finset.range k).filter (· ∈ R), (m - j % d)) := by ring
        _ ≤ (m - k % d) * ((s * d) ^ ((Finset.range k).filter (· ∈ R)).card *
            ∏ j ∈ Finset.range k, (m - j % d)) := Nat.mul_le_mul_left _ hih
        _ = (s * d) ^ ((Finset.range k).filter (· ∈ R)).card *
            ((m - k % d) * ∏ j ∈ Finset.range k, (m - j % d)) := by ring

lemma card_validPrefix_bound (d m s : ℕ) (R : Finset ℕ) (hd : 0 < d)
    (hR : R ⊆ Finset.range (s * d)) :
    letI := Classical.decPred (ValidPrefix d m R (s * d))
    (Finset.univ.filter (ValidPrefix d m R (s * d))).card * (m - d) ^ R.card ≤
      (s * d) ^ R.card * (m.descFactorial d) ^ s := by
  classical
  have hfilt : (Finset.range (s * d)).filter (· ∈ R) = R := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun hx => ⟨hR hx, hx⟩⟩
  have h1 := card_validPrefix_mul_prod_le d m s R (s * d) hd le_rfl
  rw [hfilt, prod_range_mul_mod_eq_descFactorial_pow m d s hd] at h1
  have h2 : (m - d) ^ R.card ≤ ∏ j ∈ R, (m - j % d) := by
    calc (m - d) ^ R.card = ∏ _j ∈ R, (m - d) := by rw [Finset.prod_const]
      _ ≤ ∏ j ∈ R, (m - j % d) := by
          apply Finset.prod_le_prod'
          intro j _
          exact Nat.sub_le_sub_left (le_of_lt (Nat.mod_lt j hd)) m
  exact (Nat.mul_le_mul_left _ h2).trans h1

/-! ### Part 3: Bipartite graphs from embeddings and union bound -/

def adjOf {n m d : ℕ} (f : Fin n → (Fin d ↪ Fin m)) (u : Fin n) (v : Fin m) : Prop :=
  ∃ i : Fin d, f u i = v

lemma isLeftDRegular_adjOf {n m d : ℕ} (f : Fin n → (Fin d ↪ Fin m)) :
    IsLeftDRegular (adjOf f) d := by
  intro u
  have hset : {v : Fin m | adjOf f u v} = Set.range (f u) := by
    ext v; simp [adjOf]
  rw [hset, Set.ncard_range_of_injective (f u).injective]
  simp

def flattenEmb {n m d s : ℕ} (hd : 0 < d) (S : Finset (Fin n)) (eS : Fin s ≃ S)
    (f : Fin n → (Fin d ↪ Fin m)) : Fin (s * d) → Fin m :=
  fun j => f (eS ⟨j.val / d, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using j.isLt)⟩).val
    ⟨j.val % d, Nat.mod_lt _ hd⟩

def repIndices {N m : ℕ} (p : Fin N → Fin m) : Finset ℕ :=
  (Finset.univ.filter (fun j : Fin N => ∃ i : Fin N, i.val < j.val ∧ p i = p j)).image Fin.val

lemma card_image_add_card_repIndices {N m : ℕ} (p : Fin N → Fin m) :
    (Finset.univ.image p).card + (repIndices p).card = N := by
  classical
  let A := Finset.univ.filter (fun j : Fin N => ∃ i : Fin N, i.val < j.val ∧ p i = p j)
  have hrep : (repIndices p).card = A.card := by
    unfold repIndices
    convert Finset.card_image_of_injective _ Fin.val_injective
  rw [hrep]
  have hinj : Set.InjOn p (Aᶜ : Finset (Fin N)) := by
    intro i hi j hj hpij
    simp only [Finset.mem_coe, Finset.mem_compl, A, Finset.mem_filter, Finset.mem_univ,
      true_and, not_exists, not_and] at hi hj
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact absurd hpij (hj i hlt)
    · exact Fin.ext heq
    · exact absurd hpij.symm (hi j hgt)
  have himg : (Aᶜ : Finset (Fin N)).image p = Finset.univ.image p := by
    ext v
    simp only [Finset.mem_image, Finset.mem_compl, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, _, rfl⟩; exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      let S_v := Finset.univ.filter (fun i : Fin N => p i = p j)
      have hne : S_v.Nonempty := ⟨j, by simp [S_v]⟩
      let j₀ := S_v.min' hne
      have hj₀_mem : j₀ ∈ S_v := Finset.min'_mem S_v hne
      have hpj₀ : p j₀ = p j := (Finset.mem_filter.mp hj₀_mem).2
      refine ⟨j₀, ?_, hpj₀⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
      intro i hilt hpi
      have hi_mem : i ∈ S_v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi.trans hpj₀⟩
      have hle : j₀ ≤ i := Finset.min'_le S_v i hi_mem
      exact absurd hle (not_le.mpr hilt)
  rw [← himg, Finset.card_image_of_injOn hinj]
  have hcompl := Finset.card_add_card_compl A
  rw [Fintype.card_fin] at hcompl
  omega

lemma neighbors_eq_image_flattenEmb {n m d s : ℕ} (hd : 0 < d) (S : Finset (Fin n)) (eS : Fin s ≃ S)
    (f : Fin n → (Fin d ↪ Fin m)) :
    neighbors (adjOf f) (S : Set (Fin n)) = ↑(Finset.univ.image (flattenEmb hd S eS f)) := by
  ext v
  simp only [neighbors, Set.mem_setOf_eq, Finset.mem_coe, adjOf, Finset.mem_image,
    Finset.mem_univ, true_and, flattenEmb]
  constructor
  · rintro ⟨u, hu, i, rfl⟩
    let a := eS.symm ⟨u, hu⟩
    have hlt : a.val * d + i.val < s * d := by
      have ha : a.val + 1 ≤ s := a.isLt
      have hi : i.val < d := i.isLt
      nlinarith
    refine ⟨⟨a.val * d + i.val, hlt⟩, ?_⟩
    have hdiv : (a.val * d + i.val) / d = a.val := by
      rw [mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt i.isLt, add_zero]
    have hmod : (a.val * d + i.val) % d = i.val := by
      rw [mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    have ha_eq : (⟨(a.val * d + i.val) / d,
        Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hlt)⟩ : Fin s) = a := Fin.ext hdiv
    have hi_eq : (⟨(a.val * d + i.val) % d, Nat.mod_lt _ hd⟩ : Fin d) = i := Fin.ext hmod
    rw [ha_eq, hi_eq]
    simp [a]
  · rintro ⟨j, rfl⟩
    exact ⟨(eS ⟨j.val / d, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using j.isLt)⟩).val,
      (eS _).property, ⟨j.val % d, Nat.mod_lt _ hd⟩, rfl⟩

lemma card_bad_SR_bound {n m d s : ℕ} (hd : 0 < d) (S : Finset (Fin n)) (hs : S.card = s)
    (eS : Fin s ≃ S) (R : Finset ℕ) (hR : R ⊆ Finset.range (s * d)) :
    letI := Classical.decPred
      (fun f : Fin n → (Fin d ↪ Fin m) => R ⊆ repIndices (flattenEmb hd S eS f))
    (Finset.univ.filter
      (fun f : Fin n → (Fin d ↪ Fin m) => R ⊆ repIndices (flattenEmb hd S eS f))).card *
      (m - d) ^ R.card ≤
      (s * d) ^ R.card * Fintype.card (Fin n → (Fin d ↪ Fin m)) := by
  classical
  let Ω := Fin n → (Fin d ↪ Fin m)
  let BadSR := Finset.univ.filter (fun f : Ω => R ⊆ repIndices (flattenEmb hd S eS f))
  let Rest := {u : Fin n // u ∉ S} → (Fin d ↪ Fin m)
  let phi : Ω → (Fin (s * d) → Fin m) × Rest :=
    fun f => (flattenEmb hd S eS f, fun u => f u.val)
  have hphi_inj : Function.Injective phi := by
    intro f₁ f₂ hfeq
    have h1 : flattenEmb hd S eS f₁ = flattenEmb hd S eS f₂ := congrArg Prod.fst hfeq
    have h2 : (fun u : {u : Fin n // u ∉ S} => f₁ u.val) =
        (fun u : {u : Fin n // u ∉ S} => f₂ u.val) := congrArg Prod.snd hfeq
    funext u
    by_cases hu : u ∈ S
    · apply DFunLike.ext
      intro i
      let a := eS.symm ⟨u, hu⟩
      have hlt : a.val * d + i.val < s * d := by
        have ha : a.val + 1 ≤ s := a.isLt
        have hi : i.val < d := i.isLt
        nlinarith
      have hj := congrFun h1 ⟨a.val * d + i.val, hlt⟩
      simp only [flattenEmb] at hj
      have hdiv : (a.val * d + i.val) / d = a.val := by
        rw [mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt i.isLt, add_zero]
      have hmod : (a.val * d + i.val) % d = i.val := by
        rw [mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.isLt]
      have ha_eq : (⟨(a.val * d + i.val) / d,
          Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hlt)⟩ : Fin s) = a := Fin.ext hdiv
      have hi_eq : (⟨(a.val * d + i.val) % d, Nat.mod_lt _ hd⟩ : Fin d) = i := Fin.ext hmod
      rw [ha_eq, hi_eq] at hj
      simpa [a] using hj
    · exact congrFun h2 ⟨u, hu⟩
  have hphi_sub : BadSR.image phi ⊆
      (Finset.univ.filter (ValidPrefix d m R (s * d))) ×ˢ (Finset.univ : Finset Rest) := by
    intro x hx
    simp only [Finset.mem_image, BadSR, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨f, hfR, rfl⟩ := hx
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
      phi, ValidPrefix]
    refine ⟨?_, ?_⟩
    · intro i j hdiv hpeq
      simp only [flattenEmb] at hpeq
      have hidx : (⟨i.val / d, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using i.isLt)⟩ : Fin s) =
          ⟨j.val / d, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using j.isLt)⟩ := Fin.ext hdiv
      rw [hidx] at hpeq
      have hmod := (f _).injective hpeq
      have hmodval : i.val % d = j.val % d := congrArg Fin.val hmod
      have hi := Nat.div_add_mod i.val d
      have hj := Nat.div_add_mod j.val d
      rw [hdiv, hmodval] at hi
      exact Fin.ext (by omega)
    · intro j hjR
      have hjrep := hfR hjR
      unfold repIndices at hjrep
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hjrep
      obtain ⟨j', ⟨i, hilt, hpeq⟩, hjeq⟩ := hjrep
      have : j' = j := Fin.ext hjeq
      subst this
      exact ⟨i, hilt, hpeq⟩
  have hcard_le : BadSR.card ≤
      (Finset.univ.filter (ValidPrefix d m R (s * d))).card * Fintype.card Rest := by
    calc BadSR.card = (BadSR.image phi).card := (Finset.card_image_of_injective _ hphi_inj).symm
      _ ≤ ((Finset.univ.filter (ValidPrefix d m R (s * d))) ×ˢ
            (Finset.univ : Finset Rest)).card := Finset.card_le_card hphi_sub
      _ = (Finset.univ.filter (ValidPrefix d m R (s * d))).card * Fintype.card Rest := by
          rw [Finset.card_product, Finset.card_univ]
  have hcard_rest : Fintype.card Rest = (m.descFactorial d) ^ (n - s) := by
    rw [Fintype.card_fun, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hs]
  have hcard_omega : Fintype.card Ω = (m.descFactorial d) ^ n := by
    rw [Fintype.card_fun, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
  have hs_le_n : s ≤ n := by
    rw [← hs]
    exact le_trans (Finset.card_le_univ S) (by simp)
  have hmain : BadSR.card * (m - d) ^ R.card ≤ (s * d) ^ R.card * Fintype.card Ω := by
    calc BadSR.card * (m - d) ^ R.card
        ≤ ((Finset.univ.filter (ValidPrefix d m R (s * d))).card * Fintype.card Rest) *
            (m - d) ^ R.card := Nat.mul_le_mul_right _ hcard_le
      _ = ((Finset.univ.filter (ValidPrefix d m R (s * d))).card * (m - d) ^ R.card) *
            (m.descFactorial d) ^ (n - s) := by rw [hcard_rest]; ring
      _ ≤ ((s * d) ^ R.card * (m.descFactorial d) ^ s) * (m.descFactorial d) ^ (n - s) :=
          Nat.mul_le_mul_right _ (card_validPrefix_bound d m s R hd hR)
      _ = (s * d) ^ R.card * ((m.descFactorial d) ^ s * (m.descFactorial d) ^ (n - s)) := by ring
      _ = (s * d) ^ R.card * (m.descFactorial d) ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hs_le_n]
      _ = (s * d) ^ R.card * Fintype.card Ω := by rw [hcard_omega]
  convert hmain using 2
  congr 1; ext f; simp [BadSR]

lemma exists_good_embedding {n k d m : ℕ} {ε : ℝ}
    (hk : 1 ≤ k) (hn : 2 * k ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hd_lo : 8 * Real.log ((n : ℝ) / k) < ε * (d : ℝ))
    (hd_lt_m : d < m)
    (hmd : Real.exp 2 * (k : ℝ) * (d : ℝ) / ε ≤ (m : ℝ) - (d : ℝ)) :
    ∃ f : Fin n → (Fin d ↪ Fin m), IsExpander (adjOf f) d k ε := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_ge2 : (2 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]; exact_mod_cast hn
  have hL_pos : (0 : ℝ) < Real.log ((n : ℝ) / (k : ℝ)) :=
    lt_trans (by norm_num) (lt_of_lt_of_le Real.log_two_gt_d9
      (Real.log_le_log (by norm_num) hnk_ge2))
  have hd_pos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst hd0
    simp at hd_lo
    linarith
  let Ω := Fin n → (Fin d ↪ Fin m)
  let rOf : ℕ → ℕ := fun s => Nat.ceil (ε * (d : ℝ) * (s : ℝ))
  let eOf : ∀ (s : ℕ) (S : Finset (Fin n)), S.card = s → (Fin s ≃ S) :=
    fun _ S hS => (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hS)).symm
  let Bad := Finset.univ.filter (fun f : Ω => ¬ IsExpander (adjOf f) d k ε)
  have hBad_cover : ∀ f ∈ Bad, ∃ s ∈ Finset.Icc 1 k,
      ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      ∃ R ∈ (Finset.range (s * d)).powersetCard (rOf s),
      ∃ hS : S.card = s,
      R ⊆ repIndices (flattenEmb hd_pos S (eOf s S hS) f) := by
    intro f hf
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, IsExpander, not_forall,
      not_lt] at hf
    obtain ⟨S_set, hSne, hScard, hNle⟩ := hf
    let S : Finset (Fin n) := S_set.toFinset
    have hS_coe : (S : Set (Fin n)) = S_set := Set.coe_toFinset S_set
    have hScard_eq : S.card = S_set.ncard := by
      rw [← hS_coe, Set.ncard_coe_finset]
    let s := S.card
    have hs1 : 1 ≤ s := by
      rw [Finset.one_le_card]
      obtain ⟨x, hx⟩ := hSne
      exact ⟨x, Set.mem_toFinset.mpr hx⟩
    have hsk : s ≤ k := hScard_eq.le.trans hScard
    have hs_mem : s ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hs1, hsk⟩
    have hS_mem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard s :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
    let p := flattenEmb hd_pos S (eOf s S rfl) f
    have hNcard : (neighbors (adjOf f) S_set).ncard = (Finset.univ.image p).card := by
      rw [← hS_coe, neighbors_eq_image_flattenEmb hd_pos S (eOf s S rfl) f, Set.ncard_coe_finset]
    have hsum := card_image_add_card_repIndices p
    have hrep_ge : ε * (d : ℝ) * (s : ℝ) ≤ ((repIndices p).card : ℝ) := by
      rw [hNcard, ← hScard_eq] at hNle
      have hsumR : ((Finset.univ.image p).card : ℝ) + ((repIndices p).card : ℝ) =
          (s : ℝ) * (d : ℝ) := by exact_mod_cast hsum
      linarith
    have hr_le_rep : rOf s ≤ (repIndices p).card := Nat.ceil_le.mpr hrep_ge
    obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hr_le_rep
    have hRrange : R ⊆ Finset.range (s * d) := by
      intro x hx
      have hxrep := hRsub hx
      unfold repIndices at hxrep
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hxrep
      obtain ⟨j, _, rfl⟩ := hxrep
      exact Finset.mem_range.mpr j.isLt
    exact ⟨s, hs_mem, S, hS_mem, R, Finset.mem_powersetCard.mpr ⟨hRrange, hRcard⟩, rfl, hRsub⟩
  have hBad_card_real : (Bad.card : ℝ) ≤
      (∑ s ∈ Finset.Icc 1 k,
        (n.choose s : ℝ) * ((s * d).choose (rOf s) : ℝ) *
          (((s * d : ℕ) : ℝ) / ((m - d : ℕ) : ℝ)) ^ (rOf s)) * (Fintype.card Ω : ℝ) := by
    have hBad_sub : Bad ⊆ (Finset.Icc 1 k).biUnion (fun s =>
        ((Finset.univ : Finset (Fin n)).powersetCard s).biUnion (fun S =>
          ((Finset.range (s * d)).powersetCard (rOf s)).biUnion (fun R =>
            Finset.univ.filter (fun f : Ω =>
              ∃ hS : S.card = s,
              R ⊆ repIndices (flattenEmb hd_pos S (eOf s S hS) f))))) := by
      intro f hf
      obtain ⟨s, hs, S, hS, R, hR, hScard, hsub⟩ := hBad_cover f hf
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨s, hs, S, hS, R, hR, hScard, hsub⟩
    have hmd_pos : (0 : ℝ) < ((m - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnat_bound : (Bad.card : ℝ) ≤
        ∑ s ∈ Finset.Icc 1 k,
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            ∑ R ∈ (Finset.range (s * d)).powersetCard (rOf s),
              (((s * d : ℕ) : ℝ) / ((m - d : ℕ) : ℝ)) ^ (rOf s) * (Fintype.card Ω : ℝ) := by
      calc (Bad.card : ℝ)
          ≤ (((Finset.Icc 1 k).biUnion (fun s =>
              ((Finset.univ : Finset (Fin n)).powersetCard s).biUnion (fun S =>
                ((Finset.range (s * d)).powersetCard (rOf s)).biUnion (fun R =>
                  Finset.univ.filter (fun f : Ω =>
                    ∃ hS : S.card = s,
                    R ⊆ repIndices (flattenEmb hd_pos S (eOf s S hS) f)))))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hBad_sub
        _ ≤ ∑ s ∈ Finset.Icc 1 k,
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
                ∑ R ∈ (Finset.range (s * d)).powersetCard (rOf s),
                  ((Finset.univ.filter (fun f : Ω =>
                    ∃ hS : S.card = s,
                    R ⊆ repIndices (flattenEmb hd_pos S (eOf s S hS) f))).card : ℝ) := by
            norm_cast
            refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun s _ => ?_)
            refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun S _ => ?_)
            exact Finset.card_biUnion_le
        _ ≤ ∑ s ∈ Finset.Icc 1 k,
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
                ∑ R ∈ (Finset.range (s * d)).powersetCard (rOf s),
                  (((s * d : ℕ) : ℝ) / ((m - d : ℕ) : ℝ)) ^ (rOf s) * (Fintype.card Ω : ℝ) := by
            apply Finset.sum_le_sum; intro s _
            apply Finset.sum_le_sum; intro S hS
            have hScard : S.card = s := (Finset.mem_powersetCard.mp hS).2
            apply Finset.sum_le_sum; intro R hR
            have hRsub : R ⊆ Finset.range (s * d) := (Finset.mem_powersetCard.mp hR).1
            have hRcard : R.card = rOf s := (Finset.mem_powersetCard.mp hR).2
            have hfeq : (Finset.univ.filter (fun f : Ω =>
                ∃ hS' : S.card = s,
                R ⊆ repIndices (flattenEmb hd_pos S (eOf s S hS') f))) =
                Finset.univ.filter (fun f : Ω =>
                  R ⊆ repIndices (flattenEmb hd_pos S (eOf s S hScard) f)) := by
              ext f
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hScard, h⟩⟩
            rw [hfeq]
            have hSR := card_bad_SR_bound (m := m) hd_pos S hScard (eOf s S hScard) R hRsub
            rw [hRcard] at hSR
            have hSR_real : ((Finset.univ.filter
                (fun f : Ω => R ⊆ repIndices (flattenEmb hd_pos S (eOf s S hScard) f))).card : ℝ) *
                (((m - d : ℕ) : ℝ) ^ (rOf s)) ≤
                (((s * d : ℕ) : ℝ) ^ (rOf s)) * (Fintype.card Ω : ℝ) := by
              have hSR' : (Finset.univ.filter
                  (fun f : Ω => R ⊆ repIndices (flattenEmb hd_pos S (eOf s S hScard) f))).card *
                  (m - d) ^ (rOf s) ≤ (s * d) ^ (rOf s) * Fintype.card Ω := by
                convert hSR using 2
                congr 1; ext f; simp
              exact_mod_cast hSR'
            rw [div_pow, mul_comm ((((s * d : ℕ) : ℝ) ^ rOf s) / _), ← mul_div_assoc,
              le_div_iff₀ (pow_pos hmd_pos (rOf s)), mul_comm (Fintype.card Ω : ℝ)]
            exact hSR_real
    refine hnat_bound.trans_eq ?_
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]
    ring
  have hsum_lt_one : ∑ s ∈ Finset.Icc 1 k,
      (n.choose s : ℝ) * ((s * d).choose (rOf s) : ℝ) *
        (((s * d : ℕ) : ℝ) / ((m - d : ℕ) : ℝ)) ^ (rOf s) < 1 := by
    calc ∑ s ∈ Finset.Icc 1 k,
          (n.choose s : ℝ) * ((s * d).choose (rOf s) : ℝ) *
            (((s * d : ℕ) : ℝ) / ((m - d : ℕ) : ℝ)) ^ (rOf s)
        ≤ ∑ s ∈ Finset.Icc 1 k, ((1 / 2 : ℝ) ^ s) := by
          apply Finset.sum_le_sum
          intro s hs
          have ⟨hs1, hsk⟩ := Finset.mem_Icc.mp hs
          exact term_le_half_pow hk hn hε0 hs1 hsk hd_lo hd_lt_m hmd (Nat.le_ceil _)
      _ < 1 := geom_half_sum_lt_one k
  have hOmega_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    have hdesc : 0 < m.descFactorial d := Nat.descFactorial_pos.mpr (le_of_lt hd_lt_m)
    have hcard : Fintype.card Ω = (m.descFactorial d) ^ n := by
      rw [Fintype.card_fun, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin]
    rw [hcard]
    exact Nat.cast_pos.mpr (pow_pos hdesc n)
  have hBad_lt : Bad.card < Fintype.card Ω := by
    have hlt_real : (Bad.card : ℝ) < (Fintype.card Ω : ℝ) :=
      lt_of_le_of_lt hBad_card_real (by nlinarith)
    exact_mod_cast hlt_real
  have hne : (Finset.univ \ Bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset Ω) ⊆ Bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨f, hf⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Bad, Finset.mem_filter,
    not_not] at hf
  exact ⟨f, hf⟩

end OMA.P_mo_169123

theorem OMA.solution : type_of% @OMA.S_mo_169123.main := by
  refine ⟨10, 110, by norm_num, by norm_num, ?_⟩
  intro n k ε hk2 hn hε0 hε1
  have hk : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_ge2 : (2 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]; exact_mod_cast hn
  set L : ℝ := Real.log ((n : ℝ) / (k : ℝ))
  have hL_gt : (0.6931471803 : ℝ) < L :=
    lt_of_lt_of_le Real.log_two_gt_d9 (Real.log_le_log (by norm_num) hnk_ge2)
  have hL_pos : 0 < L := by linarith
  set d : ℕ := Nat.floor (10 * L / ε)
  set m : ℕ := Nat.floor (110 * (k : ℝ) * L / ε ^ 2)
  have hd_le : (d : ℝ) ≤ 10 * L / ε := Nat.floor_le (by positivity)
  have hm_le : (m : ℝ) ≤ 110 * (k : ℝ) * L / ε ^ 2 := Nat.floor_le (by positivity)
  have hd_gt : 10 * L / ε - 1 < (d : ℝ) := Nat.sub_one_lt_floor _
  have hm_gt : 110 * (k : ℝ) * L / ε ^ 2 - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
  have hL_div_ε : (0.6931471803 : ℝ) < L / ε := by
    rw [lt_div_iff₀ hε0]; nlinarith
  have hd_lo : 8 * L < ε * (d : ℝ) := by
    have hdiff : 10 * L / ε - 8 * L / ε = 2 * (L / ε) := by ring
    have h8 : 8 * L / ε < (d : ℝ) := by linarith
    have h8' := (div_lt_iff₀ hε0).mp h8
    linarith
  set Y : ℝ := (k : ℝ) * L / ε ^ 2
  have hY_pos : 0 < Y := by positivity
  have h1_lt : (1 : ℝ) < 2 * Y := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hε2 : ε ^ 2 < 1 := by nlinarith
    have : 2 * Y = 2 * (k : ℝ) * L / ε ^ 2 := by simp only [Y]; ring
    rw [this, lt_div_iff₀ (sq_pos_of_pos hε0)]
    nlinarith
  have hd_le_kL : (d : ℝ) ≤ 10 * Y := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    calc (d : ℝ) ≤ 10 * L / ε := hd_le
      _ = 10 * 1 * L * ε / ε ^ 2 := by field_simp
      _ ≤ 10 * (k : ℝ) * L * 1 / ε ^ 2 := by gcongr
      _ = 10 * Y := by simp only [Y]; ring
  have hmd_gt : 98 * Y < (m : ℝ) - (d : ℝ) := by
    have hm_gt' : 110 * Y - 1 < (m : ℝ) := by
      have : 110 * (k : ℝ) * L / ε ^ 2 = 110 * Y := by simp only [Y]; ring
      linarith
    linarith
  have hd_lt_m : d < m := by
    have h : (d : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast h
  have hexp2_lt : Real.exp 2 < 9 := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith [Real.exp_pos 1]
  have hmd : Real.exp 2 * (k : ℝ) * (d : ℝ) / ε ≤ (m : ℝ) - (d : ℝ) := by
    have h1 : Real.exp 2 * (k : ℝ) * (d : ℝ) / ε ≤ 9 * (k : ℝ) * (10 * L / ε) / ε := by
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hexp2_nn : (0 : ℝ) ≤ Real.exp 2 := (Real.exp_pos 2).le
      gcongr
    have h2 : 9 * (k : ℝ) * (10 * L / ε) / ε = 90 * Y := by
      simp only [Y]; field_simp; ring
    linarith
  obtain ⟨f, hf⟩ := OMA.P_mo_169123.exists_good_embedding hk hn hε0 hε1 hd_lo hd_lt_m hmd
  refine ⟨m, d, OMA.P_mo_169123.adjOf f, hd_le, hm_le, ?_,
    OMA.P_mo_169123.isLeftDRegular_adjOf f, hf⟩
  intro hlt
  have : (m : ℝ) < (n : ℝ) := lt_of_le_of_lt hm_le hlt
  exact_mod_cast this
