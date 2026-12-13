import OMAStatements.S_mo_376072

open OMA.S_mo_376072

theorem OMA.solution : type_of% @OMA.S_mo_376072.main := by
  constructor
  · intro p q hcop t₁ t₂ ht₁ ht₁' ht₂ ht₂' heq
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := heq
    change t₁ * (p : ℝ) - t₂ * (p : ℝ) = (m : ℝ) at hm
    change t₁ * (q : ℝ) - t₂ * (q : ℝ) = (n : ℝ) at hn
    have hbez := Int.gcd_eq_gcd_ab p q
    rw [hcop] at hbez
    have hbezR : (1 : ℝ) = (p : ℝ) * (p.gcdA q : ℝ) + (q : ℝ) * (p.gcdB q : ℝ) := by
      exact_mod_cast hbez
    let z : ℤ := m * p.gcdA q + n * p.gcdB q
    have hz : (z : ℝ) = t₁ - t₂ := calc
      (z : ℝ) = (m : ℝ) * (p.gcdA q : ℝ) + (n : ℝ) * (p.gcdB q : ℝ) := by
        simp [z]
      _ = (t₁ - t₂) * ((p : ℝ) * (p.gcdA q : ℝ) + (q : ℝ) * (p.gcdB q : ℝ)) := by
        rw [← hm, ← hn]
        ring
      _ = t₁ - t₂ := by rw [← hbezR, mul_one]
    have hzlo : (-1 : ℝ) < (z : ℝ) := by linarith
    have hzhi : (z : ℝ) < 1 := by linarith
    have hzloI : (-1 : ℤ) < z := by exact_mod_cast hzlo
    have hzhiI : z < 1 := by exact_mod_cast hzhi
    have hz0 : z = 0 := by omega
    simp [hz0] at hz
    linarith
  · intro a b c ha hd
    obtain ⟨N, hN⟩ := exists_int_ge (-b / a)
    let seq : ℕ → ℤ × ℤ := fun k => (N + (k : ℤ), 1)
    let Q : ℝ → ℝ := fun x => a * x ^ 2 + 2 * b * x + c
    have hpos (x : ℝ) : 0 < Q x := by
      have hidentity : a * Q x = (a * x + b) ^ 2 + (a * c - b ^ 2) := by
        dsimp [Q]
        ring
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos ha.le h, sq_nonneg (a * x + b)]
    have hbase : -b ≤ (N : ℝ) * a := (div_le_iff₀ ha).mp hN
    have hstep (x : ℝ) (hx : (N : ℝ) ≤ x) : Q x < Q (x + 1) := by
      have hbound : a * (N : ℝ) ≤ a * x := mul_le_mul_of_nonneg_left hx ha.le
      have hdiff : Q (x + 1) - Q x = 2 * (a * x + b) + a := by
        dsimp [Q]
        ring
      linarith [show a * (N : ℝ) = (N : ℝ) * a from mul_comm ..]
    have hlen (k : ℕ) : geoLen a b c (seq k).1 (seq k).2 = Real.sqrt (Q ((N : ℝ) + k)) := by
      simp [seq, geoLen, Q]
    refine ⟨seq, ?_, ?_, ?_⟩
    · intro k
      simp [seq]
    · intro k
      rw [hlen]
      exact Real.sqrt_pos.2 (hpos _)
    · intro k
      rw [hlen, hlen, Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact Real.sqrt_lt_sqrt (hpos _).le
        (hstep _ (le_add_of_nonneg_right (Nat.cast_nonneg k)))
