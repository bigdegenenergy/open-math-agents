import OMAStatements.S_mo_281057

open OMA.S_mo_281057

namespace OMA.P_mo_281057

lemma endpt (α β hp hq d e hm n Kv : ℝ) (hp0 : 0 < hp) (hS : 0 < α + β) (hn0 : 0 < n)
    (hm0 : 0 < hm) (h_e : e * (α + β) = β * d) (h_m : hm * (α + β) = n)
    (h_K : Kv * (2 * hp * hq) = d ^ 2 + hp ^ 2 + hq ^ 2)
    (h_n : n ^ 2 = (α * hp) ^ 2 + 2 * (α * hp) * (β * hq) * Kv + (β * hq) ^ 2) :
    (e ^ 2 + hp ^ 2 + hm ^ 2) / (2 * hp * hm) = (α * hp + β * hq * Kv) / n := by
  have key : e ^ 2 * (α + β) ^ 2 + hp ^ 2 * (α + β) ^ 2 + n ^ 2
      = 2 * hp * (α + β) * (α * hp + β * hq * Kv) := by
    linear_combination (e * (α + β) + β * d) * h_e + h_n - β ^ 2 * h_K
  have h0 : (α + β) * ((e ^ 2 + hp ^ 2 + hm ^ 2) * n - (α * hp + β * hq * Kv) * (2 * hp * hm)) = 0 := by
    linear_combination hm * key + (hm * n - (α + β) * (e ^ 2 + hp ^ 2)) * h_m
  have hne1 : 2 * hp * hm ≠ 0 := by positivity
  have hne2 : n ≠ 0 := hn0.ne'
  rw [div_eq_div_iff hne1 hne2]
  rcases mul_eq_zero.1 h0 with h | h
  · linarith
  · linarith

lemma ineq (α β hp hq hr d t hm n Kv u v w : ℝ) (hp0 : 0 < hp) (hq0 : 0 < hq) (hr0 : 0 < hr)
    (hS : 0 < α + β) (hn0 : 0 < n) (hm0 : 0 < hm)
    (h_t : t * (α + β) = β) (h_m : hm * (α + β) = n)
    (h_K : Kv * (2 * hp * hq) = d ^ 2 + hp ^ 2 + hq ^ 2)
    (h_n : n ^ 2 = (α * hp) ^ 2 + 2 * (α * hp) * (β * hq) * Kv + (β * hq) ^ 2)
    (h_cat : u ^ 2 ≤ (1 - t) * v ^ 2 + t * w ^ 2 - t * (1 - t) * d ^ 2) :
    (u ^ 2 + hr ^ 2 + hm ^ 2) / (2 * hr * hm)
      ≤ (α * hp * ((v ^ 2 + hr ^ 2 + hp ^ 2) / (2 * hr * hp))
          + β * hq * ((w ^ 2 + hr ^ 2 + hq ^ 2) / (2 * hr * hq))) / n := by
  have hp' : hp ≠ 0 := hp0.ne'
  have hq' : hq ≠ 0 := hq0.ne'
  have hr' : hr ≠ 0 := hr0.ne'
  have e1 : α * hp * ((v ^ 2 + hr ^ 2 + hp ^ 2) / (2 * hr * hp))
      + β * hq * ((w ^ 2 + hr ^ 2 + hq ^ 2) / (2 * hr * hq))
      = (α * (v ^ 2 + hr ^ 2 + hp ^ 2) + β * (w ^ 2 + hr ^ 2 + hq ^ 2)) / (2 * hr) := by
    have a1 : α * hp * ((v ^ 2 + hr ^ 2 + hp ^ 2) / (2 * hr * hp))
        = α * (v ^ 2 + hr ^ 2 + hp ^ 2) / (2 * hr) := by
      rw [eq_div_iff (by positivity)]
      have : (v ^ 2 + hr ^ 2 + hp ^ 2) / (2 * hr * hp) * (2 * hr * hp) = v ^ 2 + hr ^ 2 + hp ^ 2 :=
        div_mul_cancel₀ _ (by positivity)
      linear_combination α * this
    have a2 : β * hq * ((w ^ 2 + hr ^ 2 + hq ^ 2) / (2 * hr * hq))
        = β * (w ^ 2 + hr ^ 2 + hq ^ 2) / (2 * hr) := by
      rw [eq_div_iff (by positivity)]
      have : (w ^ 2 + hr ^ 2 + hq ^ 2) / (2 * hr * hq) * (2 * hr * hq) = w ^ 2 + hr ^ 2 + hq ^ 2 :=
        div_mul_cancel₀ _ (by positivity)
      linear_combination β * this
    rw [a1, a2, add_div]
  have c1 : u ^ 2 * (α + β) ≤ α * v ^ 2 + β * w ^ 2 - t * α * d ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right h_cat hS.le
    have e : ((1 - t) * v ^ 2 + t * w ^ 2 - t * (1 - t) * d ^ 2) * (α + β)
        = α * v ^ 2 + β * w ^ 2 - t * α * d ^ 2 := by
      linear_combination (-v ^ 2 + w ^ 2 + t * d ^ 2) * h_t
    linarith
  have c2 : hm ^ 2 * (α + β) = α * hp ^ 2 + β * hq ^ 2 + t * α * d ^ 2 := by
    have h0 : (α + β) * (hm ^ 2 * (α + β) - (α * hp ^ 2 + β * hq ^ 2 + t * α * d ^ 2)) = 0 := by
      linear_combination (hm * (α + β) + n) * h_m + h_n + α * β * h_K - α * d ^ 2 * h_t
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · linarith
  have main : (u ^ 2 + hr ^ 2 + hm ^ 2) * (α + β)
      ≤ α * (v ^ 2 + hr ^ 2 + hp ^ 2) + β * (w ^ 2 + hr ^ 2 + hq ^ 2) := by
    nlinarith [c1, c2]
  have fin : (u ^ 2 + hr ^ 2 + hm ^ 2) * (2 * hr * n)
      ≤ (α * (v ^ 2 + hr ^ 2 + hp ^ 2) + β * (w ^ 2 + hr ^ 2 + hq ^ 2)) * (2 * hr * hm) := by
    have h2 : 0 ≤ 2 * hr * hm := by positivity
    have h3 := mul_le_mul_of_nonneg_right main h2
    have h4 : (u ^ 2 + hr ^ 2 + hm ^ 2) * (2 * hr * n)
        = (u ^ 2 + hr ^ 2 + hm ^ 2) * (α + β) * (2 * hr * hm) := by
      rw [← h_m]; ring
    rw [h4]; exact h3
  have hpos1 : 0 < 2 * hr * hm := by positivity
  have hpos2 : 0 < 2 * hr * n := by positivity
  rw [e1, div_div, div_le_div_iff₀ hpos1 hpos2]
  exact fin

end OMA.P_mo_281057

theorem OMA.solution : type_of% @OMA.S_mo_281057.main := by
  intro Z _ H p q a b ha hb hab
  obtain ⟨x, hp, hp0⟩ := p
  obtain ⟨y, hq, hq0⟩ := q
  have hp' : hp ≠ 0 := hp0.ne'
  have hq' : hq ≠ 0 := hq0.ne'
  obtain ⟨α, rfl, hα0⟩ : ∃ α, a = α * hp ∧ 0 ≤ α :=
    ⟨a / hp, (div_mul_cancel₀ a hp').symm, div_nonneg ha hp0.le⟩
  obtain ⟨β, rfl, hβ0⟩ : ∃ β, b = β * hq ∧ 0 ≤ β :=
    ⟨b / hq, (div_mul_cancel₀ b hq').symm, div_nonneg hb hq0.le⟩
  have hKe : K ((x, ⟨hp, hp0⟩) : Cone Z) (y, ⟨hq, hq0⟩) * (2 * hp * hq)
      = dist x y ^ 2 + hp ^ 2 + hq ^ 2 := by
    show (dist x y ^ 2 + hp ^ 2 + hq ^ 2) / (2 * hp * hq) * (2 * hp * hq) = _
    exact div_mul_cancel₀ _ (by positivity)
  generalize K ((x, ⟨hp, hp0⟩) : Cone Z) (y, ⟨hq, hq0⟩) = Kv at hKe ⊢
  intro n
  have hne : n = Real.sqrt ((α * hp) ^ 2 + 2 * (α * hp) * (β * hq) * Kv + (β * hq) ^ 2) := rfl
  clear_value n
  have hS : 0 < α + β := by
    rcases eq_or_lt_of_le hα0 with h | h
    · rcases eq_or_lt_of_le hβ0 with h' | h'
      · rw [← h, ← h'] at hab
        simp at hab
      · linarith
    · linarith
  have hS' : α + β ≠ 0 := hS.ne'
  have hK1 : 1 ≤ Kv := by
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_pos (sub_pos.2 hcon) (mul_pos hp0 hq0), sq_nonneg (hp - hq),
      sq_nonneg (dist x y), hKe]
  have hN : 0 < (α * hp) ^ 2 + 2 * (α * hp) * (β * hq) * Kv + (β * hq) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 hK1), pow_pos hab 2]
  have hn0 : 0 < n := by rw [hne]; exact Real.sqrt_pos.2 hN
  have hn2 : n ^ 2 = (α * hp) ^ 2 + 2 * (α * hp) * (β * hq) * Kv + (β * hq) ^ 2 := by
    rw [hne]; exact Real.sq_sqrt hN.le
  have ht0 : 0 ≤ β / (α + β) := div_nonneg hβ0 hS.le
  have ht1 : β / (α + β) ≤ 1 := by rw [div_le_one hS]; linarith
  have htS : β / (α + β) * (α + β) = β := div_mul_cancel₀ _ hS'
  obtain ⟨mz, hm1, hm2, hm3⟩ := H x y (β / (α + β)) ht0 ht1
  have hmS : n / (α + β) * (α + β) = n := div_mul_cancel₀ _ hS'
  have hm0 : 0 < n / (α + β) := div_pos hn0 hS
  refine ⟨(mz, ⟨n / (α + β), hm0⟩), ?_, ?_, ?_⟩
  · show (dist x mz ^ 2 + hp ^ 2 + (n / (α + β)) ^ 2) / (2 * hp * (n / (α + β)))
        = (α * hp + β * hq * Kv) / n
    have he1 : dist x mz * (α + β) = β * dist x y := by
      rw [hm1]; linear_combination (dist x y) * htS
    exact OMA.P_mo_281057.endpt α β hp hq (dist x y) (dist x mz) (n / (α + β)) n Kv hp0 hS hn0 hm0
      he1 hmS hKe hn2
  · show (dist y mz ^ 2 + hq ^ 2 + (n / (α + β)) ^ 2) / (2 * hq * (n / (α + β)))
        = (α * hp * Kv + β * hq) / n
    have he2 : dist y mz * (β + α) = α * dist x y := by
      rw [hm2]; linear_combination (-(dist x y)) * htS
    have hS2 : 0 < β + α := by linarith
    have hmS2 : n / (α + β) * (β + α) = n := by linear_combination hmS
    have hKe2 : Kv * (2 * hq * hp) = dist x y ^ 2 + hq ^ 2 + hp ^ 2 := by linear_combination hKe
    have hn22 : n ^ 2 = (β * hq) ^ 2 + 2 * (β * hq) * (α * hp) * Kv + (α * hp) ^ 2 := by
      rw [hn2]; ring
    have h := OMA.P_mo_281057.endpt β α hq hp (dist x y) (dist y mz) (n / (α + β)) n Kv hq0 hS2
      hn0 hm0 he2 hmS2 hKe2 hn22
    rw [h]; ring
  · rintro ⟨z, hr, hr0⟩
    show (dist z mz ^ 2 + hr ^ 2 + (n / (α + β)) ^ 2) / (2 * hr * (n / (α + β)))
        ≤ (α * hp * ((dist z x ^ 2 + hr ^ 2 + hp ^ 2) / (2 * hr * hp))
            + β * hq * ((dist z y ^ 2 + hr ^ 2 + hq ^ 2) / (2 * hr * hq))) / n
    exact OMA.P_mo_281057.ineq α β hp hq hr (dist x y) (β / (α + β)) (n / (α + β)) n Kv
      (dist z mz) (dist z x) (dist z y) hp0 hq0 hr0 hS hn0 hm0 htS hmS hKe hn2 (hm3 z)
