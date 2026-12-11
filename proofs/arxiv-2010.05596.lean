import OMAStatements.S_arxiv_2010_05596

open OMA.S_arxiv_2010_05596

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_05596.main := by
  intro a b h
  have hc : a ^ 2 - b ^ 2 ≠ 0 := by
    intro hab
    apply h
    calc
      a * b * (a + b) * (a - b) = a * b * (a ^ 2 - b ^ 2) := by ring
      _ = 0 := by rw [hab, mul_zero]
  have forward (z : ℂ) (hz : z ∈ parameterDomain a b) :
      parametrization a b z ∈ spectralCurve a b ∧ parameter (parametrization a b z) = z := by
    obtain ⟨ha, hb⟩ := hz
    have da : z ^ 2 - a ^ 2 ≠ 0 := sub_ne_zero.mpr ha
    have db : z ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr hb
    let x := (parametrization a b z).1
    let y := (parametrization a b z).2
    have hx : x * (z ^ 2 - b ^ 2) = a ^ 2 - b ^ 2 :=
      (div_mul_cancel₀ _ db)
    have hx0 : x ≠ 0 := div_ne_zero hc db
    have hx1 : x ≠ 1 := by
      intro he
      apply ha
      rw [he, one_mul] at hx
      linear_combination hx
    have hd : (x - 1) * (z ^ 2 - b ^ 2) = -(z ^ 2 - a ^ 2) := by
      linear_combination hx
    have hy : y * (z ^ 2 - a ^ 2) = -(z * (z ^ 2 - b ^ 2)) :=
      (div_mul_cancel₀ _ da)
    have hzxy : (x - 1) * y = z := by
      apply mul_right_cancel₀ da
      calc
        ((x - 1) * y) * (z ^ 2 - a ^ 2) = (x - 1) * (y * (z ^ 2 - a ^ 2)) := by ring
        _ = -(z * ((x - 1) * (z ^ 2 - b ^ 2))) := by rw [hy]; ring
        _ = z * (z ^ 2 - a ^ 2) := by rw [hd]; ring
    refine ⟨⟨hx0, hx1, ?_⟩, hzxy⟩
    change y ^ 2 = (b ^ 2 * x - (b ^ 2 - a ^ 2)) / (x * (x - 1) ^ 2)
    apply (eq_div_iff (mul_ne_zero hx0 (pow_ne_zero _ (sub_ne_zero.mpr hx1)))).2
    calc
      y ^ 2 * (x * (x - 1) ^ 2) = x * ((x - 1) * y) ^ 2 := by ring
      _ = b ^ 2 * x - (b ^ 2 - a ^ 2) := by
        rw [hzxy]
        linear_combination hx
  have backward (p : ℂ × ℂ) (hp : p ∈ spectralCurve a b) :
      parameter p ∈ parameterDomain a b ∧ parametrization a b (parameter p) = p := by
    rcases p with ⟨x, y⟩
    obtain ⟨hx0, hx1, hy⟩ := hp
    change x ≠ 0 at hx0
    change x ≠ 1 at hx1
    change y ^ 2 = (b ^ 2 * x - (b ^ 2 - a ^ 2)) / (x * (x - 1) ^ 2) at hy
    let z := parameter (x, y)
    have hz : z = (x - 1) * y := rfl
    have hx : x * (z ^ 2 - b ^ 2) = a ^ 2 - b ^ 2 := by
      have he := (eq_div_iff (mul_ne_zero hx0 (pow_ne_zero _ (sub_ne_zero.mpr hx1)))).1 hy
      rw [hz]
      linear_combination he
    have ha : z ^ 2 ≠ a ^ 2 := by
      intro he
      rw [he] at hx
      have hz0 : (x - 1) * (a ^ 2 - b ^ 2) = 0 := by linear_combination hx
      exact (mul_ne_zero (sub_ne_zero.mpr hx1) hc) hz0
    have hb : z ^ 2 ≠ b ^ 2 := by
      intro he
      exact hc (by simpa [he] using hx.symm)
    refine ⟨⟨ha, hb⟩, Prod.ext ?_ ?_⟩
    · exact ((eq_div_iff (sub_ne_zero.mpr hb)).2 hx).symm
    · change -(z * (z ^ 2 - b ^ 2)) / (z ^ 2 - a ^ 2) = y
      apply (div_eq_iff (sub_ne_zero.mpr ha)).2
      rw [hz]
      rw [hz] at hx
      linear_combination -y * hx
  refine ⟨⟨fun z hz => (forward z hz).1, ?_, ?_⟩, ⟨fun z hz => (forward z hz).2,
    fun p hp => (backward p hp).2⟩, ?_, ?_, ?_⟩
  · intro z hz w hw he
    rw [← (forward z hz).2, he, (forward w hw).2]
  · intro p hp
    exact ⟨parameter p, (backward p hp).1, (backward p hp).2⟩
  · intro z hz
    obtain ⟨ha, hb⟩ := hz
    have da : z ^ 2 - a ^ 2 ≠ 0 := sub_ne_zero.mpr ha
    have db : z ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr hb
    unfold parametrization
    fun_prop (disch := assumption)
  · intro p hp
    unfold parameter
    exact (analyticAt_fst.sub analyticAt_const).mul analyticAt_snd
  · intro z hz
    simp [parametrization, neg_sq, neg_div]
