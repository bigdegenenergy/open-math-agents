import OMAStatements.S_mo_321637

open OMA.S_mo_321637

namespace OMA.P_mo_321637

noncomputable def Fv (q d a b c σ v : ℝ) : ℝ := q / (d + d * Real.exp (a * b - a * σ * v)) - c

noncomputable def Tc (n : ℕ) (q d a b c : ℝ) (s : Fin n → ℝ) (π x : Fin n → ℝ) : ℝ :=
  ∑ i, π i * Fv q d a b c (s i) (x i)

noncomputable def kk (a b y : ℝ) : ℝ :=
  Real.exp (a * b - a * y) / (1 + Real.exp (a * b - a * y)) ^ 2

structure Opt (n : ℕ) (q d a b c t l : ℝ) (s : Fin n → ℝ) (P : Set (Fin n → ℝ))
    (x π : Fin n → ℝ) : Prop where
  hq : 0 < q
  hd : 0 < d
  ha : 0 < a
  hs : StrictAnti s
  hs0 : ∀ i, 0 < s i
  hP01 : ∀ p ∈ P, ∀ i, p i = 0 ∨ p i = 1
  hPswap : ∀ p ∈ P, ∀ i j : Fin n, (fun l => p (Equiv.swap i j l)) ∈ P
  hπ : π ∈ P
  hx0 : ∀ i, 0 ≤ x i
  ht : t ≤ Tc n q d a b c s π x
  hl : ∑ i, x i ≤ l
  hmin : ∀ x' p', p' ∈ P → (∀ i, 0 ≤ x' i) → t ≤ Tc n q d a b c s p' x' → ∑ i, x' i ≤ l →
    ∑ i, x i ≤ ∑ i, x' i

lemma sum_two {n : ℕ} (f g : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j)
    (h : ∀ l, l ≠ i → l ≠ j → f l = g l) :
    ∑ l, f l = ∑ l, g l + (f i - g i) + (f j - g j) := by
  have key : ∀ l, f l = g l + (if l = i then f i - g i else 0) +
      (if l = j then f j - g j else 0) := by
    intro l
    by_cases hi : l = i
    · subst hi; simp [hij]
    · by_cases hj : l = j
      · subst hj; simp [hi]
      · simp [hi, hj, h l hi hj]
  rw [Finset.sum_congr rfl (fun l _ => key l)]
  simp [Finset.sum_add_distrib]

lemma contTc {n : ℕ} {q d a b c : ℝ} (hd : 0 < d) (s : Fin n → ℝ) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => Tc n q d a b c s p.2 p.1) := by
  unfold Tc Fv
  apply continuous_finset_sum
  intro i _
  apply Continuous.mul
  · exact (continuous_apply i).comp continuous_snd
  · apply Continuous.sub _ continuous_const
    apply Continuous.div continuous_const
    · fun_prop
    · intro p; positivity

lemma Opt.noBetter {n : ℕ} {q d a b c t l : ℝ} {s : Fin n → ℝ} {P : Set (Fin n → ℝ)}
    {x π : Fin n → ℝ} (h : Opt n q d a b c t l s P x π)
    (x' p' : Fin n → ℝ) (hp : p' ∈ P) (h0 : ∀ i, 0 ≤ x' i) (ht : t ≤ Tc n q d a b c s p' x')
    (hlt : ∑ i, x' i < ∑ i, x i) : False := by
  have := h.hmin x' p' hp h0 ht (hlt.le.trans h.hl)
  linarith

lemma Opt.slack {n : ℕ} {q d a b c t l : ℝ} {s : Fin n → ℝ} {P : Set (Fin n → ℝ)}
    {x π : Fin n → ℝ} (h : Opt n q d a b c t l s P x π)
    (x' : Fin n → ℝ) (h0 : ∀ i, 0 ≤ x' i)
    (ht : t < Tc n q d a b c s π x') (hle : ∑ i, x' i ≤ ∑ i, x i) (hpos : 0 < ∑ i, x' i) :
    False := by
  have hc : Continuous (fun θ : ℝ => Tc n q d a b c s π (fun i => θ * x' i)) :=
    (contTc h.hd s).comp (by fun_prop : Continuous fun θ : ℝ => ((fun i => θ * x' i), π))
  have hev := hc.continuousAt.eventually (lt_mem_nhds
    (show t < (fun θ : ℝ => Tc n q d a b c s π (fun i => θ * x' i)) 1 by simpa using ht))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = min (ε / 2) (1 / 2) := ⟨_, rfl⟩
  have hm1 : 0 < μ := by rw [hμ]; exact lt_min (by linarith) (by norm_num)
  have hm2 : μ ≤ 1 / 2 := by rw [hμ]; exact min_le_right _ _
  have hm3 : μ ≤ ε / 2 := by rw [hμ]; exact min_le_left _ _
  have hdist : dist (1 - μ) 1 < ε := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
  have hT := hball hdist
  apply h.noBetter (fun i => (1 - μ) * x' i) π h.hπ
    (fun i => mul_nonneg (by linarith) (h0 i)) hT.le
  rw [← Finset.mul_sum]
  nlinarith [mul_pos hm1 hpos]

lemma Opt.unsel {n : ℕ} {q d a b c t l : ℝ} {s : Fin n → ℝ} {P : Set (Fin n → ℝ)}
    {x π : Fin n → ℝ} (h : Opt n q d a b c t l s P x π) (i : Fin n) (hi : π i = 0) :
    x i = 0 := by
  by_contra hne
  have hpos : 0 < x i := lt_of_le_of_ne (h.hx0 i) (Ne.symm hne)
  apply h.noBetter (Function.update x i 0) π h.hπ
  · intro l
    by_cases hl : l = i
    · subst hl; simp
    · simp [Function.update_of_ne hl, h.hx0 l]
  · have : Tc n q d a b c s π (Function.update x i 0) = Tc n q d a b c s π x := by
      unfold Tc
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : l = i
      · subst hl; simp [hi]
      · simp [Function.update_of_ne hl]
    rw [this]; exact h.ht
  · apply Finset.sum_lt_sum
    · intro l _
      by_cases hl : l = i
      · subst hl; simp [h.hx0 l]
      · simp [Function.update_of_ne hl]
    · exact ⟨i, Finset.mem_univ _, by simp [hpos]⟩

lemma Fv_resc (q d a b c σ1 σ2 v : ℝ) (h : σ1 ≠ 0) :
    Fv q d a b c σ1 (σ2 * v / σ1) = Fv q d a b c σ2 v := by
  unfold Fv
  have : a * σ1 * (σ2 * v / σ1) = a * σ2 * v := by field_simp
  rw [this]

lemma Opt.anti {n : ℕ} {q d a b c t l : ℝ} {s : Fin n → ℝ} {P : Set (Fin n → ℝ)}
    {x π : Fin n → ℝ} (h : Opt n q d a b c t l s P x π) (i j : Fin n) (hij : i < j) :
    s j * x j ≤ s i * x i := by
  by_contra hcon
  push_neg at hcon
  have hsi := h.hs0 i
  have hsj := h.hs0 j
  have hss : s j < s i := h.hs hij
  have hne : i ≠ j := ne_of_lt hij
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → ℝ, ∀ l, x' l = if l = i then s j * x j / s i
      else if l = j then s i * x i / s j else x l := ⟨_, fun l => rfl⟩
  have e1 : x' i = s j * x j / s i := by rw [hx' i, if_pos rfl]
  have e2 : x' j = s i * x i / s j := by rw [hx' j, if_neg hne.symm, if_pos rfl]
  have hoff : ∀ l, l ≠ i → l ≠ j → x' l = x l := fun l hli hlj => by
    rw [hx' l, if_neg hli, if_neg hlj]
  apply h.noBetter x' (fun l => π (Equiv.swap i j l)) (h.hPswap π h.hπ i j)
  · intro l
    by_cases hli : l = i
    · rw [hli, e1]; exact div_nonneg (mul_nonneg hsj.le (h.hx0 j)) hsi.le
    · by_cases hlj : l = j
      · rw [hlj, e2]; exact div_nonneg (mul_nonneg hsi.le (h.hx0 i)) hsj.le
      · rw [hoff l hli hlj]; exact h.hx0 l
  · have : Tc n q d a b c s (fun l => π (Equiv.swap i j l)) x' = Tc n q d a b c s π x := by
      unfold Tc
      rw [← Equiv.sum_comp (Equiv.swap i j) (fun l => π l * Fv q d a b c (s l) (x l))]
      apply Finset.sum_congr rfl
      intro l _
      beta_reduce
      congr 1
      by_cases hli : l = i
      · rw [hli, e1, Equiv.swap_apply_left]; exact Fv_resc _ _ _ _ _ _ _ _ hsi.ne'
      · by_cases hlj : l = j
        · rw [hlj, e2, Equiv.swap_apply_right]; exact Fv_resc _ _ _ _ _ _ _ _ hsj.ne'
        · rw [hoff l hli hlj, Equiv.swap_apply_of_ne_of_ne hli hlj]
    rw [this]; exact h.ht
  · rw [sum_two x' x i j hne hoff, e1, e2]
    have key : s j * x j / s i - x i + (s i * x i / s j - x j) =
        (s j * x j - s i * x i) * (s j - s i) / (s i * s j) := by
      field_simp; ring
    have : (s j * x j - s i * x i) * (s j - s i) / (s i * s j) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (mul_pos hsi hsj)
    linarith

lemma hasDerivFv (q d a b c σ v : ℝ) (hd : 0 < d) :
    HasDerivAt (fun v => Fv q d a b c σ v) (q * a / d * (σ * kk a b (σ * v))) v := by
  have h1 : HasDerivAt (fun v => a * b - a * σ * v) (-(a * σ)) v := by
    have := ((hasDerivAt_id' v).const_mul (a * σ)).const_sub (a * b)
    simpa using this
  have h2 := h1.exp
  have h3 := (h2.const_mul d).const_add d
  have hne : d + d * Real.exp (a * b - a * σ * v) ≠ 0 := by positivity
  have h4 := (hasDerivAt_const v q).div h3 hne
  have h5 := h4.sub_const c
  unfold Fv
  refine h5.congr_deriv ?_
  unfold kk
  rw [show a * (σ * v) = a * σ * v by ring]
  have hE := Real.exp_pos (a * b - a * σ * v)
  have h1E : 1 + Real.exp (a * b - a * σ * v) ≠ 0 := by positivity
  have hd' : d ≠ 0 := hd.ne'
  field_simp
  ring

lemma hasDerivPhi (q d a b c σ1 σ2 T u : ℝ) (hd : 0 < d) :
    HasDerivAt (fun u => Fv q d a b c σ1 u + Fv q d a b c σ2 (T - u))
      (q * a / d * (σ1 * kk a b (σ1 * u)) - q * a / d * (σ2 * kk a b (σ2 * (T - u)))) u := by
  have h1 := hasDerivFv q d a b c σ1 u hd
  have h2 := (hasDerivFv q d a b c σ2 (T - u) hd).comp u ((hasDerivAt_id' u).const_sub T)
  exact (h1.add h2).congr_deriv (by ring)

lemma Opt.pairMax {n : ℕ} {q d a b c t l : ℝ} {s : Fin n → ℝ} {P : Set (Fin n → ℝ)}
    {x π : Fin n → ℝ} (h : Opt n q d a b c t l s P x π) (i j : Fin n) (hne : i ≠ j)
    (hi : 0 < x i) (hj : 0 < x j) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ x i + x j) :
    Fv q d a b c (s i) u + Fv q d a b c (s j) (x i + x j - u) ≤
      Fv q d a b c (s i) (x i) + Fv q d a b c (s j) (x j) := by
  by_contra hcon
  push_neg at hcon
  have hpi : π i = 1 := (h.hP01 π h.hπ i).resolve_left (fun h0 => hi.ne' (h.unsel i h0))
  have hpj : π j = 1 := (h.hP01 π h.hπ j).resolve_left (fun h0 => hj.ne' (h.unsel j h0))
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → ℝ, ∀ l, x' l = if l = i then u
      else if l = j then x i + x j - u else x l := ⟨_, fun l => rfl⟩
  have e1 : x' i = u := by rw [hx' i, if_pos rfl]
  have e2 : x' j = x i + x j - u := by rw [hx' j, if_neg hne.symm, if_pos rfl]
  have hoff : ∀ l, l ≠ i → l ≠ j → x' l = x l := fun l hli hlj => by
    rw [hx' l, if_neg hli, if_neg hlj]
  have hsum : ∑ l, x' l = ∑ l, x l := by
    rw [sum_two x' x i j hne hoff, e1, e2]; ring
  have hT : Tc n q d a b c s π x' = Tc n q d a b c s π x +
      (Fv q d a b c (s i) u + Fv q d a b c (s j) (x i + x j - u) -
        (Fv q d a b c (s i) (x i) + Fv q d a b c (s j) (x j))) := by
    unfold Tc
    rw [sum_two (fun l => π l * Fv q d a b c (s l) (x' l))
      (fun l => π l * Fv q d a b c (s l) (x l)) i j hne
      (fun l hli hlj => by simp only [hoff l hli hlj])]
    simp only [e1, e2, hpi, hpj]
    ring
  refine h.slack x' (fun l => ?_) ?_ hsum.le ?_
  · by_cases hli : l = i
    · rw [hli, e1]; exact hu0
    · by_cases hlj : l = j
      · rw [hlj, e2]; linarith
      · rw [hoff l hli hlj]; exact h.hx0 l
  · rw [hT]; linarith [h.ht]
  · rw [hsum]
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun l _ => h.hx0 l) (Finset.mem_univ i))

lemma Opt.foc {n : ℕ} {q d a b c t l : ℝ} {s : Fin n → ℝ} {P : Set (Fin n → ℝ)}
    {x π : Fin n → ℝ} (h : Opt n q d a b c t l s P x π) (i j : Fin n) (hne : i ≠ j)
    (hi : 0 < x i) (hj : 0 < x j) :
    s i * kk a b (s i * x i) = s j * kk a b (s j * x j) := by
  have hloc : IsLocalMax (fun u => Fv q d a b c (s i) u + Fv q d a b c (s j) (x i + x j - u))
      (x i) := by
    have hmem : Set.Icc 0 (x i + x j) ∈ nhds (x i) := Icc_mem_nhds hi (by linarith)
    filter_upwards [hmem] with u hu
    have := h.pairMax i j hne hi hj u hu.1 hu.2
    have e : x i + x j - x i = x j := by ring
    simp only [e]
    exact this
  have hd0 := hloc.hasDerivAt_eq_zero (hasDerivPhi q d a b c (s i) (s j) (x i + x j) (x i) h.hd)
  have hx : x i + x j - x i = x j := by ring
  rw [hx, ← mul_sub] at hd0
  have hqa : 0 < q * a / d := div_pos (mul_pos h.hq h.ha) h.hd
  rcases mul_eq_zero.mp hd0 with h1 | h1
  · linarith
  · linarith

lemma kk_lt (a b y1 y2 : ℝ) (ha : 0 < a) (h12 : y1 < y2) (h2 : y2 ≤ b) :
    kk a b y1 < kk a b y2 := by
  unfold kk
  have hE1 : Real.exp (a * b - a * y2) < Real.exp (a * b - a * y1) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hE2 : 1 ≤ Real.exp (a * b - a * y2) := Real.one_le_exp (by nlinarith)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr hE1)
    (show 0 < Real.exp (a * b - a * y1) * Real.exp (a * b - a * y2) - 1 by nlinarith)]

lemma kk_pos (a b y : ℝ) : 0 < kk a b y := by unfold kk; positivity

lemma kk_le (a b y : ℝ) : 4 * kk a b y ≤ 1 := by
  unfold kk
  have hE := Real.exp_pos (a * b - a * y)
  rw [mul_div_assoc', div_le_one (by positivity)]
  nlinarith [sq_nonneg (Real.exp (a * b - a * y) - 1)]

lemma Opt.second {n : ℕ} {q d a b c t l : ℝ} {s : Fin n → ℝ} {P : Set (Fin n → ℝ)}
    {x π : Fin n → ℝ} (h : Opt n q d a b c t l s P x π) (i j : Fin n) (hne : i ≠ j)
    (hi : 0 < x i) (hj : 0 < x j) (hbi : s i * x i < b) (hbj : s j * x j < b) : False := by
  have hsi := h.hs0 i
  have hsj := h.hs0 j
  have hfoc := h.foc i j hne hi hj
  obtain ⟨u2, hu2⟩ : ∃ u2 : ℝ, u2 = min (x i + x j) (b / s i) := ⟨_, rfl⟩
  have hxu : x i < u2 := by
    rw [hu2]
    exact lt_min (by linarith) ((lt_div_iff₀ hsi).mpr (by rw [mul_comm]; exact hbi))
  have hu2T : u2 ≤ x i + x j := by rw [hu2]; exact min_le_left _ _
  have hu2b : u2 ≤ b / s i := by rw [hu2]; exact min_le_right _ _
  have hderiv := fun u => hasDerivPhi q d a b c (s i) (s j) (x i + x j) u h.hd
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun u => Fv q d a b c (s i) u + Fv q d a b c (s j) (x i + x j - u)) _ hxu
    (fun u _ => (hderiv u).continuousAt.continuousWithinAt) (fun u _ => hderiv u)
  have hmax := h.pairMax i j hne hi hj u2 (by linarith) hu2T
  have e : x i + x j - x i = x j := by ring
  beta_reduce at hslope
  rw [e] at hslope
  have hle : (Fv q d a b c (s i) u2 + Fv q d a b c (s j) (x i + x j - u2) -
      (Fv q d a b c (s i) (x i) + Fv q d a b c (s j) (x j))) / (u2 - x i) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h1 : kk a b (s i * x i) < kk a b (s i * ξ) :=
    kk_lt a b _ _ h.ha (mul_lt_mul_of_pos_left hξ.1 hsi)
      (by rw [mul_comm]; exact (le_div_iff₀ hsi).mp (hξ.2.le.trans hu2b))
  have h2 : kk a b (s j * (x i + x j - ξ)) < kk a b (s j * x j) :=
    kk_lt a b _ _ h.ha (mul_lt_mul_of_pos_left (by linarith [hξ.1]) hsj) hbj.le
  have hqa : 0 < q * a / d := div_pos (mul_pos h.hq h.ha) h.hd
  have hpos : 0 < q * a / d * (s i * kk a b (s i * ξ)) -
      q * a / d * (s j * kk a b (s j * (x i + x j - ξ))) := by
    rw [← mul_sub]
    apply mul_pos hqa
    nlinarith [mul_lt_mul_of_pos_left h1 hsi, mul_lt_mul_of_pos_left h2 hsj]
  linarith

lemma invSig_eq (a b y : ℝ) (ha : 0 < a) :
    invSig a b (1 / (1 + Real.exp (a * b - a * y))) = y := by
  unfold invSig
  have hE := Real.exp_pos (a * b - a * y)
  have h1E : 1 + Real.exp (a * b - a * y) ≠ 0 := by positivity
  have h1 : 1 - 1 / (1 + Real.exp (a * b - a * y)) =
      Real.exp (a * b - a * y) / (1 + Real.exp (a * b - a * y)) := by
    field_simp <;> ring
  rw [h1, Real.log_div hE.ne' h1E, one_div, Real.log_inv, Real.log_exp]
  field_simp
  ring

lemma sqrt_up (a b y : ℝ) (hy : b ≤ y) (ha : 0 < a) :
    (1 + Real.sqrt (1 - 4 * kk a b y)) / 2 = 1 / (1 + Real.exp (a * b - a * y)) := by
  unfold kk
  have hE := Real.exp_pos (a * b - a * y)
  have hE1 : Real.exp (a * b - a * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1E : 1 + Real.exp (a * b - a * y) ≠ 0 := by positivity
  have hsq : 1 - 4 * (Real.exp (a * b - a * y) / (1 + Real.exp (a * b - a * y)) ^ 2) =
      ((1 - Real.exp (a * b - a * y)) / (1 + Real.exp (a * b - a * y))) ^ 2 := by
    field_simp; ring
  rw [hsq, Real.sqrt_sq (div_nonneg (by linarith) (by positivity))]
  field_simp; ring

lemma sqrt_low (a b y : ℝ) (hy : y < b) (ha : 0 < a) :
    (1 - Real.sqrt (1 - 4 * kk a b y)) / 2 = 1 / (1 + Real.exp (a * b - a * y)) := by
  unfold kk
  have hE := Real.exp_pos (a * b - a * y)
  have hE1 : 1 < Real.exp (a * b - a * y) := Real.one_lt_exp_iff.mpr (by nlinarith)
  have h1E : 1 + Real.exp (a * b - a * y) ≠ 0 := by positivity
  have hsq : 1 - 4 * (Real.exp (a * b - a * y) / (1 + Real.exp (a * b - a * y)) ^ 2) =
      ((Real.exp (a * b - a * y) - 1) / (1 + Real.exp (a * b - a * y))) ^ 2 := by
    field_simp; ring
  rw [hsq, Real.sqrt_sq (div_nonneg (by linarith) (by positivity))]
  field_simp; ring

lemma cand_up {a b σ v ν : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hν : σ * kk a b (σ * v) = ν)
    (hy : b ≤ σ * v) :
    invSig a b ((1 + Real.sqrt (1 - 4 * ν / σ)) / 2) / σ = v := by
  have : 4 * ν / σ = 4 * kk a b (σ * v) := by
    rw [← hν, mul_div_assoc, mul_div_cancel_left₀ _ hσ.ne']
  rw [this, sqrt_up a b _ hy ha, invSig_eq a b _ ha, mul_div_cancel_left₀ _ hσ.ne']

lemma cand_low {a b σ v ν : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hν : σ * kk a b (σ * v) = ν)
    (hy : σ * v < b) :
    invSig a b ((1 - Real.sqrt (1 - 4 * ν / σ)) / 2) / σ = v := by
  have : 4 * ν / σ = 4 * kk a b (σ * v) := by
    rw [← hν, mul_div_assoc, mul_div_cancel_left₀ _ hσ.ne']
  rw [this, sqrt_low a b _ hy ha, invSig_eq a b _ ha, mul_div_cancel_left₀ _ hσ.ne']

lemma Opt.core {n : ℕ} {q d a b c t l : ℝ} {s : Fin n → ℝ} {P : Set (Fin n → ℝ)}
    {x π : Fin n → ℝ} (h : Opt n q d a b c t l s P x π) :
    ∃ (r m : ℕ) (e : Bool) (ν : ℝ), r ≤ n ∧ m ≤ r ∧ (e = true → m < r) ∧
      (∀ i : Fin n, (i : ℕ) < r → π i = 1) ∧ (∀ i : Fin n, r ≤ (i : ℕ) → x i = 0) ∧ 0 < ν ∧
      (∀ i : Fin n, ((i : ℕ) < m ∨ ((i : ℕ) = m ∧ e = true)) → 4 * ν ≤ s i) ∧
      candX n a b s m e ν = x ∧ ((m = 0 ∧ e = false) ∨ Tc n q d a b c s π x = t) := by
  classical
  have hQ : ∃ j : ℕ, ∀ hj : j < n, x ⟨j, hj⟩ = 0 := ⟨n, fun hj => absurd hj (lt_irrefl n)⟩
  obtain ⟨r, hrn, hlt, hge0⟩ : ∃ r, r ≤ n ∧ (∀ i : Fin n, (i : ℕ) < r → 0 < x i) ∧
      (∀ hr : r < n, x ⟨r, hr⟩ = 0) := by
    refine ⟨Nat.find hQ, Nat.find_min' hQ (fun hj => absurd hj (lt_irrefl n)), ?_,
      Nat.find_spec hQ⟩
    intro i hi
    have := Nat.find_min hQ hi
    push_neg at this
    obtain ⟨hj, hx⟩ := this
    exact lt_of_le_of_ne (h.hx0 _) (Ne.symm hx)
  have hge : ∀ i : Fin n, r ≤ (i : ℕ) → x i = 0 := by
    intro i hi
    have hr : r < n := lt_of_le_of_lt hi i.isLt
    rcases eq_or_lt_of_le hi with he | he
    · have : (⟨r, hr⟩ : Fin n) = i := Fin.ext he
      rw [← this]; exact hge0 hr
    · have h1 := h.anti ⟨r, hr⟩ i (Fin.lt_iff_val_lt_val.mpr he)
      rw [hge0 hr, mul_zero] at h1
      have hsi := h.hs0 i
      have : x i ≤ 0 := by
        by_contra hc
        push_neg at hc
        nlinarith [mul_pos hsi hc]
      exact le_antisymm this (h.hx0 i)
  have hsel : ∀ i : Fin n, (i : ℕ) < r → π i = 1 := fun i hi =>
    (h.hP01 π h.hπ i).resolve_left (fun h0 => (hlt i hi).ne' (h.unsel i h0))
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨0, 0, false, 1, hrn, le_rfl, fun hf => absurd hf (by decide),
      fun i hi => absurd hi (Nat.not_lt_zero _), hge, one_pos, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
    · intro i hi
      rcases hi with hi | ⟨_, hi⟩
      · exact absurd hi (Nat.not_lt_zero _)
      · exact absurd hi (by decide)
    · funext i
      simp [candX, hge i (Nat.zero_le _)]
  · obtain ⟨j0, hj0⟩ : ∃ j0 : Fin n, (j0 : ℕ) = r - 1 := ⟨⟨r - 1, by omega⟩, rfl⟩
    have hj0a : 0 < x j0 := hlt j0 (by omega)
    obtain ⟨ν, hνd⟩ : ∃ ν, ν = s j0 * kk a b (s j0 * x j0) := ⟨_, rfl⟩
    have hνi : ∀ i : Fin n, (i : ℕ) < r → s i * kk a b (s i * x i) = ν := by
      intro i hi
      by_cases hij : i = j0
      · rw [hij, hνd]
      · rw [hνd]; exact h.foc i j0 hij (hlt i hi) hj0a
    have hνpos : 0 < ν := by rw [hνd]; exact mul_pos (h.hs0 j0) (kk_pos _ _ _)
    have h4 : ∀ i : Fin n, (i : ℕ) < r → 4 * ν ≤ s i := by
      intro i hi
      rw [← hνi i hi]
      have := kk_le a b (s i * x i)
      nlinarith [mul_le_mul_of_nonneg_left this (h.hs0 i).le]
    have htight : Tc n q d a b c s π x = t := by
      refine le_antisymm (not_lt.mp (fun hc => h.slack x h.hx0 hc le_rfl ?_)) h.ht
      exact lt_of_lt_of_le hj0a (Finset.single_le_sum (fun l _ => h.hx0 l) (Finset.mem_univ j0))
    by_cases hlow : s j0 * x j0 < b
    · have hup : ∀ i : Fin n, (i : ℕ) < r - 1 → b ≤ s i * x i := by
        intro i hi
        by_contra hc
        push_neg at hc
        exact h.second i j0 (Fin.ne_of_val_ne (by omega)) (hlt i (by omega)) hj0a hc hlow
      refine ⟨r, r - 1, true, ν, hrn, by omega, fun _ => by omega, hsel, hge, hνpos, ?_, ?_,
        Or.inr htight⟩
      · intro i hi
        apply h4 i
        rcases hi with hi | ⟨hi, _⟩ <;> omega
      · funext i
        unfold candX
        split_ifs with h1 h2
        · exact cand_up h.ha (h.hs0 i) (hνi i (by omega)) (hup i h1)
        · have : i = j0 := Fin.ext (by omega)
          rw [this]
          exact cand_low h.ha (h.hs0 j0) (hνi j0 (by omega)) hlow
        · have h2' : (i : ℕ) ≠ r - 1 := fun he => h2 ⟨he, rfl⟩
          exact (hge i (by omega)).symm
    · push_neg at hlow
      have hup : ∀ i : Fin n, (i : ℕ) < r → b ≤ s i * x i := by
        intro i hi
        have : (i : ℕ) ≤ r - 1 := by omega
        rcases eq_or_lt_of_le this with he | he
        · rw [Fin.ext (he.trans hj0.symm)]; exact hlow
        · exact le_trans hlow (h.anti i j0 (Fin.lt_iff_val_lt_val.mpr (by omega)))
      refine ⟨r, r, false, ν, hrn, le_rfl, fun hf => absurd hf (by decide), hsel, hge, hνpos,
        ?_, ?_, Or.inr htight⟩
      · intro i hi
        rcases hi with hi | ⟨_, hi⟩
        · exact h4 i hi
        · exact absurd hi (by decide)
      · funext i
        unfold candX
        split_ifs with h1 h2
        · exact cand_up h.ha (h.hs0 i) (hνi i h1) (hup i h1)
        · exact absurd h2.2 (by decide)
        · exact (hge i (by omega)).symm

lemma exists_opt {n : ℕ} {q d a b c t l : ℝ} {s : Fin n → ℝ} (hd : 0 < d)
    {P : Set (Fin n → ℝ)} (hPc : IsClosed P) (hP01 : ∀ p ∈ P, ∀ i, p i = 0 ∨ p i = 1)
    (x0 π0 : Fin n → ℝ) (hπ0 : π0 ∈ P) (hx0 : ∀ i, 0 ≤ x0 i)
    (ht0 : t ≤ Tc n q d a b c s π0 x0) (hl0 : ∑ i, x0 i ≤ l) :
    ∃ x π, π ∈ P ∧ (∀ i, 0 ≤ x i) ∧ t ≤ Tc n q d a b c s π x ∧ ∑ i, x i ≤ l ∧
      ∀ x' p', p' ∈ P → (∀ i, 0 ≤ x' i) → t ≤ Tc n q d a b c s p' x' → ∑ i, x' i ≤ l →
        ∑ i, x i ≤ ∑ i, x' i := by
  let S : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {p | 0 ≤ p.1 ∧ p.2 ∈ P ∧ t ≤ Tc n q d a b c s p.2 p.1 ∧ ∑ i, p.1 i ≤ l}
  have hSc : IsClosed S :=
    (isClosed_le continuous_const continuous_fst).inter ((hPc.preimage continuous_snd).inter
      ((isClosed_le continuous_const (contTc hd s)).inter
        (isClosed_le (show Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i, p.1 i by
          fun_prop) continuous_const)))
  have hsub : S ⊆ Set.Icc 0 (fun _ => l) ×ˢ Set.Icc 0 1 := by
    rintro ⟨y, p⟩ ⟨hy0, hp, -, hyl⟩
    refine ⟨⟨hy0, fun i => ?_⟩, ⟨fun i => ?_, fun i => ?_⟩⟩
    · exact (Finset.single_le_sum (fun j _ => hy0 j) (Finset.mem_univ i)).trans hyl
    · rcases hP01 p hp i with h | h <;> simp [h]
    · rcases hP01 p hp i with h | h <;> simp [h]
  have hK : IsCompact S := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hSc hsub
  have hne : S.Nonempty := ⟨(x0, π0), fun i => hx0 i, hπ0, ht0, hl0⟩
  obtain ⟨⟨x, π⟩, hmem, hmin⟩ := hK.exists_isMinOn hne (f := fun p => ∑ i, p.1 i)
    (by fun_prop : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i, p.1 i).continuousOn
  obtain ⟨hx, hp, ht, hl⟩ := hmem
  refine ⟨x, π, hp, fun i => hx i, ht, hl, fun x' p' hp' h0 ht' hl' => ?_⟩
  exact isMinOn_iff.mp hmin (x', p') ⟨fun i => h0 i, hp', ht', hl'⟩

end OMA.P_mo_321637

open OMA.P_mo_321637

theorem OMA.solution : type_of% @OMA.S_mo_321637.main := by
  intro n q d a b c t l s hq hd ha hb hc ht hl hs hs0
  classical
  constructor
  · rintro ⟨x0, π0, hx0, hπ0, ht0, hl0⟩
    have hPc : IsClosed {p : Fin n → ℝ | ∀ i, p i = 0 ∨ p i = 1} := by
      simp only [Set.setOf_forall, Set.setOf_or]
      exact isClosed_iInter fun i => (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply i) continuous_const)
    obtain ⟨x, π, hp, hx, htx, hlx, hmin⟩ := exists_opt (q := q) (a := a) (b := b) (c := c)
      (s := s) (t := t) (l := l) hd hPc (fun p hp => hp) x0 π0 hπ0 hx0 ht0 hl0
    have hO : Opt n q d a b c t l s {p | ∀ i, p i = 0 ∨ p i = 1} x π :=
      ⟨hq, hd, ha, hs, hs0, fun p hp => hp, fun p hp i j l => hp _, hp, hx, htx, hlx, hmin⟩
    obtain ⟨r, m, e, ν, hrn, hmr, hem, hsel, hge, hν, h4, hcx, htight⟩ := hO.core
    obtain ⟨k, hk⟩ : ∃ k, (Finset.univ.filter (fun i : Fin n => π i = 1)).card = k := ⟨_, rfl⟩
    have hkn : k ≤ n := by
      rw [← hk]; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
    have hrk : r ≤ k := by
      rw [← hk]
      have h1 : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < r)).card = r := by
        rw [Fin.card_filter_val_lt]; omega
      calc r = (Finset.univ.filter (fun i : Fin n => (i : ℕ) < r)).card := h1.symm
        _ ≤ _ := Finset.card_le_card (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hsel i hi)
    have hC : ∀ i : Fin n, r ≤ (i : ℕ) →
        Fv q d a b c (s i) (x i) = q / (d + d * Real.exp (a * b)) - c := fun i hi => by
      rw [hge i hi]; simp [Fv]
    have hsum1 : ∀ p : Fin n → ℝ, Tc n q d a b c s p x =
        ∑ i, p i * (Fv q d a b c (s i) (x i) - (q / (d + d * Real.exp (a * b)) - c)) +
          (q / (d + d * Real.exp (a * b)) - c) * ∑ i, p i := by
      intro p
      unfold Tc
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hsumπ : ∑ i, π i = (k : ℝ) := by
      have : ∀ i, π i = if π i = 1 then 1 else 0 := fun i => by
        rcases hp i with h | h <;> simp [h]
      rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_boole, hk]
    have hsumc : ∑ i, candPi n k i = (k : ℝ) := by
      unfold candPi
      rw [Finset.sum_boole, Fin.card_filter_val_lt, Nat.min_eq_right hkn]
    have hTeq : Tc n q d a b c s (candPi n k) x = Tc n q d a b c s π x := by
      rw [hsum1, hsum1, hsumπ, hsumc]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : (i : ℕ) < r
      · rw [hsel i hi]
        unfold candPi
        rw [if_pos (by omega)]
      · rw [hC i (by omega), sub_self, mul_zero, mul_zero]
    refine ⟨k, m, e, ν, hkn, by omega, fun he => by have := hem he; omega, hν, h4, ?_, ?_, ?_⟩
    · rw [hcx]
      refine ⟨hx, fun i => ?_, ?_, hlx⟩
      · unfold candPi; split_ifs <;> simp
      · show t ≤ Tc n q d a b c s (candPi n k) x
        rw [hTeq]; exact htx
    · rw [hcx]
      rintro x' π' ⟨h0, hπ', ht', hl'⟩
      exact hmin x' π' hπ' h0 ht' hl'
    · rw [hcx]
      rcases htight with h | h
      · exact Or.inl h
      · right
        show Tc n q d a b c s (candPi n k) x = t
        exact hTeq.trans h
  · rintro ⟨x0, hx0, ht0, hl0⟩
    have hT1 : ∀ x : Fin n → ℝ, Tc n q d a b c s (fun _ => 1) x =
        ∑ i, (q / (d + d * Real.exp (a * b - a * s i * x i)) - c) := fun x => by
      simp [Tc, Fv]
    have hP01' : ∀ p ∈ ({fun _ => (1 : ℝ)} : Set (Fin n → ℝ)), ∀ i, p i = 0 ∨ p i = 1 := by
      intro p hp i
      rw [Set.mem_singleton_iff.mp hp]
      right; rfl
    have hswap' : ∀ p ∈ ({fun _ => (1 : ℝ)} : Set (Fin n → ℝ)), ∀ i j : Fin n,
        (fun l => p (Equiv.swap i j l)) ∈ ({fun _ => (1 : ℝ)} : Set (Fin n → ℝ)) := by
      intro p hp i j
      rw [Set.mem_singleton_iff.mp hp]
      rfl
    obtain ⟨x, π, hp, hx, htx, hlx, hmin⟩ := exists_opt (q := q) (a := a) (b := b) (c := c)
      (s := s) (t := t) (l := l) hd (isClosed_singleton (x := fun _ : Fin n => (1 : ℝ))) hP01'
      x0 (fun _ => 1) rfl hx0 (by rw [hT1]; exact ht0) hl0
    have hπ : π = fun _ => 1 := hp
    subst hπ
    have hO : Opt n q d a b c t l s {fun _ => (1 : ℝ)} x (fun _ => 1) :=
      ⟨hq, hd, ha, hs, hs0, hP01', hswap', rfl, hx, htx, hlx, hmin⟩
    obtain ⟨r, m, e, ν, hrn, hmr, hem, -, -, hν, h4, hcx, htight⟩ := hO.core
    refine ⟨m, e, ν, by omega, fun he => by have := hem he; omega, hν, h4, ?_, ?_, ?_⟩
    · rw [hcx]; exact ⟨hx, by rw [← hT1]; exact htx, hlx⟩
    · rw [hcx]
      rintro x' ⟨h0, ht', hl'⟩
      exact hmin x' _ rfl h0 (by rw [hT1]; exact ht') hl'
    · rw [hcx]
      rcases htight with h | h
      · exact Or.inl h
      · right; rw [← hT1]; exact h
