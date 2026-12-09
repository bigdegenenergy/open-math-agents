import OMAStatements.S_mo_301340

open Filter OMA.S_mo_301340
open scoped Topology

namespace OMA.P_mo_301340

def pot (s : State) : ℕ :=
  2 * (s.a + s.b + s.c) + (s.ab + s.bc + s.ca)

lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      linarith

lemma active_le_pairs (s : State) : active s ≤ pairs s := by
  have h2 : 2 * active s ≤ 2 * pairs s := by
    rw [pairs, two_mul_choose_two]
    have hact : active s =
        s.a * s.b + s.b * s.c + s.c * s.a + s.ab * s.c + s.bc * s.a + s.ca * s.b := by
      simp [active, weight, Fin.sum_univ_six]
    rw [hact]
    set N := s.a + s.b + s.c + s.ab + s.bc + s.ca + s.abc
    by_cases hN : N = 0
    · have : s.a = 0 ∧ s.b = 0 ∧ s.c = 0 ∧ s.ab = 0 ∧ s.bc = 0 ∧ s.ca = 0 ∧ s.abc = 0 := by
        omega
      rcases this with ⟨h1, h2, h3, h4, h5, h6, _⟩
      simp [h1, h2, h3, h4, h5, h6]
    · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
      zify [hN1]
      have hsq : ∀ x : ℤ, 0 ≤ x * (x - 1) := fun x => by
        rcases le_or_gt x 0 with hx | hx
        · nlinarith
        · have : 1 ≤ x := by omega
          nlinarith
      have hN' : (N : ℤ) = s.a + s.b + s.c + s.ab + s.bc + s.ca + s.abc := by
        simp [N]
      rw [hN']
      have hdiff :
          ((s.a : ℤ) + s.b + s.c + s.ab + s.bc + s.ca + s.abc) *
              ((s.a : ℤ) + s.b + s.c + s.ab + s.bc + s.ca + s.abc - 1) -
            2 * ((s.a : ℤ) * s.b + s.b * s.c + s.c * s.a + s.ab * s.c + s.bc * s.a + s.ca * s.b) =
          (s.a : ℤ) * (s.a - 1) + (s.b : ℤ) * (s.b - 1) + (s.c : ℤ) * (s.c - 1) +
            (s.ab : ℤ) * (s.ab - 1) + (s.bc : ℤ) * (s.bc - 1) + (s.ca : ℤ) * (s.ca - 1) +
            (s.abc : ℤ) * (s.abc - 1) +
          2 * ((s.a : ℤ) * s.ab + s.a * s.ca + s.a * s.abc +
               s.b * s.ab + s.b * s.bc + s.b * s.abc +
               s.c * s.bc + s.c * s.ca + s.c * s.abc +
               s.ab * s.bc + s.ab * s.ca + s.ab * s.abc +
               s.bc * s.ca + s.bc * s.abc + s.ca * s.abc) := by
        ring
      have hnonneg :
          0 ≤ (s.a : ℤ) * (s.a - 1) + (s.b : ℤ) * (s.b - 1) + (s.c : ℤ) * (s.c - 1) +
            (s.ab : ℤ) * (s.ab - 1) + (s.bc : ℤ) * (s.bc - 1) + (s.ca : ℤ) * (s.ca - 1) +
            (s.abc : ℤ) * (s.abc - 1) +
          2 * ((s.a : ℤ) * s.ab + s.a * s.ca + s.a * s.abc +
               s.b * s.ab + s.b * s.bc + s.b * s.abc +
               s.c * s.bc + s.c * s.ca + s.c * s.abc +
               s.ab * s.bc + s.ab * s.ca + s.ab * s.abc +
               s.bc * s.ca + s.bc * s.abc + s.ca * s.abc) := by
        have h1 := hsq s.a
        have h2 := hsq s.b
        have h3 := hsq s.c
        have h4 := hsq s.ab
        have h5 := hsq s.bc
        have h6 := hsq s.ca
        have h7 := hsq s.abc
        positivity
      linarith
  omega

lemma pot_react_of_weight_ne_zero (s : State) (j : Fin 6) (hj : weight s j ≠ 0) :
    pot (react s j) + 3 = pot s := by
  fin_cases j <;> simp [weight] at hj <;> simp [react, pot] <;> omega

lemma active_eq_zero_of_pot_eq_zero (s : State) (h : pot s = 0) : active s = 0 := by
  have : s.a = 0 ∧ s.b = 0 ∧ s.c = 0 ∧ s.ab = 0 ∧ s.bc = 0 ∧ s.ca = 0 := by
    simp only [pot] at h
    omega
  rcases this with ⟨h1, h2, h3, h4, h5, h6⟩
  simp [active, weight, Fin.sum_univ_six, h1, h2, h3, h4, h5, h6]

lemma afterDraws_eq_of_active_zero (n : ℕ) (s : State) (hs : active s = 0) (t : ℕ) :
    afterDraws n t s = (success n s : ℝ) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [afterDraws, oneDraw, hs, ih]

lemma tendsto_affine_rec {p L : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {u v : ℕ → ℝ} (hrec : ∀ t, u (t + 1) = p * u t + v t)
    (hv : Tendsto v atTop (𝓝 L)) :
    Tendsto u atTop (𝓝 (L / (1 - p))) := by
  set c : ℝ := L / (1 - p)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hc : p * c + L = c := by
    dsimp [c]
    field_simp [h1p.ne']
    ring
  rw [Metric.tendsto_atTop] at hv ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hv (ε * (1 - p) / 2) (by positivity)
  have hbound : ∀ m : ℕ, |u (N + m) - c| ≤ p ^ m * |u N - c| + ε / 2 := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, pow_zero, one_mul]
      linarith
    | succ m ih =>
      have hstep : u (N + m + 1) - c = p * (u (N + m) - c) + (v (N + m) - L) := by
        rw [hrec (N + m)]
        linarith
      have hvbound : |v (N + m) - L| < ε * (1 - p) / 2 := by
        have := hN (N + m) (Nat.le_add_right N m)
        simpa [Real.dist_eq] using this
      have habs : |u (N + m + 1) - c| ≤ p * |u (N + m) - c| + |v (N + m) - L| := by
        rw [hstep]
        calc |p * (u (N + m) - c) + (v (N + m) - L)|
            ≤ |p * (u (N + m) - c)| + |v (N + m) - L| := abs_add_le _ _
          _ = p * |u (N + m) - c| + |v (N + m) - L| := by rw [abs_mul, abs_of_nonneg hp0]
      have hpow : p ^ (m + 1) = p * p ^ m := by ring
      rw [← add_assoc, hpow]
      nlinarith
  have hpow0 : Tendsto (fun m : ℕ => p ^ m * |u N - c|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1).mul_const |u N - c|
  rw [Metric.tendsto_atTop] at hpow0
  obtain ⟨M, hM⟩ := hpow0 (ε / 2) (by positivity)
  refine ⟨N + M, fun t ht => ?_⟩
  have htm : M ≤ t - N := by omega
  have htN : N + (t - N) = t := by omega
  have h1 := hbound (t - N)
  rw [htN] at h1
  have h2 : p ^ (t - N) * |u N - c| < ε / 2 := by
    have := hM (t - N) htm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  rw [Real.dist_eq]
  linarith

lemma tendsto_afterDraws (n : ℕ) :
    ∀ k s, pot s ≤ 3 * k →
      Tendsto (fun t => afterDraws n t s) atTop (𝓝 (reactionSum n k s : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    have hpot : pot s = 0 := by omega
    have hact : active s = 0 := active_eq_zero_of_pot_eq_zero s hpot
    have hfun : (fun t => afterDraws n t s) = fun _ => (reactionSum n 0 s : ℝ) := by
      ext t
      rw [afterDraws_eq_of_active_zero n s hact t]
      simp [reactionSum]
    rw [hfun]
    exact tendsto_const_nhds
  | succ k ih =>
    intro s hs
    by_cases hact : active s = 0
    · have hfun : (fun t => afterDraws n t s) = fun _ => (reactionSum n (k + 1) s : ℝ) := by
        ext t
        rw [afterDraws_eq_of_active_zero n s hact t]
        simp [reactionSum, hact]
      rw [hfun]
      exact tendsto_const_nhds
    · have hact_pos : 0 < active s := Nat.pos_of_ne_zero hact
      have hle : active s ≤ pairs s := active_le_pairs s
      have hpairs_pos : 0 < pairs s := lt_of_lt_of_le hact_pos hle
      have hpairs_posR : (0 : ℝ) < pairs s := by exact_mod_cast hpairs_pos
      have hact_posR : (0 : ℝ) < active s := by exact_mod_cast hact_pos
      set p : ℝ := ((pairs s - active s : ℕ) : ℝ) / (pairs s : ℝ)
      have hp0 : 0 ≤ p := by positivity
      have hp1 : p < 1 := by
        dsimp [p]
        rw [div_lt_one hpairs_posR]
        have : pairs s - active s < pairs s := Nat.sub_lt hpairs_pos hact_pos
        exact_mod_cast this
      have h1mp : 1 - p = (active s : ℝ) / (pairs s : ℝ) := by
        dsimp [p]
        have hsub : ((pairs s - active s : ℕ) : ℝ) = (pairs s : ℝ) - (active s : ℝ) := by
          exact Nat.cast_sub hle
        rw [hsub]
        field_simp [hpairs_posR.ne']
        ring
      set v : ℕ → ℝ := fun t =>
        (∑ j : Fin 6, (weight s j : ℝ) * afterDraws n t (react s j)) / (pairs s : ℝ)
      set L : ℝ :=
        (∑ j : Fin 6,
          if weight s j = 0 then (0 : ℝ)
          else (weight s j : ℝ) * (reactionSum n k (react s j) : ℝ)) / (pairs s : ℝ)
      have hrec : ∀ t, afterDraws n (t + 1) s = p * afterDraws n t s + v t := by
        intro t
        simp only [afterDraws, oneDraw, hact, ↓reduceIte, p, v]
        ring
      have hv : Tendsto v atTop (𝓝 L) := by
        dsimp [v, L]
        apply Tendsto.div_const
        apply tendsto_finsetSum
        intro j _
        by_cases hj : weight s j = 0
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          have hpotj : pot (react s j) ≤ 3 * k := by
            have := pot_react_of_weight_ne_zero s j hj
            omega
          exact (ih (react s j) hpotj).const_mul (weight s j : ℝ)
      have hlim : L / (1 - p) = (reactionSum n (k + 1) s : ℝ) := by
        rw [h1mp]
        dsimp [L]
        simp only [reactionSum, hact, ↓reduceIte]
        push_cast
        rw [div_div_div_cancel_right₀ hpairs_posR.ne']
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> simp
      rw [← hlim]
      exact tendsto_affine_rec hp0 hp1 hrec hv

def wordEquiv (k : ℕ) : (Fin (k + 1) → Fin 6) ≃ Fin 6 × (Fin k → Fin 6) where
  toFun w := (w 0, Fin.tail w)
  invFun p := Fin.cons p.1 p.2
  left_inv w := Fin.cons_self_tail w
  right_inv p := by
    rcases p with ⟨a, b⟩
    apply Prod.ext
    · rfl
    · funext i
      simp [Fin.tail, Fin.cons]

lemma sum_pathWeight_eq_reactionSum (n : ℕ) :
    ∀ k s, ∑ w : Fin k → Fin 6, pathWeight n k s w = reactionSum n k s := by
  intro k
  induction k with
  | zero =>
    intro s
    simp [pathWeight, reactionSum]
  | succ k ih =>
    intro s
    by_cases hact : active s = 0
    · simp [pathWeight, reactionSum, hact]
    · simp only [pathWeight, reactionSum, hact, ↓reduceIte]
      rw [Fintype.sum_equiv (wordEquiv k)
        (fun w => ((weight s (w 0) : ℚ) / (active s : ℚ)) * pathWeight n k (react s (w 0)) (Fin.tail w))
        (fun p => ((weight s p.1 : ℚ) / (active s : ℚ)) * pathWeight n k (react s p.1) p.2)
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ih]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : weight s j = 0
      · simp [hj]
      · simp [hj, div_mul_eq_mul_div]

end OMA.P_mo_301340

theorem OMA.solution : type_of% @OMA.S_mo_301340.main := by
  intro n
  have hconv : conversionProbability n = reactionSum n (2 * n) (initial n) := by
    exact OMA.P_mo_301340.sum_pathWeight_eq_reactionSum n (2 * n) (initial n)
  refine ⟨?_, hconv⟩
  rw [hconv]
  apply OMA.P_mo_301340.tendsto_afterDraws n (2 * n) (initial n)
  simp [OMA.P_mo_301340.pot, initial]
  omega
