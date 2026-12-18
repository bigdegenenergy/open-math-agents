import OMAStatements.S_mo_92417

open Filter Finset OMA.S_mo_92417
open scoped BigOperators Topology

namespace OMA.P_mo_92417

private lemma convolution_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (k n : ℕ) :
    0 ≤ convolution f k n :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hf _

private lemma convolution_le_one {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hmass : HasSum f 1) (k n : ℕ) : convolution f k n ≤ 1 := by
  classical
  calc
    convolution f k n ≤ ∑ j : Fin k → Fin (n + 1), ∏ i, f (j i).val := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => Finset.prod_nonneg fun _ _ => hf _
    _ = (∑ i ∈ range (n + 1), f i) ^ k := by
      rw [← Fintype.sum_pow (fun i : Fin (n + 1) => f i.val),
        Fin.sum_univ_eq_sum_range]
    _ ≤ 1 := by
      have hsum : ∑ i ∈ range (n + 1), f i ≤ 1 := by
        rw [← hmass.tsum_eq]
        exact hmass.summable.sum_le_tsum _ fun _ _ => hf _
      simpa only [one_pow] using pow_le_pow_left₀
        (Finset.sum_nonneg fun i (_ : i ∈ range (n + 1)) => hf i) hsum k

private lemma convolution_eq_zero {f : ℕ → ℝ} (hzero : f 0 = 0) (hone : f 1 = 0)
    {k n : ℕ} (hn : n < 2 * k) : convolution f k n = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro j hj
  have hjn := (Finset.mem_filter.mp hj).2
  have hsmall : ∃ i : Fin k, (j i).val < 2 := by
    by_contra! h
    have hbound : ∑ i : Fin k, 2 ≤ ∑ i, (j i).val :=
      Finset.sum_le_sum fun i _ => h i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hbound
    omega
  obtain ⟨i, hi⟩ := hsmall
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases (show (j i).val = 0 ∨ (j i).val = 1 by omega) with h | h
  · rwa [h]
  · rwa [h]

private lemma truncation_bound {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (M k : ℕ) :
    (∑ n ∈ range M, f n) ^ k ≤ ∑ n ∈ range (k * M + 1), convolution f k n := by
  classical
  let total (j : Fin k → Fin M) : ℕ := ∑ i, (j i).val
  let weight (j : Fin k → Fin M) : ℝ := ∏ i, f (j i).val
  have htotal (j : Fin k → Fin M) : total j ∈ range (k * M + 1) := by
    have h : total j ≤ ∑ _ : Fin k, M :=
      Finset.sum_le_sum fun i _ => (j i).isLt.le
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le h)
  calc
    (∑ n ∈ range M, f n) ^ k = ∑ j, weight j := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Fintype.sum_pow (fun i : Fin M => f i.val) k
    _ = ∑ n ∈ range (k * M + 1), ∑ j ∈ Finset.univ.filter (fun j => total j = n),
        weight j := by
      exact (Finset.sum_fiberwise_of_maps_to (fun j _ => htotal j) weight).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n _
      let s : Finset (Fin k → Fin M) := Finset.univ.filter (fun j => total j = n)
      let lift (j : Fin k → Fin M) (i : Fin k) : Fin (n + 1) :=
        Fin.ofNat (n + 1) (j i).val
      have hval (j : Fin k → Fin M) (hj : j ∈ s) (i : Fin k) :
          (lift j i).val = (j i).val := by
        have hle : (j i).val ≤ total j := Finset.single_le_sum
          (f := fun r : Fin k => (j r).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have heq := (Finset.mem_filter.mp hj).2
        rw [heq] at hle
        exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le hle)
      have hinj : Set.InjOn lift (↑s : Set (Fin k → Fin M)) := by
        intro j hj j' hj' heq
        funext i
        apply Fin.ext
        rw [← hval j hj i, ← hval j' hj' i, congrFun heq i]
      change ∑ j ∈ s, weight j ≤ convolution f k n
      calc
        ∑ j ∈ s, weight j = ∑ b ∈ s.image lift, ∏ i, f (b i).val := by
          rw [Finset.sum_image hinj]
          exact Finset.sum_congr rfl fun j hj =>
            Finset.prod_congr rfl fun i _ => congrArg f (hval j hj i).symm
        _ ≤ convolution f k n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro b hb
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_univ _, ?_⟩
            simp_rw [hval j hj]
            exact (Finset.mem_filter.mp hj).2
          · exact fun _ _ _ => Finset.prod_nonneg fun _ _ => hf _

private lemma term_le_g {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hmass : HasSum f 1)
    {k n : ℕ} (hn : 2 * k ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    convolution f k n * (Real.exp (-x) * (x ^ n / (n.factorial : ℝ))) ≤ g f k x := by
  let p (j : ℕ) : ℝ := Real.exp (-x) * (x ^ j / (j.factorial : ℝ))
  have hp (j : ℕ) : 0 ≤ p j := by unfold p; positivity
  have hs : Summable fun j : ℕ => p (j + 2 * k) :=
    (summable_nat_add_iff (2 * k)).mpr ((Real.summable_pow_div_factorial x).mul_left _)
  have hnonneg (j : ℕ) : 0 ≤ convolution f k (j + 2 * k) * p (j + 2 * k) :=
    mul_nonneg (convolution_nonneg hf _ _) (hp _)
  have hc := hs.of_nonneg_of_le hnonneg fun j =>
    mul_le_of_le_one_left (hp _) (convolution_le_one hf hmass _ _)
  have hterm := hc.le_tsum (n - 2 * k) (fun j _ => hnonneg j)
  rw [Nat.sub_add_cancel hn] at hterm
  exact hterm

private lemma poisson_at_mean (n : ℕ) (hn : 0 < n) :
    1 ≤ (Real.exp 1 * (n : ℝ)) *
      (Real.exp (-(n : ℝ)) * ((n : ℝ) ^ n / (n.factorial : ℝ))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hratio : 0 < Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
    positivity
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le (n - 1))
  change Stirling.stirlingSeq (n - 1 + 1) ≤ Stirling.stirlingSeq (0 + 1) at h
  rw [show n - 1 + 1 = n by omega, Nat.zero_add, Stirling.stirlingSeq_one,
    Stirling.stirlingSeq, div_le_iff₀ hratio, div_pow, ← Real.exp_nat_mul, mul_one,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hsqrt : Real.sqrt (n : ℝ) ≤ n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    apply (Real.sqrt_le_iff).2
    exact ⟨hn'.le, by nlinarith⟩
  rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (by exact_mod_cast Nat.factorial_pos n),
    one_mul]
  calc
    (n.factorial : ℝ) ≤ (Real.exp 1 / Real.sqrt 2) *
        (Real.sqrt 2 * Real.sqrt (n : ℝ) * ((n : ℝ) ^ n / Real.exp (n : ℝ))) := h
    _ = Real.exp 1 * Real.sqrt (n : ℝ) * (Real.exp (-(n : ℝ)) * (n : ℝ) ^ n) := by
      rw [Real.exp_neg]
      have h₂ : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
      field_simp <;> ring
    _ ≤ _ := by gcongr

private lemma no_exponential_bound {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hzero : f 0 = 0) (hone : f 1 = 0) (hmass : HasSum f 1)
    {a C X : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hbound : ∀ (x : ℝ) (k : ℕ), X ≤ x → 0 < k → x ^ (1 / 2 : ℝ) < (k : ℝ) →
      g f k x ≤ C * Real.exp (-a * x)) : False := by
  have he : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  obtain ⟨M, hM⟩ :=
    (hmass.tendsto_sum_nat.eventually_const_lt he).exists
  let D := C * Real.exp 1 * ((M : ℝ) + 1) ^ 2
  have hlimit : Tendsto (fun k : ℕ => D * ((k : ℝ) ^ 2 * Real.exp (-a) ^ k))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one 2 (Real.exp_nonneg _) he).const_mul D
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlimit.eventually_lt_const one_pos)
  let k := max N (max (M + 1) (⌈X⌉₊ + 1))
  have hkN : N ≤ k := le_max_left _ _
  have hkM : M < k := by
    have : M + 1 ≤ k := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hk : 0 < k := Nat.zero_le M |>.trans_lt hkM
  have hXk : X ≤ (k : ℝ) :=
    (Nat.le_ceil X).trans (by exact_mod_cast (show ⌈X⌉₊ ≤ k by
      have : ⌈X⌉₊ + 1 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
      omega))
  let K := k * M + 1
  have hlocal (n : ℕ) (hn : n ∈ range K) :
      convolution f k n ≤ C * Real.exp 1 * (K : ℝ) * Real.exp (-a * (2 * (k : ℝ))) := by
    by_cases hkn : 2 * k ≤ n
    · have hnx : X ≤ (n : ℝ) := hXk.trans (by exact_mod_cast (show k ≤ n by omega))
      have hnpos : 0 < n := by omega
      have hnM : n ≤ k * M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hnksq : (n : ℝ) < (k : ℝ) ^ 2 := by
        have hnm : (n : ℝ) ≤ (k : ℝ) * M := by exact_mod_cast hnM
        have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
        have hklt : (M : ℝ) < k := by exact_mod_cast hkM
        calc
          (n : ℝ) ≤ (k : ℝ) * M := hnm
          _ < (k : ℝ) * k := mul_lt_mul_of_pos_left hklt hkpos
          _ = (k : ℝ) ^ 2 := by ring
      have hs : (n : ℝ) ^ (1 / 2 : ℝ) < (k : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (Nat.cast_nonneg _)).mp
        rwa [Real.sq_sqrt (Nat.cast_nonneg _)]
      have hterm := term_le_g hf hmass hkn (x := (n : ℝ)) (Nat.cast_nonneg _)
      have hpoi := poisson_at_mean n hnpos
      have hexp : Real.exp (-a * (n : ℝ)) ≤ Real.exp (-a * (2 * (k : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hkn' : 2 * (k : ℝ) ≤ n := by exact_mod_cast hkn
        exact mul_le_mul_of_nonpos_left hkn' (by linarith)
      have hnK : (n : ℝ) ≤ K := by exact_mod_cast (Finset.mem_range.mp hn).le
      calc
        convolution f k n ≤ convolution f k n *
            ((Real.exp 1 * (n : ℝ)) *
              (Real.exp (-(n : ℝ)) * ((n : ℝ) ^ n / (n.factorial : ℝ)))) := by
          exact le_mul_of_one_le_right (convolution_nonneg hf _ _) hpoi
        _ = (Real.exp 1 * (n : ℝ)) *
            (convolution f k n *
              (Real.exp (-(n : ℝ)) * ((n : ℝ) ^ n / (n.factorial : ℝ)))) := by ring
        _ ≤ (Real.exp 1 * (n : ℝ)) * (C * Real.exp (-a * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (hterm.trans (hbound _ _ hnx hk hs)) (by positivity)
        _ ≤ (Real.exp 1 * (K : ℝ)) * (C * Real.exp (-a * (2 * (k : ℝ)))) := by gcongr
        _ = _ := by ring
    · rw [convolution_eq_zero hzero hone (Nat.lt_of_not_ge hkn)]
      positivity
  have hK : (K : ℝ) ≤ ((M : ℝ) + 1) * k := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [K]
    push_cast
    nlinarith
  have hsum : (∑ n ∈ range M, f n) ^ k ≤
      C * Real.exp 1 * (K : ℝ) ^ 2 * Real.exp (-a * (2 * (k : ℝ))) := by
    calc
      _ ≤ ∑ n ∈ range K, convolution f k n := truncation_bound hf M k
      _ ≤ ∑ _ ∈ range K, C * Real.exp 1 * (K : ℝ) *
            Real.exp (-a * (2 * (k : ℝ))) := Finset.sum_le_sum hlocal
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hpow : Real.exp (-a) ^ k ≤ (∑ n ∈ range M, f n) ^ k :=
    pow_le_pow_left₀ (Real.exp_nonneg _) hM.le _
  have hex : Real.exp (-a * (2 * (k : ℝ))) = (Real.exp (-a) ^ k) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hp : 0 < Real.exp (-a) ^ k := by positivity
  have hle : Real.exp (-a) ^ k ≤
      (D * (k : ℝ) ^ 2 * Real.exp (-a) ^ k) * Real.exp (-a) ^ k := by
    calc
      _ ≤ _ := hpow.trans hsum
      _ ≤ C * Real.exp 1 * (((M : ℝ) + 1) * k) ^ 2 *
            Real.exp (-a * (2 * (k : ℝ))) := by gcongr
      _ = _ := by rw [hex]; dsimp [D]; ring
  have hbig := le_of_mul_le_mul_right (show 1 * Real.exp (-a) ^ k ≤
      (D * (k : ℝ) ^ 2 * Real.exp (-a) ^ k) * Real.exp (-a) ^ k by simpa only [one_mul] using hle) hp
  exact (not_lt_of_ge (show 1 ≤ D * ((k : ℝ) ^ 2 * Real.exp (-a) ^ k) by
    rwa [← mul_assoc])) (hN k hkN)

end OMA.P_mo_92417

open OMA.P_mo_92417

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_92417.main) := by
  intro h
  let w (n : ℕ) : ℝ := if 2 ≤ n then (n : ℝ) ^ (-(3 / 2) : ℝ) else 0
  have hw (n : ℕ) : 0 ≤ w n := by
    dsimp [w]
    split <;> positivity
  have hws : Summable w := by
    apply (Real.summable_nat_rpow.mpr (by norm_num : (-(3 / 2) : ℝ) < -1)).of_nonneg_of_le hw
    intro n
    dsimp [w]
    split
    · exact le_rfl
    · positivity
  let S := ∑' n, w n
  have hS : 0 < S := by
    have htwo : 0 < w 2 := by simp only [w, le_refl, if_true]; positivity
    exact htwo.trans_le (hws.le_tsum 2 (fun n _ => hw n))
  let f (n : ℕ) : ℝ := S⁻¹ * w n
  have hf (n : ℕ) : 0 ≤ f n := mul_nonneg (inv_nonneg.mpr hS.le) (hw n)
  have hmass : HasSum f 1 := by
    have hmul : HasSum f (S⁻¹ * S) := hws.hasSum.mul_left _
    rwa [inv_mul_cancel₀ hS.ne'] at hmul
  have hzero : f 0 = 0 := by norm_num [f, w]
  have hone : f 1 = 0 := by norm_num [f, w]
  have htail : ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∃ N : ℕ,
      ∀ n ≥ N, l * (n : ℝ) ^ (-(1 + 1 / 2) : ℝ) ≤ f n ∧
        f n ≤ u * (n : ℝ) ^ (-(1 + 1 / 2) : ℝ) := by
    refine ⟨S⁻¹, S⁻¹, inv_pos.mpr hS, inv_pos.mpr hS, 2, ?_⟩
    intro n hn
    simp only [f, w, if_pos hn]
    rw [show -(1 + 1 / 2 : ℝ) = -(3 / 2) by norm_num]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨a, C, ha, hC, X, _, hbound⟩ :=
    (h f (1 / 2) (by norm_num) (by norm_num) hf hzero hmass htail).2
  exact no_exponential_bound hf hzero hone hmass ha hC hbound
