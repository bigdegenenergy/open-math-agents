import OMAStatements.S_mo_138619

open OMA.S_mo_138619

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Real

namespace OMA.P_mo_138619

lemma log_nn (j : ℤ) : 0 ≤ Real.log (1 + (j.natAbs:ℝ)) :=
  Real.log_nonneg (by linarith [(Nat.cast_nonneg j.natAbs : (0:ℝ) ≤ _)])

lemma weight_sq (j : ℤ) : weight j ^ 2 = 1 + Real.log (1 + (j.natAbs:ℝ)) := by
  unfold weight
  rw [Real.sq_sqrt]
  linarith [log_nn j]

lemma weight_ge_one (j : ℤ) : 1 ≤ weight j := by
  have h := weight_sq j
  have h0 : 0 ≤ weight j := Real.sqrt_nonneg _
  nlinarith [log_nn j]

lemma weight_pos (j : ℤ) : 0 < weight j := lt_of_lt_of_le one_pos (weight_ge_one j)

lemma weight_le_nat (n : ℕ) : weight (n:ℤ) ≤ 1 + n := by
  have h1 := weight_sq (n:ℤ)
  have h2 : Real.log (1 + ((n:ℤ).natAbs:ℝ)) ≤ n := by
    simp only [Int.natAbs_natCast]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + n by positivity)
    linarith
  have h3 := weight_ge_one (n:ℤ)
  have h4 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

lemma weight_mul_le (m j : ℤ) (n : ℕ) (hm : m.natAbs ≤ n + j.natAbs) :
    weight m ≤ weight (n:ℤ) * weight j := by
  unfold weight
  rw [← Real.sqrt_mul (by linarith [log_nn (n:ℤ)])]
  apply Real.sqrt_le_sqrt
  simp only [Int.natAbs_natCast]
  have ha : (0:ℝ) ≤ Real.log (1 + (n:ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ _)])
  have hb := log_nn j
  have hm' : (m.natAbs:ℝ) ≤ n + j.natAbs := by exact_mod_cast hm
  have h1 : Real.log (1 + (m.natAbs:ℝ)) ≤ Real.log ((1 + (n:ℝ)) * (1 + (j.natAbs:ℝ))) := by
    apply Real.log_le_log (by positivity)
    have : (0:ℝ) ≤ (n:ℝ) * j.natAbs := by positivity
    nlinarith
  rw [Real.log_mul (by positivity) (by positivity)] at h1
  nlinarith

lemma weight_two (m j : ℤ) (hm : m.natAbs ≤ 2 * j.natAbs) :
    weight m ^ 2 ≤ 2 * weight j ^ 2 := by
  rw [weight_sq, weight_sq]
  have hb := log_nn j
  have hm' : (m.natAbs:ℝ) ≤ 2 * j.natAbs := by exact_mod_cast hm
  have h1 : Real.log (1 + (m.natAbs:ℝ)) ≤ Real.log (2 * (1 + (j.natAbs:ℝ))) := by
    apply Real.log_le_log (by positivity)
    linarith
  rw [Real.log_mul (by norm_num) (by positivity)] at h1
  have := Real.log_two_lt_d9
  linarith

lemma coeff_bound (a : ℕ → ℝ) (C : ℝ) (hC : ∀ n : ℕ, |a n| ≤ C * weight n) (m : ℤ) (hC0 : 0 ≤ C) :
    |coeff a m| ≤ C * weight m := by
  unfold coeff
  split_ifs with h
  · have := hC m.toNat
    rwa [Int.toNat_of_nonneg h] at this
  · simp only [abs_zero]
    exact mul_nonneg hC0 (weight_pos m).le

lemma coeff_neg (a : ℕ → ℝ) (m : ℤ) (hm : m < 0) : coeff a m = 0 := by
  unfold coeff; rw [if_neg (by omega)]

lemma coeff_nat (a : ℕ → ℝ) (m : ℕ) : coeff a m = a m := by
  unfold coeff; simp

/-! shift lemmas -/

lemma shift_pos (f : ℤ → ℝ) (p N : ℕ) :
    ∑ n ∈ range N, f (n + p) = ∑ m ∈ range (N+p), f m - ∑ m ∈ range p, f m := by
  rw [add_comm N p, Finset.sum_range_add]
  have : ∑ x ∈ range N, f ((p+x : ℕ):ℤ) = ∑ n ∈ range N, f (n + p) :=
    Finset.sum_congr rfl (fun x _ => by push_cast; ring_nf)
  linarith

lemma shift_neg (f : ℤ → ℝ) (hf : ∀ m < 0, f m = 0) (p N : ℕ) :
    ∑ n ∈ range (N+p), f (n + -(p:ℤ)) = ∑ m ∈ range N, f m := by
  rw [add_comm N p, Finset.sum_range_add]
  have : ∑ x ∈ range p, f (x + -(p:ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    apply hf
    simp at hx
    omega
  rw [this, zero_add]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  push_cast; ring

lemma shift_le (f : ℤ → ℝ) (hf : ∀ m < 0, f m = 0) (hf0 : ∀ m, 0 ≤ f m) (j : ℤ) (N : ℕ) :
    ∑ n ∈ range N, f (n + j) ≤ ∑ m ∈ range (N + j.natAbs), f m := by
  obtain ⟨p, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · rw [shift_pos]
    simp only [Int.natAbs_natCast]
    have : 0 ≤ ∑ m ∈ range p, f m := Finset.sum_nonneg (fun i _ => hf0 _)
    linarith
  · calc ∑ n ∈ range N, f (n + -(p:ℤ)) ≤ ∑ n ∈ range (N+p), f (n + -(p:ℤ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ => hf0 _)
      _ = ∑ m ∈ range N, f m := shift_neg f hf p N
      _ ≤ ∑ m ∈ range (N + (-(p:ℤ)).natAbs), f m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ => hf0 _)

lemma cesaro_shift (f : ℤ → ℝ) (hf : ∀ m < 0, f m = 0) (L : ℝ)
    (hF : Tendsto (fun M : ℕ => (∑ m ∈ range M, f m) / M) atTop (𝓝 L)) (j : ℤ) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, f (n + j)) / N) atTop (𝓝 L) := by
  obtain ⟨p, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · have h1 : Tendsto (fun N : ℕ => (∑ m ∈ range (N+p), f m) / ((N + p : ℕ) : ℝ)) atTop (𝓝 L) :=
      hF.comp (tendsto_add_atTop_nat p)
    have h2 : Tendsto (fun N : ℕ => 1 + (p:ℝ) / N) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
    have h3 : Tendsto (fun N : ℕ => (∑ m ∈ range p, f m) / N) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have := (h1.mul h2).sub h3
    rw [add_zero, mul_one, sub_zero] at this
    apply this.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [shift_pos]
    have hN' : (N:ℝ) ≠ 0 := by positivity
    have hNp : ((N + p : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hNp ⊢
    field_simp
    try ring
  · apply (tendsto_add_atTop_iff_nat p).mp
    have h1 : Tendsto (fun N : ℕ => (N:ℝ) / (N + (p:ℝ))) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop (p:ℝ)
    have := hF.mul h1
    rw [mul_one] at this
    apply this.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [shift_neg f hf]
    have hN' : (N:ℝ) ≠ 0 := by positivity
    have hNp : (N:ℝ) + p ≠ 0 := by positivity
    push_cast
    field_simp

/-- residue-class combination -/
lemma comb (g : ℕ → ℝ) (q : ℕ) (hq : 0 < q)
    (h : ∀ r < q, Tendsto (fun I : ℕ => (∑ i ∈ range I, g (r + q * i)) / I) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ => (∑ m ∈ range M, g m) / M) atTop (𝓝 0) := by
  set Ir : ℕ → ℕ → ℕ := fun r M => (M + (q - 1 - r)) / q with hIr
  have key : ∀ r < q, ∀ M i, i < Ir r M ↔ r + q * i < M := by
    intro r hr M i
    simp only [hIr]
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hq, add_mul, one_mul, mul_comm i q]
    omega
  have split : ∀ M, ∑ m ∈ range M, g m = ∑ r ∈ range q, ∑ i ∈ range (Ir r M), g (r + q * i) := by
    intro M
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun m => m % q) (t := range q)
      (fun m _ => by simp; exact Nat.mod_lt _ hq)]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [Finset.mem_range] at hr
    rw [← Finset.sum_image (s := range (Ir r M)) (g := fun i => r + q * i)]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hm, hmr⟩
        refine ⟨m / q, ?_, ?_⟩
        · rw [key r hr]
          have := Nat.div_add_mod m q
          rw [hmr] at this
          omega
        · have := Nat.div_add_mod m q
          rw [hmr] at this
          omega
      · rintro ⟨i, hi, rfl⟩
        rw [key r hr] at hi
        refine ⟨hi, ?_⟩
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · intro x _ y _ hxy
      have : q * x = q * y := by simpa using hxy
      exact Nat.eq_of_mul_eq_mul_left hq this
  have hlim : ∀ r < q, Tendsto (fun M : ℕ => (∑ i ∈ range (Ir r M), g (r + q * i)) / M) atTop (𝓝 0) := by
    intro r hr
    have hI : Tendsto (Ir r) atTop atTop := by
      simp only [hIr]
      apply Filter.tendsto_atTop_atTop.mpr
      intro b
      refine ⟨b * q, fun M hM => ?_⟩
      apply (Nat.le_div_iff_mul_le hq).mpr
      omega
    have hc := (h r hr).comp hI
    apply squeeze_zero_norm' _ (by simpa using hc.norm)
    filter_upwards [eventually_gt_atTop 0] with M hM
    simp only [norm_div, Real.norm_eq_abs]
    have hle : Ir r M ≤ M := by
      simp only [hIr]
      apply Nat.div_le_of_le_mul
      have h1 : q - 1 ≤ (q-1) * M := Nat.le_mul_of_pos_right _ hM
      have h2 : (q-1) * M + M = q * M := by rw [← Nat.succ_mul]; congr 1; omega
      omega
    rcases Nat.eq_zero_or_pos (Ir r M) with h0 | h0
    · rw [h0]; simp
    · apply div_le_div_of_nonneg_left (abs_nonneg _) (by simp; exact_mod_cast h0)
      simp only [Nat.abs_cast]
      exact_mod_cast hle
  have := tendsto_finsetSum (range q) (fun r hr => hlim r (Finset.mem_range.mp hr))
  simp only [Finset.sum_const_zero] at this
  apply this.congr
  intro M
  rw [split, Finset.sum_div]

end OMA.P_mo_138619
namespace OMA.P_mo_138619

lemma Y_shift_bound (a : ℕ → ℝ) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ n : ℕ, |a n| ≤ C * weight n)
    (n : ℕ) (j : ℤ) : |coeff a (n + j)| ≤ C * weight n * weight j := by
  have h1 := coeff_bound a C hC (n + j) hC0
  have h2 := weight_mul_le ((n:ℤ) + j) j n (by have := Int.natAbs_add_le (n:ℤ) j; simp at this; omega)
  calc _ ≤ C * weight (n + j) := h1
    _ ≤ C * (weight n * weight j) := mul_le_mul_of_nonneg_left h2 hC0
    _ = _ := by ring

lemma sq_sum_bound (a : ℕ → ℝ)
    (h0 : Tendsto (fun M : ℕ => (∑ m ∈ range M, a m * a m) / M) atTop (𝓝 1)) :
    ∃ K, 0 ≤ K ∧ ∀ M : ℕ, ∑ m ∈ range M, a m ^ 2 ≤ K * M := by
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp (h0.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)))
  set T := ∑ m ∈ range M0, a m ^ 2
  have hT : 0 ≤ T := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine ⟨2 + T, by linarith, fun M => ?_⟩
  have hmono : ∀ A B, A ≤ B → ∑ m ∈ range A, a m ^ 2 ≤ ∑ m ∈ range B, a m ^ 2 := fun A B h =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => sq_nonneg _)
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  by_cases hle : M0 ≤ M
  · have := hM0 M hle
    have hpos : (0:ℝ) < M := by linarith
    rw [div_lt_iff₀ hpos] at this
    simp only [sq]
    nlinarith
  · have := hmono M M0 (by omega)
    nlinarith

lemma ebound (a : ℕ → ℝ) (C K : ℝ) (hC0 : 0 ≤ C) (hK0 : 0 ≤ K) (hC : ∀ n : ℕ, |a n| ≤ C * weight n)
    (hK : ∀ M : ℕ, ∑ m ∈ range M, a m ^ 2 ≤ K * M) (j : ℤ) (N : ℕ) :
    ∑ n ∈ range N, coeff a (n + j) ^ 2 ≤ (2 * K + 2 * C ^ 2) * weight j ^ 2 * N := by
  have hw1 := weight_ge_one j
  have hw2 : 1 ≤ weight j ^ 2 := by nlinarith
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  by_cases hN : N ≤ j.natAbs
  · have : ∀ n ∈ range N, coeff a (n + j) ^ 2 ≤ 2 * C^2 * weight j ^ 2 := by
      intro n hn
      simp only [Finset.mem_range] at hn
      have h1 := coeff_bound a C hC (n + j) hC0
      have h2 := weight_two ((n:ℤ) + j) j (by have := Int.natAbs_add_le (n:ℤ) j; simp at this; omega)
      have h3 : coeff a (n + j) ^ 2 ≤ (C * weight (n + j))^2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h4 : (C * weight (n + j))^2 = C^2 * weight (n+j)^2 := by ring
      nlinarith [sq_nonneg C, mul_le_mul_of_nonneg_left h2 (sq_nonneg C)]
    calc _ ≤ ∑ n ∈ range N, 2 * C^2 * weight j ^ 2 := Finset.sum_le_sum this
      _ = 2 * C^2 * weight j ^ 2 * N := by simp; ring
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hK0 hN0) (by linarith : (0:ℝ) ≤ weight j ^ 2)]
  · push_neg at hN
    have h1 := shift_le (fun m => coeff a m ^ 2) (fun m hm => by simp [coeff_neg a m hm])
      (fun m => sq_nonneg _) j N
    have h2 : ∑ m ∈ range (N + j.natAbs), coeff a m ^ 2 = ∑ m ∈ range (N + j.natAbs), a m ^ 2 := by
      apply Finset.sum_congr rfl; intro m _; rw [coeff_nat]
    have h3 := hK (N + j.natAbs)
    have h4 : ((N + j.natAbs : ℕ) : ℝ) ≤ 2 * N := by
      push_cast
      have : (j.natAbs:ℝ) ≤ N := by exact_mod_cast hN.le
      linarith
    nlinarith [mul_nonneg (mul_nonneg hK0 hN0) (by linarith : (0:ℝ) ≤ weight j ^ 2 - 1),
      mul_nonneg (mul_nonneg (sq_nonneg C) hN0) (by linarith : (0:ℝ) ≤ weight j ^ 2),
      mul_le_mul_of_nonneg_left h4 hK0]

lemma cbound (a : ℕ → ℝ) (C K : ℝ) (hC0 : 0 ≤ C) (hK0 : 0 ≤ K) (hC : ∀ n : ℕ, |a n| ≤ C * weight n)
    (hK : ∀ M : ℕ, ∑ m ∈ range M, a m ^ 2 ≤ K * M) (j k : ℤ) (N : ℕ) :
    |∑ n ∈ range N, coeff a (n + j) * coeff a (n + k)| ≤
      (2 * K + 2 * C ^ 2) * weight j * weight k * N := by
  set D := 2 * K + 2 * C ^ 2
  have ej := ebound a C K hC0 hK0 hC hK j N
  have ek := ebound a C K hC0 hK0 hC hK k N
  have wj := weight_pos j
  have wk := weight_pos k
  have hpt : ∀ n ∈ range N, 2 * |coeff a (n + j) * coeff a (n + k)| * (weight j * weight k) ≤
      weight k ^ 2 * coeff a (n + j) ^ 2 + weight j ^ 2 * coeff a (n + k) ^ 2 := by
    intro n _
    rw [abs_mul]
    have := sq_nonneg (weight k * |coeff a (n + j)| - weight j * |coeff a (n + k)|)
    nlinarith [sq_abs (coeff a (n + j)), sq_abs (coeff a (n + k))]
  have hsum := Finset.sum_le_sum hpt
  have e1 : ∑ n ∈ range N, 2 * |coeff a (n + j) * coeff a (n + k)| * (weight j * weight k) =
      2 * (∑ n ∈ range N, |coeff a (n + j) * coeff a (n + k)|) * (weight j * weight k) := by
    rw [Finset.mul_sum, Finset.sum_mul]
  have e2 : ∑ n ∈ range N, (weight k ^ 2 * coeff a (n + j) ^ 2 + weight j ^ 2 * coeff a (n + k) ^ 2) =
      weight k ^ 2 * ∑ n ∈ range N, coeff a (n + j) ^ 2 + weight j ^ 2 * ∑ n ∈ range N, coeff a (n + k) ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [e1, e2] at hsum
  have habs := Finset.abs_sum_le_sum_abs (fun n : ℕ => coeff a (n + j) * coeff a (n + k)) (range N)
  have hwjk : 0 < weight j * weight k := mul_pos wj wk
  have : 2 * (∑ n ∈ range N, |coeff a (n + j) * coeff a (n + k)|) * (weight j * weight k) ≤
      2 * (D * weight j * weight k * N) * (weight j * weight k) := by
    nlinarith [mul_le_mul_of_nonneg_left ej (sq_nonneg (weight k)),
      mul_le_mul_of_nonneg_left ek (sq_nonneg (weight j))]
  have h2 := le_of_mul_le_mul_right this hwjk
  linarith

lemma climit (a : ℕ → ℝ)
    (H2 : ∀ d : ℕ, Tendsto (fun M : ℕ => (∑ m ∈ range M, a m * a (m + d)) / M) atTop
      (𝓝 (if d = 0 then 1 else 0))) (j k : ℤ) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, coeff a (n + j) * coeff a (n + k)) / N) atTop
      (𝓝 (if j = k then 1 else 0)) := by
  wlog hjk : j ≤ k generalizing j k
  · have := this k j (by omega)
    have e : (if j = k then (1:ℝ) else 0) = if k = j then 1 else 0 := by
      by_cases h : j = k <;> simp [h, eq_comm]
    rw [e]
    refine this.congr (fun N => ?_)
    congr 1; apply Finset.sum_congr rfl; intro n _; ring
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k = j + d := ⟨(k - j).toNat, by omega⟩
  subst hd
  have hf := cesaro_shift (fun m => coeff a m * coeff a (m + d))
    (fun m hm => by simp [coeff_neg a m hm]) (if d = 0 then 1 else 0) ?_ j
  · have e : (if j = j + (d:ℤ) then (1:ℝ) else 0) = if d = 0 then 1 else 0 := by
      by_cases h : d = 0 <;> simp [h]
    rw [e]
    refine hf.congr (fun N => ?_)
    have : ∀ n : ℕ, coeff a ((n:ℤ) + j) * coeff a ((n:ℤ) + (j + d)) =
        coeff a ((n:ℤ) + j) * coeff a ((n:ℤ) + j + d) := fun n => by rw [add_assoc]
    simp only [this]
  · refine (H2 d).congr (fun M => ?_)
    have : ∀ m : ℕ, a m * a (m + d) = coeff a m * coeff a ((m:ℤ) + d) := fun m => by
      rw [show ((m:ℤ) + d) = ((m + d : ℕ) : ℤ) by push_cast; ring, coeff_nat, coeff_nat]
    simp only [this]

lemma sumsq (u : ℤ → ℝ) (hu : Summable (fun j => weight j * |u j|)) :
    Summable (fun j => u j ^ 2) := by
  have ha : Summable (fun j => |u j|) := Summable.of_nonneg_of_le (fun j => abs_nonneg _)
    (fun j => le_mul_of_one_le_left (abs_nonneg _) (weight_ge_one j)) hu
  have hT : ∀ j, |u j| ≤ ∑' k, |u k| := fun j => ha.le_tsum j (fun k _ => abs_nonneg _)
  refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_) (ha.mul_left (∑' k, |u k|))
  rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (hT j) (abs_nonneg _)

lemma quad (a : ℕ → ℝ) (C K : ℝ) (hC0 : 0 ≤ C) (hK0 : 0 ≤ K) (hC : ∀ n : ℕ, |a n| ≤ C * weight n)
    (hK : ∀ M : ℕ, ∑ m ∈ range M, a m ^ 2 ≤ K * M)
    (H2 : ∀ d : ℕ, Tendsto (fun M : ℕ => (∑ m ∈ range M, a m * a (m + d)) / M) atTop
      (𝓝 (if d = 0 then 1 else 0)))
    (u : ℤ → ℝ) (hu : Summable (fun j => weight j * |u j|)) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, (∑' j, u j * coeff a (n + j)) ^ 2) / N) atTop
      (𝓝 (∑' j, u j ^ 2)) := by
  set D := 2 * K + 2 * C ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  have hφ : ∀ n : ℕ, Summable (fun j => ‖u j * coeff a (n + j)‖) := by
    intro n
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) (hu.mul_left (C * weight n))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have := Y_shift_bound a C hC0 hC n j
    calc |u j| * |coeff a (n + j)| ≤ |u j| * (C * weight n * weight j) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = C * weight n * (weight j * |u j|) := by ring
  have hsq : ∀ n : ℕ, (∑' j, u j * coeff a (n + j)) ^ 2 =
      ∑' p : ℤ × ℤ, (u p.1 * coeff a (n + p.1)) * (u p.2 * coeff a (n + p.2)) := by
    intro n; rw [sq, tsum_mul_tsum_of_summable_norm (hφ n) (hφ n)]
  have hsum2 : ∀ n : ℕ, Summable (fun p : ℤ × ℤ =>
      (u p.1 * coeff a (n + p.1)) * (u p.2 * coeff a (n + p.2))) :=
    fun n => summable_mul_of_summable_norm (f := fun j => u j * coeff a (n + j))
      (g := fun j => u j * coeff a (n + j)) (hφ n) (hφ n)
  have hrw : ∀ N : ℕ, (∑ n ∈ range N, (∑' j, u j * coeff a (n + j)) ^ 2) / N =
      ∑' p : ℤ × ℤ, u p.1 * u p.2 * ((∑ n ∈ range N, coeff a (n + p.1) * coeff a (n + p.2)) / N) := by
    intro N
    simp_rw [hsq]
    rw [← Summable.tsum_finsetSum (fun n _ => hsum2 n), ← tsum_div_const]
    congr 1; ext p
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro n _; ring
  have hw0 : ∀ j, 0 ≤ weight j * |u j| := fun j => mul_nonneg (weight_pos j).le (abs_nonneg _)
  have hlim : (∑' j, u j ^ 2) = ∑' p : ℤ × ℤ, u p.1 * u p.2 * (if p.1 = p.2 then 1 else 0) := by
    have hinj : Function.Injective (fun j : ℤ => (j, j)) := fun x y h => by simpa using h
    rw [← hinj.tsum_eq]
    · congr 1; ext j; simp [sq]
    · intro p hp
      by_cases h : p.1 = p.2
      · exact ⟨p.1, Prod.ext rfl h⟩
      · exact absurd (by simp [h]) hp
  rw [hlim]
  refine (tendsto_tsum_of_dominated_convergence
    (f := fun (N : ℕ) (p : ℤ × ℤ) => u p.1 * u p.2 *
      ((∑ n ∈ range N, coeff a (n + p.1) * coeff a (n + p.2)) / N))
    (g := fun p : ℤ × ℤ => u p.1 * u p.2 * (if p.1 = p.2 then 1 else 0))
    (bound := fun p : ℤ × ℤ => D * ((weight p.1 * |u p.1|) * (weight p.2 * |u p.2|)))
    ((Summable.mul_of_nonneg hu hu hw0 hw0).mul_left D) ?_ ?_).congr (fun N => (hrw N).symm)
  · intro p
    exact (climit a H2 p.1 p.2).const_mul _
  · refine Eventually.of_forall (fun N p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hc := cbound a C K hC0 hK0 hC hK p.1 p.2 N
    have hcc : |(∑ n ∈ range N, coeff a (n + p.1) * coeff a (n + p.2)) / N| ≤
        D * weight p.1 * weight p.2 := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp; exact mul_nonneg (mul_nonneg hD0 (weight_pos _).le) (weight_pos _).le
      · rw [abs_div, Nat.abs_cast, div_le_iff₀ (by exact_mod_cast hN)]; exact hc
    calc |u p.1| * |u p.2| * |(∑ n ∈ range N, coeff a (n + p.1) * coeff a (n + p.2)) / N|
        ≤ |u p.1| * |u p.2| * (D * weight p.1 * weight p.2) :=
          mul_le_mul_of_nonneg_left hcc (by positivity)
      _ = _ := by ring

lemma energy (a : ℕ → ℝ) (C K : ℝ) (hC0 : 0 ≤ C) (hK0 : 0 ≤ K) (hC : ∀ n : ℕ, |a n| ≤ C * weight n)
    (hK : ∀ M : ℕ, ∑ m ∈ range M, a m ^ 2 ≤ K * M)
    (H2 : ∀ d : ℕ, Tendsto (fun M : ℕ => (∑ m ∈ range M, a m * a (m + d)) / M) atTop
      (𝓝 (if d = 0 then 1 else 0)))
    (b : Test) (hb : Good b)
    (hsum_b : ∀ n : ℕ, Summable (fun j => b j * (coeff a (n + j) : ℂ))) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, ‖localized a b n‖^2) / (N:ℝ)) atTop
      (𝓝 (∑' j, ‖b j‖^2)) := by
  have hu : Summable (fun j => weight j * |(b j).re|) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (weight_pos j).le (abs_nonneg _))
      (fun j => mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (b j)) (weight_pos j).le) hb
  have hv : Summable (fun j => weight j * |(b j).im|) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (weight_pos j).le (abs_nonneg _))
      (fun j => mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (b j)) (weight_pos j).le) hb
  have h1 := quad a C K hC0 hK0 hC hK H2 (fun j => (b j).re) hu
  have h2 := quad a C K hC0 hK0 hC hK H2 (fun j => (b j).im) hv
  have hloc : ∀ n : ℕ, ‖localized a b n‖^2 = (∑' j, (b j).re * coeff a (n + j))^2 +
      (∑' j, (b j).im * coeff a (n + j))^2 := by
    intro n
    unfold localized
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_tsum (hsum_b n), Complex.im_tsum (hsum_b n)]
    simp [sq]
  have hlim : ∑' j, ‖b j‖^2 = ∑' j, (b j).re^2 + ∑' j, (b j).im^2 := by
    rw [← Summable.tsum_add (sumsq _ hu) (sumsq _ hv)]
    congr 1; ext j; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hlim]
  refine (h1.add h2).congr (fun N => ?_)
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1; apply Finset.sum_congr rfl; intro n _; rw [hloc]

lemma boundary_of (a : ℕ → ℝ) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ n : ℕ, |a n| ≤ C * weight n)
    (H2 : ∀ d : ℕ, Tendsto (fun M : ℕ => (∑ m ∈ range M, a m * a (m + d)) / M) atTop
      (𝓝 (if d = 0 then 1 else 0))) :
    Boundary a := by
  obtain ⟨K, hK0, hK⟩ := sq_sum_bound a (by simpa using H2 0)
  have hlin : ∀ n : ℕ, |a n| ≤ C * (1 + n) := fun n =>
    (hC n).trans (mul_le_mul_of_nonneg_left (weight_le_nat n) hC0)
  have hgeo : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n : ℕ => C * (1 + n) * r ^ n) := by
    intro r hr0 hr1
    have h1 := summable_geometric_of_lt_one hr0 hr1
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
    have := (h1.add h2).mul_left C
    refine this.congr (fun n => ?_)
    simp; ring
  have hterm : ∀ z : ℂ, ∀ n : ℕ, ‖(a n : ℂ) * z ^ n‖ ≤ C * (1 + n) * ‖z‖ ^ n := by
    intro z n; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hlin n) (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    exact Summable.of_norm_bounded (hgeo ‖z‖ (norm_nonneg _) hz) (hterm z)
  · intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    set r := (‖z‖ + 1) / 2
    have hr1 : r < 1 := by simp only [r]; linarith
    have hzr : ‖z‖ < r := by simp only [r]; linarith
    have hd : DifferentiableOn ℂ (powerSeries a) (Metric.ball 0 r) := by
      apply Complex.differentiableOn_tsum_of_summable_norm (hgeo r (by positivity) hr1)
        (fun n => by fun_prop) Metric.isOpen_ball
      intro n w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      calc _ ≤ C * (1 + n) * ‖w‖ ^ n := hterm w n
        _ ≤ C * (1 + n) * r ^ n := by gcongr
    exact (hd.differentiableAt (Metric.isOpen_ball.mem_nhds (by simpa using hzr))).differentiableWithinAt
  · rintro t ⟨z, hz⟩
    have h1 : Tendsto (fun n => circleTerm a t n) atTop (𝓝 0) := by
      have := (hz.comp (tendsto_add_atTop_nat 1)).sub hz
      rw [sub_self] at this
      refine this.congr (fun n => ?_)
      simp [Finset.sum_range_succ]
    have h3 : ∀ n, ‖circleTerm a t n‖ = |a n| := by
      intro n; unfold circleTerm
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]; simp
    have h2 : Tendsto (fun n => a n * a (n + 0)) atTop (𝓝 0) := by
      have := h1.norm
      simp only [norm_zero, h3] at this
      have := this.mul this
      simp only [mul_zero] at this
      refine this.congr (fun n => ?_)
      simp only [add_zero]; exact abs_mul_abs_self _
    have h4 := h2.cesaro
    have h5 := H2 0
    simp only at h5
    have : Tendsto (fun M : ℕ => (∑ m ∈ range M, a m * a (m + 0)) / M) atTop (𝓝 0) :=
      h4.congr (fun M => by rw [div_eq_inv_mul])
    exact one_ne_zero (tendsto_nhds_unique h5 this)
  · intro b hb
    have hbN : Summable (fun n : ℕ => weight n * ‖b n‖) := hb.comp_injective Nat.cast_injective
    have hs : Summable (fun n : ℕ => (a n : ℂ) * b n) := by
      refine Summable.of_norm_bounded (hbN.mul_left C) (fun n => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |a n| * ‖b n‖ ≤ C * weight n * ‖b n‖ := mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)
        _ = _ := by ring
    have hsb : ∀ n : ℕ, Summable (fun j : ℤ => b j * (coeff a (n+j) : ℂ)) := by
      intro n
      refine Summable.of_norm_bounded ((hb.mul_left (C * weight n))) (fun j => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := Y_shift_bound a C hC0 hC n j
      calc ‖b j‖ * |coeff a (n+j)| ≤ ‖b j‖ * (C * weight n * weight j) :=
            mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ = _ := by ring
    refine ⟨hs, ?_, hsb, energy a C K hC0 hK0 hC hK H2 b hb hsb⟩
    unfold pairingAt action
    apply tendsto_tsum_of_dominated_convergence hs.norm
    · intro n
      have : Tendsto (fun r : ℝ => (r:ℂ)^n * ((a n : ℂ) * b n)) (𝓝 1)
          (𝓝 (((1:ℝ):ℂ)^n * ((a n:ℂ) * b n))) := by
        apply Continuous.tendsto; fun_prop
      simp only [Complex.ofReal_one, one_pow, one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr n
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)

end OMA.P_mo_138619
namespace OMA.P_mo_138619

section prob
open Function
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}

lemma integrable_exp_of_law {n : ℕ} (h : HasLaw (X n) (gaussianReal 0 1) μ) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * X n ω)) μ := by
  have := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
  rw [← h.map_eq] at this
  exact (integrable_map_measure
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    h.aemeasurable).mp this

lemma integrable_of_law {n : ℕ} (h : HasLaw (X n) (gaussianReal 0 1) μ) : Integrable (X n) μ := by
  have := (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by norm_num)).integrable le_rfl
  rw [← h.map_eq] at this
  exact (integrable_map_measure aestronglyMeasurable_id h.aemeasurable).mp this

lemma integral_of_law {n : ℕ} (h : HasLaw (X n) (gaussianReal 0 1) μ) : ∫ ω, X n ω ∂μ = 0 := by
  have := integral_id_gaussianReal (μ := 0) (v := 1)
  rw [← h.map_eq, integral_map h.aemeasurable continuous_id'.aestronglyMeasurable] at this
  exact this

lemma tail_bound {n : ℕ} (h : HasLaw (X n) (gaussianReal 0 1) μ) (c : ℝ) (hc : 0 ≤ c) :
    μ.real ({ω | c ≤ X n ω} ∪ {ω | X n ω ≤ -c}) ≤ 2 * Real.exp (-(c^2) / 2) := by
  have hm : ∀ t, mgf (X n) μ t = Real.exp (t^2/2) := fun t => by
    rw [mgf_gaussianReal h.map_eq]; simp
  have h1 := measure_ge_le_exp_mul_mgf (X := X n) (μ := μ) c hc (integrable_exp_of_law h c)
  have h2 := measure_le_le_exp_mul_mgf (X := X n) (μ := μ) (-c) (neg_nonpos.mpr hc)
    (integrable_exp_of_law h (-c))
  rw [hm] at h1 h2
  have e1 : Real.exp (-c * c) * Real.exp (c^2/2) = Real.exp (-(c^2)/2) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (- -c * -c) * Real.exp ((-c)^2/2) = Real.exp (-(c^2)/2) := by
    rw [← Real.exp_add]; ring_nf
  calc _ ≤ μ.real {ω | c ≤ X n ω} + μ.real {ω | X n ω ≤ -c} := measureReal_union_le _ _
    _ ≤ _ := by linarith

lemma growth (hlaw : ∀ n, HasLaw (X n) (gaussianReal 0 1) μ) :
    ∀ᵐ ω ∂μ, ∃ C, 0 ≤ C ∧ ∀ n : ℕ, |X n ω| ≤ C * weight n := by
  set s : ℕ → Set Ω := fun n => {ω | 2 * weight n ≤ X n ω} ∪ {ω | X n ω ≤ -(2 * weight n)}
  have hs : ∀ n : ℕ, μ (s n) ≤ ENNReal.ofReal (2 / ((n:ℝ) + 1) ^ 2) := by
    intro n
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    refine (tail_bound (hlaw n) (2 * weight n) (by linarith [weight_pos (n:ℤ)])).trans ?_
    have hw := weight_sq (n:ℤ)
    simp only [Int.natAbs_natCast] at hw
    have hpos : (0:ℝ) < 1 + n := by positivity
    have hL : Real.exp (Real.log (1 + n)) = 1 + n := Real.exp_log hpos
    have : Real.exp (-(2 * weight n)^2 / 2) ≤ 1 / ((n:ℝ) + 1)^2 := by
      rw [show -(2 * weight (n:ℤ))^2 / 2 = -2 + (-2) * Real.log (1 + n) by rw [mul_pow, hw]; ring]
      rw [le_div_iff₀ (by positivity)]
      calc Real.exp (-2 + (-2) * Real.log (1 + n)) * ((n:ℝ) + 1) ^ 2
          = Real.exp (-2 + (-2) * Real.log (1 + n)) *
              (Real.exp (Real.log (1 + n)) * Real.exp (Real.log (1 + n))) := by rw [hL]; ring
        _ = Real.exp (-2) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    calc 2 * Real.exp (-(2 * weight n)^2 / 2) ≤ 2 * (1 / ((n:ℝ) + 1)^2) := by linarith
      _ = _ := by ring
  have hS : Summable (fun n : ℕ => 2 / ((n:ℝ) + 1) ^ 2) := by
    have h1 : Summable (fun n : ℕ => 1 / ((n:ℝ))^2) := Real.summable_one_div_nat_pow.mpr one_lt_two
    have h2 := (summable_nat_add_iff 1).mpr h1
    refine (h2.mul_left 2).congr (fun n => ?_)
    push_cast; ring
  have hsum : (∑' n, μ (s n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hs)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hS]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hω
  have h0 : 0 ≤ ∑ n ∈ range N0, |X n ω| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨2 + ∑ n ∈ range N0, |X n ω|, by positivity, fun n => ?_⟩
  have hw := weight_ge_one (n:ℤ)
  by_cases hn : N0 ≤ n
  · have := hN0 n hn
    simp only [s, Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at this
    have : |X n ω| ≤ 2 * weight n := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [weight_pos (n:ℤ)]
  · have : |X n ω| ≤ ∑ n ∈ range N0, |X n ω| :=
      Finset.single_le_sum (f := fun n => |X n ω|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
    nlinarith

lemma slln_sq (hind : iIndepFun X μ) (hlaw : ∀ n, HasLaw (X n) (gaussianReal 0 1) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun M : ℕ => (∑ m ∈ range M, X m ω * X m ω) / M) atTop (𝓝 1) := by
  have hi : Integrable (fun x : ℝ => x * x) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).integrable_sq
    simpa [sq] using this
  have hint : Integrable (fun ω => X 0 ω * X 0 ω) μ := by
    rw [← (hlaw 0).map_eq] at hi
    exact (integrable_map_measure (continuous_id.mul continuous_id).aestronglyMeasurable
      (hlaw 0).aemeasurable).mp hi
  have hindep : Pairwise ((· ⟂ᵢ[μ] ·) on (fun m ω => X m ω * X m ω)) := by
    intro i j hij
    exact (hind.indepFun hij).comp (measurable_id.mul measurable_id) (measurable_id.mul measurable_id)
  have hident : ∀ i, IdentDistrib (fun ω => X i ω * X i ω) (fun ω => X 0 ω * X 0 ω) μ μ := by
    intro i
    have : IdentDistrib (X i) (X 0) μ μ :=
      ⟨(hlaw i).aemeasurable, (hlaw 0).aemeasurable, by rw [(hlaw i).map_eq, (hlaw 0).map_eq]⟩
    exact this.comp (measurable_id.mul measurable_id)
  have h1 : ∫ x, x * x ∂(gaussianReal 0 1) = 1 := by
    have := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at this
    simp only [id, integral_id_gaussianReal, sub_zero] at this
    simpa [sq] using this
  have hmean : μ[fun ω => X 0 ω * X 0 ω] = 1 := by
    rw [← h1, ← (hlaw 0).map_eq, integral_map (f := fun x : ℝ => x * x) (hlaw 0).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  filter_upwards [strong_law_ae _ hint hindep hident] with ω hω
  rw [hmean] at hω
  refine hω.congr (fun M => ?_)
  simp [smul_eq_mul, div_eq_inv_mul]

lemma slln_cross (hind : iIndepFun X μ) (hlaw : ∀ n, HasLaw (X n) (gaussianReal 0 1) μ)
    (d : ℕ) (hd : 0 < d) :
    ∀ᵐ ω ∂μ, Tendsto (fun M : ℕ => (∑ m ∈ range M, X m ω * X (m + d) ω) / M) atTop (𝓝 0) := by
  set q := d + 1 with hq
  have hr : ∀ r < q, ∀ᵐ ω ∂μ, Tendsto (fun I : ℕ =>
      (∑ i ∈ range I, X (r + q*i) ω * X (r + q*i + d) ω) / I) atTop (𝓝 0) := by
    intro r hr
    set Z : ℕ → Ω → ℝ := fun i ω => X (r + q*i) ω * X (r + q*i + d) ω with hZ
    have hpair : ∀ i, HasLaw (fun ω => (X (r+q*i) ω, X (r+q*i+d) ω))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) μ := by
      intro i
      have hij : IndepFun (X (r+q*i)) (X (r+q*i+d)) μ := hind.indepFun (by omega)
      refine ⟨(hlaw _).aemeasurable.prodMk (hlaw _).aemeasurable, ?_⟩
      rw [(indepFun_iff_map_prod_eq_prod_map_map (hlaw _).aemeasurable (hlaw _).aemeasurable).mp hij,
        (hlaw _).map_eq, (hlaw _).map_eq]
    have hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ := by
      intro i
      have : IdentDistrib (fun ω => (X (r+q*i) ω, X (r+q*i+d) ω))
          (fun ω => (X (r+q*0) ω, X (r+q*0+d) ω)) μ μ :=
        ⟨(hpair i).aemeasurable, (hpair 0).aemeasurable, by rw [(hpair i).map_eq, (hpair 0).map_eq]⟩
      exact this.comp (measurable_fst.mul measurable_snd)
    have hne : ∀ x y : ℕ, x ≠ y → r + q * x ≠ r + q * y + d := by
      intro x y hxy h
      rcases Nat.lt_or_gt_of_ne hxy with h' | h'
      · have : q * x < q * y := Nat.mul_lt_mul_of_pos_left h' (by omega)
        omega
      · have : q * (y+1) ≤ q * x := Nat.mul_le_mul_left q h'
        rw [mul_add, mul_one] at this
        omega
    have hindep : Pairwise ((· ⟂ᵢ[μ] ·) on Z) := by
      intro i i' hii'
      have hne2 : r + q * i ≠ r + q * i' := by
        intro h; apply hii'
        have : q * i = q * i' := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      exact hind.indepFun_mul_mul₀ (fun n => (hlaw n).aemeasurable) _ _ _ _ hne2 (hne i i' hii')
        (by have := hne i' i (Ne.symm hii'); omega) (by omega)
    have hindep0 : IndepFun (X (r+q*0)) (X (r+q*0+d)) μ := hind.indepFun (by omega)
    have hint : Integrable (Z 0) μ :=
      hindep0.integrable_mul (integrable_of_law (hlaw _)) (integrable_of_law (hlaw _))
    have hmean : μ[Z 0] = 0 := by
      have := hindep0.integral_mul_eq_mul_integral (hlaw _).aemeasurable.aestronglyMeasurable
        (hlaw _).aemeasurable.aestronglyMeasurable
      simp only [Pi.mul_def] at this
      rw [hZ]; simp only
      rw [this, integral_of_law (hlaw _), zero_mul]
    filter_upwards [strong_law_ae Z hint hindep hident] with ω hω
    rw [hmean] at hω
    refine hω.congr (fun I => ?_)
    simp [Z, smul_eq_mul, div_eq_inv_mul]
  have hall : ∀ᵐ ω ∂μ, ∀ r : ℕ, r < q → Tendsto (fun I : ℕ =>
      (∑ i ∈ range I, X (r + q*i) ω * X (r + q*i + d) ω) / I) atTop (𝓝 0) := by
    rw [ae_all_iff]; intro r
    by_cases h : r < q
    · filter_upwards [hr r h] with ω hω _ using hω
    · exact Eventually.of_forall (fun ω h' => absurd h' h)
  filter_upwards [hall] with ω hω
  exact comb (fun m => X m ω * X (m + d) ω) q (by omega) (fun r hr => hω r hr)

lemma slln_all (hind : iIndepFun X μ) (hlaw : ∀ n, HasLaw (X n) (gaussianReal 0 1) μ) :
    ∀ᵐ ω ∂μ, ∀ d : ℕ, Tendsto (fun M : ℕ => (∑ m ∈ range M, X m ω * X (m + d) ω) / M) atTop
      (𝓝 (if d = 0 then 1 else 0)) := by
  rw [ae_all_iff]; intro d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · filter_upwards [slln_sq hind hlaw] with ω hω; simpa using hω
  · filter_upwards [slln_cross hind hlaw d hd] with ω hω; simpa [hd.ne'] using hω

lemma norm_cexp_t (t x : ℝ) : ‖Complex.exp (t * x * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

lemma law_part (hind : iIndepFun X μ) (hlaw : ∀ n, HasLaw (X n) (gaussianReal 0 1) μ)
    (hgrowth : ∀ᵐ ω ∂μ, ∃ C, 0 ≤ C ∧ ∀ n : ℕ, |X n ω| ≤ C * weight n)
    (b : Test) (hb : Good b) :
    HasLaw (fun ω => (action (fun n => X n ω) b).re)
      (gaussianReal 0 (∑' n : ℕ, (b n).re ^ 2).toNNReal) μ := by
  set c : ℕ → ℝ := fun n => (b n).re with hcdef
  have hbN : Summable (fun n : ℕ => weight n * ‖b n‖) := hb.comp_injective Nat.cast_injective
  have hc : Summable (fun n : ℕ => |c n|) := Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun n => (Complex.abs_re_le_norm _).trans (le_mul_of_one_le_left (norm_nonneg _)
      (weight_ge_one n))) hbN
  have hc2 : Summable (fun n : ℕ => c n ^ 2) := by
    have hT : ∀ j, |c j| ≤ ∑' k, |c k| := fun j => hc.le_tsum j (fun k _ => abs_nonneg _)
    refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_) (hc.mul_left (∑' k, |c k|))
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (hT j) (abs_nonneg _)
  set Y : ℕ → Ω → ℝ := fun i => (fun x => c i * x) ∘ X i with hYdef
  have hY : iIndepFun Y μ := hind.comp (fun i x => c i * x) (fun i => measurable_const.mul measurable_id)
  have hYm : ∀ i, AEMeasurable (Y i) μ := fun i => (hlaw i).aemeasurable.const_mul (c i)
  have hYlaw : ∀ i, μ.map (Y i) = gaussianReal 0 (NNReal.mk (c i ^ 2) (sq_nonneg _)) := by
    intro i
    rw [hYdef]; simp only
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul (c i)).aemeasurable
      (hlaw i).aemeasurable, (hlaw i).map_eq, gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
  set S : ℕ → Ω → ℝ := fun N => ∑ j ∈ range N, Y j with hSdef
  have hSm : ∀ N, AEMeasurable (S N) μ := by
    intro N; rw [hSdef]; simp only
    exact Finset.aemeasurable_sum _ (fun i _ => hYm i)
  set vN : ℕ → NNReal := fun N => ∑ j ∈ range N, NNReal.mk (c j ^ 2) (sq_nonneg _) with hvN
  have hSlaw : ∀ N, μ.map (S N) = gaussianReal 0 (vN N) := by
    intro N
    induction N with
    | zero =>
      simp only [hSdef, hvN, Finset.range_zero, Finset.sum_empty, gaussianReal_zero_var]
      rw [show (0 : Ω → ℝ) = fun _ => 0 from rfl, Measure.map_const, measure_univ, one_smul]
    | succ N ih =>
      have e1 : S (N+1) = S N + Y N := by simp [hSdef, Finset.sum_range_succ]
      have e2 : vN (N+1) = vN N + NNReal.mk (c N ^ 2) (sq_nonneg _) := Finset.sum_range_succ _ _
      rw [e1, e2, gaussianReal_add_gaussianReal_of_indepFun (hY.indepFun_sum_range_succ₀ hYm N) ih
        (hYlaw N), add_zero]
  have hSapp : ∀ N ω, S N ω = ∑ j ∈ range N, c j * X j ω := by
    intro N ω; simp [hSdef, hYdef, Finset.sum_apply]
  set T : Ω → ℝ := fun ω => ∑' n, c n * X n ω with hTdef
  have hae : ∀ᵐ ω ∂μ, (action (fun n => X n ω) b).re = T ω ∧
      Tendsto (fun N => S N ω) atTop (𝓝 (T ω)) := by
    filter_upwards [hgrowth] with ω ⟨C, hC0, hC⟩
    have hs : Summable (fun n : ℕ => ((X n ω : ℝ) : ℂ) * b n) := by
      refine Summable.of_norm_bounded (hbN.mul_left C) (fun n => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |X n ω| * ‖b n‖ ≤ C * weight n * ‖b n‖ := mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)
        _ = _ := by ring
    have hsr : Summable (fun n => c n * X n ω) := by
      refine Summable.of_norm_bounded (hbN.mul_left C) (fun n => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |c n| * |X n ω| ≤ ‖b n‖ * (C * weight n) :=
            mul_le_mul (Complex.abs_re_le_norm _) (hC n) (abs_nonneg _) (norm_nonneg _)
        _ = _ := by ring
    refine ⟨?_, ?_⟩
    · unfold action; rw [Complex.re_tsum hs]; congr 1; ext n; simp [hcdef, mul_comm]
    · simp only [hSapp]; exact hsr.hasSum.tendsto_sum_nat
  have hTm : AEMeasurable T μ :=
    aemeasurable_of_tendsto_metrizable_ae' hSm (by filter_upwards [hae] with ω hω using hω.2)
  have hTlaw : HasLaw T (gaussianReal 0 (∑' n : ℕ, (b n).re ^ 2).toNNReal) μ := by
    refine ⟨hTm, ?_⟩
    apply Measure.ext_of_charFun
    funext t
    have hcont : Continuous (fun x : ℝ => Complex.exp (t * x * Complex.I)) := by fun_prop
    have hS_cf : ∀ N, ∫ ω, Complex.exp (t * S N ω * Complex.I) ∂μ =
        Complex.exp (t * 0 * Complex.I - (vN N : ℝ) * t ^ 2 / 2) := by
      intro N
      have := charFun_gaussianReal (μ := 0) (v := vN N) t
      rw [← hSlaw N, charFun_apply_real, integral_map (hSm N) hcont.aestronglyMeasurable] at this
      exact this
    have hlim1 : Tendsto (fun N => ∫ ω, Complex.exp (t * S N ω * Complex.I) ∂μ) atTop
        (𝓝 (∫ ω, Complex.exp (t * T ω * Complex.I) ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      · intro N; exact (hcont.measurable.comp_aemeasurable (hSm N)).aestronglyMeasurable
      · exact integrable_const _
      · intro N; exact Eventually.of_forall (fun ω => (norm_cexp_t t _).le)
      · filter_upwards [hae] with ω hω
        exact (hcont.tendsto _).comp hω.2
    have hvlim : Tendsto (fun N => ((vN N : NNReal) : ℝ)) atTop (𝓝 (∑' n, c n ^ 2)) := by
      have := hc2.hasSum.tendsto_sum_nat
      refine this.congr (fun N => ?_)
      simp only [hvN, NNReal.coe_sum, NNReal.coe_mk]
    have hlim2 : Tendsto (fun N => Complex.exp (t * 0 * Complex.I - (vN N : ℝ) * t ^ 2 / 2)) atTop
        (𝓝 (Complex.exp (t * 0 * Complex.I - ((∑' n, c n ^ 2 : ℝ) : ℂ) * t ^ 2 / 2))) := by
      have hc' : Continuous (fun x : ℝ => Complex.exp (t * 0 * Complex.I - (x:ℂ) * t ^ 2 / 2)) := by
        fun_prop
      exact (hc'.tendsto _).comp hvlim
    rw [charFun_apply_real, integral_map hTm hcont.aestronglyMeasurable, charFun_gaussianReal,
      tendsto_nhds_unique hlim1 (hlim2.congr (fun N => (hS_cf N).symm))]
    congr 4
    rw [Real.coe_toNNReal _ (tsum_nonneg (fun n => sq_nonneg _))]
  exact hTlaw.congr (by filter_upwards [hae] with ω hω using hω.1)

end prob

end OMA.P_mo_138619

theorem OMA.solution : type_of% @OMA.S_mo_138619.main := by
  intro Ω _ μ _ X hind hlaw
  have hg := OMA.P_mo_138619.growth hlaw
  have hs := OMA.P_mo_138619.slln_all hind hlaw
  refine ⟨?_, fun b hb => OMA.P_mo_138619.law_part hind hlaw hg b hb⟩
  filter_upwards [hg, hs] with ω ⟨C, hC0, hC⟩ h2
  exact OMA.P_mo_138619.boundary_of (fun n => X n ω) C hC0 hC h2
