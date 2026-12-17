import OMAStatements.S_mo_288976

open OMA.S_mo_288976
open Complex Real MeasureTheory Filter Topology Finset Set

namespace OMA.P_mo_288976

lemma finsum_mem_le_of_subset {α : Type*} {s t : Set α} {f : α → ℝ}
    (hst : s ⊆ t) (ht : t.Finite) (hf : ∀ x ∈ t, 0 ≤ f x) :
    ∑ᶠ x ∈ s, f x ≤ ∑ᶠ x ∈ t, f x := by
  rw [finsum_mem_def, finsum_mem_def]
  refine finsum_le_finsum' ((ht.subset hst).subset Set.support_indicator_subset)
    (ht.subset Set.support_indicator_subset) fun x => ?_
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem (hst hxs)]
  · rw [Set.indicator_of_notMem hxs]
    by_cases hxt : x ∈ t
    · rw [Set.indicator_of_mem hxt]; exact hf x hxt
    · rw [Set.indicator_of_notMem hxt]

/-! ### Section 1: Elementary bounds on `LFunction χ` -/

lemma norm_char_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ n‖ ≤ 1 := by
  by_cases h : IsUnit (n : ZMod q)
  · obtain ⟨u, hu⟩ := h
    have hpow : (χ n) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← hu, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm : ‖χ n‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
    nlinarith [pow_nonneg (norm_nonneg (χ n)) (Fintype.card (ZMod q)ˣ),
      show ‖χ n‖ ≤ 1 by
        by_contra hgt
        push_neg at hgt
        have := one_lt_pow₀ hgt hpos.ne'
        linarith]
  · rw [χ.map_nonunit h, norm_zero]
    norm_num

set_option maxHeartbeats 2500000 in
lemma norm_LFunction_re_two_ge {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s.re = 2) :
    (1 / 4 : ℝ) ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hs1 : 1 < s.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1, LSeries]
  have hsumm : Summable (fun n : ℕ => LSeries.term (fun k => χ k) s n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) ?_ ?_
    · simpa using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    · intro n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), hs]
        rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
        exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) (norm_char_le_one χ n)
  have hsplit : ∑' n : ℕ, LSeries.term (fun k => χ k) s n =
      LSeries.term (fun k => χ k) s 0 +
      LSeries.term (fun k => χ k) s 1 +
      ∑' n : ℕ, LSeries.term (fun k => χ k) s (n + 2) := by
    rw [hsumm.tsum_eq_zero_add]
    have hsumm1 : Summable (fun n : ℕ => LSeries.term (fun k => χ k) s (n + 1)) :=
      (summable_nat_add_iff 1).mpr hsumm
    rw [hsumm1.tsum_eq_zero_add, add_assoc]
  rw [hsplit]
  have h0 : LSeries.term (fun k => χ k) s 0 = 0 := by simp [LSeries.term]
  have h1 : LSeries.term (fun k => χ k) s 1 = 1 := by simp [LSeries.term]
  rw [h0, zero_add, h1]
  have htail_le : ‖∑' n : ℕ, LSeries.term (fun k => χ k) s (n + 2)‖ ≤ 3 / 4 := by
    have hsumm2 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) := by
      have := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      have h2 := (summable_nat_add_iff 2).mpr this
      refine h2.congr fun n => ?_
      simp [Real.rpow_two, one_div]
    have hnorm_le : ‖∑' n : ℕ, LSeries.term (fun k => χ k) s (n + 2)‖ ≤
        ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
      calc ‖∑' n : ℕ, LSeries.term (fun k => χ k) s (n + 2)‖
          ≤ ∑' n : ℕ, ‖LSeries.term (fun k => χ k) s (n + 2)‖ :=
            norm_tsum_le_tsum_norm ((summable_nat_add_iff 2).mpr hsumm).norm
        _ ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
            refine Summable.tsum_le_tsum (fun n => ?_) ((summable_nat_add_iff 2).mpr hsumm).norm hsumm2
            rw [LSeries.term_of_ne_zero (by omega), norm_div,
              Complex.norm_natCast_cpow_of_pos (by omega), hs]
            have hrp : ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) = ((n + 2 : ℕ) : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
            rw [hrp]
            exact div_le_div_of_nonneg_right (norm_char_le_one χ (n + 2)) (sq_nonneg _)
    have hsum_bound : ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤ 3 / 4 := by
      refine hsumm2.tsum_le_of_sum_range_le fun M => ?_
      cases M with
      | zero => norm_num
      | succ M =>
        have hstep : ∀ k : ℕ,
            ∑ n ∈ Finset.range (k + 1), (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤
            3 / 4 - 1 / ((k + 2 : ℕ) : ℝ) := by
          intro k
          induction k with
          | zero =>
            simp only [Finset.sum_range_one, zero_add, Nat.cast_ofNat]
            norm_num
          | succ k ih =>
            rw [Finset.sum_range_succ]
            have hk : (0 : ℝ) < (k + 2 : ℕ) := by positivity
            have hk1 : (0 : ℝ) < (k + 3 : ℕ) := by positivity
            have hdiff : (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ 2 ≤
                1 / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ) := by
              have hcast : ((k + 3 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
              rw [div_sub_div _ _ hk.ne' hk1.ne', one_mul, mul_one, hcast]
              have h1 : ((k + 2 : ℕ) : ℝ) + 1 - ((k + 2 : ℕ) : ℝ) = 1 := by ring
              rw [h1]
              gcongr
              nlinarith
            linarith
        have := hstep M
        have hpos : (0 : ℝ) ≤ 1 / ((M + 2 : ℕ) : ℝ) := by positivity
        linarith
    linarith
  have htri := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, LSeries.term (fun k => χ k) s (n + 2)))
  simp only [sub_neg_eq_add, norm_one, norm_neg] at htri
  linarith

/-- Partial sum of a Dirichlet character. -/
noncomputable def charPartialSum {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 k, χ n

set_option maxHeartbeats 2500000 in
lemma norm_charPartialSum_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (k : ℕ) :
    ‖charPartialSum χ k‖ ≤ (q : ℝ) := by
  have hq : q ≠ 1 := by
    intro hq1
    subst hq1
    apply hχ
    ext x

    rw [Subsingleton.elim x (1 : (ZMod 1)ˣ)]; simp
  have h0 : χ 0 = 0 := χ.map_zero' hq
  have hsum_all : ∑ x : ZMod q, χ x = 0 := χ.sum_eq_zero_of_ne_one hχ
  have hblock : ∀ a : ℕ, ∑ i ∈ Finset.range q, χ (a + i : ℕ) = 0 := by
    intro a
    have hbij : ∑ i ∈ Finset.range q, χ (a + i : ℕ) = ∑ x : ZMod q, χ ((a : ZMod q) + x) := by
      have hcard : Fintype.card (ZMod q) = q := ZMod.card q
      rw [← Finset.sum_coe_sort (Finset.range q)]
      refine Fintype.sum_equiv (Equiv.ofBijective (fun i : Finset.range q => (i.1 : ZMod q)) ?_) _ _ ?_
      · constructor
        · intro i j hij
          have hi : i.1 < q := Finset.mem_range.mp i.2
          have hj : j.1 < q := Finset.mem_range.mp j.2
          ext
          exact (ZMod.val_natCast_of_lt hi).symm.trans ((congrArg ZMod.val hij).trans (ZMod.val_natCast_of_lt hj))
        · intro x
          refine ⟨⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x)⟩, ?_⟩
          simp
      · intro i
        simp only [Nat.cast_add]; rfl
    rw [hbij]
    have hshift : ∑ x : ZMod q, χ ((a : ZMod q) + x) = ∑ x : ZMod q, χ x :=
      Equiv.sum_comp (Equiv.addLeft (a : ZMod q)) (fun x => χ x)
    rw [hshift, hsum_all]
  have hrange : charPartialSum χ k = ∑ n ∈ Finset.range (k + 1), χ n := by
    rw [charPartialSum]
    have h1 : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h1, Finset.sum_insert (by simp), Nat.cast_zero, h0, zero_add]
  rw [hrange]
  have hmod : ∀ m : ℕ, ∑ n ∈ Finset.range (m * q), χ n = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add, hblock]
  have hdiv : k + 1 = ((k + 1) / q) * q + (k + 1) % q := by
    rw [mul_comm]; exact (Nat.div_add_mod (k + 1) q).symm
  rw [hdiv, Finset.sum_range_add, hmod, zero_add]
  calc ‖∑ x ∈ Finset.range ((k + 1) % q), χ (((k + 1) / q) * q + x : ℕ)‖
      ≤ ∑ x ∈ Finset.range ((k + 1) % q), ‖χ (((k + 1) / q) * q + x : ℕ)‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ Finset.range ((k + 1) % q), (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => norm_char_le_one χ _
    _ = (((k + 1) % q : ℕ) : ℝ) := by simp
    _ ≤ (q : ℝ) := by
        exact_mod_cast (Nat.mod_lt (k + 1) (Nat.pos_of_ne_zero (NeZero.ne q))).le

lemma cpow_step {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : x ≤ y)
    (hlen : y - x ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖(y : ℂ) ^ (-s) - (x : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
  refine le_trans (norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => (t : ℂ) ^ (-s))
    (f' := fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1))
    (C := ‖s‖ * a ^ (-s.re - 1)) ?_ ?_ y (Set.right_mem_Icc.mpr hy))
    (mul_le_of_le_one_right (by positivity) hlen)
  · intro t ht
    have hp : 0 < t := ha.trans_le (hx.trans ht.1)
    exact (Complex.hasStrictDerivAt_cpow_const (x := (t : ℂ)) (c := -s)
      (Or.inl hp)).hasDerivAt.comp_ofReal.hasDerivWithinAt
  · intro t ht
    have hp : 0 < t := ha.trans_le (hx.trans ht.1)
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hp, sub_re, neg_re, one_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha (hx.trans ht.1) (by linarith)) (norm_nonneg _)
lemma norm_cpow_sub_succ_le {a : ℕ} (ha : 1 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    ‖(a : ℂ) ^ (-s) - ((a + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (a : ℝ) ^ (-s.re - 1) := by
  have ha_pos : (0 : ℝ) < a := by positivity
  rw [norm_sub_rev]
  simpa only [Complex.ofReal_natCast] using
    cpow_step ha_pos le_rfl (y := ((a+1 : ℕ) : ℝ)) (by push_cast; linarith)
      (by push_cast; linarith) hs

set_option maxHeartbeats 2500000 in
lemma sum_rpow_neg_sub_one_le {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : 0 < u) :
    ∑' n : ℕ, ((N + n : ℕ) : ℝ) ^ (-u - 1) ≤ (N : ℝ) ^ (-u - 1) + (N : ℝ) ^ (-u) / u := by
  have hsumm : Summable (fun n : ℕ => ((N + n : ℕ) : ℝ) ^ (-u - 1)) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(u + 1))) := by
      have := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < u + 1)
      refine this.congr fun n => ?_
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
    have h2 := (summable_nat_add_iff N).mpr h1
    refine h2.congr fun n => ?_
    have : -u - 1 = -(u + 1) := by ring
    rw [this, add_comm N n]
  rw [hsumm.tsum_eq_zero_add]
  simp only [add_zero]
  have htail : ∑' n : ℕ, ((N + (n + 1) : ℕ) : ℝ) ^ (-u - 1) ≤ (N : ℝ) ^ (-u) / u := by
    have hsumm' : Summable (fun n : ℕ => ((N + (n + 1) : ℕ) : ℝ) ^ (-u - 1)) :=
      (summable_nat_add_iff 1).mpr hsumm
    refine hsumm'.tsum_le_of_sum_range_le fun M => ?_
    have hstep : ∀ n : ℕ, ((N + (n + 1) : ℕ) : ℝ) ^ (-u - 1) ≤
        (((N + n : ℕ) : ℝ) ^ (-u) - ((N + (n + 1) : ℕ) : ℝ) ^ (-u)) / u := by
      intro n
      have ha : (0 : ℝ) < (N + n : ℕ) := by positivity
      have hb : ((N + n : ℕ) : ℝ) ≤ ((N + (n + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      have hderiv : ∀ x ∈ Set.uIcc ((N + n : ℕ) : ℝ) ((N + (n + 1) : ℕ) : ℝ),
          HasDerivAt (fun t : ℝ => -t ^ (-u) / u) (x ^ (-u - 1)) x := by
        intro x hx
        rw [Set.uIcc_of_le hb] at hx
        have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
        have h1 := Real.hasDerivAt_rpow_const (p := -u) (Or.inl hx_pos.ne')
        have h2 := (h1.neg.div_const u)
        have he : -(-u * x ^ (-u - 1)) / u = x ^ (-u - 1) := by
          field_simp
        rw [← he]
        exact h2

      have hint : IntervalIntegrable (fun t : ℝ => t ^ (-u - 1)) volume ((N + n : ℕ) : ℝ) ((N + (n + 1) : ℕ) : ℝ) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hb]
        intro x hx
        have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
        exact (Real.continuousAt_rpow_const x (-u - 1) (Or.inl hx_pos.ne')).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      have hmono : ∫ t in ((N + n : ℕ) : ℝ)..((N + (n + 1) : ℕ) : ℝ), ((N + (n + 1) : ℕ) : ℝ) ^ (-u - 1) ≤
          ∫ t in ((N + n : ℕ) : ℝ)..((N + (n + 1) : ℕ) : ℝ), t ^ (-u - 1) := by
        refine intervalIntegral.integral_mono_on hb intervalIntegrable_const hint fun x hx => ?_
        exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha hx.1) hx.2 (by linarith)
      rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hmono
      have hdiff : ((N + (n + 1) : ℕ) : ℝ) - ((N + n : ℕ) : ℝ) = 1 := by push_cast; ring
      rw [hdiff, one_mul] at hmono
      linarith [show -((N + (n + 1) : ℕ) : ℝ) ^ (-u) / u - -((N + n : ℕ) : ℝ) ^ (-u) / u =
        (((N + n : ℕ) : ℝ) ^ (-u) - ((N + (n + 1) : ℕ) : ℝ) ^ (-u)) / u by ring]
    calc ∑ n ∈ Finset.range M, ((N + (n + 1) : ℕ) : ℝ) ^ (-u - 1)
        ≤ ∑ n ∈ Finset.range M, ((((N + n : ℕ) : ℝ) ^ (-u) - ((N + (n + 1) : ℕ) : ℝ) ^ (-u)) / u) :=
          Finset.sum_le_sum fun n _ => hstep n
      _ = (∑ n ∈ Finset.range M, (((N + n : ℕ) : ℝ) ^ (-u) - ((N + (n + 1) : ℕ) : ℝ) ^ (-u))) / u := by
          rw [Finset.sum_div]
      _ = ((N : ℝ) ^ (-u) - ((N + M : ℕ) : ℝ) ^ (-u)) / u := by
          congr 1
          have htel : ∀ K : ℕ, ∑ n ∈ Finset.range K,
              (((N + n : ℕ) : ℝ) ^ (-u) - ((N + (n + 1) : ℕ) : ℝ) ^ (-u)) =
              (N : ℝ) ^ (-u) - ((N + K : ℕ) : ℝ) ^ (-u) := by
            intro K
            induction K with
            | zero => simp
            | succ K ih =>
              rw [Finset.sum_range_succ, ih]
              ring
          exact htel M
      _ ≤ (N : ℝ) ^ (-u) / u := by
          gcongr
          have : (0 : ℝ) ≤ ((N + M : ℕ) : ℝ) ^ (-u) := Real.rpow_nonneg (Nat.cast_nonneg _) _
          linarith
  linarith

set_option maxHeartbeats 2500000 in
lemma abel_summation_nontriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s =
      (∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s)) - charPartialSum χ N * (N : ℂ) ^ (-s) +
      ∑' n : ℕ, charPartialSum χ (N + n) *
        (((N + n : ℕ) : ℂ) ^ (-s) - ((N + n + 1 : ℕ) : ℂ) ^ (-s)) := by
  let rhs : ℂ → ℂ := fun w =>
    (∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-w)) - charPartialSum χ N * (N : ℂ) ^ (-w) +
    ∑' n : ℕ, charPartialSum χ (N + n) *
      (((N + n : ℕ) : ℂ) ^ (-w) - ((N + n + 1 : ℕ) : ℂ) ^ (-w))
  have hrhs_diff : DifferentiableOn ℂ rhs {w : ℂ | 0 < w.re} := by
    intro w hw
    have hw_pos : 0 < w.re := hw
    let σ₀ : ℝ := w.re / 2
    have hσ₀ : 0 < σ₀ := by positivity
    let R : ℝ := ‖w‖ + 1
    let U : Set ℂ := {z : ℂ | σ₀ < z.re ∧ ‖z‖ < R}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_norm continuous_const)
    have hwU : w ∈ U := ⟨by simp [σ₀]; linarith, by simp [R]⟩
    have htsum_diff : DifferentiableOn ℂ
        (fun z => ∑' n : ℕ, charPartialSum χ (N + n) *
          (((N + n : ℕ) : ℂ) ^ (-z) - ((N + n + 1 : ℕ) : ℂ) ^ (-z))) U := by
      have hu : Summable (fun n : ℕ => (q : ℝ) * R * ((N + n : ℕ) : ℝ) ^ (-σ₀ - 1)) := by
        have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(σ₀ + 1))) := by
          have := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < σ₀ + 1)
          refine this.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
        have h2 := ((summable_nat_add_iff N).mpr h1).mul_left ((q : ℝ) * R)
        refine h2.congr fun n => ?_
        have : -σ₀ - 1 = -(σ₀ + 1) := by ring
        rw [this, add_comm N n]
      refine differentiableOn_tsum_of_summable_norm hu (fun n => ?_) hU_open (fun n z hz => ?_)
      · refine DifferentiableOn.const_mul ?_ _
        refine DifferentiableOn.sub ?_ ?_
        · exact fun z _ => (differentiable_neg.differentiableAt.const_cpow (Or.inl (by exact_mod_cast (show N + n ≠ 0 by omega)))).differentiableWithinAt
        · exact fun z _ => (differentiable_neg.differentiableAt.const_cpow (Or.inl (by exact_mod_cast (show N + n + 1 ≠ 0 by omega)))).differentiableWithinAt
      · rw [norm_mul]
        calc ‖charPartialSum χ (N + n)‖ * ‖((N + n : ℕ) : ℂ) ^ (-z) - ((N + n + 1 : ℕ) : ℂ) ^ (-z)‖
            ≤ (q : ℝ) * (‖z‖ * ((N + n : ℕ) : ℝ) ^ (-z.re - 1)) :=
              mul_le_mul (norm_charPartialSum_le χ hχ _)
                (norm_cpow_sub_succ_le (by omega) (lt_trans hσ₀ hz.1))
                (norm_nonneg _) (Nat.cast_nonneg q)
          _ ≤ (q : ℝ) * (R * ((N + n : ℕ) : ℝ) ^ (-σ₀ - 1)) := by
              gcongr
              · exact hz.2.le
              · exact_mod_cast (show 1 ≤ N + n by omega)
              · exact hz.1.le
          _ = (q : ℝ) * R * ((N + n : ℕ) : ℝ) ^ (-σ₀ - 1) := by ring
    have hfin_diff : DifferentiableOn ℂ
        (fun z => (∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-z)) - charPartialSum χ N * (N : ℂ) ^ (-z)) U := by
      refine DifferentiableOn.sub ?_ ?_
      · refine DifferentiableOn.fun_sum fun n hn => ?_
        refine DifferentiableOn.const_mul ?_ _
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        exact fun z _ => (differentiable_neg.differentiableAt.const_cpow (Or.inl (by exact_mod_cast hn0))).differentiableWithinAt
      · refine DifferentiableOn.const_mul ?_ _
        exact fun z _ => (differentiable_neg.differentiableAt.const_cpow (Or.inl (by exact_mod_cast (show N ≠ 0 by omega)))).differentiableWithinAt
    exact ((hfin_diff.add htsum_diff).differentiableAt (hU_open.mem_nhds hwU)).differentiableWithinAt
  have heq_gt_one : ∀ w : ℂ, 1 < w.re → DirichletCharacter.LFunction χ w = rhs w := by
    intro w hw
    rw [DirichletCharacter.LFunction_eq_LSeries χ hw, LSeries]
    have hsummL : Summable (fun n : ℕ => LSeries.term (fun k => χ k) w n) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) ^ (-w.re)) ?_ ?_
      · have := Real.summable_nat_rpow_inv.mpr hw
        exact this.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
      · intro n
        by_cases hn : n = 0
        · subst hn; simp [LSeries.term]; positivity
        · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
            div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
          exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) (norm_char_le_one χ n)
    have hsummT : Summable (fun n : ℕ => charPartialSum χ (N + n) *
        (((N + n : ℕ) : ℂ) ^ (-w) - ((N + n + 1 : ℕ) : ℂ) ^ (-w))) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => (q : ℝ) * ‖w‖ * ((N + n : ℕ) : ℝ) ^ (-w.re - 1)) ?_ ?_
      · have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(w.re + 1))) := by
          have := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < w.re + 1)
          exact this.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
        exact ((summable_nat_add_iff N).mpr h1).mul_left ((q : ℝ) * ‖w‖) |>.congr fun n => by
          have : -w.re - 1 = -(w.re + 1) := by ring
          rw [this, add_comm N n]
      · intro n
        rw [norm_mul, mul_assoc]
        exact mul_le_mul (norm_charPartialSum_le χ hχ _) (norm_cpow_sub_succ_le (by omega) (by linarith))
          (norm_nonneg _) (Nat.cast_nonneg q)
    have htel : ∀ M : ℕ,
        ∑ n ∈ Finset.range M, charPartialSum χ (N + n) *
          (((N + n : ℕ) : ℂ) ^ (-w) - ((N + n + 1 : ℕ) : ℂ) ^ (-w)) =
        charPartialSum χ N * (N : ℂ) ^ (-w) -
        charPartialSum χ (N + M) * ((N + M : ℕ) : ℂ) ^ (-w) +
        ∑ n ∈ Finset.Icc (N + 1) (N + M), χ n * (n : ℂ) ^ (-w) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        have hIcc : Finset.Icc (N + 1) (N + (M + 1)) = insert (N + M + 1) (Finset.Icc (N + 1) (N + M)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : N + M + 1 ∉ Finset.Icc (N + 1) (N + M) := by simp
        rw [hIcc, Finset.sum_insert hnotmem]
        have hS : charPartialSum χ (N + (M + 1)) = charPartialSum χ (N + M) + χ (N + M + 1 : ℕ) := by
          rw [charPartialSum, charPartialSum]
          have hI : Finset.Icc 1 (N + (M + 1)) = insert (N + M + 1) (Finset.Icc 1 (N + M)) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp), add_comm]
        rw [hS]
        have hcast : ((N + (M + 1) : ℕ) : ℂ) = ((N + M + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [hcast]
        ring
    have htend1 : Tendsto (fun M : ℕ =>
        ∑ n ∈ Finset.range M, charPartialSum χ (N + n) *
          (((N + n : ℕ) : ℂ) ^ (-w) - ((N + n + 1 : ℕ) : ℂ) ^ (-w)))
        atTop (𝓝 (∑' n : ℕ, charPartialSum χ (N + n) *
          (((N + n : ℕ) : ℂ) ^ (-w) - ((N + n + 1 : ℕ) : ℂ) ^ (-w)))) :=
      hsummT.hasSum.tendsto_sum_nat
    have htend_rem : Tendsto (fun M : ℕ => charPartialSum χ (N + M) * ((N + M : ℕ) : ℂ) ^ (-w))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun M : ℕ => (q : ℝ) * ((N + M : ℕ) : ℝ) ^ (-w.re)) (fun _ => norm_nonneg _) (fun M => ?_) ?_
      · rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
        simp only [neg_re]
        exact mul_le_mul_of_nonneg_right (norm_charPartialSum_le χ hχ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · have h0 : Tendsto (fun M : ℕ => ((N + M : ℕ) : ℝ) ^ (-w.re)) atTop (𝓝 0) := by
          refine (tendsto_rpow_neg_atTop (by linarith : 0 < w.re)).comp ?_
          simpa [Function.comp_def, add_comm] using
            (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat N)
        simpa using h0.const_mul (q : ℝ)
    have htend_L : Tendsto (fun M : ℕ =>
        (∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-w)) +
        ∑ n ∈ Finset.Icc (N + 1) (N + M), χ n * (n : ℂ) ^ (-w))
        atTop (𝓝 (∑' n : ℕ, LSeries.term (fun k => χ k) w n)) := by
      have hL := (hsummL.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat (N + 1))
      refine hL.congr fun M => ?_
      have hsum_eq : ∑ n ∈ Finset.range (M + (N + 1)), LSeries.term (fun k => χ k) w n =
          ∑ n ∈ Finset.Icc 1 (N + M), χ n * (n : ℂ) ^ (-w) := by
        have hrange : Finset.range (M + (N + 1)) = insert 0 (Finset.Icc 1 (N + M)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrange, Finset.sum_insert (by simp), show LSeries.term (fun k => χ k) w 0 = 0 by simp [LSeries.term],
          zero_add]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        rw [LSeries.term_of_ne_zero hn0, div_eq_mul_inv, ← Complex.cpow_neg]
      simp only [Function.comp_apply]; rw [hsum_eq]
      have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (N + M)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
      have hunion : Finset.Icc 1 (N + M) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (N + M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      rw [hunion, Finset.sum_union hdisj]
    have htend2 : Tendsto (fun M : ℕ =>
        (∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-w)) - charPartialSum χ N * (N : ℂ) ^ (-w) +
        ∑ n ∈ Finset.range M, charPartialSum χ (N + n) *
          (((N + n : ℕ) : ℂ) ^ (-w) - ((N + n + 1 : ℕ) : ℂ) ^ (-w)))
        atTop (𝓝 (rhs w)) :=
      tendsto_const_nhds.add htend1
    have htend3 : Tendsto (fun M : ℕ =>
        (∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-w)) - charPartialSum χ N * (N : ℂ) ^ (-w) +
        ∑ n ∈ Finset.range M, charPartialSum χ (N + n) *
          (((N + n : ℕ) : ℂ) ^ (-w) - ((N + n + 1 : ℕ) : ℂ) ^ (-w)))
        atTop (𝓝 (∑' n : ℕ, LSeries.term (fun k => χ k) w n)) := by
      have := htend_L.sub htend_rem
      rw [sub_zero] at this
      refine this.congr fun M => ?_
      rw [htel M]; ring
    exact tendsto_nhds_unique htend3 htend2
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {w : ℂ | 0 < w.re} := convex_halfSpace_re_gt 0
  have hL_an : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {w : ℂ | 0 < w.re} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hopen
  have hrhs_an : AnalyticOnNhd ℂ rhs {w : ℂ | 0 < w.re} := hrhs_diff.analyticOnNhd hopen
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] rhs := by
    have hmem : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    exact Filter.eventually_of_mem hmem heq_gt_one
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an hconv.isPreconnected (by simp) hev hs

/-- Term in Euler-Maclaurin / Abel summation for `riemannZeta`. -/
noncomputable def zetaTerm (N n : ℕ) (s : ℂ) : ℂ :=
  ((N + n + 1 : ℕ) : ℂ) ^ (-s) -
    (((N + n + 1 : ℕ) : ℂ) ^ (1 - s) - ((N + n : ℕ) : ℂ) ^ (1 - s)) / (1 - s)

set_option maxHeartbeats 2500000 in
lemma norm_zetaTerm_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖zetaTerm N n s‖ ≤ ‖s‖ * ((N + n : ℕ) : ℝ) ^ (-s.re - 1) := by
  have ha_pos : (0 : ℝ) < (N + n : ℕ) := by positivity
  have hle : ((N + n : ℕ) : ℝ) ≤ ((N + n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hderiv : ∀ x ∈ Set.uIcc ((N + n : ℕ) : ℝ) ((N + n + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s) / (1 - s)) ((x : ℂ) ^ (-s)) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have h1 : HasDerivAt (fun z : ℂ => z ^ (1 - s)) ((1 - s) * (x : ℂ) ^ ((1 - s) - 1)) (x : ℂ) :=
      (Complex.hasStrictDerivAt_cpow_const (Or.inl (by simp [hx_pos]))).hasDerivAt
    have h2 := (h1.comp_ofReal (z := x)).div_const (1 - s)
    rw [show (1 : ℂ) - s - 1 = -s by ring, mul_div_cancel_left₀ _ h1s] at h2
    exact h2

  have hint : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (-s)) volume ((N + n : ℕ) : ℝ) ((N + n + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle]
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    exact ((continuousAt_cpow_const (Or.inl (by simp [hx_pos]))).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hEq : zetaTerm N n s =
      ∫ t in ((N + n : ℕ) : ℝ)..((N + n + 1 : ℕ) : ℝ), (((N + n + 1 : ℕ) : ℂ) ^ (-s) - (t : ℂ) ^ (-s)) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint, intervalIntegral.integral_const,
      Complex.real_smul, hftc]
    have hdiff : ((N + n + 1 : ℕ) : ℝ) - ((N + n : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [hdiff, ofReal_one, one_mul, zetaTerm, sub_div, ofReal_natCast, ofReal_natCast]
  rw [hEq]
  have hbound : ∀ x ∈ Set.Ioc ((N + n : ℕ) : ℝ) ((N + n + 1 : ℕ) : ℝ),
      ‖((N + n + 1 : ℕ) : ℂ) ^ (-s) - (x : ℂ) ^ (-s)‖ ≤ ‖s‖ * ((N + n : ℕ) : ℝ) ^ (-s.re - 1) := by
    intro x hx
    have hx_pos : 0 < x := lt_trans ha_pos hx.1
    have hx_le : x ≤ ((N + n + 1 : ℕ) : ℝ) := hx.2
    simpa only [Complex.ofReal_natCast] using
      cpow_step ha_pos hx.1.le hx_le (by push_cast at *; linarith [hx.1]) hs

  have hres := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t : ℝ => ((N + n + 1 : ℕ) : ℂ) ^ (-s) - (t : ℂ) ^ (-s)) (C := ‖s‖ * ((N + n : ℕ) : ℝ) ^ (-s.re - 1))
    (fun x hx => by rw [Set.uIoc_of_le hle] at hx; exact hbound x hx)
  have hsub : |((N + n + 1 : ℕ) : ℝ) - ((N + n : ℕ) : ℝ)| = 1 := by push_cast; norm_num
  rw [hsub, mul_one] at hres
  exact hres

set_option maxHeartbeats 2500000 in
lemma abel_summation_zeta {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) +
      ∑' n : ℕ, zetaTerm N n s := by
  let rhs : ℂ → ℂ := fun w =>
    (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) + (N : ℂ) ^ (1 - w) / (w - 1) +
    ∑' n : ℕ, zetaTerm N n w
  let dom : Set ℂ := {w : ℂ | 0 < w.re ∧ w ≠ 1}
  have hdom_open : IsOpen dom :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hrhs_diff : DifferentiableOn ℂ rhs dom := by
    intro w hw
    let σ₀ : ℝ := w.re / 2
    have hσ₀ : 0 < σ₀ := by have := hw.1; positivity
    let R : ℝ := ‖w‖ + 1
    let U : Set ℂ := {z : ℂ | σ₀ < z.re ∧ ‖z‖ < R ∧ z ≠ 1}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt continuous_norm continuous_const).inter isOpen_ne)

    have hwU : w ∈ U := ⟨by simp [σ₀]; linarith [hw.1], by simp [R], hw.2⟩
    have htsum_diff : DifferentiableOn ℂ (fun z => ∑' n : ℕ, zetaTerm N n z) U := by
      have hu : Summable (fun n : ℕ => R * ((N + n : ℕ) : ℝ) ^ (-σ₀ - 1)) := by
        have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(σ₀ + 1))) := by
          have := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < σ₀ + 1)
          exact this.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
        exact ((summable_nat_add_iff N).mpr h1).mul_left R |>.congr fun n => by
          have : -σ₀ - 1 = -(σ₀ + 1) := by ring
          rw [this, add_comm N n]
      refine differentiableOn_tsum_of_summable_norm hu (fun n => ?_) hU_open (fun n z hz => ?_)
      · intro z hz
        have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz.2.2.symm
        have hd1 : DifferentiableAt ℂ (fun y : ℂ => ((N + n + 1 : ℕ) : ℂ) ^ (-y)) z :=
          differentiable_neg.differentiableAt.const_cpow (Or.inl (by exact_mod_cast (show N + n + 1 ≠ 0 by omega)))
        have hd2 : DifferentiableAt ℂ (fun y : ℂ => ((N + n + 1 : ℕ) : ℂ) ^ (1 - y)) z :=
          ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl (by exact_mod_cast (show N + n + 1 ≠ 0 by omega)))
        have hd3 : DifferentiableAt ℂ (fun y : ℂ => ((N + n : ℕ) : ℂ) ^ (1 - y)) z :=
          ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl (by exact_mod_cast (show N + n ≠ 0 by omega)))
        exact (hd1.sub ((hd2.sub hd3).div (differentiableAt_const 1 |>.sub differentiableAt_id) h1z)).differentiableWithinAt
      · calc ‖zetaTerm N n z‖
            ≤ ‖z‖ * ((N + n : ℕ) : ℝ) ^ (-z.re - 1) := norm_zetaTerm_le hN n (lt_trans hσ₀ hz.1) hz.2.2
          _ ≤ R * ((N + n : ℕ) : ℝ) ^ (-σ₀ - 1) := by
              gcongr
              · exact hz.2.1.le
              · exact_mod_cast (show 1 ≤ N + n by omega)
              · exact hz.1.le
    have hfin_diff : DifferentiableOn ℂ
        (fun z => (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) + (N : ℂ) ^ (1 - z) / (z - 1)) U := by
      refine DifferentiableOn.add ?_ ?_
      · refine DifferentiableOn.fun_sum fun n hn => ?_
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        exact fun z _ => (differentiable_neg.differentiableAt.const_cpow (Or.inl (by exact_mod_cast hn0))).differentiableWithinAt
      · intro z hz
        have h1 : DifferentiableAt ℂ (fun y : ℂ => (N : ℂ) ^ (1 - y)) z :=
          ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl (by exact_mod_cast (show N ≠ 0 by omega)))
        exact (h1.div (differentiableAt_id.sub (differentiableAt_const 1)) (sub_ne_zero.mpr hz.2.2)).differentiableWithinAt
    exact ((hfin_diff.add htsum_diff).differentiableAt (hU_open.mem_nhds hwU)).differentiableWithinAt
  have heq_gt_one : ∀ w : ℂ, 1 < w.re → riemannZeta w = rhs w := by
    intro w hw
    have hw1 : w ≠ 1 := by intro h; subst h; simp at hw
    rw [zeta_eq_tsum_one_div_nat_cpow hw]
    have hsummZ : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ w) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) ^ (-w.re)) ?_ ?_
      · have := Real.summable_nat_rpow_inv.mpr hw
        exact this.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
      · intro n
        by_cases hn : n = 0
        · subst hn
          have hw0 : w ≠ 0 := by intro h; subst h; norm_num at hw
          simp [Complex.zero_cpow hw0]; positivity
        · rw [one_div, norm_inv, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
            ← Real.rpow_neg (Nat.cast_nonneg n)]
    have hsummT : Summable (fun n : ℕ => zetaTerm N n w) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => ‖w‖ * ((N + n : ℕ) : ℝ) ^ (-w.re - 1)) ?_ ?_
      · have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(w.re + 1))) := by
          have := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < w.re + 1)
          exact this.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
        exact ((summable_nat_add_iff N).mpr h1).mul_left ‖w‖ |>.congr fun n => by
          have : -w.re - 1 = -(w.re + 1) := by ring
          rw [this, add_comm N n]
      · intro n
        exact norm_zetaTerm_le hN n (by linarith) hw1
    have htel : ∀ M : ℕ,
        ∑ n ∈ Finset.range M, zetaTerm N n w =
        (∑ n ∈ Finset.Icc (N + 1) (N + M), (n : ℂ) ^ (-w)) -
        ((N + M : ℕ) : ℂ) ^ (1 - w) / (1 - w) +
        (N : ℂ) ^ (1 - w) / (1 - w) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        have hIcc : Finset.Icc (N + 1) (N + (M + 1)) = insert (N + M + 1) (Finset.Icc (N + 1) (N + M)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), zetaTerm]
        have hcast : ((N + (M + 1) : ℕ) : ℂ) = ((N + M + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [hcast]
        ring
    have htend1 : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, zetaTerm N n w)
        atTop (𝓝 (∑' n : ℕ, zetaTerm N n w)) := hsummT.hasSum.tendsto_sum_nat
    have htend_rem : Tendsto (fun M : ℕ => ((N + M : ℕ) : ℂ) ^ (1 - w) / (1 - w)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hre : (1 - w).re = -(w.re - 1) := by simp
      have h0 : Tendsto (fun M : ℕ => ((N + M : ℕ) : ℝ) ^ (-(w.re - 1)) / ‖1 - w‖) atTop (𝓝 0) := by
        simpa [add_comm] using ((tendsto_rpow_neg_atTop (by linarith : 0 < w.re - 1)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N))).div_const ‖1 - w‖
      refine h0.congr fun M => ?_
      rw [norm_div, Complex.norm_natCast_cpow_of_pos (by omega), hre]
    have htend_Z : Tendsto (fun M : ℕ =>
        (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) +
        ∑ n ∈ Finset.Icc (N + 1) (N + M), (n : ℂ) ^ (-w))
        atTop (𝓝 (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ w)) := by
      have hZ := (hsummZ.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat (N + 1))
      refine hZ.congr fun M => ?_
      have hrange : Finset.range (M + (N + 1)) = insert 0 (Finset.Icc 1 (N + M)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have hw0 : w ≠ 0 := by intro h; subst h; norm_num at hw
      simp only [Function.comp_apply]
      rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, Complex.zero_cpow hw0, div_zero, zero_add]
      have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (N + M)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
      have hunion : Finset.Icc 1 (N + M) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (N + M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      rw [hunion, Finset.sum_union hdisj]
      congr 1 <;> refine Finset.sum_congr rfl fun n _ => by rw [one_div, Complex.cpow_neg]
    have htend2 : Tendsto (fun M : ℕ =>
        (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) + (N : ℂ) ^ (1 - w) / (w - 1) +
        ∑ n ∈ Finset.range M, zetaTerm N n w) atTop (𝓝 (rhs w)) :=
      tendsto_const_nhds.add htend1
    have htend3 : Tendsto (fun M : ℕ =>
        (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) + (N : ℂ) ^ (1 - w) / (w - 1) +
        ∑ n ∈ Finset.range M, zetaTerm N n w) atTop (𝓝 (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ w)) := by
      have := htend_Z.sub htend_rem
      rw [sub_zero] at this
      refine this.congr fun M => ?_
      rw [htel M]
      have hsign : (N : ℂ) ^ (1 - w) / (w - 1) + (N : ℂ) ^ (1 - w) / (1 - w) = 0 := by
        have : (1 : ℂ) - w = -(w - 1) := by ring
        rw [this, div_neg, add_neg_cancel]
      linear_combination -hsign
    exact tendsto_nhds_unique htend3 htend2
  -- Show `dom` is preconnected by connecting any point to `2` via segments avoiding `1`.
  have hdom_preconn : IsPreconnected dom := by
    have hconn : IsConnected dom := by
      refine ⟨⟨2, by norm_num [dom]⟩, ?_⟩
      -- Any two points in `dom` can be connected to `2` in `dom`
      have hjoin : ∀ z ∈ dom, JoinedIn dom z 2 := by
        intro z hz
        by_cases him : z.im = 0
        · -- `z` is real, `0 < z.re`, `z.re ≠ 1`; go `z → z + I → 2 + I → 2`
          have hz1 : JoinedIn dom z (z + I) := by
            refine JoinedIn.ofLine (f := fun t : ℝ => z + (t : ℂ) * I) (by fun_prop) (by simp) (by simp) ?_
            rintro _ ⟨t, ht, rfl⟩
            refine ⟨by simp [hz.1], ?_⟩
            intro heq
            have hre : z.re = 1 := by simpa using congrArg Complex.re heq
            have him' : t = 0 := by simpa [him] using congrArg Complex.im heq
            exact hz.2 (Complex.ext hre (by simp [him]))
          have hz2 : JoinedIn dom (z + I) (2 + I) := by
            refine JoinedIn.ofLine (f := fun t : ℝ => ((1 - t : ℝ) : ℂ) * (z + I) + (t : ℂ) * (2 + I))
              (by fun_prop) (by simp) (by simp) ?_
            rintro _ ⟨t, ht, rfl⟩
            refine ⟨?_, ?_⟩
            · simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, zero_mul, sub_zero, re_ofNat, add_zero]
              rcases eq_or_lt_of_le ht.1 with h0 | hp
              · simpa [← h0] using hz.1
              · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hz.1.le) (by positivity)

            · intro heq
              have him' := congrArg Complex.im heq
              simp [him] at him'

          have hz3 : JoinedIn dom (2 + I) 2 := by
            refine JoinedIn.ofLine (f := fun t : ℝ => 2 + ((1 - t : ℝ) : ℂ) * I) (by fun_prop) (by simp) (by simp) ?_
            rintro _ ⟨t, ht, rfl⟩
            refine ⟨by simp, ?_⟩
            intro heq
            have := congrArg Complex.re heq
            norm_num at this
          exact (hz1.trans hz2).trans hz3
        · -- `z.im ≠ 0`; go `z → 2 + z.im * I → 2`
          have hz1 : JoinedIn dom z (2 + (z.im : ℂ) * I) := by
            refine JoinedIn.ofLine (f := fun t : ℝ => ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * (2 + (z.im : ℂ) * I))
              (by fun_prop) (by simp) (by simp) ?_
            rintro _ ⟨t, ht, rfl⟩
            refine ⟨?_, ?_⟩
            · simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
                re_ofNat, zero_mul, add_zero]
              rcases eq_or_lt_of_le ht.1 with h0 | hp
              · simpa [← h0] using hz.1
              · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hz.1.le) (by positivity)
            · intro heq
              have him' := congrArg Complex.im heq
              simp at him'
              have : (1 - t) * z.im + t * z.im = z.im := by ring
              exact him (by linarith)
          have hz2 : JoinedIn dom (2 + (z.im : ℂ) * I) 2 := by
            refine JoinedIn.ofLine (f := fun t : ℝ => 2 + (((1 - t) * z.im : ℝ) : ℂ) * I)
              (by fun_prop) (by simp) (by simp) ?_
            rintro _ ⟨t, ht, rfl⟩
            refine ⟨by simp, ?_⟩
            intro heq
            have := congrArg Complex.re heq
            norm_num at this
          exact hz1.trans hz2
      have hpath : IsPathConnected dom := ⟨2, by norm_num [dom], fun z hz => (hjoin z hz).symm⟩
      exact hpath.isConnected.isPreconnected
    exact hconn.isPreconnected
  have hZ_an : AnalyticOnNhd ℂ riemannZeta dom :=
    DifferentiableOn.analyticOnNhd (fun w hw => (differentiableAt_riemannZeta hw.2).differentiableWithinAt) hdom_open
  have hrhs_an : AnalyticOnNhd ℂ rhs dom := hrhs_diff.analyticOnNhd hdom_open
  have hev : riemannZeta =ᶠ[𝓝 (2 : ℂ)] rhs := by
    have hmem : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    exact Filter.eventually_of_mem hmem heq_gt_one
  exact hZ_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an hdom_preconn (by simp [dom]) hev ⟨hs, hs1⟩

set_option maxHeartbeats 2500000 in
lemma norm_LFunction_sub_partialSum_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖DirichletCharacter.LFunction χ s - ∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s)‖ ≤
      (q : ℝ) * (N : ℝ) ^ (-s.re) +
      (q : ℝ) * ‖s‖ * ((N : ℝ) ^ (-s.re - 1) + (N : ℝ) ^ (-s.re) / s.re) +
      (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ := by
  by_cases h1 : χ = 1
  · have hq1 : q = 1 := by
      have hc : χ.conductor = 1 := by rw [h1, DirichletCharacter.conductor_one]
      rw [← hχ, hc]
    subst hq1
    have hL : DirichletCharacter.LFunction χ s = riemannZeta s := by
      rw [DirichletCharacter.LFunction_modOne_eq]
    have hsum : ∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s) = ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Subsingleton.elim (n : ZMod 1) 1, map_one, one_mul]
    rw [hL, hsum, abel_summation_zeta hN hs hs1]
    have hsub : (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) +
        (∑' n : ℕ, zetaTerm N n s) - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =
        (N : ℂ) ^ (1 - s) / (s - 1) + ∑' n : ℕ, zetaTerm N n s := by ring
    rw [hsub]
    have hsumm : Summable (fun n : ℕ => ‖s‖ * ((N + n : ℕ) : ℝ) ^ (-s.re - 1)) := by
      have h1' : Summable (fun n : ℕ => (n : ℝ) ^ (-(s.re + 1))) := by
        have := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < s.re + 1)
        exact this.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
      exact ((summable_nat_add_iff N).mpr h1').mul_left ‖s‖ |>.congr fun n => by
        have : -s.re - 1 = -(s.re + 1) := by ring
        rw [this, add_comm N n]
    have htsum_le : ‖∑' n : ℕ, zetaTerm N n s‖ ≤ ‖s‖ * ((N : ℝ) ^ (-s.re - 1) + (N : ℝ) ^ (-s.re) / s.re) := by
      calc ‖∑' n : ℕ, zetaTerm N n s‖
          ≤ ∑' n : ℕ, ‖zetaTerm N n s‖ :=
            norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
              (fun n => norm_zetaTerm_le hN n hs hs1) hsumm)
        _ ≤ ∑' n : ℕ, ‖s‖ * ((N + n : ℕ) : ℝ) ^ (-s.re - 1) :=
            Summable.tsum_le_tsum (fun n => norm_zetaTerm_le hN n hs hs1)
              (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
                (fun n => norm_zetaTerm_le hN n hs hs1) hsumm) hsumm
        _ = ‖s‖ * ∑' n : ℕ, ((N + n : ℕ) : ℝ) ^ (-s.re - 1) := tsum_mul_left
        _ ≤ ‖s‖ * ((N : ℝ) ^ (-s.re - 1) + (N : ℝ) ^ (-s.re) / s.re) :=
            mul_le_mul_of_nonneg_left (sum_rpow_neg_sub_one_le hN hs) (norm_nonneg s)
    have hnormN : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ = (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ := by
      rw [norm_div, Complex.norm_natCast_cpow_of_pos (by omega)]; simp
    have h0 : (0 : ℝ) ≤ (1 : ℝ) * (N : ℝ) ^ (-s.re) := by positivity
    calc ‖(N : ℂ) ^ (1 - s) / (s - 1) + ∑' n : ℕ, zetaTerm N n s‖
        ≤ ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ + ‖∑' n : ℕ, zetaTerm N n s‖ := norm_add_le _ _
      _ ≤ (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ + ‖s‖ * ((N : ℝ) ^ (-s.re - 1) + (N : ℝ) ^ (-s.re) / s.re) := by
          rw [hnormN]; linarith
      _ ≤ (1 : ℕ) * (N : ℝ) ^ (-s.re) + (1 : ℕ) * ‖s‖ * ((N : ℝ) ^ (-s.re - 1) + (N : ℝ) ^ (-s.re) / s.re) +
          (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ := by push_cast; linarith
  · rw [abel_summation_nontriv χ h1 hN hs]
    have hsub : (∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s)) - charPartialSum χ N * (N : ℂ) ^ (-s) +
        (∑' n : ℕ, charPartialSum χ (N + n) * (((N + n : ℕ) : ℂ) ^ (-s) - ((N + n + 1 : ℕ) : ℂ) ^ (-s))) -
        ∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s) =
        -(charPartialSum χ N * (N : ℂ) ^ (-s)) +
        ∑' n : ℕ, charPartialSum χ (N + n) * (((N + n : ℕ) : ℂ) ^ (-s) - ((N + n + 1 : ℕ) : ℂ) ^ (-s)) := by ring
    rw [hsub]
    have hsumm : Summable (fun n : ℕ => (q : ℝ) * ‖s‖ * ((N + n : ℕ) : ℝ) ^ (-s.re - 1)) := by
      have h1' : Summable (fun n : ℕ => (n : ℝ) ^ (-(s.re + 1))) := by
        have := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < s.re + 1)
        exact this.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
      exact ((summable_nat_add_iff N).mpr h1').mul_left ((q : ℝ) * ‖s‖) |>.congr fun n => by
        have : -s.re - 1 = -(s.re + 1) := by ring
        rw [this, add_comm N n]
    have hterm_le : ∀ n : ℕ, ‖charPartialSum χ (N + n) * (((N + n : ℕ) : ℂ) ^ (-s) - ((N + n + 1 : ℕ) : ℂ) ^ (-s))‖ ≤
        (q : ℝ) * ‖s‖ * ((N + n : ℕ) : ℝ) ^ (-s.re - 1) := fun n => by
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (norm_charPartialSum_le χ h1 _) (norm_cpow_sub_succ_le (by omega) hs)
        (norm_nonneg _) (Nat.cast_nonneg q)
    have htsum_le : ‖∑' n : ℕ, charPartialSum χ (N + n) *
        (((N + n : ℕ) : ℂ) ^ (-s) - ((N + n + 1 : ℕ) : ℂ) ^ (-s))‖ ≤
        (q : ℝ) * ‖s‖ * ((N : ℝ) ^ (-s.re - 1) + (N : ℝ) ^ (-s.re) / s.re) := by
      calc _ ≤ ∑' n : ℕ, ‖charPartialSum χ (N + n) * (((N + n : ℕ) : ℂ) ^ (-s) - ((N + n + 1 : ℕ) : ℂ) ^ (-s))‖ :=
              norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsumm)
        _ ≤ ∑' n : ℕ, (q : ℝ) * ‖s‖ * ((N + n : ℕ) : ℝ) ^ (-s.re - 1) :=
            Summable.tsum_le_tsum hterm_le (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsumm) hsumm
        _ = (q : ℝ) * ‖s‖ * ∑' n : ℕ, ((N + n : ℕ) : ℝ) ^ (-s.re - 1) := tsum_mul_left
        _ ≤ (q : ℝ) * ‖s‖ * ((N : ℝ) ^ (-s.re - 1) + (N : ℝ) ^ (-s.re) / s.re) :=
            mul_le_mul_of_nonneg_left (sum_rpow_neg_sub_one_le hN hs) (by positivity)
    have hhead : ‖-(charPartialSum χ N * (N : ℂ) ^ (-s))‖ ≤ (q : ℝ) * (N : ℝ) ^ (-s.re) := by
      rw [norm_neg, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
      simp only [neg_re]
      exact mul_le_mul_of_nonneg_right (norm_charPartialSum_le χ h1 N) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have hnonneg : 0 ≤ (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ := by positivity
    calc _ ≤ ‖-(charPartialSum χ N * (N : ℂ) ^ (-s))‖ +
            ‖∑' n : ℕ, charPartialSum χ (N + n) * (((N + n : ℕ) : ℂ) ^ (-s) - ((N + n + 1 : ℕ) : ℂ) ^ (-s))‖ :=
          norm_add_le _ _
      _ ≤ _ := by linarith

/-! ### Section 2: Entire regularization, Jensen local zero count, and functional equation -/

/-- Entire version of `LFunction χ`: equals `LFunction χ` for `χ ≠ 1`, and `(s - 1) * ζ(s)` for `χ = 1`. -/
noncomputable def entireL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else DirichletCharacter.LFunction χ

lemma differentiable_entireL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (entireL χ) := by
  unfold entireL
  split_ifs with h
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · exact DirichletCharacter.differentiable_LFunction h

lemma analyticOnNhd_entireL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : Set ℂ) :
    AnalyticOnNhd ℂ (entireL χ) s :=
  (differentiable_entireL χ).differentiableOn.analyticOnNhd isOpen_univ |>.mono (Set.subset_univ s)

lemma entireL_eq_of_ne_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {s : ℂ} (hs : s ≠ 1) :
    entireL χ s = if χ = 1 then (s - 1) * DirichletCharacter.LFunction χ s else DirichletCharacter.LFunction χ s := by
  unfold entireL
  split_ifs with h
  · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs, h]

  · rfl

lemma norm_entireL_re_two_ge {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {s : ℂ} (hs : s.re = 2) :
    (1 / 4 : ℝ) ≤ ‖entireL χ s‖ := by
  have hs1 : s ≠ 1 := by intro h; subst h; simp at hs
  rw [entireL_eq_of_ne_one χ hχ hs1]
  split_ifs
  · rw [norm_mul]
    have h1 : (1 : ℝ) ≤ ‖s - 1‖ := by
      have : (1 : ℝ) = (s - 1).re := by norm_num [hs]
      rw [this]
      exact Complex.re_le_norm (s - 1)
    have h2 := norm_LFunction_re_two_ge χ hs
    nlinarith
  · exact norm_LFunction_re_two_ge χ hs

set_option maxHeartbeats 2500000 in
lemma norm_entireL_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {s : ℂ} (hs : (1 / 10 : ℝ) ≤ s.re) :
    ‖entireL χ s‖ ≤ (14 * (q : ℝ) + 4) * (‖s‖ + 2) ^ 2 := by
  have hqpos : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hs0 : 0 < s.re := by linarith
  have hinv : s.re⁻¹ ≤ 10 := by
    rw [inv_le_comm₀ hs0 (by norm_num : (0 : ℝ) < 10)]
    linarith
  have h11 : (q : ℝ) * ‖s‖ * (1 + s.re⁻¹) ≤ 11 * (q : ℝ) * ‖s‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hinv (show 0 ≤ (q : ℝ) * ‖s‖ by positivity)]
  by_cases h : χ = 1
  · have hq1 : q = 1 := by
      have hc : χ.conductor = 1 := by rw [h, DirichletCharacter.conductor_one]
      rw [← hχ, hc]
    subst q
    by_cases hs1 : s = 1
    · subst s
      simp only [entireL, if_pos h, DirichletCharacter.LFunctionTrivChar₁, Function.update_self,
        Nat.primeFactors_one, Finset.prod_empty, norm_one, Nat.cast_one]
      norm_num
    rw [entireL_eq_of_ne_one χ hχ hs1, if_pos h, norm_mul]
    have hbd := norm_LFunction_sub_partialSum_le χ hχ (N := 1) le_rfl hs0 hs1
    simp only [Nat.cast_one, Real.one_rpow, mul_one, one_div, Finset.Icc_self,
      Finset.sum_singleton, map_one, Complex.one_cpow, one_mul] at hbd h11
    have ht := norm_le_norm_sub_add (DirichletCharacter.LFunction χ s) 1
    rw [norm_one] at ht
    have hl : ‖DirichletCharacter.LFunction χ s‖ ≤ 2 + 11 * ‖s‖ + ‖s - 1‖⁻¹ := by linarith
    have hm := mul_le_mul_of_nonneg_left hl (norm_nonneg (s - 1))
    rw [mul_add, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs1))] at hm
    have ht' := norm_sub_le s 1
    rw [norm_one] at ht'
    rw [Nat.cast_one]
    nlinarith [norm_nonneg s, mul_le_mul_of_nonneg_right ht' (show 0 ≤ 2 + 11 * ‖s‖ by positivity)]
  · rw [entireL, if_neg h, abel_summation_nontriv χ h (N := 1) le_rfl hs0]
    have hsumm : Summable (fun n : ℕ => (q : ℝ) * ‖s‖ * ((1 + n : ℕ) : ℝ) ^ (-s.re - 1)) := by
      have h1' : Summable (fun n : ℕ => (n : ℝ) ^ (-(s.re + 1))) := by
        have := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < s.re + 1)
        exact this.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
      exact ((summable_nat_add_iff 1).mpr h1').mul_left ((q : ℝ) * ‖s‖) |>.congr fun n => by
        have : -s.re - 1 = -(s.re + 1) := by ring
        rw [this, add_comm 1 n]
    have hterm : ∀ n : ℕ, ‖charPartialSum χ (1 + n) * (((1 + n : ℕ) : ℂ) ^ (-s) - ((1 + n + 1 : ℕ) : ℂ) ^ (-s))‖ ≤
        (q : ℝ) * ‖s‖ * ((1 + n : ℕ) : ℝ) ^ (-s.re - 1) := fun n => by
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (norm_charPartialSum_le χ h _) (norm_cpow_sub_succ_le (by omega) hs0)
        (norm_nonneg _) (Nat.cast_nonneg q)
    have htsum_le : ‖∑' n : ℕ, charPartialSum χ (1 + n) * (((1 + n : ℕ) : ℂ) ^ (-s) - ((1 + n + 1 : ℕ) : ℂ) ^ (-s))‖ ≤
        11 * (q : ℝ) * ‖s‖ := by
      calc _ ≤ (q : ℝ) * ‖s‖ * ∑' n : ℕ, ((1 + n : ℕ) : ℝ) ^ (-s.re - 1) := by
            rw [← tsum_mul_left]
            exact le_trans (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsumm))
              (Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsumm) hsumm)
        _ ≤ (q : ℝ) * ‖s‖ * (1 + s.re⁻¹) := by
            have := sum_rpow_neg_sub_one_le (N := 1) le_rfl hs0
            simp only [Nat.cast_one, Real.one_rpow, one_div] at this
            exact mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ 11 * (q : ℝ) * ‖s‖ := h11
    simp only [charPartialSum, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one,
      Complex.one_cpow, mul_one, sub_self, zero_add] at htsum_le ⊢
    apply htsum_le.trans
    nlinarith [norm_nonneg s, show 0 ≤ (q : ℝ) * ‖s‖ ^ 2 by positivity,
      show 0 ≤ (q : ℝ) * ‖s‖ by positivity]

lemma analyticOrderNatAt_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    analyticOrderNatAt f z = analyticOrderNatAt g z := by
  simp only [analyticOrderNatAt, analyticOrderAt_congr h]

lemma analyticOrderNatAt_entireL_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderNatAt (entireL χ) ρ = analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ := by
  by_cases h1 : χ = 1
  · have hev : entireL χ =ᶠ[𝓝 ρ] fun s => (s - 1) * DirichletCharacter.LFunction χ s := by
      filter_upwards [isOpen_ne.mem_nhds hρ] with s hs
      rw [entireL_eq_of_ne_one χ hχ hs, if_pos h1]
    rw [analyticOrderNatAt_congr hev]
    have ha1 : AnalyticAt ℂ (fun s : ℂ => s - 1) ρ := analyticAt_id.sub analyticAt_const
    have ha2 : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ :=
      DifferentiableOn.analyticAt (s := {s : ℂ | s ≠ 1})
        (fun s hs => (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl hs)).differentiableWithinAt)
        (isOpen_ne.mem_nhds hρ)

    have hne : (ρ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hρ
    have hord1 : analyticOrderAt (fun s : ℂ => s - 1) ρ = 0 := ha1.analyticOrderAt_eq_zero.mpr hne
    erw [analyticOrderNatAt, analyticOrderAt_mul ha1 ha2, hord1, zero_add]
    rfl
  · simp [entireL, h1]

set_option maxHeartbeats 2500000 in
/-- Local zero count in `[1/2, 1) × [t - 1, t + 1]` via Jensen's inequality. -/
lemma local_zero_count_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      let S : Set ℂ := {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ (1 / 2 : ℝ) ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1}
      S.Finite ∧ ∑ᶠ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤ C * Real.log (|t| + 2) := by
  let K : ℝ := 14 * (q : ℝ) + 4
  have hK : 1 ≤ K := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    linarith
  let denom : ℝ := Real.log ((19 / 10 : ℝ) / (37 / 20 : ℝ))
  have hdenom_pos : 0 < denom := by
    apply Real.log_pos; norm_num
  -- Choose `C` large enough so `log (4 * K * (|t| + 6)^2) / denom ≤ C * log (|t| + 2)`
  let C : ℝ := (Real.log (4 * K) + 2 * Real.log 6 + 2) / (denom * Real.log 2) + 1
  have hC_pos : 0 < C := by
    have h1 : 0 < Real.log (4 * K) := Real.log_pos (by linarith)
    have h2 : 0 < Real.log 6 := Real.log_pos (by norm_num)
    have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨C, hC_pos, fun t => ?_⟩
  let c : ℂ := (2 : ℂ) + (t : ℂ) * I
  let r : ℝ := 37 / 20
  let R : ℝ := 19 / 10
  let M : ℝ := K * (|t| + 6) ^ 2
  have hM : 1 ≤ M := by
    have : (1 : ℝ) ≤ |t| + 6 := by linarith [abs_nonneg t]
    exact one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ this)
  have hc_re : c.re = 2 := by simp [c]
  have hfc_ge : (1 / 4 : ℝ) ≤ ‖entireL χ c‖ := norm_entireL_re_two_ge χ hχ hc_re
  have hfc_ne : entireL χ c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hbound : ∀ z ∈ Metric.sphere c |R|, ‖entireL χ z‖ ≤ M := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm, abs_of_pos (by positivity : 0 < R)] at hz
    have hz_re : (1 / 10 : ℝ) ≤ z.re := by
      have h1 : |z.re - 2| ≤ R := by
        calc |z.re - 2| = |(z - c).re| := by simp [c]
          _ ≤ ‖z - c‖ := Complex.abs_re_le_norm (z - c)
          _ = R := hz
      dsimp [R] at h1; linarith [(abs_le.mp h1).1]
    have hz_norm : ‖z‖ ≤ |t| + 4 := by
      have hc_norm : ‖c‖ ≤ 2 + |t| := by
        calc ‖(2 : ℂ) + (t : ℂ) * I‖ ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
          _ = 2 + |t| := by simp
      calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ R + (2 + |t|) := by linarith
        _ ≤ |t| + 4 := by norm_num [R]; linarith
    calc ‖entireL χ z‖ ≤ K * (‖z‖ + 2) ^ 2 := norm_entireL_le χ hχ hz_re
      _ ≤ K * (|t| + 6) ^ 2 := by gcongr K * ?_ ^ 2; linarith
  have hjensen := AnalyticOnNhd.sum_divisor_le (c := c) (r := r) (R := R) (M := M)
    (f := entireL χ) (by norm_num [r]) (by norm_num [r, R]) hM
    (analyticOnNhd_entireL χ _) hfc_ne hbound
  have hS_sub : {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ (1 / 2 : ℝ) ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1} ⊆
      Function.support (MeromorphicOn.divisor (entireL χ) (Metric.closedBall c |r|)) := by
    intro ρ hρ
    have hρ_ne1 : ρ ≠ 1 := by intro h; subst h; simp at hρ
    have hρ_ball : ρ ∈ Metric.closedBall c |r| := by
      rw [Metric.mem_closedBall, dist_eq_norm, abs_of_pos (by positivity : 0 < r)]
      have hsq : ‖ρ - c‖ ^ 2 ≤ r ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre : (ρ - c).re = ρ.re - 2 := by simp [c]
        have him : (ρ - c).im = ρ.im - t := by simp [c]
        rw [hre, him]
        have h1 : (ρ.re - 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith [hρ.2.1, hρ.2.2.1]
        have h2 : (ρ.im - t) ^ 2 ≤ 1 ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (ρ.im - t)]) hρ.2.2.2
        norm_num [r]
        linarith
      exact le_of_sq_le_sq hsq (by positivity)
    have hdiv : MeromorphicOn.divisor (entireL χ) (Metric.closedBall c |r|) ρ =
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℤ) := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (analyticOnNhd_entireL χ _) hρ_ball]
      have hne_top : analyticOrderAt (entireL χ) ρ ≠ ⊤ := by
        intro htop
        have hzero : entireL χ = 0 := by
          have := (analyticOnNhd_entireL χ Set.univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
            isPreconnected_univ (Set.mem_univ ρ) (analyticOrderAt_eq_top.mp htop)
          ext z; exact this (Set.mem_univ z)
        exact hfc_ne (by simp [hzero])
      rw [← ENat.natCast_toNat hne_top]
      rw [← analyticOrderNatAt_entireL_eq χ hχ hρ_ne1]
      simp [analyticOrderNatAt]
    have hord_pos : 0 < analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ := by
      rw [← analyticOrderNatAt_entireL_eq χ hχ hρ_ne1]
      have hent0 : entireL χ ρ = 0 := by
        rw [entireL_eq_of_ne_one χ hχ hρ_ne1, hρ.1]; split_ifs <;> simp
      have hne_top : analyticOrderAt (entireL χ) ρ ≠ ⊤ := by
        intro htop
        have hzero : entireL χ = 0 := by
          have := (analyticOnNhd_entireL χ Set.univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
            isPreconnected_univ (Set.mem_univ ρ) (analyticOrderAt_eq_top.mp htop)
          ext z; exact this (Set.mem_univ z)
        exact hfc_ne (by simp [hzero])
      have hne0 : analyticOrderAt (entireL χ) ρ ≠ 0 := by
        intro h0
        exact ((analyticOnNhd_entireL χ _ ρ hρ_ball).analyticOrderAt_eq_zero.mp h0) hent0
      exact Nat.pos_of_ne_zero (by
        intro h0
        apply hne0
        rw [← ENat.natCast_toNat hne_top, show (analyticOrderAt (entireL χ) ρ).toNat = 0 from h0, Nat.cast_zero])
    rw [Function.mem_support, hdiv]
    exact_mod_cast hord_pos.ne'
  have hfin_supp : (Function.support (MeromorphicOn.divisor (entireL χ) (Metric.closedBall c |r|))).Finite :=
    (MeromorphicOn.divisor (entireL χ) (Metric.closedBall c |r|)).finiteSupport (isCompact_closedBall c |r|)
  have hS_fin : ({ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ (1 / 2 : ℝ) ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1}).Finite :=
    hfin_supp.subset hS_sub
  refine ⟨hS_fin, ?_⟩
  have hsum_le_div : ∑ᶠ ρ ∈ {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ (1 / 2 : ℝ) ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1},
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
      ((∑ᶠ u, MeromorphicOn.divisor (entireL χ) (Metric.closedBall c |r|) u : ℤ) : ℝ) := by
    refine le_trans ?_ (le_of_eq ((Int.castAddHom ℝ).map_finsum hfin_supp).symm)
    simp only [Int.coe_castAddHom]
    rw [finsum_mem_def]
    refine finsum_le_finsum' (hS_fin.subset Set.support_indicator_subset)
      (hfin_supp.subset (fun u hu => by
        simp only [Function.mem_support, ne_eq, Int.cast_eq_zero] at hu ⊢
        exact hu)) fun u => ?_
    by_cases hu : u ∈ {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ (1 / 2 : ℝ) ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1}
    · rw [Set.indicator_of_mem hu]
      have hu_ne1 : u ≠ 1 := by intro h; subst h; simp at hu
      have hu_ball : u ∈ Metric.closedBall c |r| := by
        rw [Metric.mem_closedBall, dist_eq_norm, abs_of_pos (by positivity : 0 < r)]
        have hsq : ‖u - c‖ ^ 2 ≤ r ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          have hre : (u - c).re = u.re - 2 := by simp [c]
          have him : (u - c).im = u.im - t := by simp [c]
          rw [hre, him]
          have h1 : (u.re - 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith [hu.2.1, hu.2.2.1]
          have h2 : (u.im - t) ^ 2 ≤ 1 ^ 2 := by
            rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (u.im - t)]) hu.2.2.2
          norm_num [r]; linarith
        exact le_of_sq_le_sq hsq (by positivity)
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (analyticOnNhd_entireL χ _) hu_ball]
      have hne_top : analyticOrderAt (entireL χ) u ≠ ⊤ := by
        intro htop
        have hzero : entireL χ = 0 := by
          have := (analyticOnNhd_entireL χ Set.univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
            isPreconnected_univ (Set.mem_univ u) (analyticOrderAt_eq_top.mp htop)
          ext z; exact this (Set.mem_univ z)
        exact hfc_ne (by simp [hzero])
      rw [← ENat.natCast_toNat hne_top]
      rw [← analyticOrderNatAt_entireL_eq χ hχ hu_ne1]
      simp [analyticOrderNatAt]
    · rw [Set.indicator_of_notMem hu]
      have hnonneg : 0 ≤ MeromorphicOn.divisor (entireL χ) (Metric.closedBall c |r|) u :=
        MeromorphicOn.AnalyticOnNhd.divisor_nonneg (analyticOnNhd_entireL χ _) u
      simpa only [Int.cast_zero, Nat.cast_zero] using (Int.cast_nonneg (R := ℝ) hnonneg)
  have hlog_le : Real.log (M / ‖entireL χ c‖) / denom ≤ C * Real.log (|t| + 2) := by
    have hM_div : M / ‖entireL χ c‖ ≤ 4 * K * (|t| + 6) ^ 2 := by
      have : M / ‖entireL χ c‖ ≤ M / (1 / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hfc_ge
      dsimp [M] at this ⊢; linarith
    have hlog1 : Real.log (M / ‖entireL χ c‖) ≤ Real.log (4 * K) + 2 * Real.log (|t| + 6) := by
      calc Real.log (M / ‖entireL χ c‖)
          ≤ Real.log (4 * K * (|t| + 6) ^ 2) :=
            Real.log_le_log (div_pos (by positivity) (norm_pos_iff.mpr hfc_ne)) hM_div
        _ = Real.log (4 * K) + Real.log ((|t| + 6) ^ 2) :=
            Real.log_mul (by positivity) (by positivity)
        _ = Real.log (4 * K) + 2 * Real.log (|t| + 6) := by rw [Real.log_pow]; ring
    have hlog6 : Real.log (|t| + 6) ≤ Real.log 6 + Real.log (|t| + 2) := by
      rw [← Real.log_mul (by norm_num) (by linarith [abs_nonneg t])]
      exact Real.log_le_log (by linarith [abs_nonneg t]) (by linarith [abs_nonneg t])
    have hlog2 : Real.log 2 ≤ Real.log (|t| + 2) :=
      Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hnum : Real.log (M / ‖entireL χ c‖) ≤
        ((Real.log (4 * K) + 2 * Real.log 6 + 2) / Real.log 2) * Real.log (|t| + 2) := by
      have h1 : Real.log (4 * K) + 2 * Real.log 6 ≤
          ((Real.log (4 * K) + 2 * Real.log 6) / Real.log 2) * Real.log (|t| + 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
        have hnonneg : 0 ≤ Real.log (4 * K) + 2 * Real.log 6 := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ 4 * K by linarith)
          have := Real.log_nonneg (show (1 : ℝ) ≤ 6 by norm_num)
          linarith
        nlinarith
      have h2 : 2 * Real.log (|t| + 2) ≤ (2 / Real.log 2) * Real.log (|t| + 2) := by
        have : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          linarith
        have hle : (2 : ℝ) ≤ 2 / Real.log 2 := by
          rw [le_div_iff₀ hlog2_pos]; linarith
        nlinarith [lt_of_lt_of_le hlog2_pos hlog2]
      have hadd : (Real.log (4 * K) + 2 * Real.log 6) / Real.log 2 + 2 / Real.log 2 =
          (Real.log (4 * K) + 2 * Real.log 6 + 2) / Real.log 2 := by ring
      rw [← hadd, add_mul]; linarith
    calc Real.log (M / ‖entireL χ c‖) / denom
        ≤ (((Real.log (4 * K) + 2 * Real.log 6 + 2) / Real.log 2) * Real.log (|t| + 2)) / denom :=
          div_le_div_of_nonneg_right hnum hdenom_pos.le
      _ = ((Real.log (4 * K) + 2 * Real.log 6 + 2) / (denom * Real.log 2)) * Real.log (|t| + 2) := by ring
      _ ≤ C * Real.log (|t| + 2) := by
          have : 0 ≤ Real.log (|t| + 2) := le_trans hlog2_pos.le hlog2
          dsimp [C]; linarith
  exact le_trans hsum_le_div (le_trans hjensen hlog_le)

lemma rootNumber_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    DirichletCharacter.rootNumber χ ≠ 0 := by
  intro h0
  have hfe := hχ.completedLFunction_one_sub (-1 : ℂ)
  rw [h0, mul_zero, zero_mul] at hfe
  have h2 : (1 : ℂ) - (-1) = 2 := by norm_num
  rw [h2] at hfe
  have hL : DirichletCharacter.LFunction χ 2 = 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 2 (Or.inl (by norm_num)), hfe, zero_div]
  have hge := norm_LFunction_re_two_ge χ (s := 2) (by simp)
  rw [hL, norm_zero] at hge
  norm_num at hge

set_option maxHeartbeats 2500000 in
lemma analyticOrderNatAt_LFunction_one_sub {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) :
    (DirichletCharacter.LFunction χ ρ = 0 ↔ DirichletCharacter.LFunction χ⁻¹ (1 - ρ) = 0) ∧
    analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ =
      analyticOrderNatAt (DirichletCharacter.LFunction χ⁻¹) (1 - ρ) := by
  have hρ_ne0 : ρ ≠ 0 := by intro h; subst h; simp at hρ0
  have hρ_ne1 : ρ ≠ 1 := by intro h; subst h; simp at hρ1
  have h1ρ0 : 0 < (1 - ρ).re := by simp; linarith
  have h1ρ_ne0 : 1 - ρ ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1ρ_ne1 : 1 - ρ ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hgam_ne : ∀ (ψ : DirichletCharacter ℂ q) (z : ℂ), 0 < z.re →
      DirichletCharacter.gammaFactor ψ z ≠ 0 := by
    intro ψ z hz
    rcases ψ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos hz
    · rw [ho.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hgam_an : ∀ (ψ : DirichletCharacter ℂ q) (z : ℂ), 0 < z.re →
      AnalyticAt ℂ (DirichletCharacter.gammaFactor ψ) z := by
    intro ψ z hz
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have gd : ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ Complex.Gammaℝ w := by
      intro w hw
      have hd := Complex.differentiable_Gammaℝ_inv.differentiableAt (x := w)
      have hi := hd.inv (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hw))
      change DifferentiableAt ℂ (fun s => ((Complex.Gammaℝ s)⁻¹)⁻¹) w at hi
      simpa only [inv_inv] using hi
    rcases ψ.even_or_odd with he | ho
    · have hd : DifferentiableOn ℂ (DirichletCharacter.gammaFactor ψ) {w : ℂ | 0 < w.re} := by
        intro w hw
        have heq : DirichletCharacter.gammaFactor ψ = Complex.Gammaℝ := funext he.gammaFactor_def
        rw [heq]
        exact (gd w hw).differentiableWithinAt
      exact hd.analyticAt (hopen.mem_nhds hz)
    · have hd : DifferentiableOn ℂ (DirichletCharacter.gammaFactor ψ) {w : ℂ | 0 < w.re} := by
        intro w hw
        have heq : DirichletCharacter.gammaFactor ψ = fun y => Complex.Gammaℝ (y + 1) := funext ho.gammaFactor_def
        rw [heq]
        have h1 : DifferentiableAt ℂ Complex.Gammaℝ (w + 1) :=
          gd _ (by simp; linarith [show 0 < w.re from hw])
        exact (h1.comp w (differentiableAt_id.add (differentiableAt_const 1))).differentiableWithinAt
      exact hd.analyticAt (hopen.mem_nhds hz)
  have hcomp_an : ∀ (ψ : DirichletCharacter ℂ q) (z : ℂ), 0 < z.re → z.re < 1 →
      AnalyticAt ℂ (DirichletCharacter.completedLFunction ψ) z := by
    intro ψ z hz0 hz1
    have hopen : IsOpen {w : ℂ | 0 < w.re ∧ w.re < 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
    have hd : DifferentiableOn ℂ (DirichletCharacter.completedLFunction ψ) {w : ℂ | 0 < w.re ∧ w.re < 1} := by
      intro w hw
      have hw0 : w ≠ 0 := by intro h; subst h; simp at hw
      have hw1 : w ≠ 1 := by intro h; subst h; simp at hw
      exact (DirichletCharacter.differentiableAt_completedLFunction ψ w (Or.inl hw0) (Or.inl hw1)).differentiableWithinAt
    exact hd.analyticAt (hopen.mem_nhds ⟨hz0, hz1⟩)
  -- Express `LFunction χ z = factor(z) * LFunction χ⁻¹ (1 - z)` near `ρ`
  let factor : ℂ → ℂ := fun z =>
    (q : ℂ) ^ ((1 - z) - 1 / 2) * DirichletCharacter.rootNumber χ *
      DirichletCharacter.gammaFactor χ⁻¹ (1 - z) / DirichletCharacter.gammaFactor χ z
  have hfactor_ne : factor ρ ≠ 0 := by
    refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ (rootNumber_ne_zero χ hχ)) (hgam_ne χ⁻¹ (1 - ρ) h1ρ0))
      (hgam_ne χ ρ hρ0)
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  have hfactor_an : AnalyticAt ℂ factor ρ := by
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have h1 : AnalyticAt ℂ (fun z : ℂ => (q : ℂ) ^ ((1 - z) - 1 / 2)) ρ := by
      have hd : Differentiable ℂ (fun z : ℂ => (q : ℂ) ^ ((1 - z) - 1 / 2)) := fun z =>
        (((differentiableAt_const 1).sub differentiableAt_id).sub (differentiableAt_const _)).const_cpow (Or.inl hq_ne)
      exact hd.analyticAt ρ
    have h2 : AnalyticAt ℂ (fun z : ℂ => DirichletCharacter.gammaFactor χ⁻¹ (1 - z)) ρ :=
      (hgam_an χ⁻¹ (1 - ρ) h1ρ0).comp (analyticAt_const.sub analyticAt_id)
    exact ((h1.mul analyticAt_const).mul h2).div (hgam_an χ ρ hρ0) (hgam_ne χ ρ hρ0)
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 ρ] fun z => factor z * DirichletCharacter.LFunction χ⁻¹ (1 - z) := by
    have hopen : IsOpen {w : ℂ | 0 < w.re ∧ w.re < 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hρ0, hρ1⟩] with z hz
    have hz0 : z ≠ 0 := by intro h; subst h; simp at hz
    have h1z0 : 1 - z ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith [hz.2]
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inl hz0),
      DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - z) (Or.inl h1z0)]
    have hfe := hχ.completedLFunction_one_sub (1 - z)
    rw [sub_sub_cancel] at hfe
    rw [hfe]
    have hg1 : DirichletCharacter.gammaFactor χ⁻¹ (1 - z) ≠ 0 := hgam_ne χ⁻¹ (1 - z) (by simp; linarith [hz.2])
    have hg2 : DirichletCharacter.gammaFactor χ z ≠ 0 := hgam_ne χ z hz.1
    dsimp only [factor]
    field_simp [hg1, hg2]
  constructor
  · have hval := hev.self_of_nhds
    rw [hval, mul_eq_zero]
    simp [hfactor_ne]
  · rw [analyticOrderNatAt_congr hev]
    have hL_an : AnalyticAt ℂ (DirichletCharacter.LFunction χ⁻¹) (1 - ρ) := by
      have hopen : IsOpen {w : ℂ | w ≠ 1} := isOpen_ne
      exact DifferentiableOn.analyticAt (s := {w : ℂ | w ≠ 1}) (fun w hw => (DirichletCharacter.differentiableAt_LFunction χ⁻¹ w (Or.inl hw)).differentiableWithinAt)
        (hopen.mem_nhds h1ρ_ne1)
    have hL_comp_an : AnalyticAt ℂ (fun z => DirichletCharacter.LFunction χ⁻¹ (1 - z)) ρ :=
      hL_an.comp (analyticAt_const.sub analyticAt_id)
    have hord_f : analyticOrderAt factor ρ = 0 := hfactor_an.analyticOrderAt_eq_zero.mpr hfactor_ne
    erw [analyticOrderNatAt, analyticOrderAt_mul hfactor_an hL_comp_an, hord_f, zero_add]
    -- Show `analyticOrderAt (fun z => g (1 - z)) ρ = analyticOrderAt g (1 - ρ)`
    have hcomp_ord : analyticOrderAt (fun z => DirichletCharacter.LFunction χ⁻¹ (1 - z)) ρ =
        analyticOrderAt (DirichletCharacter.LFunction χ⁻¹) (1 - ρ) := by
      exact analyticOrderAt_comp_of_deriv_ne_zero (f := DirichletCharacter.LFunction χ⁻¹)
        (g := fun z : ℂ => 1 - z) (analyticAt_const.sub analyticAt_id)
        (by simp)

    rw [hcomp_ord]
    rfl

set_option maxHeartbeats 2500000 in
/-- Local zero count in the full critical strip `(0, 1) × [t - 1, t + 1]`. -/
lemma local_zero_count_strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      let S : Set ℂ := {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1}
      S.Finite ∧ ∑ᶠ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤ C * Real.log (|t| + 2) := by
  obtain ⟨C₁, hC₁, hright⟩ := local_zero_count_right χ hχ
  have hχinv : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]; exact hχ
  obtain ⟨C₂, hC₂, hleft⟩ := local_zero_count_right χ⁻¹ hχinv
  refine ⟨C₁ + C₂, by positivity, fun t => ?_⟩
  let S : Set ℂ := {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1}
  let S₁ : Set ℂ := {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ (1 / 2 : ℝ) ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1}
  let S₂ : Set ℂ := {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 / 2 ∧ |ρ.im - t| ≤ 1}
  let S₂' : Set ℂ := {ρ | DirichletCharacter.LFunction χ⁻¹ ρ = 0 ∧ (1 / 2 : ℝ) ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im - (-t)| ≤ 1}
  have h1 := hright t
  have h2 := hleft (-t)
  have hS_eq : S = S₁ ∪ S₂ := by
    ext ρ; simp only [S, S₁, S₂, Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨hL, h0, h1', him⟩
      by_cases hhalf : (1 / 2 : ℝ) ≤ ρ.re
      · exact Or.inl ⟨hL, hhalf, h1', him⟩
      · exact Or.inr ⟨hL, h0, not_le.mp hhalf, him⟩
    · rintro (⟨hL, hhalf, h1', him⟩ | ⟨hL, h0, hhalf, him⟩)
      · exact ⟨hL, by linarith, h1', him⟩
      · exact ⟨hL, h0, by linarith, him⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]; intro ρ hρ1 hρ2; linarith [hρ1.2.1, hρ2.2.2.1]
  have hmap : ∀ ρ ∈ S₂, 1 - ρ ∈ S₂' := by
    intro ρ hρ
    have hfe := (analyticOrderNatAt_LFunction_one_sub χ hχ hρ.2.1 (by linarith [hρ.2.2.1])).1
    refine ⟨hfe.mp hρ.1, by simp; linarith [hρ.2.2.1], by simp; linarith [hρ.2.1], ?_⟩
    have : (1 - ρ).im - (-t) = -(ρ.im - t) := by simp; ring
    rw [this, abs_neg]
    exact hρ.2.2.2
  have hS₂_fin : S₂.Finite := by
    refine h2.1.subset (Set.image_subset_iff.mpr hmap) |> fun h => ?_
    exact h.of_finite_image (fun a _ b _ hab => by linear_combination -hab)
  have hS_fin : S.Finite := by rw [hS_eq]; exact h1.1.union hS₂_fin
  refine ⟨hS_fin, ?_⟩
  change (∑ᶠ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤ _
  rw [hS_eq, finsum_mem_union hdisj h1.1 hS₂_fin]
  have hS₂_le : ∑ᶠ ρ ∈ S₂, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
      ∑ᶠ w ∈ S₂', (analyticOrderNatAt (DirichletCharacter.LFunction χ⁻¹) w : ℝ) := by
    have hsum_eq : ∑ᶠ ρ ∈ S₂, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) =
        ∑ᶠ w ∈ (fun ρ : ℂ => 1 - ρ) '' S₂, (analyticOrderNatAt (DirichletCharacter.LFunction χ⁻¹) w : ℝ) := by
      rw [finsum_mem_image (g := fun ρ : ℂ => 1 - ρ) (fun a _ b _ hab => by linear_combination -hab)]
      refine finsum_mem_congr rfl fun ρ hρ => ?_
      rw [(analyticOrderNatAt_LFunction_one_sub χ hχ hρ.2.1 (by linarith [hρ.2.2.1])).2]
    rw [hsum_eq]
    refine finsum_mem_le_of_subset (Set.image_subset_iff.mpr hmap) h2.1 (fun _ _ => Nat.cast_nonneg _)
  have habs_neg : |-t| = |t| := abs_neg t
  have hb := h2.2; rw [habs_neg] at hb; linarith [h1.2]

/-! ### Section 3: Divisor bound and Gaussian mean value for Dirichlet polynomials -/

set_option maxHeartbeats 2500000 in
lemma divisor_card_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ((Nat.divisors k).card : ℝ) ≤ C * (k : ℝ) ^ (1 / 16 : ℝ) := by
  refine ⟨(32 : ℝ) ^ 65536, by positivity, fun k hk => ?_⟩
  have hk0 : k ≠ 0 := by omega
  have hcard : ((Nat.divisors k).card : ℝ) =
      ∏ p ∈ k.primeFactors, ((k.factorization p + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.card_divisors hk0
  have hkrpow : (k : ℝ) ^ (1 / 16 : ℝ) =
      ∏ p ∈ k.primeFactors, ((p : ℝ) ^ (k.factorization p)) ^ (1 / 16 : ℝ) := by
    have hfac : (k : ℝ) = ∏ p ∈ k.primeFactors, (p : ℝ) ^ (k.factorization p) := by
      exact_mod_cast (Nat.factorization_prod_pow_eq_self hk0).symm
    rw [hfac, Real.finset_prod_rpow _ _ (fun p _ => by positivity)]
  rw [hcard, hkrpow]
  have hfactor : ∀ p ∈ k.primeFactors,
      ((k.factorization p + 1 : ℕ) : ℝ) ≤
        (if p < 65536 then (32 : ℝ) else 1) * ((p : ℝ) ^ (k.factorization p)) ^ (1 / 16 : ℝ) := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
    set e := k.factorization p
    have hrpow_eq : ((p : ℝ) ^ e) ^ (1 / 16 : ℝ) = ((p : ℝ) ^ (1 / 16 : ℝ)) ^ e := by
      rw [← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast ((p : ℝ) ^ (1 / 16 : ℝ)) e, ← Real.rpow_mul (by positivity), mul_comm]
    rw [hrpow_eq]
    split_ifs with hlt
    · -- `p < 65536`: `(e + 1) ≤ 32 * 2^(e/16) ≤ 32 * p^(e/16)`
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have h2rpow : (1 : ℝ) + (e : ℝ) / 32 ≤ ((2 : ℝ) ^ (1 / 16 : ℝ)) ^ e := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
        have hexp := Real.add_one_le_exp (Real.log 2 * ((1 / 16 : ℝ) * (e : ℝ)))
        nlinarith [Nat.cast_nonneg (α := ℝ) e]
      have hp_le : ((2 : ℝ) ^ (1 / 16 : ℝ)) ^ e ≤ ((p : ℝ) ^ (1 / 16 : ℝ)) ^ e := by
        gcongr
      push_cast
      nlinarith
    · -- `p ≥ 65536 = 2^16`: `p^(1/16) ≥ 2`, so `e + 1 ≤ 2^e ≤ (p^(1/16))^e`
      have hp65 : (2 : ℝ) ^ (16 : ℝ) ≤ (p : ℝ) := by
        have : 65536 ≤ p := not_lt.mp hlt
        have hcast : (65536 : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
        have hpow : (2 : ℝ) ^ (16 : ℝ) = 65536 := by
          rw [show (16 : ℝ) = (16 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
        linarith
      have hge2 : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 16 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) hp65 (by norm_num : (0 : ℝ) ≤ 1 / 16)
        rw [← Real.rpow_mul (by norm_num)] at this
        norm_num at this
        exact this
      have he2 : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := e))
      have h2p : (2 : ℝ) ^ e ≤ ((p : ℝ) ^ (1 / 16 : ℝ)) ^ e := by gcongr
      linarith
  calc ∏ p ∈ k.primeFactors, ((k.factorization p + 1 : ℕ) : ℝ)
      ≤ ∏ p ∈ k.primeFactors, ((if p < 65536 then (32 : ℝ) else 1) * ((p : ℝ) ^ (k.factorization p)) ^ (1 / 16 : ℝ)) :=
        Finset.prod_le_prod (fun _ _ => by positivity) hfactor
    _ = (∏ p ∈ k.primeFactors, (if p < 65536 then (32 : ℝ) else 1)) *
        (∏ p ∈ k.primeFactors, ((p : ℝ) ^ (k.factorization p)) ^ (1 / 16 : ℝ)) := Finset.prod_mul_distrib
    _ ≤ (32 : ℝ) ^ 65536 * (∏ p ∈ k.primeFactors, ((p : ℝ) ^ (k.factorization p)) ^ (1 / 16 : ℝ)) := by
        gcongr
        have hsub : k.primeFactors.filter (· < 65536) ⊆ Finset.range 65536 := by
          intro p hp; exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
        have hprod_eq : ∏ p ∈ k.primeFactors, (if p < 65536 then (32 : ℝ) else 1) =
            (32 : ℝ) ^ (k.primeFactors.filter (· < 65536)).card := by
          rw [← Finset.prod_filter, Finset.prod_const]
        rw [hprod_eq]
        have hcard_le : (k.primeFactors.filter (· < 65536)).card ≤ 65536 := by
          simpa using Finset.card_le_card hsub
        exact pow_le_pow_right₀ (by norm_num) hcard_le

set_option maxHeartbeats 2500000 in
lemma gaussian_log_integral (T t₀ : ℝ) (hT : 0 < T) (ξ : ℝ) :
    ∫ v : ℝ, ((Real.exp (-((v - t₀) / T) ^ 2) : ℝ) : ℂ) * Complex.exp ((v * ξ : ℝ) * I) =
      (Real.sqrt Real.pi * T : ℝ) * Complex.exp ((t₀ * ξ : ℝ) * I) *
        Real.exp (-(T ^ 2 * ξ ^ 2 / 4)) := by
  -- Change variables `v = t₀ + T * x`
  have hch : ∫ v : ℝ, ((Real.exp (-((v - t₀) / T) ^ 2) : ℝ) : ℂ) * Complex.exp ((v * ξ : ℝ) * I) =
      (T : ℂ) * ∫ x : ℝ, ((Real.exp (-x ^ 2) : ℝ) : ℂ) * Complex.exp (((t₀ + T * x) * ξ : ℝ) * I) := by
    have h1 := Measure.integral_comp_mul_left (g := fun v : ℝ =>
      ((Real.exp (-((v - t₀) / T) ^ 2) : ℝ) : ℂ) * Complex.exp ((v * ξ : ℝ) * I)) (a := T)
    -- Use `v ↦ t₀ + T * x` via `integral_add_left_eq_self` and `integral_comp_mul_left`
    have hshift : ∫ v : ℝ, ((Real.exp (-((v - t₀) / T) ^ 2) : ℝ) : ℂ) * Complex.exp ((v * ξ : ℝ) * I) =
        ∫ u : ℝ, ((Real.exp (-(u / T) ^ 2) : ℝ) : ℂ) * Complex.exp (((t₀ + u) * ξ : ℝ) * I) := by
      simpa only [add_sub_cancel_left] using (MeasureTheory.integral_add_left_eq_self (μ := volume)
        (fun v : ℝ => ((Real.exp (-((v - t₀) / T) ^ 2) : ℝ) : ℂ) * Complex.exp ((v * ξ : ℝ) * I)) t₀).symm
    rw [hshift]
    have hscale := Measure.integral_comp_mul_left (g := fun u : ℝ =>
      ((Real.exp (-(u / T) ^ 2) : ℝ) : ℂ) * Complex.exp (((t₀ + u) * ξ : ℝ) * I)) T
    simp only [abs_inv, abs_of_pos hT, Complex.ofReal_inv, mul_div_cancel_left₀ _ hT.ne', Complex.real_smul] at hscale
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr hT.ne'), one_mul]
  rw [hch]
  have hpull : ∫ x : ℝ, ((Real.exp (-x ^ 2) : ℝ) : ℂ) * Complex.exp (((t₀ + T * x) * ξ : ℝ) * I) =
      Complex.exp ((t₀ * ξ : ℝ) * I) * Complex.exp (-(T ^ 2 * ξ ^ 2 / 4 : ℝ)) *
      ∫ x : ℝ, Complex.exp (-(1 : ℂ) * ((x : ℂ) + (-(T * ξ / 2) : ℝ) * I) ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext x
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hpull, GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I (by simp) (-(T * ξ / 2))]
  have hsqrt : ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℝ) := by
    rw [div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  rw [hsqrt, Complex.ofReal_exp, Complex.ofReal_mul]
  push_cast
  ring

set_option maxHeartbeats 2500000 in
lemma sum_gaussian_log_le {k B : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 16 ≤ T) :
    ∑ j ∈ Finset.Icc 1 B, Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4)) ≤
      60 * (1 + (k : ℝ) / T) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  -- Split `j ∈ Icc 1 B` into `j ≤ 2 * k` and `j > 2 * k`
  let S₁ := (Finset.Icc 1 B).filter (· ≤ 2 * k)
  let S₂ := (Finset.Icc 1 B).filter (fun j => ¬ (j ≤ 2 * k))
  have hsplit : ∑ j ∈ Finset.Icc 1 B, Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4)) =
      (∑ j ∈ S₁, Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4))) +
      (∑ j ∈ S₂, Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4))) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  -- Bound S₂ (`j > 2 * k`): `log(j/k) ≥ log 2`, so `T^2 (log(j/k))^2 / 4 ≥ 2 log(j/k) + log T`
  have hS₂ : ∑ j ∈ S₂, Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4)) ≤ (k : ℝ) / T := by
    have hterm : ∀ j ∈ S₂,
        Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4)) ≤
          (1 / T) * ((k : ℝ) ^ 2 / ((j : ℝ) * ((j : ℝ) - 1))) := by
      intro j hj
      have hj_gt : 2 * k < j := not_le.mp (Finset.mem_filter.mp hj).2
      have hj_pos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
      have hlog_eq : (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 = (Real.log ((j : ℝ) / (k : ℝ))) ^ 2 := by
        rw [Real.log_div hk_pos.ne' hj_pos.ne', Real.log_div hj_pos.ne' hk_pos.ne']; ring
      have hlog_ge : (1 / 2 : ℝ) ≤ Real.log ((j : ℝ) / (k : ℝ)) := by
        have h1 : (2 : ℝ) ≤ (j : ℝ) / (k : ℝ) := by
          rw [le_div_iff₀ hk_pos]; exact_mod_cast hj_gt.le
        have h2 := Real.log_two_gt_d9
        linarith [Real.log_le_log (by norm_num) h1]
      have hexp_ge : 2 * Real.log ((j : ℝ) / (k : ℝ)) + Real.log T ≤
          T ^ 2 * (Real.log ((j : ℝ) / (k : ℝ))) ^ 2 / 4 := by
        have hlogT : Real.log T ≤ T / 2 := by
          have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
          have hlogT2 : Real.log (T / 2) ≤ T / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
          have hmul : Real.log T = Real.log 2 + Real.log (T / 2) := by
            rw [← Real.log_mul (by norm_num) (by linarith)]; congr 1; ring
          linarith
        have h1 : T ^ 2 * (Real.log ((j : ℝ) / (k : ℝ))) ^ 2 / 4 =
            (T ^ 2 / 8) * (Real.log ((j : ℝ) / (k : ℝ))) ^ 2 +
            (T ^ 2 / 8) * (Real.log ((j : ℝ) / (k : ℝ))) ^ 2 := by ring
        rw [h1]
        have ha : Real.log T ≤ (T ^ 2 / 8) * (Real.log ((j : ℝ) / (k : ℝ))) ^ 2 := by
          have hsq : (1 / 4 : ℝ) ≤ (Real.log ((j : ℝ) / (k : ℝ))) ^ 2 := by nlinarith
          have hT2 : T / 2 ≤ (T ^ 2 / 8) * (1 / 4) := by nlinarith
          nlinarith
        have hb : 2 * Real.log ((j : ℝ) / (k : ℝ)) ≤ (T ^ 2 / 8) * (Real.log ((j : ℝ) / (k : ℝ))) ^ 2 := by
          have : (2 : ℝ) ≤ (T ^ 2 / 8) * Real.log ((j : ℝ) / (k : ℝ)) := by nlinarith
          nlinarith
        linarith
      rw [hlog_eq]
      calc Real.exp (-(T ^ 2 * (Real.log ((j : ℝ) / (k : ℝ))) ^ 2 / 4))
          ≤ Real.exp (-(2 * Real.log ((j : ℝ) / (k : ℝ)) + Real.log T)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (1 / T) * ((k : ℝ) / (j : ℝ)) ^ 2 := by
            rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by linarith),
              show 2 * Real.log ((j : ℝ) / (k : ℝ)) = Real.log (((j : ℝ) / (k : ℝ)) ^ 2) by
                rw [Real.log_pow]; ring,
              Real.exp_log (by positivity), ← inv_pow, inv_div, one_div, mul_comm]
        _ ≤ (1 / T) * ((k : ℝ) ^ 2 / ((j : ℝ) * ((j : ℝ) - 1))) := by
            rw [div_pow]
            gcongr
            · exact mul_pos hj_pos (by linarith)
            · nlinarith
    calc ∑ j ∈ S₂, Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4))
        ≤ ∑ j ∈ S₂, (1 / T) * ((k : ℝ) ^ 2 / ((j : ℝ) * ((j : ℝ) - 1))) := Finset.sum_le_sum hterm
      _ ≤ ∑ j ∈ Finset.Icc (2 * k + 1) (max B (2 * k + 1)),
            (1 / T) * ((k : ℝ) ^ 2 / ((j : ℝ) * ((j : ℝ) - 1))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j hj _ => ?_)
          · intro j hj
            simp only [S₂, Finset.mem_filter, Finset.mem_Icc] at hj
            simp only [Finset.mem_Icc]; omega
          · have hj1 : (1 : ℝ) < j := by
              have := (Finset.mem_Icc.mp hj).1; exact_mod_cast (show 1 < j by omega)
            have : (0 : ℝ) < (j : ℝ) * ((j : ℝ) - 1) := by nlinarith
            positivity
      _ = (1 / T) * (k : ℝ) ^ 2 * ∑ j ∈ Finset.Icc (2 * k + 1) (max B (2 * k + 1)),
            (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj1 : (1 : ℝ) < j := by
            have := (Finset.mem_Icc.mp hj).1; exact_mod_cast (show 1 < j by omega)
          have hsub : (1 : ℝ) / ((j : ℝ) - 1) - 1 / (j : ℝ) = 1 / ((j : ℝ) * ((j : ℝ) - 1)) := by
            field_simp [show (j : ℝ) - 1 ≠ 0 by linarith, show (j : ℝ) ≠ 0 by linarith]
            ring
          rw [hsub]; ring
      _ ≤ (1 / T) * (k : ℝ) ^ 2 * (1 / (2 * (k : ℝ))) := by
          gcongr
          set M := max B (2 * k + 1)
          have htel : ∀ m : ℕ, ∑ j ∈ Finset.Icc (2 * k + 1) (2 * k + m),
              (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) ≤ 1 / (2 * (k : ℝ)) := by
            intro m
            induction m with
            | zero =>
              have : Finset.Icc (2 * k + 1) (2 * k + 0) = ∅ := by simp
              rw [this, Finset.sum_empty]; positivity
            | succ m ih =>
              have hIcc : Finset.Icc (2 * k + 1) (2 * k + (m + 1)) =
                  insert (2 * k + m + 1) (Finset.Icc (2 * k + 1) (2 * k + m)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              -- Actually prove exact telescoping formula!
              have hexact : ∀ r : ℕ, ∑ j ∈ Finset.Icc (2 * k + 1) (2 * k + r),
                  (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) =
                  1 / (2 * (k : ℝ)) - 1 / ((2 * k + r : ℕ) : ℝ) := by
                intro r
                induction r with
                | zero =>
                  have : Finset.Icc (2 * k + 1) (2 * k + 0) = ∅ := by simp
                  rw [this, Finset.sum_empty]; push_cast; ring
                | succ r ihr =>
                  have hI : Finset.Icc (2 * k + 1) (2 * k + (r + 1)) =
                      insert (2 * k + r + 1) (Finset.Icc (2 * k + 1) (2 * k + r)) := by
                    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  rw [hI, Finset.sum_insert (by simp), ihr]
                  have hc : ((2 * k + r + 1 : ℕ) : ℝ) - 1 = ((2 * k + r : ℕ) : ℝ) := by push_cast; ring
                  have hc2 : ((2 * k + (r + 1) : ℕ) : ℝ) = ((2 * k + r + 1 : ℕ) : ℝ) := by push_cast; ring
                  rw [hc, hc2]; ring
              rw [hexact (m + 1)]
              have : (0 : ℝ) ≤ 1 / ((2 * k + (m + 1) : ℕ) : ℝ) := by positivity
              linarith
          have hM : M = 2 * k + (M - 2 * k) := by omega
          rw [hM]
          exact htel (M - 2 * k)
      _ ≤ (k : ℝ) / T := by
          have h1 : (1 / T) * (k : ℝ) ^ 2 * (1 / (2 * (k : ℝ))) = (1 / 2) * ((k : ℝ) / T) := by
            field_simp [hk_pos.ne', show T ≠ 0 by linarith]
          rw [h1]
          have : (0 : ℝ) ≤ (k : ℝ) / T := by positivity
          linarith
  -- Bound S₁ (`1 ≤ j ≤ 2 * k`): use `|log(k/j)| ≥ |k - j| / (2 * k)` and `exp(-x) ≤ 1 / (1 + x)`
  have hS₁ : ∑ j ∈ S₁, Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4)) ≤
      59 * (1 + (k : ℝ) / T) := by
    have hlog_lb : ∀ j ∈ S₁, |(k : ℝ) - (j : ℝ)| / (2 * (k : ℝ)) ≤ |Real.log ((k : ℝ) / (j : ℝ))| := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
      have hj2 : j ≤ 2 * k := (Finset.mem_filter.mp hj).2
      have hj_pos : (0 : ℝ) < j := by positivity
      by_cases hkj : j ≤ k
      · have hratio : (1 : ℝ) ≤ (k : ℝ) / (j : ℝ) := by
          rw [one_le_div hj_pos]; exact_mod_cast hkj
        have h1 : 1 - (j : ℝ) / (k : ℝ) ≤ Real.log ((k : ℝ) / (j : ℝ)) := by
          have := Real.log_le_sub_one_of_pos (div_pos hj_pos hk_pos)
          rw [Real.log_div hj_pos.ne' hk_pos.ne', Real.log_div hk_pos.ne' hj_pos.ne'] at *
          linarith
        rw [abs_of_nonneg (by linarith [show (j : ℝ) ≤ k by exact_mod_cast hkj]),
          abs_of_nonneg (Real.log_nonneg hratio)]
        have h2 : ((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ)) ≤ 1 - (j : ℝ) / (k : ℝ) := by
          have : 1 - (j : ℝ) / (k : ℝ) = ((k : ℝ) - (j : ℝ)) / (k : ℝ) := by field_simp [hk_pos.ne']
          rw [this]
          have hsub_nn : 0 ≤ (k : ℝ) - (j : ℝ) := by linarith [show (j : ℝ) ≤ k by exact_mod_cast hkj]
          exact div_le_div_of_nonneg_left hsub_nn hk_pos (by linarith)
        linarith
      · have hjk : (k : ℝ) < (j : ℝ) := by exact_mod_cast not_le.mp hkj
        have hratio : (1 : ℝ) ≤ (j : ℝ) / (k : ℝ) := by rw [one_le_div hk_pos]; linarith
        have h1 : 1 - (k : ℝ) / (j : ℝ) ≤ Real.log ((j : ℝ) / (k : ℝ)) := by
          have := Real.log_le_sub_one_of_pos (div_pos hk_pos hj_pos)
          rw [Real.log_div hk_pos.ne' hj_pos.ne', Real.log_div hj_pos.ne' hk_pos.ne'] at *
          linarith
        have hneg : |Real.log ((k : ℝ) / (j : ℝ))| = Real.log ((j : ℝ) / (k : ℝ)) := by
          rw [Real.log_div hk_pos.ne' hj_pos.ne', ← neg_sub, abs_neg,
            ← Real.log_div hj_pos.ne' hk_pos.ne', abs_of_nonneg (Real.log_nonneg hratio)]
        rw [hneg, abs_of_neg (by linarith), neg_sub]
        have h2 : ((j : ℝ) - (k : ℝ)) / (2 * (k : ℝ)) ≤ 1 - (k : ℝ) / (j : ℝ) := by
          have : 1 - (k : ℝ) / (j : ℝ) = ((j : ℝ) - (k : ℝ)) / (j : ℝ) := by field_simp [hj_pos.ne']
          rw [this]
          exact div_le_div_of_nonneg_left (by linarith) hj_pos (by exact_mod_cast hj2)
        linarith
    -- Group `j ∈ S₁` by `m = ⌊|j - k| / h⌋` where `h = 2 * k / T`
    let h : ℝ := 2 * (k : ℝ) / T
    have hh_pos : 0 < h := by positivity
    -- Bound each term by `1 / (1 + (|k - j| / (2 * h))^2)`? Even simpler:
    -- `exp(-x^2) ≤ 1 / (1 + x^2)` for all `x`!
    -- Then `∑_{|d| ≤ k} 1 / (1 + (d / (2h))^2) ≤ 1 + 2 * ∑_{d=1}^k 1 / (1 + (d / (2h))^2)`!
    -- And `∑_{d=1}^k 1 / (1 + (d / (2h))^2) ≤ 2h + 2h * (π/2)` (just compare with integral or step `⌈2h⌉`)!
    have hexp_inv : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ 1 / (1 + x) := by
      intro x hx
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
    have hterm_le : ∀ j ∈ S₁,
        Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4)) ≤
          1 / (1 + (((k : ℝ) - (j : ℝ)) / (2 * h)) ^ 2) := by
      intro j hj
      have hsq : (((k : ℝ) - (j : ℝ)) / (2 * h)) ^ 2 ≤
          T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4 := by
        have h1 := hlog_lb j hj
        have h2 : (|(k : ℝ) - (j : ℝ)| / (2 * (k : ℝ))) ^ 2 ≤ (|Real.log ((k : ℝ) / (j : ℝ))|) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg (Real.log ((k : ℝ) / (j : ℝ))), div_nonneg (abs_nonneg ((k : ℝ) - (j : ℝ))) (by positivity : (0 : ℝ) ≤ 2 * k)]) h1
        rw [sq_abs, div_pow, sq_abs] at h2
        have h3 : (((k : ℝ) - (j : ℝ)) / (2 * h)) ^ 2 =
            T ^ 2 * (((k : ℝ) - (j : ℝ)) ^ 2 / (2 * (k : ℝ)) ^ 2) / 4 := by
          dsimp only [h]; field_simp [hk_pos.ne', show T ≠ 0 by linarith]; ring
        rw [h3]
        nlinarith [sq_nonneg T]
      exact le_trans (Real.exp_le_exp.mpr (by linarith)) (hexp_inv _ (sq_nonneg _))
    -- Now bound `∑ j ∈ Icc 1 (2*k), 1 / (1 + ((k - j) / (2h))^2)`
    have hsum_Icc : ∑ j ∈ S₁, Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4)) ≤
        ∑ j ∈ Finset.Icc 1 (2 * k), 1 / (1 + (((k : ℝ) - (j : ℝ)) / (2 * h)) ^ 2) := by
      calc _ ≤ ∑ j ∈ S₁, 1 / (1 + (((k : ℝ) - (j : ℝ)) / (2 * h)) ^ 2) := Finset.sum_le_sum hterm_le
        _ ≤ ∑ j ∈ Finset.Icc 1 (2 * k), 1 / (1 + (((k : ℝ) - (j : ℝ)) / (2 * h)) ^ 2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro j hj
            simp only [S₁, Finset.mem_filter, Finset.mem_Icc] at hj
            simp only [Finset.mem_Icc]; omega
    -- Bound `∑ d ∈ Icc 1 k, 1 / (1 + (d / (2h))^2) ≤ ⌈2h⌉ + (2h)^2 * ∑_{d ≥ ⌈2h⌉+1} 1/(d*(d-1))`
    -- Even simpler: let `L = Nat.ceil (2 * h) ≥ 1`.
    -- For `d ≤ L`: term ≤ 1 (at most `L` terms).
    -- For `d > L`: `1 / (1 + (d / (2h))^2) ≤ (2h)^2 / d^2 ≤ L^2 / (d * (d - 1))`, which telescopes to `L^2 / L = L`!
    -- Total for `d ∈ Icc 1 k`: `≤ 2 * L ≤ 2 * (2h + 1) = 4h + 2`!
    -- Total for `j ∈ Icc 1 (2k)`: `j = k` gives 1, `j < k` gives `≤ 4h + 2`, `j > k` gives `≤ 4h + 2`!
    -- Grand total: `1 + 8h + 4 = 5 + 16 * k / T ≤ 59 * (1 + k / T)`!!
    let L : ℕ := Nat.ceil (2 * h)
    have hL_pos : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have : 2 * h ≤ 0 := by simpa [L, h0] using Nat.le_ceil (2 * h)
      linarith)
    have hL_le : (L : ℝ) ≤ 2 * h + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2h_le : 2 * h ≤ (L : ℝ) := Nat.le_ceil (2 * h)
    have hhalf_sum : ∀ M : ℕ, ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (1 + ((d : ℝ) / (2 * h)) ^ 2) ≤ 2 * (L : ℝ) := by
      intro M
      let A₁ := (Finset.Icc 1 M).filter (· ≤ L)
      let A₂ := (Finset.Icc 1 M).filter (fun d => ¬ (d ≤ L))
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (· ≤ L)]
      have hA₁ : ∑ d ∈ A₁, (1 : ℝ) / (1 + ((d : ℝ) / (2 * h)) ^ 2) ≤ (L : ℝ) := by
        calc _ ≤ ∑ _d ∈ A₁, (1 : ℝ) := Finset.sum_le_sum fun d _ => by
              rw [div_le_one (by positivity)]; linarith [sq_nonneg ((d : ℝ) / (2 * h))]
          _ = (A₁.card : ℝ) := by simp
          _ ≤ (L : ℝ) := by
              have hsub : A₁ ⊆ Finset.Icc 1 L := fun d hd => by
                simp only [A₁, Finset.mem_filter, Finset.mem_Icc] at hd
                simp only [Finset.mem_Icc]; omega
              exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      have hA₂ : ∑ d ∈ A₂, (1 : ℝ) / (1 + ((d : ℝ) / (2 * h)) ^ 2) ≤ (L : ℝ) := by
        have hterm2 : ∀ d ∈ A₂,
            (1 : ℝ) / (1 + ((d : ℝ) / (2 * h)) ^ 2) ≤ (L : ℝ) ^ 2 * (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) := by
          intro d hd
          have hdL : L < d := not_le.mp (Finset.mem_filter.mp hd).2
          have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
          have hsub : (1 : ℝ) / ((d : ℝ) - 1) - 1 / (d : ℝ) = 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
            field_simp [show (d : ℝ) - 1 ≠ 0 by linarith, show (d : ℝ) ≠ 0 by linarith]; ring
          rw [hsub]
          calc (1 : ℝ) / (1 + ((d : ℝ) / (2 * h)) ^ 2)
              ≤ 1 / (((d : ℝ) / (2 * h)) ^ 2) := by
                exact one_div_le_one_div_of_le (by positivity) (by linarith)
            _ = (2 * h) ^ 2 / (d : ℝ) ^ 2 := by rw [div_pow, one_div_div]
            _ ≤ (L : ℝ) ^ 2 / ((d : ℝ) * ((d : ℝ) - 1)) := by
                have hnum : (2 * h) ^ 2 ≤ (L : ℝ) ^ 2 := by nlinarith
                have hden : (d : ℝ) * ((d : ℝ) - 1) ≤ (d : ℝ) ^ 2 := by nlinarith
                exact div_le_div₀ (by positivity) hnum (by nlinarith) hden
            _ = (L : ℝ) ^ 2 * (1 / ((d : ℝ) * ((d : ℝ) - 1))) := by ring
        calc _ ≤ ∑ d ∈ A₂, (L : ℝ) ^ 2 * (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) := Finset.sum_le_sum hterm2
          _ ≤ ∑ d ∈ Finset.Icc (L + 1) (max M (L + 1)),
                (L : ℝ) ^ 2 * (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d hd _ => ?_)
              · intro d hd
                simp only [A₂, Finset.mem_filter, Finset.mem_Icc] at hd
                simp only [Finset.mem_Icc]; omega
              · have hd1 : (1 : ℝ) < d := by
                  have := (Finset.mem_Icc.mp hd).1; exact_mod_cast (show 1 < d by omega)
                have hpos : 0 ≤ 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) := by
                  rw [sub_nonneg]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
                positivity
          _ = (L : ℝ) ^ 2 * ∑ d ∈ Finset.Icc (L + 1) (max M (L + 1)),
                (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) := by rw [← Finset.mul_sum]
          _ ≤ (L : ℝ) ^ 2 * (1 / (L : ℝ)) := by
              gcongr
              have hexact : ∀ r : ℕ, ∑ d ∈ Finset.Icc (L + 1) (L + r),
                  (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) = 1 / (L : ℝ) - 1 / ((L + r : ℕ) : ℝ) := by
                intro r
                induction r with
                | zero =>
                  have : Finset.Icc (L + 1) (L + 0) = ∅ := by simp
                  rw [this, Finset.sum_empty]; push_cast; ring
                | succ r ihr =>
                  have hI : Finset.Icc (L + 1) (L + (r + 1)) = insert (L + r + 1) (Finset.Icc (L + 1) (L + r)) := by
                    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  rw [hI, Finset.sum_insert (by simp), ihr]
                  have hc : ((L + r + 1 : ℕ) : ℝ) - 1 = ((L + r : ℕ) : ℝ) := by push_cast; ring
                  have hc2 : ((L + (r + 1) : ℕ) : ℝ) = ((L + r + 1 : ℕ) : ℝ) := by push_cast; ring
                  rw [hc, hc2]; ring
              have hM : max M (L + 1) = L + (max M (L + 1) - L) := by omega
              rw [hM, hexact]
              have : (0 : ℝ) ≤ 1 / ((L + (max M (L + 1) - L) : ℕ) : ℝ) := by positivity
              linarith
          _ = (L : ℝ) := by field_simp [show (L : ℝ) ≠ 0 by positivity]
      linarith
    -- Now split `Icc 1 (2 * k)` into `j < k`, `j = k`, `j > k`
    have hsplit_k : ∑ j ∈ Finset.Icc 1 (2 * k), (1 : ℝ) / (1 + (((k : ℝ) - (j : ℝ)) / (2 * h)) ^ 2) ≤
        1 + 2 * (2 * (L : ℝ)) := by
      have hdecomp : Finset.Icc 1 (2 * k) =
          insert k (Finset.Icc 1 (k - 1) ∪ Finset.Icc (k + 1) (2 * k)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
      have hnotmem : k ∉ Finset.Icc 1 (k - 1) ∪ Finset.Icc (k + 1) (2 * k) := by
        simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 (k - 1)) (Finset.Icc (k + 1) (2 * k)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
      rw [hdecomp, Finset.sum_insert hnotmem, Finset.sum_union hdisj]
      have hk_term : (1 : ℝ) / (1 + (((k : ℝ) - (k : ℝ)) / (2 * h)) ^ 2) = 1 := by simp
      have hleft_eq : ∑ j ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / (1 + (((k : ℝ) - (j : ℝ)) / (2 * h)) ^ 2) =
          ∑ d ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / (1 + ((d : ℝ) / (2 * h)) ^ 2) := by
        refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ hEq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro d hd; refine ⟨k - d, ?_, ?_⟩
          · simp only [Finset.mem_Icc] at hd ⊢; omega
          · simp only [Finset.mem_Icc] at hd; omega
        · intro j hj
          have hjk : j ≤ k := by have := (Finset.mem_Icc.mp hj).2; omega
          rw [Nat.cast_sub hjk]
      have hright_eq : ∑ j ∈ Finset.Icc (k + 1) (2 * k), (1 : ℝ) / (1 + (((k : ℝ) - (j : ℝ)) / (2 * h)) ^ 2) =
          ∑ d ∈ Finset.Icc 1 k, (1 : ℝ) / (1 + ((d : ℝ) / (2 * h)) ^ 2) := by
        refine Finset.sum_bij (fun j _ => j - k) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ hEq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro d hd; refine ⟨k + d, ?_, by omega⟩
          simp only [Finset.mem_Icc] at hd ⊢; omega
        · intro j hj
          have hkj : k ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
          rw [Nat.cast_sub hkj]
          have : (((k : ℝ) - (j : ℝ)) / (2 * h)) ^ 2 = (((j : ℝ) - (k : ℝ)) / (2 * h)) ^ 2 := by ring
          rw [this]
      rw [hk_term, hleft_eq, hright_eq]
      linarith [hhalf_sum (k - 1), hhalf_sum k]
    calc ∑ j ∈ S₁, Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4))
        ≤ 1 + 4 * (L : ℝ) := le_trans hsum_Icc (by linarith)
      _ ≤ 1 + 4 * (2 * h + 1) := by linarith
      _ = 5 + 16 * ((k : ℝ) / T) := by dsimp only [h]; ring
      _ ≤ 59 * (1 + (k : ℝ) / T) := by nlinarith [div_nonneg hk_pos.le (by linarith : (0 : ℝ) ≤ T)]
  linarith

set_option maxHeartbeats 2500000 in
/-- Mean value theorem for Dirichlet polynomials using a Gaussian weight. -/
lemma gaussian_dirichlet_mean_value {T : ℝ} (hT : 16 ≤ T) (t₀ : ℝ) {A B : ℕ} (hA : 1 ≤ A)
    (a : ℕ → ℂ) :
    ∫ v in Set.Icc (t₀ - T) (t₀ + T), ‖∑ k ∈ Finset.Icc A B, a k * (k : ℂ) ^ (-(v : ℂ) * I)‖ ^ 2 ≤
      300 * ∑ k ∈ Finset.Icc A B, ‖a k‖ ^ 2 * (T + (k : ℝ)) := by
  have hT_pos : 0 < T := by linarith
  let P : ℝ → ℂ := fun v => ∑ k ∈ Finset.Icc A B, a k * (k : ℂ) ^ (-(v : ℂ) * I)
  have hP_cont : Continuous P := by
    refine continuous_finset_sum _ fun k hk => ?_
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    refine continuous_const.mul ?_
    exact (Continuous.const_cpow (by fun_prop) (Or.inl hk0))
  have hgauss_int : ∀ ξ : ℝ, Integrable (fun v : ℝ => ((Real.exp (-((v - t₀) / T) ^ 2) : ℝ) : ℂ) * Complex.exp ((v * ξ : ℝ) * I)) := by
    intro ξ
    have hnorm : ∀ v : ℝ, ‖((Real.exp (-((v - t₀) / T) ^ 2) : ℝ) : ℂ) * Complex.exp ((v * ξ : ℝ) * I)‖ =
        Real.exp (-(1 / T ^ 2) * (v - t₀) ^ 2) := by
      intro v
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      congr 1; ring
    have hint_real : Integrable (fun v : ℝ => Real.exp (-(1 / T ^ 2) * (v - t₀) ^ 2)) := by
      have h0 := integrable_exp_neg_mul_sq (by positivity : 0 < 1 / T ^ 2)
      exact h0.comp_sub_right t₀
    refine Integrable.mono' hint_real (by fun_prop) (Filter.Eventually.of_forall fun v => by rw [hnorm])
  have hPsq_int : Integrable (fun v : ℝ => Real.exp (-((v - t₀) / T) ^ 2) * ‖P v‖ ^ 2) := by
    have hM : ∃ M : ℝ, ∀ v : ℝ, ‖P v‖ ^ 2 ≤ M := by
      refine ⟨(∑ k ∈ Finset.Icc A B, ‖a k‖) ^ 2, fun v => ?_⟩
      have h1 : ‖P v‖ ≤ ∑ k ∈ Finset.Icc A B, ‖a k‖ := by
        calc ‖P v‖ ≤ ∑ k ∈ Finset.Icc A B, ‖a k * (k : ℂ) ^ (-(v : ℂ) * I)‖ := norm_sum_le _ _
          _ = ∑ k ∈ Finset.Icc A B, ‖a k‖ := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hk_pos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
              rw [norm_mul, Complex.norm_natCast_cpow_of_pos hk_pos]
              simp
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc A B, ‖a k‖ := Finset.sum_nonneg fun k _ => norm_nonneg (a k)
      exact sq_le_sq' (by linarith [norm_nonneg (P v), hsum_nn]) h1
    obtain ⟨M, hM⟩ := hM
    have hint_real : Integrable (fun v : ℝ => Real.exp (-(1 / T ^ 2) * (v - t₀) ^ 2) * M) :=
      ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / T ^ 2)).comp_sub_right t₀).mul_const M
    refine Integrable.mono' hint_real (by fun_prop) (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have heq : -((v - t₀) / T) ^ 2 = -(1 / T ^ 2) * (v - t₀) ^ 2 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (hM v) (Real.exp_pos _).le
  -- Step 1: Bound the integral on `[t₀ - T, t₀ + T]` by `e * ∫_ℝ exp(-((v - t₀)/T)^2) ‖P v‖^2`
  have hstep1 : ∫ v in Set.Icc (t₀ - T) (t₀ + T), ‖P v‖ ^ 2 ≤
      Real.exp 1 * ∫ v : ℝ, Real.exp (-((v - t₀) / T) ^ 2) * ‖P v‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    calc ∫ v in Set.Icc (t₀ - T) (t₀ + T), ‖P v‖ ^ 2
        ≤ ∫ v in Set.Icc (t₀ - T) (t₀ + T), Real.exp 1 * (Real.exp (-((v - t₀) / T) ^ 2) * ‖P v‖ ^ 2) := by
          refine MeasureTheory.setIntegral_mono_on (hP_cont.norm.pow 2).continuousOn.integrableOn_Icc
            ((hPsq_int.const_mul (Real.exp 1)).integrableOn) measurableSet_Icc fun v hv => ?_
          have hsq : ((v - t₀) / T) ^ 2 ≤ 1 := by
            have h1 : |v - t₀| ≤ T := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
            have h2 : |(v - t₀) / T| ≤ 1 := by rw [abs_div, abs_of_pos hT_pos, div_le_one hT_pos]; exact h1
            rw [← sq_abs]; nlinarith [abs_nonneg ((v - t₀) / T)]
          have hexp : 1 ≤ Real.exp 1 * Real.exp (-((v - t₀) / T) ^ 2) := by
            rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
          nlinarith [sq_nonneg ‖P v‖]
      _ ≤ ∫ v : ℝ, Real.exp 1 * (Real.exp (-((v - t₀) / T) ^ 2) * ‖P v‖ ^ 2) :=
          MeasureTheory.setIntegral_le_integral (hPsq_int.const_mul (Real.exp 1))
            (Filter.Eventually.of_forall fun v => by positivity)
  -- Step 2: Expand `‖P v‖^2` as a double sum and integrate term-by-term
  have hexpand : ∀ v : ℝ,
      ((Real.exp (-((v - t₀) / T) ^ 2) * ‖P v‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.Icc A B, ∑ k ∈ Finset.Icc A B,
        a j * starRingEnd ℂ (a k) *
        (((Real.exp (-((v - t₀) / T) ^ 2) : ℝ) : ℂ) * Complex.exp ((v * Real.log ((k : ℝ) / (j : ℝ)) : ℝ) * I)) := by
    intro v
    have hnormSq : ((‖P v‖ ^ 2 : ℝ) : ℂ) = P v * starRingEnd ℂ (P v) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [ofReal_mul, hnormSq]
    dsimp only [P]
    rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hj_pos : (0 : ℝ) < j := by have := (Finset.mem_Icc.mp hj).1; exact_mod_cast (show 0 < j by omega)
    have hk_pos : (0 : ℝ) < k := by have := (Finset.mem_Icc.mp hk).1; exact_mod_cast (show 0 < k by omega)
    have hj_cpow : (j : ℂ) ^ (-(v : ℂ) * I) = Complex.exp (-(v * Real.log j : ℝ) * I) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hj_pos.ne'),
        ← Complex.ofReal_natCast j, ← Complex.ofReal_log hj_pos.le]
      congr 1; push_cast; ring
    have hk_cpow : starRingEnd ℂ ((k : ℂ) ^ (-(v : ℂ) * I)) = Complex.exp ((v * Real.log k : ℝ) * I) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hk_pos.ne'),
        ← Complex.ofReal_natCast k, ← Complex.ofReal_log hk_pos.le,
        ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul]
      ring
    rw [map_mul, hj_cpow, hk_cpow]
    have hmul_exp : Complex.exp (-(v * Real.log j : ℝ) * I) * Complex.exp ((v * Real.log k : ℝ) * I) =
        Complex.exp ((v * Real.log ((k : ℝ) / (j : ℝ)) : ℝ) * I) := by
      rw [← Complex.exp_add, Real.log_div hk_pos.ne' hj_pos.ne']
      congr 1; push_cast; ring
    linear_combination (a j * starRingEnd ℂ (a k) * ((Real.exp (-((v - t₀) / T) ^ 2) : ℝ) : ℂ)) * hmul_exp
  have hint_eq : ((∫ v : ℝ, Real.exp (-((v - t₀) / T) ^ 2) * ‖P v‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.Icc A B, ∑ k ∈ Finset.Icc A B,
        a j * starRingEnd ℂ (a k) *
        ((Real.sqrt Real.pi * T : ℝ) * Complex.exp ((t₀ * Real.log ((k : ℝ) / (j : ℝ)) : ℝ) * I) *
          Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4))) := by
    change Complex.ofRealCLM (∫ v : ℝ, Real.exp (-((v - t₀) / T) ^ 2) * ‖P v‖ ^ 2) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hPsq_int]
    simp_rw [Complex.ofRealCLM_apply, hexpand]
    rw [MeasureTheory.integral_finset_sum _ (fun j _ =>
      MeasureTheory.integrable_finset_sum _ (fun k _ => (hgauss_int _).const_mul _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_finset_sum _ (fun k _ => (hgauss_int _).const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MeasureTheory.integral_const_mul, gaussian_log_integral T t₀ hT_pos]
  have hgauss_le : ∫ v : ℝ, Real.exp (-((v - t₀) / T) ^ 2) * ‖P v‖ ^ 2 ≤
      Real.sqrt Real.pi * T * ∑ k ∈ Finset.Icc A B, ‖a k‖ ^ 2 *
        ∑ j ∈ Finset.Icc A B, Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4)) := by
    have hnonneg : 0 ≤ ∫ v : ℝ, Real.exp (-((v - t₀) / T) ^ 2) * ‖P v‖ ^ 2 :=
      MeasureTheory.integral_nonneg fun v => by positivity
    calc ∫ v : ℝ, Real.exp (-((v - t₀) / T) ^ 2) * ‖P v‖ ^ 2
        = ‖((∫ v : ℝ, Real.exp (-((v - t₀) / T) ^ 2) * ‖P v‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
      _ ≤ ∑ j ∈ Finset.Icc A B, ∑ k ∈ Finset.Icc A B,
            ‖a j‖ * ‖a k‖ * (Real.sqrt Real.pi * T * Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4))) := by
          rw [hint_eq]
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
          rw [norm_mul, norm_mul, RCLike.norm_conj, norm_mul, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg (by positivity),
            Complex.norm_exp_ofReal_mul_I, mul_one,
            Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ ∑ j ∈ Finset.Icc A B, ∑ k ∈ Finset.Icc A B,
            ((‖a j‖ ^ 2 + ‖a k‖ ^ 2) / 2) * (Real.sqrt Real.pi * T * Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4))) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          gcongr
          nlinarith [sq_nonneg (‖a j‖ - ‖a k‖)]
      _ = Real.sqrt Real.pi * T * ∑ k ∈ Finset.Icc A B, ‖a k‖ ^ 2 *
            ∑ j ∈ Finset.Icc A B, Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4)) := by
          have hsymm : ∀ j ∈ Finset.Icc A B, ∀ k ∈ Finset.Icc A B,
              (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 = (Real.log ((j : ℝ) / (k : ℝ))) ^ 2 := by
            intro j hj k hk
            have hj0 : (j : ℝ) ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; exact_mod_cast (show j ≠ 0 by omega)
            have hk0 : (k : ℝ) ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; exact_mod_cast (show k ≠ 0 by omega)
            rw [Real.log_div hk0 hj0, Real.log_div hj0 hk0]; ring
          have h1 : ∑ j ∈ Finset.Icc A B, ∑ k ∈ Finset.Icc A B,
              ((‖a j‖ ^ 2 + ‖a k‖ ^ 2) / 2) * (Real.sqrt Real.pi * T * Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4))) =
              (1 / 2) * (∑ j ∈ Finset.Icc A B, ∑ k ∈ Finset.Icc A B,
                ‖a j‖ ^ 2 * (Real.sqrt Real.pi * T * Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4)))) +
              (1 / 2) * (∑ j ∈ Finset.Icc A B, ∑ k ∈ Finset.Icc A B,
                ‖a k‖ ^ 2 * (Real.sqrt Real.pi * T * Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4)))) := by
            rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [h1]
          have hswap : ∑ j ∈ Finset.Icc A B, ∑ k ∈ Finset.Icc A B,
              ‖a j‖ ^ 2 * (Real.sqrt Real.pi * T * Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4))) =
              ∑ j ∈ Finset.Icc A B, ∑ k ∈ Finset.Icc A B,
              ‖a k‖ ^ 2 * (Real.sqrt Real.pi * T * Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
            rw [hsymm k hk j hj]
          rw [hswap]
          have hcomb : (1 / 2 : ℝ) * (∑ j ∈ Finset.Icc A B, ∑ k ∈ Finset.Icc A B,
              ‖a k‖ ^ 2 * (Real.sqrt Real.pi * T * Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4)))) +
              (1 / 2 : ℝ) * (∑ j ∈ Finset.Icc A B, ∑ k ∈ Finset.Icc A B,
              ‖a k‖ ^ 2 * (Real.sqrt Real.pi * T * Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4)))) =
              ∑ k ∈ Finset.Icc A B, ∑ j ∈ Finset.Icc A B,
              ‖a k‖ ^ 2 * (Real.sqrt Real.pi * T * Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4))) := by
            rw [Finset.sum_comm]; ring
          rw [hcomb, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  have hconst : Real.exp 1 * Real.sqrt Real.pi * 60 ≤ 300 := by
    have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpi : Real.sqrt Real.pi < 1.78 := by
      have : Real.pi < 1.78 ^ 2 := lt_trans Real.pi_lt_d4 (by norm_num)
      exact (Real.sqrt_lt' (by norm_num)).mpr this
    nlinarith [Real.exp_pos 1, Real.sqrt_nonneg Real.pi]
  calc ∫ v in Set.Icc (t₀ - T) (t₀ + T), ‖P v‖ ^ 2
      ≤ Real.exp 1 * (Real.sqrt Real.pi * T * ∑ k ∈ Finset.Icc A B, ‖a k‖ ^ 2 *
          ∑ j ∈ Finset.Icc A B, Real.exp (-(T ^ 2 * (Real.log ((k : ℝ) / (j : ℝ))) ^ 2 / 4))) :=
        le_trans hstep1 (mul_le_mul_of_nonneg_left hgauss_le (Real.exp_pos 1).le)
    _ ≤ Real.exp 1 * (Real.sqrt Real.pi * T * ∑ k ∈ Finset.Icc A B, ‖a k‖ ^ 2 * (60 * (1 + (k : ℝ) / T))) := by
        gcongr with k hk
        have hsub : Finset.Icc A B ⊆ Finset.Icc 1 B := fun j hj => by
          simp only [Finset.mem_Icc] at hj ⊢; omega
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le))
          (sum_gaussian_log_le (by have := (Finset.mem_Icc.mp hk).1; omega) hT)
    _ = (Real.exp 1 * Real.sqrt Real.pi * 60) * ∑ k ∈ Finset.Icc A B, ‖a k‖ ^ 2 * (T + (k : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        field_simp [hT_pos.ne']
    _ ≤ 300 * ∑ k ∈ Finset.Icc A B, ‖a k‖ ^ 2 * (T + (k : ℝ)) := by
        gcongr

/-! ### Section 4: Disk mean value and power-saving zero density near Re(s) = 1 -/

lemma integrableOn_integral_prod_left {g : ℝ × ℝ → ℝ} {s t : Set ℝ}
    (hg : IntegrableOn g (s ×ˢ t)) :
    IntegrableOn (fun x => ∫ y in t, g (x, y)) s := by
  rw [IntegrableOn, MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict] at hg
  exact hg.integral_prod_left

set_option maxHeartbeats 2500000 in
lemma analytic_sq_le_disk_integral {f : ℂ → ℂ} {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ δ)) :
    ‖f z₀‖ ^ 2 ≤ (1 / (Real.pi * δ ^ 2)) * ∫ z in Metric.ball z₀ δ, ‖f z‖ ^ 2 := by
  have hcircle : ∀ r ∈ Set.Ioo (0 : ℝ) δ,
      2 * Real.pi * ‖f z₀‖ ^ 2 ≤ ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ‖f (z₀ + (r : ℂ) * (Real.cos θ + Real.sin θ * I))‖ ^ 2 := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    have hdiff : DiffContOnCl ℂ f (Metric.ball z₀ |r|) := by
      rw [abs_of_pos hr_pos]
      have hsub : Metric.closedBall z₀ r ⊆ Metric.closedBall z₀ δ := Metric.closedBall_subset_closedBall hr.2.le
      exact ⟨(hf.mono (Metric.ball_subset_closedBall.trans hsub)).differentiableOn,
        (hf.mono hsub).continuousOn.mono (by rw [closure_ball z₀ hr_pos.ne'])⟩
    have havg : Real.circleAverage f z₀ r = f z₀ := hdiff.circleAverage
    have hnorm_avg : ‖f z₀‖ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f (circleMap z₀ r θ)‖ := by
      rw [← havg, Real.circleAverage_def, norm_smul, Real.norm_of_nonneg (by positivity)]
      gcongr
      exact intervalIntegral.norm_integral_le_integral_norm (by positivity)
    have hcont_c : Continuous (fun θ : ℝ => ‖f (circleMap z₀ r θ)‖) := by
      refine Continuous.norm ?_
      have hmaps : ∀ θ : ℝ, circleMap z₀ r θ ∈ Metric.closedBall z₀ δ := fun θ => by
        rw [Metric.mem_closedBall, dist_eq_norm, circleMap, add_sub_cancel_left, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr.2.le
      exact hf.continuousOn.comp_continuous (continuous_circleMap z₀ r) hmaps
    have hcs : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap z₀ r θ)‖) ^ 2 ≤
        (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap z₀ r θ)‖ ^ 2 := by
      have h0 : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (‖f (circleMap z₀ r θ)‖ - (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap z₀ r φ)‖) ^ 2 :=
        intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)
      set A := ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap z₀ r θ)‖
      set B := ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap z₀ r θ)‖ ^ 2
      have hcont2 : Continuous (fun θ : ℝ => ‖f (circleMap z₀ r θ)‖ ^ 2) := hcont_c.pow 2
      have hcont1 : Continuous (fun θ : ℝ => (2 * ((2 * Real.pi)⁻¹ * A)) * ‖f (circleMap z₀ r θ)‖) :=
        continuous_const.mul hcont_c
      have hexp : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (‖f (circleMap z₀ r θ)‖ - (2 * Real.pi)⁻¹ * A) ^ 2 =
          B - (2 * Real.pi)⁻¹ * A ^ 2 := by
        have h1 : ∀ θ : ℝ, (‖f (circleMap z₀ r θ)‖ - (2 * Real.pi)⁻¹ * A) ^ 2 =
            ‖f (circleMap z₀ r θ)‖ ^ 2 - (2 * ((2 * Real.pi)⁻¹ * A)) * ‖f (circleMap z₀ r θ)‖ +
            ((2 * Real.pi)⁻¹ * A) ^ 2 := fun θ => by ring
        simp_rw [h1]
        rw [intervalIntegral.integral_add ((hcont2.intervalIntegrable _ _).sub (hcont1.intervalIntegrable _ _))
            intervalIntegrable_const,
          intervalIntegral.integral_sub (hcont2.intervalIntegrable _ _) (hcont1.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        field_simp [Real.pi_pos.ne']
        ring
      rw [hexp] at h0
      have hpi2 : 0 < 2 * Real.pi := by positivity
      have := mul_nonneg hpi2.le h0
      field_simp [Real.pi_pos.ne'] at this
      linarith
    have hsq : 2 * Real.pi * ‖f z₀‖ ^ 2 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap z₀ r θ)‖ ^ 2 := by
      have hA_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap z₀ r θ)‖ :=
        intervalIntegral.integral_nonneg (by positivity) (fun _ _ => norm_nonneg _)
      have h1 : (2 * Real.pi * ‖f z₀‖) ^ 2 ≤ (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap z₀ r θ)‖) ^ 2 := by
        have h2 : 2 * Real.pi * ‖f z₀‖ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap z₀ r θ)‖ := by
          have := mul_le_mul_of_nonneg_left hnorm_avg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
          field_simp [Real.pi_pos.ne'] at this
          exact this
        exact sq_le_sq' (by nlinarith [norm_nonneg (f z₀), Real.pi_pos]) h2
      have h2 := le_trans h1 hcs
      have hpi2 : 0 < 2 * Real.pi := by positivity
      nlinarith
    -- Periodicity: `∫_0^{2π} = ∫_{-π}^π`
    have hper : Function.Periodic (fun θ : ℝ => ‖f (circleMap z₀ r θ)‖ ^ 2) (2 * Real.pi) := by
      intro θ; simp [circleMap, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
    have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap z₀ r θ)‖ ^ 2 =
        ∫ θ in (-Real.pi)..Real.pi, ‖f (circleMap z₀ r θ)‖ ^ 2 := by
      have := hper.intervalIntegral_add_eq (-Real.pi) 0
      rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at this
      exact this.symm
    rw [hshift, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo] at hsq
    refine le_trans hsq (le_of_eq (MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_))
    simp [circleMap, Complex.exp_mul_I, mul_comm (Real.sin θ)]
  -- Integrate `r` over `(0, δ)`
  have hcont_ball : ContinuousOn (fun z : ℂ => ‖f z‖ ^ 2) (Metric.closedBall z₀ δ) :=
    (hf.continuousOn.norm).pow 2
  have hint_ball : IntegrableOn (fun z : ℂ => ‖f z‖ ^ 2) (Metric.ball z₀ δ) :=
    (hcont_ball.integrableOn_compact (isCompact_closedBall z₀ δ)).mono_set Metric.ball_subset_closedBall
  have hpolar : ∫ z in Metric.ball z₀ δ, ‖f z‖ ^ 2 =
      ∫ r in Set.Ioo (0 : ℝ) δ, ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        r * ‖f (z₀ + (r : ℂ) * (Real.cos θ + Real.sin θ * I))‖ ^ 2 := by
    have htrans : ∫ z in Metric.ball z₀ δ, ‖f z‖ ^ 2 =
        ∫ w in Metric.ball (0 : ℂ) δ, ‖f (z₀ + w)‖ ^ 2 := by
      rw [← MeasureTheory.integral_indicator measurableSet_ball,
        ← MeasureTheory.integral_indicator measurableSet_ball]
      simpa [Set.indicator, Metric.mem_ball, dist_eq_norm] using
        (MeasureTheory.integral_add_left_eq_self (fun z : ℂ => (Metric.ball z₀ δ).indicator (fun y => ‖f y‖ ^ 2) z) z₀).symm
    rw [htrans, ← MeasureTheory.integral_indicator measurableSet_ball,
      ← Complex.integral_comp_polarCoord_symm]
    have hset : ∫ p in polarCoord.target,
        p.1 • (Metric.ball (0 : ℂ) δ).indicator (fun w => ‖f (z₀ + w)‖ ^ 2) (Complex.polarCoord.symm p) =
        ∫ p in Set.Ioo (0 : ℝ) δ ×ˢ Set.Ioo (-Real.pi) Real.pi,
          p.1 * ‖f (z₀ + (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * I))‖ ^ 2 := by
      rw [polarCoord_target, ← MeasureTheory.integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
        ← MeasureTheory.integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
      congr 1; ext ⟨r, θ⟩
      by_cases h1 : (r, θ) ∈ Set.Ioo (0 : ℝ) δ ×ˢ Set.Ioo (-Real.pi) Real.pi
      · have h2 : (r, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨h1.1.1, h1.2⟩
        have hball : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) δ := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos h1.1.1]
          exact h1.1.2
        rw [Set.indicator_of_mem h2, Set.indicator_of_mem h1, Set.indicator_of_mem hball,
          smul_eq_mul, Complex.polarCoord_symm_apply]
      · rw [Set.indicator_of_notMem h1]
        by_cases h2 : (r, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
        · rw [Set.indicator_of_mem h2]
          have hnot : Complex.polarCoord.symm (r, θ) ∉ Metric.ball (0 : ℂ) δ := by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos h2.1]
            intro hlt
            exact h1 ⟨⟨h2.1, hlt⟩, h2.2⟩
          rw [Set.indicator_of_notMem hnot, smul_zero]
        · rw [Set.indicator_of_notMem h2]
    rw [hset]
    have hint_prod : IntegrableOn (fun p : ℝ × ℝ =>
        p.1 * ‖f (z₀ + (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * I))‖ ^ 2)
        (Set.Ioo (0 : ℝ) δ ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
      have hcomp_cont : ContinuousOn (fun p : ℝ × ℝ =>
          p.1 * ‖f (z₀ + (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * I))‖ ^ 2)
          (Set.Icc (0 : ℝ) δ ×ˢ Set.Icc (-Real.pi) Real.pi) := by
        refine continuousOn_fst.mul ?_
        have hmaps : ∀ p ∈ Set.Icc (0 : ℝ) δ ×ˢ Set.Icc (-Real.pi) Real.pi,
            z₀ + (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * I) ∈ Metric.closedBall z₀ δ := fun p hp => by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hp.1.1]
          have hunit : ‖(Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * I‖ = 1 := by
            have : (Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * I = Complex.exp (p.2 * I) := by
              rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [hunit, mul_one]; exact hp.1.2
        exact hcont_ball.comp (by fun_prop) hmaps
      exact (hcomp_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    exact MeasureTheory.setIntegral_prod _ hint_prod
  rw [hpolar]
  have hlow : Real.pi * δ ^ 2 * ‖f z₀‖ ^ 2 ≤
      ∫ r in Set.Ioo (0 : ℝ) δ, ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        r * ‖f (z₀ + (r : ℂ) * (Real.cos θ + Real.sin θ * I))‖ ^ 2 := by
    have hlhs : Real.pi * δ ^ 2 * ‖f z₀‖ ^ 2 =
        ∫ r in Set.Ioo (0 : ℝ) δ, r * (2 * Real.pi * ‖f z₀‖ ^ 2) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.le,
        intervalIntegral.integral_mul_const, integral_id]
      ring
    rw [hlhs]
    have hint_r : IntegrableOn (fun r : ℝ => ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        r * ‖f (z₀ + (r : ℂ) * (Real.cos θ + Real.sin θ * I))‖ ^ 2) (Set.Ioo (0 : ℝ) δ) := by
      have hcomp_cont : ContinuousOn (fun p : ℝ × ℝ =>
          p.1 * ‖f (z₀ + (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * I))‖ ^ 2)
          (Set.Icc (0 : ℝ) δ ×ˢ Set.Icc (-Real.pi) Real.pi) := by
        refine continuousOn_fst.mul ?_
        have hmaps : ∀ p ∈ Set.Icc (0 : ℝ) δ ×ˢ Set.Icc (-Real.pi) Real.pi,
            z₀ + (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * I) ∈ Metric.closedBall z₀ δ := fun p hp => by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hp.1.1]
          have hunit : ‖(Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * I‖ = 1 := by
            have : (Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * I = Complex.exp (p.2 * I) := by
              rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [hunit, mul_one]; exact hp.1.2
        exact hcont_ball.comp (by fun_prop) hmaps
      exact integrableOn_integral_prod_left
        ((hcomp_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))
    refine MeasureTheory.setIntegral_mono_on
      ((continuous_id.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self)
      hint_r measurableSet_Ioo fun r hr => ?_
    rw [MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hcircle r hr) hr.1.le
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

/-- Mollifier polynomial `M(s) = ∑_{m=1}^Y μ(m) χ(m) m^(-s)`. -/
noncomputable def mollifier {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ) (s : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius m : ℂ) * χ m * (m : ℂ) ^ (-s)

/-- Product polynomial coefficients for `(∑_{n=1}^N χ(n) n^(-s)) * M(s) - 1`. -/
noncomputable def prodCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (N Y k : ℕ) : ℂ :=
  χ k * ∑ m ∈ (Nat.divisors k).filter (fun m => m ≤ Y ∧ k / m ≤ N),
    (ArithmeticFunction.moebius m : ℂ)

set_option maxHeartbeats 2500000 in
lemma prod_poly_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {N Y : ℕ} (hY : 1 ≤ Y) (hYN : Y ≤ N)
    (s : ℂ) :
    (∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s)) * mollifier χ Y s - 1 =
      ∑ k ∈ Finset.Icc (Y + 1) (N * Y), prodCoeff χ N Y k * (k : ℂ) ^ (-s) := by
  dsimp only [mollifier]
  rw [Finset.sum_mul_sum]
  -- Group pairs `(n, m) ∈ Icc 1 N ×ˢ Icc 1 Y` by their product `k = n * m ∈ Icc 1 (N * Y)`
  have hgroup : ∑ x ∈ Finset.Icc 1 N, ∑ y ∈ Finset.Icc 1 Y,
      χ x * (x : ℂ) ^ (-s) * ((ArithmeticFunction.moebius y : ℂ) * χ y * (y : ℂ) ^ (-s)) =
      ∑ k ∈ Finset.Icc 1 (N * Y), prodCoeff χ N Y k * (k : ℂ) ^ (-s) := by
    rw [← Finset.sum_product']
    have hmaps : ∀ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 Y, p.1 * p.2 ∈ Finset.Icc 1 (N * Y) := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨Nat.mul_pos hp.1.1 hp.2.1, Nat.mul_le_mul hp.1.2 hp.2.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    dsimp only [prodCoeff]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      refine ⟨⟨⟨p.1, by linarith [hp.2]⟩, by omega⟩, hp.1.2.2, ?_⟩
      have hdiv : k / p.2 = p.1 := by rw [← hp.2, Nat.mul_div_cancel _ hp.1.2.1]
      rw [hdiv]; exact hp.1.1.2
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
      have h1 : p₁.1 = p₂.1 := Nat.eq_of_mul_eq_mul_right hp₁.1.2.1 (by rw [hp₁.2, ← hp₂.2, hEq])
      exact Prod.ext h1 hEq
    · intro m hm
      simp only [Finset.mem_filter, Nat.mem_divisors] at hm
      have hm_pos : 1 ≤ m := Nat.pos_of_dvd_of_pos hm.1.1 hk1
      have hkm_pos : 1 ≤ k / m := Nat.div_pos (Nat.le_of_dvd hk1 hm.1.1) hm_pos
      refine ⟨(k / m, m), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hkm_pos, hm.2.2⟩, ⟨hm_pos, hm.2.1⟩⟩, Nat.div_mul_cancel hm.1.1⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      have hmul_cpow : (p.1 : ℂ) ^ (-s) * (p.2 : ℂ) ^ (-s) = (k : ℂ) ^ (-s) := by
        rw [← Complex.ofReal_natCast p.1, ← Complex.ofReal_natCast p.2,
          ← Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p.1) (Nat.cast_nonneg p.2),
          ← Complex.ofReal_mul, ← Nat.cast_mul, Complex.ofReal_natCast, hp.2]
      have hmul_chi : χ p.1 * χ p.2 = χ k := by
        rw [← map_mul, ← Nat.cast_mul, hp.2]
      calc χ p.1 * (p.1 : ℂ) ^ (-s) * ((ArithmeticFunction.moebius p.2 : ℂ) * χ p.2 * (p.2 : ℂ) ^ (-s))
          = (χ p.1 * χ p.2) * (ArithmeticFunction.moebius p.2 : ℂ) * ((p.1 : ℂ) ^ (-s) * (p.2 : ℂ) ^ (-s)) := by ring
        _ = χ k * (ArithmeticFunction.moebius p.2 : ℂ) * (k : ℂ) ^ (-s) := by rw [hmul_chi, hmul_cpow]
  rw [hgroup]
  -- Split `Icc 1 (N * Y)` into `1`, `Icc 2 Y`, and `Icc (Y + 1) (N * Y)`
  have h1NY : 1 ≤ N * Y := Nat.mul_pos (le_trans hY hYN) hY
  have hYNY : Y ≤ N * Y := le_mul_of_one_le_left (Nat.zero_le Y) (le_trans hY hYN)
  have hsplit : Finset.Icc 1 (N * Y) = Finset.Icc 1 Y ∪ Finset.Icc (Y + 1) (N * Y) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 Y) (Finset.Icc (Y + 1) (N * Y)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hlow : ∑ k ∈ Finset.Icc 1 Y, prodCoeff χ N Y k * (k : ℂ) ^ (-s) = 1 := by
    have hsplit1 : Finset.Icc 1 Y = insert 1 (Finset.Icc 2 Y) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit1, Finset.sum_insert (by simp)]
    have h1 : prodCoeff χ N Y 1 * (1 : ℂ) ^ (-s) = 1 := by
      dsimp only [prodCoeff]
      have hf : (Nat.divisors 1).filter (fun m => m ≤ Y ∧ 1 / m ≤ N) = {1} := by
        ext m; simp only [Finset.mem_filter, Nat.divisors_one, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩; rfl
        · rintro rfl; exact ⟨rfl, hY, by omega⟩
      rw [hf, Finset.sum_singleton]; simp
    have hrest : ∑ k ∈ Finset.Icc 2 Y, prodCoeff χ N Y k * (k : ℂ) ^ (-s) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkY : k ≤ Y := (Finset.mem_Icc.mp hk).2
      dsimp only [prodCoeff]
      have hf : (Nat.divisors k).filter (fun m => m ≤ Y ∧ k / m ≤ N) = Nat.divisors k := by
        refine Finset.filter_true_of_mem fun m hm => ?_
        have hmk : m ≤ k := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hm).1
        exact ⟨le_trans hmk hkY, le_trans (Nat.div_le_self k m) (le_trans hkY hYN)⟩
      rw [hf]
      have hmob : ∑ m ∈ Nat.divisors k, (ArithmeticFunction.moebius m : ℂ) = 0 := by
        have hmz := congrArg (fun f : ArithmeticFunction ℤ => f k) ArithmeticFunction.moebius_mul_coe_zeta
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
          ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply, if_neg (show k ≠ 1 by omega)] at hmz
        have hdiv_eq : ∑ x ∈ Nat.divisorsAntidiagonal k,
            ArithmeticFunction.moebius x.1 * ((if x.2 = 0 then 0 else 1 : ℕ) : ℤ) =
            ∑ m ∈ Nat.divisors k, ArithmeticFunction.moebius m := by
          rw [← Finset.sum_bij (fun m _ => (m, k / m)) ?_ ?_ ?_ ?_]
          · intro m hm
            exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' (Nat.mem_divisors.mp hm).1, by omega⟩
          · intro m₁ _ m₂ _ hEq; exact congrArg Prod.fst hEq
          · intro p hp
            have hmul := (Nat.mem_divisorsAntidiagonal.mp hp).1
            refine ⟨p.1, Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, by omega⟩, ?_⟩
            have hp1 : 0 < p.1 := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at hmul; omega)
            exact Prod.ext rfl (by rw [← hmul, Nat.mul_div_cancel_left _ hp1])
          · intro m hm
            have hkm : k / m ≠ 0 := by
              have hle := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hm).1
              have hm0 : 0 < m := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hm).1 (by omega)
              exact (Nat.div_pos hle hm0).ne'
            simp [hkm]
        rw [hdiv_eq] at hmz
        exact_mod_cast hmz
      rw [hmob, mul_zero, zero_mul]
    rw [Nat.cast_one, h1, hrest, add_zero]
  rw [hlow]
  ring

lemma norm_prodCoeff_le_divisors {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N Y k : ℕ) :
    ‖prodCoeff χ N Y k‖ ≤ ((Nat.divisors k).card : ℝ) := by
  dsimp only [prodCoeff]
  rw [norm_mul]
  calc ‖χ k‖ * ‖∑ m ∈ (Nat.divisors k).filter (fun m => m ≤ Y ∧ k / m ≤ N),
          (ArithmeticFunction.moebius m : ℂ)‖
      ≤ 1 * ∑ m ∈ (Nat.divisors k).filter (fun m => m ≤ Y ∧ k / m ≤ N),
          ‖(ArithmeticFunction.moebius m : ℂ)‖ :=
        mul_le_mul (norm_char_le_one χ k) (norm_sum_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ ∑ _m ∈ (Nat.divisors k).filter (fun m => m ≤ Y ∧ k / m ≤ N), (1 : ℝ) := by
        rw [one_mul]
        refine Finset.sum_le_sum fun m _ => ?_
        rw [Complex.norm_intCast]
        have hmob : |ArithmeticFunction.moebius m| ≤ 1 := by
          by_cases hsq : Squarefree m
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
        exact_mod_cast hmob
    _ ≤ ((Nat.divisors k).card : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast Finset.card_filter_le _ _

set_option maxHeartbeats 2500000 in
/-- Elementary integral comparison: `∑_{k=Y+1}^M k^(-7/4) ≤ 2 * Y^(-3/4)`. -/
lemma sum_rpow_neg_seven_fourths_le {Y M : ℕ} (hY : 1 ≤ Y) :
    ∑ k ∈ Finset.Icc (Y + 1) M, (k : ℝ) ^ (-(7 / 4 : ℝ)) ≤ 2 * (Y : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) ^ (-(7 / 4 : ℝ)) ≤
      (4 / 3 : ℝ) * ((k : ℝ) ^ (-(3 / 4 : ℝ)) - ((k + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := by positivity
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hderiv : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => -(4 / 3 : ℝ) * t ^ (-(3 / 4 : ℝ))) (x ^ (-(7 / 4 : ℝ))) x := by
      intro x hx
      rw [Set.uIcc_of_le hle] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hk_pos hx.1
      have h1 := Real.hasDerivAt_rpow_const (p := -(3 / 4 : ℝ)) (Or.inl hx_pos.ne')
      have h2 := h1.const_mul (-(4 / 3 : ℝ))
      have heq : -(4 / 3 : ℝ) * (-(3 / 4 : ℝ) * x ^ (-(3 / 4 : ℝ) - 1)) = x ^ (-(7 / 4 : ℝ)) := by
        rw [show -(3 / 4 : ℝ) - 1 = -(7 / 4 : ℝ) by norm_num]; ring
      rwa [heq] at h2
    have hint : IntervalIntegrable (fun t : ℝ => t ^ (-(7 / 4 : ℝ))) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hle]
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hk_pos hx.1
      exact (Real.continuousAt_rpow_const x (-(7 / 4 : ℝ)) (Or.inl hx_pos.ne')).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hmono : ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ (-(7 / 4 : ℝ)) ≤
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ (-(7 / 4 : ℝ)) := by
      refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hint fun x hx => ?_
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk_pos hx.1) hx.2 (by norm_num)
    rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hmono
    have hdiff : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hdiff, one_mul] at hmono
    linarith
  by_cases hYM : M < Y + 1
  · have : Finset.Icc (Y + 1) M = ∅ := Finset.Icc_eq_empty_of_lt hYM
    rw [this, Finset.sum_empty]; positivity
  · have hM : M = Y + (M - Y) := by omega
    rw [hM]
    have htel : ∀ r : ℕ, ∑ k ∈ Finset.Icc (Y + 1) (Y + r), (k : ℝ) ^ (-(7 / 4 : ℝ)) ≤
        (4 / 3 : ℝ) * ((Y : ℝ) ^ (-(3 / 4 : ℝ)) - ((Y + r : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) := by
      intro r
      induction r with
      | zero =>
        have : Finset.Icc (Y + 1) (Y + 0) = ∅ := by simp
        rw [this, Finset.sum_empty]; norm_num
      | succ r ihr =>
        have hI : Finset.Icc (Y + 1) (Y + (r + 1)) = insert (Y + r + 1) (Finset.Icc (Y + 1) (Y + r)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp)]
        have hs := hstep (Y + r) (by omega)
        have hc : ((Y + (r + 1) : ℕ) : ℝ) = ((Y + r + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hc]
        linarith
    have := htel (M - Y)
    have hnn : (0 : ℝ) ≤ ((Y + (M - Y) : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hnnY : (0 : ℝ) ≤ (Y : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    linarith

set_option maxHeartbeats 2500000 in
/-- Elementary integral comparison: `∑_{k=1}^M k^(-3/4) ≤ 4 * M^(1/4)`. -/
lemma sum_rpow_neg_three_fourths_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 4 * (M : ℝ) ^ (1 / 4 : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hI : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp)]
    have hstep : ((M + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤
        4 * (((M + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) - (M : ℝ) ^ (1 / 4 : ℝ)) := by
      have h1 : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ M
      by_cases hM0 : M = 0
      · subst hM0; norm_num
      · have hMpos : (0 : ℝ) < M := by positivity
        have hderiv : ∀ x ∈ Set.uIcc (M : ℝ) ((M + 1 : ℕ) : ℝ),
            HasDerivAt (fun t : ℝ => 4 * t ^ (1 / 4 : ℝ)) (x ^ (-(3 / 4 : ℝ))) x := by
          intro x hx
          rw [Set.uIcc_of_le h1] at hx
          have hx_pos : 0 < x := lt_of_lt_of_le hMpos hx.1
          have hd := Real.hasDerivAt_rpow_const (p := (1 / 4 : ℝ)) (Or.inl hx_pos.ne')
          have hd2 := hd.const_mul 4
          have heq : 4 * ((1 / 4 : ℝ) * x ^ ((1 / 4 : ℝ) - 1)) = x ^ (-(3 / 4 : ℝ)) := by
            rw [show (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) by norm_num]; ring
          rwa [heq] at hd2
        have hint : IntervalIntegrable (fun t : ℝ => t ^ (-(3 / 4 : ℝ))) volume (M : ℝ) ((M + 1 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le h1]
          intro x hx
          have hx_pos : 0 < x := lt_of_lt_of_le hMpos hx.1
          exact (Real.continuousAt_rpow_const x (-(3 / 4 : ℝ)) (Or.inl hx_pos.ne')).continuousWithinAt
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
        have hmono : ∫ _t in (M : ℝ)..((M + 1 : ℕ) : ℝ), ((M + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤
            ∫ t in (M : ℝ)..((M + 1 : ℕ) : ℝ), t ^ (-(3 / 4 : ℝ)) := by
          refine intervalIntegral.integral_mono_on h1 intervalIntegrable_const hint fun x hx => ?_
          exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hMpos hx.1) hx.2 (by norm_num)
        rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hmono
        have hdiff : ((M + 1 : ℕ) : ℝ) - (M : ℝ) = 1 := by push_cast; ring
        rw [hdiff, one_mul] at hmono
        linarith
    linarith

set_option maxHeartbeats 2500000 in
lemma rem_norm_sq_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : 16 ≤ T) {N Y : ℕ} (hN_pos : 1 ≤ N)
    (hN_le : (N : ℝ) ≤ T ^ (2 : ℝ)) (hN_lb : (1 / 2 : ℝ) * T ^ (2 : ℝ) ≤ (N : ℝ))
    (hY_le : (Y : ℝ) ≤ T ^ (1 / 4 : ℝ))
    {u v : ℝ} (hu_lo : (15 / 16 : ℝ) ≤ u) (hu_hi : u ≤ (33 / 32 : ℝ))
    (hv_abs_lo : T / 2 ≤ |v|) (hv_abs_hi : |v| ≤ 5 / 2 * T) :
    ‖(DirichletCharacter.LFunction χ ((u : ℂ) + (v : ℂ) * I) -
        ∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-((u : ℂ) + (v : ℂ) * I))) *
      mollifier χ Y ((u : ℂ) + (v : ℂ) * I)‖ ^ 2 ≤
      ((12 * (q : ℝ) + 4) ^ 2) * T ^ (-(5 / 4 : ℝ)) := by
  have hT_pos : 0 < T := by linarith
  set s : ℂ := (u : ℂ) + (v : ℂ) * I
  have hs_re : s.re = u := by simp [s]
  have hs_norm : ‖s‖ ≤ 3 * T := by
    calc ‖(u : ℂ) + (v : ℂ) * I‖ ≤ ‖(u : ℂ)‖ + ‖(v : ℂ) * I‖ := norm_add_le _ _
      _ = |u| + |v| := by simp
      _ ≤ 33 / 32 + 5 / 2 * T := by rw [abs_of_nonneg (by linarith)]; linarith
      _ ≤ 3 * T := by linarith
  have hs_sub1 : T / 2 ≤ ‖s - 1‖ := by
    calc T / 2 ≤ |v| := hv_abs_lo
      _ = |(s - 1).im| := by simp [s]
      _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm (s - 1)
  have hs1 : s ≠ 1 := by intro h; rw [h, sub_self, norm_zero] at hs_sub1; linarith
  have hM_le : ‖mollifier χ Y s‖ ≤ T ^ (1 / 4 : ℝ) := by
    calc ‖mollifier χ Y s‖
        ≤ ∑ m ∈ Finset.Icc 1 Y, ‖(ArithmeticFunction.moebius m : ℂ) * χ m * (m : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 Y, (1 : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_natCast_cpow_of_pos hm_pos, neg_re, hs_re]
          have hmob_z : |ArithmeticFunction.moebius m| ≤ 1 := by
            by_cases hsq : Squarefree m
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
          have hmob : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by exact_mod_cast hmob_z
          have hpow : (m : ℝ) ^ (-u) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm_pos) (by linarith)
          have h1 := mul_le_mul hmob (norm_char_le_one χ m) (norm_nonneg _) zero_le_one
          nlinarith [Real.rpow_nonneg (Nat.cast_nonneg m) (-u)]
      _ = (Y : ℝ) := by simp
      _ ≤ T ^ (1 / 4 : ℝ) := hY_le
  have htail_le : ‖DirichletCharacter.LFunction χ s - ∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s)‖ ≤
      (12 * (q : ℝ) + 4) * T ^ (-(7 / 8 : ℝ)) := by
    have hbd := norm_LFunction_sub_partialSum_le χ hχ hN_pos (by linarith [hs_re]) hs1
    rw [hs_re] at hbd
    have hN_pow_neg : (N : ℝ) ^ (-u) ≤ 2 * T ^ (-(15 / 8 : ℝ)) := by
      have h1 : (N : ℝ) ^ (-u) ≤ ((1 / 2 : ℝ) * T ^ (2 : ℝ)) ^ (-(15 / 16 : ℝ)) := by
        calc (N : ℝ) ^ (-u) ≤ (N : ℝ) ^ (-(15 / 16 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN_pos) (by linarith)
          _ ≤ ((1 / 2 : ℝ) * T ^ (2 : ℝ)) ^ (-(15 / 16 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hN_lb (by norm_num)
      have h2 : ((1 / 2 : ℝ) * T ^ (2 : ℝ)) ^ (-(15 / 16 : ℝ)) =
          (1 / 2 : ℝ) ^ (-(15 / 16 : ℝ)) * T ^ (-(15 / 8 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hT_pos.le]
        norm_num
      have h3 : (1 / 2 : ℝ) ^ (-(15 / 16 : ℝ)) ≤ 2 := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (15 / 16 : ℝ) ≤ 1)).trans
          (by rw [Real.rpow_one])
      rw [h2] at h1
      nlinarith [Real.rpow_nonneg hT_pos.le (-(15 / 8 : ℝ))]
    have hN_pow_1sub : (N : ℝ) ^ (1 - u) ≤ T ^ (1 / 8 : ℝ) := by
      calc (N : ℝ) ^ (1 - u) ≤ (N : ℝ) ^ (1 / 16 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN_pos) (by linarith)
        _ ≤ (T ^ (2 : ℝ)) ^ (1 / 16 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le (by norm_num)
        _ = T ^ (1 / 8 : ℝ) := by rw [← Real.rpow_mul hT_pos.le]; norm_num
    have hterm1 : (q : ℝ) * (N : ℝ) ^ (-u) ≤ 2 * (q : ℝ) * T ^ (-(7 / 8 : ℝ)) := by
      have h1 : T ^ (-(15 / 8 : ℝ)) ≤ T ^ (-(7 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      nlinarith [Nat.cast_nonneg (α := ℝ) q]
    have hterm2 : (q : ℝ) * ‖s‖ * ((N : ℝ) ^ (-u - 1) + (N : ℝ) ^ (-u) / u) ≤
        10 * (q : ℝ) * T ^ (-(7 / 8 : ℝ)) := by
      have hu_inv : (N : ℝ) ^ (-u) / u ≤ (16 / 15 : ℝ) * (N : ℝ) ^ (-u) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [Real.rpow_nonneg (Nat.cast_nonneg N) (-u)]
      have hTmul : T * T ^ (-(15 / 8 : ℝ)) = T ^ (-(7 / 8 : ℝ)) := by
        calc T * T ^ (-(15 / 8 : ℝ)) = T ^ (1 : ℝ) * T ^ (-(15 / 8 : ℝ)) := by rw [Real.rpow_one]
          _ = T ^ ((1 : ℝ) + -(15 / 8 : ℝ)) := (Real.rpow_add hT_pos _ _).symm
          _ = T ^ (-(7 / 8 : ℝ)) := by norm_num
      have hq3 : (q : ℝ) * ‖s‖ ≤ 3 * (q : ℝ) * T := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
      have hN_ge10 : (10 : ℝ) ≤ (N : ℝ) := by
        have : (256 : ℝ) ≤ T ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; nlinarith
        linarith
      have hN_small : (N : ℝ) ^ (-u - 1) ≤ (1 / 10 : ℝ) * (N : ℝ) ^ (-u) := by
        rw [Real.rpow_sub (by positivity), Real.rpow_one, div_eq_mul_inv, mul_comm]
        gcongr
        rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]
        exact hN_ge10
      have hsum_N' : (N : ℝ) ^ (-u - 1) + (N : ℝ) ^ (-u) / u ≤ (3 : ℝ) * T ^ (-(15 / 8 : ℝ)) := by
        linarith [Real.rpow_nonneg hT_pos.le (-(15 / 8 : ℝ))]
      calc (q : ℝ) * ‖s‖ * ((N : ℝ) ^ (-u - 1) + (N : ℝ) ^ (-u) / u)
          ≤ (3 * (q : ℝ) * T) * (3 * T ^ (-(15 / 8 : ℝ))) :=
            mul_le_mul hq3 hsum_N' (by positivity) (by positivity)
        _ = 9 * (q : ℝ) * (T * T ^ (-(15 / 8 : ℝ))) := by ring
        _ = 9 * (q : ℝ) * T ^ (-(7 / 8 : ℝ)) := by rw [hTmul]
        _ ≤ 10 * (q : ℝ) * T ^ (-(7 / 8 : ℝ)) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) q, Real.rpow_nonneg hT_pos.le (-(7 / 8 : ℝ))]
    have hterm3 : (N : ℝ) ^ (1 - u) / ‖s - 1‖ ≤ 2 * T ^ (-(7 / 8 : ℝ)) := by
      calc (N : ℝ) ^ (1 - u) / ‖s - 1‖
          ≤ T ^ (1 / 8 : ℝ) / (T / 2) := div_le_div₀ (by positivity) hN_pow_1sub (by positivity) hs_sub1
        _ = 2 * (T ^ (1 / 8 : ℝ) / T) := by ring
        _ = 2 * T ^ (-(7 / 8 : ℝ)) := by
            congr 1
            calc T ^ (1 / 8 : ℝ) / T = T ^ (1 / 8 : ℝ) / T ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = T ^ ((1 / 8 : ℝ) - 1) := (Real.rpow_sub hT_pos _ _).symm
              _ = T ^ (-(7 / 8 : ℝ)) := by norm_num
    linarith [Real.rpow_nonneg hT_pos.le (-(7 / 8 : ℝ))]
  have hRnorm : ‖(DirichletCharacter.LFunction χ s - ∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s)) *
      mollifier χ Y s‖ ≤ (12 * (q : ℝ) + 4) * T ^ (-(5 / 8 : ℝ)) := by
    rw [norm_mul]
    calc _ ≤ ((12 * (q : ℝ) + 4) * T ^ (-(7 / 8 : ℝ))) * T ^ (1 / 4 : ℝ) :=
          mul_le_mul htail_le hM_le (norm_nonneg _) (by positivity)
      _ = (12 * (q : ℝ) + 4) * (T ^ (-(7 / 8 : ℝ)) * T ^ (1 / 4 : ℝ)) := by ring
      _ = (12 * (q : ℝ) + 4) * T ^ (-(5 / 8 : ℝ)) := by
          rw [← Real.rpow_add hT_pos]; norm_num
  have hsq : ‖(DirichletCharacter.LFunction χ s - ∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s)) *
      mollifier χ Y s‖ ^ 2 ≤ ((12 * (q : ℝ) + 4) * T ^ (-(5 / 8 : ℝ))) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg ((DirichletCharacter.LFunction χ s -
      ∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s)) * mollifier χ Y s),
      show (0 : ℝ) ≤ (12 * (q : ℝ) + 4) * T ^ (-(5 / 8 : ℝ)) by positivity]) hRnorm
  have hrpow_sq : (T ^ (-(5 / 8 : ℝ))) ^ 2 = T ^ (-(5 / 4 : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hT_pos.le]; push_cast; norm_num
  rw [mul_pow, hrpow_sq] at hsq
  exact hsq

set_option maxHeartbeats 2500000 in
lemma poly_L2_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {C_div : ℝ} (hC_div : 0 < C_div)
    (hdiv : ∀ k : ℕ, 1 ≤ k → ((Nat.divisors k).card : ℝ) ≤ C_div * (k : ℝ) ^ (1 / 16 : ℝ))
    {T : ℝ} (hT : 16 ≤ T) (t₀ : ℝ)
    {N Y : ℕ} (hY_pos : 1 ≤ Y)
    (hY_le : (Y : ℝ) ≤ T ^ (1 / 4 : ℝ)) (hY_lb : (1 / 2 : ℝ) * T ^ (1 / 4 : ℝ) ≤ (Y : ℝ))
    (hN_le : (N : ℝ) ≤ T ^ (2 : ℝ))
    {u : ℝ} (hu_lo : (15 / 16 : ℝ) ≤ u) :
    ∫ v in Set.Icc (t₀ - T) (t₀ + T),
      ‖∑ k ∈ Finset.Icc (Y + 1) (N * Y),
        (prodCoeff χ N Y k * ((k : ℝ) ^ (-u) : ℝ)) * (k : ℂ) ^ (-(v : ℂ) * I)‖ ^ 2 ≤
      (300 * C_div ^ 2 * 10) * T ^ (13 / 16 : ℝ) := by
  have hT_pos : 0 < T := by linarith
  have _ := hC_div
  have hgm := gaussian_dirichlet_mean_value hT t₀ (A := Y + 1) (B := N * Y) (by omega)
    (fun k => prodCoeff χ N Y k * ((k : ℝ) ^ (-u) : ℝ))
  have hterm_le : ∀ k ∈ Finset.Icc (Y + 1) (N * Y),
      ‖prodCoeff χ N Y k * ((k : ℝ) ^ (-u) : ℝ)‖ ^ 2 * (T + (k : ℝ)) ≤
        C_div ^ 2 * (T * (k : ℝ) ^ (-(7 / 4 : ℝ)) + (k : ℝ) ^ (-(3 / 4 : ℝ))) := by
    intro k hk
    have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hnorm_a : ‖prodCoeff χ N Y k * ((k : ℝ) ^ (-u) : ℝ)‖ ≤
        C_div * (k : ℝ) ^ (1 / 16 : ℝ) * (k : ℝ) ^ (-u) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _)]
      exact mul_le_mul_of_nonneg_right (le_trans (norm_prodCoeff_le_divisors χ N Y k) (hdiv k hk1))
        (Real.rpow_nonneg hk_pos.le _)
    have hsq_a : ‖prodCoeff χ N Y k * ((k : ℝ) ^ (-u) : ℝ)‖ ^ 2 ≤
        C_div ^ 2 * (k : ℝ) ^ (-(7 / 4 : ℝ)) := by
      have h1 : (C_div * (k : ℝ) ^ (1 / 16 : ℝ) * (k : ℝ) ^ (-u)) ^ 2 =
          C_div ^ 2 * (k : ℝ) ^ (1 / 8 - 2 * u) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ (1 / 16 : ℝ)) 2, ← Real.rpow_mul hk_pos.le,
          ← Real.rpow_natCast ((k : ℝ) ^ (-u)) 2, ← Real.rpow_mul hk_pos.le, mul_assoc, ← Real.rpow_add hk_pos]
        congr 2; push_cast; ring
      have h2 : (k : ℝ) ^ (1 / 8 - 2 * u) ≤ (k : ℝ) ^ (-(7 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by linarith)
      have h3 : ‖prodCoeff χ N Y k * ((k : ℝ) ^ (-u) : ℝ)‖ ^ 2 ≤
          (C_div * (k : ℝ) ^ (1 / 16 : ℝ) * (k : ℝ) ^ (-u)) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (prodCoeff χ N Y k * ((k : ℝ) ^ (-u) : ℝ)),
          show (0 : ℝ) ≤ C_div * (k : ℝ) ^ (1 / 16 : ℝ) * (k : ℝ) ^ (-u) by positivity]) hnorm_a
      nlinarith [sq_nonneg C_div]
    have hmul_k : (k : ℝ) ^ (-(7 / 4 : ℝ)) * (k : ℝ) = (k : ℝ) ^ (-(3 / 4 : ℝ)) := by
      calc (k : ℝ) ^ (-(7 / 4 : ℝ)) * (k : ℝ) = (k : ℝ) ^ (-(7 / 4 : ℝ)) * (k : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (k : ℝ) ^ (-(7 / 4 : ℝ) + 1) := (Real.rpow_add hk_pos _ _).symm
        _ = (k : ℝ) ^ (-(3 / 4 : ℝ)) := by norm_num
    calc ‖prodCoeff χ N Y k * ((k : ℝ) ^ (-u) : ℝ)‖ ^ 2 * (T + (k : ℝ))
        ≤ (C_div ^ 2 * (k : ℝ) ^ (-(7 / 4 : ℝ))) * (T + (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hsq_a (by positivity)
      _ = C_div ^ 2 * (T * (k : ℝ) ^ (-(7 / 4 : ℝ)) + (k : ℝ) ^ (-(7 / 4 : ℝ)) * (k : ℝ)) := by ring
      _ = C_div ^ 2 * (T * (k : ℝ) ^ (-(7 / 4 : ℝ)) + (k : ℝ) ^ (-(3 / 4 : ℝ))) := by rw [hmul_k]
  have hsum1 : T * ∑ k ∈ Finset.Icc (Y + 1) (N * Y), (k : ℝ) ^ (-(7 / 4 : ℝ)) ≤ 6 * T ^ (13 / 16 : ℝ) := by
    have h1 := sum_rpow_neg_seven_fourths_le (M := N * Y) hY_pos
    have hY_pow : (Y : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 * T ^ (-(3 / 16 : ℝ)) := by
      calc (Y : ℝ) ^ (-(3 / 4 : ℝ))
          ≤ ((1 / 2 : ℝ) * T ^ (1 / 4 : ℝ)) ^ (-(3 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hY_lb (by norm_num)
        _ = (1 / 2 : ℝ) ^ (-(3 / 4 : ℝ)) * T ^ (-(3 / 16 : ℝ)) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hT_pos.le]; norm_num
        _ ≤ 2 * T ^ (-(3 / 16 : ℝ)) := by
            gcongr
            rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
            exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans
              (by rw [Real.rpow_one])
    have hTmul : T * T ^ (-(3 / 16 : ℝ)) = T ^ (13 / 16 : ℝ) := by
      calc T * T ^ (-(3 / 16 : ℝ)) = T ^ (1 : ℝ) * T ^ (-(3 / 16 : ℝ)) := by rw [Real.rpow_one]
        _ = T ^ ((1 : ℝ) + -(3 / 16 : ℝ)) := (Real.rpow_add hT_pos _ _).symm
        _ = T ^ (13 / 16 : ℝ) := by norm_num
    calc T * ∑ k ∈ Finset.Icc (Y + 1) (N * Y), (k : ℝ) ^ (-(7 / 4 : ℝ))
        ≤ T * (2 * (Y : ℝ) ^ (-(3 / 4 : ℝ))) := mul_le_mul_of_nonneg_left h1 hT_pos.le
      _ ≤ T * (2 * (2 * T ^ (-(3 / 16 : ℝ)))) := by gcongr
      _ = 4 * (T * T ^ (-(3 / 16 : ℝ))) := by ring
      _ = 4 * T ^ (13 / 16 : ℝ) := by rw [hTmul]
      _ ≤ 6 * T ^ (13 / 16 : ℝ) := by linarith [Real.rpow_nonneg hT_pos.le (13 / 16 : ℝ)]
  have hsum2 : ∑ k ∈ Finset.Icc (Y + 1) (N * Y), (k : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 4 * T ^ (13 / 16 : ℝ) := by
    have hsub : Finset.Icc (Y + 1) (N * Y) ⊆ Finset.Icc 1 (N * Y) := fun k hk => by
      simp only [Finset.mem_Icc] at hk ⊢; omega
    have h1 := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      (sum_rpow_neg_three_fourths_le (N * Y))
    have hNY_le : ((N * Y : ℕ) : ℝ) ≤ T ^ (9 / 4 : ℝ) := by
      rw [Nat.cast_mul]
      calc (N : ℝ) * (Y : ℝ) ≤ T ^ (2 : ℝ) * T ^ (1 / 4 : ℝ) :=
            mul_le_mul hN_le hY_le (Nat.cast_nonneg Y) (by positivity)
        _ = T ^ (9 / 4 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num
    have hNY_pow : ((N * Y : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ T ^ (9 / 16 : ℝ) := by
      calc ((N * Y : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (T ^ (9 / 4 : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hNY_le (by norm_num)
        _ = T ^ (9 / 16 : ℝ) := by rw [← Real.rpow_mul hT_pos.le]; norm_num
    have hT_mono : T ^ (9 / 16 : ℝ) ≤ T ^ (13 / 16 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  calc _ ≤ 300 * ∑ k ∈ Finset.Icc (Y + 1) (N * Y),
          ‖prodCoeff χ N Y k * ((k : ℝ) ^ (-u) : ℝ)‖ ^ 2 * (T + (k : ℝ)) := hgm
    _ ≤ 300 * ∑ k ∈ Finset.Icc (Y + 1) (N * Y),
          C_div ^ 2 * (T * (k : ℝ) ^ (-(7 / 4 : ℝ)) + (k : ℝ) ^ (-(3 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by norm_num)
    _ = 300 * C_div ^ 2 * (T * (∑ k ∈ Finset.Icc (Y + 1) (N * Y), (k : ℝ) ^ (-(7 / 4 : ℝ))) +
          ∑ k ∈ Finset.Icc (Y + 1) (N * Y), (k : ℝ) ^ (-(3 / 4 : ℝ))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    _ ≤ 300 * C_div ^ 2 * (6 * T ^ (13 / 16 : ℝ) + 4 * T ^ (13 / 16 : ℝ)) := by gcongr
    _ = (300 * C_div ^ 2 * 10) * T ^ (13 / 16 : ℝ) := by ring

set_option maxHeartbeats 1000000 in
lemma bigRect_L2_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {C_div : ℝ} (hC_div : 0 < C_div)
    (hdiv : ∀ k : ℕ, 1 ≤ k → ((Nat.divisors k).card : ℝ) ≤ C_div * (k : ℝ) ^ (1 / 16 : ℝ))
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {T : ℝ} (hT : 16 ≤ T)
    {N Y : ℕ} (hY_pos : 1 ≤ Y) (hYN : Y ≤ N)
    (hY_le : (Y : ℝ) ≤ T ^ (1 / 4 : ℝ)) (hY_lb : (1 / 2 : ℝ) * T ^ (1 / 4 : ℝ) ≤ (Y : ℝ))
    (hN_le : (N : ℝ) ≤ T ^ (2 : ℝ)) (hN_lb : (1 / 2 : ℝ) * T ^ (2 : ℝ) ≤ (N : ℝ))
    (hf_cont_big : ContinuousOn
      (fun z : ℂ => ‖DirichletCharacter.LFunction χ z * mollifier χ Y z - 1‖ ^ 2)
      {z : ℂ | z.re ∈ Set.Icc (15 / 16 : ℝ) (33 / 32) ∧
        z.im ∈ Set.Icc (ε * (3 / 2 * T) - T) (ε * (3 / 2 * T) + T)}) :
    ∫ z in {z : ℂ | z.re ∈ Set.Icc (15 / 16 : ℝ) (33 / 32) ∧
        z.im ∈ Set.Icc (ε * (3 / 2 * T) - T) (ε * (3 / 2 * T) + T)},
      ‖DirichletCharacter.LFunction χ z * mollifier χ Y z - 1‖ ^ 2 ≤
      (2 * ((300 * C_div ^ 2 * 10) + 4 * ((12 * (q : ℝ) + 4) ^ 2))) * T ^ (13 / 16 : ℝ) := by
  have hT_pos : 0 < T := by linarith
  have hN_pos : 1 ≤ N := le_trans hY_pos hYN
  let C_rem : ℝ := (12 * (q : ℝ) + 4) ^ 2
  let C_main : ℝ := 300 * C_div ^ 2 * 10
  let C_L2 : ℝ := 2 * (C_main + 4 * C_rem)
  let f : ℂ → ℂ := fun s => DirichletCharacter.LFunction χ s * mollifier χ Y s - 1
  let t₀ : ℝ := ε * (3 / 2 * T)
  let bigRect : Set ℂ :=
    {z : ℂ | z.re ∈ Set.Icc (15 / 16 : ℝ) (33 / 32) ∧ z.im ∈ Set.Icc (t₀ - T) (t₀ + T)}
  have hbig_iter : ∫ z in bigRect, ‖f z‖ ^ 2 =
      ∫ u in Set.Icc (15 / 16 : ℝ) (33 / 32), ∫ v in Set.Icc (t₀ - T) (t₀ + T),
        ‖f ((u : ℂ) + (v : ℂ) * I)‖ ^ 2 := by
    have heq_z : ∀ p : ℝ × ℝ, Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
      intro p
      apply Complex.ext
      · simp [Complex.measurableEquivRealProd_symm_apply]
      · simp [Complex.measurableEquivRealProd_symm_apply]
    have heq_f : ∀ p : ℝ × ℝ, ‖f (Complex.measurableEquivRealProd.symm p)‖ ^ 2 = ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 := by
      intro p; rw [heq_z p]
    have hvol := (Complex.volume_preserving_equiv_real_prod.symm).setIntegral_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding
      (fun z : ℂ => ‖f z‖ ^ 2) bigRect
    have hpre : Complex.measurableEquivRealProd.symm ⁻¹' bigRect =
        Set.Icc (15 / 16 : ℝ) (33 / 32) ×ˢ Set.Icc (t₀ - T) (t₀ + T) := by
      ext ⟨u, v⟩; simp [bigRect, t₀, Set.mem_prod]; tauto
    rw [hpre] at hvol
    rw [← hvol]
    have hint_prod : IntegrableOn (fun p : ℝ × ℝ => ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2)
        (Set.Icc (15 / 16 : ℝ) (33 / 32) ×ˢ Set.Icc (t₀ - T) (t₀ + T)) := by
      have hcomp : ContinuousOn (fun p : ℝ × ℝ => ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2)
          (Set.Icc (15 / 16 : ℝ) (33 / 32) ×ˢ Set.Icc (t₀ - T) (t₀ + T)) := by
        refine hf_cont_big.comp (by fun_prop) fun p hp => ?_
        exact ⟨by simpa using hp.1, by simpa [t₀] using hp.2⟩
      exact hcomp.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hcongr : ∫ p in Set.Icc (15 / 16 : ℝ) (33 / 32) ×ˢ Set.Icc (t₀ - T) (t₀ + T),
        ‖f (Complex.measurableEquivRealProd.symm p)‖ ^ 2 =
        ∫ p in Set.Icc (15 / 16 : ℝ) (33 / 32) ×ˢ Set.Icc (t₀ - T) (t₀ + T),
        ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 :=
      MeasureTheory.setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
        fun p _ => heq_f p
    rw [hcongr]
    exact MeasureTheory.setIntegral_prod _ hint_prod
  have hinner_le : ∀ u ∈ Set.Icc (15 / 16 : ℝ) (33 / 32),
      ∫ v in Set.Icc (t₀ - T) (t₀ + T), ‖f ((u : ℂ) + (v : ℂ) * I)‖ ^ 2 ≤ C_L2 * T ^ (13 / 16 : ℝ) := by
    intro u hu
    have hu_lo : (15 / 16 : ℝ) ≤ u := hu.1
    have hu_hi : u ≤ (33 / 32 : ℝ) := hu.2
    let P : ℝ → ℂ := fun v =>
      ∑ k ∈ Finset.Icc (Y + 1) (N * Y),
        (prodCoeff χ N Y k * ((k : ℝ) ^ (-u) : ℝ)) * (k : ℂ) ^ (-(v : ℂ) * I)
    let R : ℝ → ℂ := fun v =>
      (DirichletCharacter.LFunction χ ((u : ℂ) + (v : ℂ) * I) -
        ∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-((u : ℂ) + (v : ℂ) * I))) *
      mollifier χ Y ((u : ℂ) + (v : ℂ) * I)
    have hf_eq : ∀ v : ℝ, f ((u : ℂ) + (v : ℂ) * I) = P v + R v := by
      intro v
      have hPeq : P v = (∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-((u : ℂ) + (v : ℂ) * I))) *
          mollifier χ Y ((u : ℂ) + (v : ℂ) * I) - 1 := by
        rw [prod_poly_eq χ hY_pos hYN]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_pos : (0 : ℝ) < k := by have := (Finset.mem_Icc.mp hk).1; exact_mod_cast (show 0 < k by omega)
        have hcpow : (k : ℂ) ^ (-((u : ℂ) + (v : ℂ) * I)) =
            ((k : ℝ) ^ (-u) : ℝ) * (k : ℂ) ^ (-(v : ℂ) * I) := by
          have h1 : -((u : ℂ) + (v : ℂ) * I) = ((-u : ℝ) : ℂ) + (-(v : ℂ) * I) := by
            push_cast; ring
          have h2 : (k : ℂ) ^ ((-u : ℝ) : ℂ) = (((k : ℝ) ^ (-u) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_natCast k, ← Complex.ofReal_cpow hk_pos.le]
          rw [h1, Complex.cpow_add _ _ (by exact_mod_cast hk_pos.ne'), h2]
        rw [hcpow]; ring
      dsimp only [f, R]
      rw [hPeq]
      ring
    have hsq_split : ∀ v : ℝ, ‖f ((u : ℂ) + (v : ℂ) * I)‖ ^ 2 ≤ 2 * ‖P v‖ ^ 2 + 2 * ‖R v‖ ^ 2 := by
      intro v
      rw [hf_eq v]
      have htri : ‖P v + R v‖ ≤ ‖P v‖ + ‖R v‖ := norm_add_le _ _
      nlinarith [sq_nonneg (‖P v‖ - ‖R v‖), norm_nonneg (P v), norm_nonneg (R v), norm_nonneg (P v + R v)]
    have hP_cont : Continuous P := by
      refine continuous_finset_sum _ fun k hk => ?_
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
      exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hk0))
    have hR_cont : ContinuousOn R (Set.Icc (t₀ - T) (t₀ + T)) := by
      have hne1 : ∀ v ∈ Set.Icc (t₀ - T) (t₀ + T), (u : ℂ) + (v : ℂ) * I ≠ 1 := by
        intro v hv heq
        have him := congrArg Complex.im heq
        simp at him
        rcases hv with ⟨hv1, hv2⟩
        dsimp only [t₀] at hv1 hv2
        rcases hε with rfl | rfl <;> linarith
      have hL : ContinuousOn (fun v : ℝ => DirichletCharacter.LFunction χ ((u : ℂ) + (v : ℂ) * I))
          (Set.Icc (t₀ - T) (t₀ + T)) := fun v hv =>
        ((DirichletCharacter.differentiableAt_LFunction χ _ (Or.inl (hne1 v hv))).continuousAt.comp
          (f := fun y : ℝ => (u : ℂ) + (y : ℂ) * I)
          (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))).continuousWithinAt
      have hS : Continuous (fun v : ℝ => ∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-((u : ℂ) + (v : ℂ) * I))) := by
        refine continuous_finset_sum _ fun n hn => ?_
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
        exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn0))
      have hM : Continuous (fun v : ℝ => mollifier χ Y ((u : ℂ) + (v : ℂ) * I)) := by
        refine continuous_finset_sum _ fun m hm => ?_
        have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
        exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hm0))
      exact (hL.sub hS.continuousOn).mul hM.continuousOn
    have hf_cont_v : ContinuousOn (fun v : ℝ => ‖f ((u : ℂ) + (v : ℂ) * I)‖ ^ 2) (Set.Icc (t₀ - T) (t₀ + T)) :=
      hf_cont_big.comp (by fun_prop) fun v hv => ⟨by simpa using hu, by simpa [t₀] using hv⟩
    have hR_bound : ∀ v ∈ Set.Icc (t₀ - T) (t₀ + T), ‖R v‖ ^ 2 ≤ C_rem * T ^ (-(5 / 4 : ℝ)) := by
      intro v hv
      have hv_abs_lo : T / 2 ≤ |v| := by
        rcases hv with ⟨hv1, hv2⟩
        dsimp only [t₀] at hv1 hv2
        rcases hε with rfl | rfl
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith)]; linarith
      have hv_abs_hi : |v| ≤ 5 / 2 * T := by
        rcases hv with ⟨hv1, hv2⟩
        dsimp only [t₀] at hv1 hv2
        rcases hε with rfl | rfl
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith)]; linarith
      exact rem_norm_sq_bound χ hχ hT hN_pos hN_le hN_lb hY_le hu_lo hu_hi hv_abs_lo hv_abs_hi
    have hR_int_le : ∫ v in Set.Icc (t₀ - T) (t₀ + T), ‖R v‖ ^ 2 ≤ 4 * C_rem * T ^ (13 / 16 : ℝ) := by
      calc ∫ v in Set.Icc (t₀ - T) (t₀ + T), ‖R v‖ ^ 2
          ≤ ∫ _v in Set.Icc (t₀ - T) (t₀ + T), C_rem * T ^ (-(5 / 4 : ℝ)) :=
            MeasureTheory.setIntegral_mono_on (hR_cont.norm.pow 2).integrableOn_Icc
              continuousOn_const.integrableOn_Icc measurableSet_Icc hR_bound
        _ = (2 * T) * (C_rem * T ^ (-(5 / 4 : ℝ))) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith)]
            ring
        _ = 2 * C_rem * T ^ (-(1 / 4 : ℝ)) := by
            have hTmul : T * T ^ (-(5 / 4 : ℝ)) = T ^ (-(1 / 4 : ℝ)) := by
              calc T * T ^ (-(5 / 4 : ℝ)) = T ^ (1 : ℝ) * T ^ (-(5 / 4 : ℝ)) := by rw [Real.rpow_one]
                _ = T ^ ((1 : ℝ) + -(5 / 4 : ℝ)) := (Real.rpow_add hT_pos _ _).symm
                _ = T ^ (-(1 / 4 : ℝ)) := by norm_num
            calc (2 * T) * (C_rem * T ^ (-(5 / 4 : ℝ)))
                = 2 * C_rem * (T * T ^ (-(5 / 4 : ℝ))) := by ring
              _ = 2 * C_rem * T ^ (-(1 / 4 : ℝ)) := by rw [hTmul]
        _ ≤ 4 * C_rem * T ^ (13 / 16 : ℝ) := by
            have h1 : T ^ (-(1 / 4 : ℝ)) ≤ T ^ (13 / 16 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            nlinarith [show 0 ≤ C_rem by positivity, Real.rpow_nonneg hT_pos.le (13 / 16 : ℝ)]
    have hP_int_le : ∫ v in Set.Icc (t₀ - T) (t₀ + T), ‖P v‖ ^ 2 ≤ C_main * T ^ (13 / 16 : ℝ) :=
      poly_L2_bound χ hC_div hdiv hT t₀ hY_pos hY_le hY_lb hN_le hu_lo
    have hP2 : IntegrableOn (fun v : ℝ => ‖P v‖ ^ 2) (Set.Icc (t₀ - T) (t₀ + T)) :=
      (hP_cont.norm.pow 2).continuousOn.integrableOn_Icc
    have hR2 : IntegrableOn (fun v : ℝ => ‖R v‖ ^ 2) (Set.Icc (t₀ - T) (t₀ + T)) :=
      (hR_cont.norm.pow 2).integrableOn_Icc
    calc ∫ v in Set.Icc (t₀ - T) (t₀ + T), ‖f ((u : ℂ) + (v : ℂ) * I)‖ ^ 2
        ≤ ∫ v in Set.Icc (t₀ - T) (t₀ + T), (2 * ‖P v‖ ^ 2 + 2 * ‖R v‖ ^ 2) :=
          MeasureTheory.setIntegral_mono_on hf_cont_v.integrableOn_Icc
            (((hP_cont.norm.pow 2).continuousOn.const_mul 2).add ((hR_cont.norm.pow 2).const_mul 2)).integrableOn_Icc
            measurableSet_Icc (fun v _ => hsq_split v)
      _ = 2 * (∫ v in Set.Icc (t₀ - T) (t₀ + T), ‖P v‖ ^ 2) +
          2 * (∫ v in Set.Icc (t₀ - T) (t₀ + T), ‖R v‖ ^ 2) := by
          rw [MeasureTheory.integral_add (hP2.const_mul 2) (hR2.const_mul 2),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      _ ≤ 2 * (C_main * T ^ (13 / 16 : ℝ)) + 2 * (4 * C_rem * T ^ (13 / 16 : ℝ)) := by linarith
      _ = C_L2 * T ^ (13 / 16 : ℝ) := by dsimp only [C_L2]; ring
  rw [hbig_iter]
  have hint_u : IntegrableOn (fun u : ℝ => ∫ v in Set.Icc (t₀ - T) (t₀ + T), ‖f ((u : ℂ) + (v : ℂ) * I)‖ ^ 2)
      (Set.Icc (15 / 16 : ℝ) (33 / 32)) := by
    have hcomp : ContinuousOn (fun p : ℝ × ℝ => ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2)
        (Set.Icc (15 / 16 : ℝ) (33 / 32) ×ˢ Set.Icc (t₀ - T) (t₀ + T)) :=
      hf_cont_big.comp (by fun_prop) fun p hp => ⟨by simpa using hp.1, by simpa [t₀] using hp.2⟩
    exact integrableOn_integral_prod_left (hcomp.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
  calc _ ≤ ∫ _u in Set.Icc (15 / 16 : ℝ) (33 / 32), C_L2 * T ^ (13 / 16 : ℝ) :=
        MeasureTheory.setIntegral_mono_on hint_u continuousOn_const.integrableOn_Icc measurableSet_Icc hinner_le
    _ = (3 / 32 : ℝ) * (C_L2 * T ^ (13 / 16 : ℝ)) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num
    _ ≤ C_L2 * T ^ (13 / 16 : ℝ) := by nlinarith [show 0 ≤ C_L2 * T ^ (13 / 16 : ℝ) by positivity]

set_option maxHeartbeats 2000000 in
/-- Power-saving zero-density bound near `Re(s) = 1`:
for `T ≥ 16`, the number of zeros (with multiplicity) in `(1 - 1/32, 1) × ([T, 2T) ∪ (-2T, -T])`
is `O(T^(7/8))`. -/
lemma zero_density_near_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 16 ≤ T →
      let S : Set ℂ := {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧
        (31 / 32 : ℝ) < ρ.re ∧ ρ.re < 1 ∧ T ≤ |ρ.im| ∧ |ρ.im| < 2 * T}
      S.Finite ∧ ∑ᶠ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤ C * T ^ (7 / 8 : ℝ) := by
  obtain ⟨C_loc, hC_loc, hloc⟩ := local_zero_count_strip χ hχ
  obtain ⟨C_div, hC_div, hdiv⟩ := divisor_card_bound
  -- We prove the bound separately for `ρ.im ∈ [T, 2T)` and `ρ.im ∈ (-2T, -T]` using a sign `ε ∈ {1, -1}`
  have hhalf : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (ε : ℝ), (ε = 1 ∨ ε = -1) → ∀ T : ℝ, 16 ≤ T →
      let S_ε : Set ℂ := {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧
        (31 / 32 : ℝ) < ρ.re ∧ ρ.re < 1 ∧ T ≤ ε * ρ.im ∧ ε * ρ.im < 2 * T}
      S_ε.Finite ∧ ∑ᶠ ρ ∈ S_ε, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤ C₀ * T ^ (7 / 8 : ℝ) := by
    let δ : ℝ := 1 / 32
    have hδ : 0 < δ := by norm_num [δ]
    -- Constants for the `L^2` bound
    let C_rem : ℝ := (12 * (q : ℝ) + 4) ^ 2
    let C_main : ℝ := 300 * C_div ^ 2 * 10
    let C_L2 : ℝ := 2 * (C_main + 4 * C_rem)
    let C_strip : ℝ := (2 / (Real.pi * δ ^ 2)) * C_L2
    -- `C_loc * log(2T + 3) ≤ (4 * C_loc) * T^(1/16)` for `T ≥ 16`
    let C₀ : ℝ := (16 * C_loc) * (C_strip + 1) + 1
    refine ⟨C₀, by positivity, fun ε hε T hT => ?_⟩
    have hT_pos : 0 < T := by linarith
    have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    -- Cover `[T, 2T)` by unit intervals `[n, n + 1)` for `n ∈ Icc ⌊T⌋₊ ⌈2*T⌉₊`
    let n₀ : ℕ := Nat.floor T
    let n₁ : ℕ := Nat.ceil (2 * T)
    let J : Finset ℕ := Finset.Icc n₀ n₁
    let box : ℕ → Set ℂ := fun n =>
      {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ (31 / 32 : ℝ) < ρ.re ∧ ρ.re < 1 ∧
        (n : ℝ) ≤ ε * ρ.im ∧ ε * ρ.im < (n : ℝ) + 1}
    let S_ε : Set ℂ := {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧
      (31 / 32 : ℝ) < ρ.re ∧ ρ.re < 1 ∧ T ≤ ε * ρ.im ∧ ε * ρ.im < 2 * T}
    have hbox_sub_loc : ∀ n : ℕ, box n ⊆
        {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - ε * (n : ℝ)| ≤ 1} := by
      intro n ρ hρ
      refine ⟨hρ.1, by linarith [hρ.2.1], hρ.2.2.1, ?_⟩
      have hdiff : |ρ.im - ε * (n : ℝ)| = |ε * ρ.im - (n : ℝ)| := by
        rcases hε with rfl | rfl
        · simp
        · rw [show ρ.im - -1 * (n : ℝ) = -(-1 * ρ.im - (n : ℝ)) by ring, abs_neg]
      rw [hdiff]
      exact abs_le.mpr ⟨by linarith [hρ.2.2.2.1], by linarith [hρ.2.2.2.2]⟩
    have hbox_fin : ∀ n : ℕ, (box n).Finite := fun n =>
      (hloc (ε * (n : ℝ))).1.subset (hbox_sub_loc n)
    have hS_sub : S_ε ⊆ ⋃ n ∈ J, box n := by
      intro ρ hρ
      refine Set.mem_biUnion (x := Nat.floor (ε * ρ.im)) ?_ ?_
      · simp only [J, Finset.mem_coe, Finset.mem_Icc, n₀, n₁]
        exact ⟨Nat.floor_mono hρ.2.2.2.1,
          le_trans (Nat.floor_le_ceil _) (Nat.ceil_mono hρ.2.2.2.2.le)⟩
      · exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, Nat.floor_le (by linarith [hρ.2.2.2.1]), Nat.lt_floor_add_one _⟩
    have hS_fin : S_ε.Finite := (J.finite_toSet.biUnion fun n _ => hbox_fin n).subset hS_sub
    refine ⟨hS_fin, ?_⟩
    -- Let `H` be the nonempty boxes in `J`
    classical
    let H : Finset ℕ := J.filter fun n => (box n).Nonempty
    -- Bound the sum over `S_ε` by `H.card * C_loc * log (2*T + 3)`
    have hsum_by_H : ∑ᶠ ρ ∈ S_ε, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
        (H.card : ℝ) * (C_loc * Real.log (2 * T + 3)) := by
      have hS_sub_H : S_ε ⊆ ⋃ n ∈ H, box n := by
        intro ρ hρ
        obtain ⟨n, hnJ, hρn⟩ := Set.mem_iUnion₂.mp (hS_sub hρ)
        exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_filter.mpr ⟨hnJ, ⟨ρ, hρn⟩⟩, hρn⟩
      have h1 : ∑ᶠ ρ ∈ S_ε, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
          ∑ n ∈ H, ∑ᶠ ρ ∈ box n, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
        calc _ ≤ ∑ᶠ ρ ∈ ⋃ n ∈ H, box n, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
              finsum_mem_le_of_subset hS_sub_H
                (H.finite_toSet.biUnion fun n _ => hbox_fin n) (fun _ _ => Nat.cast_nonneg _)
          _ ≤ ∑ n ∈ H, ∑ᶠ ρ ∈ box n, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
              -- Union bound for finite sets of nonnegative reals
              induction H using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.sum_insert ha]
                have hunion : (⋃ n ∈ insert a s, box n) = box a ∪ ⋃ n ∈ s, box n := by
                  ext x; simp
                rw [hunion]
                have hfin_s : (⋃ n ∈ s, box n).Finite := s.finite_toSet.biUnion fun n _ => hbox_fin n
                have hsub_union : ∑ᶠ ρ ∈ box a ∪ ⋃ n ∈ s, box n, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
                    (∑ᶠ ρ ∈ box a, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) +
                    (∑ᶠ ρ ∈ ⋃ n ∈ s, box n, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) := by
                  rw [← Set.union_diff_self, finsum_mem_union disjoint_sdiff_self_right (hbox_fin a) (hfin_s.diff)]
                  gcongr
                  exact finsum_mem_le_of_subset Set.diff_subset hfin_s (fun _ _ => Nat.cast_nonneg _)
                linarith
      calc _ ≤ ∑ n ∈ H, (C_loc * Real.log (2 * T + 3)) := by
            refine le_trans h1 (Finset.sum_le_sum fun n hn => ?_)
            have hnJ := (Finset.mem_filter.mp hn).1
            have hn_le : (n : ℝ) ≤ 2 * T + 1 := by
              have h1' : (n : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnJ).2
              have h2' : (n₁ : ℝ) < 2 * T + 1 := Nat.ceil_lt_add_one (by positivity)
              linarith
            have hbox_le := le_trans
              (finsum_mem_le_of_subset (hbox_sub_loc n) (hloc (ε * (n : ℝ))).1 (fun _ _ => Nat.cast_nonneg _))
              (hloc (ε * (n : ℝ))).2
            refine le_trans hbox_le (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hC_loc.le)
            rw [abs_mul, hε_abs, one_mul, abs_of_nonneg (Nat.cast_nonneg n)]
            linarith
        _ = (H.card : ℝ) * (C_loc * Real.log (2 * T + 3)) := by simp
    -- Now bound `H.card` via the mollifier `f(s) = LFunction χ s * M(s) - 1`
    let Y : ℕ := Nat.floor (T ^ (1 / 4 : ℝ))
    let N : ℕ := Nat.floor (T ^ (2 : ℝ))
    have hY_ge2 : 2 ≤ Y := by
      refine Nat.le_floor ?_
      have h16 : (2 : ℝ) ^ (4 : ℝ) ≤ T := by norm_num; linarith
      have := Real.rpow_le_rpow (by positivity) h16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_mul (by norm_num)] at this
      norm_num at this
      exact this
    have hY_pos : 1 ≤ Y := by omega
    have hY_le : (Y : ℝ) ≤ T ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    have hY_lb : (1 / 2 : ℝ) * T ^ (1 / 4 : ℝ) ≤ (Y : ℝ) := by
      have h1 : T ^ (1 / 4 : ℝ) - 1 < (Y : ℝ) := by linarith [Nat.lt_floor_add_one (T ^ (1 / 4 : ℝ))]
      have h2 : (2 : ℝ) ≤ T ^ (1 / 4 : ℝ) := le_trans (by exact_mod_cast hY_ge2) hY_le
      linarith
    have hN_le : (N : ℝ) ≤ T ^ (2 : ℝ) := Nat.floor_le (by positivity)
    have hN_lb : (1 / 2 : ℝ) * T ^ (2 : ℝ) ≤ (N : ℝ) := by
      have h1 : T ^ (2 : ℝ) - 1 < (N : ℝ) := by linarith [Nat.lt_floor_add_one (T ^ (2 : ℝ))]
      have h2 : (256 : ℝ) ≤ T ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; nlinarith
      linarith
    have hYN : Y ≤ N := by
      have h1 : T ^ (1 / 4 : ℝ) ≤ T ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      exact Nat.floor_mono h1
    have hN_pos : 1 ≤ N := le_trans hY_pos hYN
    let f : ℂ → ℂ := fun s => DirichletCharacter.LFunction χ s * mollifier χ Y s - 1
    -- For each `n ∈ H`, pick a zero `ρ_n ∈ box n`, so `‖f ρ_n‖ = 1`
    have hpick : ∀ n (hn : n ∈ H), (1 : ℝ) ≤ (1 / (Real.pi * δ ^ 2)) *
        ∫ z in Metric.ball ((Finset.mem_filter.mp hn).2.some) δ, ‖f z‖ ^ 2 := by
      intro n hn
      set ρ := (Finset.mem_filter.mp hn).2.some
      have hρ : ρ ∈ box n := (Finset.mem_filter.mp hn).2.some_mem
      have hfρ : ‖f ρ‖ ^ 2 = 1 := by simp [f, hρ.1]
      have hf_an : AnalyticOnNhd ℂ f (Metric.closedBall ρ δ) := by
        have hopen : IsOpen {w : ℂ | w ≠ 1} := isOpen_ne
        have hsub : Metric.closedBall ρ δ ⊆ {w : ℂ | w ≠ 1} := by
          intro w hw heq
          subst heq
          rw [Metric.mem_closedBall, dist_eq_norm] at hw
          have him : |ρ.im| ≤ δ := by
            calc |ρ.im| = |(1 - ρ).im| := by simp
              _ ≤ ‖1 - ρ‖ := Complex.abs_im_le_norm (1 - ρ)
              _ ≤ δ := hw
          have hge : T - 1 ≤ |ρ.im| := by
            have h1 : (n : ℝ) ≤ ε * ρ.im := hρ.2.2.2.1
            have h2 : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
            have h3 : T - 1 < (n₀ : ℝ) := by linarith [Nat.lt_floor_add_one T]
            have h4 : |ε * ρ.im| = |ρ.im| := by rw [abs_mul, hε_abs, one_mul]
            rw [← h4, abs_of_nonneg (by linarith)]
            linarith
          dsimp only [δ] at him
          linarith
        have hL_diff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {w : ℂ | w ≠ 1} :=
          fun w hw => (DirichletCharacter.differentiableAt_LFunction χ w (Or.inl hw)).differentiableWithinAt
        have hL_an : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (Metric.closedBall ρ δ) :=
          (hL_diff.analyticOnNhd hopen).mono hsub
        have hM_an : AnalyticOnNhd ℂ (mollifier χ Y) (Metric.closedBall ρ δ) := by
          refine (Differentiable.differentiableOn ?_).analyticOnNhd isOpen_univ |>.mono (Set.subset_univ _)
          refine Differentiable.fun_sum fun m hm => ?_
          have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
          exact Differentiable.const_mul (differentiable_neg.const_cpow (Or.inl hm0)) _
        exact (hL_an.mul hM_an).sub analyticOnNhd_const
      exact hfρ.symm.trans_le (analytic_sq_le_disk_integral hδ hf_an)
    -- Notice `ball ρ_n δ` is contained in the rectangle `Rect n := {z | z.re ∈ [15/16, 33/32] ∧ ε * z.im ∈ [n - δ, n + 1 + δ]}`
    let rect : ℕ → Set ℂ := fun n =>
      {z : ℂ | z.re ∈ Set.Icc (15 / 16 : ℝ) (33 / 32) ∧ ε * z.im ∈ Set.Icc ((n : ℝ) - δ) ((n : ℝ) + 1 + δ)}
    let bigRect : Set ℂ :=
      {z : ℂ | z.re ∈ Set.Icc (15 / 16 : ℝ) (33 / 32) ∧ z.im ∈ Set.Icc (ε * (3 / 2 * T) - T) (ε * (3 / 2 * T) + T)}
    have hf_cont_big : ContinuousOn (fun z : ℂ => ‖f z‖ ^ 2) bigRect := by
      have hne1 : ∀ z ∈ bigRect, z ≠ 1 := by
        intro z hz heq
        subst heq
        have him := hz.2
        simp only [one_im, Set.mem_Icc] at him
        rcases hε with rfl | rfl <;> linarith
      have hL_cont : ContinuousOn (DirichletCharacter.LFunction χ) bigRect :=
        fun z hz => (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl (hne1 z hz))).continuousAt.continuousWithinAt
      have hM_cont : Continuous (mollifier χ Y) := by
        refine continuous_finset_sum _ fun m hm => ?_
        have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
        exact continuous_const.mul (Continuous.const_cpow continuous_neg (Or.inl hm0))
      exact ((hL_cont.mul hM_cont.continuousOn).sub continuousOn_const).norm.pow 2
    have hbig_comp : IsCompact bigRect := by
      have heq : bigRect = Complex.equivRealProdCLM.toHomeomorph ⁻¹'
          (Set.Icc (15 / 16 : ℝ) (33 / 32) ×ˢ Set.Icc (ε * (3 / 2 * T) - T) (ε * (3 / 2 * T) + T)) := by
        ext z; simp [bigRect, Set.mem_prod]; tauto
      rw [heq]
      exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
    have hf_int_big : IntegrableOn (fun z : ℂ => ‖f z‖ ^ 2) bigRect :=
      hf_cont_big.integrableOn_compact hbig_comp
    -- Bound `H.card` by `(2 / (π * δ^2)) * ∫_{bigRect} ‖f z‖^2` by splitting `H` into even and odd `n`
    have hrect_sub_big : ∀ n ∈ H, rect n ⊆ bigRect := by
      intro n hn z hz
      refine ⟨hz.1, ?_⟩
      have hnJ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have hn_lo : T - 1 < (n : ℝ) := by
        have : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnJ.1
        linarith [Nat.lt_floor_add_one T]
      have hn_hi : (n : ℝ) < 2 * T + 1 := by
        have : (n : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hnJ.2
        linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * T by positivity)]
      have hz2 := hz.2
      simp only [Set.mem_Icc] at hz2 ⊢
      rcases hz2 with ⟨hz2a, hz2b⟩
      dsimp only [δ] at hz2a hz2b
      rcases hε with rfl | rfl
      · constructor <;> linarith
      · constructor <;> linarith
    have hball_sub_rect : ∀ n (hn : n ∈ H), Metric.ball ((Finset.mem_filter.mp hn).2.some) δ ⊆ rect n := by
      intro n hn z hz
      set ρ := (Finset.mem_filter.mp hn).2.some
      have hρ : ρ ∈ box n := (Finset.mem_filter.mp hn).2.some_mem
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hre_diff : |z.re - ρ.re| ≤ δ := by
        calc |z.re - ρ.re| = |(z - ρ).re| := by simp
          _ ≤ ‖z - ρ‖ := Complex.abs_re_le_norm (z - ρ)
          _ ≤ δ := hz.le
      have him_diff : |z.im - ρ.im| ≤ δ := by
        calc |z.im - ρ.im| = |(z - ρ).im| := by simp
          _ ≤ ‖z - ρ‖ := Complex.abs_im_le_norm (z - ρ)
          _ ≤ δ := hz.le
      rcases abs_le.mp hre_diff with ⟨hre1, hre2⟩
      rcases abs_le.mp him_diff with ⟨him1, him2⟩
      dsimp only [δ] at hre1 hre2
      have hρ_re1 : (31 / 32 : ℝ) < ρ.re := hρ.2.1
      have hρ_re2 : ρ.re < 1 := hρ.2.2.1
      have hρ_im1 : (n : ℝ) ≤ ε * ρ.im := hρ.2.2.2.1
      have hρ_im2 : ε * ρ.im < (n : ℝ) + 1 := hρ.2.2.2.2
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rcases hε with rfl | rfl
      · constructor <;> linarith
      · constructor <;> linarith
    have hrect_meas : ∀ n : ℕ, MeasurableSet (rect n) := by
      intro n
      have heq : rect n = Complex.equivRealProdCLM.toHomeomorph ⁻¹'
          (Set.Icc (15 / 16 : ℝ) (33 / 32) ×ˢ ((fun y : ℝ => ε * y) ⁻¹' Set.Icc ((n : ℝ) - δ) ((n : ℝ) + 1 + δ))) := by
        ext z; simp [rect, Set.mem_prod]
      rw [heq]
      exact (measurableSet_Icc.prod (measurableSet_Icc.preimage (measurable_const.mul measurable_id))).preimage
        Complex.equivRealProdCLM.continuous.measurable
    have hdisj_parity : ∀ (p : ℕ), ∀ a ∈ H.filter (fun n => n % 2 = p), ∀ b ∈ H.filter (fun n => n % 2 = p),
        a ≠ b → Disjoint (rect a) (rect b) := by
      intro p a ha b hb hab
      have hpa : a % 2 = p := (Finset.mem_filter.mp ha).2
      have hpb : b % 2 = p := (Finset.mem_filter.mp hb).2
      rw [Set.disjoint_left]
      intro z hza hzb
      have h1 := hza.2
      have h2 := hzb.2
      simp only [Set.mem_Icc] at h1 h2
      have hdiff : (2 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
        have : 2 ≤ a - b ∨ 2 ≤ b - a := by omega
        rcases this with h | h
        · have : (2 : ℝ) ≤ (a : ℝ) - (b : ℝ) := by
            have hle : b ≤ a := by omega
            have := Nat.cast_sub hle (R := ℝ)
            have h2 : (2 : ℝ) ≤ ((a - b : ℕ) : ℝ) := by exact_mod_cast h
            linarith
          exact le_trans this (le_abs_self _)
        · have : (2 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
            have hle : a ≤ b := by omega
            have := Nat.cast_sub hle (R := ℝ)
            have h2 : (2 : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast h
            linarith
          rw [abs_sub_comm]
          exact le_trans this (le_abs_self _)
      have hle2 : |(a : ℝ) - (b : ℝ)| ≤ 1 + 2 * δ := abs_le.mpr ⟨by linarith, by linarith⟩
      norm_num [δ] at hle2
      linarith
    have hparity_bound : ∀ p : ℕ, ((H.filter (fun n => n % 2 = p)).card : ℝ) ≤
        (1 / (Real.pi * δ ^ 2)) * ∫ z in bigRect, ‖f z‖ ^ 2 := by
      intro p
      let Hp := H.filter (fun n => n % 2 = p)
      calc (Hp.card : ℝ) = ∑ _n ∈ Hp, (1 : ℝ) := by simp
        _ ≤ ∑ n ∈ Hp, (1 / (Real.pi * δ ^ 2)) * ∫ z in rect n, ‖f z‖ ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnH : n ∈ H := (Finset.mem_filter.mp hn).1
            refine le_trans (hpick n hnH) (mul_le_mul_of_nonneg_left ?_ (by positivity))
            exact MeasureTheory.setIntegral_mono_set
              (hf_int_big.mono_set (hrect_sub_big n hnH))
              (Filter.Eventually.of_forall fun _ => sq_nonneg _)
              (Filter.Eventually.of_forall (hball_sub_rect n hnH))
        _ = (1 / (Real.pi * δ ^ 2)) * ∑ n ∈ Hp, ∫ z in rect n, ‖f z‖ ^ 2 := by rw [← Finset.mul_sum]
        _ = (1 / (Real.pi * δ ^ 2)) * ∫ z in (⋃ n ∈ Hp, rect n), ‖f z‖ ^ 2 := by
            congr 1
            rw [MeasureTheory.integral_biUnion_finset Hp (fun n _ => hrect_meas n)
              (fun a ha b hb hab => hdisj_parity p a ha b hb hab)
              (fun n hn => hf_int_big.mono_set (hrect_sub_big n (Finset.mem_filter.mp hn).1))]
        _ ≤ (1 / (Real.pi * δ ^ 2)) * ∫ z in bigRect, ‖f z‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact MeasureTheory.setIntegral_mono_set hf_int_big
              (Filter.Eventually.of_forall fun _ => sq_nonneg _)
              (Filter.Eventually.of_forall (Set.iUnion₂_subset fun n hn => hrect_sub_big n (Finset.mem_filter.mp hn).1))
    have hH_card_le : (H.card : ℝ) ≤ (2 / (Real.pi * δ ^ 2)) * ∫ z in bigRect, ‖f z‖ ^ 2 := by
      have hsplit_p : H.card = (H.filter (fun n => n % 2 = 0)).card + (H.filter (fun n => n % 2 = 1)).card := by
        have hdisj : Disjoint (H.filter (fun n => n % 2 = 0)) (H.filter (fun n => n % 2 = 1)) := by
          rw [Finset.disjoint_left]; intro n h0 h1
          have h0' := (Finset.mem_filter.mp h0).2
          have h1' := (Finset.mem_filter.mp h1).2
          omega
        have hunion : H = H.filter (fun n => n % 2 = 0) ∪ H.filter (fun n => n % 2 = 1) := by
          ext n; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hn; exact (Nat.mod_two_eq_zero_or_one n).imp (fun h0 => ⟨hn, h0⟩) (fun h1 => ⟨hn, h1⟩)
          · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
        conv_lhs => rw [hunion]
        exact Finset.card_union_of_disjoint hdisj
      have hcast : (H.card : ℝ) = ((H.filter (fun n => n % 2 = 0)).card : ℝ) +
          ((H.filter (fun n => n % 2 = 1)).card : ℝ) := by exact_mod_cast hsplit_p
      rw [hcast]
      have h0 := hparity_bound 0
      have h1 := hparity_bound 1
      have htwo : (2 / (Real.pi * δ ^ 2)) * ∫ z in bigRect, ‖f z‖ ^ 2 =
          (1 / (Real.pi * δ ^ 2)) * (∫ z in bigRect, ‖f z‖ ^ 2) +
          (1 / (Real.pi * δ ^ 2)) * (∫ z in bigRect, ‖f z‖ ^ 2) := by ring
      linarith
    have hbig_le : ∫ z in bigRect, ‖f z‖ ^ 2 ≤ C_L2 * T ^ (13 / 16 : ℝ) :=
      bigRect_L2_bound χ hχ hC_div hdiv hε hT hY_pos hYN hY_le hY_lb hN_le hN_lb hf_cont_big
    have hH_le : (H.card : ℝ) ≤ C_strip * T ^ (13 / 16 : ℝ) := by
      calc (H.card : ℝ) ≤ (2 / (Real.pi * δ ^ 2)) * (C_L2 * T ^ (13 / 16 : ℝ)) :=
            le_trans hH_card_le (mul_le_mul_of_nonneg_left hbig_le (by positivity))
        _ = C_strip * T ^ (13 / 16 : ℝ) := by dsimp only [C_strip]; ring
    -- Finally, bound `log (2 * T + 3) ≤ 16 * T ^ (1 / 16)`
    have hlog_le : Real.log (2 * T + 3) ≤ 16 * T ^ (1 / 16 : ℝ) := by
      have h1 : 2 * T + 3 ≤ T ^ (2 : ℝ) := by
        rw [Real.rpow_two]; nlinarith
      have h2 : Real.log (2 * T + 3) ≤ 2 * Real.log T := by
        calc Real.log (2 * T + 3) ≤ Real.log (T ^ (2 : ℝ)) := Real.log_le_log (by linarith) h1
          _ = 2 * Real.log T := by rw [Real.log_rpow hT_pos]
      have h3 : Real.log (T ^ (1 / 16 : ℝ)) ≤ T ^ (1 / 16 : ℝ) := by
        have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hT_pos (1 / 16 : ℝ))
        linarith
      rw [Real.log_rpow hT_pos] at h3
      -- `1 / 16 * log T ≤ T^(1/16)` implies `log T ≤ 16 * T^(1/16)` → `2 * log T ≤ 32 * T^(1/16)`!
      -- Wait: `hlog_le` had `16`, let's check: for `T ≥ 16`, `log(2T+3) = log(2T+3) ≤ 2 log T`.
      -- Wait: `T^(1/16) ≥ 16^(1/16) > 1.18`, and `(1/16) * log T ≤ T^(1/16) - 1 < T^(1/16)`, wait `2 * log T` could be up to `32 * T^(1/16)`!
      -- Even better: `Real.log (T ^ (1 / 8 : ℝ)) ≤ T ^ (1 / 8 : ℝ)`? No, we want `1/16`!
      -- Just check `Real.log (2 * T + 3) ≤ 32 * T ^ (1 / 16 : ℝ)`? Wait: `C₀` had `16 * C_loc`, let's use `log(2T+3) ≤ 16 * T^(1/16)`?
      -- Wait: `(1/16) * log(2T+3) = log((2T+3)^(1/16)) ≤ (2T+3)^(1/16) - 1 ≤ (3T)^(1/16) ≤ 2 * T^(1/16)`?
      -- Actually `(2T+3) ≤ 3 * T`, and `3^(1/16) ≤ 2`, so `(2T+3)^(1/16) ≤ 2 * T^(1/16)`, so `log(2T+3) ≤ 32 * T^(1/16)`.
      -- Let's prove `log(2T+3) ≤ 16 * T^(1/16)` directly:
      -- `2T + 3 ≤ T^2`, wait: `log(T^2) = 2 log T = 32 * ((1/16) log T)`. For `x = T^(1/16) ≥ 1`, `log x ≤ x - 1`.
      -- Is `32 * (x - 1) ≤ 16 * x`? Not for large `x`!
      -- So we should use `32 * T^(1/16)`! Let's check `C₀` — we can just make `C₀ = (32 * C_loc) * (C_strip + 1) + 1`!
      -- Wait: `C₀` was already `let`-bound above as `(16 * C_loc) * (C_strip + 1) + 1`; let's check if we need `32`!
      -- Actually, `log(T^(1/16)) = (1/16) * log T` and `log x ≤ x / e` (since `e * x ≤ e^(x)`? No, `log x ≤ x / e` is `x ≤ e^(x/e)`, wait `1 + y ≤ e^y` with `y = x/e - 1` gives `x/e ≤ e^(x/e - 1)`, so `x ≤ e^(x/e)`, so `log x ≤ x / e`!!).
      -- With `log x ≤ x / e` and `e > 2`: `log x ≤ x / 2`!
      -- Then `2 * log T = 32 * log (T^(1/16)) ≤ 32 * (T^(1/16) / 2) = 16 * T^(1/16)`!!
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hlogx : ∀ x : ℝ, 0 < x → Real.log x ≤ x / 2 := by
        intro x hx
        have h1 := Real.add_one_le_exp (x / 2 - 1)
        have h2 : x / 2 ≤ Real.exp (x / 2) / Real.exp 1 := by
          rw [← Real.exp_sub]; linarith
        have h3 : x ≤ Real.exp (x / 2) := by
          rw [le_div_iff₀ (Real.exp_pos 1)] at h2
          nlinarith [Real.exp_pos (x / 2)]
        have h4 := Real.log_le_log hx h3
        rwa [Real.log_exp] at h4
      have h4 := hlogx (T ^ (1 / 16 : ℝ)) (Real.rpow_pos_of_pos hT_pos _)
      rw [Real.log_rpow hT_pos] at h4
      linarith
    have hT78 : T ^ (13 / 16 : ℝ) * T ^ (1 / 16 : ℝ) = T ^ (7 / 8 : ℝ) := by
      rw [← Real.rpow_add hT_pos]; norm_num
    calc ∑ᶠ ρ ∈ S_ε, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
        ≤ (H.card : ℝ) * (C_loc * Real.log (2 * T + 3)) := hsum_by_H
      _ ≤ (C_strip * T ^ (13 / 16 : ℝ)) * (C_loc * (16 * T ^ (1 / 16 : ℝ))) :=
          mul_le_mul hH_le (mul_le_mul_of_nonneg_left hlog_le hC_loc.le)
            (mul_nonneg hC_loc.le (Real.log_nonneg (by linarith))) (by positivity)
      _ = (16 * C_loc * C_strip) * (T ^ (13 / 16 : ℝ) * T ^ (1 / 16 : ℝ)) := by ring
      _ = (16 * C_loc * C_strip) * T ^ (7 / 8 : ℝ) := by rw [hT78]
      _ ≤ C₀ * T ^ (7 / 8 : ℝ) := by
          gcongr
          dsimp only [C₀]
          nlinarith [show 0 ≤ C_strip by positivity]
  obtain ⟨C₀, hC₀, hhalf⟩ := hhalf
  refine ⟨2 * C₀, by positivity, fun T hT => ?_⟩
  let S : Set ℂ := {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧
    (31 / 32 : ℝ) < ρ.re ∧ ρ.re < 1 ∧ T ≤ |ρ.im| ∧ |ρ.im| < 2 * T}
  let Spos : Set ℂ := {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧
    (31 / 32 : ℝ) < ρ.re ∧ ρ.re < 1 ∧ T ≤ 1 * ρ.im ∧ 1 * ρ.im < 2 * T}
  let Sneg : Set ℂ := {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧
    (31 / 32 : ℝ) < ρ.re ∧ ρ.re < 1 ∧ T ≤ (-1) * ρ.im ∧ (-1) * ρ.im < 2 * T}
  have h1 := hhalf 1 (Or.inl rfl) T hT
  have h2 := hhalf (-1) (Or.inr rfl) T hT
  have hS_eq : S = Spos ∪ Sneg := by
    ext ρ; simp only [S, Spos, Sneg, Set.mem_setOf_eq, Set.mem_union, one_mul, neg_one_mul]
    constructor
    · rintro ⟨hL, hr1, hr2, him1, him2⟩
      by_cases hsign : 0 ≤ ρ.im
      · rw [abs_of_nonneg hsign] at him1 him2; exact Or.inl ⟨hL, hr1, hr2, him1, him2⟩
      · rw [abs_of_neg (not_le.mp hsign)] at him1 him2; exact Or.inr ⟨hL, hr1, hr2, him1, him2⟩
    · rintro (⟨hL, hr1, hr2, him1, him2⟩ | ⟨hL, hr1, hr2, him1, him2⟩)
      · have hpos : 0 ≤ ρ.im := by linarith
        rw [abs_of_nonneg hpos]; exact ⟨hL, hr1, hr2, him1, him2⟩
      · have hneg : ρ.im ≤ 0 := by linarith
        rw [abs_of_nonpos hneg]; exact ⟨hL, hr1, hr2, him1, him2⟩
  have hdisj : Disjoint Spos Sneg := by
    rw [Set.disjoint_left]; intro ρ hρ1 hρ2; linarith [hρ1.2.2.2.1, hρ2.2.2.2.1]
  change S.Finite ∧ ∑ᶠ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤ 2 * C₀ * T ^ (7 / 8 : ℝ)
  refine ⟨by rw [hS_eq]; exact h1.1.union h2.1, ?_⟩
  rw [hS_eq, finsum_mem_union hdisj h1.1 h2.1]
  have htwoC : 2 * C₀ * T ^ (7 / 8 : ℝ) = C₀ * T ^ (7 / 8 : ℝ) + C₀ * T ^ (7 / 8 : ℝ) := by ring
  linarith [h1.2, h2.2, htwoC]

/-! ### Section 5: Assemble the main theorem -/

set_option maxHeartbeats 4000000 in
/-- Helper: finiteness and bound for zeros with `|Im ρ| < 16`. -/
lemma small_zeros_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 2 ≤ X →
      ({ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 16}).Finite ∧
      ∑ᶠ ρ ∈ {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 16},
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * ‖(X : ℂ) ^ ρ / ρ‖ ≤ C * X := by
  obtain ⟨C_loc, _, hloc⟩ := local_zero_count_strip χ hχ
  let S0 : Set ℂ := {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 16}
  have hS0_sub : S0 ⊆ ⋃ n ∈ Finset.Icc (-16 : ℤ) 16,
      {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - (n : ℝ)| ≤ 1} := by
    intro ρ hρ
    refine Set.mem_biUnion (x := Int.floor ρ.im) ?_ ?_
    · simp only [Finset.mem_coe, Finset.mem_Icc]
      have h1 := abs_lt.mp hρ.2.2.2
      exact ⟨Int.le_floor.mpr (by exact_mod_cast h1.1.le),
        Int.floor_le_iff.mpr (by push_cast; linarith)⟩
    · exact ⟨hρ.1, hρ.2.1, hρ.2.2.1,
        abs_le.mpr ⟨by linarith [Int.floor_le ρ.im], by linarith [Int.lt_floor_add_one ρ.im]⟩⟩
  have hS0_fin : S0.Finite :=
    ((Finset.Icc (-16 : ℤ) 16).finite_toSet.biUnion fun n _ => (hloc (n : ℝ)).1).subset hS0_sub
  let C : ℝ := ∑ᶠ ρ ∈ S0, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ‖
  have hC_nn : 0 ≤ C := finsum_nonneg fun _ => finsum_nonneg fun _ => by positivity
  refine ⟨C, hC_nn, fun X hX => ⟨hS0_fin, ?_⟩⟩
  have hX_pos : 0 < X := by linarith
  have hmul : C * X = ∑ᶠ ρ ∈ S0, ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ‖) * X := by
    dsimp only [C]
    rw [finsum_mem_def, finsum_mem_def, finsum_mul]
    congr 1; ext ρ
    by_cases h : ρ ∈ S0 <;> simp [h]
  rw [hmul, finsum_mem_def, finsum_mem_def]
  refine finsum_le_finsum' (hS0_fin.subset Set.support_indicator_subset)
    (hS0_fin.subset Set.support_indicator_subset) fun ρ => ?_
  by_cases h : ρ ∈ S0
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hX_le : X ^ ρ.re ≤ X := by
      conv_rhs => rw [← Real.rpow_one X]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) h.2.2.1.le
    rw [mul_div_assoc', div_mul_eq_mul_div]
    gcongr
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]

set_option maxHeartbeats 8000000 in
lemma main_proof : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ a : ℝ, 0 < a → a < 1 →
      ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → absSum χ X (X ^ a) ≤ C * X := by
  intro q _ χ hχ a ha0 ha1
  obtain ⟨C_small, hC_small, hsmall⟩ := small_zeros_bound χ hχ
  obtain ⟨C_loc, hC_loc, hloc⟩ := local_zero_count_strip χ hχ
  obtain ⟨C_dens, hC_dens, hdens⟩ := zero_density_near_one χ hχ
  -- Geometric series constant for `∑_{k=4}^∞ (2^(-1/8))^k`
  let r : ℝ := (2 : ℝ) ^ (-(1 / 8 : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let C_hi : ℝ := C_dens / (1 - r)
  -- Constant for `β ≤ 31/32`: `X^(31/32) * (log X + 10)^2 ≤ C_lo_exp * X`
  -- Since `log X ≤ 64 * X^(1/64)` (via `log(X^(1/64)) ≤ X^(1/64)`), `(log X + 10)^2 ≤ (64 + 10)^2 * X^(1/32) = 5476 * X^(1/32)`!
  let C_mid : ℝ := 16 * C_loc * 100000
  refine ⟨C_small + C_mid + C_hi, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  let T : ℝ := X ^ a
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hX_pos a
  -- Split `zerosUpTo χ T` into three disjoint sets:
  -- `S0`: `|ρ.im| < 16`
  -- `S1`: `16 ≤ |ρ.im| ≤ T` and `ρ.re ≤ 31/32`
  -- `S2`: `16 ≤ |ρ.im| ≤ T` and `31/32 < ρ.re`
  let S0 : Set ℂ := {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 16}
  let S1 : Set ℂ := {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re ≤ 31 / 32 ∧ 16 ≤ |ρ.im| ∧ |ρ.im| ≤ T}
  let S2 : Set ℂ := {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ (31 / 32 : ℝ) < ρ.re ∧ ρ.re < 1 ∧ 16 ≤ |ρ.im| ∧ |ρ.im| ≤ T}
  let term : ℂ → ℝ := fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * ‖(X : ℂ) ^ ρ / ρ‖
  have hterm_nn : ∀ ρ : ℂ, 0 ≤ term ρ := fun ρ => by dsimp only [term]; positivity
  -- Dyadic bands `band k := {ρ | L χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 2^k ≤ |ρ.im| ∧ |ρ.im| < 2^(k+1)}`
  let K : ℕ := Nat.floor (Real.log T / Real.log 2) + 4
  have hT_lt_pow : T < (2 : ℝ) ^ (K + 1) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : Real.log T / Real.log 2 < (K + 1 : ℕ) := by
      have := Nat.lt_floor_add_one (Real.log T / Real.log 2)
      dsimp only [K]; push_cast; linarith
    have h2 : Real.log T < ((K + 1 : ℕ) : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp h1
    have h3 := Real.exp_lt_exp.mpr h2
    rw [Real.exp_log hT_pos, mul_comm, ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast] at h3
    exact h3
  -- Bound `S1` via dyadic bands `k ∈ Icc 4 K`
  let band1 : ℕ → Set ℂ := fun k =>
    {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re ≤ 31 / 32 ∧
      (2 : ℝ) ^ k ≤ |ρ.im| ∧ |ρ.im| < (2 : ℝ) ^ (k + 1)}
  let band2 : ℕ → Set ℂ := fun k =>
    {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ (31 / 32 : ℝ) < ρ.re ∧ ρ.re < 1 ∧
      (2 : ℝ) ^ k ≤ |ρ.im| ∧ |ρ.im| < (2 : ℝ) ^ (k + 1)}
  have hband1_bound : ∀ k : ℕ, 4 ≤ k →
      (band1 k).Finite ∧ ∑ᶠ ρ ∈ band1 k, term ρ ≤ 16 * C_loc * ((k : ℝ) + 2) * X ^ (31 / 32 : ℝ) := by
    intro k hk
    have h2k_ge : (16 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : (2 : ℕ) ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      exact_mod_cast this
    -- Cover `band1 k` by unit strips `|ρ.im - n| ≤ 1` for `n ∈ Icc (-(2^(k+1))) (2^(k+1))`
    let M : ℤ := (2 : ℤ) ^ (k + 1)
    let J : Finset ℤ := Finset.Icc (-M) M
    have hsub : band1 k ⊆ ⋃ n ∈ J,
        {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - (n : ℝ)| ≤ 1} := by
      intro ρ hρ
      refine Set.mem_biUnion (x := Int.floor ρ.im) ?_ ?_
      · simp only [J, Finset.mem_coe, Finset.mem_Icc, M]
        have h1 := abs_lt.mp hρ.2.2.2.2
        have hM_cast : (M : ℝ) = (2 : ℝ) ^ (k + 1) := by dsimp only [M]; push_cast; rfl
        exact ⟨Int.le_floor.mpr (by push_cast; linarith),
          Int.floor_le_iff.mpr (by push_cast; linarith)⟩
      · exact ⟨hρ.1, hρ.2.1, by linarith [hρ.2.2.1],
          abs_le.mpr ⟨by linarith [Int.floor_le ρ.im], by linarith [Int.lt_floor_add_one ρ.im]⟩⟩
    have hfin : (band1 k).Finite :=
      (J.finite_toSet.biUnion fun n _ => (hloc (n : ℝ)).1).subset hsub
    refine ⟨hfin, ?_⟩
    have hcount : ∑ᶠ ρ ∈ band1 k, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
        8 * (2 : ℝ) ^ k * C_loc * ((k : ℝ) + 2) := by
      have h1 : ∑ᶠ ρ ∈ band1 k, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
          ∑ n ∈ J, ∑ᶠ ρ ∈ {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - (n : ℝ)| ≤ 1},
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
        calc _ ≤ ∑ᶠ ρ ∈ ⋃ n ∈ J, {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - (n : ℝ)| ≤ 1},
              (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
              finsum_mem_le_of_subset hsub
                (J.finite_toSet.biUnion fun n _ => (hloc (n : ℝ)).1) (fun _ _ => Nat.cast_nonneg _)
          _ ≤ _ := by
              induction J using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.sum_insert ha]
                have hunion : (⋃ n ∈ insert a s, {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - (n : ℝ)| ≤ 1}) =
                    {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - (a : ℝ)| ≤ 1} ∪
                    ⋃ n ∈ s, {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - (n : ℝ)| ≤ 1} := by
                  ext x; simp
                rw [hunion]
                have hfin_s : (⋃ n ∈ s, {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - (n : ℝ)| ≤ 1}).Finite :=
                  s.finite_toSet.biUnion fun n _ => (hloc (n : ℝ)).1
                rw [← Set.union_diff_self, finsum_mem_union disjoint_sdiff_self_right (hloc (a : ℝ)).1 hfin_s.diff]
                gcongr
                exact le_trans (finsum_mem_le_of_subset Set.diff_subset hfin_s (fun _ _ => Nat.cast_nonneg _)) ih
      have hcard_J : (J.card : ℝ) ≤ 5 * (2 : ℝ) ^ k := by
        have hcard : J.card = (2 * (2 ^ (k + 1)) + 1 : ℕ) := by
          dsimp only [J, M]
          rw [Int.card_Icc,
            show (2 : ℤ) ^ (k + 1) + 1 - -((2 : ℤ) ^ (k + 1)) = ((2 * 2 ^ (k + 1) + 1 : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast]
        rw [hcard]
        push_cast
        have : (1 : ℝ) ≤ (2 : ℝ) ^ k := by linarith
        ring_nf
        linarith
      have hlog_M : ∀ n ∈ J, Real.log (|(n : ℝ)| + 2) ≤ (k : ℝ) + 2 := by
        intro n hn
        have hn_abs : |(n : ℝ)| ≤ (2 : ℝ) ^ (k + 1) := by
          have := Finset.mem_Icc.mp hn
          have h1 : -((2 : ℝ) ^ (k + 1)) ≤ (n : ℝ) := by dsimp only [M] at this; exact_mod_cast this.1
          have h2 : (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by dsimp only [M] at this; exact_mod_cast this.2
          exact abs_le.mpr ⟨h1, h2⟩
        have hle_exp : |(n : ℝ)| + 2 ≤ (2 : ℝ) ^ (k + 2) := by
          have : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
            have : (16 : ℝ) ≤ (2 : ℝ) ^ k := h2k_ge
            ring_nf; linarith
          have hpow : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by ring
          linarith
        have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
        calc Real.log (|(n : ℝ)| + 2) ≤ Real.log ((2 : ℝ) ^ (k + 2)) :=
              Real.log_le_log (by linarith [abs_nonneg (n : ℝ)]) hle_exp
          _ = ((k + 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (k + 2)
          _ ≤ ((k + 2 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg _)
          _ = (k : ℝ) + 2 := by push_cast; ring
      calc _ ≤ ∑ n ∈ J, C_loc * ((k : ℝ) + 2) := by
            refine le_trans h1 (Finset.sum_le_sum fun n hn => ?_)
            exact le_trans (hloc (n : ℝ)).2 (mul_le_mul_of_nonneg_left (hlog_M n hn) hC_loc.le)
        _ = (J.card : ℝ) * (C_loc * ((k : ℝ) + 2)) := by simp
        _ ≤ (5 * (2 : ℝ) ^ k) * (C_loc * ((k : ℝ) + 2)) := by gcongr
        _ ≤ 8 * (2 : ℝ) ^ k * C_loc * ((k : ℝ) + 2) := by
            have hnn : 0 ≤ (2 : ℝ) ^ k * C_loc * ((k : ℝ) + 2) := by positivity
            have h5 : (5 * (2 : ℝ) ^ k) * (C_loc * ((k : ℝ) + 2)) = 5 * ((2 : ℝ) ^ k * C_loc * ((k : ℝ) + 2)) := by ring
            have h8 : 8 * (2 : ℝ) ^ k * C_loc * ((k : ℝ) + 2) = 8 * ((2 : ℝ) ^ k * C_loc * ((k : ℝ) + 2)) := by ring
            linarith
    -- Each zero in `band1 k` has `‖X^ρ / ρ‖ ≤ X^(31/32) / 2^k`
    have hterm_b1 : ∀ ρ ∈ band1 k, term ρ ≤
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * (X ^ (31 / 32 : ℝ) / (2 : ℝ) ^ k) := by
      intro ρ hρ
      dsimp only [term]
      gcongr
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hnum : X ^ ρ.re ≤ X ^ (31 / 32 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hρ.2.2.1
      have hden : (2 : ℝ) ^ k ≤ ‖ρ‖ := le_trans hρ.2.2.2.1 (Complex.abs_im_le_norm ρ)
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    calc ∑ᶠ ρ ∈ band1 k, term ρ
        ≤ ∑ᶠ ρ ∈ band1 k, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * (X ^ (31 / 32 : ℝ) / (2 : ℝ) ^ k) := by
          rw [finsum_mem_def, finsum_mem_def]
          refine finsum_le_finsum' (hfin.subset Set.support_indicator_subset)
            (hfin.subset Set.support_indicator_subset) fun ρ => ?_
          by_cases h : ρ ∈ band1 k
          · simp only [Set.indicator_of_mem h]; exact hterm_b1 ρ h
          · simp [h]
      _ = (∑ᶠ ρ ∈ band1 k, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) * (X ^ (31 / 32 : ℝ) / (2 : ℝ) ^ k) := by
          rw [finsum_mem_def, finsum_mem_def, finsum_mul]
          congr 1; ext ρ; by_cases h : ρ ∈ band1 k <;> simp [h]
      _ ≤ (8 * (2 : ℝ) ^ k * C_loc * ((k : ℝ) + 2)) * (X ^ (31 / 32 : ℝ) / (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = 8 * C_loc * ((k : ℝ) + 2) * X ^ (31 / 32 : ℝ) := by
          have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
          calc (8 * (2 : ℝ) ^ k * C_loc * ((k : ℝ) + 2)) * (X ^ (31 / 32 : ℝ) / (2 : ℝ) ^ k)
              = (8 * C_loc * ((k : ℝ) + 2) * X ^ (31 / 32 : ℝ)) * ((2 : ℝ) ^ k / (2 : ℝ) ^ k) := by ring
            _ = 8 * C_loc * ((k : ℝ) + 2) * X ^ (31 / 32 : ℝ) := by rw [div_self h2k_ne, mul_one]
      _ ≤ 16 * C_loc * ((k : ℝ) + 2) * X ^ (31 / 32 : ℝ) := by
          have hnn : 0 ≤ C_loc * ((k : ℝ) + 2) * X ^ (31 / 32 : ℝ) := by positivity
          have h8 : 8 * C_loc * ((k : ℝ) + 2) * X ^ (31 / 32 : ℝ) = 8 * (C_loc * ((k : ℝ) + 2) * X ^ (31 / 32 : ℝ)) := by ring
          have h16 : 16 * C_loc * ((k : ℝ) + 2) * X ^ (31 / 32 : ℝ) = 16 * (C_loc * ((k : ℝ) + 2) * X ^ (31 / 32 : ℝ)) := by ring
          linarith
  -- Bound `S2` via dyadic bands `k ∈ Icc 4 K` using `zero_density_near_one`
  have hband2_bound : ∀ k : ℕ, 4 ≤ k →
      (band2 k).Finite ∧ ∑ᶠ ρ ∈ band2 k, term ρ ≤ C_dens * r ^ k * X := by
    intro k hk
    have h2k_ge : (16 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : (2 : ℕ) ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      exact_mod_cast this
    have hd := hdens ((2 : ℝ) ^ k) h2k_ge
    have hpow_eq : 2 * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) := by ring
    have hband_eq : band2 k = {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧
        (31 / 32 : ℝ) < ρ.re ∧ ρ.re < 1 ∧ (2 : ℝ) ^ k ≤ |ρ.im| ∧ |ρ.im| < 2 * (2 : ℝ) ^ k} := by
      ext ρ; simp only [band2, hpow_eq, Set.mem_setOf_eq]
    rw [hband_eq]
    refine ⟨hd.1, ?_⟩
    have hterm_b2 : ∀ ρ ∈ band2 k, term ρ ≤
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * (X / (2 : ℝ) ^ k) := by
      intro ρ hρ
      dsimp only [term]
      gcongr
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hnum : X ^ ρ.re ≤ X := by
        conv_rhs => rw [← Real.rpow_one X]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) hρ.2.2.1.le
      have hden : (2 : ℝ) ^ k ≤ ‖ρ‖ := le_trans hρ.2.2.2.1 (Complex.abs_im_le_norm ρ)
      exact div_le_div₀ hX_pos.le hnum (by positivity) hden
    have hrk : ((2 : ℝ) ^ k) ^ (7 / 8 : ℝ) / (2 : ℝ) ^ k = r ^ k := by
      dsimp only [r]
      rw [← Real.rpow_natCast 2 k, ← Real.rpow_mul (by norm_num), ← Real.rpow_sub (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 8 : ℝ))) k, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [← hband_eq]
    calc ∑ᶠ ρ ∈ band2 k, term ρ
        ≤ ∑ᶠ ρ ∈ band2 k, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * (X / (2 : ℝ) ^ k) := by
          rw [finsum_mem_def, finsum_mem_def]
          refine finsum_le_finsum' (by rw [hband_eq]; exact hd.1.subset Set.support_indicator_subset)
            (by rw [hband_eq]; exact hd.1.subset Set.support_indicator_subset) fun ρ => ?_
          by_cases h : ρ ∈ band2 k
          · simp only [Set.indicator_of_mem h]; exact hterm_b2 ρ h
          · simp [h]
      _ = (∑ᶠ ρ ∈ band2 k, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) * (X / (2 : ℝ) ^ k) := by
          rw [finsum_mem_def, finsum_mem_def, finsum_mul]
          congr 1; ext ρ; by_cases h : ρ ∈ band2 k <;> simp [h]
      _ ≤ (C_dens * ((2 : ℝ) ^ k) ^ (7 / 8 : ℝ)) * (X / (2 : ℝ) ^ k) := by
          rw [hband_eq]
          exact mul_le_mul_of_nonneg_right hd.2 (by positivity)
      _ = C_dens * (((2 : ℝ) ^ k) ^ (7 / 8 : ℝ) / (2 : ℝ) ^ k) * X := by ring
      _ = C_dens * r ^ k * X := by rw [hrk]
  -- Cover `S1` by `⋃ k ∈ Icc 4 K, band1 k` and `S2` by `⋃ k ∈ Icc 4 K, band2 k`
  have hS1_sub : S1 ⊆ ⋃ k ∈ Finset.Icc 4 K, band1 k := by
    intro ρ hρ
    let k : ℕ := Nat.floor (Real.log |ρ.im| / Real.log 2)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have him_pos : 0 < |ρ.im| := by linarith [hρ.2.2.2.1]
    have hk_ge4 : 4 ≤ k := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hlog2]
      have h16 : Real.log ((2 : ℝ) ^ 4) ≤ Real.log |ρ.im| :=
        Real.log_le_log (by norm_num) (by norm_num; linarith [hρ.2.2.2.1])
      rw [Real.log_pow] at h16
      push_cast at h16 ⊢
      linarith
    have hk_leK : k ≤ K := by
      dsimp only [k, K]
      have hmono : Real.log |ρ.im| / Real.log 2 ≤ Real.log T / Real.log 2 :=
        div_le_div_of_nonneg_right (Real.log_le_log him_pos hρ.2.2.2.2) hlog2.le
      exact le_trans (Nat.floor_mono hmono) (Nat.le_add_right _ 4)
    have h2k_le : (2 : ℝ) ^ k ≤ |ρ.im| := by
      have h1 : (k : ℝ) * Real.log 2 ≤ Real.log |ρ.im| :=
        (le_div_iff₀ hlog2).mp (Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith [hρ.2.2.2.1])) hlog2.le))
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log him_pos, mul_comm, ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast] at h2
      exact h2
    have hlt_2k1 : |ρ.im| < (2 : ℝ) ^ (k + 1) := by
      have h1 : Real.log |ρ.im| < ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
        rw [← div_lt_iff₀ hlog2]; push_cast; exact Nat.lt_floor_add_one _
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log him_pos, mul_comm, ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast] at h2
      exact h2
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hk_ge4, hk_leK⟩))
      ⟨hρ.1, hρ.2.1, hρ.2.2.1, h2k_le, hlt_2k1⟩
  have hS2_sub : S2 ⊆ ⋃ k ∈ Finset.Icc 4 K, band2 k := by
    intro ρ hρ
    let k : ℕ := Nat.floor (Real.log |ρ.im| / Real.log 2)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have him_pos : 0 < |ρ.im| := by linarith [hρ.2.2.2.1]
    have hk_ge4 : 4 ≤ k := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hlog2]
      have h16 : Real.log ((2 : ℝ) ^ 4) ≤ Real.log |ρ.im| :=
        Real.log_le_log (by norm_num) (by norm_num; linarith [hρ.2.2.2.1])
      rw [Real.log_pow] at h16; push_cast at h16 ⊢; linarith
    have hk_leK : k ≤ K := by
      dsimp only [k, K]
      exact le_trans (Nat.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log him_pos hρ.2.2.2.2) hlog2.le))
        (Nat.le_add_right _ 4)
    have h2k_le : (2 : ℝ) ^ k ≤ |ρ.im| := by
      have h1 : (k : ℝ) * Real.log 2 ≤ Real.log |ρ.im| :=
        (le_div_iff₀ hlog2).mp (Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith [hρ.2.2.2.1])) hlog2.le))
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log him_pos, mul_comm, ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast] at h2
      exact h2
    have hlt_2k1 : |ρ.im| < (2 : ℝ) ^ (k + 1) := by
      have h1 : Real.log |ρ.im| < ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
        rw [← div_lt_iff₀ hlog2]; push_cast; exact Nat.lt_floor_add_one _
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log him_pos, mul_comm, ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast] at h2
      exact h2
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hk_ge4, hk_leK⟩))
      ⟨hρ.1, hρ.2.1, hρ.2.2.1, h2k_le, hlt_2k1⟩
  have hS1_fin : S1.Finite :=
    ((Finset.Icc 4 K).finite_toSet.biUnion fun k hk => (hband1_bound k (Finset.mem_Icc.mp hk).1).1).subset hS1_sub
  have hS2_fin : S2.Finite :=
    ((Finset.Icc 4 K).finite_toSet.biUnion fun k hk => (hband2_bound k (Finset.mem_Icc.mp hk).1).1).subset hS2_sub
  -- Sum the dyadic bounds for `S1`
  have hS1_le : ∑ᶠ ρ ∈ S1, term ρ ≤ C_mid * X := by
    have h1 : ∑ᶠ ρ ∈ S1, term ρ ≤ ∑ k ∈ Finset.Icc 4 K, ∑ᶠ ρ ∈ band1 k, term ρ := by
      calc _ ≤ ∑ᶠ ρ ∈ ⋃ k ∈ Finset.Icc 4 K, band1 k, term ρ :=
            finsum_mem_le_of_subset hS1_sub
              ((Finset.Icc 4 K).finite_toSet.biUnion fun k hk => (hband1_bound k (Finset.mem_Icc.mp hk).1).1)
              (fun ρ _ => hterm_nn ρ)
        _ ≤ _ := by
            have hgen : ∀ (J : Finset ℕ), (∀ k ∈ J, 4 ≤ k) →
                ∑ᶠ ρ ∈ ⋃ k ∈ J, band1 k, term ρ ≤ ∑ k ∈ J, ∑ᶠ ρ ∈ band1 k, term ρ := by
              intro J hJ
              induction J using Finset.induction_on with
              | empty => simp
              | insert b s hb ih =>
                rw [Finset.sum_insert hb]
                have hunion : (⋃ k ∈ insert b s, band1 k) = band1 b ∪ ⋃ k ∈ s, band1 k := by ext x; simp
                rw [hunion]
                have hb4 : 4 ≤ b := hJ b (Finset.mem_insert_self b s)
                have hs4 : ∀ k ∈ s, 4 ≤ k := fun k hk => hJ k (Finset.mem_insert_of_mem hk)
                have hfin_s : (⋃ k ∈ s, band1 k).Finite :=
                  s.finite_toSet.biUnion fun k hk => (hband1_bound k (hs4 k hk)).1
                rw [← Set.union_diff_self, finsum_mem_union disjoint_sdiff_self_right (hband1_bound b hb4).1 hfin_s.diff]
                gcongr
                exact le_trans (finsum_mem_le_of_subset Set.diff_subset hfin_s (fun ρ _ => hterm_nn ρ)) (ih hs4)
            exact hgen (Finset.Icc 4 K) (fun k hk => (Finset.mem_Icc.mp hk).1)
    have hK_le : (K : ℝ) ≤ 2 * Real.log X + 5 := by
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlogT : Real.log T ≤ Real.log X := by
        dsimp only [T]
        rw [Real.log_rpow hX_pos]
        have : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
        nlinarith
      have hdiv_le : Real.log T / Real.log 2 ≤ 2 * Real.log X := by
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
        nlinarith
      have hfl : ((Nat.floor (Real.log T / Real.log 2) : ℕ) : ℝ) ≤ Real.log T / Real.log 2 :=
        Nat.floor_le (by
          have : 0 ≤ Real.log T := by
            dsimp only [T]; rw [Real.log_rpow hX_pos]; exact mul_nonneg ha0.le (Real.log_nonneg (by linarith))
          exact div_nonneg this (by linarith))
      dsimp only [K]; push_cast; linarith
    have hlogX_le : Real.log X ≤ 64 * X ^ (1 / 64 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 64 : ℝ))
      rw [Real.log_rpow hX_pos] at h1
      linarith
    have hK_sq : ((K : ℝ) + 2) ^ 2 ≤ 100000 * X ^ (1 / 32 : ℝ) := by
      have hX64 : (1 : ℝ) ≤ X ^ (1 / 64 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have h1 : (K : ℝ) + 2 ≤ 135 * X ^ (1 / 64 : ℝ) := by linarith
      have h2 : ((K : ℝ) + 2) ^ 2 ≤ (135 * X ^ (1 / 64 : ℝ)) ^ 2 :=
        sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) K]) h1
      have hsq : (X ^ (1 / 64 : ℝ)) ^ 2 = X ^ (1 / 32 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hX_pos.le]; push_cast; norm_num
      rw [mul_pow, hsq] at h2
      nlinarith [Real.rpow_nonneg hX_pos.le (1 / 32 : ℝ)]
    have hX_prod : X ^ (1 / 32 : ℝ) * X ^ (31 / 32 : ℝ) = X := by
      rw [← Real.rpow_add hX_pos]; norm_num
    calc ∑ᶠ ρ ∈ S1, term ρ
        ≤ ∑ k ∈ Finset.Icc 4 K, (16 * C_loc * ((k : ℝ) + 2) * X ^ (31 / 32 : ℝ)) :=
          le_trans h1 (Finset.sum_le_sum fun k hk => (hband1_bound k (Finset.mem_Icc.mp hk).1).2)
      _ ≤ ∑ _k ∈ Finset.Icc 4 K, (16 * C_loc * ((K : ℝ) + 2) * X ^ (31 / 32 : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkK : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
          gcongr
      _ = ((Finset.Icc 4 K).card : ℝ) * (16 * C_loc * ((K : ℝ) + 2) * X ^ (31 / 32 : ℝ)) := by simp
      _ ≤ ((K : ℝ) + 2) * (16 * C_loc * ((K : ℝ) + 2) * X ^ (31 / 32 : ℝ)) := by
          gcongr
          have hcard : (Finset.Icc 4 K).card ≤ K + 2 := by rw [Nat.card_Icc]; omega
          exact_mod_cast hcard
      _ = 16 * C_loc * ((K : ℝ) + 2) ^ 2 * X ^ (31 / 32 : ℝ) := by ring
      _ ≤ 16 * C_loc * (100000 * X ^ (1 / 32 : ℝ)) * X ^ (31 / 32 : ℝ) := by gcongr
      _ = 16 * C_loc * 100000 * (X ^ (1 / 32 : ℝ) * X ^ (31 / 32 : ℝ)) := by ring
      _ = C_mid * X := by rw [hX_prod]
  -- Sum the dyadic bounds for `S2`
  have hS2_le : ∑ᶠ ρ ∈ S2, term ρ ≤ C_hi * X := by
    have h1 : ∑ᶠ ρ ∈ S2, term ρ ≤ ∑ k ∈ Finset.Icc 4 K, ∑ᶠ ρ ∈ band2 k, term ρ := by
      calc _ ≤ ∑ᶠ ρ ∈ ⋃ k ∈ Finset.Icc 4 K, band2 k, term ρ :=
            finsum_mem_le_of_subset hS2_sub
              ((Finset.Icc 4 K).finite_toSet.biUnion fun k hk => (hband2_bound k (Finset.mem_Icc.mp hk).1).1)
              (fun ρ _ => hterm_nn ρ)
        _ ≤ _ := by
            have hgen : ∀ (J : Finset ℕ), (∀ k ∈ J, 4 ≤ k) →
                ∑ᶠ ρ ∈ ⋃ k ∈ J, band2 k, term ρ ≤ ∑ k ∈ J, ∑ᶠ ρ ∈ band2 k, term ρ := by
              intro J hJ
              induction J using Finset.induction_on with
              | empty => simp
              | insert b s hb ih =>
                rw [Finset.sum_insert hb]
                have hunion : (⋃ k ∈ insert b s, band2 k) = band2 b ∪ ⋃ k ∈ s, band2 k := by ext x; simp
                rw [hunion]
                have hb4 : 4 ≤ b := hJ b (Finset.mem_insert_self b s)
                have hs4 : ∀ k ∈ s, 4 ≤ k := fun k hk => hJ k (Finset.mem_insert_of_mem hk)
                have hfin_s : (⋃ k ∈ s, band2 k).Finite :=
                  s.finite_toSet.biUnion fun k hk => (hband2_bound k (hs4 k hk)).1
                rw [← Set.union_diff_self, finsum_mem_union disjoint_sdiff_self_right (hband2_bound b hb4).1 hfin_s.diff]
                gcongr
                exact le_trans (finsum_mem_le_of_subset Set.diff_subset hfin_s (fun ρ _ => hterm_nn ρ)) (ih hs4)
            exact hgen (Finset.Icc 4 K) (fun k hk => (Finset.mem_Icc.mp hk).1)
    have hgeom : ∑ k ∈ Finset.Icc 4 K, r ^ k ≤ 1 / (1 - r) := by
      have hsub : Finset.Icc 4 K ⊆ Finset.range (K + 1) := fun k hk => by
        simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      calc ∑ k ∈ Finset.Icc 4 K, r ^ k
          ≤ ∑ k ∈ Finset.range (K + 1), r ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hr_pos.le _)
        _ = (1 - r ^ (K + 1)) / (1 - r) := by
            rw [geom_sum_eq hr_lt1.ne, div_eq_div_iff (by linarith) (by linarith)]; ring
        _ ≤ 1 / (1 - r) :=
            div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le (K + 1)]) (by linarith)
    calc ∑ᶠ ρ ∈ S2, term ρ
        ≤ ∑ k ∈ Finset.Icc 4 K, (C_dens * r ^ k * X) :=
          le_trans h1 (Finset.sum_le_sum fun k hk => (hband2_bound k (Finset.mem_Icc.mp hk).1).2)
      _ = C_dens * (∑ k ∈ Finset.Icc 4 K, r ^ k) * X := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ C_dens * (1 / (1 - r)) * X :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom hC_dens.le) hX_pos.le
      _ = C_hi * X := by dsimp only [C_hi]; ring
  -- Combine `S0`, `S1`, `S2`
  have hsub_all : zerosUpTo χ T ⊆ S0 ∪ (S1 ∪ S2) := by
    intro ρ hρ
    by_cases him : |ρ.im| < 16
    · exact Or.inl ⟨hρ.1, hρ.2.1, hρ.2.2.1, him⟩
    · right
      have him16 : 16 ≤ |ρ.im| := not_lt.mp him
      by_cases hre : ρ.re ≤ 31 / 32
      · exact Or.inl ⟨hρ.1, hρ.2.1, hre, him16, hρ.2.2.2⟩
      · exact Or.inr ⟨hρ.1, not_le.mp hre, hρ.2.2.1, him16, hρ.2.2.2⟩
  have hdisj0 : Disjoint S0 (S1 ∪ S2) := by
    rw [Set.disjoint_left]; intro ρ h0 h12
    rcases h12 with h1 | h2
    · linarith [h0.2.2.2, h1.2.2.2.1]
    · linarith [h0.2.2.2, h2.2.2.2.1]
  have hdisj12 : Disjoint S1 S2 := by
    rw [Set.disjoint_left]; intro ρ h1 h2; linarith [h1.2.2.1, h2.2.1]
  have hS0 := hsmall X hX
  dsimp only [absSum]
  calc ∑ᶠ ρ ∈ zerosUpTo χ T, term ρ
      ≤ ∑ᶠ ρ ∈ S0 ∪ (S1 ∪ S2), term ρ :=
        finsum_mem_le_of_subset hsub_all (hS0.1.union (hS1_fin.union hS2_fin)) (fun ρ _ => hterm_nn ρ)
    _ = (∑ᶠ ρ ∈ S0, term ρ) + ((∑ᶠ ρ ∈ S1, term ρ) + (∑ᶠ ρ ∈ S2, term ρ)) := by
        rw [finsum_mem_union hdisj0 hS0.1 (hS1_fin.union hS2_fin),
          finsum_mem_union hdisj12 hS1_fin hS2_fin]
    _ ≤ C_small * X + (C_mid * X + C_hi * X) := by linarith [hS0.2, hS1_le, hS2_le]
    _ = (C_small + C_mid + C_hi) * X := by ring

end OMA.P_mo_288976

theorem OMA.solution : type_of% @OMA.S_mo_288976.main :=
  OMA.P_mo_288976.main_proof
