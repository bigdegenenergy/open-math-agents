import OMAStatements.S_mo_451026
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

open OMA.S_mo_451026 Filter Metric
open scoped Topology BigOperators

namespace OMA.P_mo_451026

noncomputable def r (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)
lemma rp (n : ℕ) : 0 < r n := by unfold r; positivity
lemma rs (n : ℕ) : r (n + 1) = r n / 2 := by simp [r, pow_succ, div_eq_mul_inv]
lemma rm : Antitone r := by
  apply antitone_nat_of_succ_le
  intro n
  rw [rs]
  linarith [rp n]
lemma rl : Tendsto r atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0)
  simpa only [pow_succ, zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)).mul_const (1 / 2)

noncomputable def bump (n : ℕ) : ContDiffBump (r n) :=
  ⟨r n / 8, r n / 4, by linarith [rp n], by linarith [rp n]⟩

noncomputable def k (n : ℕ) : ℝ := 128 / r n ^ 3
noncomputable def term (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  r n ^ 2 * Real.sin (k n * p.1) * bump n p.2
noncomputable def field (p : ℝ × ℝ) : ℝ := ∑' n, term n p

lemma outside (p : ℝ × ℝ) (n : ℕ) (h : r n / 4 ≤ |p.2 - r n|) :
    term n p = 0 := by
  rw [term, (bump n).zero_of_le_dist (by simpa [Real.dist_eq, bump] using h), mul_zero]

lemma bounds {p : ℝ × ℝ} {n : ℕ} (h : term n p ≠ 0) :
    3 * r n / 4 < p.2 ∧ p.2 < 5 * r n / 4 := by
  have hh := abs_lt.mp (lt_of_not_ge (fun hh => h (outside p n hh)))
  constructor <;> linarith [hh.1, hh.2]

lemma separate {m n : ℕ} (h : m < n) : 5 * r n / 4 < 3 * r m / 4 := by
  have hm := rm (Nat.succ_le_of_lt h)
  rw [rs] at hm
  linarith [rp m]

lemma field_band (x y : ℝ) (n : ℕ) (hy : |y - r n| ≤ r n / 8) :
    field (x, y) = r n ^ 2 * Real.sin (k n * x) := by
  have hh := abs_le.mp hy
  rw [field, tsum_eq_single n, term,
    (bump n).one_of_mem_closedBall (by simpa [Real.dist_eq, bump] using hy), mul_one]
  intro m hm
  by_contra hz
  rcases bounds hz with ⟨hl, hu⟩
  rcases lt_or_gt_of_ne hm with h | h
  · linarith [separate h, hh.2]
  · linarith [separate h, hh.1]

lemma field_bound (p : ℝ × ℝ) : ‖field p‖ ≤ 4 * ‖p.2‖ ^ 2 := by
  classical
  by_cases h : ∃ n, term n p ≠ 0
  · obtain ⟨n, hn⟩ := h
    rcases bounds hn with ⟨hnl, hnu⟩
    rw [field, tsum_eq_single n]
    · have hy : 0 < p.2 := by linarith [rp n]
      have hb0 := (bump n).nonneg' p.2
      have hb1 : bump n p.2 ≤ 1 := (bump n).le_one
      have hsin : |Real.sin (k n * p.1)| ≤ 1 := abs_le.mpr
        ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
      rw [term, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg hb0, Real.norm_eq_abs, abs_of_pos hy]
      calc
        _ ≤ r n ^ 2 * 1 * 1 := by gcongr
        _ ≤ _ := by
          have hsub : 0 ≤ 2 * p.2 - r n := by linarith [rp n]
          have hadd : 0 ≤ 2 * p.2 + r n := by linarith [rp n]
          nlinarith [mul_nonneg hsub hadd]
    · intro m hm
      by_contra hz
      rcases bounds hz with ⟨hl, hu⟩
      rcases lt_or_gt_of_ne hm with hh | hh <;> linarith [separate hh]
  · push_neg at h
    simpa [field, h] using (show 0 ≤ 4 * ‖p.2‖ ^ 2 by positivity)

lemma field_zero (x : ℝ) : field (x, 0) = 0 := by
  have h := field_bound (x, 0)
  simpa using h

lemma field_diff : Differentiable ℝ field := by
  intro p
  by_cases hp : p.2 = 0
  · have hzero : field p = 0 := by
      rcases p with ⟨x, y⟩
      simpa [show y = 0 from hp] using field_zero x
    apply (show HasFDerivAt field 0 p from ?_).differentiableAt
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [ball_mem_nhds p (show 0 < c / 4 by positivity)] with q hq
    have hh : ‖q.2‖ ≤ ‖q - p‖ := by
      simpa [Prod.norm_def, hp] using
        (le_max_right ‖(q - p).1‖ ‖(q - p).2‖)
    have hq' : ‖q - p‖ < c / 4 := by simpa [mem_ball, dist_eq_norm] using hq
    simp only [hzero, sub_zero, ContinuousLinearMap.zero_apply]
    calc
      _ ≤ 4 * ‖q.2‖ ^ 2 := field_bound q
      _ ≤ 4 * ‖q - p‖ ^ 2 := by gcongr
      _ ≤ c * ‖q - p‖ := by
        have hsub : 0 ≤ c - 4 * ‖q - p‖ := by linarith
        nlinarith [mul_nonneg (norm_nonneg (q - p)) hsub]
  · have hpos : 0 < |p.2| / 4 := div_pos (abs_pos.mpr hp) (by norm_num)
    obtain ⟨N, hN⟩ := (rl.eventually (gt_mem_nhds hpos)).exists
    have ht (n : ℕ) : Differentiable ℝ (term n) := by
      exact ((differentiable_const _).mul
        ((Real.differentiable_sin).comp ((differentiable_const _).mul differentiable_fst))).mul
        (((bump n).contDiff (n := 1)).differentiable one_ne_zero |>.comp
          differentiable_snd)
    have hsum : Differentiable ℝ (fun q : ℝ × ℝ => ∑ n ∈ Finset.range N, term n q) :=
      Differentiable.fun_sum fun n _ => ht n
    apply (hsum p).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt (ball_mem_nhds p.2 hpos)] with q hq
    rw [field, tsum_eq_sum (s := Finset.range N)]
    intro n hn
    have hr := rm (Nat.le_of_not_lt (fun h => hn (Finset.mem_range.mpr h)))
    apply outside
    change q.2 ∈ ball p.2 (|p.2| / 4) at hq
    rw [mem_ball, Real.dist_eq] at hq
    have ha : |p.2| ≤ |q.2 - p.2| + |q.2 - r n| + r n := by
      calc
        |p.2| = |(p.2 - q.2) + (q.2 - r n) + r n| := by congr 1 <;> ring
        _ ≤ _ := by
          grw [abs_add_le, abs_add_le]
          rw [abs_sub_comm p.2 q.2, abs_of_pos (rp n)]
    linarith

lemma fine_exists {g δ : ℝ → ℝ} (hδ : ∀ t, 0 < δ t) {a b : ℝ} (hab : a ≤ b) :
    ∃ s, FineSum g δ a b s := by
  let S : Set ℝ := {u | u ∈ Set.Icc a b ∧ ∃ s, FineSum g δ a u s}
  have hane : a ∈ S := ⟨⟨le_rfl, hab⟩, _, .single le_rfl le_rfl (by simpa using hδ a)⟩
  have hne : S.Nonempty := ⟨a, hane⟩
  have hbd : BddAbove S := ⟨b, fun _ hu => hu.1.2⟩
  let c := sSup S
  have hac : a ≤ c := le_csSup hbd hane
  have hcb : c ≤ b := csSup_le hne fun _ hu => hu.1.2
  obtain ⟨u, hu, huc⟩ := exists_lt_of_lt_csSup hne (show c - δ c / 2 < sSup S by
    change c - δ c / 2 < c
    linarith [hδ c])
  have hule : u ≤ c := le_csSup hbd hu
  obtain ⟨s, hs⟩ := hu.2
  let v := min b (c + δ c / 2)
  have hcv : c ≤ v := le_min hcb (by linarith [hδ c])
  have hvb : v ≤ b := min_le_left .. 
  have hvu : v - u < δ c := by linarith [min_le_right b (c + δ c / 2)]
  have hv : v ∈ S := ⟨⟨hac.trans hcv, hvb⟩, _,
    .join hu.1.1 (hule.trans hcv) hs (.single hule hcv hvu)⟩
  have hvc : v ≤ c := le_csSup hbd hv
  have heq : v = b := by
    rcases min_choice b (c + δ c / 2) with h | h
    · exact h
    · change min b (c + δ c / 2) = c + δ c / 2 at h
      change v = c + δ c / 2 at h
      linarith [hδ c]
  exact heq ▸ hv.2

lemma fine_const {g δ : ℝ → ℝ} {a b s D : ℝ}
    (hs : FineSum g δ a b s) (hg : ∀ y ∈ Set.Icc a b, g y = D) :
    s = (b - a) * D := by
  induction hs with
  | single ha hb hf => rw [hg _ ⟨ha, hb⟩]
  | join hab hbc s t ihs iht =>
    rw [ihs (fun y hy => hg y ⟨hy.1, hy.2.trans hbc⟩),
      iht (fun y hy => hg y ⟨hab.trans hy.1, hy.2⟩)]
    ring

lemma oscillation (z : ℝ) : 1 / 8 ≤ |Real.cos z| ∨ 1 / 8 ≤ |Real.cos (8 * z)| := by
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  have h1' := abs_lt.mp h1
  have hd1 := Real.cos_two_mul z
  have hd2 := Real.cos_two_mul (2 * z)
  have hd3 := Real.cos_two_mul (2 * (2 * z))
  rw [show 2 * (2 * (2 * z)) = 8 * z by ring] at hd3
  have hneg : Real.cos (2 * z) < -(31 / 32) := by
    nlinarith [mul_pos (show 0 < 1 / 8 - Real.cos z by linarith [h1'.2])
      (show 0 < 1 / 8 + Real.cos z by linarith [h1'.1])]
  have hhigh : 7 / 8 < Real.cos (2 * (2 * z)) := by
    nlinarith [mul_pos (show 0 < -(31 / 32) - Real.cos (2 * z) by linarith)
      (show 0 < 31 / 32 - Real.cos (2 * z) by linarith)]
  nlinarith [(abs_lt.mp h2).2,
    mul_pos (show 0 < Real.cos (2 * (2 * z)) - 7 / 8 by linarith)
      (show 0 < Real.cos (2 * (2 * z)) + 7 / 8 by linarith)]

end OMA.P_mo_451026

open OMA.P_mo_451026

theorem OMA.solution : type_of% @OMA.S_mo_451026.main := by
  refine ⟨field, field_diff, ?_⟩
  intro x hx h
  let g : ℝ → ℝ := fun y => deriv (fun t => field (t, y)) x
  obtain ⟨L, hL⟩ := h
  obtain ⟨δ, hp, hδ⟩ := hL 1 (by norm_num)
  change ∀ s, FineSum g δ 0 1 s → |s - L| < 1 at hδ
  have hg0 : g 0 = 0 := by simp [g, field_zero]
  have hsmall : 0 < min (δ 0) 1 * (8 / 9) :=
    mul_pos (lt_min (hp 0) (by norm_num)) (by norm_num)
  obtain ⟨N, hN⟩ := (rl.eventually (gt_mem_nhds hsmall)).exists
  have hgood : ∃ n, r n ≤ r N ∧ 1 / 8 ≤ |Real.cos (k n * x)| := by
    rcases oscillation (k N * x) with h | h
    · exact ⟨N, le_rfl, h⟩
    · refine ⟨N + 1, rm (Nat.le_succ _), ?_⟩
      have hk : k (N + 1) = 8 * k N := by
        unfold k
        rw [rs]
        field_simp [ne_of_gt (rp N)]
        <;> ring
      rwa [hk, mul_assoc]
  obtain ⟨n, hn, hcos⟩ := hgood
  let a := r n - r n / 8
  let b := r n + r n / 8
  have ha : 0 ≤ a := by dsimp [a]; linarith [rp n]
  have hab : a ≤ b := by dsimp [a, b]; linarith [rp n]
  have hb : b < min (δ 0) 1 := by dsimp [b]; linarith
  have hb1 : b ≤ 1 := (hb.trans_le (min_le_right ..)).le
  have hbg : b < δ 0 := hb.trans_le (min_le_left ..)
  let D := r n ^ 2 * (Real.cos (k n * x) * k n)
  have hval (y : ℝ) (hy : y ∈ Set.Icc a b) : g y = D := by
    have hy' : |y - r n| ≤ r n / 8 := by
      rcases hy with ⟨hl, hu⟩
      exact abs_le.mpr ⟨by dsimp [a] at hl; linarith, by dsimp [b] at hu; linarith⟩
    have he : (fun t => field (t, y)) = fun t => r n ^ 2 * Real.sin (k n * t) :=
      funext fun t => field_band t y n hy'
    unfold g
    rw [he]
    simpa only [D, id_eq, mul_one] using
      (((hasDerivAt_id x).const_mul (k n)).sin.const_mul (r n ^ 2)).deriv
  obtain ⟨s, hs⟩ := fine_exists hp hab
  obtain ⟨t, ht⟩ := fine_exists hp hb1
  have hsingle (u : ℝ) (hu : 0 ≤ u) (hu' : u < δ 0) : FineSum g δ 0 u 0 := by
    simpa [hg0] using (FineSum.single (g := g) (δ := δ) (a := 0) (b := u) (t := 0)
      le_rfl hu (by simpa using hu'))
  have hleft := hδ _ (.join (ha.trans hab) hb1 (hsingle b (ha.trans hab) hbg) ht)
  have hright := hδ _ (.join (ha.trans hab) hb1
    (.join ha hab (hsingle a ha (hab.trans_lt hbg)) hs) ht)
  simp only [zero_add] at hleft hright
  have hdiff := abs_add_le (s + t - L) (-(t - L))
  rw [show s + t - L + -(t - L) = s by ring, abs_neg] at hdiff
  have heq : s = 32 * Real.cos (k n * x) := by
    rw [fine_const hs hval]
    dsimp [a, b, D, k]
    field_simp [ne_of_gt (rp n)]
    <;> ring
  have hsabs : |s| = 32 * |Real.cos (k n * x)| := by
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
  linarith
