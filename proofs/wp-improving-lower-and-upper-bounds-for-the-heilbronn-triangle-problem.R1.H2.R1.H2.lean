import OMAReductions.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H2_R1

/-!
Eventual monotonicity of the Heilbronn function of the unit square, with threshold 3.
A placement of b points contains a placement of a points when a is at most b, and the
smallest triangle of the sub-placement is at least as large. The value set of a is
bounded by 1, and the value set of b contains 0.
-/

open OMA.S_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem

theorem heilbronnProdBound {u v : ℝ} (hu : -1 ≤ u) (hu' : u ≤ 1) (hv : -1 ≤ v) (hv' : v ≤ 1) :
    -1 ≤ u * v ∧ u * v ≤ 1 := by
  have h1 : 0 ≤ (1 - u) * (1 - v) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (1 + u) * (1 + v) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (1 - u) * (1 + v) := mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (1 + u) * (1 - v) := mul_nonneg (by linarith) (by linarith)
  constructor <;> nlinarith [h1, h2, h3, h4]

theorem heilbronnAreaLeOne {p q r : Fin 2 → ℝ} (hp : p ∈ unitSquare) (hq : q ∈ unitSquare)
    (hr : r ∈ unitSquare) : triArea p q r ≤ 1 := by
  obtain ⟨⟨hp0, hp0'⟩, ⟨hp1, hp1'⟩⟩ := hp
  obtain ⟨⟨hq0, hq0'⟩, ⟨hq1, hq1'⟩⟩ := hq
  obtain ⟨⟨hr0, hr0'⟩, ⟨hr1, hr1'⟩⟩ := hr
  obtain ⟨a1, a2⟩ := heilbronnProdBound (u := q 0 - p 0) (v := r 1 - p 1)
    (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨b1, b2⟩ := heilbronnProdBound (u := q 1 - p 1) (v := r 0 - p 0)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have habs : |((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0))| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  unfold triArea
  linarith

theorem heilbronnPlacement (b : ℕ) :
    ∃ S : Finset (Fin 2 → ℝ), S.card = b ∧ ∀ p ∈ S, p ∈ unitSquare := by
  have hinj : Function.Injective
      (fun i : ℕ => (fun _ : Fin 2 => (1 : ℝ) / ((i : ℝ) + 1))) := by
    intro i j hij
    have h : (1 : ℝ) / ((i : ℝ) + 1) = 1 / ((j : ℝ) + 1) := congrFun hij 0
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [div_eq_div_iff hi.ne' hj.ne'] at h
    have h' : (i : ℝ) = (j : ℝ) := by linarith
    exact_mod_cast h'
  refine ⟨(Finset.range b).image
    (fun i : ℕ => (fun _ : Fin 2 => (1 : ℝ) / ((i : ℝ) + 1))), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have h0 : (0 : ℝ) ≤ 1 / ((i : ℝ) + 1) := by positivity
    have h1 : (1 : ℝ) / ((i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hi]
      have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith
    exact ⟨⟨h0, h1⟩, ⟨h0, h1⟩⟩

theorem OMA.solution :
    OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H2_R1.H2 := by
  refine ⟨3, ?_⟩
  intro a b ha hab
  have hb : 3 ≤ b := le_trans ha hab
  unfold delta
  rw [if_pos hb, if_pos ha]
  apply csSup_le_csSup
  · refine ⟨1, ?_⟩
    rintro x ⟨_, S, hcard, hsq, hx⟩
    have h2 : 2 < S.card := by omega
    obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card_iff.mp h2
    exact le_trans (hx p hp q hq r hr hpq hqr hpr)
      (heilbronnAreaLeOne (hsq p hp) (hsq q hq) (hsq r hr))
  · obtain ⟨S, hcard, hsq⟩ := heilbronnPlacement b
    refine ⟨0, le_refl 0, S, hcard, hsq, ?_⟩
    intro p _ q _ r _ _ _ _
    unfold triArea
    positivity
  · rintro x ⟨hx0, S, hcard, hsq, hx⟩
    obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (s := S) (n := a) (by omega)
    exact ⟨hx0, T, hTc, fun p hp => hsq p (hTS hp),
      fun p hp q hq r hr => hx p (hTS hp) q (hTS hq) r (hTS hr)⟩
