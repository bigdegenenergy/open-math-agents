import OMAStatements.S_mo_290467

-- Credit: @bigdegenenergy

open Filter Topology
open scoped Matrix.Norms.Operator

namespace OMA.P_mo_290467
open OMA.S_mo_290467

noncomputable section

variable {n m : ℕ}

lemma probe_encode (q : Fin m → ℚ) :
    probe m (Encodable.encode q) = fun i => ((q i : ℚ) : ℝ) := by
  show (fun i => (((Encodable.decode (Encodable.encode q) : Option (Fin m → ℚ)).getD 0) i : ℝ))
    = _
  rw [Encodable.encodek]
  rfl

lemma exists_probe_near (t : Times m) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, dist (probe m j) t < ε := by
  have h : ∀ i, ∃ q : ℚ, dist ((q : ℝ)) (t i) ≤ ε / 2 := by
    intro i
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show t i < t i + ε / 2 by linarith)
    refine ⟨q, ?_⟩
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  choose q hq using h
  refine ⟨Encodable.encode q, ?_⟩
  rw [probe_encode]
  have : dist (fun i => ((q i : ℚ) : ℝ)) t ≤ ε / 2 :=
    (dist_pi_le_iff (by linarith)).2 hq
  linarith

lemma hit_exists {F : Times m → Mat n} (hF : Continuous F) {G : Mat n} {c : Times m} {r : ℝ}
    (h : hit F G c r) : ∃ t, dist t c ≤ r ∧ F t = G := by
  choose j hj1 hj2 using h
  have hK : IsCompact (Metric.closedBall c r) := isCompact_closedBall c r
  obtain ⟨t, ht, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun k => probe m (j k))
    (fun k => Metric.mem_closedBall.2 (hj1 k).le)
  refine ⟨t, Metric.mem_closedBall.1 ht, ?_⟩
  have h1 : Tendsto (fun k => F (probe m (j (φ k)))) atTop (𝓝 (F t)) :=
    (hF.tendsto t).comp hlim
  have h2 : Tendsto (fun k => F (probe m (j (φ k)))) atTop (𝓝 G) := by
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    have h3 : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h3
    rw [dist_comm]; exact (hj2 (φ k)).le
  exact tendsto_nhds_unique h1 h2

lemma hit_of {F : Times m → Mat n} (hF : Continuous F) {G : Mat n} {c t : Times m} {r : ℝ}
    (hFt : F t = G) (htc : dist t c < r) : hit F G c r := by
  intro k
  have hk : (0:ℝ) < 1 / (k + 1 : ℝ) := by positivity
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuous_iff.1 hF t _ hk
  obtain ⟨j, hj⟩ := exists_probe_near t (lt_min hδ (sub_pos.2 htc))
  refine ⟨j, ?_, ?_⟩
  · calc dist (probe m j) c ≤ dist (probe m j) t + dist t c := dist_triangle _ _ _
      _ < (r - dist t c) + dist t c := by
          gcongr; exact lt_of_lt_of_le hj (min_le_right _ _)
      _ = r := by ring
  · rw [dist_comm, ← hFt]; exact hδF _ (lt_of_lt_of_le hj (min_le_left _ _))

lemma product_cont (a b : Mat n) (w : Fin m → Bool) : Continuous (product a b w) := by
  unfold product
  apply continuous_list_prod
  intro i _
  exact NormedSpace.exp_continuous.comp ((continuous_apply i).smul continuous_const)

lemma radius_succ (R k : ℕ) : radius R (k+1) = radius R k / 2 := by
  unfold radius; rw [pow_succ]; ring

lemma step {F : Times m → Mat n} (hF : Continuous F) {G : Mat n} {c : Times m} {r : ℝ}
    (h : hit F G c r) : ∃ j, dist c (probe m j) < 2 * r ∧ hit F G (probe m j) (r / 2) := by
  obtain ⟨t, htc, hFt⟩ := hit_exists hF h
  have hr : 0 < r := by
    obtain ⟨j, hj, -⟩ := h 0
    exact lt_of_le_of_lt dist_nonneg hj
  obtain ⟨j, hj⟩ := exists_probe_near t (half_pos hr)
  refine ⟨j, ?_, hit_of hF hFt (by rw [dist_comm]; exact hj)⟩
  calc dist c (probe m j) ≤ dist c t + dist t (probe m j) := dist_triangle _ _ _
    _ < r + r / 2 := by
        have e1 := dist_comm c t
        have e2 := dist_comm t (probe m j)
        linarith
    _ ≤ 2 * r := by linarith

lemma centres_succ_spec {F : Times m → Mat n} (hF : Continuous F) {G : Mat n} (R k : ℕ)
    (h : hit F G (centres F G R k) (radius R k)) :
    dist (centres F G R k) (centres F G R (k+1)) < 2 * radius R k ∧
    hit F G (centres F G R (k+1)) (radius R (k+1)) := by
  obtain ⟨j, hj⟩ := step hF h
  rw [← radius_succ] at hj
  have hne : ({j : ℕ | dist (centres F G R k) (probe m j) < 2 * radius R k ∧
      hit F G (probe m j) (radius R (k + 1))}).Nonempty := ⟨j, hj⟩
  have := Nat.sInf_mem hne
  simp only [centres]
  exact this

lemma centres_conv {F : Times m → Mat n} (hF : Continuous F) {G : Mat n} (R : ℕ)
    (h0 : hit F G 0 (radius R 0)) :
    ∃ t : Times m, F t = G ∧ Tendsto (centres F G R) atTop (𝓝 t) ∧
      ∀ k, dist (centres F G R k) t ≤ 4 * radius R k := by
  have hall : ∀ k, hit F G (centres F G R k) (radius R k) := by
    intro k
    induction k with
    | zero => simpa [centres] using h0
    | succ k ih => exact (centres_succ_spec hF R k ih).2
  have hd : ∀ k, dist (centres F G R k) (centres F G R (k+1)) ≤ (4 * ((R:ℝ)+1)) / 2 / 2^k := by
    intro k
    have := (centres_succ_spec hF R k (hall k)).1
    have e : 2 * radius R k = (4 * ((R:ℝ)+1)) / 2 / 2^k := by
      unfold radius; rw [one_div_pow]; field_simp; ring
    linarith
  obtain ⟨t, ht⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hd)
  have hbound : ∀ k, dist (centres F G R k) t ≤ 4 * radius R k := by
    intro k
    have := dist_le_of_le_geometric_two_of_tendsto hd ht k
    have e : 4 * radius R k = (4 * ((R:ℝ)+1)) / 2^k := by
      unfold radius; rw [one_div_pow]; field_simp
    linarith
  choose s hs hFs using fun k => hit_exists hF (hall k)
  have hst : Tendsto s atTop (𝓝 t) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hr : Tendsto (fun k => 5 * radius R k) atTop (𝓝 0) := by
      have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul (5 * ((R:ℝ)+1)))
      rw [mul_zero] at h
      refine h.congr (fun k => ?_)
      unfold radius; ring
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hr
    calc dist (s k) t ≤ dist (s k) (centres F G R k) + dist (centres F G R k) t :=
          dist_triangle _ _ _
      _ ≤ radius R k + 4 * radius R k := add_le_add (hs k) (hbound k)
      _ = 5 * radius R k := by ring
  have hcomp : (F ∘ s) = fun _ => G := funext hFs
  have h1 : Tendsto (F ∘ s) atTop (𝓝 (F t)) := (hF.tendsto t).comp hst
  rw [hcomp] at h1
  exact ⟨t, tendsto_nhds_unique h1 tendsto_const_nhds, ht, hbound⟩

theorem answer_all (a b G : Mat n) (W : Patterns) : answer a b G W := by
  have hS : lengths a b G W = {l | ∃ w ∈ W l, ∃ t : Times l, product a b w t = G} := by
    ext l
    simp only [lengths, Set.mem_setOf_eq]
    constructor
    · rintro ⟨w, hw, R, hR⟩
      obtain ⟨t, -, ht⟩ := hit_exists (product_cont a b w) hR
      exact ⟨w, hw, t, ht⟩
    · rintro ⟨w, hw, t, ht⟩
      obtain ⟨R, hR⟩ := exists_nat_gt (dist t 0)
      refine ⟨w, hw, R, hit_of (product_cont a b w) ht ?_⟩
      simp only [radius, pow_zero, mul_one]
      linarith
  dsimp only [answer]
  refine ⟨hS, ?_, ?_⟩
  · intro hne
    rw [hS]
    exact ⟨Nat.sInf_mem hne, fun l hl => Nat.sInf_le hl⟩
  · intro l w _ R hR
    exact centres_conv (product_cont a b w) R hR

end

end OMA.P_mo_290467

theorem OMA.solution : type_of% @OMA.S_mo_290467.main :=
  fun _ a b G _ _ => ⟨OMA.P_mo_290467.answer_all a b G _, OMA.P_mo_290467.answer_all a b G _⟩
