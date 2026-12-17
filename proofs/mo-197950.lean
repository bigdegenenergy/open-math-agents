import OMAStatements.S_mo_197950

open OMA.S_mo_197950

namespace OMA.P_mo_197950

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff BigOperators Classical

/-! Section 1: Outward cone and smooth transverse vector field -/

lemma frontier_nonempty_of_isBounded_isLipschitz {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB : Bornology.IsBounded Ω) (hLip : IsLipschitzDomain Ω) :
    (frontier Ω).Nonempty := by
  have hne : Ω.Nonempty := hLip.2.1.nonempty
  have hcompl : Ωᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := hB.subset_closedBall 0
    refine ⟨EuclideanSpace.single (Fin.last n) (max R 0 + 1), ?_⟩
    intro hmem
    have h1 := hR hmem
    rw [mem_closedBall_zero_iff] at h1
    have h2 : ‖EuclideanSpace.single (Fin.last n) (max R 0 + 1)‖ = |max R 0 + 1| := by
      simp [EuclideanSpace.norm_single]
    rw [h2, abs_of_pos (by positivity)] at h1
    linarith [le_max_left R 0]
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hclopen : IsClopen Ω := ⟨isClosed_of_closure_subset (by rw [closure_eq_interior_union_frontier, h, union_empty]; exact interior_subset), hLip.1⟩
  rcases isClopen_iff.mp hclopen with h0 | h1
  · exact hne.ne_empty h0
  · exact hcompl.ne_empty (by simp [h1])

lemma local_outward_cone {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hLip : IsLipschitzDomain Ω) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ frontier Ω) :
    ∃ (v : EuclideanSpace ℝ (Fin (n + 1))) (r ε : ℝ),
      ‖v‖ = 1 ∧ 0 < r ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ y ∈ ball x (3 * r), ∀ w ∈ ball v ε, ∀ t : ℝ, 0 < t → t < r →
        (y ∈ closure Ω → y - t • w ∈ Ω) ∧ (y ∉ Ω → y + t • w ∉ closure Ω) := by
  obtain ⟨e, g, L, U, hg, hU, hxU, hΩU⟩ := hLip.2.2 x hx
  let proj : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) :=
    fun z => (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => z (Fin.castSucc i))
  let φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun y => e (y - x) (Fin.last n) - g (proj (e (y - x)))
  have hproj_norm : ∀ z, ‖proj z‖ ≤ ‖z‖ := by
    intro z
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    have hsub : ∑ i : Fin n, ‖z (Fin.castSucc i)‖ ^ 2 ≤
        ∑ i : Fin (n + 1), ‖z i‖ ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      linarith [sq_nonneg ‖z (Fin.last n)‖]
    simpa [proj] using hsub
  have hproj_add : ∀ z₁ z₂, proj (z₁ + z₂) = proj z₁ + proj z₂ := by
    intro z₁ z₂
    ext i
    simp [proj]
  have hproj_smul : ∀ (c : ℝ) z, proj (c • z) = c • proj z := by
    intro c z
    ext i
    simp [proj]
  let eLast : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) 1
  let v : EuclideanSpace ℝ (Fin (n + 1)) := e.symm eLast
  have hv_norm : ‖v‖ = 1 := by
    simp [v, eLast, EuclideanSpace.norm_single]
  have hev : e v = eLast := e.apply_symm_apply eLast
  have hproj_eLast : proj eLast = 0 := by
    ext i
    simp [proj, eLast, Fin.castSucc_ne_last]
  have hφ_cont : Continuous φ := by
    have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin (n + 1)) => e (y - x)) :=
      e.continuous.comp (continuous_id.sub continuous_const)
    have h2 : Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z (Fin.last n)) :=
      PiLp.continuous_apply 2 _ (Fin.last n)
    have h3 : Continuous proj :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
        (continuous_pi fun i => PiLp.continuous_apply 2 _ (Fin.castSucc i))
    exact (h2.comp h1).sub (hg.continuous.comp (h3.comp h1))
  have hΩ_iff : ∀ y ∈ U, y ∈ Ω ↔ φ y < 0 := by
    intro y hy
    simpa [φ, proj, sub_lt_zero] using hΩU y hy
  have hcl_iff : ∀ y ∈ U, y ∈ closure Ω ↔ φ y ≤ 0 := by
    intro y hy
    constructor
    · intro hycl
      by_contra hpos
      push_neg at hpos
      have hopen : IsOpen (U ∩ {z | 0 < φ z}) := hU.inter (isOpen_lt continuous_const hφ_cont)
      have hmem : y ∈ U ∩ {z | 0 < φ z} := ⟨hy, hpos⟩
      obtain ⟨z, hz, hzΩ⟩ := mem_closure_iff.mp hycl _ hopen hmem
      have := (hΩ_iff z hz.1).mp hzΩ
      have hz2 : 0 < φ z := hz.2
      linarith
    · intro hle
      rw [Metric.mem_closure_iff]
      intro δ hδ
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU y hy
      let t := min (δ / 2) (ρ / 2)
      have ht : 0 < t := lt_min (half_pos hδ) (half_pos hρ)
      refine ⟨y - t • v, ?_, ?_⟩
      · have hy' : y - t • v ∈ U := by
          apply hball
          rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hv_norm,
            Real.norm_of_nonneg ht.le, mul_one]
          exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ)
        rw [hΩ_iff _ hy']
        have hsub : e ((y - t • v) - x) = e (y - x) - t • eLast := by
          rw [sub_right_comm, map_sub, map_smul, hev]
        have hlast : (e (y - x) - t • eLast) (Fin.last n) = e (y - x) (Fin.last n) - t := by
          simp [eLast]
        have hpr : proj (e (y - x) - t • eLast) = proj (e (y - x)) := by
          rw [sub_eq_add_neg, hproj_add, ← neg_smul, hproj_smul, hproj_eLast, smul_zero, add_zero]
        dsimp only [φ]
        rw [hsub, hlast, hpr]
        linarith
      · rw [dist_eq_norm, sub_sub_cancel, norm_smul, hv_norm, Real.norm_of_nonneg ht.le, mul_one]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hφ_step : ∀ y w, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (2 * ((L : ℝ) + 1)) →
      w ∈ ball v ε → ∀ t : ℝ, 0 < t → φ (y + t • w) - φ y ≥ t / 2 := by
    intro y w ε hε hεL hw t ht
    set u := w - v
    have hu : ‖u‖ < ε := by
      simpa [u, mem_ball, dist_eq_norm] using hw
    have hw_eq : w = v + u := by simp [u]
    have hadd : e (y + t • w - x) = e (y - x) + t • eLast + t • e u := by
      have h0 : y + t • w - x = (y - x) + t • v + t • u := by rw [hw_eq, smul_add]; abel
      rw [h0, map_add, map_add, map_smul, map_smul, hev]
    have hlast : e (y + t • w - x) (Fin.last n) =
        e (y - x) (Fin.last n) + t + t * (e u (Fin.last n)) := by
      rw [hadd]
      simp [eLast]
    have hcoord_le : |e u (Fin.last n)| ≤ ‖u‖ := by
      have h1 : ‖e u (Fin.last n)‖ ≤ ‖e u‖ := PiLp.norm_apply_le (e u) (Fin.last n)
      simpa [LinearIsometryEquiv.norm_map] using h1
    have hpr : proj (e (y + t • w - x)) = proj (e (y - x)) + t • proj (e u) := by
      rw [hadd, hproj_add, hproj_add, hproj_smul, hproj_eLast, smul_zero, add_zero, hproj_smul]
    have hlip : |g (proj (e (y + t • w - x))) - g (proj (e (y - x)))| ≤ (L : ℝ) * (t * ‖u‖) := by
      have h1 := hg.dist_le_mul (proj (e (y + t • w - x))) (proj (e (y - x)))
      rw [Real.dist_eq, hpr, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.le] at h1
      rw [hpr]
      calc |g (proj (e (y - x)) + t • proj (e u)) - g (proj (e (y - x)))|
          ≤ (L : ℝ) * (t * ‖proj (e u)‖) := h1
        _ ≤ (L : ℝ) * (t * ‖e u‖) := by gcongr; exact hproj_norm (e u)
        _ = (L : ℝ) * (t * ‖u‖) := by rw [LinearIsometryEquiv.norm_map]
    have hprod : ((L : ℝ) + 1) * ‖u‖ ≤ 1 / 2 := by
      have hpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      calc ((L : ℝ) + 1) * ‖u‖
          ≤ ((L : ℝ) + 1) * ε := by gcongr
        _ ≤ ((L : ℝ) + 1) * (1 / (2 * ((L : ℝ) + 1))) := by gcongr
        _ = 1 / 2 := by field_simp
    dsimp only [φ]
    rw [hlast]
    have h1 : -(e u (Fin.last n)) ≤ ‖u‖ := neg_le.mp (neg_le_of_abs_le hcoord_le)
    have h2 : g (proj (e (y + t • w - x))) - g (proj (e (y - x))) ≤ (L : ℝ) * (t * ‖u‖) :=
      le_of_abs_le hlip
    nlinarith
  obtain ⟨R, hR, hballR⟩ := Metric.isOpen_iff.mp hU x hxU
  let r := R / 5
  let ε := 1 / (2 * ((L : ℝ) + 1))
  have hr : 0 < r := by positivity
  have hr5 : r = R / 5 := rfl
  have hε : 0 < ε := by positivity
  have hε_half : ε ≤ 1 / 2 := by
    dsimp only [ε]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [L.coe_nonneg]
  refine ⟨v, r, ε, hv_norm, hr, hε, hε_half, ?_⟩
  intro y hy w hw t ht htr
  have hw_norm : ‖w‖ ≤ 3 / 2 := by
    have h1 : dist w v < ε := hw
    rw [dist_eq_norm] at h1
    have := norm_sub_norm_le w v
    linarith
  have hy_in_U : y ∈ U := hballR (by rw [mem_ball] at hy ⊢; linarith)
  have hsub_in_U : y - t • w ∈ U := by
    apply hballR
    rw [mem_ball] at hy ⊢
    calc dist (y - t • w) x ≤ dist (y - t • w) y + dist y x := dist_triangle _ _ _
      _ = ‖t • w‖ + dist y x := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      _ = t * ‖w‖ + dist y x := by rw [norm_smul, Real.norm_of_nonneg ht.le]
      _ < r * (3 / 2) + 3 * r := by nlinarith
      _ < R := by dsimp only [r]; linarith
  have hadd_in_U : y + t • w ∈ U := by
    apply hballR
    rw [mem_ball] at hy ⊢
    calc dist (y + t • w) x ≤ dist (y + t • w) y + dist y x := dist_triangle _ _ _
      _ = ‖t • w‖ + dist y x := by rw [dist_eq_norm, add_sub_cancel_left]
      _ = t * ‖w‖ + dist y x := by rw [norm_smul, Real.norm_of_nonneg ht.le]
      _ < r * (3 / 2) + 3 * r := by nlinarith
      _ < R := by dsimp only [r]; linarith
  constructor
  · intro hycl
    rw [hΩ_iff _ hsub_in_U]
    have h1 := (hcl_iff y hy_in_U).mp hycl
    have h2 := hφ_step (y - t • w) w ε hε le_rfl hw t ht
    rw [sub_add_cancel] at h2
    linarith
  · intro hynΩ
    rw [hcl_iff _ hadd_in_U]
    have h1 : 0 ≤ φ y := by
      have := (hΩ_iff y hy_in_U).not.mp hynΩ
      linarith
    have h2 := hφ_step y w ε hε le_rfl hw t ht
    linarith

set_option maxHeartbeats 1600000 in
lemma exists_smooth_transverse_field {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB : Bornology.IsBounded Ω) (hLip : IsLipschitzDomain Ω) :
    ∃ (V : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      (ρ₀ ε₀ δ₀ M_V : ℝ) (L_V : NNReal),
      ContDiff ℝ ∞ V ∧ (∀ x, ‖V x‖ ≤ M_V) ∧ LipschitzWith L_V V ∧
      0 < ρ₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < δ₀ ∧ 0 < M_V ∧
      ∀ x, infDist x (frontier Ω) ≤ 2 * ρ₀ →
        ∀ z ∈ ball x (2 * ρ₀), ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ε₀,
          ∀ t : ℝ, 0 < t → t < δ₀ →
            (z ∈ closure Ω → z - t • (V x + u) ∈ Ω) ∧
            (z ∉ Ω → z + t • (V x + u) ∉ closure Ω) := by
  have hF_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded_isLipschitz hB hLip
  have hF_cpt : IsCompact (frontier Ω) :=
    isCompact_of_isClosed_isBounded isClosed_frontier (hB.closure.subset frontier_subset_closure)
  choose v r ε hv_norm hr hε hε_half hcone using fun (x : frontier Ω) =>
    local_outward_cone hLip x.2
  have hcover : frontier Ω ⊆ ⋃ x : frontier Ω, ball (x : EuclideanSpace ℝ (Fin (n + 1))) (r x) := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hr ⟨y, hy⟩)⟩
  obtain ⟨s, hs⟩ := hF_cpt.elim_finite_subcover
    (fun x : frontier Ω => ball (x : EuclideanSpace ℝ (Fin (n + 1))) (r x))
    (fun _ => isOpen_ball) hcover
  have hs_ne : s.Nonempty := by
    obtain ⟨y, hy⟩ := hF_ne
    obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp (hs hy)
    exact ⟨x, hx⟩
  let bump : frontier Ω → ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) :=
    fun x => ⟨r x, 2 * r x, hr x, by linarith [hr x]⟩
  let ψ : frontier Ω → EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun x y => (bump x) (y - (x : EuclideanSpace ℝ (Fin (n + 1))))
  let V : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y => ∑ x ∈ s, ψ x y • v x
  have hψ_contDiff : ∀ x, ContDiff ℝ ∞ (ψ x) := fun x =>
    (bump x).contDiff.comp (contDiff_id.sub contDiff_const)
  have hV_contDiff : ContDiff ℝ ∞ V :=
    ContDiff.sum fun x _ => (hψ_contDiff x).smul contDiff_const
  have hψ_compact : ∀ x, HasCompactSupport (ψ x) := fun x =>
    (bump x).hasCompactSupport.comp_homeomorph (Homeomorph.subRight (x : EuclideanSpace ℝ (Fin (n + 1))))
  have hV_compact : HasCompactSupport V := by
    refine HasCompactSupport.intro (K := ⋃ x ∈ s, closedBall (x : EuclideanSpace ℝ (Fin (n + 1))) (2 * r x))
      (s.isCompact_biUnion fun x _ => isCompact_closedBall _ _) (fun y hy => ?_)
    show ∑ x ∈ s, ψ x y • v x = 0
    refine Finset.sum_eq_zero fun x hx => ?_
    have hyx : y ∉ closedBall (x : EuclideanSpace ℝ (Fin (n + 1))) (2 * r x) :=
      fun h => hy (mem_iUnion₂.mpr ⟨x, hx, h⟩)
    have h0 : ψ x y = 0 := by
      apply (bump x).zero_of_le_dist
      rw [mem_closedBall, not_le] at hyx
      rw [dist_zero_right, ← dist_eq_norm]
      exact hyx.le
    rw [h0, zero_smul]
  have hV_lip : ∃ L_V : NNReal, LipschitzWith L_V V := by
    have hcont : Continuous (fderiv ℝ V) := hV_contDiff.continuous_fderiv (by simp)
    have hsupp : HasCompactSupport (fderiv ℝ V) := hV_compact.fderiv ℝ
    obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcont
    refine ⟨⟨max C 0, le_max_right _ _⟩, ?_⟩
    exact lipschitzWith_of_nnnorm_fderiv_le (hV_contDiff.differentiable (by simp)) fun x => by
      change ‖fderiv ℝ V x‖ ≤ max C 0
      exact (hC x).trans (le_max_left _ _)
  obtain ⟨L_V, hL_V⟩ := hV_lip
  let M_V : ℝ := (s.card : ℝ) + 1
  have hM_V_pos : 0 < M_V := by positivity
  have hV_bound : ∀ y, ‖V y‖ ≤ M_V := by
    intro y
    calc ‖V y‖ ≤ ∑ x ∈ s, ‖ψ x y • v x‖ := norm_sum_le _ _
      _ = ∑ x ∈ s, |ψ x y| * ‖v x‖ := by simp [norm_smul]
      _ ≤ ∑ _x ∈ s, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          rw [hv_norm x, mul_one, abs_of_nonneg (bump x).nonneg]
          exact (bump x).le_one
      _ = (s.card : ℝ) := by simp
      _ ≤ M_V := by dsimp only [M_V]; linarith
  let S : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⋃ x ∈ s, ball (x : EuclideanSpace ℝ (Fin (n + 1))) (r x)
  have hS_open : IsOpen S := isOpen_biUnion fun _ _ => isOpen_ball
  have hF_sub_S : frontier Ω ⊆ S := hs
  have hρ_ex : ∃ ρ₁ > 0, ∀ y, infDist y (frontier Ω) ≤ 2 * ρ₁ → y ∈ S := by
    by_cases hSc : Sᶜ.Nonempty
    · obtain ⟨y₀, hy₀, hmin⟩ := hF_cpt.exists_isMinOn hF_ne
        (continuous_infDist_pt Sᶜ).continuousOn
      have hpos : 0 < infDist y₀ Sᶜ := by
        exact (hS_open.isClosed_compl.notMem_iff_infDist_pos hSc).mp (fun h => h (hF_sub_S hy₀))
      refine ⟨infDist y₀ Sᶜ / 4, by positivity, fun y hy => ?_⟩
      obtain ⟨p, hp, hdp⟩ := hF_cpt.exists_infDist_eq_dist hF_ne y
      have hpy : dist y p ≤ infDist y₀ Sᶜ / 2 := by linarith
      have hpS : infDist y₀ Sᶜ ≤ infDist p Sᶜ := hmin hp
      by_contra hyS
      have h1 : infDist p Sᶜ ≤ dist p y := infDist_le_dist_of_mem hyS
      rw [dist_comm] at h1
      linarith
    · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hSc
      exact ⟨1, one_pos, fun y _ => by rw [hSc]; trivial⟩
  obtain ⟨ρ₁, hρ₁, hρ₁S⟩ := hρ_ex
  let r_min : ℝ := s.inf' hs_ne r
  have hr_min : 0 < r_min := by
    rw [Finset.lt_inf'_iff]
    exact fun x _ => hr x
  let ε_min : ℝ := s.inf' hs_ne ε
  have hε_min : 0 < ε_min := by
    rw [Finset.lt_inf'_iff]
    exact fun x _ => hε x
  let ρ₀ : ℝ := min ρ₁ (r_min / 4)
  have hρ₀ : 0 < ρ₀ := lt_min hρ₁ (by positivity)
  let ε₀ : ℝ := ε_min / 2
  have hε₀ : 0 < ε₀ := half_pos hε_min
  have hε₀_le : ε₀ ≤ 1 := by
    obtain ⟨x_any, hx_any⟩ := hs_ne
    have h1 : ε_min ≤ ε x_any := Finset.inf'_le ε hx_any
    show ε_min / 2 ≤ 1
    linarith [hε_half x_any]
  let δ₀ : ℝ := min (r_min / (4 * (M_V + 1))) (r_min / 2)
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by positivity)
  refine ⟨V, ρ₀, ε₀, δ₀, M_V, L_V, hV_contDiff, hV_bound, hL_V, hρ₀, hε₀, hε₀_le, hδ₀, hM_V_pos, ?_⟩
  intro x hx z hz u hu t ht htδ
  have hxS : x ∈ S := hρ₁S x (by linarith [min_le_left ρ₁ (r_min / 4)])
  obtain ⟨x₀, hx₀s, hx₀ball⟩ := mem_iUnion₂.mp hxS
  have hψ_x₀ : ψ x₀ x = 1 := by
    apply (bump x₀).one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    exact le_of_lt hx₀ball
  let sum_ψ : ℝ := ∑ i ∈ s, ψ i x
  have hsum_ge_one : 1 ≤ sum_ψ := by
    calc (1 : ℝ) = ψ x₀ x := hψ_x₀.symm
      _ ≤ ∑ i ∈ s, ψ i x := Finset.single_le_sum (f := fun i => ψ i x) (fun i _ => (bump i).nonneg) hx₀s
  have hsum_pos : 0 < sum_ψ := by linarith
  let w : frontier Ω → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun i => v i + (sum_ψ⁻¹) • u
  have hw_ball : ∀ i ∈ s, w i ∈ ball (v i) (ε i) := by
    intro i hi
    rw [mem_ball, dist_eq_norm, show w i - v i = sum_ψ⁻¹ • u by simp [w], norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hsum_pos.le)]
    have hu_norm : ‖u‖ < ε₀ := by simpa [mem_ball] using hu
    have hεi : ε_min ≤ ε i := Finset.inf'_le r hi |> fun _ => Finset.inf'_le ε hi
    calc sum_ψ⁻¹ * ‖u‖ ≤ 1 * ‖u‖ := by
            gcongr; exact inv_le_one_of_one_le₀ hsum_ge_one
      _ = ‖u‖ := one_mul _
      _ < ε₀ := hu_norm
      _ < ε_min := half_lt_self hε_min
      _ ≤ ε i := hεi
  have hw_norm : ∀ i ∈ s, ‖w i‖ ≤ 2 := by
    intro i hi
    have h1 : dist (w i) (v i) < ε i := hw_ball i hi
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_norm_le (w i) (v i)
    linarith [hv_norm i, hε_half i]
  have hsum_w : ∑ i ∈ s, ψ i x • w i = V x + u := by
    simp only [w, smul_add, Finset.sum_add_distrib, V, ← Finset.sum_smul, smul_smul]
    have h1 : (∑ i ∈ s, ψ i x) * sum_ψ⁻¹ = 1 := mul_inv_cancel₀ hsum_pos.ne'
    rw [← Finset.sum_mul, h1, one_smul]
  have hsum_bound : ∀ t' : Finset (frontier Ω), t' ⊆ s →
      ‖t • ∑ i ∈ t', ψ i x • w i‖ < r_min / 2 := by
    intro t' ht'
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    have h1 : ‖∑ i ∈ t', ψ i x • w i‖ ≤ 2 * (s.card : ℝ) := by
      calc ‖∑ i ∈ t', ψ i x • w i‖
          ≤ ∑ i ∈ t', ‖ψ i x • w i‖ := norm_sum_le _ _
        _ = ∑ i ∈ t', |ψ i x| * ‖w i‖ := by simp [norm_smul]
        _ ≤ ∑ _i ∈ t', (2 : ℝ) := by
            apply Finset.sum_le_sum
            intro i hi
            rw [abs_of_nonneg (bump i).nonneg]
            calc ψ i x * ‖w i‖ ≤ 1 * 2 := mul_le_mul (bump i).le_one (hw_norm i (ht' hi))
                  (norm_nonneg _) zero_le_one
              _ = 2 := one_mul 2
        _ = 2 * (t'.card : ℝ) := by simp [mul_comm]
        _ ≤ 2 * (s.card : ℝ) := by first | (gcongr; exact Finset.card_le_card ht') | gcongr
    have ht_lt : t < r_min / (4 * (M_V + 1)) := lt_of_lt_of_le htδ (min_le_left _ _)
    calc t * ‖∑ i ∈ t', ψ i x • w i‖
        ≤ t * (2 * (s.card : ℝ)) := by gcongr
      _ ≤ t * (2 * (M_V + 1)) := by
          gcongr; dsimp only [M_V]; linarith
      _ < (r_min / (4 * (M_V + 1))) * (2 * (M_V + 1)) := by
          apply mul_lt_mul_of_pos_right ht_lt (by positivity)
      _ = r_min / 2 := by field_simp; norm_num
  have hstep_pos_mem : ∀ i ∈ s, ∀ p : EuclideanSpace ℝ (Fin (n + 1)),
      dist p x < r_min → 0 < ψ i x →
      (p ∈ closure Ω → p - (t * ψ i x) • w i ∈ Ω) ∧
      (p ∉ Ω → p + (t * ψ i x) • w i ∉ closure Ω) := by
    intro i hi p hp hψpos
    have hxi : dist x (i : EuclideanSpace ℝ (Fin (n + 1))) < 2 * r i := by
      have hmem : x - (i : EuclideanSpace ℝ (Fin (n + 1))) ∈ Function.support (bump i) :=
        hψpos.ne'
      rw [(bump i).support_eq, mem_ball_zero_iff, ← dist_eq_norm] at hmem
      exact hmem
    have hp_ball : p ∈ ball (i : EuclideanSpace ℝ (Fin (n + 1))) (3 * r i) := by
      rw [mem_ball]
      have hri : r_min ≤ r i := Finset.inf'_le r hi
      calc dist p i ≤ dist p x + dist x i := dist_triangle _ _ _
        _ < r_min + 2 * r i := add_lt_add hp hxi
        _ ≤ 3 * r i := by linarith
    have htψ_pos : 0 < t * ψ i x := mul_pos ht hψpos
    have htψ_lt : t * ψ i x < r i := by
      have hri : r_min ≤ r i := Finset.inf'_le r hi
      calc t * ψ i x ≤ t * 1 := mul_le_mul_of_nonneg_left (bump i).le_one ht.le
        _ = t := mul_one t
        _ < r_min / 2 := lt_of_lt_of_le htδ (min_le_right _ _)
        _ < r i := by linarith
    exact hcone i p hp_ball (w i) (hw_ball i hi) (t * ψ i x) htψ_pos htψ_lt
  have hzx : dist z x < r_min / 2 := by
    rw [mem_ball] at hz
    have : ρ₀ ≤ r_min / 4 := min_le_right _ _
    linarith
  -- Induction over Finset subsets of s
  have hind_in : ∀ t' : Finset (frontier Ω), t' ⊆ s →
      (z ∈ closure Ω →
        z - t • ∑ i ∈ t', ψ i x • w i ∈ if x₀ ∈ t' then Ω else closure Ω) := by
    intro t'
    induction t' using Finset.induction_on with
    | empty =>
      intro _ hzcl
      simpa using hzcl
    | insert a t' ha ih =>
      intro hsub hzcl
      have ha_s : a ∈ s := hsub (Finset.mem_insert_self a t')
      have ht'_s : t' ⊆ s := Finset.Subset.trans (Finset.subset_insert a t') hsub
      have hprev := ih ht'_s hzcl
      set p := z - t • ∑ i ∈ t', ψ i x • w i
      have hp_dist : dist p x < r_min := by
        calc dist p x ≤ dist p z + dist z x := dist_triangle _ _ _
          _ = ‖t • ∑ i ∈ t', ψ i x • w i‖ + dist z x := by
              rw [dist_eq_norm, show p - z = -(t • ∑ i ∈ t', ψ i x • w i) by simp [p], norm_neg]
          _ < r_min / 2 + r_min / 2 := add_lt_add (hsum_bound t' ht'_s) hzx
          _ = r_min := add_halves r_min
      have heq : z - t • ∑ i ∈ insert a t', ψ i x • w i = p - (t * ψ a x) • w a := by
        rw [Finset.sum_insert ha, smul_add, smul_smul]; simp only [p]; abel
      rw [heq]
      have hp_cl : p ∈ closure Ω := by
        split_ifs at hprev
        · exact subset_closure hprev
        · exact hprev
      by_cases hψa : 0 < ψ a x
      · have hres := (hstep_pos_mem a ha_s p hp_dist hψa).1 hp_cl
        split_ifs
        · exact hres
        · exact subset_closure hres
      · have hψa0 : ψ a x = 0 := le_antisymm (not_lt.mp hψa) (bump a).nonneg
        have hax₀ : a ≠ x₀ := by
          intro h; subst h; linarith [hψ_x₀]
        simp only [hψa0, mul_zero, zero_smul, sub_zero, Finset.mem_insert, hax₀.symm, false_or]
        exact hprev
  have hind_out : ∀ t' : Finset (frontier Ω), t' ⊆ s →
      (z ∉ Ω →
        z + t • ∑ i ∈ t', ψ i x • w i ∉ if x₀ ∈ t' then closure Ω else Ω) := by
    intro t'
    induction t' using Finset.induction_on with
    | empty =>
      intro _ hznΩ
      simpa using hznΩ
    | insert a t' ha ih =>
      intro hsub hznΩ
      have ha_s : a ∈ s := hsub (Finset.mem_insert_self a t')
      have ht'_s : t' ⊆ s := Finset.Subset.trans (Finset.subset_insert a t') hsub
      have hprev := ih ht'_s hznΩ
      set p := z + t • ∑ i ∈ t', ψ i x • w i
      have hp_dist : dist p x < r_min := by
        calc dist p x ≤ dist p z + dist z x := dist_triangle _ _ _
          _ = ‖t • ∑ i ∈ t', ψ i x • w i‖ + dist z x := by
              rw [dist_eq_norm, show p - z = t • ∑ i ∈ t', ψ i x • w i by simp [p]]
          _ < r_min / 2 + r_min / 2 := add_lt_add (hsum_bound t' ht'_s) hzx
          _ = r_min := add_halves r_min
      have heq : z + t • ∑ i ∈ insert a t', ψ i x • w i = p + (t * ψ a x) • w a := by
        rw [Finset.sum_insert ha, smul_add, smul_smul]; simp only [p]; abel
      rw [heq]
      have hp_nΩ : p ∉ Ω := by
        split_ifs at hprev
        · exact fun h => hprev (subset_closure h)
        · exact hprev
      by_cases hψa : 0 < ψ a x
      · have hres := (hstep_pos_mem a ha_s p hp_dist hψa).2 hp_nΩ
        split_ifs
        · exact hres
        · exact fun h => hres (subset_closure h)
      · have hψa0 : ψ a x = 0 := le_antisymm (not_lt.mp hψa) (bump a).nonneg
        have hax₀ : a ≠ x₀ := by
          intro h; subst h; linarith [hψ_x₀]
        simp only [hψa0, mul_zero, zero_smul, add_zero, Finset.mem_insert, hax₀.symm, false_or]
        exact hprev
  constructor
  · intro hzcl
    have h := hind_in s Subset.rfl hzcl
    rw [if_pos hx₀s, hsum_w] at h
    exact h
  · intro hznΩ
    have h := hind_out s Subset.rfl hznΩ
    rw [if_pos hx₀s, hsum_w] at h
    exact h

/-! Section 2: Signed distance and mollification -/

noncomputable def signedDist {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  infDist y (closure Ω) - infDist y Ωᶜ

lemma lipschitzWith_signedDist {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    LipschitzWith 2 (signedDist Ω) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq]
  have h1 := (lipschitz_infDist_pt (s := closure Ω)).dist_le_mul x y
  have h2 := (lipschitz_infDist_pt (s := Ωᶜ)).dist_le_mul x y
  rw [Real.dist_eq] at h1 h2
  simp only [NNReal.coe_one, one_mul, NNReal.coe_ofNat] at h1 h2 ⊢
  dsimp only [signedDist]
  have htri : |infDist x (closure Ω) - infDist x Ωᶜ - (infDist y (closure Ω) - infDist y Ωᶜ)| ≤
      |infDist x (closure Ω) - infDist y (closure Ω)| + |infDist x Ωᶜ - infDist y Ωᶜ| := by
    calc |infDist x (closure Ω) - infDist x Ωᶜ - (infDist y (closure Ω) - infDist y Ωᶜ)|
        = |(infDist x (closure Ω) - infDist y (closure Ω)) - (infDist x Ωᶜ - infDist y Ωᶜ)| := by ring_nf
      _ ≤ |infDist x (closure Ω) - infDist y (closure Ω)| + |infDist x Ωᶜ - infDist y Ωᶜ| :=
          abs_sub _ _
  linarith

lemma abs_signedDist_eq_infDist_frontier {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB : Bornology.IsBounded Ω) (hLip : IsLipschitzDomain Ω)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    |signedDist Ω y| = infDist y (frontier Ω) := by
  have hF_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded_isLipschitz hB hLip
  have hcl_ne : (closure Ω).Nonempty := hLip.2.1.nonempty.closure
  have hcompl_ne : Ωᶜ.Nonempty := hF_ne.mono (by rw [hLip.1.frontier_eq]; exact fun _ ha => ha.2)
  have hseg : ∀ a b : EuclideanSpace ℝ (Fin (n + 1)),
      a ∈ Ω → b ∉ Ω → ∃ p ∈ frontier Ω, dist a p ≤ dist a b := by
    intro a b ha hb
    let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t => (1 - t) • a + t • b
    let S := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ Ω}
    have hS_ne : S.Nonempty := ⟨1, ⟨by simp, by simpa [γ] using hb⟩⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    let t₀ := sInf S
    have ht₀_mem : t₀ ∈ Icc (0 : ℝ) 1 := by
      refine ⟨le_csInf hS_ne fun t ht => ht.1.1, csInf_le hS_bdd ⟨by simp, by simpa [γ] using hb⟩⟩
    have hγ_cont : Continuous γ := by fun_prop
    have ht₀_nΩ : γ t₀ ∉ Ω := by
      have hS_closed : IsClosed S := isClosed_Icc.inter (hLip.1.isClosed_compl.preimage hγ_cont)
      exact (hS_closed.csInf_mem hS_ne hS_bdd).2
    have ht₀_pos : 0 < t₀ := by
      by_contra h0
      have : t₀ = 0 := le_antisymm (not_lt.mp h0) ht₀_mem.1
      rw [this] at ht₀_nΩ
      exact ht₀_nΩ (by simpa [γ] using ha)
    have ht₀_cl : γ t₀ ∈ closure Ω := by
      rw [Metric.mem_closure_iff]
      intro δ hδ
      have hten := hγ_cont.continuousAt (x := t₀)
      rw [Metric.continuousAt_iff] at hten
      obtain ⟨η, hη, hηδ⟩ := hten δ hδ
      let t₁ := max 0 (t₀ - η / 2)
      have ht₁_lt : t₁ < t₀ := max_lt ht₀_pos (by linarith)
      have ht₁_mem : t₁ ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, le_trans ht₁_lt.le ht₀_mem.2⟩
      have ht₁_Ω : γ t₁ ∈ Ω := by
        by_contra h
        exact absurd (csInf_le hS_bdd ⟨ht₁_mem, h⟩) (not_le_of_gt ht₁_lt)
      refine ⟨γ t₁, ht₁_Ω, ?_⟩
      rw [dist_comm]
      apply hηδ
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt)]
      have : t₀ - η / 2 ≤ t₁ := le_max_right _ _
      linarith
    refine ⟨γ t₀, ?_, ?_⟩
    · rw [hLip.1.frontier_eq]; exact ⟨ht₀_cl, ht₀_nΩ⟩
    · rw [dist_eq_norm, dist_eq_norm]
      have heq : a - γ t₀ = t₀ • (a - b) := by
        dsimp only [γ]; module
      rw [heq, norm_smul, Real.norm_of_nonneg ht₀_mem.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht₀_mem.2
  by_cases hyΩ : y ∈ Ω
  · have h1 : infDist y (closure Ω) = 0 := infDist_zero_of_mem (subset_closure hyΩ)
    have h2 : infDist y Ωᶜ = infDist y (frontier Ω) := by
      apply le_antisymm
      · exact infDist_le_infDist_of_subset (by rw [hLip.1.frontier_eq]; exact fun _ ha => ha.2) hF_ne
      · rw [le_infDist hcompl_ne]
        intro b hb
        obtain ⟨p, hp, hdp⟩ := hseg y b hyΩ hb
        exact le_trans (infDist_le_dist_of_mem hp) hdp
    rw [signedDist, h1, zero_sub, abs_neg, abs_of_nonneg infDist_nonneg, h2]
  · by_cases hycl : y ∈ closure Ω
    · have h1 : infDist y (closure Ω) = 0 := infDist_zero_of_mem hycl
      have h2 : infDist y Ωᶜ = 0 := infDist_zero_of_mem hyΩ
      have h3 : infDist y (frontier Ω) = 0 :=
        infDist_zero_of_mem (by rw [hLip.1.frontier_eq]; exact ⟨hycl, hyΩ⟩)
      rw [signedDist, h1, h2, sub_self, abs_zero, h3]
    · have h1 : infDist y Ωᶜ = 0 := infDist_zero_of_mem hyΩ
      have h2 : infDist y (closure Ω) = infDist y (frontier Ω) := by
        apply le_antisymm
        · exact infDist_le_infDist_of_subset frontier_subset_closure hF_ne
        · rw [le_infDist hcl_ne]
          intro a ha
          rw [Metric.mem_closure_iff] at ha
          apply le_of_forall_pos_le_add
          intro δ hδ
          obtain ⟨a', ha', hda⟩ := ha δ hδ
          obtain ⟨p, hp, hdp⟩ := hseg a' y ha' hyΩ
          rw [dist_comm] at hdp ⊢
          calc infDist y (frontier Ω) ≤ dist y a' := by
                have hseg2 : ∃ q ∈ frontier Ω, dist y q ≤ dist y a' := by
                  -- segment from a' to y: dist a' p + dist p y = dist a' y, Wait: p is on segment
                  -- easier: just apply le_infDist directly with dist y a'
                  let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t => (1 - t) • y + t • a'
                  let S := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ closure Ω}
                  have hS_ne : S.Nonempty := ⟨1, ⟨by simp, by simpa [γ] using subset_closure ha'⟩⟩
                  have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
                  let t₀ := sInf S
                  have ht₀_mem : t₀ ∈ Icc (0 : ℝ) 1 :=
                    ⟨le_csInf hS_ne fun t ht => ht.1.1,
                     csInf_le hS_bdd ⟨by simp, by simpa [γ] using subset_closure ha'⟩⟩
                  have hγ_cont : Continuous γ := by fun_prop
                  have ht₀_cl : γ t₀ ∈ closure Ω :=
                    (isClosed_Icc.inter (isClosed_closure.preimage hγ_cont)).csInf_mem hS_ne hS_bdd |>.2
                  have ht₀_pos : 0 < t₀ := by
                    by_contra h0
                    have : t₀ = 0 := le_antisymm (not_lt.mp h0) ht₀_mem.1
                    rw [this] at ht₀_cl
                    exact hycl (by simpa [γ] using ht₀_cl)
                  have ht₀_nΩ : γ t₀ ∉ Ω := by
                    intro hmem
                    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp (hLip.1.preimage hγ_cont) t₀ hmem
                    let t₁ := max 0 (t₀ - η / 2)
                    have ht₁_lt : t₁ < t₀ := max_lt ht₀_pos (by linarith)
                    have ht₁_mem : t₁ ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, le_trans ht₁_lt.le ht₀_mem.2⟩
                    have ht₁_in : γ t₁ ∈ Ω := by
                      apply hball
                      rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt)]
                      linarith [le_max_right (0 : ℝ) (t₀ - η / 2)]
                    exact absurd (csInf_le hS_bdd ⟨ht₁_mem, subset_closure ht₁_in⟩) (not_le_of_gt ht₁_lt)
                  refine ⟨γ t₀, by rw [hLip.1.frontier_eq]; exact ⟨ht₀_cl, ht₀_nΩ⟩, ?_⟩
                  rw [dist_eq_norm, dist_eq_norm, show y - γ t₀ = t₀ • (y - a') by dsimp only [γ]; module,
                    norm_smul, Real.norm_of_nonneg ht₀_mem.1]
                  exact mul_le_of_le_one_left (norm_nonneg _) ht₀_mem.2
                obtain ⟨q, hq, hdq⟩ := hseg2
                exact le_trans (infDist_le_dist_of_mem hq) hdq
            _ ≤ dist y a + dist a a' := dist_triangle _ _ _
            _ ≤ dist a y + δ := by rw [dist_comm y a]; linarith
      rw [signedDist, h1, sub_zero, abs_of_nonneg infDist_nonneg, h2]

lemma signedDist_growth {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB : Bornology.IsBounded Ω) (hLip : IsLipschitzDomain Ω)
    {x z w : EuclideanSpace ℝ (Fin (n + 1))} {ρ₀ ε₀ δ₀ t : ℝ}
    (hρ₀ : 0 < ρ₀) (hε₀ : 0 < ε₀) (ht : 0 < t) (htδ : t < δ₀)
    (hcone : ∀ z' ∈ ball x (2 * ρ₀), ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ε₀,
      ∀ s : ℝ, 0 < s → s < δ₀ →
        (z' ∈ closure Ω → z' - s • (w + u) ∈ Ω) ∧
        (z' ∉ Ω → z' + s • (w + u) ∉ closure Ω))
    (hx : infDist x (frontier Ω) < ρ₀ / 2)
    (hz : dist z x < ρ₀ / 2)
    (hzw : dist (z + t • w) x < ρ₀ / 2) :
    signedDist Ω (z + t • w) - signedDist Ω z ≥ ε₀ * t := by
  have hF_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded_isLipschitz hB hLip
  have hcl_ne : (closure Ω).Nonempty := hLip.2.1.nonempty.closure
  have hcompl_ne : Ωᶜ.Nonempty := hF_ne.mono (by rw [hLip.1.frontier_eq]; exact fun _ ha => ha.2)
  have hcase1 : z + t • w ∈ Ω → signedDist Ω (z + t • w) - signedDist Ω z ≥ ε₀ * t := by
    intro hztΩ
    have hzΩ : z ∈ Ω := by
      by_contra hzn
      have hz_ball : z ∈ ball x (2 * ρ₀) := by rw [mem_ball]; linarith
      have := (hcone z hz_ball 0 (mem_ball_self hε₀) t ht htδ).2 hzn
      rw [add_zero] at this
      exact this (subset_closure hztΩ)
    obtain ⟨p, hp, hdp⟩ := hLip.1.isClosed_compl.exists_infDist_eq_dist hcompl_ne z
    have hdp_lt : dist z p < ρ₀ := by
      rw [← hdp]
      calc infDist z Ωᶜ ≤ infDist z (frontier Ω) :=
            infDist_le_infDist_of_subset (by rw [hLip.1.frontier_eq]; exact fun _ ha => ha.2) hF_ne
        _ ≤ infDist x (frontier Ω) + dist z x := infDist_le_infDist_add_dist
        _ < ρ₀ / 2 + ρ₀ / 2 := add_lt_add hx hz
        _ = ρ₀ := add_halves ρ₀
    have hp_ball : p ∈ ball x (2 * ρ₀) := by
      rw [mem_ball]
      calc dist p x ≤ dist p z + dist z x := dist_triangle _ _ _
        _ = dist z p + dist z x := by rw [dist_comm]
        _ < ρ₀ + ρ₀ / 2 := add_lt_add hdp_lt hz
        _ < 2 * ρ₀ := by linarith
    have hball_out : ball (p + t • w) (t * ε₀) ⊆ Ωᶜ := by
      intro q hq
      rw [mem_ball, dist_eq_norm] at hq
      let u := t⁻¹ • (q - (p + t • w))
      have hu : u ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ε₀ := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
        rw [inv_mul_lt_iff₀ ht]; linarith
      have hq_eq : q = p + t • (w + u) := by
        dsimp only [u]; rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]; abel
      rw [hq_eq]
      intro hmem
      exact (hcone p hp_ball u hu t ht htδ).2 hp (subset_closure hmem)
    have hdist_ge : t * ε₀ ≤ dist z p := by
      by_contra hlt
      push_neg at hlt
      have hmem : z + t • w ∈ ball (p + t • w) (t * ε₀) := by
        rw [mem_ball, dist_eq_norm, add_sub_add_right_eq_sub, ← dist_eq_norm]
        exact hlt
      exact hball_out hmem hztΩ
    have hinf_le : infDist (z + t • w) Ωᶜ ≤ dist z p - t * ε₀ := by
      apply le_of_forall_pos_le_add
      intro η hη
      let r := max 0 (t * ε₀ - η)
      have hr_lt : r < t * ε₀ := max_lt (mul_pos ht hε₀) (by linarith)
      have hr_nonneg : 0 ≤ r := le_max_left _ _
      have hzp_pos : 0 < dist z p := lt_of_lt_of_le (mul_pos ht hε₀) hdist_ge
      let q := (p + t • w) + (r / dist z p) • (z - p)
      have hq_mem : q ∈ Ωᶜ := by
        apply hball_out
        rw [mem_ball, dist_eq_norm, show q - (p + t • w) = (r / dist z p) • (z - p) by simp [q],
          norm_smul, Real.norm_of_nonneg (div_nonneg hr_nonneg hzp_pos.le), ← dist_eq_norm,
          div_mul_cancel₀ _ hzp_pos.ne']
        exact hr_lt
      have hdq : dist (z + t • w) q = dist z p - r := by
        rw [dist_eq_norm]
        have heq : (z + t • w) - q = (1 - r / dist z p) • (z - p) := by
          dsimp only [q]; module
        rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hzp_pos).mpr (by linarith))),
          ← dist_eq_norm, sub_mul, one_mul, div_mul_cancel₀ _ hzp_pos.ne']
      calc infDist (z + t • w) Ωᶜ ≤ dist (z + t • w) q := infDist_le_dist_of_mem hq_mem
        _ = dist z p - r := hdq
        _ ≤ dist z p - t * ε₀ + η := by linarith [le_max_right (0 : ℝ) (t * ε₀ - η)]
    rw [signedDist, signedDist, infDist_zero_of_mem (subset_closure hztΩ),
      infDist_zero_of_mem (subset_closure hzΩ)]
    linarith
  have hcase2 : z ∉ closure Ω → signedDist Ω (z + t • w) - signedDist Ω z ≥ ε₀ * t := by
    intro hzncl
    have hzt_ncl : z + t • w ∉ closure Ω := by
      have hz_ball : z ∈ ball x (2 * ρ₀) := by rw [mem_ball]; linarith
      exact (hcone z hz_ball 0 (mem_ball_self hε₀) t ht htδ).2 (fun h => hzncl (subset_closure h)) |>
        fun h => by rwa [add_zero] at h
    obtain ⟨q, hq, hdq⟩ := isClosed_closure.exists_infDist_eq_dist hcl_ne (z + t • w)
    have hdq_lt : dist (z + t • w) q < ρ₀ := by
      rw [← hdq]
      calc infDist (z + t • w) (closure Ω) ≤ infDist (z + t • w) (frontier Ω) :=
            infDist_le_infDist_of_subset frontier_subset_closure hF_ne
        _ ≤ infDist x (frontier Ω) + dist (z + t • w) x := infDist_le_infDist_add_dist
        _ < ρ₀ / 2 + ρ₀ / 2 := add_lt_add hx hzw
        _ = ρ₀ := add_halves ρ₀
    have hq_ball : q ∈ ball x (2 * ρ₀) := by
      rw [mem_ball]
      calc dist q x ≤ dist q (z + t • w) + dist (z + t • w) x := dist_triangle _ _ _
        _ = dist (z + t • w) q + dist (z + t • w) x := by rw [dist_comm]
        _ < ρ₀ + ρ₀ / 2 := add_lt_add hdq_lt hzw
        _ < 2 * ρ₀ := by linarith
    have hball_in : ball (q - t • w) (t * ε₀) ⊆ closure Ω := by
      intro p hp
      rw [mem_ball, dist_eq_norm] at hp
      let u := t⁻¹ • ((q - t • w) - p)
      have hu : u ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ε₀ := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
          norm_sub_rev, inv_mul_lt_iff₀ ht]
        linarith
      have hp_eq : p = q - t • (w + u) := by
        dsimp only [u]; rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]; abel
      rw [hp_eq]
      exact subset_closure ((hcone q hq_ball u hu t ht htδ).1 hq)
    have hdist_ge : t * ε₀ ≤ dist (z + t • w) q := by
      by_contra hlt
      push_neg at hlt
      have hmem : z ∈ ball (q - t • w) (t * ε₀) := by
        rw [mem_ball, dist_eq_norm]
        have : z - (q - t • w) = (z + t • w) - q := by abel
        rw [this, ← dist_eq_norm]
        exact hlt
      exact hzncl (hball_in hmem)
    have hinf_le : infDist z (closure Ω) ≤ dist (z + t • w) q - t * ε₀ := by
      apply le_of_forall_pos_le_add
      intro η hη
      let r := max 0 (t * ε₀ - η)
      have hr_lt : r < t * ε₀ := max_lt (mul_pos ht hε₀) (by linarith)
      have hr_nonneg : 0 ≤ r := le_max_left _ _
      have hzq_pos : 0 < dist (z + t • w) q := lt_of_lt_of_le (mul_pos ht hε₀) hdist_ge
      let p := (q - t • w) + (r / dist (z + t • w) q) • ((z + t • w) - q)
      have hp_mem : p ∈ closure Ω := by
        apply hball_in
        rw [mem_ball, dist_eq_norm,
          show p - (q - t • w) = (r / dist (z + t • w) q) • ((z + t • w) - q) by simp [p],
          norm_smul, Real.norm_of_nonneg (div_nonneg hr_nonneg hzq_pos.le), ← dist_eq_norm,
          div_mul_cancel₀ _ hzq_pos.ne']
        exact hr_lt
      have hdp : dist z p = dist (z + t • w) q - r := by
        rw [dist_eq_norm]
        have heq : z - p = (1 - r / dist (z + t • w) q) • ((z + t • w) - q) := by
          dsimp only [p]; module
        rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hzq_pos).mpr (by linarith))),
          ← dist_eq_norm, sub_mul, one_mul, div_mul_cancel₀ _ hzq_pos.ne']
      calc infDist z (closure Ω) ≤ dist z p := infDist_le_dist_of_mem hp_mem
        _ = dist (z + t • w) q - r := hdp
        _ ≤ dist (z + t • w) q - t * ε₀ + η := by linarith [le_max_right (0 : ℝ) (t * ε₀ - η)]
    rw [signedDist, signedDist, infDist_zero_of_mem (show z + t • w ∈ Ωᶜ from fun h => hzt_ncl (subset_closure h)),
      infDist_zero_of_mem (show z ∈ Ωᶜ from fun h => hzncl (subset_closure h))]
    linarith
  by_cases h1 : z + t • w ∈ Ω
  · exact hcase1 h1
  · by_cases h2 : z ∉ closure Ω
    · exact hcase2 h2
    · push_neg at h2
      -- z ∈ closure Ω and z + t • w ∉ Ω
      let φ : ℝ → ℝ := fun s => signedDist Ω (z + s • w)
      have hφ_cont : Continuous φ := (lipschitzWith_signedDist Ω).continuous.comp (by fun_prop)
      have hφ0 : φ 0 ≤ 0 := by
        simp only [φ, zero_smul, add_zero, signedDist, infDist_zero_of_mem h2, zero_sub]
        linarith [infDist_nonneg (x := z) (s := Ωᶜ)]
      have hφt : 0 ≤ φ t := by
        simp only [φ, signedDist, infDist_zero_of_mem (show z + t • w ∈ Ωᶜ from h1), sub_zero]
        exact infDist_nonneg
      obtain ⟨s₀, hs₀, hφs₀⟩ := intermediate_value_Icc ht.le hφ_cont.continuousOn ⟨hφ0, hφt⟩
      set z₀ := z + s₀ • w
      have hz₀_fr : z₀ ∈ frontier Ω := by
        have habs := abs_signedDist_eq_infDist_frontier hB hLip z₀
        have h0 : signedDist Ω z₀ = 0 := hφs₀
        rw [h0, abs_zero] at habs
        exact (isClosed_frontier.mem_iff_infDist_zero hF_ne).mpr habs.symm
      have hz₀_ball : z₀ ∈ ball x (2 * ρ₀) := by
        rw [mem_ball]
        have hconv : z₀ = (1 - s₀ / t) • z + (s₀ / t) • (z + t • w) := by
          dsimp only [z₀]; rw [smul_add, smul_smul, div_mul_cancel₀ _ ht.ne']; module
        have hs0 : 0 ≤ s₀ / t := div_nonneg hs₀.1 ht.le
        have hs1 : s₀ / t ≤ 1 := (div_le_one ht).mpr hs₀.2
        have h1' : dist z₀ x ≤ (1 - s₀ / t) * dist z x + (s₀ / t) * dist (z + t • w) x := by
          rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
          have heq : z₀ - x = (1 - s₀ / t) • (z - x) + (s₀ / t) • ((z + t • w) - x) := by
            rw [hconv]; module
          rw [heq]
          calc ‖(1 - s₀ / t) • (z - x) + (s₀ / t) • ((z + t • w) - x)‖
              ≤ ‖(1 - s₀ / t) • (z - x)‖ + ‖(s₀ / t) • ((z + t • w) - x)‖ := norm_add_le _ _
            _ = (1 - s₀ / t) * ‖z - x‖ + (s₀ / t) * ‖(z + t • w) - x‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                  Real.norm_of_nonneg hs0]
        nlinarith
      have hleft : signedDist Ω z ≤ -(ε₀ * s₀) := by
        by_cases hs₀0 : s₀ = 0
        · rw [hs₀0, mul_zero, neg_zero]
          have h00 : signedDist Ω (z + (0 : ℝ) • w) ≤ 0 := hφ0
          rwa [zero_smul, add_zero] at h00
        · have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀.1 (Ne.symm hs₀0)
          have hball_in : ball z (s₀ * ε₀) ⊆ Ω := by
            intro p hp
            rw [mem_ball, dist_eq_norm] at hp
            let u := s₀⁻¹ • (z - p)
            have hu : u ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ε₀ := by
              rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs₀_pos.le),
                norm_sub_rev, inv_mul_lt_iff₀ hs₀_pos]
              linarith
            have hp_eq : p = z₀ - s₀ • (w + u) := by
              dsimp only [z₀, u]; rw [smul_add, smul_smul, mul_inv_cancel₀ hs₀_pos.ne', one_smul]; abel
            rw [hp_eq]
            exact (hcone z₀ hz₀_ball u hu s₀ hs₀_pos (lt_of_le_of_lt hs₀.2 htδ)).1
              (frontier_subset_closure hz₀_fr)
          have hinf_ge : s₀ * ε₀ ≤ infDist z Ωᶜ := by
            rw [le_infDist hcompl_ne]
            intro q hq
            by_contra hlt
            push_neg at hlt
            exact hq (hball_in (by rwa [mem_ball, dist_comm]))
          rw [signedDist, infDist_zero_of_mem h2, zero_sub]
          linarith
      have hright : ε₀ * (t - s₀) ≤ signedDist Ω (z + t • w) := by
        by_cases hs₀t : s₀ = t
        · rw [hs₀t, sub_self, mul_zero]; exact hφt
        · have hts_pos : 0 < t - s₀ := sub_pos.mpr (lt_of_le_of_ne hs₀.2 hs₀t)
          have hball_out : ball (z + t • w) ((t - s₀) * ε₀) ⊆ (closure Ω)ᶜ := by
            intro p hp
            rw [mem_ball, dist_eq_norm] at hp
            let u := (t - s₀)⁻¹ • (p - (z + t • w))
            have hu : u ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ε₀ := by
              rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hts_pos.le),
                inv_mul_lt_iff₀ hts_pos]
              linarith
            have hp_eq : p = z₀ + (t - s₀) • (w + u) := by
              dsimp only [z₀, u]
              rw [smul_add, smul_smul, mul_inv_cancel₀ hts_pos.ne', one_smul, sub_smul]
              abel
            rw [hp_eq]
            exact (hcone z₀ hz₀_ball u hu (t - s₀) hts_pos (by linarith [hs₀.1])).2
              (by rw [hLip.1.frontier_eq] at hz₀_fr; exact hz₀_fr.2)
          have hinf_ge : (t - s₀) * ε₀ ≤ infDist (z + t • w) (closure Ω) := by
            rw [le_infDist hcl_ne]
            intro q hq
            by_contra hlt
            push_neg at hlt
            exact hball_out (by rwa [mem_ball, dist_comm]) hq
          rw [signedDist, infDist_zero_of_mem (show z + t • w ∈ Ωᶜ from h1), sub_zero]
          linarith
      linarith

noncomputable def mollifiedDist {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (ε : ℝ) (hε : 0 < ε) :
    EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  MeasureTheory.convolution (φ.normed volume) (signedDist Ω) (ContinuousLinearMap.lsmul ℝ ℝ) volume

lemma mollifiedDist_contDiff {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (mollifiedDist Ω ε hε) := by
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
    (lipschitzWith_signedDist Ω).continuous.locallyIntegrable

lemma mollifiedDist_dist_le {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (ε : ℝ) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    |mollifiedDist Ω ε hε x - signedDist Ω x| ≤ 2 * ε := by
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have h := φ.dist_normed_convolution_le (μ := volume)
    (lipschitzWith_signedDist Ω).continuous.aestronglyMeasurable (x₀ := x) (ε := 2 * ε)
    (fun y hy => by
      have hlip := (lipschitzWith_signedDist Ω).dist_le_mul y x
      rw [mem_ball] at hy
      calc dist (signedDist Ω y) (signedDist Ω x)
          ≤ 2 * dist y x := by simpa using hlip
        _ ≤ 2 * ε := by linarith)
  simpa [mollifiedDist, φ, Real.dist_eq] using h

lemma lipschitzWith_mollifiedDist {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (ε : ℝ) (hε : 0 < ε) :
    LipschitzWith 2 (mollifiedDist Ω ε hε) := by
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq]
  have hconv : ∀ z, mollifiedDist Ω ε hε z =
      ∫ ξ, φ.normed volume ξ * signedDist Ω (z - ξ) ∂volume := fun z => by
    simp [mollifiedDist, φ, convolution_def]
  have hint : ∀ z, Integrable (fun ξ => φ.normed volume ξ * signedDist Ω (z - ξ)) volume := fun z => by
    have hcont : Continuous (fun ξ => φ.normed volume ξ * signedDist Ω (z - ξ)) :=
      (φ.contDiff_normed (n := 0)).continuous.mul
        ((lipschitzWith_signedDist Ω).continuous.comp (continuous_const.sub continuous_id))
    exact hcont.integrable_of_hasCompactSupport (φ.hasCompactSupport_normed.mul_right)
  rw [hconv x, hconv y, ← integral_sub (hint x) (hint y)]
  calc |∫ ξ, (φ.normed volume ξ * signedDist Ω (x - ξ) -
          φ.normed volume ξ * signedDist Ω (y - ξ)) ∂volume|
      ≤ ∫ ξ, |φ.normed volume ξ * signedDist Ω (x - ξ) -
          φ.normed volume ξ * signedDist Ω (y - ξ)| ∂volume :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ξ, φ.normed volume ξ * (2 * dist x y) ∂volume := by
        apply integral_mono
        · exact ((hint x).sub (hint y)).abs
        · exact (φ.integrable_normed.mul_const _)
        · intro ξ
          show |φ.normed volume ξ * signedDist Ω (x - ξ) - φ.normed volume ξ * signedDist Ω (y - ξ)| ≤ φ.normed volume ξ * (2 * dist x y)
          rw [← mul_sub, abs_mul, abs_of_nonneg (φ.nonneg_normed ξ)]
          have hlip := (lipschitzWith_signedDist Ω).dist_le_mul (x - ξ) (y - ξ)
          rw [Real.dist_eq, dist_sub_right] at hlip
          exact mul_le_mul_of_nonneg_left (by simpa using hlip) (φ.nonneg_normed ξ)
    _ = (∫ ξ, φ.normed volume ξ ∂volume) * (2 * dist x y) := integral_mul_const _ _
    _ = 2 * dist x y := by rw [φ.integral_normed, one_mul]

lemma mollifiedDist_growth {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB : Bornology.IsBounded Ω) (hLip : IsLipschitzDomain Ω)
    {x w : EuclideanSpace ℝ (Fin (n + 1))} {ρ₀ ε₀ δ₀ ε t : ℝ}
    (hρ₀ : 0 < ρ₀) (hε₀ : 0 < ε₀) (hε : 0 < ε) (hε_lt : ε < ρ₀ / 4)
    (ht : 0 < t) (htδ : t < δ₀) (htw : ‖t • w‖ < ρ₀ / 4)
    (hcone : ∀ z' ∈ ball x (2 * ρ₀), ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ε₀,
      ∀ s : ℝ, 0 < s → s < δ₀ →
        (z' ∈ closure Ω → z' - s • (w + u) ∈ Ω) ∧
        (z' ∉ Ω → z' + s • (w + u) ∉ closure Ω))
    (hx : infDist x (frontier Ω) < ρ₀ / 2) :
    mollifiedDist Ω ε hε (x + t • w) - mollifiedDist Ω ε hε x ≥ ε₀ * t := by
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hconv : ∀ z, mollifiedDist Ω ε hε z =
      ∫ ξ, φ.normed volume ξ * signedDist Ω (z - ξ) ∂volume := fun z => by
    simp [mollifiedDist, φ, convolution_def]
  have hint : ∀ z, Integrable (fun ξ => φ.normed volume ξ * signedDist Ω (z - ξ)) volume := fun z => by
    have hcont : Continuous (fun ξ => φ.normed volume ξ * signedDist Ω (z - ξ)) :=
      (φ.contDiff_normed (n := 0)).continuous.mul
        ((lipschitzWith_signedDist Ω).continuous.comp (continuous_const.sub continuous_id))
    exact hcont.integrable_of_hasCompactSupport (φ.hasCompactSupport_normed.mul_right)
  rw [hconv (x + t • w), hconv x, ← integral_sub (hint (x + t • w)) (hint x)]
  have hle : ∫ ξ, φ.normed volume ξ * (ε₀ * t) ∂volume ≤
      ∫ ξ, (φ.normed volume ξ * signedDist Ω (x + t • w - ξ) -
            φ.normed volume ξ * signedDist Ω (x - ξ)) ∂volume := by
    apply integral_mono (φ.integrable_normed.mul_const _) ((hint (x + t • w)).sub (hint x))
    intro ξ
    show φ.normed volume ξ * (ε₀ * t) ≤ φ.normed volume ξ * signedDist Ω (x + t • w - ξ) - φ.normed volume ξ * signedDist Ω (x - ξ)
    by_cases hξ : ξ ∈ Function.support (φ.normed volume)
    · rw [φ.support_normed_eq, mem_ball_zero_iff] at hξ
      have hξ_lt : ‖ξ‖ < ε := hξ
      have hz_dist : dist (x - ξ) x < ρ₀ / 2 := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
      have hzw_dist : dist ((x - ξ) + t • w) x < ρ₀ / 2 := by
        rw [dist_eq_norm, show (x - ξ) + t • w - x = t • w - ξ by abel]
        calc ‖t • w - ξ‖ ≤ ‖t • w‖ + ‖ξ‖ := norm_sub_le _ _
          _ < ρ₀ / 4 + ρ₀ / 4 := add_lt_add htw (by linarith)
          _ = ρ₀ / 2 := by ring
      have hgr := signedDist_growth hB hLip hρ₀ hε₀ ht htδ hcone hx hz_dist hzw_dist
      rw [show x + t • w - ξ = (x - ξ) + t • w by abel, ← mul_sub]
      exact mul_le_mul_of_nonneg_left hgr (φ.nonneg_normed ξ)
    · rw [Function.notMem_support] at hξ
      simp [hξ]
  rw [integral_mul_const, φ.integral_normed, one_mul] at hle
  exact hle

/-! Section 3: Tubular neighborhood and homeomorphism -/

lemma monotone_of_local_right_le {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Icc a b))
    (hloc : ∀ t ∈ Ico a b, ∃ r > 0, ∀ s ∈ Icc t (min (t + r) b), h t ≤ h s) :
    h a ≤ h b := by
  apply le_of_forall_pos_le_add
  intro η hη
  let η' := η / (b - a + 1)
  have hη' : 0 < η' := div_pos hη (by linarith)
  let hηf : ℝ → ℝ := fun t => h t + η' * (t - a)
  have hη_cont : ContinuousOn hηf (Icc a b) :=
    hcont.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  let S := {t ∈ Icc a b | ∀ u ∈ Icc a t, h a ≤ hηf u}
  have hS_ne : S.Nonempty := ⟨a, ⟨⟨le_rfl, hab⟩, fun u hu => by
    have : u = a := le_antisymm hu.2 hu.1
    simp [hηf, this]⟩⟩
  have hS_bdd : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
  let c := sSup S
  have hc_mem : c ∈ Icc a b := ⟨le_trans hS_ne.some_mem.1.1 (le_csSup hS_bdd hS_ne.some_mem),
    csSup_le hS_ne fun t ht => ht.1.2⟩
  have hc_in_S : c ∈ S := by
    refine ⟨hc_mem, fun u hu => ?_⟩
    by_cases huc : u < c
    · obtain ⟨t, htS, hut⟩ := exists_lt_of_lt_csSup hS_ne huc
      exact htS.2 u ⟨hu.1, hut.le⟩
    · have hceq : u = c := le_antisymm hu.2 (not_lt.mp huc)
      subst hceq
      by_contra hlt
      push_neg at hlt
      have hten := hη_cont c hc_mem
      rw [Metric.continuousWithinAt_iff] at hten
      obtain ⟨δ, hδ, hδh⟩ := hten (h a - hηf c) (sub_pos.mpr hlt)
      by_cases hca : c = a
      · rw [hca] at hlt; simp [hηf] at hlt
      · have hca_lt : a < c := lt_of_le_of_ne hc_mem.1 (Ne.symm hca)
        obtain ⟨t, htS, htc⟩ := exists_lt_of_lt_csSup hS_ne (max_lt hca_lt (sub_lt_self c hδ))
        have ht_le_c : t ≤ c := le_csSup hS_bdd htS
        have hdist : dist t c < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht_le_c)]
          linarith [le_max_right a (c - δ)]
        have h1 := hδh htS.1 hdist
        rw [Real.dist_eq] at h1
        have h2 : h a ≤ hηf t := htS.2 t ⟨htS.1.1, le_rfl⟩
        linarith [(abs_lt.mp h1).2]
  have hcb : c = b := by
    by_contra hne
    have hlt : c < b := lt_of_le_of_ne hc_mem.2 hne
    obtain ⟨r, hr, hstep⟩ := hloc c ⟨hc_mem.1, hlt⟩
    let c' := min (c + r) b
    have hcc' : c < c' := lt_min (by linarith) hlt
    have hc'_S : c' ∈ S := by
      refine ⟨⟨le_trans hc_mem.1 hcc'.le, min_le_right _ _⟩, fun u hu => ?_⟩
      by_cases huc : u ≤ c
      · exact hc_in_S.2 u ⟨hu.1, huc⟩
      · have hcu : c ≤ u := le_of_not_ge huc
        have h1 : h c ≤ h u := hstep u ⟨hcu, hu.2⟩
        have h2 : h a ≤ hηf c := hc_in_S.2 c ⟨hc_mem.1, le_rfl⟩
        dsimp only [hηf] at h2 ⊢
        nlinarith
    exact not_lt_of_ge (le_csSup hS_bdd hc'_S) hcc'
  have hfinal := hc_in_S.2 b ⟨hab, hcb.symm.le⟩
  dsimp only [hηf] at hfinal
  have hbound : η' * (b - a) ≤ η := by
    dsimp only [η']
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

lemma continuous_implicit_root {X : Type*} [TopologicalSpace X] {δ : ℝ} (hδ : 0 < δ)
    {G : X → ℝ → ℝ} (hG : Continuous (Function.uncurry G))
    (hmono : ∀ x, StrictMonoOn (G x) (Icc (-δ) δ))
    {τ : X → ℝ} (hτ_mem : ∀ x, τ x ∈ Ioo (-δ) δ) (hτ_zero : ∀ x, G x (τ x) = 0) :
    Continuous τ := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff']
  intro γ hγ
  let γ' := min (γ / 2) (min (τ x - (-δ)) (δ - τ x) / 2)
  have hγ' : 0 < γ' := lt_min (half_pos hγ) (half_pos (lt_min (sub_pos.mpr (hτ_mem x).1) (sub_pos.mpr (hτ_mem x).2)))
  have hlo_mem : τ x - γ' ∈ Icc (-δ) δ := by
    constructor
    · linarith [min_le_right (γ / 2) (min (τ x - (-δ)) (δ - τ x) / 2),
                min_le_left (τ x - (-δ)) (δ - τ x)]
    · linarith [(hτ_mem x).2]
  have hhi_mem : τ x + γ' ∈ Icc (-δ) δ := by
    constructor
    · linarith [(hτ_mem x).1]
    · linarith [min_le_right (γ / 2) (min (τ x - (-δ)) (δ - τ x) / 2),
                min_le_right (τ x - (-δ)) (δ - τ x)]
  have hlo : G x (τ x - γ') < 0 := by
    rw [← hτ_zero x]
    exact hmono x hlo_mem ⟨(hτ_mem x).1.le, (hτ_mem x).2.le⟩ (by linarith)
  have hhi : 0 < G x (τ x + γ') := by
    rw [← hτ_zero x]
    exact hmono x ⟨(hτ_mem x).1.le, (hτ_mem x).2.le⟩ hhi_mem (by linarith)
  have hcont_lo : Continuous (fun y => G y (τ x - γ')) :=
    hG.comp (continuous_id.prodMk continuous_const)
  have hcont_hi : Continuous (fun y => G y (τ x + γ')) :=
    hG.comp (continuous_id.prodMk continuous_const)
  have hU_lo : ∀ᶠ y in 𝓝 x, G y (τ x - γ') < 0 := hcont_lo.continuousAt.eventually (gt_mem_nhds hlo)
  have hU_hi : ∀ᶠ y in 𝓝 x, 0 < G y (τ x + γ') := hcont_hi.continuousAt.eventually (lt_mem_nhds hhi)
  filter_upwards [hU_lo, hU_hi] with y hylo hyhi
  have h1 : τ x - γ' < τ y := by
    by_contra hle
    push_neg at hle
    have := hmono y ⟨(hτ_mem y).1.le, (hτ_mem y).2.le⟩ hlo_mem
    rcases lt_or_eq_of_le hle with hlt | heq
    · linarith [this hlt, hτ_zero y]
    · rw [← heq, hτ_zero y] at hylo; linarith
  have h2 : τ y < τ x + γ' := by
    by_contra hle
    push_neg at hle
    have := hmono y hhi_mem ⟨(hτ_mem y).1.le, (hτ_mem y).2.le⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · linarith [this hlt, hτ_zero y]
    · rw [heq, hτ_zero y] at hyhi; linarith
  rw [Real.dist_eq, abs_lt]
  have hγ'_lt : γ' < γ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hγ)
  constructor <;> linarith

noncomputable def piecewiseLin (δ a b t : ℝ) : ℝ :=
  if t ≤ a then -δ + ((t + δ) / (a + δ)) * (b + δ)
  else b + ((t - a) / (δ - a)) * (δ - b)

lemma piecewiseLin_continuous {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => piecewiseLin δ p.1.1 p.1.2 p.2)
      ((Ioo (-δ) δ ×ˢ Ioo (-δ) δ) ×ˢ univ) := by
  intro ⟨⟨a, b⟩, t⟩ ⟨⟨ha, hb⟩, _⟩
  have ha1 : a + δ ≠ 0 := by linarith [ha.1]
  have ha2 : δ - a ≠ 0 := by linarith [ha.2]
  have hleft : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => -δ + ((p.2 + δ) / (p.1.1 + δ)) * (p.1.2 + δ))
      ((a, b), t) := by fun_prop (disch := assumption)
  have hright : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => p.1.2 + ((p.2 - p.1.1) / (δ - p.1.1)) * (δ - p.1.2))
      ((a, b), t) := by fun_prop (disch := assumption)
  by_cases hlt : t < a
  · apply ContinuousAt.continuousWithinAt
    refine hleft.congr ?_
    have hev : ∀ᶠ p : (ℝ × ℝ) × ℝ in 𝓝 ((a, b), t), p.2 < p.1.1 :=
      (continuous_snd.continuousAt.eventually_lt (continuous_fst.fst).continuousAt hlt)
    filter_upwards [hev] with p hp
    simp [piecewiseLin, hp.le]
  · by_cases hgt : a < t
    · apply ContinuousAt.continuousWithinAt
      refine hright.congr ?_
      have hev : ∀ᶠ p : (ℝ × ℝ) × ℝ in 𝓝 ((a, b), t), p.1.1 < p.2 :=
        ((continuous_fst.fst).continuousAt.eventually_lt continuous_snd.continuousAt hgt)
      filter_upwards [hev] with p hp
      simp [piecewiseLin, not_le_of_gt hp]
    · have hta : t = a := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst hta
      have heq_val : -δ + ((t + δ) / (t + δ)) * (b + δ) = b := by field_simp; ring
      have heq_val2 : b + ((t - t) / (δ - t)) * (δ - b) = b := by simp
      apply ContinuousAt.continuousWithinAt
      rw [Metric.continuousAt_iff] at hleft hright ⊢
      intro ε hε
      obtain ⟨δ₁, hδ₁, h1⟩ := hleft ε hε
      obtain ⟨δ₂, hδ₂, h2⟩ := hright ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp => ?_⟩
      simp only [piecewiseLin, le_refl, ↓reduceIte]
      split_ifs
      · exact h1 (lt_of_lt_of_le hp (min_le_left _ _))
      · rw [heq_val, ← heq_val2]
        exact h2 (lt_of_lt_of_le hp (min_le_right _ _))

lemma piecewiseLin_inv {δ a b t : ℝ} (ha : a ∈ Ioo (-δ) δ) (hb : b ∈ Ioo (-δ) δ) :
    piecewiseLin δ b a (piecewiseLin δ a b t) = t := by
  have ha1 : 0 < a + δ := by linarith [ha.1]
  have ha2 : 0 < δ - a := by linarith [ha.2]
  have hb1 : 0 < b + δ := by linarith [hb.1]
  have hb2 : 0 < δ - b := by linarith [hb.2]
  unfold piecewiseLin
  by_cases hta : t ≤ a
  · rw [if_pos hta]
    have hle : -δ + (t + δ) / (a + δ) * (b + δ) ≤ b := by
      have h1 : (t + δ) / (a + δ) ≤ 1 := (div_le_one ha1).mpr (by linarith)
      nlinarith
    rw [if_pos hle]
    field_simp
    ring
  · rw [if_neg hta]
    have hgt : ¬ (b + (t - a) / (δ - a) * (δ - b) ≤ b) := by
      push_neg
      have : 0 < (t - a) / (δ - a) := div_pos (by linarith) ha2
      nlinarith
    rw [if_neg hgt]
    field_simp
    ring

lemma piecewiseLin_le_iff {δ a b t : ℝ} (ha : a ∈ Ioo (-δ) δ) (hb : b ∈ Ioo (-δ) δ) :
    piecewiseLin δ a b t ≤ b ↔ t ≤ a := by
  have ha1 : 0 < a + δ := by linarith [ha.1]
  have ha2 : 0 < δ - a := by linarith [ha.2]
  have hb1 : 0 < b + δ := by linarith [hb.1]
  have hb2 : 0 < δ - b := by linarith [hb.2]
  unfold piecewiseLin
  split_ifs with hta
  · simp only [hta, iff_true]
    have h1 : (t + δ) / (a + δ) ≤ 1 := (div_le_one ha1).mpr (by linarith)
    nlinarith
  · simp only [hta, iff_false, not_le]
    have : 0 < (t - a) / (δ - a) := div_pos (by linarith) ha2
    nlinarith

lemma piecewiseLin_neg_delta {δ a b : ℝ} (ha : a ∈ Ioo (-δ) δ) :
    piecewiseLin δ a b (-δ) = -δ := by
  have h : -δ ≤ a := ha.1.le
  simp [piecewiseLin, h]

lemma piecewiseLin_pos_delta {δ a b : ℝ} (ha : a ∈ Ioo (-δ) δ) :
    piecewiseLin δ a b δ = δ := by
  have h : ¬ (δ ≤ a) := not_le_of_gt ha.2
  have ha2 : δ - a ≠ 0 := by linarith [ha.2]
  simp only [piecewiseLin, h, ↓reduceIte, div_self ha2, one_mul]
  ring

lemma piecewiseLin_mem_Icc {δ a b t : ℝ} (ha : a ∈ Ioo (-δ) δ) (hb : b ∈ Ioo (-δ) δ)
    (ht : t ∈ Icc (-δ) δ) : piecewiseLin δ a b t ∈ Icc (-δ) δ := by
  have ha1 : 0 < a + δ := by linarith [ha.1]
  have ha2 : 0 < δ - a := by linarith [ha.2]
  have hb1 : 0 < b + δ := by linarith [hb.1]
  have hb2 : 0 < δ - b := by linarith [hb.2]
  unfold piecewiseLin
  split_ifs with hta
  · constructor
    · have : 0 ≤ (t + δ) / (a + δ) := div_nonneg (by linarith [ht.1]) ha1.le
      nlinarith
    · have : (t + δ) / (a + δ) ≤ 1 := (div_le_one ha1).mpr (by linarith)
      nlinarith [hb.2]
  · constructor
    · have : 0 ≤ (t - a) / (δ - a) := div_nonneg (by linarith) ha2.le
      nlinarith [hb.1]
    · have : (t - a) / (δ - a) ≤ 1 := (div_le_one ha2).mpr (by linarith [ht.2])
      nlinarith

set_option maxHeartbeats 3200000 in
lemma homeomorph_closure_of_approx {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB : Bornology.IsBounded Ω) (hLip : IsLipschitzDomain Ω)
    {V : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {ρ₀ ε₀ δ₀ M_V : ℝ} {L_V : NNReal}
    (hV_cont : Continuous V) (hV_bound : ∀ x, ‖V x‖ ≤ M_V) (hL_V : LipschitzWith L_V V)
    (hρ₀ : 0 < ρ₀) (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1) (hδ₀ : 0 < δ₀) (hM_V : 0 < M_V)
    (hcone : ∀ x, infDist x (frontier Ω) ≤ 2 * ρ₀ →
      ∀ z ∈ ball x (2 * ρ₀), ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ε₀,
        ∀ t : ℝ, 0 < t → t < δ₀ →
          (z ∈ closure Ω → z - t • (V x + u) ∈ Ω) ∧
          (z ∉ Ω → z + t • (V x + u) ∉ closure Ω))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hδ_lt : 2 * δ < δ₀)
    (hδ_L : δ * (L_V : ℝ) < 1 / 4)
    (hδ_LM : 2 * δ * (L_V : ℝ) * M_V < ε₀ / 2)
    (hδ_M : 4 * δ * (M_V + 1) < ρ₀ / 8)
    (hε_lt : ε < ρ₀ / 8)
    (hε_δ : 2 * ε < ε₀ * δ / 8)
    {f_h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf_h_cont : Continuous f_h)
    (hf_h_close : ∀ y, |f_h y - mollifiedDist Ω ε hε y| < ε₀ * δ / 8)
    (hf_h_mono : ∀ x, mollifiedDist Ω ε hε x = 0 →
      StrictMonoOn (fun t => f_h (x + t • V x)) (Icc (-δ) δ)) :
    Nonempty ({y | f_h y ≤ 0} ≃ₜ closure Ω) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let f := mollifiedDist Ω ε hε
  let Sg : Set E := {x | f x = 0}
  have hf_cont : Continuous f := (mollifiedDist_contDiff Ω ε hε).continuous
  have hSg_closed : IsClosed Sg := isClosed_eq hf_cont continuous_const
  have hSg_near : ∀ x ∈ Sg, infDist x (frontier Ω) < ρ₀ / 4 := by
    intro x hx
    have h1 := mollifiedDist_dist_le Ω ε hε x
    have h2 := abs_signedDist_eq_infDist_frontier hB hLip x
    have hx0 : mollifiedDist Ω ε hε x = 0 := hx
    rw [hx0, zero_sub, abs_neg] at h1
    rw [← h2]
    linarith
  have hSg_cpt : IsCompact Sg := by
    apply isCompact_of_isClosed_isBounded hSg_closed
    obtain ⟨R, hR⟩ := hB.closure.subset_closedBall 0
    have hF_ne := frontier_nonempty_of_isBounded_isLipschitz hB hLip
    have hF_cpt := isCompact_of_isClosed_isBounded isClosed_frontier (hB.closure.subset frontier_subset_closure)
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R + ρ₀ / 4, fun x hx => ?_⟩
    obtain ⟨p, hp, hdp⟩ := hF_cpt.exists_infDist_eq_dist hF_ne x
    have hpR : dist p 0 ≤ R := by simpa [mem_closedBall] using hR (frontier_subset_closure hp)
    rw [mem_closedBall]
    calc dist x 0 ≤ dist x p + dist p 0 := dist_triangle _ _ _
      _ ≤ ρ₀ / 4 + R := by linarith [hSg_near x hx]
      _ = R + ρ₀ / 4 := add_comm _ _
  have hf_growth : ∀ x, infDist x (frontier Ω) < ρ₀ / 2 →
      ∀ u : E, ‖u‖ < ε₀ / 2 → ∀ s : ℝ, 0 < s → s ≤ 2 * δ →
        f (x + s • (V x + u)) - f x ≥ (ε₀ / 2) * s := by
    intro x hx u hu s hs hsδ
    have hsw : ‖s • (V x + u)‖ < ρ₀ / 4 := by
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      have h1 : ‖V x + u‖ ≤ M_V + 1 := by
        calc ‖V x + u‖ ≤ ‖V x‖ + ‖u‖ := norm_add_le _ _
          _ ≤ M_V + 1 := by linarith [hV_bound x]
      nlinarith
    have hcone' : ∀ z' ∈ ball x (2 * ρ₀), ∀ u' ∈ ball (0 : E) (ε₀ / 2),
        ∀ s' : ℝ, 0 < s' → s' < δ₀ →
          (z' ∈ closure Ω → z' - s' • ((V x + u) + u') ∈ Ω) ∧
          (z' ∉ Ω → z' + s' • ((V x + u) + u') ∉ closure Ω) := by
      intro z' hz' u' hu' s' hs' hs'δ
      rw [add_assoc]
      apply hcone x (by linarith) z' hz' (u + u') _ s' hs' hs'δ
      rw [mem_ball_zero_iff] at hu' ⊢
      calc ‖u + u'‖ ≤ ‖u‖ + ‖u'‖ := norm_add_le _ _
        _ < ε₀ / 2 + ε₀ / 2 := add_lt_add hu hu'
        _ = ε₀ := add_halves ε₀
    exact mollifiedDist_growth hB hLip hρ₀ (half_pos hε₀) hε (by linarith)
      hs (lt_of_le_of_lt hsδ hδ_lt) hsw hcone' hx
  have hF_step_eq : ∀ (x₁ x₂ : E) (t₁ t₂ : ℝ),
      infDist x₁ (frontier Ω) < ρ₀ / 2 →
      |t₁| ≤ δ → |t₂| ≤ δ → t₂ < t₁ →
      x₁ + t₁ • V x₁ = x₂ + t₂ • V x₂ →
      f x₂ - f x₁ ≥ (ε₀ / 2) * (t₁ - t₂) := by
    intro x₁ x₂ t₁ t₂ hx₁ ht₁ ht₂ hlt heq
    set s := t₁ - t₂
    have hs : 0 < s := sub_pos.mpr hlt
    have hs_le : s ≤ 2 * δ := by
      have h1 := abs_le.mp ht₁
      have h2 := abs_le.mp ht₂
      linarith
    have hdiff : x₂ - x₁ = s • V x₁ + t₂ • (V x₁ - V x₂) := by
      have h1 : x₂ - x₁ = t₁ • V x₁ - t₂ • V x₂ :=
        sub_eq_sub_iff_add_eq_add.mpr (heq.symm.trans (add_comm _ _))
      rw [h1]; dsimp only [s]; module
    have hlip_V : ‖V x₁ - V x₂‖ ≤ (L_V : ℝ) * ‖x₂ - x₁‖ := by
      have h1 := hL_V.dist_le_mul x₁ x₂
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev x₁ x₂] at h1
      exact h1
    have hnorm_le : ‖x₂ - x₁‖ ≤ 2 * s * M_V := by
      have h1 : ‖x₂ - x₁‖ ≤ s * M_V + δ * (L_V : ℝ) * ‖x₂ - x₁‖ := by
        calc ‖x₂ - x₁‖ = ‖s • V x₁ + t₂ • (V x₁ - V x₂)‖ := by rw [hdiff]
          _ ≤ ‖s • V x₁‖ + ‖t₂ • (V x₁ - V x₂)‖ := norm_add_le _ _
          _ = s * ‖V x₁‖ + |t₂| * ‖V x₁ - V x₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_eq_abs]
          _ ≤ s * M_V + δ * ((L_V : ℝ) * ‖x₂ - x₁‖) := by
              gcongr
              exact hV_bound x₁
          _ = s * M_V + δ * (L_V : ℝ) * ‖x₂ - x₁‖ := by ring
      nlinarith [norm_nonneg (x₂ - x₁)]
    let u : E := (t₂ / s) • (V x₁ - V x₂)
    have hu : ‖u‖ < ε₀ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hs]
      calc (|t₂| / s) * ‖V x₁ - V x₂‖
          ≤ (δ / s) * ((L_V : ℝ) * (2 * s * M_V)) := by
              gcongr
              exact hlip_V.trans (mul_le_mul_of_nonneg_left hnorm_le L_V.coe_nonneg)
        _ = 2 * δ * (L_V : ℝ) * M_V := by field_simp
        _ < ε₀ / 2 := hδ_LM
    have hx₂_eq : x₂ = x₁ + s • (V x₁ + u) := by
      dsimp only [u]
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hs.ne']
      rw [← hdiff]; abel
    rw [hx₂_eq]
    exact hf_growth x₁ hx₁ u hu s hs hs_le
  -- Define F : Sg × Icc (-δ) δ → E
  let F : Sg × Icc (-δ) δ → E := fun p => p.1.1 + p.2.1 • V p.1.1
  have hF_cont : Continuous F := by
    exact (continuous_subtype_val.comp continuous_fst).add
      ((continuous_subtype_val.comp continuous_snd).smul
        (hV_cont.comp (continuous_subtype_val.comp continuous_fst)))
  have hF_inj : Function.Injective F := by
    rintro ⟨⟨x₁, hx₁⟩, ⟨t₁, ht₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨t₂, ht₂⟩⟩ heq
    dsimp only [F] at heq
    have ht₁_abs : |t₁| ≤ δ := abs_le.mpr ht₁
    have ht₂_abs : |t₂| ≤ δ := abs_le.mpr ht₂
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · have h := hF_step_eq x₂ x₁ t₂ t₁ (by linarith [hSg_near x₂ hx₂]) ht₂_abs ht₁_abs hlt heq.symm
      rw [show f x₁ = 0 from hx₁, show f x₂ = 0 from hx₂, sub_self] at h
      nlinarith
    · have hdiff : x₂ - x₁ = t₁ • (V x₁ - V x₂) := by
        have h1 : x₂ - x₁ = t₁ • V x₁ - t₁ • V x₂ :=
          sub_eq_sub_iff_add_eq_add.mpr (heq.symm.trans (add_comm _ _))
        rw [h1, smul_sub]
      have hnorm : ‖x₂ - x₁‖ ≤ δ * (L_V : ℝ) * ‖x₂ - x₁‖ := by
        calc ‖x₂ - x₁‖ = |t₁| * ‖V x₁ - V x₂‖ := by rw [hdiff, norm_smul, Real.norm_eq_abs]
          _ ≤ δ * ((L_V : ℝ) * ‖x₂ - x₁‖) := by
              apply mul_le_mul ht₁_abs _ (norm_nonneg _) hδ.le
              have := hL_V.dist_le_mul x₁ x₂
              rwa [dist_eq_norm, dist_eq_norm, norm_sub_rev x₁ x₂] at this
          _ = δ * (L_V : ℝ) * ‖x₂ - x₁‖ := by ring
      have h0 : ‖x₂ - x₁‖ = 0 := by nlinarith [norm_nonneg (x₂ - x₁)]
      have hx : x₁ = x₂ := (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
      subst hx; rfl
    · have h := hF_step_eq x₁ x₂ t₁ t₂ (by linarith [hSg_near x₁ hx₁]) ht₁_abs ht₂_abs hgt heq
      rw [show f x₁ = 0 from hx₁, show f x₂ = 0 from hx₂, sub_self] at h
      nlinarith
  let W : Set E := range F
  haveI : CompactSpace Sg := isCompact_iff_compactSpace.mp hSg_cpt
  haveI : CompactSpace (Sg × Icc (-δ) δ) := inferInstance
  have hW_cpt : IsCompact W := isCompact_range hF_cont
  have hW_closed : IsClosed W := hW_cpt.isClosed
  -- Homeomorphism eF : Sg × Icc (-δ) δ ≃ₜ W
  let eF_equiv : (Sg × Icc (-δ) δ) ≃ W := Equiv.ofInjective F hF_inj
  have heF_cont : Continuous eF_equiv := hF_cont.subtype_mk _
  let eF : (Sg × Icc (-δ) δ) ≃ₜ W := heF_cont.homeoOfEquivCompactToT2
  -- Contraction mapping xOf y t
  have hcontr : ∀ (y : E) (t : Icc (-δ) δ),
      ContractingWith ⟨1 / 4, by norm_num⟩ (fun x : E => y - t.1 • V x) := by
    intro y t
    refine ⟨NNReal.coe_lt_coe.mp (show (1 / 4 : ℝ) < 1 by norm_num), ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x₁ x₂
    rw [dist_eq_norm, show (y - t.1 • V x₁) - (y - t.1 • V x₂) = t.1 • (V x₂ - V x₁) by module,
      norm_smul, Real.norm_eq_abs]
    have h1 := hL_V.dist_le_mul x₂ x₁
    rw [dist_eq_norm, dist_comm] at h1
    have ht_abs : |t.1| ≤ δ := abs_le.mpr t.2
    calc |t.1| * ‖V x₂ - V x₁‖ ≤ δ * ((L_V : ℝ) * dist x₁ x₂) :=
          mul_le_mul ht_abs h1 (norm_nonneg _) hδ.le
      _ = (δ * (L_V : ℝ)) * dist x₁ x₂ := by ring
      _ ≤ (1 / 4 : ℝ) * dist x₁ x₂ := mul_le_mul_of_nonneg_right hδ_L.le dist_nonneg
  let xOf : E → Icc (-δ) δ → E := fun y t => (hcontr y t).fixedPoint (fun x => y - t.1 • V x)
  have hxOf_eq : ∀ y t, xOf y t + t.1 • V (xOf y t) = y := by
    intro y t
    have hfp : y - t.1 • V (xOf y t) = xOf y t := (hcontr y t).fixedPoint_isFixedPt
    exact eq_sub_iff_add_eq.mp hfp.symm
  have hxOf_uniq : ∀ y t x, x + t.1 • V x = y → x = xOf y t := by
    intro y t x hx
    apply (hcontr y t).fixedPoint_unique
    change y - t.1 • V x = x
    rw [← hx]; abel
  have hxOf_lip : ∀ (y₁ y₂ : E) (t₁ t₂ : Icc (-δ) δ),
      ‖xOf y₁ t₁ - xOf y₂ t₂‖ ≤ 2 * (‖y₁ - y₂‖ + M_V * |t₁.1 - t₂.1|) := by
    intro y₁ y₂ t₁ t₂
    have heq : xOf y₁ t₁ - xOf y₂ t₂ =
        (y₁ - y₂) - t₁.1 • (V (xOf y₁ t₁) - V (xOf y₂ t₂)) - (t₁.1 - t₂.1) • V (xOf y₂ t₂) := by
      have h1 := hxOf_eq y₁ t₁
      have h2 := hxOf_eq y₂ t₂
      have h3 : (xOf y₁ t₁ + t₁.1 • V (xOf y₁ t₁)) - (xOf y₂ t₂ + t₂.1 • V (xOf y₂ t₂)) = y₁ - y₂ := by
        rw [h1, h2]
      rw [← h3]; module
    have h1 : ‖xOf y₁ t₁ - xOf y₂ t₂‖ ≤
        ‖y₁ - y₂‖ + (1 / 4) * ‖xOf y₁ t₁ - xOf y₂ t₂‖ + |t₁.1 - t₂.1| * M_V := by
      calc ‖xOf y₁ t₁ - xOf y₂ t₂‖
          = ‖(y₁ - y₂) - t₁.1 • (V (xOf y₁ t₁) - V (xOf y₂ t₂)) - (t₁.1 - t₂.1) • V (xOf y₂ t₂)‖ := by rw [heq]
        _ ≤ ‖(y₁ - y₂) - t₁.1 • (V (xOf y₁ t₁) - V (xOf y₂ t₂))‖ + ‖(t₁.1 - t₂.1) • V (xOf y₂ t₂)‖ :=
            norm_sub_le _ _
        _ ≤ ‖y₁ - y₂‖ + ‖t₁.1 • (V (xOf y₁ t₁) - V (xOf y₂ t₂))‖ + ‖(t₁.1 - t₂.1) • V (xOf y₂ t₂)‖ := by
            linarith [norm_sub_le (y₁ - y₂) (t₁.1 • (V (xOf y₁ t₁) - V (xOf y₂ t₂)))]
        _ = ‖y₁ - y₂‖ + |t₁.1| * ‖V (xOf y₁ t₁) - V (xOf y₂ t₂)‖ + |t₁.1 - t₂.1| * ‖V (xOf y₂ t₂)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ‖y₁ - y₂‖ + (1 / 4) * ‖xOf y₁ t₁ - xOf y₂ t₂‖ + |t₁.1 - t₂.1| * M_V := by
            have hL := hL_V.dist_le_mul (xOf y₁ t₁) (xOf y₂ t₂)
            rw [dist_eq_norm, dist_eq_norm] at hL
            have ht1 : |t₁.1| ≤ δ := abs_le.mpr t₁.2
            have hmid : |t₁.1| * ‖V (xOf y₁ t₁) - V (xOf y₂ t₂)‖ ≤ (1 / 4) * ‖xOf y₁ t₁ - xOf y₂ t₂‖ := by
              calc |t₁.1| * ‖V (xOf y₁ t₁) - V (xOf y₂ t₂)‖
                  ≤ δ * ((L_V : ℝ) * ‖xOf y₁ t₁ - xOf y₂ t₂‖) := mul_le_mul ht1 hL (norm_nonneg _) hδ.le
                _ = (δ * (L_V : ℝ)) * ‖xOf y₁ t₁ - xOf y₂ t₂‖ := by ring
                _ ≤ (1 / 4) * ‖xOf y₁ t₁ - xOf y₂ t₂‖ := mul_le_mul_of_nonneg_right hδ_L.le (norm_nonneg _)
            have hright : |t₁.1 - t₂.1| * ‖V (xOf y₂ t₂)‖ ≤ |t₁.1 - t₂.1| * M_V :=
              mul_le_mul_of_nonneg_left (hV_bound _) (abs_nonneg _)
            linarith
    linarith [mul_comm M_V |t₁.1 - t₂.1|, norm_nonneg (y₁ - y₂), mul_nonneg (abs_nonneg (t₁.1 - t₂.1)) hM_V.le]
  have hxOf_cont : Continuous (Function.uncurry xOf) := by
    rw [continuous_iff_continuousAt]
    intro ⟨y₀, t₀⟩
    rw [Metric.continuousAt_iff]
    intro γ hγ
    refine ⟨γ / (4 * (M_V + 1)), by positivity, fun ⟨y, t⟩ hdist => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have h1 := hxOf_lip y y₀ t t₀
    rw [dist_eq_norm] at hdist ⊢
    have hdt : |t.1 - t₀.1| < γ / (4 * (M_V + 1)) := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hdist.2
    have hdy : ‖y - y₀‖ < γ / (4 * (M_V + 1)) := hdist.1
    calc ‖xOf y t - xOf y₀ t₀‖ ≤ 2 * (‖y - y₀‖ + M_V * |t.1 - t₀.1|) := h1
      _ < 2 * (γ / (4 * (M_V + 1)) + M_V * (γ / (4 * (M_V + 1)))) := by
          gcongr
      _ = γ / 2 := by field_simp; ring
      _ < γ := half_lt_self hγ
  -- W_open is open and contains {|f| < ε₀ δ / 4}
  let W_open : Set E := F '' (univ ×ˢ {t : Icc (-δ) δ | t.1 ∈ Ioo (-δ) δ})
  have hW_open_isOpen : IsOpen W_open := by
    rw [Metric.isOpen_iff]
    rintro y ⟨⟨⟨x, hx⟩, ⟨t₀, ht₀⟩⟩, ⟨_, ht₀_open⟩, rfl⟩
    let t_neg : Icc (-δ) δ := ⟨-δ, ⟨le_rfl, by linarith⟩⟩
    let t_pos : Icc (-δ) δ := ⟨δ, ⟨by linarith, le_rfl⟩⟩
    have hxOf_t₀ : xOf (F (⟨x, hx⟩, ⟨t₀, ht₀⟩)) ⟨t₀, ht₀⟩ = x :=
      (hxOf_uniq _ _ x rfl).symm
    have hnear_t : ∀ t : Icc (-δ) δ, infDist (xOf (F (⟨x, hx⟩, ⟨t₀, ht₀⟩)) t) (frontier Ω) < ρ₀ / 2 := by
      intro t
      have hdist := hxOf_lip (F (⟨x, hx⟩, ⟨t₀, ht₀⟩)) (F (⟨x, hx⟩, ⟨t₀, ht₀⟩)) t ⟨t₀, ht₀⟩
      rw [sub_self, norm_zero, zero_add, hxOf_t₀] at hdist
      have ht_diff : |t.1 - t₀| ≤ 2 * δ := by
        rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2, ht₀.1, ht₀.2]
      calc infDist (xOf (F (⟨x, hx⟩, ⟨t₀, ht₀⟩)) t) (frontier Ω)
          ≤ infDist x (frontier Ω) + dist (xOf (F (⟨x, hx⟩, ⟨t₀, ht₀⟩)) t) x := infDist_le_infDist_add_dist
        _ < ρ₀ / 4 + 2 * (M_V * (2 * δ)) := by
            rw [dist_eq_norm]; linarith [hSg_near x hx, mul_le_mul_of_nonneg_left ht_diff hM_V.le]
        _ < ρ₀ / 2 := by nlinarith
    have hf_neg_pos : 0 < f (xOf (F (⟨x, hx⟩, ⟨t₀, ht₀⟩)) t_neg) := by
      have h := hF_step_eq x (xOf (F (⟨x, hx⟩, ⟨t₀, ht₀⟩)) t_neg) t₀ (-δ)
        (by linarith [hSg_near x hx]) (abs_le.mpr ht₀) (by rw [abs_neg, abs_of_pos hδ]) ht₀_open.1
        (hxOf_eq (F (⟨x, hx⟩, ⟨t₀, ht₀⟩)) t_neg).symm
      rw [show f x = 0 from hx, sub_zero] at h
      have : 0 < t₀ - -δ := by linarith [ht₀_open.1]
      nlinarith
    have hf_pos_neg : f (xOf (F (⟨x, hx⟩, ⟨t₀, ht₀⟩)) t_pos) < 0 := by
      have h := hF_step_eq (xOf (F (⟨x, hx⟩, ⟨t₀, ht₀⟩)) t_pos) x δ t₀
        (hnear_t t_pos) (by rw [abs_of_pos hδ]) (abs_le.mpr ht₀) ht₀_open.2
        (hxOf_eq (F (⟨x, hx⟩, ⟨t₀, ht₀⟩)) t_pos)
      rw [show f x = 0 from hx, zero_sub] at h
      have : 0 < δ - t₀ := by linarith [ht₀_open.2]
      nlinarith
    have hcont_neg : Continuous (fun y' => f (xOf y' t_neg)) :=
      hf_cont.comp (hxOf_cont.comp (continuous_id.prodMk continuous_const))
    have hcont_pos : Continuous (fun y' => f (xOf y' t_pos)) :=
      hf_cont.comp (hxOf_cont.comp (continuous_id.prodMk continuous_const))
    have hU : ∀ᶠ y' in 𝓝 (F (⟨x, hx⟩, ⟨t₀, ht₀⟩)),
        0 < f (xOf y' t_neg) ∧ f (xOf y' t_pos) < 0 :=
      (hcont_neg.continuousAt.eventually (lt_mem_nhds hf_neg_pos)).and
        (hcont_pos.continuousAt.eventually (gt_mem_nhds hf_pos_neg))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hU
    refine ⟨r, hr, fun y' hy' => ?_⟩
    obtain ⟨h1, h2⟩ := hball y' hy'
    let g : ℝ → ℝ := fun t => f (xOf y' ⟨max (-δ) (min δ t), ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩)
    have hg_cont : Continuous g := by
      refine hf_cont.comp (hxOf_cont.comp (continuous_const.prodMk (Continuous.subtype_mk ?_ _)))
      fun_prop
    have hg_neg : 0 < g (-δ) := by
      simpa [g, t_neg, min_eq_right (show -δ ≤ δ by linarith)] using h1
    have hg_pos : g δ < 0 := by
      simpa [g, t_pos, max_eq_right (show -δ ≤ δ by linarith)] using h2
    obtain ⟨t', ht'Icc, hgt'⟩ := intermediate_value_Icc' (show -δ ≤ δ by linarith) hg_cont.continuousOn
      ⟨hg_pos.le, hg_neg.le⟩
    have ht'_open : t' ∈ Ioo (-δ) δ := by
      constructor
      · by_contra hle; have : t' = -δ := le_antisymm (not_lt.mp hle) ht'Icc.1; subst this; linarith
      · by_contra hle; have : t' = δ := le_antisymm ht'Icc.2 (not_lt.mp hle); subst this; linarith
    have ht'_clamp : max (-δ) (min δ t') = t' := by
      rw [min_eq_right ht'Icc.2, max_eq_right ht'Icc.1]
    have hfx' : f (xOf y' ⟨t', ht'Icc⟩) = 0 := by
      simpa [g, ht'_clamp] using hgt'
    exact ⟨⟨⟨xOf y' ⟨t', ht'Icc⟩, hfx'⟩, ⟨t', ht'Icc⟩⟩, ⟨trivial, ht'_open⟩, hxOf_eq y' ⟨t', ht'Icc⟩⟩
  have hband_sub_Wopen : ∀ y : E, |f y| < ε₀ * δ / 4 → y ∈ W_open := by
    intro y hy
    let t_neg : Icc (-δ) δ := ⟨-δ, ⟨le_rfl, by linarith⟩⟩
    let t_pos : Icc (-δ) δ := ⟨δ, ⟨by linarith, le_rfl⟩⟩
    let t_zero : Icc (-δ) δ := ⟨0, ⟨by linarith, hδ.le⟩⟩
    have hxOf_0 : xOf y t_zero = y := (hxOf_uniq y t_zero y (by simp [t_zero])).symm
    have hy_near : infDist y (frontier Ω) < ρ₀ / 4 := by
      have h1 := mollifiedDist_dist_le Ω ε hε y
      have h2 := abs_signedDist_eq_infDist_frontier hB hLip y
      rw [← h2]
      have h3 : |signedDist Ω y| ≤ |f y| + |f y - signedDist Ω y| := by
        have := abs_sub (f y) (signedDist Ω y)
        linarith [abs_sub_abs_le_abs_sub (signedDist Ω y) (f y), abs_sub_comm (signedDist Ω y) (f y)]
      have h4 : ε₀ * δ < ρ₀ / 8 := by nlinarith
      linarith
    have hnear_t : ∀ t : Icc (-δ) δ, infDist (xOf y t) (frontier Ω) < ρ₀ / 2 := by
      intro t
      have hdist := hxOf_lip y y t t_zero
      rw [sub_self, norm_zero, zero_add, hxOf_0, show t_zero.1 = 0 from rfl, sub_zero] at hdist
      have ht_abs : |t.1| ≤ δ := abs_le.mpr t.2
      calc infDist (xOf y t) (frontier Ω)
          ≤ infDist y (frontier Ω) + dist (xOf y t) y := infDist_le_infDist_add_dist
        _ < ρ₀ / 4 + 2 * (M_V * δ) := by
            rw [dist_eq_norm]; linarith [mul_le_mul_of_nonneg_left ht_abs hM_V.le]
        _ < ρ₀ / 2 := by nlinarith
    have hf_neg_pos : 0 < f (xOf y t_neg) := by
      have h := hF_step_eq y (xOf y t_neg) 0 (-δ) (by linarith) (by simp [hδ.le])
        (by rw [abs_neg, abs_of_pos hδ]) (by linarith) (by rw [zero_smul, add_zero]; exact (hxOf_eq y t_neg).symm)
      have := (abs_lt.mp hy).1
      linarith
    have hf_pos_neg : f (xOf y t_pos) < 0 := by
      have h := hF_step_eq (xOf y t_pos) y δ 0 (hnear_t t_pos) (by rw [abs_of_pos hδ])
        (by simp [hδ.le]) hδ (by rw [zero_smul, add_zero]; exact hxOf_eq y t_pos)
      have := (abs_lt.mp hy).2
      linarith
    let g : ℝ → ℝ := fun t => f (xOf y ⟨max (-δ) (min δ t), ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩)
    have hg_cont : Continuous g := by
      refine hf_cont.comp (hxOf_cont.comp (continuous_const.prodMk (Continuous.subtype_mk ?_ _)))
      fun_prop
    have hg_neg : 0 < g (-δ) := by simpa [g, t_neg, min_eq_right (show -δ ≤ δ by linarith)] using hf_neg_pos
    have hg_pos : g δ < 0 := by simpa [g, t_pos, max_eq_right (show -δ ≤ δ by linarith)] using hf_pos_neg
    obtain ⟨t', ht'Icc, hgt'⟩ := intermediate_value_Icc' (show -δ ≤ δ by linarith) hg_cont.continuousOn
      ⟨hg_pos.le, hg_neg.le⟩
    have ht'_open : t' ∈ Ioo (-δ) δ := by
      constructor
      · by_contra hle; have : t' = -δ := le_antisymm (not_lt.mp hle) ht'Icc.1; subst this; linarith
      · by_contra hle; have : t' = δ := le_antisymm ht'Icc.2 (not_lt.mp hle); subst this; linarith
    have ht'_clamp : max (-δ) (min δ t') = t' := by
      rw [min_eq_right ht'Icc.2, max_eq_right ht'Icc.1]
    have hfx' : f (xOf y ⟨t', ht'Icc⟩) = 0 := by simpa [g, ht'_clamp] using hgt'
    exact ⟨⟨⟨xOf y ⟨t', ht'Icc⟩, hfx'⟩, ⟨t', ht'Icc⟩⟩, ⟨trivial, ht'_open⟩, hxOf_eq y ⟨t', ht'Icc⟩⟩
  -- Existence and continuity of τ₁ (for signedDist Ω) and τ₂ (for f_h)
  have hd_mono : ∀ x : Sg, StrictMonoOn (fun t => signedDist Ω (x.1 + t • V x.1)) (Icc (-δ) δ) := by
    intro x t₁ ht₁ t₂ ht₂ hlt
    have hdist1 : dist (x.1 + t₁ • V x.1) x.1 < ρ₀ / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have : |t₁| ≤ δ := abs_le.mpr ht₁
      linarith [mul_le_mul this (hV_bound x.1) (norm_nonneg _) hδ.le]
    have hdist2 : dist (x.1 + t₂ • V x.1) x.1 < ρ₀ / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have : |t₂| ≤ δ := abs_le.mpr ht₂
      linarith [mul_le_mul this (hV_bound x.1) (norm_nonneg _) hδ.le]
    have heq : x.1 + t₂ • V x.1 = (x.1 + t₁ • V x.1) + (t₂ - t₁) • V x.1 := by module
    show signedDist Ω (x.1 + t₁ • V x.1) < signedDist Ω (x.1 + t₂ • V x.1)
    rw [heq]
    have hgr := signedDist_growth hB hLip hρ₀ hε₀ (sub_pos.mpr hlt) (by linarith [ht₁.1, ht₂.2])
      (hcone x.1 (by linarith [hSg_near x.1 x.2])) (by linarith [hSg_near x.1 x.2]) hdist1 (by rwa [← heq])
    linarith [mul_pos hε₀ (sub_pos.mpr hlt)]
  have hd_neg : ∀ x : Sg, signedDist Ω (x.1 + (-δ) • V x.1) < 0 := by
    intro x
    have h0 : |signedDist Ω x.1| ≤ 2 * ε := by
      have := mollifiedDist_dist_le Ω ε hε x.1
      rwa [show mollifiedDist Ω ε hε x.1 = 0 from x.2, zero_sub, abs_neg] at this
    have hdist1 : dist (x.1 + (-δ) • V x.1) x.1 < ρ₀ / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ]
      linarith [mul_le_mul_of_nonneg_left (hV_bound x.1) hδ.le]
    have heq : x.1 = (x.1 + (-δ) • V x.1) + δ • V x.1 := by module
    have hgr := signedDist_growth hB hLip hρ₀ hε₀ hδ (by linarith)
      (hcone x.1 (by linarith [hSg_near x.1 x.2])) (by linarith [hSg_near x.1 x.2]) hdist1
      (by rw [← heq, dist_self]; positivity)
    rw [← heq] at hgr
    linarith [(abs_le.mp h0).2]
  have hd_pos : ∀ x : Sg, 0 < signedDist Ω (x.1 + δ • V x.1) := by
    intro x
    have h0 : |signedDist Ω x.1| ≤ 2 * ε := by
      have := mollifiedDist_dist_le Ω ε hε x.1
      rwa [show mollifiedDist Ω ε hε x.1 = 0 from x.2, zero_sub, abs_neg] at this
    have hdist2 : dist (x.1 + δ • V x.1) x.1 < ρ₀ / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
      linarith [mul_le_mul_of_nonneg_left (hV_bound x.1) hδ.le]
    have hgr := signedDist_growth hB hLip hρ₀ hε₀ hδ (by linarith)
      (hcone x.1 (by linarith [hSg_near x.1 x.2])) (by linarith [hSg_near x.1 x.2])
      (by rw [dist_self]; positivity) hdist2
    linarith [(abs_le.mp h0).1]
  have hτ₁_ex : ∀ x : Sg, ∃ t ∈ Ioo (-δ) δ, signedDist Ω (x.1 + t • V x.1) = 0 := by
    intro x
    have hcont : Continuous (fun t : ℝ => signedDist Ω (x.1 + t • V x.1)) :=
      (lipschitzWith_signedDist Ω).continuous.comp (by fun_prop)
    obtain ⟨t, htIcc, ht0⟩ := intermediate_value_Icc (show -δ ≤ δ by linarith) hcont.continuousOn
      ⟨(hd_neg x).le, (hd_pos x).le⟩
    refine ⟨t, ⟨?_, ?_⟩, ht0⟩
    · by_contra hle; have : t = -δ := le_antisymm (not_lt.mp hle) htIcc.1; subst this; linarith [hd_neg x]
    · by_contra hle; have : t = δ := le_antisymm htIcc.2 (not_lt.mp hle); subst this; linarith [hd_pos x]
  choose τ₁ hτ₁_mem hτ₁_zero using hτ₁_ex
  have hc_line : Continuous (fun p : Sg × ℝ => p.1.1 + p.2 • V p.1.1) :=
    (continuous_subtype_val.comp continuous_fst).add
      (continuous_snd.smul (hV_cont.comp (continuous_subtype_val.comp continuous_fst)))
  have hτ₁_cont : Continuous τ₁ := by
    refine continuous_implicit_root hδ (G := fun (x : Sg) (t : ℝ) => signedDist Ω (x.1 + t • V x.1)) ?_
      hd_mono hτ₁_mem hτ₁_zero
    exact (lipschitzWith_signedDist Ω).continuous.comp hc_line
  have hf_h_neg : ∀ x : Sg, f_h (x.1 + (-δ) • V x.1) < 0 := by
    intro x
    have h1 := hf_growth (x.1 + (-δ) • V x.1)
      (by
        calc infDist (x.1 + (-δ) • V x.1) (frontier Ω)
            ≤ infDist x.1 (frontier Ω) + dist (x.1 + (-δ) • V x.1) x.1 := infDist_le_infDist_add_dist
          _ < ρ₀ / 4 + δ * M_V := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ]
              linarith [hSg_near x.1 x.2, mul_le_mul_of_nonneg_left (hV_bound x.1) hδ.le]
          _ < ρ₀ / 2 := by nlinarith)
      (V x.1 - V (x.1 + (-δ) • V x.1))
      (by
        have hL := hL_V.dist_le_mul x.1 (x.1 + (-δ) • V x.1)
        rw [dist_eq_norm, dist_eq_norm, show x.1 - (x.1 + (-δ) • V x.1) = δ • V x.1 by module,
          norm_smul, Real.norm_of_nonneg hδ.le] at hL
        calc ‖V x.1 - V (x.1 + (-δ) • V x.1)‖ ≤ (L_V : ℝ) * (δ * ‖V x.1‖) := hL
          _ ≤ (L_V : ℝ) * (δ * M_V) := by gcongr; exact hV_bound x.1
          _ < ε₀ / 2 := by linarith)
      δ hδ (by linarith)
    have heq : (x.1 + (-δ) • V x.1) + δ • (V (x.1 + (-δ) • V x.1) + (V x.1 - V (x.1 + (-δ) • V x.1))) = x.1 := by
      module
    rw [heq, show f x.1 = 0 from x.2] at h1
    have h2 := (abs_lt.mp (hf_h_close (x.1 + (-δ) • V x.1))).2
    linarith
  have hf_h_pos : ∀ x : Sg, 0 < f_h (x.1 + δ • V x.1) := by
    intro x
    have h1 := hf_growth x.1 (by linarith [hSg_near x.1 x.2]) 0 (by simp [hε₀]) δ hδ (by linarith)
    rw [add_zero, show f x.1 = 0 from x.2, sub_zero] at h1
    have h2 := (abs_lt.mp (hf_h_close (x.1 + δ • V x.1))).1
    linarith
  have hτ₂_ex : ∀ x : Sg, ∃ t ∈ Ioo (-δ) δ, f_h (x.1 + t • V x.1) = 0 := by
    intro x
    have hcont : Continuous (fun t : ℝ => f_h (x.1 + t • V x.1)) :=
      hf_h_cont.comp (by fun_prop)
    obtain ⟨t, htIcc, ht0⟩ := intermediate_value_Icc (show -δ ≤ δ by linarith) hcont.continuousOn
      ⟨(hf_h_neg x).le, (hf_h_pos x).le⟩
    refine ⟨t, ⟨?_, ?_⟩, ht0⟩
    · by_contra hle; have : t = -δ := le_antisymm (not_lt.mp hle) htIcc.1; subst this; linarith [hf_h_neg x]
    · by_contra hle; have : t = δ := le_antisymm htIcc.2 (not_lt.mp hle); subst this; linarith [hf_h_pos x]
  choose τ₂ hτ₂_mem hτ₂_zero using hτ₂_ex
  have hτ₂_cont : Continuous τ₂ := by
    refine continuous_implicit_root hδ (G := fun (x : Sg) (t : ℝ) => f_h (x.1 + t • V x.1)) ?_
      (fun x => hf_h_mono x.1 x.2) hτ₂_mem hτ₂_zero
    exact hf_h_cont.comp hc_line
  -- Define Ψ and Ψ_inv
  let move (a b : Sg → ℝ) (y : E) : E :=
    if hy : y ∈ W then
      let p := eF.symm ⟨y, hy⟩
      p.1.1 + piecewiseLin δ (a p.1) (b p.1) p.2.1 • V p.1.1
    else y
  have hmove_F : ∀ (a b : Sg → ℝ) (p : Sg × Icc (-δ) δ),
      move a b (F p) = p.1.1 + piecewiseLin δ (a p.1) (b p.1) p.2.1 • V p.1.1 := by
    intro a b p
    have hmem : F p ∈ W := ⟨p, rfl⟩
    simp only [move, dif_pos hmem]
    have hsymm : eF.symm ⟨F p, hmem⟩ = p := eF.symm_apply_apply p
    rw [hsymm]
  have hmove_cont : ∀ (a b : Sg → ℝ), Continuous a → Continuous b →
      (∀ x, a x ∈ Ioo (-δ) δ) → (∀ x, b x ∈ Ioo (-δ) δ) → Continuous (move a b) := by
    intro a b ha_cont hb_cont ha_mem hb_mem
    have h1 : ContinuousOn (move a b) W := by
      have hcomp : Continuous (fun y : W =>
          let p := eF.symm y
          p.1.1 + piecewiseLin δ (a p.1) (b p.1) p.2.1 • V p.1.1) := by
        have hpl : Continuous (fun y : W => piecewiseLin δ (a (eF.symm y).1) (b (eF.symm y).1) (eF.symm y).2.1) := by
          refine (piecewiseLin_continuous hδ).comp_continuous
            (((ha_cont.comp (continuous_fst.comp eF.symm.continuous)).prodMk
              (hb_cont.comp (continuous_fst.comp eF.symm.continuous))).prodMk
              (continuous_subtype_val.comp (continuous_snd.comp eF.symm.continuous))) ?_
          intro y
          exact ⟨⟨ha_mem _, hb_mem _⟩, trivial⟩
        exact (continuous_subtype_val.comp (continuous_fst.comp eF.symm.continuous)).add
          (hpl.smul (hV_cont.comp (continuous_subtype_val.comp (continuous_fst.comp eF.symm.continuous))))
      rw [continuousOn_iff_continuous_restrict]
      refine hcomp.congr fun ⟨y, hy⟩ => ?_
      simp [move, hy]
    have h2 : ContinuousOn (move a b) W_openᶜ := by
      refine continuousOn_id.congr fun y hy => ?_
      by_cases hyW : y ∈ W
      · obtain ⟨p, rfl⟩ := hyW
        rw [hmove_F]
        have hp_bd : p.2.1 = -δ ∨ p.2.1 = δ := by
          by_contra h
          push_neg at h
          have hopen : p.2.1 ∈ Ioo (-δ) δ :=
            ⟨lt_of_le_of_ne p.2.2.1 (Ne.symm h.1), lt_of_le_of_ne p.2.2.2 h.2⟩
          exact hy ⟨p, ⟨trivial, hopen⟩, rfl⟩
        rcases hp_bd with hneg | hpos
        · rw [hneg, piecewiseLin_neg_delta (ha_mem p.1)]
          simp [F, hneg]
        · rw [hpos, piecewiseLin_pos_delta (ha_mem p.1)]
          simp [F, hpos]
      · simp [move, hyW]
    have hunion : W ∪ W_openᶜ = univ := by
      ext y; simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases h : y ∈ W_open
      · left; obtain ⟨p, _, rfl⟩ := h; exact ⟨p, rfl⟩
      · right; exact h
    rw [← continuousOn_univ, ← hunion]
    exact h1.union_of_isClosed h2 hW_closed hW_open_isOpen.isClosed_compl
  have hmove_inv : ∀ (a b : Sg → ℝ),
      (∀ x, a x ∈ Ioo (-δ) δ) → (∀ x, b x ∈ Ioo (-δ) δ) →
      ∀ y, move b a (move a b y) = y := by
    intro a b ha hb y
    by_cases hy : y ∈ W
    · obtain ⟨p, rfl⟩ := hy
      rw [hmove_F]
      let t' : Icc (-δ) δ := ⟨piecewiseLin δ (a p.1) (b p.1) p.2.1,
        piecewiseLin_mem_Icc (ha p.1) (hb p.1) p.2.2⟩
      change move b a (F (p.1, t')) = F p
      rw [hmove_F]
      dsimp only [t', F]
      rw [piecewiseLin_inv (ha p.1) (hb p.1)]
    · simp [move, hy]
  let Ψ : E ≃ₜ E :=
    { toFun := move τ₂ τ₁
      invFun := move τ₁ τ₂
      left_inv := hmove_inv τ₂ τ₁ hτ₂_mem hτ₁_mem
      right_inv := hmove_inv τ₁ τ₂ hτ₁_mem hτ₂_mem
      continuous_toFun := hmove_cont τ₂ τ₁ hτ₂_cont hτ₁_cont hτ₂_mem hτ₁_mem
      continuous_invFun := hmove_cont τ₁ τ₂ hτ₁_cont hτ₂_cont hτ₁_mem hτ₂_mem }
  have hΨ_iff : ∀ y : E, f_h y ≤ 0 ↔ Ψ y ∈ closure Ω := by
    intro y
    have hcl_iff_d : ∀ z : E, z ∈ closure Ω ↔ signedDist Ω z ≤ 0 := by
      intro z
      constructor
      · intro hz
        rw [signedDist, infDist_zero_of_mem hz, zero_sub]
        linarith [infDist_nonneg (x := z) (s := Ωᶜ)]
      · intro hz
        by_contra hzn
        have h1 : infDist z Ωᶜ = 0 := infDist_zero_of_mem fun h => hzn (subset_closure h)
        have h2 : 0 < infDist z (closure Ω) :=
          (isClosed_closure.notMem_iff_infDist_pos hLip.2.1.nonempty.closure).mp hzn
        rw [signedDist, h1, sub_zero] at hz
        linarith
    rw [hcl_iff_d]
    by_cases hy : y ∈ W
    · obtain ⟨p, rfl⟩ := hy
      change f_h (p.1.1 + p.2.1 • V p.1.1) ≤ 0 ↔ signedDist Ω (move τ₂ τ₁ (F p)) ≤ 0
      rw [hmove_F]
      have h1 : f_h (p.1.1 + p.2.1 • V p.1.1) ≤ 0 ↔ p.2.1 ≤ τ₂ p.1 := by
        rw [← hτ₂_zero p.1]
        exact (hf_h_mono p.1.1 p.1.2).le_iff_le p.2.2 ⟨(hτ₂_mem p.1).1.le, (hτ₂_mem p.1).2.le⟩
      have h2 : signedDist Ω (p.1.1 + piecewiseLin δ (τ₂ p.1) (τ₁ p.1) p.2.1 • V p.1.1) ≤ 0 ↔
          piecewiseLin δ (τ₂ p.1) (τ₁ p.1) p.2.1 ≤ τ₁ p.1 := by
        rw [← hτ₁_zero p.1]
        exact (hd_mono p.1).le_iff_le
          (piecewiseLin_mem_Icc (hτ₂_mem p.1) (hτ₁_mem p.1) p.2.2)
          ⟨(hτ₁_mem p.1).1.le, (hτ₁_mem p.1).2.le⟩
      rw [h1, h2, piecewiseLin_le_iff (hτ₂_mem p.1) (hτ₁_mem p.1)]
    · have hΨy : Ψ y = y := by simp [Ψ, move, hy]
      rw [hΨy]
      have hfy_ge : ε₀ * δ / 4 ≤ |f y| := by
        by_contra hlt
        push_neg at hlt
        obtain ⟨p, _, rfl⟩ := hband_sub_Wopen y hlt
        exact hy ⟨p, rfl⟩
      have hclose := abs_lt.mp (hf_h_close y)
      have hdist := abs_le.mp (mollifiedDist_dist_le Ω ε hε y)
      rcases le_or_gt 0 (f y) with hpos | hneg
      · rw [abs_of_nonneg hpos] at hfy_ge
        have h1 : ¬ (f_h y ≤ 0) := by linarith
        have h2 : ¬ (signedDist Ω y ≤ 0) := by linarith
        simp [h1, h2]
      · rw [abs_of_neg hneg] at hfy_ge
        have h1 : f_h y ≤ 0 := by linarith
        have h2 : signedDist Ω y ≤ 0 := by linarith
        simp [h1, h2]
  exact ⟨Ψ.subtype hΨ_iff⟩

/-! Section 4: Kuhn/Freudenthal triangulation and PL approximation -/

noncomputable def lat {n : ℕ} (h : ℝ) (u : Fin (n + 1) → ℤ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (fun i => h * (u i : ℝ))

lemma lat_apply {n : ℕ} (h : ℝ) (u : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    lat h u i = h * (u i : ℝ) := rfl

lemma lat_injective {n : ℕ} {h : ℝ} (hh : 0 < h) :
    Function.Injective (lat (n := n) h) := by
  intro u v huv
  ext i
  have hi : lat h u i = lat h v i := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) => (x : Fin (n + 1) → ℝ)) huv) i
  simp only [lat_apply] at hi
  exact_mod_cast mul_left_cancel₀ hh.ne' hi

lemma lat_sum_apply {n : ℕ} (h : ℝ) {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (p : ι → (Fin (n + 1) → ℤ)) (i : Fin (n + 1)) :
    (∑ v ∈ s, w v • lat h (p v)) i = ∑ v ∈ s, w v * (h * (p v i : ℝ)) := by
  show (WithLp.ofLp (∑ v ∈ s, w v • lat h (p v))) i = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => rfl

lemma lat_weights_mem_convexHull {n : ℕ} (h : ℝ) (s : Finset (Fin (n + 1) → ℤ))
    (w : (Fin (n + 1) → ℤ) → ℝ) (hw : ∀ u ∈ s, 0 ≤ w u) (hsum : ∑ u ∈ s, w u = 1) :
    ∑ u ∈ s, w u • lat h u ∈
      convexHull ℝ ((s.image (lat h) : Finset (EuclideanSpace ℝ (Fin (n + 1)))) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  (convex_convexHull ℝ _).sum_mem hw hsum
    (fun u hu => subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu)))

lemma lat_weights_of_mem_convexHull {n : ℕ} {h : ℝ} (hh : 0 < h) {s : Finset (Fin (n + 1) → ℤ)}
    {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ∈ convexHull ℝ ((s.image (lat h) : Finset (EuclideanSpace ℝ (Fin (n + 1)))) :
        Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ w : (Fin (n + 1) → ℤ) → ℝ, (∀ u ∈ s, 0 ≤ w u) ∧ ∑ u ∈ s, w u = 1 ∧
      ∑ u ∈ s, w u • lat h u = y := by
  classical
  rw [Finset.mem_convexHull'] at hy
  obtain ⟨w', hw0, hw1, heq⟩ := hy
  refine ⟨fun u => w' (lat h u), fun u hu => hw0 _ (Finset.mem_image_of_mem _ hu), ?_, ?_⟩
  · rw [← hw1, Finset.sum_image (fun a _ b _ hab => lat_injective hh hab)]
  · rw [← heq, Finset.sum_image (fun a _ b _ hab => lat_injective hh hab)]

def IsKuhnChain {n : ℕ} (s : Finset (Fin (n + 1) → ℤ)) : Prop :=
  s.Nonempty ∧
  (∀ u ∈ s, ∀ v ∈ s, (∀ i, u i ≤ v i) ∨ (∀ i, v i ≤ u i)) ∧
  (∀ u ∈ s, ∀ v ∈ s, ∀ i, u i ≤ v i + 1)

lemma isKuhnChain_subset {n : ℕ} {s t : Finset (Fin (n + 1) → ℤ)}
    (hs : IsKuhnChain s) (hts : t ⊆ s) (ht : t.Nonempty) : IsKuhnChain t :=
  ⟨ht, fun u hu v hv => hs.2.1 u (hts hu) v (hts hv),
   fun u hu v hv => hs.2.2 u (hts hu) v (hts hv)⟩

lemma kuhn_exists_min {n : ℕ} {s : Finset (Fin (n + 1) → ℤ)} (hs : IsKuhnChain s) :
    ∃ u₀ ∈ s, ∀ u ∈ s, ∀ i, u₀ i ≤ u i := by
  obtain ⟨hsn, htot, -⟩ := hs
  revert hsn htot
  induction s using Finset.induction_on with
  | empty => intro hsn; exact (Finset.not_nonempty_empty hsn).elim
  | insert a t ha ih =>
    intro _ htot
    by_cases ht : t.Nonempty
    · obtain ⟨u₀, hu₀t, hu₀min⟩ := ih ht (fun u hu v hv =>
        htot u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv))
      rcases htot a (Finset.mem_insert_self a t) u₀ (Finset.mem_insert_of_mem hu₀t) with hau | hua
      · refine ⟨a, Finset.mem_insert_self a t, fun u hu i => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hut
        · exact le_rfl
        · exact (hau i).trans (hu₀min u hut i)
      · refine ⟨u₀, Finset.mem_insert_of_mem hu₀t, fun u hu i => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hut
        · exact hua i
        · exact hu₀min u hut i
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      refine ⟨a, Finset.mem_insert_self a _, fun u hu i => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact le_rfl
      · exact absurd hu (Finset.notMem_empty _)

lemma sum_fin_tele (a : ℕ → ℝ) (m : ℕ) : ∑ k : Fin m, (a (k.1 + 1) - a k.1) = a m - a 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => a (k + 1) - a k) m, Finset.sum_range_sub]

lemma sum_fin_tele_lt (a : ℕ → ℝ) (m p : ℕ) (hp : p ≤ m) :
    ∑ k : Fin m, (if k.1 < p then a (k.1 + 1) - a k.1 else 0) = a p - a 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < p then a (k + 1) - a k else 0) m, ← Finset.sum_filter]
  have hf : (Finset.range m).filter (fun k => k < p) = Finset.range p := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hf, Finset.sum_range_sub]

lemma kuhn_exists_rep {n : ℕ} {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ (s : Finset (Fin (n + 1) → ℤ)) (w : (Fin (n + 1) → ℤ) → ℝ),
      IsKuhnChain s ∧ (∀ u ∈ s, 0 < w u) ∧ ∑ u ∈ s, w u = 1 ∧
      ∑ u ∈ s, w u • lat h u = x := by
  classical
  let z : Fin (n + 1) → ℤ := fun i => ⌊x i / h⌋
  let r : Fin (n + 1) → ℝ := fun i => x i / h - (z i : ℝ)
  have hr0 : ∀ i, 0 ≤ r i := fun i => Int.fract_nonneg (x i / h)
  have hr1 : ∀ i, r i < 1 := fun i => Int.fract_lt_one (x i / h)
  let A : Finset ℝ := insert 0 (insert 1 ((Finset.univ : Finset (Fin (n + 1))).image r))
  let L : List ℝ := A.sort (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) :=
    List.Pairwise.imp₂ (fun a b hab hne => lt_of_le_of_ne hab hne) (A.pairwise_sort (· ≤ ·)) (A.sort_nodup (· ≤ ·))
  have hL_mono : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length), a < b → L[a] < L[b] :=
    fun ha hb h => List.pairwise_iff_getElem.mp hL_sorted _ _ ha hb h
  have hL_mem : ∀ a, a ∈ L ↔ a ∈ A := fun a => Finset.mem_sort _
  have hA0 : (0 : ℝ) ∈ A := Finset.mem_insert_self _ _
  have hA1 : (1 : ℝ) ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hA_bounds : ∀ a ∈ A, 0 ≤ a ∧ a ≤ 1 := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨le_rfl, zero_le_one⟩
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨zero_le_one, le_rfl⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        exact ⟨hr0 i, (hr1 i).le⟩
  have hL_len : 2 ≤ L.length := by
    have hcard : 2 ≤ A.card := by
      have hsub : ({0, 1} : Finset ℝ) ⊆ A := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hA0
        · rw [Finset.mem_singleton.mp ha]; exact hA1
      have h2 : ({0, 1} : Finset ℝ).card = 2 := by simp
      exact h2 ▸ Finset.card_le_card hsub
    simpa [L, Finset.length_sort] using hcard
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = L.length - 1 := ⟨_, rfl⟩
  have hm_pos : 0 < m := by omega
  have hm_eq : m + 1 = L.length := by omega
  have hL_lt : ∀ (k : Fin m), L[k.1]'(by omega) < L[k.1 + 1]'(by omega) := by
    intro k
    exact hL_mono (by omega) (by omega) (by omega)
  have hL_zero : L[0]'(by omega) = 0 := by
    have hmem0 : L[0]'(by omega) ∈ A := (hL_mem _).mp (List.getElem_mem _)
    apply le_antisymm _ (hA_bounds _ hmem0).1
    obtain ⟨j, hj, hj0⟩ := List.mem_iff_getElem.mp ((hL_mem 0).mpr hA0)
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hj0.le
    · exact (hL_mono (by omega) hj hjpos).le.trans hj0.le
  have hL_last : L[m]'(by omega) = 1 := by
    have hmem1 : L[m]'(by omega) ∈ A := (hL_mem _).mp (List.getElem_mem _)
    apply le_antisymm (hA_bounds _ hmem1).2
    obtain ⟨j, hj, hj1⟩ := List.mem_iff_getElem.mp ((hL_mem 1).mpr hA1)
    by_cases hjm : j = m
    · subst hjm; exact hj1.ge
    · have hjlt : j < m := by omega
      exact hj1.ge.trans (hL_mono hj (by omega) hjlt).le
  let u : Fin m → (Fin (n + 1) → ℤ) :=
    fun k i => z i + if L[k.1 + 1]'(by omega) ≤ r i then 1 else 0
  let wt : Fin m → ℝ := fun k => L[k.1 + 1]'(by omega) - L[k.1]'(by omega)
  have hwt_pos : ∀ k : Fin m, 0 < wt k := fun k => sub_pos.mpr (hL_lt k)
  let el : ℕ → ℝ := fun k => L.getD k 0
  have hel : ∀ (k : ℕ) (hk : k < L.length), el k = L[k] :=
    fun k hk => List.getD_eq_getElem (l := L) (d := (0 : ℝ)) hk
  have hwt : ∀ k : Fin m, wt k = el (k.1 + 1) - el k.1 := fun k => by
    rw [hel (k.1 + 1) (by omega), hel k.1 (by omega)]
  have hsum_wt : ∑ k : Fin m, wt k = 1 := by
    simp_rw [hwt]
    rw [sum_fin_tele el m, hel m (by omega), hel 0 (by omega), hL_last, hL_zero, sub_zero]
  have hu_inj : Function.Injective u := by
    intro k₁ k₂ heq
    by_contra hne
    wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
    · exact this heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (by
        intro h; exact hne (Fin.ext h.symm)))
    have h1 : L[k₁.1 + 1]'(by omega) < L[k₂.1 + 1]'(by omega) :=
      hL_mono (by omega) (by omega) (by omega)
    have hpos : 0 < L[k₁.1 + 1]'(by omega) := by
      rw [← hL_zero]
      exact hL_mono (by omega) (by omega) (by omega)
    have hlt1 : L[k₁.1 + 1]'(by omega) < 1 := by
      rw [← hL_last]
      exact hL_mono (by omega) (by omega) (by omega)
    have hmem : L[k₁.1 + 1]'(by omega) ∈ A := (hL_mem _).mp (List.getElem_mem _)
    rcases Finset.mem_insert.mp hmem with h0 | hmem
    · linarith
    · rcases Finset.mem_insert.mp hmem with h1' | hmem
      · linarith
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        have hui := congrFun heq i
        have e1 : L[k₁.1 + 1]'(by omega) ≤ r i := hi.ge
        have e2 : ¬ L[k₂.1 + 1]'(by omega) ≤ r i := by rw [hi]; exact not_le.mpr h1
        simp only [u, if_pos e1, if_neg e2] at hui <;> omega
  let s : Finset (Fin (n + 1) → ℤ) := Finset.univ.image u
  let w : (Fin (n + 1) → ℤ) → ℝ := fun v =>
    if hv : ∃ k : Fin m, u k = v then wt (Classical.choose hv) else 0
  have hw_u : ∀ k : Fin m, w (u k) = wt k := by
    intro k
    have hex : ∃ k' : Fin m, u k' = u k := ⟨k, rfl⟩
    simp only [w, dif_pos hex]
    rw [hu_inj (Classical.choose_spec hex)]
  refine ⟨s, w, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨u ⟨0, hm_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ?_, ?_⟩
    · intro u₁ hu₁ u₂ hu₂
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hu₂
      rcases le_total k₁.1 k₂.1 with hle | hle
      · right; intro i; dsimp only [u]
        have hLle : L[k₁.1 + 1]'(by omega) ≤ L[k₂.1 + 1]'(by omega) := by
          rcases eq_or_lt_of_le hle with h | h
          · simp [h]
          · exact (hL_mono (by omega) (by omega) (by omega)).le
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (hLle.trans h1) h2
        · omega
        · exact le_rfl
      · left; intro i; dsimp only [u]
        have hLle : L[k₂.1 + 1]'(by omega) ≤ L[k₁.1 + 1]'(by omega) := by
          rcases eq_or_lt_of_le hle with h | h
          · simp [h]
          · exact (hL_mono (by omega) (by omega) (by omega)).le
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (hLle.trans h1) h2
        · omega
        · exact le_rfl
    · intro u₁ hu₁ u₂ hu₂ i
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hu₂
      dsimp only [u]; split_ifs <;> omega
  · intro u₁ hu₁
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu₁
    rw [hw_u k]; exact hwt_pos k
  · rw [Finset.sum_image (fun k₁ _ k₂ _ h => hu_inj h)]
    simp_rw [hw_u]
    exact hsum_wt
  · ext i
    rw [Finset.sum_image (fun k₁ _ k₂ _ h => hu_inj h)]
    simp_rw [hw_u]
    have hsa : (∑ k : Fin m, wt k • lat h (u k)) i = ∑ k : Fin m, wt k * (h * (u k i : ℝ)) := by
      show (WithLp.ofLp (∑ k : Fin m, wt k • lat h (u k))) i = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ => rfl
    rw [hsa]
    have hsum_ind : ∑ k : Fin m, wt k * (if L[k.1 + 1]'(by omega) ≤ r i then (1 : ℝ) else 0) = r i := by
      have hri_mem : r i ∈ A :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      obtain ⟨p, hp, hLp⟩ := List.mem_iff_getElem.mp ((hL_mem (r i)).mpr hri_mem)
      have hpm : p ≤ m := by omega
      have hcongr : ∀ k : Fin m,
          wt k * (if L[k.1 + 1]'(by omega) ≤ r i then (1 : ℝ) else 0) =
          if k.1 < p then wt k else 0 := by
        intro k
        by_cases hkp : k.1 < p
        · have hle : L[k.1 + 1]'(by omega) ≤ r i := by
            rw [← hLp]
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkp) with h | h
            · subst h; exact le_rfl
            · exact (hL_mono (by omega) hp h).le
          simp [hkp, hle]
        · have hgt : r i < L[k.1 + 1]'(by omega) := by
            rw [← hLp]
            exact hL_mono hp (by omega) (by omega)
          simp [hkp, not_le.mpr hgt]
      simp_rw [hcongr, hwt]
      rw [sum_fin_tele_lt el m p hpm, hel p hp, hel 0 (by omega), hLp, hL_zero, sub_zero]
    have hcoord : ∑ k : Fin m, wt k * (h * (u k i : ℝ)) = h * ((z i : ℝ) + r i) := by
      have h2 : ∀ k : Fin m, wt k * (h * (u k i : ℝ)) =
          h * (wt k * (z i : ℝ)) + h * (wt k * (if L[k.1 + 1]'(by omega) ≤ r i then (1 : ℝ) else 0)) := by
        intro k; dsimp only [u]; split_ifs <;> push_cast <;> ring
      simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum_wt, one_mul, hsum_ind]
      ring
    rw [hcoord]
    dsimp only [r]
    field_simp [hh.ne']
    ring

lemma chain_exists_max {n : ℕ} (t : Finset (Fin (n + 1) → ℤ)) (ht : t.Nonempty)
    (htot : ∀ a ∈ t, ∀ b ∈ t, (∀ i, a i ≤ b i) ∨ (∀ i, b i ≤ a i)) :
    ∃ m ∈ t, ∀ v ∈ t, ∀ i, v i ≤ m i := by
  revert ht htot
  induction t using Finset.induction_on with
  | empty => intro h; exact (Finset.not_nonempty_empty h).elim
  | insert a t ha ih =>
    intro _ htot
    by_cases ht : t.Nonempty
    · obtain ⟨m, hmt, hmmax⟩ := ih ht (fun x hx y hy =>
        htot x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      rcases htot a (Finset.mem_insert_self a t) m (Finset.mem_insert_of_mem hmt) with ham | hma
      · refine ⟨m, Finset.mem_insert_of_mem hmt, fun v hv i => ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvt
        · exact ham i
        · exact hmmax v hvt i
      · refine ⟨a, Finset.mem_insert_self a t, fun v hv i => ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvt
        · exact le_rfl
        · exact (hmmax v hvt i).trans (hma i)
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      refine ⟨a, Finset.mem_insert_self a _, fun v hv i => ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact le_rfl
      · exact absurd hv (Finset.notMem_empty _)

lemma kuhn_unique_rep {n : ℕ} {h : ℝ} (hh : 0 < h)
    {s₁ s₂ : Finset (Fin (n + 1) → ℤ)} {w₁ w₂ : (Fin (n + 1) → ℤ) → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hs₁ : IsKuhnChain s₁) (hs₂ : IsKuhnChain s₂)
    (hw₁ : ∀ u ∈ s₁, 0 < w₁ u) (hw₂ : ∀ u ∈ s₂, 0 < w₂ u)
    (hsum₁ : ∑ u ∈ s₁, w₁ u = 1) (hsum₂ : ∑ u ∈ s₂, w₂ u = 1)
    (hx₁ : ∑ u ∈ s₁, w₁ u • lat h u = x) (hx₂ : ∑ u ∈ s₂, w₂ u • lat h u = x) :
    s₁ = s₂ ∧ ∀ u ∈ s₁, w₁ u = w₂ u := by
  classical
  let z : Fin (n + 1) → ℤ := fun i => ⌊x i / h⌋
  let r : Fin (n + 1) → ℝ := fun i => x i / h - (z i : ℝ)
  let T : Finset ℝ := insert 1 (((Finset.univ : Finset (Fin (n + 1))).image r).filter (0 < ·))
  have hchar : ∀ (s : Finset (Fin (n + 1) → ℤ)) (w : (Fin (n + 1) → ℤ) → ℝ),
      IsKuhnChain s → (∀ u ∈ s, 0 < w u) → ∑ u ∈ s, w u = 1 → ∑ u ∈ s, w u • lat h u = x →
      (s = T.image (fun t i => z i + if t ≤ r i then 1 else 0)) ∧
      (∀ u ∈ s, ∑ v ∈ s.filter (fun v => ∀ i, u i ≤ v i), w v =
        if hne : (Finset.univ.filter (fun i => u i = z i + 1)).Nonempty then
          (Finset.univ.filter (fun i => u i = z i + 1)).inf' hne r
        else 1) := by
    intro s w hs hw hsum hx
    obtain ⟨u₀, hu₀s, hu₀min⟩ := kuhn_exists_min hs
    have hu₀_eq : u₀ = z := by
      ext i
      have hxi : x i = ∑ u ∈ s, w u * (h * (u i : ℝ)) := by
        have := congrFun (congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) => (y : Fin (n + 1) → ℝ)) hx.symm) i
        simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, lat_apply] using this
      have hdiv : x i / h = ∑ u ∈ s, w u * (u i : ℝ) := by
        rw [hxi, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro u _
        field_simp [hh.ne']
      have hge : (u₀ i : ℝ) ≤ x i / h := by
        rw [hdiv]
        calc (u₀ i : ℝ) = ∑ u ∈ s, w u * (u₀ i : ℝ) := by rw [← Finset.sum_mul, hsum, one_mul]
          _ ≤ ∑ u ∈ s, w u * (u i : ℝ) := Finset.sum_le_sum fun u hu =>
              mul_le_mul_of_nonneg_left (by exact_mod_cast hu₀min u hu i) (hw u hu).le
      have hlt : x i / h < (u₀ i : ℝ) + 1 := by
        rw [hdiv, ← Finset.add_sum_erase _ _ hu₀s]
        have hsum_er : ∑ u ∈ s.erase u₀, w u = 1 - w u₀ := by
          have := Finset.add_sum_erase s w hu₀s
          linarith
        have h1 : ∑ u ∈ s.erase u₀, w u * (u i : ℝ) ≤ (1 - w u₀) * ((u₀ i : ℝ) + 1) := by
          rw [← hsum_er, Finset.sum_mul]
          apply Finset.sum_le_sum
          intro u hu
          have hus : u ∈ s := Finset.mem_of_mem_erase hu
          have hle : (u i : ℝ) ≤ (u₀ i : ℝ) + 1 := by exact_mod_cast hs.2.2 u hus u₀ hu₀s i
          exact mul_le_mul_of_nonneg_left hle (hw u hus).le
        have hwu₀ : 0 < w u₀ := hw u₀ hu₀s
        linarith
      exact (Int.floor_eq_iff.mpr ⟨hge, hlt⟩).symm
    subst hu₀_eq
    have hri_eq : ∀ i, r i = ∑ v ∈ s.filter (fun v => v i = z i + 1), w v := by
      intro i
      have hxi : x i = ∑ u ∈ s, w u * (h * (u i : ℝ)) := by
        have := congrFun (congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) => (y : Fin (n + 1) → ℝ)) hx.symm) i
        simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, lat_apply] using this
      have hdiv : x i / h = ∑ u ∈ s, w u * (u i : ℝ) := by
        rw [hxi, Finset.sum_div]
        apply Finset.sum_congr rfl; intro u _; field_simp [hh.ne']
      have hsub : r i = ∑ u ∈ s, w u * ((u i : ℝ) - (z i : ℝ)) := by
        dsimp only [r]
        rw [hdiv]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
      rw [hsub, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro u hu
      have h1 : z i ≤ u i := hu₀min u hu i
      have h2 : u i ≤ z i + 1 := hs.2.2 u hu z hu₀s i
      by_cases heq : u i = z i + 1
      · simp [heq]
      · have h3 : u i = z i := by omega
        simp [heq, h3]
    let W : (Fin (n + 1) → ℤ) → ℝ := fun u => ∑ v ∈ s.filter (fun v => ∀ i, u i ≤ v i), w v
    have hW_mem : ∀ u ∈ s, W u ∈ T ∧
        (∀ i, u i = z i + if W u ≤ r i then 1 else 0) ∧
        W u = if hne : (Finset.univ.filter (fun i => u i = z i + 1)).Nonempty then
          (Finset.univ.filter (fun i => u i = z i + 1)).inf' hne r
        else 1 := by
      intro u hu
      have hcoord : ∀ i, u i = z i + if W u ≤ r i then 1 else 0 := by
        intro i
        have h1 : z i ≤ u i := hu₀min u hu i
        have h2 : u i ≤ z i + 1 := hs.2.2 u hu z hu₀s i
        by_cases heq : u i = z i + 1
        · have hsub : s.filter (fun v => ∀ j, u j ≤ v j) ⊆ s.filter (fun v => v i = z i + 1) := by
            intro v hv
            rw [Finset.mem_filter] at hv ⊢
            refine ⟨hv.1, ?_⟩
            have := hv.2 i
            have := hs.2.2 v hv.1 z hu₀s i
            omega
          have hle : W u ≤ r i := by
            rw [hri_eq i]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun v hv _ =>
              (hw v (Finset.mem_filter.mp hv).1).le
          simp [heq, hle]
        · have h3 : u i = z i := by omega
          have hsub : s.filter (fun v => v i = z i + 1) ⊆ (s.filter (fun v => ∀ j, u j ≤ v j)).erase u := by
            intro v hv
            rw [Finset.mem_erase, Finset.mem_filter]
            rw [Finset.mem_filter] at hv
            refine ⟨fun h => by subst h; omega, hv.1, ?_⟩
            rcases hs.2.1 u hu v hv.1 with hle | hle
            · exact hle
            · have := hle i; omega
          have hlt : r i < W u := by
            rw [hri_eq i]
            have hu_in : u ∈ s.filter (fun v => ∀ j, u j ≤ v j) :=
              Finset.mem_filter.mpr ⟨hu, fun _ => le_rfl⟩
            have h1' : ∑ v ∈ s.filter (fun v => v i = z i + 1), w v ≤
                ∑ v ∈ (s.filter (fun v => ∀ j, u j ≤ v j)).erase u, w v :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun v hv _ =>
                (hw v (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).1).le
            have h2' := Finset.add_sum_erase (s.filter (fun v => ∀ j, u j ≤ v j)) w hu_in
            linarith [hw u hu]
          simp [h3, not_le.mpr hlt]
      by_cases hne : (Finset.univ.filter (fun i => u i = z i + 1)).Nonempty
      · have hle_all : ∀ i ∈ Finset.univ.filter (fun i => u i = z i + 1), W u ≤ r i := by
          intro i hi
          rw [Finset.mem_filter] at hi
          have := hcoord i
          rw [hi.2] at this
          by_contra hlt
          simp [hlt] at this
        have hlt_s : (s.filter (fun v => v ≠ u ∧ ∀ i, v i ≤ u i)).Nonempty := by
          refine ⟨z, Finset.mem_filter.mpr ⟨hu₀s, ?_, hu₀min u hu⟩⟩
          intro h; obtain ⟨i, hi⟩ := hne
          rw [Finset.mem_filter] at hi; rw [← h] at hi; omega
        -- Find max element u' < u in s
        let s_lt := s.filter (fun v => v ≠ u ∧ ∀ i, v i ≤ u i)
        have hex_max : ∃ u' ∈ s_lt, ∀ v ∈ s_lt, ∀ i, v i ≤ u' i :=
          chain_exists_max s_lt hlt_s (fun a ha b hb =>
            hs.2.1 a (Finset.filter_subset _ _ ha) b (Finset.filter_subset _ _ hb))
        obtain ⟨u', hu'lt, hu'max⟩ := hex_max
        have hu'_mem := Finset.mem_filter.mp hu'lt
        have hex_i : ∃ i, u' i = z i ∧ u i = z i + 1 := by
          by_contra hall
          push_neg at hall
          apply hu'_mem.2.1
          ext i
          have h1 := hu₀min u' hu'_mem.1 i
          have h2 := hu'_mem.2.2 i
          have h3 := hs.2.2 u hu z hu₀s i
          have h4 := hall i
          omega
        obtain ⟨i₀, hi₀1, hi₀2⟩ := hex_i
        have hW_eq_ri₀ : W u = r i₀ := by
          rw [hri_eq i₀]
          dsimp only [W]
          congr 1
          ext v
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hvs, huv⟩
            refine ⟨hvs, ?_⟩
            have := huv i₀; have := hs.2.2 v hvs z hu₀s i₀; omega
          · rintro ⟨hvs, hvi⟩
            refine ⟨hvs, ?_⟩
            rcases hs.2.1 u hu v hvs with huv | hvu
            · exact huv
            · by_cases hvu_eq : v = u
              · subst hvu_eq; intro; exact le_rfl
              · have hv_in : v ∈ s_lt := Finset.mem_filter.mpr ⟨hvs, hvu_eq, hvu⟩
                have := hu'max v hv_in i₀
                omega
        have hW_pos : 0 < W u := by
          have hu_in : u ∈ s.filter (fun v => ∀ j, u j ≤ v j) := Finset.mem_filter.mpr ⟨hu, fun _ => le_rfl⟩
          exact lt_of_lt_of_le (hw u hu)
            (Finset.single_le_sum (fun v hv => (hw v (Finset.mem_filter.mp hv).1).le) hu_in)
        have hW_in_T : W u ∈ T := by
          rw [hW_eq_ri₀]
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i₀), hW_eq_ri₀ ▸ hW_pos⟩)
        have hW_inf : W u = (Finset.univ.filter (fun i => u i = z i + 1)).inf' hne r := by
          apply le_antisymm
          · exact Finset.le_inf' _ _ hle_all
          · rw [hW_eq_ri₀]
            exact Finset.inf'_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀2⟩)
        exact ⟨hW_in_T, hcoord, by simp [hne, hW_inf]⟩
      · have huz : u = z := by
          ext i
          have h1 := hu₀min u hu i
          have h2 := hs.2.2 u hu z hu₀s i
          have h3 : u i ≠ z i + 1 := fun h => hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
          omega
        have hW1 : W u = 1 := by
          rw [huz]
          have hfilt : s.filter (fun v => ∀ i, z i ≤ v i) = s := by
            ext v; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hu₀min v
          dsimp only [W]; rw [hfilt, hsum]
        exact ⟨hW1 ▸ Finset.mem_insert_self _ _, hcoord, by simp [hne, hW1]⟩
    refine ⟨?_, fun u hu => (hW_mem u hu).2.2⟩
    ext u
    rw [Finset.mem_image]
    constructor
    · intro hu
      exact ⟨W u, (hW_mem u hu).1, (funext (hW_mem u hu).2.1).symm⟩
    · rintro ⟨t, htT, rfl⟩
      rcases Finset.mem_insert.mp htT with rfl | htT
      · have heq : (fun i => z i + if (1 : ℝ) ≤ r i then 1 else 0) = z := by
          ext i
          have hr1 : ¬ (1 : ℝ) ≤ r i := not_le.mpr (Int.fract_lt_one (x i / h))
          simp [hr1]
        rw [heq]; exact hu₀s
      · rw [Finset.mem_filter, Finset.mem_image] at htT
        obtain ⟨⟨i₀, _, rfl⟩, hpos⟩ := htT
        -- Find minimal u ∈ s with u i₀ = z i₀ + 1
        have hs_i₀_ne : (s.filter (fun v => v i₀ = z i₀ + 1)).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hri_eq i₀, hemp, Finset.sum_empty] at hpos
          linarith
        have hs_i₀_kuhn : IsKuhnChain (s.filter (fun v => v i₀ = z i₀ + 1)) :=
          isKuhnChain_subset hs (Finset.filter_subset _ _) hs_i₀_ne
        obtain ⟨ustar, hustarmem, hustarmin⟩ := kuhn_exists_min hs_i₀_kuhn
        have hustars : ustar ∈ s := (Finset.mem_filter.mp hustarmem).1
        have hWustar : W ustar = r i₀ := by
          rw [hri_eq i₀]
          dsimp only [W]
          congr 1; ext v; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hvs, huv⟩
            refine ⟨hvs, ?_⟩
            have := huv i₀; have := (Finset.mem_filter.mp hustarmem).2; have := hs.2.2 v hvs z hu₀s i₀; omega
          · rintro ⟨hvs, hvi⟩
            exact ⟨hvs, hustarmin v (Finset.mem_filter.mpr ⟨hvs, hvi⟩)⟩
        have heq : (fun i => z i + if r i₀ ≤ r i then 1 else 0) = ustar := by
          ext i; rw [← hWustar]; exact ((hW_mem ustar hustars).2.1 i).symm
        rw [heq]; exact hustars
  obtain ⟨hs₁_eq, hW₁⟩ := hchar s₁ w₁ hs₁ hw₁ hsum₁ hx₁
  obtain ⟨hs₂_eq, hW₂⟩ := hchar s₂ w₂ hs₂ hw₂ hsum₂ hx₂
  have hs_eq : s₁ = s₂ := hs₁_eq.trans hs₂_eq.symm
  refine ⟨hs_eq, ?_⟩
  subst hs_eq
  -- Show w₁ u = w₂ u by strong induction on (s₁.filter (fun v => ∀ i, u i ≤ v i)).card
  have hW_eq : ∀ u ∈ s₁,
      ∑ v ∈ s₁.filter (fun v => ∀ i, u i ≤ v i), w₁ v =
      ∑ v ∈ s₁.filter (fun v => ∀ i, u i ≤ v i), w₂ v :=
    fun u hu => (hW₁ u hu).trans (hW₂ u hu).symm
  have hind : ∀ k : ℕ, ∀ u ∈ s₁, (s₁.filter (fun v => ∀ i, u i ≤ v i)).card = k → w₁ u = w₂ u := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro u hu hcard
      have hu_in : u ∈ s₁.filter (fun v => ∀ i, u i ≤ v i) := Finset.mem_filter.mpr ⟨hu, fun _ => le_rfl⟩
      have h1 := Finset.add_sum_erase (s₁.filter (fun v => ∀ i, u i ≤ v i)) w₁ hu_in
      have h2 := Finset.add_sum_erase (s₁.filter (fun v => ∀ i, u i ≤ v i)) w₂ hu_in
      have hsum_eq : ∑ v ∈ (s₁.filter (fun v => ∀ i, u i ≤ v i)).erase u, w₁ v =
          ∑ v ∈ (s₁.filter (fun v => ∀ i, u i ≤ v i)).erase u, w₂ v := by
        apply Finset.sum_congr rfl
        intro v hv
        have hv_er := Finset.mem_erase.mp hv
        have hv_f := Finset.mem_filter.mp hv_er.2
        have hsub : s₁.filter (fun y => ∀ i, v i ≤ y i) ⊂ s₁.filter (fun y => ∀ i, u i ≤ y i) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
            fun i => (hv_f.2 i).trans ((Finset.mem_filter.mp hy).2 i)⟩, fun heq => ?_⟩
          have hu_in_v : u ∈ s₁.filter (fun y => ∀ i, v i ≤ y i) := heq ▸ hu_in
          exact hv_er.1 (funext fun i => le_antisymm ((Finset.mem_filter.mp hu_in_v).2 i) (hv_f.2 i))
        exact ih _ (hcard ▸ Finset.card_lt_card hsub) v hv_f.1 rfl
      linarith [hW_eq u hu]
  exact fun u hu => hind _ u hu rfl

lemma pos_support_rep {n : ℕ} (h : ℝ) {s : Finset (Fin (n + 1) → ℤ)} (hs : IsKuhnChain s)
    {w : (Fin (n + 1) → ℤ) → ℝ} (hw : ∀ u ∈ s, 0 ≤ w u) (hsum : ∑ u ∈ s, w u = 1) :
    IsKuhnChain (s.filter (fun u => 0 < w u)) ∧ ∑ u ∈ s.filter (fun u => 0 < w u), w u = 1 ∧
      ∑ u ∈ s.filter (fun u => 0 < w u), w u • lat h u = ∑ u ∈ s, w u • lat h u := by
  have hne : (s.filter (fun u => 0 < w u)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ u ∈ s, w u = 0 := Finset.sum_eq_zero fun u hu => by
      have : ¬ (0 < w u) := fun hpos => by
        have : u ∈ s.filter (fun u => 0 < w u) := Finset.mem_filter.mpr ⟨hu, hpos⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      linarith [hw u hu]
    linarith
  refine ⟨isKuhnChain_subset hs (Finset.filter_subset _ _) hne, ?_, ?_⟩
  · rw [← hsum]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro u hu hnu
    have : ¬ (0 < w u) := fun hpos => hnu (Finset.mem_filter.mpr ⟨hu, hpos⟩)
    linarith [hw u hu]
  · apply Finset.sum_subset (Finset.filter_subset _ _)
    intro u hu hnu
    have : ¬ (0 < w u) := fun hpos => hnu (Finset.mem_filter.mpr ⟨hu, hpos⟩)
    have : w u = 0 := by linarith [hw u hu]
    simp [this]

lemma set_chain_exists_max {α : Type*} (t : Finset (Set α)) (ht : t.Nonempty)
    (htot : ∀ a ∈ t, ∀ b ∈ t, a ⊆ b ∨ b ⊆ a) : ∃ m ∈ t, ∀ v ∈ t, v ⊆ m := by
  classical
  revert ht htot
  induction t using Finset.induction_on with
  | empty => intro h; exact (Finset.not_nonempty_empty h).elim
  | insert a t ha ih =>
    intro _ htot
    by_cases ht : t.Nonempty
    · obtain ⟨m, hmt, hmmax⟩ := ih ht (fun x hx y hy =>
        htot x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      rcases htot a (Finset.mem_insert_self a t) m (Finset.mem_insert_of_mem hmt) with ham | hma
      · refine ⟨m, Finset.mem_insert_of_mem hmt, fun v hv => ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvt
        · exact ham
        · exact hmmax v hvt
      · refine ⟨a, Finset.mem_insert_self a t, fun v hv => ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvt
        · exact Subset.rfl
        · exact (hmmax v hvt).trans hma
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      refine ⟨a, Finset.mem_insert_self a _, fun v hv => ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact Subset.rfl
      · exact absurd hv (Finset.notMem_empty _)

noncomputable def plInterp {n : ℕ} (h : ℝ) (hh : 0 < h)
    (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  let s := Classical.choose (kuhn_exists_rep hh x)
  let w := Classical.choose (Classical.choose_spec (kuhn_exists_rep hh x))
  ∑ u ∈ s, w u * g (lat h u)

lemma plInterp_convex_comb {n : ℕ} {h : ℝ} (hh : 0 < h)
    (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    {s : Finset (Fin (n + 1) → ℤ)} {w : (Fin (n + 1) → ℤ) → ℝ}
    (hs : IsKuhnChain s) (hw : ∀ u ∈ s, 0 ≤ w u) (hsum : ∑ u ∈ s, w u = 1) :
    plInterp h hh g (∑ u ∈ s, w u • lat h u) = ∑ u ∈ s, w u * g (lat h u) := by
  classical
  set x := ∑ u ∈ s, w u • lat h u
  let s' := s.filter (fun u => 0 < w u)
  have hs'_ne : s'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ u ∈ s, w u = 0 := Finset.sum_eq_zero fun u hu => by
      have : ¬ (0 < w u) := fun hpos => by
        have : u ∈ s' := Finset.mem_filter.mpr ⟨hu, hpos⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      linarith [hw u hu]
    linarith
  have hs'_kuhn : IsKuhnChain s' := isKuhnChain_subset hs (Finset.filter_subset _ _) hs'_ne
  have hsum' : ∑ u ∈ s', w u = 1 := by
    rw [← hsum]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro u hu hnu
    have : ¬ (0 < w u) := fun hpos => hnu (Finset.mem_filter.mpr ⟨hu, hpos⟩)
    linarith [hw u hu]
  have hx' : ∑ u ∈ s', w u • lat h u = x := by
    dsimp only [x]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro u hu hnu
    have : ¬ (0 < w u) := fun hpos => hnu (Finset.mem_filter.mpr ⟨hu, hpos⟩)
    have : w u = 0 := by linarith [hw u hu]
    simp [this]
  have hspec := Classical.choose_spec (Classical.choose_spec (kuhn_exists_rep hh x))
  obtain ⟨hs_eq, hw_eq⟩ := kuhn_unique_rep hh hspec.1 hs'_kuhn hspec.2.1
    (fun u hu => (Finset.mem_filter.mp hu).2) hspec.2.2.1 hsum' hspec.2.2.2 hx'
  dsimp only [plInterp]
  calc ∑ u ∈ Classical.choose (kuhn_exists_rep hh x),
        Classical.choose (Classical.choose_spec (kuhn_exists_rep hh x)) u * g (lat h u)
      = ∑ u ∈ Classical.choose (kuhn_exists_rep hh x), w u * g (lat h u) :=
        Finset.sum_congr rfl fun u hu => by rw [hw_eq u hu]
    _ = ∑ u ∈ s', w u * g (lat h u) := by rw [hs_eq]
    _ = ∑ u ∈ s, w u * g (lat h u) := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro u hu hnu
        have : ¬ (0 < w u) := fun hpos => hnu (Finset.mem_filter.mpr ⟨hu, hpos⟩)
        have : w u = 0 := by linarith [hw u hu]
        simp [this]

lemma plInterp_error_le {n : ℕ} {h : ℝ} (hh : 0 < h)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {L : NNReal} (hg : LipschitzWith L g)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    |plInterp h hh g x - g x| ≤ (L : ℝ) * Real.sqrt (n + 1) * h := by
  let s := Classical.choose (kuhn_exists_rep hh x)
  let w := Classical.choose (Classical.choose_spec (kuhn_exists_rep hh x))
  have hspec := Classical.choose_spec (Classical.choose_spec (kuhn_exists_rep hh x))
  have hs : IsKuhnChain s := hspec.1
  have hw : ∀ u ∈ s, 0 < w u := hspec.2.1
  have hsum : ∑ u ∈ s, w u = 1 := hspec.2.2.1
  have hx : ∑ u ∈ s, w u • lat h u = x := hspec.2.2.2
  have hdist_u : ∀ u ∈ s, dist (lat h u) x ≤ Real.sqrt (n + 1) * h := by
    intro u hu
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hcoord : ∀ i : Fin (n + 1), ‖(lat h u - x) i‖ ^ 2 ≤ h ^ 2 := by
      intro i
      have hxi : x i = ∑ v ∈ s, w v * (h * (v i : ℝ)) :=
        (congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y i) hx.symm).trans (lat_sum_apply h s w id i)
      have hdiff : (lat h u - x) i = ∑ v ∈ s, w v * (h * ((u i : ℝ) - (v i : ℝ))) := by
        rw [PiLp.sub_apply, lat_apply, hxi]
        calc h * (u i : ℝ) - ∑ v ∈ s, w v * (h * (v i : ℝ))
            = (∑ v ∈ s, w v) * (h * (u i : ℝ)) - ∑ v ∈ s, w v * (h * (v i : ℝ)) := by rw [hsum, one_mul]
          _ = ∑ v ∈ s, (w v * (h * (u i : ℝ)) - w v * (h * (v i : ℝ))) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          _ = ∑ v ∈ s, w v * (h * ((u i : ℝ) - (v i : ℝ))) := by
              apply Finset.sum_congr rfl; intro v _; ring
      have habs : |(lat h u - x) i| ≤ h := by
        rw [hdiff]
        calc |∑ v ∈ s, w v * (h * ((u i : ℝ) - (v i : ℝ)))|
            ≤ ∑ v ∈ s, |w v * (h * ((u i : ℝ) - (v i : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ v ∈ s, w v * h := by
              apply Finset.sum_le_sum; intro v hv
              rw [abs_mul, abs_mul, abs_of_pos (hw v hv), abs_of_pos hh]
              have h1 := hs.2.2 u hu v hv i
              have h2 := hs.2.2 v hv u hu i
              have habs_uv : |(u i : ℝ) - (v i : ℝ)| ≤ 1 := by
                rw [abs_le]; constructor <;> exact_mod_cast (by omega)
              exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hh.le (by assumption)) (hw v hv).le
          _ = h := by rw [← Finset.sum_mul, hsum, one_mul]
      rw [Real.norm_eq_abs, sq_abs]
      exact sq_le_sq' (neg_le_of_abs_le habs) (le_of_abs_le habs)
    calc Real.sqrt (∑ i : Fin (n + 1), ‖(lat h u - x) i‖ ^ 2)
        ≤ Real.sqrt (∑ _i : Fin (n + 1), h ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hcoord i)
      _ = Real.sqrt ((n + 1 : ℝ) * h ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = Real.sqrt (n + 1) * h := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hh.le]
  change |∑ u ∈ s, w u * g (lat h u) - g x| ≤ (L : ℝ) * Real.sqrt (n + 1) * h
  have hsub : ∑ u ∈ s, w u * g (lat h u) - g x = ∑ u ∈ s, w u * (g (lat h u) - g x) := by
    calc ∑ u ∈ s, w u * g (lat h u) - g x
        = ∑ u ∈ s, w u * g (lat h u) - (∑ u ∈ s, w u) * g x := by rw [hsum, one_mul]
      _ = ∑ u ∈ s, (w u * g (lat h u) - w u * g x) := by rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      _ = ∑ u ∈ s, w u * (g (lat h u) - g x) := by apply Finset.sum_congr rfl; intro u _; ring
  rw [hsub]
  calc |∑ u ∈ s, w u * (g (lat h u) - g x)|
      ≤ ∑ u ∈ s, |w u * (g (lat h u) - g x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ s, w u * ((L : ℝ) * Real.sqrt (n + 1) * h) := by
        apply Finset.sum_le_sum; intro u hu
        rw [abs_mul, abs_of_pos (hw u hu)]
        have hlip := hg.dist_le_mul (lat h u) x
        rw [Real.dist_eq] at hlip
        have h1 : |g (lat h u) - g x| ≤ (L : ℝ) * (Real.sqrt (n + 1) * h) :=
          hlip.trans (mul_le_mul_of_nonneg_left (hdist_u u hu) L.coe_nonneg)
        rw [mul_assoc (L : ℝ)]
        exact mul_le_mul_of_nonneg_left h1 (hw u hu).le
    _ = (L : ℝ) * Real.sqrt (n + 1) * h := by rw [← Finset.sum_mul, hsum, one_mul]

lemma kuhn_convexHull_inter {n : ℕ} {h : ℝ} (hh : 0 < h)
    {s₁ s₂ : Finset (Fin (n + 1) → ℤ)} (hs₁ : IsKuhnChain s₁) (hs₂ : IsKuhnChain s₂) :
    convexHull ℝ ((s₁.image (lat h) : Finset (EuclideanSpace ℝ (Fin (n + 1)))) : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
      convexHull ℝ ((s₂.image (lat h) : Finset (EuclideanSpace ℝ (Fin (n + 1)))) : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
    convexHull ℝ (((s₁ ∩ s₂).image (lat h) : Finset (EuclideanSpace ℝ (Fin (n + 1)))) : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  classical
  rintro x ⟨hx₁, hx₂⟩
  rw [Finset.mem_convexHull'] at hx₁ hx₂ ⊢
  obtain ⟨w₁, hw₁, hsum₁, heq₁⟩ := hx₁
  obtain ⟨w₂, hw₂, hsum₂, heq₂⟩ := hx₂
  let u₁ := fun u => w₁ (lat h u)
  let u₂ := fun u => w₂ (lat h u)
  have hsum1' : ∑ u ∈ s₁, u₁ u = 1 := by
    rw [← hsum₁, Finset.sum_image (fun a _ b _ hab => lat_injective hh hab)]
  have hsum2' : ∑ u ∈ s₂, u₂ u = 1 := by
    rw [← hsum₂, Finset.sum_image (fun a _ b _ hab => lat_injective hh hab)]
  have heq1' : ∑ u ∈ s₁, u₁ u • lat h u = x := by
    rw [← heq₁, Finset.sum_image (fun a _ b _ hab => lat_injective hh hab)]
  have heq2' : ∑ u ∈ s₂, u₂ u • lat h u = x := by
    rw [← heq₂, Finset.sum_image (fun a _ b _ hab => lat_injective hh hab)]
  let s₁' := s₁.filter (fun u => 0 < u₁ u)
  let s₂' := s₂.filter (fun u => 0 < u₂ u)
  have hs₁'_ne : s₁'.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ∑ u ∈ s₁, u₁ u = 0 := Finset.sum_eq_zero fun u hu => by
      have : ¬ (0 < u₁ u) := fun hp => by
        have hmem : u ∈ s₁' := Finset.mem_filter.mpr ⟨hu, hp⟩; rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      linarith [hw₁ (lat h u) (Finset.mem_image_of_mem _ hu)]
    linarith
  have hs₂'_ne : s₂'.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ∑ u ∈ s₂, u₂ u = 0 := Finset.sum_eq_zero fun u hu => by
      have : ¬ (0 < u₂ u) := fun hp => by
        have hmem : u ∈ s₂' := Finset.mem_filter.mpr ⟨hu, hp⟩; rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      linarith [hw₂ (lat h u) (Finset.mem_image_of_mem _ hu)]
    linarith
  have hsum1'' : ∑ u ∈ s₁', u₁ u = 1 := by
    rw [← hsum1']; apply Finset.sum_subset (Finset.filter_subset _ _)
    intro u hu hnu; have : ¬ (0 < u₁ u) := fun hp => hnu (Finset.mem_filter.mpr ⟨hu, hp⟩)
    linarith [hw₁ (lat h u) (Finset.mem_image_of_mem _ hu)]
  have hsum2'' : ∑ u ∈ s₂', u₂ u = 1 := by
    rw [← hsum2']; apply Finset.sum_subset (Finset.filter_subset _ _)
    intro u hu hnu; have : ¬ (0 < u₂ u) := fun hp => hnu (Finset.mem_filter.mpr ⟨hu, hp⟩)
    linarith [hw₂ (lat h u) (Finset.mem_image_of_mem _ hu)]
  have heq1'' : ∑ u ∈ s₁', u₁ u • lat h u = x := by
    rw [← heq1']; apply Finset.sum_subset (Finset.filter_subset _ _)
    intro u hu hnu; have : ¬ (0 < u₁ u) := fun hp => hnu (Finset.mem_filter.mpr ⟨hu, hp⟩)
    have : u₁ u = 0 := by linarith [hw₁ (lat h u) (Finset.mem_image_of_mem _ hu)]
    simp [this]
  have heq2'' : ∑ u ∈ s₂', u₂ u • lat h u = x := by
    rw [← heq2']; apply Finset.sum_subset (Finset.filter_subset _ _)
    intro u hu hnu; have : ¬ (0 < u₂ u) := fun hp => hnu (Finset.mem_filter.mpr ⟨hu, hp⟩)
    have : u₂ u = 0 := by linarith [hw₂ (lat h u) (Finset.mem_image_of_mem _ hu)]
    simp [this]
  obtain ⟨hs_eq, _⟩ := kuhn_unique_rep hh
    (isKuhnChain_subset hs₁ (Finset.filter_subset _ _) hs₁'_ne)
    (isKuhnChain_subset hs₂ (Finset.filter_subset _ _) hs₂'_ne)
    (fun u hu => (Finset.mem_filter.mp hu).2) (fun u hu => (Finset.mem_filter.mp hu).2)
    hsum1'' hsum2'' heq1'' heq2''
  have hs₁'_sub : s₁' ⊆ s₁ ∩ s₂ := by
    intro u hu
    have hu2 : u ∈ s₂.filter (fun u => 0 < u₂ u) := by rw [← hs_eq]; exact hu
    exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu2).1⟩
  refine ⟨w₁, fun y hy => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
      exact hw₁ (lat h u) (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hu).1), ?_, ?_⟩
  · rw [← hsum1'', show ∑ u ∈ s₁', u₁ u = ∑ y ∈ s₁'.image (lat h), w₁ y from
      (Finset.sum_image (f := fun y => w₁ y) (fun a _ b _ hab => lat_injective hh hab)).symm]
    symm
    apply Finset.sum_subset (Finset.image_subset_image hs₁'_sub)
    intro y hy hny
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    have : ¬ (0 < u₁ u) := fun hp => hny (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hu).1, hp⟩))
    linarith [hw₁ (lat h u) (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hu).1)]
  · rw [← heq1'', show ∑ u ∈ s₁', u₁ u • lat h u = ∑ y ∈ s₁'.image (lat h), w₁ y • y from
      (Finset.sum_image (f := fun y => w₁ y • y) (fun a _ b _ hab => lat_injective hh hab)).symm]
    symm
    apply Finset.sum_subset (Finset.image_subset_image hs₁'_sub)
    intro y hy hny
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    have : ¬ (0 < u₁ u) := fun hp => hny (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hu).1, hp⟩))
    have : w₁ (lat h u) = 0 := by linarith [hw₁ (lat h u) (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hu).1)]
    simp [this]

lemma kuhn_affineIndependent {n : ℕ} {h : ℝ} (hh : 0 < h)
    {s : Finset (Fin (n + 1) → ℤ)} (hs : IsKuhnChain s) :
    AffineIndependent ℝ (fun u : s => lat h u.1) := by
  classical
  rw [affineIndependent_iff]
  intro t w hsum hcomb
  by_contra hne
  push_neg at hne
  let tpos := t.filter (fun u => 0 < w u)
  let tneg := t.filter (fun u => w u < 0)
  have hS_eq : ∑ u ∈ tpos, w u = ∑ u ∈ tneg, (-w u) := by
    have hsplit : ∑ u ∈ t, w u = (∑ u ∈ tpos, w u) + (∑ u ∈ tneg, w u) := by
      have hdisj : Disjoint tpos tneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
      rw [← Finset.sum_union hdisj]
      symm; apply Finset.sum_subset
      · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      · intro u hu hnu
        simp only [Finset.mem_union, Finset.mem_filter, tpos, tneg, hu, true_and, not_or, not_lt] at hnu
        linarith
    rw [Finset.sum_neg_distrib]; linarith
  have hS_pos : 0 < ∑ u ∈ tpos, w u := by
    obtain ⟨u, hu, hwu⟩ := hne
    rcases lt_or_gt_of_ne hwu with hlt | hgt
    · rw [hS_eq]
      exact lt_of_lt_of_le (neg_pos.mpr hlt)
        (Finset.single_le_sum (f := fun v => -w v) (s := tneg)
          (fun v hv => neg_nonneg.mpr (Finset.mem_filter.mp hv).2.le)
          (Finset.mem_filter.mpr ⟨hu, hlt⟩))
    · exact lt_of_lt_of_le hgt
        (Finset.single_le_sum (f := w) (s := tpos) (fun v hv => (Finset.mem_filter.mp hv).2.le)
          (Finset.mem_filter.mpr ⟨hu, hgt⟩))
  set S := ∑ u ∈ tpos, w u
  let s₁ := tpos.image Subtype.val
  let s₂ := tneg.image Subtype.val
  have hs₁_ne : s₁.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.image_eq_empty] at hemp
    have hS0 : ∑ u ∈ tpos, w u = 0 := by rw [hemp, Finset.sum_empty]
    have hS0' : S = 0 := hS0
    linarith
  have hs₂_ne : s₂.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.image_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hS_eq; linarith
  have hs₁_sub : s₁ ⊆ s := by
    intro u hu; obtain ⟨⟨u, hus⟩, _, rfl⟩ := Finset.mem_image.mp hu; exact hus
  have hs₂_sub : s₂ ⊆ s := by
    intro u hu; obtain ⟨⟨u, hus⟩, _, rfl⟩ := Finset.mem_image.mp hu; exact hus
  let w₁ : (Fin (n + 1) → ℤ) → ℝ := fun u => if hu : u ∈ s then w ⟨u, hu⟩ / S else 0
  let w₂ : (Fin (n + 1) → ℤ) → ℝ := fun u => if hu : u ∈ s then (-w ⟨u, hu⟩) / S else 0
  have hw₁_val : ∀ a : s, w₁ a.1 = w a / S := fun a => by
    show (if hu : a.1 ∈ s then w ⟨a.1, hu⟩ / S else 0) = _
    rw [dif_pos a.2]
  have hw₂_val : ∀ a : s, w₂ a.1 = -w a / S := fun a => by
    show (if hu : a.1 ∈ s then (-w ⟨a.1, hu⟩) / S else 0) = _
    rw [dif_pos a.2]
  have hsum1 : ∑ u ∈ s₁, w₁ u = 1 := by
    rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
    simp_rw [hw₁_val]
    rw [← Finset.sum_div]
    exact div_self hS_pos.ne'
  have hsum2 : ∑ u ∈ s₂, w₂ u = 1 := by
    rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
    simp_rw [hw₂_val]
    rw [← Finset.sum_div, ← hS_eq]
    exact div_self hS_pos.ne'
  have hcomb_eq : ∑ u ∈ s₁, w₁ u • lat h u = ∑ u ∈ s₂, w₂ u • lat h u := by
    rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab),
      Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
    simp_rw [hw₁_val, hw₂_val]
    have hzero : ∑ u ∈ t, w u • lat h u.1 = 0 := hcomb
    have hsplit : ∑ u ∈ t, w u • lat h u.1 = (∑ u ∈ tpos, w u • lat h u.1) + (∑ u ∈ tneg, w u • lat h u.1) := by
      have hdisj : Disjoint tpos tneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
      rw [← Finset.sum_union hdisj]
      symm; apply Finset.sum_subset
      · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      · intro u hu hnu
        simp only [Finset.mem_union, Finset.mem_filter, tpos, tneg, hu, true_and, not_or, not_lt] at hnu
        have : w u = 0 := by linarith
        simp [this]
    have hneg : ∑ u ∈ tpos, w u • lat h u.1 = ∑ u ∈ tneg, (-w u) • lat h u.1 := by
      simp_rw [neg_smul, Finset.sum_neg_distrib]
      exact eq_neg_of_add_eq_zero_left (hsplit.symm.trans hzero)
    have hdiv_eq : S⁻¹ • ∑ u ∈ tpos, w u • lat h u.1 = S⁻¹ • ∑ u ∈ tneg, (-w u) • lat h u.1 :=
      congrArg (S⁻¹ • ·) hneg
    simp only [Finset.smul_sum, smul_smul, div_eq_inv_mul] at hdiv_eq ⊢
    exact hdiv_eq
  obtain ⟨hs_eq, _⟩ := kuhn_unique_rep hh
    (isKuhnChain_subset hs hs₁_sub hs₁_ne) (isKuhnChain_subset hs hs₂_sub hs₂_ne)
    (fun u hu => by
      obtain ⟨⟨u, hus⟩, hup, rfl⟩ := Finset.mem_image.mp hu
      simp only [w₁, hus, ↓reduceDIte]
      exact div_pos (Finset.mem_filter.mp hup).2 hS_pos)
    (fun u hu => by
      obtain ⟨⟨u, hus⟩, hun, rfl⟩ := Finset.mem_image.mp hu
      simp only [w₂, hus, ↓reduceDIte]
      exact div_pos (neg_pos.mpr (Finset.mem_filter.mp hun).2) hS_pos)
    hsum1 hsum2 hcomb_eq rfl
  obtain ⟨u, hu1⟩ := hs₁_ne
  have hu2 : u ∈ s₂ := hs_eq ▸ hu1
  obtain ⟨⟨u, hus⟩, hup, rfl⟩ := Finset.mem_image.mp hu1
  obtain ⟨⟨u', hu's⟩, hun, heq⟩ := Finset.mem_image.mp hu2
  subst heq
  linarith [(Finset.mem_filter.mp hup).2, (Finset.mem_filter.mp hun).2]

lemma plInterp_continuous {n : ℕ} {h : ℝ} (hh : 0 < h)
    (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    Continuous (plInterp h hh g) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  -- Cover closedBall x h by finitely many Kuhn simplices in a bounded integer box
  let K : ℤ := ⌈(‖x‖ + 2 * h) / h⌉ + 2
  let Z : Finset (Fin (n + 1) → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-K) K
  let T : Finset (Finset (Fin (n + 1) → ℤ)) := Z.powerset.filter IsKuhnChain
  have hcover : closedBall x h ⊆ ⋃ s ∈ T, convexHull ℝ ((s.image (lat h) : Finset _) : Set _) := by
    intro y hy
    obtain ⟨s, w, hs, hw, hsum, heq⟩ := kuhn_exists_rep hh y
    have hsZ : s ⊆ Z := by
      intro u hu
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hyx : dist y x ≤ h := hy
      have hynorm : ‖y‖ ≤ ‖x‖ + h := by
        calc ‖y‖ ≤ ‖y - x‖ + ‖x‖ := norm_le_norm_sub_add y x
          _ ≤ h + ‖x‖ := by rw [← dist_eq_norm]; linarith
          _ = ‖x‖ + h := add_comm _ _
      have hyi : |y i| ≤ ‖x‖ + h := (PiLp.norm_apply_le y i).trans hynorm
      have hdist_u : |h * (u i : ℝ) - y i| ≤ h := by
        have hyi_eq : y i = ∑ v ∈ s, w v * (h * (v i : ℝ)) := by
          have := congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => (z : Fin (n + 1) → ℝ)) heq.symm) i
          simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, lat_apply] using this
        rw [hyi_eq]
        have hsub : h * (u i : ℝ) - ∑ v ∈ s, w v * (h * (v i : ℝ)) =
            ∑ v ∈ s, w v * (h * ((u i : ℝ) - (v i : ℝ))) := by
          calc h * (u i : ℝ) - ∑ v ∈ s, w v * (h * (v i : ℝ))
              = (∑ v ∈ s, w v) * (h * (u i : ℝ)) - ∑ v ∈ s, w v * (h * (v i : ℝ)) := by rw [hsum, one_mul]
            _ = ∑ v ∈ s, (w v * (h * (u i : ℝ)) - w v * (h * (v i : ℝ))) := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            _ = ∑ v ∈ s, w v * (h * ((u i : ℝ) - (v i : ℝ))) := by
                apply Finset.sum_congr rfl; intro v _; ring
        rw [hsub]
        calc |∑ v ∈ s, w v * (h * ((u i : ℝ) - (v i : ℝ)))|
            ≤ ∑ v ∈ s, |w v * (h * ((u i : ℝ) - (v i : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ v ∈ s, w v * h := by
              apply Finset.sum_le_sum; intro v hv
              rw [abs_mul, abs_mul, abs_of_pos (hw v hv), abs_of_pos hh]
              have h1 := hs.2.2 u hu v hv i
              have h2 := hs.2.2 v hv u hu i
              have : |(u i : ℝ) - (v i : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega)
              exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hh.le (by assumption)) (hw v hv).le
          _ = h := by rw [← Finset.sum_mul, hsum, one_mul]
      have hui : |(u i : ℝ)| ≤ (‖x‖ + 2 * h) / h := by
        rw [le_div_iff₀ hh]
        have := abs_sub_abs_le_abs_sub (h * (u i : ℝ)) (y i)
        rw [abs_mul, abs_of_pos hh] at this
        linarith
      have hK : (‖x‖ + 2 * h) / h ≤ (K : ℝ) := by
        dsimp only [K]; push_cast; linarith [Int.le_ceil ((‖x‖ + 2 * h) / h)]
      have habsK : |(u i : ℝ)| ≤ (K : ℝ) := hui.trans hK
      rw [abs_le] at habsK
      exact ⟨by exact_mod_cast habsK.1, by exact_mod_cast habsK.2⟩
    refine mem_iUnion₂.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsZ, hs⟩, ?_⟩
    rw [← heq]
    exact lat_weights_mem_convexHull h s w (fun u hu => (hw u hu).le) hsum
  have hcont_on : ∀ s ∈ T, ContinuousOn (plInterp h hh g) (convexHull ℝ ((s.image (lat h) : Finset _) : Set _)) := by
    intro s hsT
    have hs : IsKuhnChain s := (Finset.mem_filter.mp hsT).2
    -- Use compactness of standard simplex to show continuity on convexHull
    let Δ : Set (s → ℝ) := {w | (∀ u, 0 ≤ w u) ∧ ∑ u : s, w u = 1}
    have hΔ_cpt : IsCompact Δ := by
      have hclosed : IsClosed Δ := by
        have h1 : IsClosed {w : s → ℝ | ∀ u, 0 ≤ w u} := by
          simp only [setOf_forall]
          exact isClosed_iInter fun u => isClosed_le continuous_const (continuous_apply u)
        have h2 : IsClosed {w : s → ℝ | ∑ u : s, w u = 1} :=
          isClosed_eq (continuous_finset_sum _ fun u _ => continuous_apply u) continuous_const
        exact h1.inter h2
      apply isCompact_of_isClosed_isBounded hclosed
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun w hw => ?_⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro u
      rw [Real.norm_of_nonneg (hw.1 u)]
      exact (Finset.single_le_sum (fun v _ => hw.1 v) (Finset.mem_univ u)).trans hw.2.le
    let Φ : Δ → EuclideanSpace ℝ (Fin (n + 1)) := fun w => ∑ u : s, w.1 u • lat h u.1
    have hΦ_cont : Continuous Φ :=
      continuous_finset_sum _ fun u _ => ((continuous_apply u).comp continuous_subtype_val).smul continuous_const
    have hΦ_inj : Function.Injective Φ := by
      intro w₁ w₂ heq
      ext u
      have hsum0 : ∑ v : s, (w₁.1 v - w₂.1 v) = 0 := by
        rw [Finset.sum_sub_distrib, w₁.2.2, w₂.2.2, sub_self]
      have hcomb0 : ∑ v : s, (w₁.1 v - w₂.1 v) • lat h v.1 = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr heq
      have h0 := (affineIndependent_iff.mp (kuhn_affineIndependent hh hs)) Finset.univ
        (fun v => w₁.1 v - w₂.1 v) hsum0 hcomb0 u (Finset.mem_univ u)
      exact sub_eq_zero.mp h0
    have hΦ_range : range Φ = convexHull ℝ ((s.image (lat h) : Finset _) : Set _) := by
      ext y
      constructor
      · rintro ⟨⟨w, hw0, hw1⟩, rfl⟩
        let wE : (Fin (n + 1) → ℤ) → ℝ := fun u => if hu : u ∈ s then w ⟨u, hu⟩ else 0
        have hwE : ∀ u : s, wE u.1 = w u := fun u => by
          show (if hu : u.1 ∈ s then w ⟨u.1, hu⟩ else 0) = _
          rw [dif_pos u.2]
        have h1 : ∑ u ∈ s, wE u = 1 := by
          rw [← Finset.sum_coe_sort s wE]; simp_rw [hwE]; exact hw1
        have h2 : ∑ u ∈ s, wE u • lat h u = ∑ u : s, w u • lat h u.1 := by
          rw [← Finset.sum_coe_sort s (fun u => wE u • lat h u)]; simp_rw [hwE]
        show ∑ u : s, w u • lat h u.1 ∈ _
        rw [← h2]
        exact lat_weights_mem_convexHull h s wE (fun u hu => by rw [hwE ⟨u, hu⟩]; exact hw0 _) h1
      · intro hy
        obtain ⟨w, hw0, hw1, heq⟩ := lat_weights_of_mem_convexHull hh hy
        refine ⟨⟨fun u => w u.1, fun u => hw0 _ u.2, ?_⟩, ?_⟩
        · show ∑ u : s, w u.1 = 1
          rw [← hw1]; exact Finset.sum_coe_sort s w
        · show ∑ u : s, w u.1 • lat h u.1 = y
          rw [← heq]; exact Finset.sum_coe_sort s (fun u => w u • lat h u)
    haveI : CompactSpace Δ := isCompact_iff_compactSpace.mp hΔ_cpt
    let eΦ_equiv : Δ ≃ range Φ := Equiv.ofInjective Φ hΦ_inj
    have heΦ_cont : Continuous eΦ_equiv := hΦ_cont.subtype_mk _
    let eΦ : Δ ≃ₜ range Φ := heΦ_cont.homeoOfEquivCompactToT2
    have hcomp_cont : Continuous (fun y : range Φ => ∑ u : s, (eΦ.symm y).1 u * g (lat h u.1)) :=
      continuous_finset_sum _ fun u _ =>
        (((continuous_apply u).comp continuous_subtype_val).comp eΦ.symm.continuous).mul continuous_const
    rw [← hΦ_range, continuousOn_iff_continuous_restrict]
    refine hcomp_cont.congr fun y => ?_
    set w := eΦ.symm y
    have hy_eq : y.1 = ∑ u : s, w.1 u • lat h u.1 := by
      have := eΦ.apply_symm_apply y
      exact (congrArg Subtype.val this).symm
    change ∑ u : s, w.1 u * g (lat h u.1) = plInterp h hh g y.1
    rw [hy_eq]
    let wExt : (Fin (n + 1) → ℤ) → ℝ := fun u => if hu : u ∈ s then w.1 ⟨u, hu⟩ else 0
    have hwExt : ∀ u : s, wExt u.1 = w.1 u := fun u => by
      show (if hu : u.1 ∈ s then w.1 ⟨u.1, hu⟩ else 0) = _
      rw [dif_pos u.2]
    have hsum_ext : ∑ u ∈ s, wExt u = 1 := by
      rw [← Finset.sum_coe_sort s wExt]; simp_rw [hwExt]; exact w.2.2
    have hcomb_ext : ∑ u ∈ s, wExt u • lat h u = ∑ u : s, w.1 u • lat h u.1 := by
      rw [← Finset.sum_coe_sort s (fun u => wExt u • lat h u)]; simp_rw [hwExt]
    rw [← hcomb_ext, plInterp_convex_comb hh g hs (fun u hu => by rw [hwExt ⟨u, hu⟩]; exact w.2.1 _) hsum_ext]
    rw [← Finset.sum_coe_sort s (fun u => wExt u * g (lat h u))]; simp_rw [hwExt]
  have hcont_union : ContinuousOn (plInterp h hh g) (⋃ s ∈ T, convexHull ℝ ((s.image (lat h) : Finset _) : Set _)) := by
    have hind : ∀ F : Finset (Finset (Fin (n + 1) → ℤ)), F ⊆ T →
        ContinuousOn (plInterp h hh g) (⋃ s ∈ F, convexHull ℝ ((s.image (lat h) : Finset _) : Set _)) := by
      intro F
      induction F using Finset.induction_on with
      | empty => intro _; simp
      | insert a F' ha ih =>
        intro hsub
        have heq : (⋃ s ∈ insert a F', convexHull ℝ ((s.image (lat h) : Finset _) : Set (EuclideanSpace ℝ (Fin (n + 1))))) =
            convexHull ℝ ((a.image (lat h) : Finset _) : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∪
            ⋃ s ∈ F', convexHull ℝ ((s.image (lat h) : Finset _) : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
          simp [Set.biUnion_insert]
        rw [heq]
        exact (hcont_on a (hsub (Finset.mem_insert_self a F'))).union_of_isClosed
          (ih (Finset.Subset.trans (Finset.subset_insert a F') hsub))
          ((Finset.finite_toSet _).isClosed_convexHull ℝ)
          (isClosed_biUnion_finset fun _ _ => ((Finset.finite_toSet _).isClosed_convexHull ℝ))
    exact hind T Subset.rfl
  exact (hcont_union.mono hcover).continuousAt (closedBall_mem_nhds x hh)

lemma plInterp_directional_slope {n : ℕ} {h : ℝ} (hh : 0 < h)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : ContDiff ℝ 1 g)
    {s : Finset (Fin (n + 1) → ℤ)} (hs : IsKuhnChain s)
    {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ convexHull ℝ ((s.image (lat h) : Finset _) : Set _))
    (hy : y ∈ convexHull ℝ ((s.image (lat h) : Finset _) : Set _))
    {Mω : ℝ} (hω : ∀ ξ ∈ closedBall x (2 * Real.sqrt (n + 1) * h),
      ‖fderiv ℝ g ξ - fderiv ℝ g x‖ ≤ Mω) :
    |(plInterp h hh g y - plInterp h hh g x) - fderiv ℝ g x (y - x)| ≤
      (n + 1 : ℝ) * ‖y - x‖ * Mω := by
  classical
  -- Extend s to a full Kuhn chain of size n + 2: u₀ < u₁ < ... < u_{n+1}
  obtain ⟨u₀, hu₀s, hu₀min⟩ := kuhn_exists_min hs
  -- Build a maximal chain containing s starting at u₀ and ending at u₀ + 1
  -- Actually, we can build it by induction on the number of missing elements in the lattice {u₀, u₀ + 1}^{n+1}!
  -- Even simpler: let z := u₀. Every u ∈ s has u i ∈ {z i, z i + 1}, so u corresponds to S(u) := {i | u i = z i + 1}.
  -- The sets {S(u) | u ∈ s} form a chain of subsets of Fin (n + 1).
  -- Any chain of subsets of Fin (n + 1) extends to a maximal chain ∅ = A_0 ⊂ A_1 ⊂ ... ⊂ A_{n+1} = univ!
  have hex_full : ∃ (π : Equiv.Perm (Fin (n + 1))),
      ∀ u ∈ s, ∃ k : Fin (n + 2), u = fun i => u₀ i + if (π.symm i).1 < k.1 then 1 else 0 := by
    -- Sort s in increasing order by card {i | u i = u₀ i + 1}
    let S : (Fin (n + 1) → ℤ) → Finset (Fin (n + 1)) := fun u => Finset.univ.filter (fun i => u i = u₀ i + 1)
    have hS_chain : ∀ u ∈ s, ∀ v ∈ s, S u ⊆ S v ∨ S v ⊆ S u := by
      intro u hu v hv
      rcases hs.2.1 u hu v hv with hle | hle
      · left; intro i hi; rw [Finset.mem_filter] at hi ⊢
        have := hle i; have := hs.2.2 v hv u₀ hu₀s i; exact ⟨Finset.mem_univ i, by omega⟩
      · right; intro i hi; rw [Finset.mem_filter] at hi ⊢
        have := hle i; have := hs.2.2 u hu u₀ hu₀s i; exact ⟨Finset.mem_univ i, by omega⟩
    have hS_rec : ∀ u ∈ s, ∀ i, u i = u₀ i + if i ∈ S u then 1 else 0 := by
      intro u hu i
      have h1 := hu₀min u hu i
      have h2 := hs.2.2 u hu u₀ hu₀s i
      by_cases hi : i ∈ S u
      · rw [if_pos hi]; exact (Finset.mem_filter.mp hi).2
      · rw [if_neg hi]; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
    -- Sort elements of Fin (n + 1) by how many u ∈ s contain i in S u (decreasing!)
    let score : Fin (n + 1) → ℕ := fun i => (s.filter (fun u => i ∈ S u)).card
    -- Sort Fin (n + 1) by score descending: i precedes j if score i > score j (or equal and i ≤ j)
    let le_ord : Fin (n + 1) → Fin (n + 1) → Prop := fun i j => score j < score i ∨ (score i = score j ∧ i ≤ j)
    haveI : DecidableRel le_ord := fun i j => inferInstanceAs (Decidable (_ ∨ _))
    have h_trans : IsTrans (Fin (n + 1)) le_ord := ⟨fun a b c h1 h2 => by
      rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
      · left; omega
      · left; omega
      · left; omega
      · right; exact ⟨e1.trans e2, l1.trans l2⟩⟩
    have h_antisymm : IsAntisymm (Fin (n + 1)) le_ord := ⟨fun a b h1 h2 => by
      rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
      · omega
      · omega
      · omega
      · exact le_antisymm l1 l2⟩
    have h_total : IsTotal (Fin (n + 1)) le_ord := ⟨fun a b => by
      rcases lt_trichotomy (score a) (score b) with h | h | h
      · right; left; exact h
      · rcases le_total a b with hab | hba
        · left; right; exact ⟨h, hab⟩
        · right; right; exact ⟨h.symm, hba⟩
      · left; left; exact h⟩
    let L := (Finset.univ : Finset (Fin (n + 1))).sort le_ord
    have hL_len : L.length = n + 1 := by simp [L, Finset.length_sort]
    have hL_nodup : L.Nodup := Finset.sort_nodup _ le_ord
    have hL_mem : ∀ i, i ∈ L := fun i => (Finset.mem_sort le_ord).mpr (Finset.mem_univ i)
    let f_perm : Fin (n + 1) → Fin (n + 1) := fun k => L[k.1]'(by omega)
    have hf_inj : Function.Injective f_perm := by
      intro k₁ k₂ heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp heq)
    let π : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective f_perm (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨π, fun u hu => ?_⟩
    refine ⟨⟨(S u).card, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))⟩, ?_⟩
    ext i
    rw [hS_rec u hu i]
    congr 1
    -- Show i ∈ S u ↔ (π.symm i).1 < (S u).card
    have hmono : ∀ a b : Fin (n + 1), a ∈ S u → b ∉ S u → score b < score a := by
      intro a b ha hb
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun v hv => ?_, fun heq => ?_⟩
      · rw [Finset.mem_filter] at hv ⊢
        refine ⟨hv.1, ?_⟩
        rcases hS_chain u hu v hv.1 with huv | hvu
        · exact huv ha
        · exact absurd (hvu hv.2) hb
      · have hu_in : u ∈ s.filter (fun v => a ∈ S v) := Finset.mem_filter.mpr ⟨hu, ha⟩
        rw [← heq] at hu_in
        exact hb (Finset.mem_filter.mp hu_in).2
    have hlt_imp : ∀ k₁ k₂ : Fin (n + 1), k₁.1 < k₂.1 → le_ord (π k₁) (π k₂) := by
      intro k₁ k₂ hlt
      exact List.pairwise_iff_getElem.mp (Finset.pairwise_sort _ le_ord) k₁.1 k₂.1 (lt_of_lt_of_eq k₁.2 hL_len.symm) (lt_of_lt_of_eq k₂.2 hL_len.symm) hlt
    have hiff : i ∈ S u ↔ (π.symm i).1 < (S u).card := by
      constructor
      · intro hi
        by_contra hge
        push_neg at hge
        -- Every k < (π.symm i).1 has π k ∈ S u (since if π k ∉ S u then score (π k) < score i, contradicting le_ord (π k) i)
        have hall : ∀ k : Fin (n + 1), k.1 ≤ (π.symm i).1 → π k ∈ S u := by
          intro k hk
          rcases eq_or_lt_of_le hk with heq | hlt
          · have : k = π.symm i := Fin.ext heq; rw [this, Equiv.apply_symm_apply]; exact hi
          · by_contra hnot
            have h1 := hmono i (π k) hi hnot
            have h2 := hlt_imp k (π.symm i) hlt
            rw [Equiv.apply_symm_apply] at h2
            rcases h2 with h2 | ⟨e2, _⟩ <;> omega
        have hsub : (Finset.univ.filter (fun k : Fin (n + 1) => k.1 ≤ (π.symm i).1)).image π ⊆ S u := by
          intro j hj; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
          exact hall k (Finset.mem_filter.mp hk).2
        have hcard1 : ((Finset.univ.filter (fun k : Fin (n + 1) => k.1 ≤ (π.symm i).1)).image π).card = (π.symm i).1 + 1 := by
          rw [Finset.card_image_of_injective _ π.injective]
          have : (Finset.univ.filter (fun k : Fin (n + 1) => k.1 ≤ (π.symm i).1)).card = (Finset.range ((π.symm i).1 + 1)).card := by
            apply Finset.card_bij (fun k _ => k.1)
            · intro k hk; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hk).2; omega
            · intro a _ b _ hab; exact Fin.ext hab
            · intro m hm; rw [Finset.mem_range] at hm
              exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
          rw [this, Finset.card_range]
        have hcard2 := Finset.card_le_card hsub
        omega
      · intro hlt
        by_contra hni
        -- Every k ≥ (π.symm i).1 has π k ∉ S u
        have hall : ∀ k : Fin (n + 1), (π.symm i).1 ≤ k.1 → π k ∉ S u := by
          intro k hk hmem
          rcases eq_or_lt_of_le hk with heq | hlt'
          · have : k = π.symm i := Fin.ext heq.symm; rw [this, Equiv.apply_symm_apply] at hmem; exact hni hmem
          · have h1 := hmono (π k) i hmem hni
            have h2 := hlt_imp (π.symm i) k hlt'
            rw [Equiv.apply_symm_apply] at h2
            rcases h2 with h2 | ⟨e2, _⟩ <;> omega
        have hsub : S u ⊆ (Finset.univ.filter (fun k : Fin (n + 1) => k.1 < (π.symm i).1)).image π := by
          intro j hj
          refine Finset.mem_image.mpr ⟨π.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Equiv.apply_symm_apply _ _⟩
          by_contra hge; push_neg at hge
          exact hall (π.symm j) hge (by rwa [Equiv.apply_symm_apply])
        have hcard1 : ((Finset.univ.filter (fun k : Fin (n + 1) => k.1 < (π.symm i).1)).image π).card = (π.symm i).1 := by
          rw [Finset.card_image_of_injective _ π.injective]
          have : (Finset.univ.filter (fun k : Fin (n + 1) => k.1 < (π.symm i).1)).card = (Finset.range (π.symm i).1).card := by
            apply Finset.card_bij (fun k _ => k.1)
            · intro k hk; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hk).2
            · intro a _ b _ hab; exact Fin.ext hab
            · intro m hm; rw [Finset.mem_range] at hm
              exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
          rw [this, Finset.card_range]
        have hcard2 := Finset.card_le_card hsub
        omega
    simp [hiff]
  obtain ⟨π, hπ⟩ := hex_full
  let U : Fin (n + 2) → (Fin (n + 1) → ℤ) := fun k i => u₀ i + if (π.symm i).1 < k.1 then 1 else 0
  have hU_inj : Function.Injective U := by
    intro k₁ k₂ heq
    by_contra hne
    wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
    · exact this heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) fun h => hne (Fin.ext h.symm))
    have hi := congrFun heq (π ⟨k₁.1, by omega⟩)
    simp only [U, Equiv.symm_apply_apply, lt_irrefl, ↓reduceIte, hlt] at hi
    omega
  let s_full : Finset (Fin (n + 1) → ℤ) := Finset.univ.image U
  have hs_full : IsKuhnChain s_full := by
    refine ⟨⟨U 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ?_, ?_⟩
    · intro u₁ hu₁ u₂ hu₂
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hu₂
      rcases le_total k₁.1 k₂.1 with hle | hle
      · left; intro i; dsimp only [U]; split_ifs with h1 h2
        · exact le_rfl
        · omega
        · omega
        · exact le_rfl
      · right; intro i; dsimp only [U]; split_ifs with h1 h2
        · exact le_rfl
        · omega
        · omega
        · exact le_rfl
    · intro u₁ hu₁ u₂ hu₂ i
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hu₂
      dsimp only [U]; split_ifs <;> omega
  have hs_sub : s ⊆ s_full := by
    intro u hu
    obtain ⟨k, rfl⟩ := hπ u hu
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hx_full : x ∈ convexHull ℝ ((s_full.image (lat h) : Finset _) : Set _) :=
    convexHull_mono (by exact_mod_cast Finset.image_subset_image hs_sub) hx
  have hy_full : y ∈ convexHull ℝ ((s_full.image (lat h) : Finset _) : Set _) :=
    convexHull_mono (by exact_mod_cast Finset.image_subset_image hs_sub) hy
  rw [Finset.mem_convexHull'] at hx_full hy_full
  obtain ⟨wx, hwx0, hwx1, hxe⟩ := hx_full
  obtain ⟨wy, hwy0, hwy1, hye⟩ := hy_full
  let ax : Fin (n + 2) → ℝ := fun k => wx (lat h (U k))
  let ay : Fin (n + 2) → ℝ := fun k => wy (lat h (U k))
  have hax1 : ∑ k : Fin (n + 2), ax k = 1 := by
    rw [← hwx1, Finset.image_image, Finset.sum_image (g := lat h ∘ U) (fun a _ b _ hab => hU_inj (lat_injective hh hab))]
    rfl
  have hay1 : ∑ k : Fin (n + 2), ay k = 1 := by
    rw [← hwy1, Finset.image_image, Finset.sum_image (g := lat h ∘ U) (fun a _ b _ hab => hU_inj (lat_injective hh hab))]
    rfl
  have hxe' : ∑ k : Fin (n + 2), ax k • lat h (U k) = x := by
    rw [← hxe, Finset.image_image, Finset.sum_image (g := lat h ∘ U) (fun a _ b _ hab => hU_inj (lat_injective hh hab))]
    rfl
  have hye' : ∑ k : Fin (n + 2), ay k • lat h (U k) = y := by
    rw [← hye, Finset.image_image, Finset.sum_image (g := lat h ∘ U) (fun a _ b _ hab => hU_inj (lat_injective hh hab))]
    rfl
  have hplx : plInterp h hh g x = ∑ k : Fin (n + 2), ax k * g (lat h (U k)) := by
    rw [← hxe']
    let w' : (Fin (n + 1) → ℤ) → ℝ := fun u => wx (lat h u)
    have h1 : ∑ k : Fin (n + 2), ax k • lat h (U k) = ∑ u ∈ s_full, w' u • lat h u := by
      rw [Finset.sum_image (fun a _ b _ hab => hU_inj hab)]
    rw [h1, plInterp_convex_comb hh g hs_full
      (fun u hu => hwx0 _ (Finset.mem_image_of_mem _ hu))
      (by rw [Finset.sum_image (fun a _ b _ hab => hU_inj hab)]; exact hax1),
      Finset.sum_image (fun a _ b _ hab => hU_inj hab)]
  have hply : plInterp h hh g y = ∑ k : Fin (n + 2), ay k * g (lat h (U k)) := by
    rw [← hye']
    let w' : (Fin (n + 1) → ℤ) → ℝ := fun u => wy (lat h u)
    have h1 : ∑ k : Fin (n + 2), ay k • lat h (U k) = ∑ u ∈ s_full, w' u • lat h u := by
      rw [Finset.sum_image (fun a _ b _ hab => hU_inj hab)]
    rw [h1, plInterp_convex_comb hh g hs_full
      (fun u hu => hwy0 _ (Finset.mem_image_of_mem _ hu))
      (by rw [Finset.sum_image (fun a _ b _ hab => hU_inj hab)]; exact hay1),
      Finset.sum_image (fun a _ b _ hab => hU_inj hab)]
  -- Express y - x and plInterp y - plInterp x in terms of edge differences U(k+1) - U(k) = h • e_{π k}
  -- Summation by parts: for any d with ∑_{k=0}^{n+1} d k = 0,
  -- ∑_{k=0}^{n+1} d k • F k = ∑_{j=0}^n (∑_{k > j} d k) • (F (j+1) - F j)
  let c : Fin (n + 1) → ℝ := fun j => ∑ k : Fin (n + 2), if j.1 < k.1 then (ay k - ax k) else 0
  have hstep_lat : ∀ j : Fin (n + 1),
      lat h (U j.succ) - lat h (U j.castSucc) = h • EuclideanSpace.single (π j) (1 : ℝ) := by
    intro j
    ext i
    simp only [PiLp.sub_apply, lat_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply, U]
    by_cases hij : i = π j
    · subst hij
      simp only [Equiv.symm_apply_apply, Fin.val_succ, Fin.val_castSucc, lt_add_iff_pos_right,
        zero_lt_one, ↓reduceIte, lt_irrefl, add_zero, Int.cast_add, Int.cast_one, mul_add, mul_one]
      ring
    · have hne : (π.symm i).1 ≠ j.1 := fun h => hij (by
        have : π.symm i = j := Fin.ext h
        rw [← this, Equiv.apply_symm_apply])
      have hiff : (π.symm i).1 < j.1 + 1 ↔ (π.symm i).1 < j.1 := by omega
      simp [hij, hiff]
  have habp_vec : ∀ (F : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1))),
      ∑ k : Fin (n + 2), (ay k - ax k) • F k =
      ∑ j : Fin (n + 1), c j • (F j.succ - F j.castSucc) := by
    intro F
    have hsum0 : ∑ k : Fin (n + 2), (ay k - ax k) = 0 := by
      rw [Finset.sum_sub_distrib, hay1, hax1, sub_self]
    have htele : ∀ k : Fin (n + 2), F k - F 0 =
        ∑ j : Fin (n + 1), if j.1 < k.1 then (F j.succ - F j.castSucc) else 0 := by
      intro ⟨k, hk⟩
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k < n + 2 := by omega
        have hk'' : k < n + 1 := by omega
        have h1 := ih hk'
        have hsplit : (∑ j : Fin (n + 1), if j.1 < k + 1 then (F j.succ - F j.castSucc) else 0) =
            (∑ j : Fin (n + 1), if j.1 < k then (F j.succ - F j.castSucc) else 0) +
            (F ⟨k + 1, hk⟩ - F ⟨k, hk'⟩) := by
          have h2 : ∀ j : Fin (n + 1),
              (if j.1 < k + 1 then (F j.succ - F j.castSucc) else 0) =
              (if j.1 < k then (F j.succ - F j.castSucc) else 0) +
              (if j = ⟨k, hk''⟩ then (F j.succ - F j.castSucc) else 0) := by
            intro j
            by_cases hj : j.1 < k
            · have h1' : j.1 < k + 1 := by omega
              have h2' : j ≠ ⟨k, hk''⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              simp [hj, h1', h2']
            · by_cases hje : j = ⟨k, hk''⟩
              · rw [hje]; simp
              · have h1' : ¬ (j.1 < k + 1) := by
                  intro hlt; apply hje; exact Fin.ext (show j.1 = k by omega)
                simp [hj, h1', hje]
          simp_rw [h2]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
        rw [hsplit, ← h1]; abel
    calc ∑ k : Fin (n + 2), (ay k - ax k) • F k
        = ∑ k : Fin (n + 2), (ay k - ax k) • (F k - F 0) := by
            simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum0, zero_smul, sub_zero]
      _ = ∑ k : Fin (n + 2), ∑ j : Fin (n + 1),
            (if j.1 < k.1 then (ay k - ax k) else 0) • (F j.succ - F j.castSucc) := by
            apply Finset.sum_congr rfl; intro k _
            rw [htele k, Finset.smul_sum]
            apply Finset.sum_congr rfl; intro j _
            split_ifs <;> simp
      _ = ∑ j : Fin (n + 1), c j • (F j.succ - F j.castSucc) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_smul]
  have habp_real : ∀ (F : Fin (n + 2) → ℝ),
      ∑ k : Fin (n + 2), (ay k - ax k) * F k =
      ∑ j : Fin (n + 1), c j * (F j.succ - F j.castSucc) := by
    intro F
    have hsum0 : ∑ k : Fin (n + 2), (ay k - ax k) = 0 := by
      rw [Finset.sum_sub_distrib, hay1, hax1, sub_self]
    have htele : ∀ k : Fin (n + 2), F k - F 0 =
        ∑ j : Fin (n + 1), if j.1 < k.1 then (F j.succ - F j.castSucc) else 0 := by
      intro ⟨k, hk⟩
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k < n + 2 := by omega
        have hk'' : k < n + 1 := by omega
        have h1 := ih hk'
        have hsplit : (∑ j : Fin (n + 1), if j.1 < k + 1 then (F j.succ - F j.castSucc) else 0) =
            (∑ j : Fin (n + 1), if j.1 < k then (F j.succ - F j.castSucc) else 0) +
            (F ⟨k + 1, hk⟩ - F ⟨k, hk'⟩) := by
          have h2 : ∀ j : Fin (n + 1),
              (if j.1 < k + 1 then (F j.succ - F j.castSucc) else 0) =
              (if j.1 < k then (F j.succ - F j.castSucc) else 0) +
              (if j = ⟨k, hk''⟩ then (F j.succ - F j.castSucc) else 0) := by
            intro j
            by_cases hj : j.1 < k
            · have h1' : j.1 < k + 1 := by omega
              have h2' : j ≠ ⟨k, hk''⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              simp [hj, h1', h2']
            · by_cases hje : j = ⟨k, hk''⟩
              · rw [hje]; simp
              · have h1' : ¬ (j.1 < k + 1) := by
                  intro hlt; apply hje; exact Fin.ext (show j.1 = k by omega)
                simp [hj, h1', hje]
          simp_rw [h2]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
        rw [hsplit, ← h1]; ring
    calc ∑ k : Fin (n + 2), (ay k - ax k) * F k
        = ∑ k : Fin (n + 2), (ay k - ax k) * (F k - F 0) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum0, zero_mul, sub_zero]
      _ = ∑ k : Fin (n + 2), ∑ j : Fin (n + 1),
            (if j.1 < k.1 then (ay k - ax k) else 0) * (F j.succ - F j.castSucc) := by
            apply Finset.sum_congr rfl; intro k _
            rw [htele k, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            split_ifs <;> simp
      _ = ∑ j : Fin (n + 1), c j * (F j.succ - F j.castSucc) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_mul]
  have hyx_eq : y - x = ∑ j : Fin (n + 1), (h * c j) • EuclideanSpace.single (π j) (1 : ℝ) := by
    rw [← hye', ← hxe', ← Finset.sum_sub_distrib]
    simp_rw [← sub_smul]
    rw [habp_vec (fun k => lat h (U k))]
    apply Finset.sum_congr rfl
    intro j _
    rw [hstep_lat j, smul_smul, mul_comm]
  have hc_coord : ∀ j : Fin (n + 1), h * c j = (y - x) (π j) := by
    intro j
    rw [hyx_eq]
    simp [Finset.sum_apply, PiLp.smul_apply, EuclideanSpace.single_apply, Pi.single_apply, π.injective.eq_iff]
  have hpl_diff : plInterp h hh g y - plInterp h hh g x =
      ∑ j : Fin (n + 1), c j * (g (lat h (U j.succ)) - g (lat h (U j.castSucc))) := by
    rw [hply, hplx, ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    exact habp_real (fun k => g (lat h (U k)))
  have hfderiv_yx : fderiv ℝ g x (y - x) =
      ∑ j : Fin (n + 1), (h * c j) * fderiv ℝ g x (EuclideanSpace.single (π j) (1 : ℝ)) := by
    rw [hyx_eq, map_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [map_smul, smul_eq_mul]
  have hterm_bound : ∀ j : Fin (n + 1),
      |c j * (g (lat h (U j.succ)) - g (lat h (U j.castSucc))) -
        (h * c j) * fderiv ℝ g x (EuclideanSpace.single (π j) (1 : ℝ))| ≤
      ‖y - x‖ * Mω := by
    intro j
    let e_j := EuclideanSpace.single (π j) (1 : ℝ)
    let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t => lat h (U j.castSucc) + t • e_j
    have hγh : γ h = lat h (U j.succ) := by
      dsimp only [γ, e_j]
      rw [← hstep_lat j]; abel
    have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) h,
        HasDerivAt (g ∘ γ) (fderiv ℝ g (γ t) e_j) t := by
      intro t _
      have h1 : HasDerivAt γ e_j t := by
        simpa [γ] using (hasDerivAt_id t).smul_const e_j |>.const_add (lat h (U j.castSucc))
      exact (hg.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t h1
    obtain ⟨t₀, ht₀, hmvt⟩ := exists_hasDerivAt_eq_slope (g ∘ γ) (fun t => fderiv ℝ g (γ t) e_j) hh
      (fun t ht => (hγ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => hγ_deriv t ⟨ht.1.le, ht.2.le⟩)
    simp only [Function.comp_apply, sub_zero, zero_smul, add_zero, hγh] at hmvt
    have hdiff_g : g (lat h (U j.succ)) - g (lat h (U j.castSucc)) = h * fderiv ℝ g (γ t₀) e_j := by
      have hγ0 : γ 0 = lat h (U j.castSucc) := by simp [γ]
      rw [hmvt, hγ0]
      field_simp
    rw [hdiff_g]
    have hfact : c j * (h * fderiv ℝ g (γ t₀) e_j) - (h * c j) * fderiv ℝ g x e_j =
        (h * c j) * (fderiv ℝ g (γ t₀) - fderiv ℝ g x) e_j := by
      simp only [ContinuousLinearMap.sub_apply]; ring
    rw [hfact, abs_mul]
    have hγ_ball : γ t₀ ∈ closedBall x (2 * Real.sqrt (n + 1) * h) := by
      rw [mem_closedBall, dist_eq_norm]
      have h1 : ‖lat h (U j.castSucc) - x‖ ≤ Real.sqrt (n + 1) * h := by
        rw [EuclideanSpace.norm_eq]
        have hcoord : ∀ i : Fin (n + 1), ‖(lat h (U j.castSucc) - x) i‖ ^ 2 ≤ h ^ 2 := by
          intro i
          have hxi : x i = ∑ k : Fin (n + 2), ax k * (h * (U k i : ℝ)) := by
            have := congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => (z : Fin (n + 1) → ℝ)) hxe'.symm) i
            simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, lat_apply] using this
          have hsub : (lat h (U j.castSucc) - x) i = ∑ k : Fin (n + 2), ax k * (h * ((U j.castSucc i : ℝ) - (U k i : ℝ))) := by
            rw [PiLp.sub_apply, lat_apply, hxi]
            calc h * (U j.castSucc i : ℝ) - ∑ k : Fin (n + 2), ax k * (h * (U k i : ℝ))
                = (∑ k : Fin (n + 2), ax k) * (h * (U j.castSucc i : ℝ)) - ∑ k : Fin (n + 2), ax k * (h * (U k i : ℝ)) := by rw [hax1, one_mul]
              _ = ∑ k : Fin (n + 2), (ax k * (h * (U j.castSucc i : ℝ)) - ax k * (h * (U k i : ℝ))) := by
                  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              _ = ∑ k : Fin (n + 2), ax k * (h * ((U j.castSucc i : ℝ) - (U k i : ℝ))) := by
                  apply Finset.sum_congr rfl; intro k _; ring
          have habs : |(lat h (U j.castSucc) - x) i| ≤ h := by
            rw [hsub]
            calc |∑ k : Fin (n + 2), ax k * (h * ((U j.castSucc i : ℝ) - (U k i : ℝ)))|
                ≤ ∑ k : Fin (n + 2), |ax k * (h * ((U j.castSucc i : ℝ) - (U k i : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ k : Fin (n + 2), ax k * h := by
                  apply Finset.sum_le_sum; intro k _
                  have hax0 : 0 ≤ ax k := hwx0 _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
                  rw [abs_mul, abs_mul, abs_of_nonneg hax0, abs_of_pos hh]
                  have habs_uv : |(U j.castSucc i : ℝ) - (U k i : ℝ)| ≤ 1 := by
                    dsimp only [U]; split_ifs <;> norm_num
                  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hh.le habs_uv) hax0
              _ = h := by rw [← Finset.sum_mul, hax1, one_mul]
          rw [Real.norm_eq_abs, sq_abs]
          exact sq_le_sq' (neg_le_of_abs_le habs) (le_of_abs_le habs)
        calc Real.sqrt (∑ i : Fin (n + 1), ‖(lat h (U j.castSucc) - x) i‖ ^ 2)
            ≤ Real.sqrt (∑ _i : Fin (n + 1), h ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hcoord i)
          _ = Real.sqrt ((n + 1 : ℝ) * h ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = Real.sqrt (n + 1) * h := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hh.le]
      have h2 : ‖t₀ • e_j‖ ≤ h := by
        rw [norm_smul, Real.norm_of_nonneg ht₀.1.le]
        have he1 : ‖e_j‖ = 1 := by simp [e_j, EuclideanSpace.norm_single]
        rw [he1, mul_one]; exact ht₀.2.le
      have h3 : (1 : ℝ) ≤ Real.sqrt (n + 1) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
      calc ‖γ t₀ - x‖ = ‖(lat h (U j.castSucc) - x) + t₀ • e_j‖ := by dsimp only [γ]; abel_nf
        _ ≤ ‖lat h (U j.castSucc) - x‖ + ‖t₀ • e_j‖ := norm_add_le _ _
        _ ≤ Real.sqrt (n + 1) * h + h := add_le_add h1 h2
        _ ≤ 2 * Real.sqrt (n + 1) * h := by nlinarith
    have hnorm_op : |(fderiv ℝ g (γ t₀) - fderiv ℝ g x) e_j| ≤ Mω := by
      have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ g (γ t₀) - fderiv ℝ g x) e_j
      have he1 : ‖e_j‖ = 1 := by simp [e_j, EuclideanSpace.norm_single]
      rw [he1, mul_one, Real.norm_eq_abs] at h1
      exact h1.trans (hω (γ t₀) hγ_ball)
    have hhc : |h * c j| ≤ ‖y - x‖ := by
      rw [hc_coord j]; exact PiLp.norm_apply_le (y - x) (π j)
    exact mul_le_mul hhc hnorm_op (abs_nonneg _) (norm_nonneg _)
  rw [hpl_diff, hfderiv_yx, ← Finset.sum_sub_distrib]
  calc |∑ j : Fin (n + 1), (c j * (g (lat h (U j.succ)) - g (lat h (U j.castSucc))) -
          (h * c j) * fderiv ℝ g x (EuclideanSpace.single (π j) (1 : ℝ)))|
      ≤ ∑ j : Fin (n + 1), |c j * (g (lat h (U j.succ)) - g (lat h (U j.castSucc))) -
          (h * c j) * fderiv ℝ g x (EuclideanSpace.single (π j) (1 : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (n + 1), ‖y - x‖ * Mω := Finset.sum_le_sum fun j _ => hterm_bound j
    _ = (n + 1 : ℝ) * ‖y - x‖ * Mω := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-! Section 5: Barycentric subdivision of `{plInterp ≤ 0}` and final theorem -/

set_option maxHeartbeats 1600000 in
lemma exists_simplicialComplex_sublevel {n : ℕ} {h : ℝ} (hh : 0 < h)
    (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K_box : ℕ)
    (hnonzero : ∀ u ∈ Fintype.piFinset (fun _ : Fin (n + 1) => Finset.Icc (-(K_box : ℤ)) (K_box : ℤ)),
      g (lat h u) ≠ 0)
    (hcover : ∀ x, plInterp h hh g x ≤ 0 →
      ∃ s ⊆ Fintype.piFinset (fun _ : Fin (n + 1) => Finset.Icc (-(K_box : ℤ)) (K_box : ℤ)),
        IsKuhnChain s ∧ x ∈ convexHull ℝ ((s.image (lat h) : Finset _) : Set _)) :
    ∃ (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (n + 1)))),
      K.faces.Finite ∧ K.space = {x | plInterp h hh g x ≤ 0} := by
  classical
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let f_h := plInterp h hh g
  let Z_box : Finset (Fin (n + 1) → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-(K_box : ℤ)) (K_box : ℤ)
  let T_box : Finset (Finset (Fin (n + 1) → ℤ)) := Z_box.powerset.filter IsKuhnChain
  let S : Finset (Fin (n + 1) → ℤ) → Set E :=
    fun s => convexHull ℝ ((s.image (lat h) : Finset E) : Set E)
  let P : Finset (Fin (n + 1) → ℤ) → Set E := fun s => S s ∩ {x | f_h x ≤ 0}
  let Q : Finset (Fin (n + 1) → ℤ) → Set E := fun s => S s ∩ {x | f_h x = 0}
  let 𝒞_fin : Finset (Set E) :=
    (T_box.image P ∪ T_box.image Q).filter Set.Nonempty
  let 𝒞 : Set (Set E) := ↑𝒞_fin
  have h𝒞_fin : 𝒞.Finite := 𝒞_fin.finite_toSet
  have h𝒞_mem : ∀ C, C ∈ 𝒞 ↔ C.Nonempty ∧ ∃ s ∈ T_box, C = P s ∨ C = Q s := by
    intro C
    simp only [𝒞, 𝒞_fin, Finset.mem_coe, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩, hne⟩
      · exact ⟨hne, s, hs, Or.inl rfl⟩
      · exact ⟨hne, s, hs, Or.inr rfl⟩
    · rintro ⟨hne, s, hs, rfl | rfl⟩
      · exact ⟨Or.inl ⟨s, hs, rfl⟩, hne⟩
      · exact ⟨Or.inr ⟨s, hs, rfl⟩, hne⟩
  -- Affine property of f_h on S s
  have hf_h_aff : ∀ s ∈ T_box, ∀ (x y : E) (a b : ℝ), x ∈ S s → y ∈ S s →
      0 ≤ a → 0 ≤ b → a + b = 1 → f_h (a • x + b • y) = a * f_h x + b * f_h y := by
    intro s hs x y a b hx hy ha hb hab
    have hsK : IsKuhnChain s := (Finset.mem_filter.mp hs).2
    rw [Finset.mem_convexHull'] at hx hy
    obtain ⟨wx, hwx0, hwx1, hxe⟩ := hx
    obtain ⟨wy, hwy0, hwy1, hye⟩ := hy
    let ux := fun u => wx (lat h u)
    let uy := fun u => wy (lat h u)
    have hux1 : ∑ u ∈ s, ux u = 1 := by
      rw [← hwx1, Finset.sum_image (fun p _ q _ hpq => lat_injective hh hpq)]
    have huy1 : ∑ u ∈ s, uy u = 1 := by
      rw [← hwy1, Finset.sum_image (fun p _ q _ hpq => lat_injective hh hpq)]
    have hxe' : ∑ u ∈ s, ux u • lat h u = x := by
      rw [← hxe, Finset.sum_image (fun p _ q _ hpq => lat_injective hh hpq)]
    have hye' : ∑ u ∈ s, uy u • lat h u = y := by
      rw [← hye, Finset.sum_image (fun p _ q _ hpq => lat_injective hh hpq)]
    have hfx : f_h x = ∑ u ∈ s, ux u * g (lat h u) := by
      rw [← hxe']; exact plInterp_convex_comb hh g hsK (fun u hu => hwx0 _ (Finset.mem_image_of_mem _ hu)) hux1
    have hfy : f_h y = ∑ u ∈ s, uy u * g (lat h u) := by
      rw [← hye']; exact plInterp_convex_comb hh g hsK (fun u hu => hwy0 _ (Finset.mem_image_of_mem _ hu)) huy1
    have hcomb : a • x + b • y = ∑ u ∈ s, (a * ux u + b * uy u) • lat h u := by
      rw [← hxe', ← hye', Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _; rw [add_smul, smul_smul, smul_smul]
    have hsum_ab : ∑ u ∈ s, (a * ux u + b * uy u) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hux1, huy1]; linarith
    dsimp only [f_h]
    rw [hcomb, plInterp_convex_comb hh g hsK
      (fun u hu => add_nonneg (mul_nonneg ha (hwx0 _ (Finset.mem_image_of_mem _ hu)))
        (mul_nonneg hb (hwy0 _ (Finset.mem_image_of_mem _ hu)))) hsum_ab]
    dsimp only [f_h] at hfx hfy
    rw [hfx, hfy]
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rfl
  have h𝒞_convex : ∀ C ∈ 𝒞, Convex ℝ C := by
    intro C hC
    obtain ⟨_, s, hs, rfl | rfl⟩ := (h𝒞_mem C).mp hC
    · intro x hx y hy a b ha hb hab
      refine ⟨convex_convexHull ℝ _ hx.1 hy.1 ha hb hab, ?_⟩
      change f_h (a • x + b • y) ≤ 0
      rw [hf_h_aff s hs x y a b hx.1 hy.1 ha hb hab]
      have h1 : a * f_h x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hx.2
      have h2 : b * f_h y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hy.2
      linarith
    · intro x hx y hy a b ha hb hab
      refine ⟨convex_convexHull ℝ _ hx.1 hy.1 ha hb hab, ?_⟩
      change f_h (a • x + b • y) = 0
      rw [hf_h_aff s hs x y a b hx.1 hy.1 ha hb hab, hx.2, hy.2]
      ring
  have h𝒞_compact : ∀ C ∈ 𝒞, IsCompact C := by
    intro C hC
    obtain ⟨_, s, _, rfl | rfl⟩ := (h𝒞_mem C).mp hC
    · exact ((Finset.finite_toSet _).isCompact_convexHull (𝕜 := ℝ)).inter_right
        (isClosed_le (plInterp_continuous hh g) continuous_const)
    · exact ((Finset.finite_toSet _).isCompact_convexHull (𝕜 := ℝ)).inter_right
        (isClosed_eq (plInterp_continuous hh g) continuous_const)
  have h𝒞_inter : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, (C₁ ∩ C₂).Nonempty → C₁ ∩ C₂ ∈ 𝒞 := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨_, s₁, hs₁, h1⟩ := (h𝒞_mem C₁).mp hC₁
    obtain ⟨_, s₂, hs₂, h2⟩ := (h𝒞_mem C₂).mp hC₂
    have hS_inter : S s₁ ∩ S s₂ = S (s₁ ∩ s₂) := by
      apply Subset.antisymm
      · exact kuhn_convexHull_inter hh (Finset.mem_filter.mp hs₁).2 (Finset.mem_filter.mp hs₂).2
      · exact subset_inter
          (convexHull_mono (by exact_mod_cast Finset.image_subset_image Finset.inter_subset_left))
          (convexHull_mono (by exact_mod_cast Finset.image_subset_image Finset.inter_subset_right))
    have hs12_ne : (s₁ ∩ s₂).Nonempty := by
      obtain ⟨x, hx1, hx2⟩ := hne
      have hxS : x ∈ S (s₁ ∩ s₂) := by
        rw [← hS_inter]
        exact ⟨by rcases h1 with rfl | rfl <;> exact hx1.1, by rcases h2 with rfl | rfl <;> exact hx2.1⟩
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [S, hemp] at hxS
    have hs12_T : s₁ ∩ s₂ ∈ T_box := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.inter_subset_left.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hs₁).1),
        isKuhnChain_subset (Finset.mem_filter.mp hs₁).2 Finset.inter_subset_left hs12_ne⟩
    rw [h𝒞_mem]
    refine ⟨hne, s₁ ∩ s₂, hs12_T, ?_⟩
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · left; ext x; simp only [P, mem_inter_iff, mem_setOf_eq, ← hS_inter]; tauto
    · right; ext x; simp only [P, Q, mem_inter_iff, mem_setOf_eq, ← hS_inter]
      constructor
      · rintro ⟨⟨h1, _⟩, ⟨h2, h3⟩⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3.le⟩, ⟨h2, h3⟩⟩
    · right; ext x; simp only [P, Q, mem_inter_iff, mem_setOf_eq, ← hS_inter]
      constructor
      · rintro ⟨⟨h1, h3⟩, ⟨h2, _⟩⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, ⟨h2, h3.le⟩⟩
    · right; ext x; simp only [Q, mem_inter_iff, mem_setOf_eq, ← hS_inter]; tauto
  have h𝒞_union : ⋃ C ∈ 𝒞, C = {x | f_h x ≤ 0} := by
    ext x
    simp only [mem_iUnion, exists_prop, mem_setOf_eq]
    constructor
    · rintro ⟨C, hC, hxC⟩
      obtain ⟨_, s, _, rfl | rfl⟩ := (h𝒞_mem C).mp hC
      · exact hxC.2
      · exact hxC.2.le
    · intro hfx
      obtain ⟨s, hsZ, hsK, hxS⟩ := hcover x hfx
      have hs : s ∈ T_box := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsZ, hsK⟩
      exact ⟨P s, (h𝒞_mem _).mpr ⟨⟨x, hxS, hfx⟩, s, hs, Or.inl rfl⟩, ⟨hxS, hfx⟩⟩
  -- Define cellInt C := C \ ⋃ (D ∈ 𝒞) (_ : D ⊂ C), D
  let cellInt : Set E → Set E := fun C => C \ ⋃ D ∈ 𝒞_fin.filter (fun D => D ⊂ C), D
  -- For any x ∈ ⋃ C ∈ 𝒞, C, there is a unique minimal cell C(x) ∈ 𝒞 containing x, and x ∈ cellInt C(x)
  have hcell_min : ∀ x, f_h x ≤ 0 → ∃! C ∈ 𝒞, x ∈ cellInt C := by
    intro x hfx
    let Cx := ⋂ D ∈ 𝒞_fin.filter (fun D => x ∈ D), D
    have hfilt_ne : (𝒞_fin.filter (fun D => x ∈ D)).Nonempty := by
      have hxU : x ∈ ⋃ C ∈ 𝒞, C := by rw [h𝒞_union]; exact hfx
      obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hxU
      exact ⟨C, Finset.mem_filter.mpr ⟨hC, hxC⟩⟩
    have hCx_mem : Cx ∈ 𝒞 ∧ x ∈ Cx := by
      have hind : ∀ F : Finset (Set E), F.Nonempty → (∀ D ∈ F, D ∈ 𝒞 ∧ x ∈ D) →
          (⋂ D ∈ F, D) ∈ 𝒞 ∧ x ∈ ⋂ D ∈ F, D := by
        intro F
        induction F using Finset.induction_on with
        | empty => intro h; exact (Finset.not_nonempty_empty h).elim
        | insert A F' hA ih =>
          intro _ hall
          by_cases hF' : F'.Nonempty
          · obtain ⟨hI, hxI⟩ := ih hF' fun D hD => hall D (Finset.mem_insert_of_mem hD)
            obtain ⟨hA_C, hxA⟩ := hall A (Finset.mem_insert_self A F')
            have heq : ⋂ D ∈ insert A F', D = A ∩ ⋂ D ∈ F', D := by
              ext y; simp only [mem_iInter, Finset.mem_insert, mem_inter_iff]
              exact ⟨fun h => ⟨h A (Or.inl rfl), fun D hD => h D (Or.inr hD)⟩,
                fun ⟨h1, h2⟩ D hD => hD.elim (fun heq => heq ▸ h1) (h2 D)⟩
            rw [heq]
            exact ⟨h𝒞_inter A hA_C _ hI ⟨x, hxA, hxI⟩, ⟨hxA, hxI⟩⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hF'; subst hF'
            simpa using hall A (Finset.mem_singleton_self A)
      exact hind _ hfilt_ne fun D hD => Finset.mem_filter.mp hD
    refine ⟨Cx, ⟨hCx_mem.1, hCx_mem.2, ?_⟩, ?_⟩
    · simp only [mem_iUnion, Finset.mem_filter, exists_prop, not_exists, not_and]
      intro D ⟨hDC, hDsub⟩ hxD
      have hCx_sub : Cx ⊆ D := biInter_subset_of_mem (Finset.mem_filter.mpr ⟨hDC, hxD⟩)
      exact hDsub.2 hCx_sub
    · intro C ⟨hC, hxC, hxnot⟩
      have hCx_sub : Cx ⊆ C := biInter_subset_of_mem (Finset.mem_filter.mpr ⟨hC, hxC⟩)
      by_contra hne
      have hssub : Cx ⊂ C := ssubset_iff_subset_ne.mpr ⟨hCx_sub, Ne.symm hne⟩
      exact hxnot (mem_iUnion₂.mpr ⟨Cx, Finset.mem_filter.mpr ⟨hCx_mem.1, hssub⟩, hCx_mem.2⟩)
  -- Helper: canonical minimal simplex for C ∈ 𝒞
  have hcell_char : ∀ C ∈ 𝒞, ∃ s ∈ T_box,
      (C = P s ∧ (∀ x ∈ C, x ∈ cellInt C ↔
        (∃ w : (Fin (n + 1) → ℤ) → ℝ, (∀ u ∈ s, 0 < w u) ∧ ∑ u ∈ s, w u = 1 ∧
          ∑ u ∈ s, w u • lat h u = x) ∧ f_h x < 0)) ∨
      (C = Q s ∧ (∀ x ∈ C, x ∈ cellInt C ↔
        (∃ w : (Fin (n + 1) → ℤ) → ℝ, (∀ u ∈ s, 0 < w u) ∧ ∑ u ∈ s, w u = 1 ∧
          ∑ u ∈ s, w u • lat h u = x))) := by
    intro C hC
    -- Take s ∈ T_box of minimal cardinality such that C = P s ∨ C = Q s
    let Ts := T_box.filter (fun s => C = P s ∨ C = Q s)
    have hTs_ne : Ts.Nonempty := by
      obtain ⟨_, s, hs, h⟩ := (h𝒞_mem C).mp hC
      exact ⟨s, Finset.mem_filter.mpr ⟨hs, h⟩⟩
    obtain ⟨s, hsTs, hs_min⟩ := Finset.exists_min_image Ts Finset.card hTs_ne
    have hsT : s ∈ T_box := (Finset.mem_filter.mp hsTs).1
    have hsK : IsKuhnChain s := (Finset.mem_filter.mp hsT).2
    have hC_eq : C = P s ∨ C = Q s := (Finset.mem_filter.mp hsTs).2
    -- Helper: x ∈ S s has strictly positive weights iff x ∉ S s' for all proper s' ⊂ s
    have hpos_iff : ∀ x ∈ S s,
        (∃ w : (Fin (n + 1) → ℤ) → ℝ, (∀ u ∈ s, 0 < w u) ∧ ∑ u ∈ s, w u = 1 ∧ ∑ u ∈ s, w u • lat h u = x) ↔
        ∀ s' ∈ T_box, x ∈ S s' → s ⊆ s' := by
      intro x hxS
      constructor
      · rintro ⟨w, hw, hsum, rfl⟩ s' hs' hxS'
        obtain ⟨u', hu'0, hu'1, hu'e⟩ := lat_weights_of_mem_convexHull hh (s := s') hxS'
        obtain ⟨hK'', hsum'', hxe''⟩ := pos_support_rep h (Finset.mem_filter.mp hs').2 hu'0 hu'1
        obtain ⟨heq, _⟩ := kuhn_unique_rep hh hsK hK''
          hw (fun u hu => (Finset.mem_filter.mp hu).2) hsum hsum'' rfl (hxe''.trans hu'e)
        rw [heq]; exact Finset.filter_subset _ _
      · intro hall
        obtain ⟨u', hu'0, hu'1, hu'e⟩ := lat_weights_of_mem_convexHull hh (s := s) hxS
        obtain ⟨hK', hsum', hxe'⟩ := pos_support_rep h hsK hu'0 hu'1
        have hs'_T : s.filter (fun u => 0 < u' u) ∈ T_box := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨(Finset.filter_subset _ _).trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hsT).1), hK'⟩
        have hxS' : x ∈ S (s.filter (fun u => 0 < u' u)) := by
          rw [← hu'e, ← hxe']
          exact lat_weights_mem_convexHull h _ u' (fun u hu => hu'0 u (Finset.mem_filter.mp hu).1) hsum'
        have hs_eq : s.filter (fun u => 0 < u' u) = s :=
          Finset.Subset.antisymm (Finset.filter_subset _ _) (hall _ hs'_T hxS')
        refine ⟨u', fun u hu => ?_, hu'1, hu'e⟩
        have hu2 : u ∈ s.filter (fun u => 0 < u' u) := by rw [hs_eq]; exact hu
        exact (Finset.mem_filter.mp hu2).2
    refine ⟨s, hsT, ?_⟩
    by_cases hCQ : C = Q s
    · right
      refine ⟨hCQ, fun x hxC => ?_⟩
      have hxS : x ∈ S s := by rw [hCQ] at hxC; exact hxC.1
      rw [hpos_iff x hxS]
      constructor
      · intro hxint s' hs' hxS'
        by_contra hnsub
        have hsub_ne : s ∩ s' ⊂ s := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_left, fun heq => hnsub (heq ▸ Finset.inter_subset_right)⟩
        have hD_ne : (Q (s ∩ s')).Nonempty :=
          ⟨x, kuhn_convexHull_inter hh hsK (Finset.mem_filter.mp hs').2 ⟨hxS, hxS'⟩, by rw [hCQ] at hxC; exact hxC.2⟩
        have hss'_T : s ∩ s' ∈ T_box := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.inter_subset_left.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hsT).1),
            isKuhnChain_subset hsK Finset.inter_subset_left ?_⟩
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          obtain ⟨y, hy, _⟩ := hD_ne; simp [S, hemp] at hy
        have hD_C : Q (s ∩ s') ∈ 𝒞 := (h𝒞_mem _).mpr ⟨hD_ne, s ∩ s', hss'_T, Or.inr rfl⟩
        have hD_sub : Q (s ∩ s') ⊆ C := by
          rw [hCQ]; exact inter_subset_inter_left _ (convexHull_mono (by exact_mod_cast Finset.image_subset_image Finset.inter_subset_left))
        have hD_ne_C : Q (s ∩ s') ≠ C := by
          intro heq
          have hcard := hs_min (s ∩ s') (Finset.mem_filter.mpr ⟨hss'_T, Or.inr heq.symm⟩)
          exact not_lt_of_ge hcard (Finset.card_lt_card hsub_ne)
        exact hxint.2 (mem_iUnion₂.mpr ⟨Q (s ∩ s'), Finset.mem_filter.mpr ⟨hD_C, ssubset_iff_subset_ne.mpr ⟨hD_sub, hD_ne_C⟩⟩,
          ⟨kuhn_convexHull_inter hh hsK (Finset.mem_filter.mp hs').2 ⟨hxS, hxS'⟩,
           by rw [hCQ] at hxC; exact hxC.2⟩⟩)
      · intro hall
        refine ⟨hxC, ?_⟩
        simp only [mem_iUnion, Finset.mem_filter, exists_prop, not_exists, not_and]
        intro D ⟨hDC, hDssub⟩ hxD
        obtain ⟨_, s', hs', rfl | rfl⟩ := (h𝒞_mem D).mp hDC
        · have hs_sub : s ⊆ s' := hall s' hs' hxD.1
          have hsub : C ⊆ P s' := by
            rw [hCQ]
            exact fun y hy => ⟨convexHull_mono (by exact_mod_cast Finset.image_subset_image hs_sub) hy.1, hy.2.le⟩
          exact hDssub.2 hsub
        · have hs_sub : s ⊆ s' := hall s' hs' hxD.1
          have hsub : C ⊆ Q s' := by
            rw [hCQ]
            exact inter_subset_inter_left _ (convexHull_mono (by exact_mod_cast Finset.image_subset_image hs_sub))
          exact hDssub.2 hsub
    · left
      have hCP : C = P s := hC_eq.resolve_right hCQ
      refine ⟨hCP, fun x hxC => ?_⟩
      have hxS : x ∈ S s := by rw [hCP] at hxC; exact hxC.1
      rw [hpos_iff x hxS]
      constructor
      · intro hxint
        constructor
        · intro s' hs' hxS'
          by_contra hnsub
          have hsub_ne : s ∩ s' ⊂ s := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.inter_subset_left, fun heq => hnsub (heq ▸ Finset.inter_subset_right)⟩
          have hD_ne : (P (s ∩ s')).Nonempty :=
            ⟨x, kuhn_convexHull_inter hh hsK (Finset.mem_filter.mp hs').2 ⟨hxS, hxS'⟩, by rw [hCP] at hxC; exact hxC.2⟩
          have hss'_T : s ∩ s' ∈ T_box := by
            rw [Finset.mem_filter, Finset.mem_powerset]
            refine ⟨Finset.inter_subset_left.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hsT).1),
              isKuhnChain_subset hsK Finset.inter_subset_left ?_⟩
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
            obtain ⟨y, hy, _⟩ := hD_ne; simp [S, hemp] at hy
          have hD_C : P (s ∩ s') ∈ 𝒞 := (h𝒞_mem _).mpr ⟨hD_ne, s ∩ s', hss'_T, Or.inl rfl⟩
          have hD_sub : P (s ∩ s') ⊆ C := by
            rw [hCP]; exact inter_subset_inter_left _ (convexHull_mono (by exact_mod_cast Finset.image_subset_image Finset.inter_subset_left))
          have hD_ne_C : P (s ∩ s') ≠ C := by
            intro heq
            have hcard := hs_min (s ∩ s') (Finset.mem_filter.mpr ⟨hss'_T, Or.inl heq.symm⟩)
            exact not_lt_of_ge hcard (Finset.card_lt_card hsub_ne)
          exact hxint.2 (mem_iUnion₂.mpr ⟨P (s ∩ s'), Finset.mem_filter.mpr ⟨hD_C, ssubset_iff_subset_ne.mpr ⟨hD_sub, hD_ne_C⟩⟩,
            ⟨kuhn_convexHull_inter hh hsK (Finset.mem_filter.mp hs').2 ⟨hxS, hxS'⟩,
             by rw [hCP] at hxC; exact hxC.2⟩⟩)
        · have hle : f_h x ≤ 0 := by rw [hCP] at hxC; exact hxC.2
          apply lt_of_le_of_ne hle
          intro heq0
          have hQ_C : Q s ∈ 𝒞 := (h𝒞_mem _).mpr ⟨⟨x, hxS, heq0⟩, s, hsT, Or.inr rfl⟩
          have hQ_sub : Q s ⊆ C := by rw [hCP]; exact fun y hy => ⟨hy.1, hy.2.le⟩
          exact hxint.2 (mem_iUnion₂.mpr ⟨Q s, Finset.mem_filter.mpr ⟨hQ_C, ssubset_iff_subset_ne.mpr ⟨hQ_sub, Ne.symm hCQ⟩⟩, ⟨hxS, heq0⟩⟩)
      · rintro ⟨hall, hflt⟩
        refine ⟨hxC, ?_⟩
        simp only [mem_iUnion, Finset.mem_filter, exists_prop, not_exists, not_and]
        intro D ⟨hDC, hDssub⟩ hxD
        obtain ⟨_, s', hs', rfl | rfl⟩ := (h𝒞_mem D).mp hDC
        · have hs_sub : s ⊆ s' := hall s' hs' hxD.1
          have hsub : C ⊆ P s' := by
            rw [hCP]; exact inter_subset_inter_left _ (convexHull_mono (by exact_mod_cast Finset.image_subset_image hs_sub))
          exact hDssub.2 hsub
        · have h0 : f_h x = 0 := hxD.2
          linarith
  -- Property (A): cellInt C is nonempty for all C ∈ 𝒞
  have hcellInt_ne : ∀ C ∈ 𝒞, (cellInt C).Nonempty := by
    intro C hC
    obtain ⟨s, hsT, hchar⟩ := hcell_char C hC
    have hsK : IsKuhnChain s := (Finset.mem_filter.mp hsT).2
    have hsZ : s ⊆ Z_box := Finset.mem_powerset.mp (Finset.mem_filter.mp hsT).1
    let sneg := s.filter (fun u => g (lat h u) < 0)
    let spos := s.filter (fun u => 0 < g (lat h u))
    have hdisj : Disjoint sneg spos := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    have hunion : sneg ∪ spos = s := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, sneg, spos]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hu
        rcases lt_or_gt_of_ne (hnonzero u (hsZ hu)) with hlt | hgt
        · left; exact ⟨hu, hlt⟩
        · right; exact ⟨hu, hgt⟩
    rcases hchar with ⟨hCP, hiff⟩ | ⟨hCQ, hiff⟩
    · -- C = P s: sneg must be nonempty!
      have hsneg_ne : sneg.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        obtain ⟨x, hxC⟩ := ((h𝒞_mem C).mp hC).1
        rw [hCP] at hxC
        obtain ⟨hxS0, hfx⟩ := hxC
        obtain ⟨w, hw0, hw1, hxe⟩ := lat_weights_of_mem_convexHull hh (s := s) hxS0
        have hux_pos : ∀ u ∈ s, 0 < g (lat h u) := fun u hu => by
          have : u ∈ sneg ∪ spos := by rw [hunion]; exact hu
          rw [hemp, Finset.empty_union] at this
          exact (Finset.mem_filter.mp this).2
        have hfx_eq : f_h x = ∑ u ∈ s, w u * g (lat h u) := by
          rw [← hxe]
          exact plInterp_convex_comb hh g hsK hw0 hw1
        have hpos : 0 < ∑ u ∈ s, w u * g (lat h u) := by
          have hex : ∃ u ∈ s, 0 < w u := by
            by_contra hall; push_neg at hall
            have : ∑ u ∈ s, w u = 0 := Finset.sum_eq_zero fun u hu => le_antisymm (hall u hu) (hw0 u hu)
            linarith
          obtain ⟨u₀, hu₀, hwu₀⟩ := hex
          exact lt_of_lt_of_le (mul_pos hwu₀ (hux_pos u₀ hu₀))
            (Finset.single_le_sum (f := fun u => w u * g (lat h u))
              (fun u hu => mul_nonneg (hw0 u hu) (hux_pos u hu).le) hu₀)
        have hfx' : f_h x ≤ 0 := hfx
        linarith
      by_cases hspos_ne : spos.Nonempty
      · -- Both sneg and spos are nonempty
        let vneg : E := (sneg.card : ℝ)⁻¹ • ∑ u ∈ sneg, lat h u
        let vpos : E := (spos.card : ℝ)⁻¹ • ∑ u ∈ spos, lat h u
        have hcard_neg : (0 : ℝ) < sneg.card := Nat.cast_pos.mpr hsneg_ne.card_pos
        have hcard_pos : (0 : ℝ) < spos.card := Nat.cast_pos.mpr hspos_ne.card_pos
        have hsneg_sub : sneg ⊆ s := Finset.filter_subset _ _
        have hspos_sub : spos ⊆ s := Finset.filter_subset _ _
        have hf_vneg : f_h vneg < 0 := by
          have h1 : vneg = ∑ u ∈ s, (if u ∈ sneg then (sneg.card : ℝ)⁻¹ else 0) • lat h u := by
            simp only [vneg, Finset.smul_sum, ite_smul, zero_smul, Finset.sum_ite_mem,
              Finset.inter_eq_right.mpr hsneg_sub]
          dsimp only [f_h]
          rw [h1, plInterp_convex_comb hh g hsK (fun u _ => by split_ifs <;> positivity)
            (by rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsneg_sub]; simp [hcard_neg.ne'])]
          simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsneg_sub]
          rw [← Finset.mul_sum]
          exact mul_neg_of_pos_of_neg (inv_pos.mpr hcard_neg)
            (Finset.sum_neg (fun u hu => (Finset.mem_filter.mp hu).2) hsneg_ne)
        have hf_vpos : 0 < f_h vpos := by
          have h1 : vpos = ∑ u ∈ s, (if u ∈ spos then (spos.card : ℝ)⁻¹ else 0) • lat h u := by
            simp only [vpos, Finset.smul_sum, ite_smul, zero_smul, Finset.sum_ite_mem,
              Finset.inter_eq_right.mpr hspos_sub]
          dsimp only [f_h]
          rw [h1, plInterp_convex_comb hh g hsK (fun u _ => by split_ifs <;> positivity)
            (by rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hspos_sub]; simp [hcard_pos.ne'])]
          simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hspos_sub]
          rw [← Finset.mul_sum]
          exact mul_pos (inv_pos.mpr hcard_pos)
            (Finset.sum_pos (fun u hu => (Finset.mem_filter.mp hu).2) hspos_ne)
        let lam := (-f_h vneg) / (f_h vpos - f_h vneg)
        have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
        have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        let lam' := lam / 2
        have hlam'0 : 0 < lam' := half_pos hlam0
        have hlam'1 : lam' < 1 := by show lam / 2 < 1; linarith
        let w : (Fin (n + 1) → ℤ) → ℝ := fun u =>
          if u ∈ sneg then (1 - lam') / sneg.card else lam' / spos.card
        let x := ∑ u ∈ s, w u • lat h u
        have hw_pos : ∀ u ∈ s, 0 < w u := fun u _ => by
          dsimp only [w]; split_ifs <;> exact div_pos (by linarith) (by assumption)
        have hw_sum : ∑ u ∈ s, w u = 1 := by
          rw [← hunion, Finset.sum_union hdisj]
          have h1 : ∑ u ∈ sneg, w u = 1 - lam' := by
            have : ∀ u ∈ sneg, w u = (1 - lam') / sneg.card := fun u hu => if_pos hu
            rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
            field_simp
          have h2 : ∑ u ∈ spos, w u = lam' := by
            have : ∀ u ∈ spos, w u = lam' / spos.card := fun u hu => if_neg (Finset.disjoint_right.mp hdisj hu)
            rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
            field_simp
          linarith
        have hxS : x ∈ S s := lat_weights_mem_convexHull h s w (fun u hu => (hw_pos u hu).le) hw_sum
        have hfx_lt : f_h x < 0 := by
          rw [show x = (1 - lam') • vneg + lam' • vpos by
            dsimp only [x, vneg, vpos]
            rw [← hunion, Finset.sum_union hdisj]
            simp_rw [Finset.smul_sum]
            congr 1
            · apply Finset.sum_congr rfl; intro u hu; simp only [w, if_pos hu, smul_smul, div_eq_mul_inv]
            · apply Finset.sum_congr rfl; intro u hu; simp only [w, if_neg (Finset.disjoint_right.mp hdisj hu), smul_smul, div_eq_mul_inv]]
          have hvneg_S : vneg ∈ S s := by
            have h1 : vneg = ∑ u ∈ s, (if u ∈ sneg then (sneg.card : ℝ)⁻¹ else 0) • lat h u := by
              simp only [vneg, Finset.smul_sum, ite_smul, zero_smul, Finset.sum_ite_mem,
                Finset.inter_eq_right.mpr hsneg_sub]
            rw [h1]
            exact lat_weights_mem_convexHull h s _ (fun u _ => by split_ifs <;> positivity)
              (by rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsneg_sub]; simp [hcard_neg.ne'])
          have hvpos_S : vpos ∈ S s := by
            have h1 : vpos = ∑ u ∈ s, (if u ∈ spos then (spos.card : ℝ)⁻¹ else 0) • lat h u := by
              simp only [vpos, Finset.smul_sum, ite_smul, zero_smul, Finset.sum_ite_mem,
                Finset.inter_eq_right.mpr hspos_sub]
            rw [h1]
            exact lat_weights_mem_convexHull h s _ (fun u _ => by split_ifs <;> positivity)
              (by rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hspos_sub]; simp [hcard_pos.ne'])
          rw [hf_h_aff s hsT vneg vpos (1 - lam') lam' hvneg_S hvpos_S (by linarith) hlam'0.le (by ring)]
          have hden : f_h vpos - f_h vneg ≠ 0 := by linarith
          have hlam_mul : lam * (f_h vpos - f_h vneg) = -f_h vneg := div_mul_cancel₀ _ hden
          have hlam_eq : (1 - lam) * f_h vneg + lam * f_h vpos = 0 := by linarith
          show (1 - lam / 2) * f_h vneg + lam / 2 * f_h vpos < 0
          linarith
        exact ⟨x, (hiff x (by rw [hCP]; exact ⟨hxS, hfx_lt.le⟩)).mpr ⟨⟨w, hw_pos, hw_sum, rfl⟩, hfx_lt⟩⟩
      · -- spos is empty, so all vertices have g < 0
        rw [Finset.not_nonempty_iff_eq_empty] at hspos_ne
        have hs_eq : sneg = s := by rw [← hunion, hspos_ne, Finset.union_empty]
        have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hsK.1.card_pos
        let w : (Fin (n + 1) → ℤ) → ℝ := fun _ => (s.card : ℝ)⁻¹
        let x := ∑ u ∈ s, w u • lat h u
        have hw_sum : ∑ u ∈ s, w u = 1 := by simp [w, hcard.ne']
        have hxS : x ∈ S s := by
          rw [Finset.mem_convexHull']
          refine ⟨fun _ => (s.card : ℝ)⁻¹, fun _ _ => inv_nonneg.mpr hcard.le, ?_, ?_⟩
          · rw [Finset.sum_image (fun a _ b _ hab => lat_injective hh hab)]; exact hw_sum
          · rw [Finset.sum_image (fun a _ b _ hab => lat_injective hh hab)]
        have hfx_lt : f_h x < 0 := by
          dsimp only [x, f_h]
          rw [plInterp_convex_comb hh g hsK (fun _ _ => inv_nonneg.mpr hcard.le) hw_sum, ← Finset.mul_sum]
          exact mul_neg_of_pos_of_neg (inv_pos.mpr hcard)
            (Finset.sum_neg (fun u hu => by
              have hu' : u ∈ sneg := hs_eq.symm ▸ hu
              exact (Finset.mem_filter.mp hu').2) hsK.1)
        exact ⟨x, (hiff x (by rw [hCP]; exact ⟨hxS, hfx_lt.le⟩)).mpr ⟨⟨w, fun _ _ => inv_pos.mpr hcard, hw_sum, rfl⟩, hfx_lt⟩⟩
    · -- C = Q s: both sneg and spos must be nonempty!
      have hsneg_ne : sneg.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        obtain ⟨x, hxC⟩ := ((h𝒞_mem C).mp hC).1
        rw [hCQ] at hxC
        obtain ⟨hxS, hfx⟩ := hxC
        rw [Finset.mem_convexHull'] at hxS
        obtain ⟨w, hw0, hw1, hxe⟩ := hxS
        have hux_pos : ∀ u ∈ s, 0 < g (lat h u) := fun u hu => by
          have : u ∈ sneg ∪ spos := hunion.symm ▸ hu
          rw [hemp, Finset.empty_union] at this
          exact (Finset.mem_filter.mp this).2
        have hfx_eq : f_h x = ∑ u ∈ s, w (lat h u) * g (lat h u) := by
          rw [← hxe, Finset.sum_image (fun a _ b _ hab => lat_injective hh hab)]
          exact plInterp_convex_comb hh g hsK (fun u hu => hw0 _ (Finset.mem_image_of_mem _ hu))
            (by rw [← hw1, Finset.sum_image (fun a _ b _ hab => lat_injective hh hab)])
        have hpos : 0 < ∑ u ∈ s, w (lat h u) * g (lat h u) := by
          have hex : ∃ u ∈ s, 0 < w (lat h u) := by
            by_contra hall; push_neg at hall
            have : ∑ u ∈ s, w (lat h u) = 0 := Finset.sum_eq_zero fun u hu =>
              le_antisymm (hall u hu) (hw0 _ (Finset.mem_image_of_mem _ hu))
            rw [← Finset.sum_image (fun a _ b _ hab => lat_injective hh hab)] at this; linarith
          obtain ⟨u₀, hu₀, hwu₀⟩ := hex
          exact lt_of_lt_of_le (mul_pos hwu₀ (hux_pos u₀ hu₀))
            (Finset.single_le_sum (fun u hu => mul_nonneg (hw0 _ (Finset.mem_image_of_mem _ hu)) (hux_pos u hu).le) hu₀)
        linarith [show f_h x = 0 from hfx]
      have hspos_ne : spos.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        obtain ⟨x, hxC⟩ := ((h𝒞_mem C).mp hC).1
        rw [hCQ] at hxC
        obtain ⟨hxS, hfx⟩ := hxC
        rw [Finset.mem_convexHull'] at hxS
        obtain ⟨w, hw0, hw1, hxe⟩ := hxS
        have hux_neg : ∀ u ∈ s, g (lat h u) < 0 := fun u hu => by
          have : u ∈ sneg ∪ spos := hunion.symm ▸ hu
          rw [hemp, Finset.union_empty] at this
          exact (Finset.mem_filter.mp this).2
        have hfx_eq : f_h x = ∑ u ∈ s, w (lat h u) * g (lat h u) := by
          rw [← hxe, Finset.sum_image (fun a _ b _ hab => lat_injective hh hab)]
          exact plInterp_convex_comb hh g hsK (fun u hu => hw0 _ (Finset.mem_image_of_mem _ hu))
            (by rw [← hw1, Finset.sum_image (fun a _ b _ hab => lat_injective hh hab)])
        have hneg : ∑ u ∈ s, w (lat h u) * g (lat h u) < 0 := by
          have hex : ∃ u ∈ s, 0 < w (lat h u) := by
            by_contra hall; push_neg at hall
            have : ∑ u ∈ s, w (lat h u) = 0 := Finset.sum_eq_zero fun u hu =>
              le_antisymm (hall u hu) (hw0 _ (Finset.mem_image_of_mem _ hu))
            rw [← Finset.sum_image (fun a _ b _ hab => lat_injective hh hab)] at this; linarith
          obtain ⟨u₀, hu₀, hwu₀⟩ := hex
          have hle : ∑ u ∈ s, w (lat h u) * g (lat h u) ≤ w (lat h u₀) * g (lat h u₀) := by
            have := Finset.add_sum_erase s (fun u => w (lat h u) * g (lat h u)) hu₀
            have hrest : ∑ u ∈ s.erase u₀, w (lat h u) * g (lat h u) ≤ 0 :=
              Finset.sum_nonpos fun u hu => mul_nonpos_of_nonneg_of_nonpos
                (hw0 _ (Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hu)))
                (hux_neg u (Finset.mem_of_mem_erase hu)).le
            linarith
          exact lt_of_le_of_lt hle (mul_neg_of_pos_of_neg hwu₀ (hux_neg u₀ hu₀))
        linarith [show f_h x = 0 from hfx]
      let vneg : E := (sneg.card : ℝ)⁻¹ • ∑ u ∈ sneg, lat h u
      let vpos : E := (spos.card : ℝ)⁻¹ • ∑ u ∈ spos, lat h u
      have hcard_neg : (0 : ℝ) < sneg.card := Nat.cast_pos.mpr hsneg_ne.card_pos
      have hcard_pos : (0 : ℝ) < spos.card := Nat.cast_pos.mpr hspos_ne.card_pos
      have hsneg_sub : sneg ⊆ s := Finset.filter_subset _ _
      have hspos_sub : spos ⊆ s := Finset.filter_subset _ _
      have hf_vneg : f_h vneg < 0 := by
        have h1 : vneg = ∑ u ∈ s, (if u ∈ sneg then (sneg.card : ℝ)⁻¹ else 0) • lat h u := by
          simp only [vneg, Finset.smul_sum, ite_smul, zero_smul, Finset.sum_ite_mem,
            Finset.inter_eq_right.mpr hsneg_sub]
        dsimp only [f_h]
        rw [h1, plInterp_convex_comb hh g hsK (fun u _ => by split_ifs <;> positivity)
          (by rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsneg_sub]; simp [hcard_neg.ne'])]
        simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsneg_sub]
        rw [← Finset.mul_sum]
        exact mul_neg_of_pos_of_neg (inv_pos.mpr hcard_neg)
          (Finset.sum_neg (fun u hu => (Finset.mem_filter.mp hu).2) hsneg_ne)
      have hf_vpos : 0 < f_h vpos := by
        have h1 : vpos = ∑ u ∈ s, (if u ∈ spos then (spos.card : ℝ)⁻¹ else 0) • lat h u := by
          simp only [vpos, Finset.smul_sum, ite_smul, zero_smul, Finset.sum_ite_mem,
            Finset.inter_eq_right.mpr hspos_sub]
        dsimp only [f_h]
        rw [h1, plInterp_convex_comb hh g hsK (fun u _ => by split_ifs <;> positivity)
          (by rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hspos_sub]; simp [hcard_pos.ne'])]
        simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hspos_sub]
        rw [← Finset.mul_sum]
        exact mul_pos (inv_pos.mpr hcard_pos)
          (Finset.sum_pos (fun u hu => (Finset.mem_filter.mp hu).2) hspos_ne)
      let lam := (-f_h vneg) / (f_h vpos - f_h vneg)
      have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
      have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      let w : (Fin (n + 1) → ℤ) → ℝ := fun u =>
        if u ∈ sneg then (1 - lam) / sneg.card else lam / spos.card
      let x := ∑ u ∈ s, w u • lat h u
      have hw_pos : ∀ u ∈ s, 0 < w u := fun u _ => by
        dsimp only [w]; split_ifs <;> exact div_pos (by linarith) (by assumption)
      have hw_sum : ∑ u ∈ s, w u = 1 := by
        rw [← hunion, Finset.sum_union hdisj]
        have h1 : ∑ u ∈ sneg, w u = 1 - lam := by
          have : ∀ u ∈ sneg, w u = (1 - lam) / sneg.card := fun u hu => if_pos hu
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_neg.ne']
        have h2 : ∑ u ∈ spos, w u = lam := by
          have : ∀ u ∈ spos, w u = lam / spos.card := fun u hu => if_neg (Finset.disjoint_right.mp hdisj hu)
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
        linarith
      have hxS : x ∈ S s := by
        rw [Finset.mem_convexHull']
        let w' : E → ℝ := fun p => if hp : ∃ u ∈ s, lat h u = p then w (Classical.choose hp) else 0
        have hw'_lat : ∀ u ∈ s, w' (lat h u) = w u := fun u hu => by
          have hex : ∃ u' ∈ s, lat h u' = lat h u := ⟨u, hu, rfl⟩
          simp only [w', dif_pos hex]; rw [lat_injective hh (Classical.choose_spec hex).2]
        refine ⟨w', fun p hp => by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp; rw [hw'_lat u hu]; exact (hw_pos u hu).le,
          by rw [Finset.sum_image (fun a _ b _ hab => lat_injective hh hab), Finset.sum_congr rfl hw'_lat]; exact hw_sum,
          by rw [Finset.sum_image (fun a _ b _ hab => lat_injective hh hab)]; exact Finset.sum_congr rfl fun u hu => by rw [hw'_lat u hu]⟩
      have hfx_eq0 : f_h x = 0 := by
        dsimp only [x, f_h]
        rw [plInterp_convex_comb hh g hsK (fun u hu => (hw_pos u hu).le) hw_sum, ← hunion, Finset.sum_union hdisj]
        have h1 : ∑ u ∈ sneg, w u * g (lat h u) = (1 - lam) * f_h vneg := by
          have hvneg_eq : f_h vneg = (sneg.card : ℝ)⁻¹ * ∑ u ∈ sneg, g (lat h u) := by
            have h' : vneg = ∑ u ∈ s, (if u ∈ sneg then (sneg.card : ℝ)⁻¹ else 0) • lat h u := by
              simp only [vneg, Finset.smul_sum, ite_smul, zero_smul, Finset.sum_ite_mem,
                Finset.inter_eq_right.mpr hsneg_sub]
            dsimp only [f_h]
            rw [h', plInterp_convex_comb hh g hsK (fun u _ => by split_ifs <;> positivity)
              (by rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsneg_sub]; simp [hcard_neg.ne'])]
            simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsneg_sub, ← Finset.mul_sum]
          rw [hvneg_eq, ← mul_assoc, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro u hu; simp only [w, if_pos hu, div_eq_mul_inv]
        have h2 : ∑ u ∈ spos, w u * g (lat h u) = lam * f_h vpos := by
          have hvpos_eq : f_h vpos = (spos.card : ℝ)⁻¹ * ∑ u ∈ spos, g (lat h u) := by
            have h' : vpos = ∑ u ∈ s, (if u ∈ spos then (spos.card : ℝ)⁻¹ else 0) • lat h u := by
              simp only [vpos, Finset.smul_sum, ite_smul, zero_smul, Finset.sum_ite_mem,
                Finset.inter_eq_right.mpr hspos_sub]
            dsimp only [f_h]
            rw [h', plInterp_convex_comb hh g hsK (fun u _ => by split_ifs <;> positivity)
              (by rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hspos_sub]; simp [hcard_pos.ne'])]
            simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hspos_sub, ← Finset.mul_sum]
          rw [hvpos_eq, ← mul_assoc, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro u hu; simp only [w, if_neg (Finset.disjoint_right.mp hdisj hu), div_eq_mul_inv]
        rw [h1, h2]; dsimp only [lam]; field_simp [show f_h vpos - f_h vneg ≠ 0 by linarith]; ring
      exact ⟨x, (hiff x (by rw [hCQ]; exact ⟨hxS, hfx_eq0⟩)).mpr ⟨w, hw_pos, hw_sum, rfl⟩⟩
  -- Property (B): convex combination of cellInt and C stays in cellInt
  have hcellInt_comb : ∀ C ∈ 𝒞, ∀ x ∈ cellInt C, ∀ y ∈ C, ∀ t : ℝ, 0 < t → t ≤ 1 →
      t • x + (1 - t) • y ∈ cellInt C := by
    intro C hC x hx y hy t ht ht1
    obtain ⟨s, hsT, hchar⟩ := hcell_char C hC
    have hcomb_in : t • x + (1 - t) • y ∈ C := h𝒞_convex C hC hx.1 hy ht.le (by linarith) (by ring)
    have hcomb_pos : ∀ (wx wy : (Fin (n + 1) → ℤ) → ℝ),
        (∀ u ∈ s, 0 < wx u) → ∑ u ∈ s, wx u = 1 → ∑ u ∈ s, wx u • lat h u = x →
        (∀ u ∈ s, 0 ≤ wy u) → ∑ u ∈ s, wy u = 1 → ∑ u ∈ s, wy u • lat h u = y →
        ∃ w : (Fin (n + 1) → ℤ) → ℝ, (∀ u ∈ s, 0 < w u) ∧ ∑ u ∈ s, w u = 1 ∧ ∑ u ∈ s, w u • lat h u = t • x + (1 - t) • y := by
      intro wx wy hwx0 hwx1 hxe hwy0 hwy1 hye
      refine ⟨fun u => t * wx u + (1 - t) * wy u,
        fun u hu => add_pos_of_pos_of_nonneg (mul_pos ht (hwx0 u hu)) (mul_nonneg (by linarith) (hwy0 u hu)), ?_, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hwx1, hwy1]; ring
      · rw [← hxe, ← hye, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _; rw [add_smul, smul_smul, smul_smul]
    rcases hchar with ⟨hCP, hiff⟩ | ⟨hCQ, hiff⟩
    · obtain ⟨⟨wx, hwx0, hwx1, hxe⟩, hfx⟩ := (hiff x hx.1).mp hx
      have hyS : y ∈ S s := by rw [hCP] at hy; exact hy.1
      rw [Finset.mem_convexHull'] at hyS
      obtain ⟨wy', hwy'0, hwy'1, hye'⟩ := hyS
      have hwy1 : ∑ u ∈ s, wy' (lat h u) = 1 := by
        rw [← hwy'1, Finset.sum_image (fun a _ b _ hab => lat_injective hh hab)]
      have hye : ∑ u ∈ s, wy' (lat h u) • lat h u = y := by
        rw [← hye', Finset.sum_image (fun a _ b _ hab => lat_injective hh hab)]
      rw [hiff _ hcomb_in]
      refine ⟨hcomb_pos wx (fun u => wy' (lat h u)) hwx0 hwx1 hxe (fun u hu => hwy'0 _ (Finset.mem_image_of_mem _ hu)) hwy1 hye, ?_⟩
      rw [hf_h_aff s hsT x y t (1 - t) (by rw [hCP] at hx; exact hx.1.1) (by rw [hCP] at hy; exact hy.1) ht.le (by linarith) (by ring)]
      have hy_le : f_h y ≤ 0 := by rw [hCP] at hy; exact hy.2
      nlinarith
    · obtain ⟨wx, hwx0, hwx1, hxe⟩ := (hiff x hx.1).mp hx
      have hyS : y ∈ S s := by rw [hCQ] at hy; exact hy.1
      rw [Finset.mem_convexHull'] at hyS
      obtain ⟨wy', hwy'0, hwy'1, hye'⟩ := hyS
      have hwy1 : ∑ u ∈ s, wy' (lat h u) = 1 := by
        rw [← hwy'1, Finset.sum_image (fun a _ b _ hab => lat_injective hh hab)]
      have hye : ∑ u ∈ s, wy' (lat h u) • lat h u = y := by
        rw [← hye', Finset.sum_image (fun a _ b _ hab => lat_injective hh hab)]
      rw [hiff _ hcomb_in]
      exact hcomb_pos wx (fun u => wy' (lat h u)) hwx0 hwx1 hxe (fun u hu => hwy'0 _ (Finset.mem_image_of_mem _ hu)) hwy1 hye
  -- Property (C): ray from b ∈ cellInt C through x ∈ cellInt C (x ≠ b) exits C at a proper face
  have hcellInt_push : ∀ C ∈ 𝒞, ∀ b ∈ cellInt C, ∀ x ∈ cellInt C,
      ∃ r : ℝ, r > 1 ∧ b + r • (x - b) ∈ C := by
    intro C hC b hb x hx
    obtain ⟨s, hsT, hchar⟩ := hcell_char C hC
    have hsK : IsKuhnChain s := (Finset.mem_filter.mp hsT).2
    have hpush_S : ∀ (wb wx : (Fin (n + 1) → ℤ) → ℝ),
        (∀ u ∈ s, 0 < wb u) → ∑ u ∈ s, wb u = 1 → ∑ u ∈ s, wb u • lat h u = b →
        (∀ u ∈ s, 0 < wx u) → ∑ u ∈ s, wx u = 1 → ∑ u ∈ s, wx u • lat h u = x →
        ∃ ε > 0, ∀ t ∈ Icc (1 : ℝ) (1 + ε),
          (∀ u ∈ s, 0 < (1 - t) * wb u + t * wx u) ∧
          ∑ u ∈ s, ((1 - t) * wb u + t * wx u) = 1 ∧
          ∑ u ∈ s, ((1 - t) * wb u + t * wx u) • lat h u = b + t • (x - b) := by
      intro wb wx hwb0 hwb1 hbe hwx0 hwx1 hxe
      let wmin := s.inf' hsK.1 wx
      have hwmin : 0 < wmin := (Finset.lt_inf'_iff hsK.1).mpr hwx0
      let ε := wmin / 2
      refine ⟨ε, half_pos hwmin, fun t ht => ?_⟩
      refine ⟨fun u hu => ?_, ?_, ?_⟩
      · have h1 : wmin ≤ wx u := Finset.inf'_le wx hu
        have h2 : wb u ≤ 1 := (Finset.single_le_sum (fun v hv => (hwb0 v hv).le) hu).trans hwb1.le
        have h3 : 0 ≤ t - 1 := by linarith [ht.1]
        have h4 : t - 1 ≤ ε := by linarith [ht.2]
        dsimp only [ε] at h4
        nlinarith [hwb0 u hu, hwx0 u hu]
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hwb1, hwx1]; ring
      · simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hbe, hxe]
        module
    rcases hchar with ⟨hCP, hiff⟩ | ⟨hCQ, hiff⟩
    · obtain ⟨⟨wb, hwb0, hwb1, hbe⟩, hfb⟩ := (hiff b hb.1).mp hb
      obtain ⟨⟨wx, hwx0, hwx1, hxe⟩, hfx⟩ := (hiff x hx.1).mp hx
      obtain ⟨ε₁, hε₁, hstep⟩ := hpush_S wb wx hwb0 hwb1 hbe hwx0 hwx1 hxe
      let ε₂ := min ε₁ (if hdiff : f_h x - f_h b > 0 then (-f_h x) / (2 * (f_h x - f_h b)) else 1)
      have hε₂ : 0 < ε₂ := by
        apply lt_min hε₁
        split_ifs with hdiff
        · exact div_pos (by linarith) (by linarith)
        · exact one_pos
      let r := 1 + ε₂
      refine ⟨r, by dsimp only [r]; linarith, ?_⟩
      obtain ⟨hrpos, hrsum, hreq⟩ := hstep r ⟨by dsimp only [r]; linarith, by
        dsimp only [r, ε₂]
        linarith [min_le_left ε₁ (if hdiff : f_h x - f_h b > 0 then (-f_h x) / (2 * (f_h x - f_h b)) else 1)]⟩
      rw [hCP]
      refine ⟨?_, ?_⟩
      · rw [← hreq, Finset.mem_convexHull']
        let w' : E → ℝ := fun p => if hp : ∃ u ∈ s, lat h u = p then (1 - r) * wb (Classical.choose hp) + r * wx (Classical.choose hp) else 0
        have hw'_lat : ∀ u ∈ s, w' (lat h u) = (1 - r) * wb u + r * wx u := fun u hu => by
          have hex : ∃ u' ∈ s, lat h u' = lat h u := ⟨u, hu, rfl⟩
          simp only [w', dif_pos hex]; rw [lat_injective hh (Classical.choose_spec hex).2]
        refine ⟨w', fun p hp => by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp; rw [hw'_lat u hu]; exact (hrpos u hu).le,
          by rw [Finset.sum_image (fun a _ b _ hab => lat_injective hh hab), Finset.sum_congr rfl hw'_lat]; exact hrsum,
          by rw [Finset.sum_image (fun a _ b _ hab => lat_injective hh hab)]; exact Finset.sum_congr rfl fun u hu => by rw [hw'_lat u hu]⟩
      · change plInterp h hh g (b + r • (x - b)) ≤ 0
        rw [← hreq, plInterp_convex_comb hh g hsK (fun u hu => (hrpos u hu).le) hrsum]
        have hfb_eq : f_h b = ∑ u ∈ s, wb u * g (lat h u) := by
          rw [← hbe]; exact plInterp_convex_comb hh g hsK (fun u hu => (hwb0 u hu).le) hwb1
        have hfx_eq : f_h x = ∑ u ∈ s, wx u * g (lat h u) := by
          rw [← hxe]; exact plInterp_convex_comb hh g hsK (fun u hu => (hwx0 u hu).le) hwx1
        have hval : ∑ u ∈ s, ((1 - r) * wb u + r * wx u) * g (lat h u) = (1 - r) * f_h b + r * f_h x := by
          simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hfb_eq, hfx_eq]
        rw [hval]
        have hrew : (1 - r) * f_h b + r * f_h x = f_h x + ε₂ * (f_h x - f_h b) := by dsimp only [r]; ring
        rw [hrew]
        by_cases hdiff : f_h x - f_h b > 0
        · have hle : ε₂ ≤ (-f_h x) / (2 * (f_h x - f_h b)) := by
            have := min_le_right ε₁ (if hdiff : f_h x - f_h b > 0 then (-f_h x) / (2 * (f_h x - f_h b)) else 1)
            exact this.trans (le_of_eq (dif_pos hdiff))
          have h1 : ε₂ * (f_h x - f_h b) ≤ (-f_h x) / 2 := by
            have := mul_le_mul_of_nonneg_right hle hdiff.le
            have hsimp : (-f_h x) / (2 * (f_h x - f_h b)) * (f_h x - f_h b) = (-f_h x) / 2 := by
              field_simp [hdiff.ne']
            linarith
          linarith
        · push_neg at hdiff; nlinarith
    · obtain ⟨wb, hwb0, hwb1, hbe⟩ := (hiff b hb.1).mp hb
      obtain ⟨wx, hwx0, hwx1, hxe⟩ := (hiff x hx.1).mp hx
      obtain ⟨ε₁, hε₁, hstep⟩ := hpush_S wb wx hwb0 hwb1 hbe hwx0 hwx1 hxe
      let r := 1 + ε₁
      refine ⟨r, by dsimp only [r]; linarith, ?_⟩
      obtain ⟨hrpos, hrsum, hreq⟩ := hstep r ⟨by dsimp only [r]; linarith, le_rfl⟩
      rw [hCQ]
      refine ⟨?_, ?_⟩
      · rw [← hreq, Finset.mem_convexHull']
        let w' : E → ℝ := fun p => if hp : ∃ u ∈ s, lat h u = p then (1 - r) * wb (Classical.choose hp) + r * wx (Classical.choose hp) else 0
        have hw'_lat : ∀ u ∈ s, w' (lat h u) = (1 - r) * wb u + r * wx u := fun u hu => by
          have hex : ∃ u' ∈ s, lat h u' = lat h u := ⟨u, hu, rfl⟩
          simp only [w', dif_pos hex]; rw [lat_injective hh (Classical.choose_spec hex).2]
        refine ⟨w', fun p hp => by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp; rw [hw'_lat u hu]; exact (hrpos u hu).le,
          by rw [Finset.sum_image (fun a _ b _ hab => lat_injective hh hab), Finset.sum_congr rfl hw'_lat]; exact hrsum,
          by rw [Finset.sum_image (fun a _ b _ hab => lat_injective hh hab)]; exact Finset.sum_congr rfl fun u hu => by rw [hw'_lat u hu]⟩
      · change plInterp h hh g (b + r • (x - b)) = 0
        rw [← hreq, plInterp_convex_comb hh g hsK (fun u hu => (hrpos u hu).le) hrsum]
        have hfb_eq : f_h b = ∑ u ∈ s, wb u * g (lat h u) := by
          rw [← hbe]; exact plInterp_convex_comb hh g hsK (fun u hu => (hwb0 u hu).le) hwb1
        have hfx_eq : f_h x = ∑ u ∈ s, wx u * g (lat h u) := by
          rw [← hxe]; exact plInterp_convex_comb hh g hsK (fun u hu => (hwx0 u hu).le) hwx1
        have hval : ∑ u ∈ s, ((1 - r) * wb u + r * wx u) * g (lat h u) = (1 - r) * f_h b + r * f_h x := by
          simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hfb_eq, hfx_eq]
        rw [hval, show f_h b = 0 from (hCQ ▸ hb.1).2, show f_h x = 0 from (hCQ ▸ hx.1).2]
        ring
  -- Choose barycenter b(C) ∈ cellInt C for each C ∈ 𝒞
  let b : Set E → E := fun C =>
    if hC : C ∈ 𝒞 then (hcellInt_ne C hC).some else 0
  have hb_mem : ∀ C ∈ 𝒞, b C ∈ cellInt C := fun C hC => by
    simp only [b, dif_pos hC]; exact (hcellInt_ne C hC).some_mem
  have hb_inj : Set.InjOn b 𝒞 := by
    intro C₁ hC₁ C₂ hC₂ heq
    have h1 := hb_mem C₁ hC₁
    have h2 := hb_mem C₂ hC₂
    rw [← heq] at h2
    have hfx : f_h (b C₁) ≤ 0 := by
      have : b C₁ ∈ ⋃ C ∈ 𝒞, C := mem_iUnion₂.mpr ⟨C₁, hC₁, h1.1⟩
      rwa [h𝒞_union] at this
    obtain ⟨C, _, huniq⟩ := hcell_min (b C₁) hfx
    exact (huniq C₁ ⟨hC₁, h1⟩).trans (huniq C₂ ⟨hC₂, h2⟩).symm
  -- Chains of cells in 𝒞
  let IsCellChain (ch : Finset (Set E)) : Prop :=
    ch.Nonempty ∧ (∀ C ∈ ch, C ∈ 𝒞) ∧ ∀ C₁ ∈ ch, ∀ C₂ ∈ ch, C₁ ⊆ C₂ ∨ C₂ ⊆ C₁
  have hchain_max : ∀ ch, IsCellChain ch → ∃ C_max ∈ ch, ∀ C ∈ ch, C ⊆ C_max :=
    fun ch hch => set_chain_exists_max ch hch.1 hch.2.2
  -- Existence of strictly positive chain representation for every x with f_h x ≤ 0
  have hbary_exists : ∀ (k : ℕ) (C : Set E), C ∈ 𝒞 → (𝒞_fin.filter (fun D => D ⊆ C)).card = k →
      ∀ x ∈ cellInt C, ∃ (ch : Finset (Set E)) (w : Set E → ℝ),
        IsCellChain ch ∧ (∀ D ∈ ch, D ⊆ C) ∧ (∀ D ∈ ch, 0 < w D) ∧
        ∑ D ∈ ch, w D = 1 ∧ ∑ D ∈ ch, w D • b D = x := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro C hC hcard x hx
      by_cases hxb : x = b C
      · refine ⟨{C}, fun _ => 1, ⟨⟨C, Finset.mem_singleton_self C⟩,
          fun D hD => by rw [Finset.mem_singleton.mp hD]; exact hC,
          fun D₁ h1 D₂ h2 => by rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]; left; exact Subset.rfl⟩,
          fun D hD => by rw [Finset.mem_singleton.mp hD], fun _ _ => one_pos, by simp, by simp [hxb]⟩
      · -- Ray exit from b C through x
        let R_set : Set ℝ := {t : ℝ | 1 ≤ t ∧ b C + t • (x - b C) ∈ C}
        have hR_ne : R_set.Nonempty := ⟨1, le_rfl, by simpa using hx.1⟩
        have hR_bdd : BddAbove R_set := by
          obtain ⟨M, hM⟩ := (h𝒞_compact C hC).isBounded.subset_closedBall (b C)
          have hxb_pos : 0 < ‖x - b C‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxb)
          refine ⟨max 1 (M / ‖x - b C‖), fun t ht => ?_⟩
          have h1 := hM ht.2
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by linarith [ht.1])] at h1
          exact le_trans ((le_div_iff₀ hxb_pos).mpr h1) (le_max_right _ _)
        let t_star := sSup R_set
        have ht_gt : 1 < t_star := by
          obtain ⟨r, hr, hrC⟩ := hcellInt_push C hC (b C) (hb_mem C hC) x hx
          exact lt_of_lt_of_le hr (le_csSup hR_bdd ⟨hr.le, hrC⟩)
        have hR_closed : IsClosed R_set :=
          isClosed_Ici.inter ((h𝒞_compact C hC).isClosed.preimage (by fun_prop))
        have ht_mem : t_star ∈ R_set := hR_closed.csSup_mem hR_ne hR_bdd
        set x' := b C + t_star • (x - b C)
        have hx'_not_int : x' ∉ cellInt C := by
          intro hx'int
          obtain ⟨r, hr, hrC⟩ := hcellInt_push C hC (b C) (hb_mem C hC) x' hx'int
          have heq : b C + r • (x' - b C) = b C + (r * t_star) • (x - b C) := by
            dsimp only [x']; module
          rw [heq] at hrC
          have h1 : 1 ≤ r * t_star := by nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr ht_gt)]
          have h2 : r * t_star ≤ t_star := le_csSup hR_bdd ⟨h1, hrC⟩
          nlinarith [mul_pos (sub_pos.mpr hr) (lt_trans one_pos ht_gt)]
        have hx'_in_proper : ∃ D ∈ 𝒞, D ⊂ C ∧ x' ∈ D := by
          have h1 : x' ∈ ⋃ D ∈ 𝒞_fin.filter (fun D => D ⊂ C), D := by
            by_contra hnot; exact hx'_not_int ⟨ht_mem.2, hnot⟩
          obtain ⟨D, hD, hx'D⟩ := mem_iUnion₂.mp h1
          exact ⟨D, (Finset.mem_filter.mp hD).1, (Finset.mem_filter.mp hD).2, hx'D⟩
        have hfx' : f_h x' ≤ 0 := by
          have : x' ∈ ⋃ C ∈ 𝒞, C := mem_iUnion₂.mpr ⟨C, hC, ht_mem.2⟩
          rwa [h𝒞_union] at this
        obtain ⟨D₀, ⟨hD₀C, hx'D₀⟩, _⟩ := hcell_min x' hfx'
        obtain ⟨D₁, hD₁C, hD₁sub, hx'D₁⟩ := hx'_in_proper
        have hD₀_sub_D₁ : D₀ ⊆ D₁ := by
          by_contra hnsub
          have hI : D₀ ∩ D₁ ∈ 𝒞 := h𝒞_inter D₀ hD₀C D₁ hD₁C ⟨x', hx'D₀.1, hx'D₁⟩
          have hssub : D₀ ∩ D₁ ⊂ D₀ := ssubset_iff_subset_ne.mpr
            ⟨inter_subset_left, fun heq => hnsub (heq ▸ inter_subset_right)⟩
          exact hx'D₀.2 (mem_iUnion₂.mpr ⟨D₀ ∩ D₁, Finset.mem_filter.mpr ⟨hI, hssub⟩, ⟨hx'D₀.1, hx'D₁⟩⟩)
        have hD₀_ssub : D₀ ⊂ C := lt_of_le_of_lt hD₀_sub_D₁ hD₁sub
        have hcard_lt : (𝒞_fin.filter (fun D => D ⊆ D₀)).card < k := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun D hD => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hD).1,
            (Finset.mem_filter.mp hD).2.trans hD₀_ssub.1⟩, fun heq => ?_⟩
          have hC_in : C ∈ 𝒞_fin.filter (fun D => D ⊆ C) := Finset.mem_filter.mpr ⟨hC, Subset.rfl⟩
          rw [← heq] at hC_in
          exact hD₀_ssub.2 (Finset.mem_filter.mp hC_in).2
        obtain ⟨ch', w', hch', hch'_sub, hw'_pos, hw'_sum, hcomb'⟩ := ih _ hcard_lt D₀ hD₀C rfl x' hx'D₀
        have hC_notMem : C ∉ ch' := fun h => hD₀_ssub.2 (hch'_sub C h)
        let α := 1 / t_star
        have hα0 : 0 < α := div_pos one_pos (by linarith)
        have hα1 : α < 1 := (div_lt_one (by linarith)).mpr ht_gt
        let w : Set E → ℝ := fun D => if D = C then 1 - α else α * w' D
        refine ⟨insert C ch', w, ?_, ?_, ?_, ?_, ?_⟩
        · refine ⟨⟨C, Finset.mem_insert_self C ch'⟩, fun D hD => ?_, fun D₁ h1 D₂ h2 => ?_⟩
          · rcases Finset.mem_insert.mp hD with rfl | hD'
            · exact hC
            · exact hch'.2.1 D hD'
          · rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
            · left; exact Subset.rfl
            · right; exact (hch'_sub D₂ h2').trans hD₀_ssub.1
            · left; exact (hch'_sub D₁ h1').trans hD₀_ssub.1
            · exact hch'.2.2 D₁ h1' D₂ h2'
        · intro D hD
          rcases Finset.mem_insert.mp hD with rfl | hD'
          · exact Subset.rfl
          · exact (hch'_sub D hD').trans hD₀_ssub.1
        · intro D hD
          rcases Finset.mem_insert.mp hD with rfl | hD'
          · simp [w]; linarith
          · have hne : D ≠ C := fun h => hC_notMem (h ▸ hD')
            simp only [w, if_neg hne]; exact mul_pos hα0 (hw'_pos D hD')
        · rw [Finset.sum_insert hC_notMem]
          simp only [w, ↓reduceIte]
          have h1 : ∑ D ∈ ch', (if D = C then 1 - α else α * w' D) = ∑ D ∈ ch', α * w' D :=
            Finset.sum_congr rfl fun D hD => if_neg fun h : D = C => hC_notMem (h ▸ hD)
          rw [h1, ← Finset.mul_sum, hw'_sum]; ring
        · rw [Finset.sum_insert hC_notMem]
          simp only [w, ↓reduceIte]
          have h1 : ∑ D ∈ ch', (if D = C then 1 - α else α * w' D) • b D = α • x' := by
            rw [← hcomb', Finset.smul_sum]
            apply Finset.sum_congr rfl; intro D hD
            rw [if_neg (fun h : D = C => hC_notMem (h ▸ hD)), mul_smul]
          rw [h1]
          dsimp only [x', α]
          have htne : t_star ≠ 0 := by linarith
          rw [smul_add, smul_smul, one_div_mul_cancel htne, one_smul]
          module
  -- Uniqueness of strictly positive chain representation
  have hbary_unique : ∀ (k : ℕ) (ch₁ ch₂ : Finset (Set E)) (w₁ w₂ : Set E → ℝ),
      ch₁.card = k →
      IsCellChain ch₁ → IsCellChain ch₂ →
      (∀ D ∈ ch₁, 0 < w₁ D) → (∀ D ∈ ch₂, 0 < w₂ D) →
      ∑ D ∈ ch₁, w₁ D = 1 → ∑ D ∈ ch₂, w₂ D = 1 →
      ∑ D ∈ ch₁, w₁ D • b D = ∑ D ∈ ch₂, w₂ D • b D →
      ch₁ = ch₂ ∧ ∀ D ∈ ch₁, w₁ D = w₂ D := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro ch₁ ch₂ w₁ w₂ hcard₁ hch₁ hch₂ hw₁ hw₂ hsum₁ hsum₂ hcomb
      obtain ⟨M₁, hM₁, hM₁max⟩ := hchain_max ch₁ hch₁
      obtain ⟨M₂, hM₂, hM₂max⟩ := hchain_max ch₂ hch₂
      -- Show x := ∑ ch₁ w₁ b ∈ cellInt M₁ and ∈ cellInt M₂
      have hmem_int : ∀ (ch : Finset (Set E)) (w : Set E → ℝ) (M : Set E),
          IsCellChain ch → M ∈ ch → (∀ D ∈ ch, D ⊆ M) →
          (∀ D ∈ ch, 0 < w D) → ∑ D ∈ ch, w D = 1 →
          ∑ D ∈ ch, w D • b D ∈ cellInt M := by
        intro ch w M hch hM hMmax hw hsum
        by_cases hsing : ch = {M}
        · subst hsing; simp only [Finset.sum_singleton] at hsum ⊢
          rw [hsum, one_smul]; exact hb_mem M (hch.2.1 M (Finset.mem_singleton_self M))
        · have her_ne : (ch.erase M).Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hemp
            rcases hemp with rfl | h
            · exact Finset.not_nonempty_empty hch.1
            · exact hsing h
          have h1m : 0 < 1 - w M := by
            have := Finset.add_sum_erase ch w hM
            have hpos : 0 < ∑ D ∈ ch.erase M, w D :=
              Finset.sum_pos (fun D hD => hw D (Finset.mem_of_mem_erase hD)) her_ne
            linarith
          let y := (1 - w M)⁻¹ • ∑ D ∈ ch.erase M, w D • b D
          have hyM : y ∈ M := by
            have hsum_er : ∑ D ∈ ch.erase M, (1 - w M)⁻¹ * w D = 1 := by
              rw [← Finset.mul_sum]
              have := Finset.add_sum_erase ch w hM
              rw [show ∑ D ∈ ch.erase M, w D = 1 - w M by linarith]
              exact inv_mul_cancel₀ h1m.ne'
            have hy_eq : y = ∑ D ∈ ch.erase M, ((1 - w M)⁻¹ * w D) • b D := by
              dsimp only [y]; rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro D _; rw [mul_smul]
            rw [hy_eq]
            exact (h𝒞_convex M (hch.2.1 M hM)).sum_mem
              (fun D hD => mul_nonneg (inv_nonneg.mpr h1m.le) (hw D (Finset.mem_of_mem_erase hD)).le)
              hsum_er
              (fun D hD => hMmax D (Finset.mem_of_mem_erase hD) (hb_mem D (hch.2.1 D (Finset.mem_of_mem_erase hD))).1)
          have hcomb_eq : ∑ D ∈ ch, w D • b D = w M • b M + (1 - w M) • y := by
            rw [← Finset.add_sum_erase _ _ hM]
            dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ h1m.ne', one_smul]
          rw [hcomb_eq]
          exact hcellInt_comb M (hch.2.1 M hM) (b M) (hb_mem M (hch.2.1 M hM)) y hyM (w M)
            (hw M hM) (by linarith)
      have hx₁ : ∑ D ∈ ch₁, w₁ D • b D ∈ cellInt M₁ := hmem_int ch₁ w₁ M₁ hch₁ hM₁ hM₁max hw₁ hsum₁
      have hx₂ : ∑ D ∈ ch₁, w₁ D • b D ∈ cellInt M₂ := hcomb ▸ hmem_int ch₂ w₂ M₂ hch₂ hM₂ hM₂max hw₂ hsum₂
      have hfx : f_h (∑ D ∈ ch₁, w₁ D • b D) ≤ 0 := by
        have : ∑ D ∈ ch₁, w₁ D • b D ∈ ⋃ C ∈ 𝒞, C := mem_iUnion₂.mpr ⟨M₁, hch₁.2.1 M₁ hM₁, hx₁.1⟩
        rwa [h𝒞_union] at this
      obtain ⟨C₀, _, huniq⟩ := hcell_min _ hfx
      have hM_eq : M₁ = M₂ := (huniq M₁ ⟨hch₁.2.1 M₁ hM₁, hx₁⟩).trans (huniq M₂ ⟨hch₂.2.1 M₂ hM₂, hx₂⟩).symm
      subst hM_eq
      -- Helper: if ch ≠ {M₁}, the tail y lies in a proper face of M₁, hence y ∉ cellInt M₁
      have htail_not_int : ∀ (ch : Finset (Set E)) (w : Set E → ℝ),
          IsCellChain ch → M₁ ∈ ch → (∀ D ∈ ch, D ⊆ M₁) → ch ≠ {M₁} →
          (∀ D ∈ ch, 0 < w D) → ∑ D ∈ ch, w D = 1 →
          (1 - w M₁)⁻¹ • ∑ D ∈ ch.erase M₁, w D • b D ∉ cellInt M₁ := by
        intro ch w hch hM hMmax hne hw hsum
        have her_ne : (ch.erase M₁).Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hemp
          rcases hemp with rfl | h
          · exact Finset.not_nonempty_empty hch.1
          · exact hne h
        have hch_er : IsCellChain (ch.erase M₁) :=
          ⟨her_ne, fun D hD => hch.2.1 D (Finset.mem_of_mem_erase hD),
           fun D₁ h1 D₂ h2 => hch.2.2 D₁ (Finset.mem_of_mem_erase h1) D₂ (Finset.mem_of_mem_erase h2)⟩
        obtain ⟨M', hM'er, hM'max⟩ := hchain_max (ch.erase M₁) hch_er
        have hM'ssub : M' ⊂ M₁ := ssubset_iff_subset_ne.mpr
          ⟨hMmax M' (Finset.mem_of_mem_erase hM'er), (Finset.mem_erase.mp hM'er).1⟩
        have h1m : 0 < 1 - w M₁ := by
          have := Finset.add_sum_erase ch w hM
          have hpos : 0 < ∑ D ∈ ch.erase M₁, w D :=
            Finset.sum_pos (fun D hD => hw D (Finset.mem_of_mem_erase hD)) her_ne
          linarith
        have hyM' : (1 - w M₁)⁻¹ • ∑ D ∈ ch.erase M₁, w D • b D ∈ M' := by
          have hsum_er : ∑ D ∈ ch.erase M₁, (1 - w M₁)⁻¹ * w D = 1 := by
            rw [← Finset.mul_sum]; have := Finset.add_sum_erase ch w hM
            rw [show ∑ D ∈ ch.erase M₁, w D = 1 - w M₁ by linarith]; exact inv_mul_cancel₀ h1m.ne'
          rw [show (1 - w M₁)⁻¹ • ∑ D ∈ ch.erase M₁, w D • b D =
              ∑ D ∈ ch.erase M₁, ((1 - w M₁)⁻¹ * w D) • b D by
            rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro D _; rw [mul_smul]]
          exact (h𝒞_convex M' (hch_er.2.1 M' hM'er)).sum_mem
            (fun D hD => mul_nonneg (inv_nonneg.mpr h1m.le) (hw D (Finset.mem_of_mem_erase hD)).le)
            hsum_er
            (fun D hD => hM'max D hD (hb_mem D (hch.2.1 D (Finset.mem_of_mem_erase hD))).1)
        intro hyint
        exact hyint.2 (mem_iUnion₂.mpr ⟨M', Finset.mem_filter.mpr ⟨hch_er.2.1 M' hM'er, hM'ssub⟩, hyM'⟩)
      by_cases hsing₁ : ch₁ = {M₁}
      · by_cases hsing₂ : ch₂ = {M₁}
        · subst hsing₁; subst hsing₂
          simp only [Finset.sum_singleton] at hsum₁ hsum₂
          exact ⟨rfl, fun D hD => by rw [Finset.mem_singleton.mp hD, hsum₁, hsum₂]⟩
        · -- Impossible: b M₁ = w₂ M₁ • b M₁ + (1 - w₂ M₁) • y₂ => y₂ = b M₁ ∈ cellInt M₁
          subst hsing₁
          simp only [Finset.sum_singleton] at hsum₁ hcomb
          rw [hsum₁, one_smul] at hcomb
          have h1m : 0 < 1 - w₂ M₁ := by
            have her_ne : (ch₂.erase M₁).Nonempty := by
              by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hemp
              rcases hemp with rfl | h
              · exact Finset.not_nonempty_empty hch₂.1
              · exact hsing₂ h
            have := Finset.add_sum_erase ch₂ w₂ hM₂
            linarith [Finset.sum_pos (fun D hD => hw₂ D (Finset.mem_of_mem_erase hD)) her_ne]
          have hy₂_eq : (1 - w₂ M₁)⁻¹ • ∑ D ∈ ch₂.erase M₁, w₂ D • b D = b M₁ := by
            rw [← Finset.add_sum_erase _ _ hM₂] at hcomb
            have hsub : ∑ D ∈ ch₂.erase M₁, w₂ D • b D = (1 - w₂ M₁) • b M₁ := by
              rw [sub_smul, one_smul, ← eq_sub_iff_add_eq'.mpr hcomb.symm]
            rw [hsub, smul_smul, inv_mul_cancel₀ h1m.ne', one_smul]
          exact absurd (hy₂_eq.symm ▸ hb_mem M₁ (hch₁.2.1 M₁ (Finset.mem_singleton_self M₁)))
            (htail_not_int ch₂ w₂ hch₂ hM₂ hM₂max hsing₂ hw₂ hsum₂)
      · by_cases hsing₂ : ch₂ = {M₁}
        · subst hsing₂
          simp only [Finset.sum_singleton] at hsum₂ hcomb
          rw [hsum₂, one_smul] at hcomb
          have h1m : 0 < 1 - w₁ M₁ := by
            have her_ne : (ch₁.erase M₁).Nonempty := by
              by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hemp
              rcases hemp with rfl | h
              · exact Finset.not_nonempty_empty hch₁.1
              · exact hsing₁ h
            have := Finset.add_sum_erase ch₁ w₁ hM₁
            linarith [Finset.sum_pos (fun D hD => hw₁ D (Finset.mem_of_mem_erase hD)) her_ne]
          have hy₁_eq : (1 - w₁ M₁)⁻¹ • ∑ D ∈ ch₁.erase M₁, w₁ D • b D = b M₁ := by
            rw [← Finset.add_sum_erase _ _ hM₁] at hcomb
            have hsub : ∑ D ∈ ch₁.erase M₁, w₁ D • b D = (1 - w₁ M₁) • b M₁ := by
              rw [sub_smul, one_smul, ← eq_sub_iff_add_eq'.mpr hcomb]
            rw [hsub, smul_smul, inv_mul_cancel₀ h1m.ne', one_smul]
          exact absurd (hy₁_eq.symm ▸ hb_mem M₁ (hch₁.2.1 M₁ hM₁))
            (htail_not_int ch₁ w₁ hch₁ hM₁ hM₁max hsing₁ hw₁ hsum₁)
        · -- Both non-singleton
          have her₁_ne : (ch₁.erase M₁).Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hemp
            rcases hemp with rfl | h
            · exact Finset.not_nonempty_empty hch₁.1
            · exact hsing₁ h
          have her₂_ne : (ch₂.erase M₁).Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hemp
            rcases hemp with rfl | h
            · exact Finset.not_nonempty_empty hch₂.1
            · exact hsing₂ h
          have h1m₁ : 0 < 1 - w₁ M₁ := by
            have := Finset.add_sum_erase ch₁ w₁ hM₁
            linarith [Finset.sum_pos (fun D hD => hw₁ D (Finset.mem_of_mem_erase hD)) her₁_ne]
          have h1m₂ : 0 < 1 - w₂ M₁ := by
            have := Finset.add_sum_erase ch₂ w₂ hM₂
            linarith [Finset.sum_pos (fun D hD => hw₂ D (Finset.mem_of_mem_erase hD)) her₂_ne]
          let y₁ := (1 - w₁ M₁)⁻¹ • ∑ D ∈ ch₁.erase M₁, w₁ D • b D
          let y₂ := (1 - w₂ M₁)⁻¹ • ∑ D ∈ ch₂.erase M₁, w₂ D • b D
          have hcomb' : w₁ M₁ • b M₁ + (1 - w₁ M₁) • y₁ = w₂ M₁ • b M₁ + (1 - w₂ M₁) • y₂ := by
            have e1 := Finset.add_sum_erase ch₁ (fun D => w₁ D • b D) hM₁
            have e2 := Finset.add_sum_erase ch₂ (fun D => w₂ D • b D) hM₂
            dsimp only [y₁, y₂]
            rw [smul_smul, mul_inv_cancel₀ h1m₁.ne', one_smul, smul_smul, mul_inv_cancel₀ h1m₂.ne', one_smul]
            exact (e1.trans hcomb).trans e2.symm
          have hy₁M : y₁ ∈ M₁ := by
            have hsum_er : ∑ D ∈ ch₁.erase M₁, (1 - w₁ M₁)⁻¹ * w₁ D = 1 := by
              rw [← Finset.mul_sum]; have := Finset.add_sum_erase ch₁ w₁ hM₁
              rw [show ∑ D ∈ ch₁.erase M₁, w₁ D = 1 - w₁ M₁ by linarith]; exact inv_mul_cancel₀ h1m₁.ne'
            rw [show y₁ = ∑ D ∈ ch₁.erase M₁, ((1 - w₁ M₁)⁻¹ * w₁ D) • b D by
              dsimp only [y₁]; rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro D _; rw [mul_smul]]
            exact (h𝒞_convex M₁ (hch₁.2.1 M₁ hM₁)).sum_mem
              (fun D hD => mul_nonneg (inv_nonneg.mpr h1m₁.le) (hw₁ D (Finset.mem_of_mem_erase hD)).le)
              hsum_er (fun D hD => hM₁max D (Finset.mem_of_mem_erase hD) (hb_mem D (hch₁.2.1 D (Finset.mem_of_mem_erase hD))).1)
          have hy₂M : y₂ ∈ M₁ := by
            have hsum_er : ∑ D ∈ ch₂.erase M₁, (1 - w₂ M₁)⁻¹ * w₂ D = 1 := by
              rw [← Finset.mul_sum]; have := Finset.add_sum_erase ch₂ w₂ hM₂
              rw [show ∑ D ∈ ch₂.erase M₁, w₂ D = 1 - w₂ M₁ by linarith]; exact inv_mul_cancel₀ h1m₂.ne'
            rw [show y₂ = ∑ D ∈ ch₂.erase M₁, ((1 - w₂ M₁)⁻¹ * w₂ D) • b D by
              dsimp only [y₂]; rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro D _; rw [mul_smul]]
            exact (h𝒞_convex M₁ (hch₂.2.1 M₁ hM₂)).sum_mem
              (fun D hD => mul_nonneg (inv_nonneg.mpr h1m₂.le) (hw₂ D (Finset.mem_of_mem_erase hD)).le)
              hsum_er (fun D hD => hM₂max D (Finset.mem_of_mem_erase hD) (hb_mem D (hch₂.2.1 D (Finset.mem_of_mem_erase hD))).1)
          have hwM_eq : w₁ M₁ = w₂ M₁ := by
            rcases lt_trichotomy (w₁ M₁) (w₂ M₁) with hlt | heq | hgt
            · -- w₁ M₁ < w₂ M₁ => y₁ is a strict convex comb of b M₁ and y₂, so y₁ ∈ cellInt M₁, contradiction!
              let t := (w₂ M₁ - w₁ M₁) / (1 - w₁ M₁)
              have ht0 : 0 < t := div_pos (by linarith) h1m₁
              have ht1 : t < 1 := (div_lt_one h1m₁).mpr (by linarith)
              have hy₁_comb : y₁ = t • b M₁ + (1 - t) • y₂ := by
                have h1 : (1 - w₁ M₁) • y₁ = (w₂ M₁ - w₁ M₁) • b M₁ + (1 - w₂ M₁) • y₂ := by
                  calc (1 - w₁ M₁) • y₁ = (w₁ M₁ • b M₁ + (1 - w₁ M₁) • y₁) - w₁ M₁ • b M₁ := by abel
                    _ = (w₂ M₁ • b M₁ + (1 - w₂ M₁) • y₂) - w₁ M₁ • b M₁ := by rw [hcomb']
                    _ = (w₂ M₁ - w₁ M₁) • b M₁ + (1 - w₂ M₁) • y₂ := by
                        rw [sub_smul (w₂ M₁) (w₁ M₁) (b M₁)]; abel
                have ht_eq : t = (1 - w₁ M₁)⁻¹ * (w₂ M₁ - w₁ M₁) := by
                  show (w₂ M₁ - w₁ M₁) / (1 - w₁ M₁) = _
                  rw [div_eq_inv_mul]
                have h1t_eq : 1 - t = (1 - w₁ M₁)⁻¹ * (1 - w₂ M₁) := by
                  rw [ht_eq]
                  have hc := inv_mul_cancel₀ h1m₁.ne'
                  linear_combination (-1 : ℝ) * hc
                calc y₁ = (1 - w₁ M₁)⁻¹ • ((1 - w₁ M₁) • y₁) := by
                      rw [smul_smul, inv_mul_cancel₀ h1m₁.ne', one_smul]
                  _ = (1 - w₁ M₁)⁻¹ • ((w₂ M₁ - w₁ M₁) • b M₁ + (1 - w₂ M₁) • y₂) := by rw [h1]
                  _ = t • b M₁ + (1 - t) • y₂ := by rw [smul_add, smul_smul, smul_smul, ← ht_eq, ← h1t_eq]
              have hy₁int : y₁ ∈ cellInt M₁ := by
                rw [hy₁_comb]
                exact hcellInt_comb M₁ (hch₁.2.1 M₁ hM₁) (b M₁) (hb_mem M₁ (hch₁.2.1 M₁ hM₁)) y₂ hy₂M t ht0 ht1.le
              exact absurd hy₁int (htail_not_int ch₁ w₁ hch₁ hM₁ hM₁max hsing₁ hw₁ hsum₁)
            · exact heq
            · let t := (w₁ M₁ - w₂ M₁) / (1 - w₂ M₁)
              have ht0 : 0 < t := div_pos (by linarith) h1m₂
              have ht1 : t < 1 := (div_lt_one h1m₂).mpr (by linarith)
              have hy₂_comb : y₂ = t • b M₁ + (1 - t) • y₁ := by
                have h1 : (1 - w₂ M₁) • y₂ = (w₁ M₁ - w₂ M₁) • b M₁ + (1 - w₁ M₁) • y₁ := by
                  calc (1 - w₂ M₁) • y₂ = (w₂ M₁ • b M₁ + (1 - w₂ M₁) • y₂) - w₂ M₁ • b M₁ := by abel
                    _ = (w₁ M₁ • b M₁ + (1 - w₁ M₁) • y₁) - w₂ M₁ • b M₁ := by rw [← hcomb']
                    _ = (w₁ M₁ - w₂ M₁) • b M₁ + (1 - w₁ M₁) • y₁ := by
                        rw [sub_smul (w₁ M₁) (w₂ M₁) (b M₁)]; abel
                have ht_eq : t = (1 - w₂ M₁)⁻¹ * (w₁ M₁ - w₂ M₁) := by
                  show (w₁ M₁ - w₂ M₁) / (1 - w₂ M₁) = _
                  rw [div_eq_inv_mul]
                have h1t_eq : 1 - t = (1 - w₂ M₁)⁻¹ * (1 - w₁ M₁) := by
                  rw [ht_eq]
                  have hc := inv_mul_cancel₀ h1m₂.ne'
                  linear_combination (-1 : ℝ) * hc
                calc y₂ = (1 - w₂ M₁)⁻¹ • ((1 - w₂ M₁) • y₂) := by
                      rw [smul_smul, inv_mul_cancel₀ h1m₂.ne', one_smul]
                  _ = (1 - w₂ M₁)⁻¹ • ((w₁ M₁ - w₂ M₁) • b M₁ + (1 - w₁ M₁) • y₁) := by rw [h1]
                  _ = t • b M₁ + (1 - t) • y₁ := by rw [smul_add, smul_smul, smul_smul, ← ht_eq, ← h1t_eq]
              have hy₂int : y₂ ∈ cellInt M₁ := by
                rw [hy₂_comb]
                exact hcellInt_comb M₁ (hch₂.2.1 M₁ hM₂) (b M₁) (hb_mem M₁ (hch₂.2.1 M₁ hM₂)) y₁ hy₁M t ht0 ht1.le
              exact absurd hy₂int (htail_not_int ch₂ w₂ hch₂ hM₂ hM₂max hsing₂ hw₂ hsum₂)
          have hy_eq : y₁ = y₂ := by
            rw [hwM_eq] at hcomb'
            exact smul_right_injective E h1m₂.ne' (add_left_cancel hcomb')
          have hcard_lt : (ch₁.erase M₁).card < k := by
            rw [← hcard₁]; exact Finset.card_erase_lt_of_mem hM₁
          obtain ⟨her_eq, hwer_eq⟩ := ih _ hcard_lt (ch₁.erase M₁) (ch₂.erase M₁)
            (fun D => (1 - w₁ M₁)⁻¹ * w₁ D) (fun D => (1 - w₂ M₁)⁻¹ * w₂ D) rfl
            ⟨her₁_ne, fun D hD => hch₁.2.1 D (Finset.mem_of_mem_erase hD),
             fun D₁ h1 D₂ h2 => hch₁.2.2 D₁ (Finset.mem_of_mem_erase h1) D₂ (Finset.mem_of_mem_erase h2)⟩
            ⟨her₂_ne, fun D hD => hch₂.2.1 D (Finset.mem_of_mem_erase hD),
             fun D₁ h1 D₂ h2 => hch₂.2.2 D₁ (Finset.mem_of_mem_erase h1) D₂ (Finset.mem_of_mem_erase h2)⟩
            (fun D hD => mul_pos (inv_pos.mpr h1m₁) (hw₁ D (Finset.mem_of_mem_erase hD)))
            (fun D hD => mul_pos (inv_pos.mpr h1m₂) (hw₂ D (Finset.mem_of_mem_erase hD)))
            (by rw [← Finset.mul_sum]; have := Finset.add_sum_erase ch₁ w₁ hM₁
                rw [show ∑ D ∈ ch₁.erase M₁, w₁ D = 1 - w₁ M₁ by linarith]; exact inv_mul_cancel₀ h1m₁.ne')
            (by rw [← Finset.mul_sum]; have := Finset.add_sum_erase ch₂ w₂ hM₂
                rw [show ∑ D ∈ ch₂.erase M₁, w₂ D = 1 - w₂ M₁ by linarith]; exact inv_mul_cancel₀ h1m₂.ne')
            (by simpa only [y₁, y₂, Finset.smul_sum, mul_smul] using hy_eq)
          refine ⟨by rw [← Finset.insert_erase hM₁, ← Finset.insert_erase hM₂, her_eq], fun D hD => ?_⟩
          by_cases hDM : D = M₁
          · rw [hDM, hwM_eq]
          · have h1 := hwer_eq D (Finset.mem_erase.mpr ⟨hDM, hD⟩)
            rw [hwM_eq] at h1
            exact mul_left_cancel₀ (inv_ne_zero h1m₂.ne') h1
  -- Build the SimplicialComplex K
  let K_faces : Set (Finset E) := {σ | ∃ ch : Finset (Set E), IsCellChain ch ∧ σ = ch.image b}
  have hK_fin : K_faces.Finite := by
    refine ((𝒞_fin.image b).powerset.finite_toSet).subset ?_
    rintro σ ⟨ch, hch, rfl⟩
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro p hp
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image_of_mem b (hch.2.1 C hC)
  have hK_lower : IsLowerSet (insert ∅ K_faces) := by
    intro σ₁ σ₂ hsub h1
    by_cases h2 : σ₂ = ∅
    · left; exact h2
    · right
      rcases h1 with rfl | ⟨ch, hch, rfl⟩
      · exact absurd (Finset.subset_empty.mp hsub) h2
      · let ch' := ch.filter (fun C => b C ∈ σ₂)
        have hch'_ne : ch'.Nonempty := by
          obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr h2
          obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (hsub hp)
          exact ⟨C, Finset.mem_filter.mpr ⟨hC, hp⟩⟩
        refine ⟨ch', ⟨hch'_ne, fun C hC => hch.2.1 C (Finset.mem_filter.mp hC).1,
          fun C₁ h1 C₂ h2 => hch.2.2 C₁ (Finset.mem_filter.mp h1).1 C₂ (Finset.mem_filter.mp h2).1⟩, ?_⟩
        ext p; simp only [Finset.mem_image, Finset.mem_filter, ch']
        constructor
        · intro hp; obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (hsub hp); exact ⟨C, ⟨hC, hp⟩, rfl⟩
        · rintro ⟨C, ⟨_, hp⟩, rfl⟩; exact hp
  have hK_indep : ∀ σ ∈ insert ∅ K_faces, AffineIndependent ℝ ((↑) : σ → E) := by
    intro σ hσ
    rcases hσ with rfl | ⟨ch, hch, rfl⟩
    · exact affineIndependent_of_subsingleton ℝ _
    · rw [affineIndependent_iff]
      intro t w hsum hcomb
      by_contra hne
      push_neg at hne
      let tpos := t.filter (fun p => 0 < w p)
      let tneg := t.filter (fun p => w p < 0)
      have hS_eq : ∑ p ∈ tpos, w p = ∑ p ∈ tneg, (-w p) := by
        have hdisj : Disjoint tpos tneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
        have hsplit : ∑ p ∈ t, w p = (∑ p ∈ tpos, w p) + (∑ p ∈ tneg, w p) := by
          rw [← Finset.sum_union hdisj]; symm
          apply Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          intro p hp hnp
          simp only [Finset.mem_union, Finset.mem_filter, tpos, tneg, hp, true_and, not_or, not_lt] at hnp
          linarith
        rw [Finset.sum_neg_distrib]; linarith
      have hS_pos : 0 < ∑ p ∈ tpos, w p := by
        obtain ⟨p, hp, hwp⟩ := hne
        rcases lt_or_gt_of_ne hwp with hlt | hgt
        · rw [hS_eq]
          exact lt_of_lt_of_le (neg_pos.mpr hlt)
            (Finset.single_le_sum (f := fun q => -w q) (s := tneg)
              (fun q hq => neg_nonneg.mpr (Finset.mem_filter.mp hq).2.le)
              (Finset.mem_filter.mpr ⟨hp, hlt⟩))
        · exact lt_of_lt_of_le hgt
            (Finset.single_le_sum (f := w) (s := tpos) (fun q hq => (Finset.mem_filter.mp hq).2.le)
              (Finset.mem_filter.mpr ⟨hp, hgt⟩))
      set S_val := ∑ p ∈ tpos, w p
      let ch₁ := ch.filter (fun C => ∃ hp : b C ∈ ch.image b, ⟨b C, hp⟩ ∈ tpos)
      let ch₂ := ch.filter (fun C => ∃ hp : b C ∈ ch.image b, ⟨b C, hp⟩ ∈ tneg)
      have hbij_pos : ∀ p ∈ tpos, ∃! C ∈ ch, b C = p.1 := by
        intro p _
        obtain ⟨C, hC, hCp⟩ := Finset.mem_image.mp p.2
        exact ⟨C, ⟨hC, hCp⟩, fun C' ⟨hC', hC'p⟩ => hb_inj (hch.2.1 C' hC') (hch.2.1 C hC) (hC'p.trans hCp.symm)⟩
      let w₁ : Set E → ℝ := fun C =>
        if hC : b C ∈ ch.image b then w ⟨b C, hC⟩ / S_val else 0
      let w₂ : Set E → ℝ := fun C =>
        if hC : b C ∈ ch.image b then (-w ⟨b C, hC⟩) / S_val else 0
      have hch₁_ne : ch₁.Nonempty := by
        have htpos_ne : tpos.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hS0 : ∑ p ∈ tpos, w p = 0 := by rw [hemp, Finset.sum_empty]
          have hS0' : S_val = 0 := hS0
          linarith
        obtain ⟨p, hp⟩ := htpos_ne
        obtain ⟨C, hC, hCp⟩ := Finset.mem_image.mp p.2
        exact ⟨C, Finset.mem_filter.mpr ⟨hC, Finset.mem_image_of_mem b hC, by convert hp⟩⟩
      have hch₂_ne : ch₂.Nonempty := by
        have htneg_ne : tneg.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Finset.sum_empty] at hS_eq; linarith
        obtain ⟨p, hp⟩ := htneg_ne
        obtain ⟨C, hC, hCp⟩ := Finset.mem_image.mp p.2
        exact ⟨C, Finset.mem_filter.mpr ⟨hC, Finset.mem_image_of_mem b hC, by convert hp⟩⟩
      have hsum1 : ∑ C ∈ ch₁, w₁ C = 1 := by
        have h1 : ∑ C ∈ ch₁, w₁ C = (∑ p ∈ tpos, w p) / S_val := by
          rw [Finset.sum_div]
          apply Finset.sum_bij (fun C hC => ⟨b C, Finset.mem_image_of_mem b (Finset.mem_filter.mp hC).1⟩)
          · intro C hC; exact (Finset.mem_filter.mp hC).2.choose_spec
          · intro C₁ h1 C₂ h2 heq
            exact hb_inj (hch.2.1 C₁ (Finset.mem_filter.mp h1).1) (hch.2.1 C₂ (Finset.mem_filter.mp h2).1)
              (congrArg Subtype.val heq)
          · intro p hp; obtain ⟨C, hC, hCp⟩ := Finset.mem_image.mp p.2
            exact ⟨C, Finset.mem_filter.mpr ⟨hC, Finset.mem_image_of_mem b hC, by convert hp⟩, Subtype.ext hCp⟩
          · intro C hC; simp only [w₁, Finset.mem_image_of_mem b (Finset.mem_filter.mp hC).1, ↓reduceDIte]
        rw [h1, div_self hS_pos.ne']
      have hsum2 : ∑ C ∈ ch₂, w₂ C = 1 := by
        have h1 : ∑ C ∈ ch₂, w₂ C = (∑ p ∈ tneg, (-w p)) / S_val := by
          rw [Finset.sum_div]
          apply Finset.sum_bij (fun C hC => ⟨b C, Finset.mem_image_of_mem b (Finset.mem_filter.mp hC).1⟩)
          · intro C hC; exact (Finset.mem_filter.mp hC).2.choose_spec
          · intro C₁ h1 C₂ h2 heq
            exact hb_inj (hch.2.1 C₁ (Finset.mem_filter.mp h1).1) (hch.2.1 C₂ (Finset.mem_filter.mp h2).1)
              (congrArg Subtype.val heq)
          · intro p hp; obtain ⟨C, hC, hCp⟩ := Finset.mem_image.mp p.2
            exact ⟨C, Finset.mem_filter.mpr ⟨hC, Finset.mem_image_of_mem b hC, by convert hp⟩, Subtype.ext hCp⟩
          · intro C hC; simp only [w₂, Finset.mem_image_of_mem b (Finset.mem_filter.mp hC).1, ↓reduceDIte]
        rw [h1, ← hS_eq, div_self hS_pos.ne']
      have hcomb_eq : ∑ C ∈ ch₁, w₁ C • b C = ∑ C ∈ ch₂, w₂ C • b C := by
        have hzero : ∑ p ∈ t, w p • (p : E) = 0 := hcomb
        have hsplit : ∑ p ∈ t, w p • (p : E) = (∑ p ∈ tpos, w p • (p : E)) + (∑ p ∈ tneg, w p • (p : E)) := by
          have hdisj : Disjoint tpos tneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
          rw [← Finset.sum_union hdisj]; symm
          apply Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          intro p hp hnp
          simp only [Finset.mem_union, Finset.mem_filter, tpos, tneg, hp, true_and, not_or, not_lt] at hnp
          have : w p = 0 := by linarith
          simp [this]
        have hneg : ∑ p ∈ tpos, w p • (p : E) = ∑ p ∈ tneg, (-w p) • (p : E) := by
          simp_rw [neg_smul, Finset.sum_neg_distrib]
          exact eq_neg_of_add_eq_zero_left (hsplit.symm.trans hzero)
        have hL : ∑ C ∈ ch₁, w₁ C • b C = S_val⁻¹ • ∑ p ∈ tpos, w p • (p : E) := by
          rw [Finset.smul_sum]
          apply Finset.sum_bij (fun C hC => ⟨b C, Finset.mem_image_of_mem b (Finset.mem_filter.mp hC).1⟩)
          · intro C hC; exact (Finset.mem_filter.mp hC).2.choose_spec
          · intro C₁ h1 C₂ h2 heq
            exact hb_inj (hch.2.1 C₁ (Finset.mem_filter.mp h1).1) (hch.2.1 C₂ (Finset.mem_filter.mp h2).1)
              (congrArg Subtype.val heq)
          · intro p hp; obtain ⟨C, hC, hCp⟩ := Finset.mem_image.mp p.2
            exact ⟨C, Finset.mem_filter.mpr ⟨hC, Finset.mem_image_of_mem b hC, by convert hp⟩, Subtype.ext hCp⟩
          · intro C hC; simp only [w₁, Finset.mem_image_of_mem b (Finset.mem_filter.mp hC).1, ↓reduceDIte,
              div_eq_inv_mul, mul_smul]
        have hR : ∑ C ∈ ch₂, w₂ C • b C = S_val⁻¹ • ∑ p ∈ tneg, (-w p) • (p : E) := by
          rw [Finset.smul_sum]
          apply Finset.sum_bij (fun C hC => ⟨b C, Finset.mem_image_of_mem b (Finset.mem_filter.mp hC).1⟩)
          · intro C hC; exact (Finset.mem_filter.mp hC).2.choose_spec
          · intro C₁ h1 C₂ h2 heq
            exact hb_inj (hch.2.1 C₁ (Finset.mem_filter.mp h1).1) (hch.2.1 C₂ (Finset.mem_filter.mp h2).1)
              (congrArg Subtype.val heq)
          · intro p hp; obtain ⟨C, hC, hCp⟩ := Finset.mem_image.mp p.2
            exact ⟨C, Finset.mem_filter.mpr ⟨hC, Finset.mem_image_of_mem b hC, by convert hp⟩, Subtype.ext hCp⟩
          · intro C hC; simp only [w₂, Finset.mem_image_of_mem b (Finset.mem_filter.mp hC).1, ↓reduceDIte,
              div_eq_inv_mul, mul_smul]
        rw [hL, hR, hneg]
      obtain ⟨hch_eq, _⟩ := hbary_unique _ ch₁ ch₂ w₁ w₂ rfl
        ⟨hch₁_ne, fun C hC => hch.2.1 C (Finset.mem_filter.mp hC).1,
         fun C₁ h1 C₂ h2 => hch.2.2 C₁ (Finset.mem_filter.mp h1).1 C₂ (Finset.mem_filter.mp h2).1⟩
        ⟨hch₂_ne, fun C hC => hch.2.1 C (Finset.mem_filter.mp hC).1,
         fun C₁ h1 C₂ h2 => hch.2.2 C₁ (Finset.mem_filter.mp h1).1 C₂ (Finset.mem_filter.mp h2).1⟩
        (fun C hC => by
          have hp := (Finset.mem_filter.mp hC).2
          show 0 < (if hC' : b C ∈ ch.image b then w ⟨b C, hC'⟩ / S_val else 0)
          rw [dif_pos hp.choose]
          exact div_pos (Finset.mem_filter.mp hp.choose_spec).2 hS_pos)
        (fun C hC => by
          have hp := (Finset.mem_filter.mp hC).2
          show 0 < (if hC' : b C ∈ ch.image b then (-w ⟨b C, hC'⟩) / S_val else 0)
          rw [dif_pos hp.choose]
          exact div_pos (neg_pos.mpr (Finset.mem_filter.mp hp.choose_spec).2) hS_pos)
        hsum1 hsum2 hcomb_eq
      obtain ⟨C, hC1⟩ := hch₁_ne
      have hC2 : C ∈ ch₂ := by rw [← hch_eq]; exact hC1
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hC1).2.choose_spec).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hC2).2.choose_spec).2
      linarith
  have hK_inter : ∀ σ₁ ∈ insert ∅ K_faces, ∀ σ₂ ∈ insert ∅ K_faces,
      convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E) ⊆ convexHull ℝ (σ₁ ∩ σ₂ : Set E) := by
    rintro σ₁ hσ₁ σ₂ hσ₂ x ⟨hx₁, hx₂⟩
    rcases hσ₁ with rfl | ⟨ch₁, hch₁, rfl⟩
    · simp at hx₁
    rcases hσ₂ with rfl | ⟨ch₂, hch₂, rfl⟩
    · simp at hx₂
    rw [Finset.mem_convexHull'] at hx₁ hx₂
    obtain ⟨w₁, hw₁0, hw₁1, hxe₁⟩ := hx₁
    obtain ⟨w₂, hw₂0, hw₂1, hxe₂⟩ := hx₂
    let ch₁' := ch₁.filter (fun C => 0 < w₁ (b C))
    let ch₂' := ch₂.filter (fun C => 0 < w₂ (b C))
    have hch₁'_ne : ch₁'.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have : ∑ C ∈ ch₁, w₁ (b C) = 0 := Finset.sum_eq_zero fun C hC => by
        have : ¬ (0 < w₁ (b C)) := fun hp => by
          have hmem : C ∈ ch₁' := Finset.mem_filter.mpr ⟨hC, hp⟩; rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
        linarith [hw₁0 (b C) (Finset.mem_image_of_mem b hC)]
      rw [← Finset.sum_image (fun C₁ h1 C₂ h2 heq => hb_inj (hch₁.2.1 C₁ h1) (hch₁.2.1 C₂ h2) heq)] at this
      linarith
    have hch₂'_ne : ch₂'.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have : ∑ C ∈ ch₂, w₂ (b C) = 0 := Finset.sum_eq_zero fun C hC => by
        have : ¬ (0 < w₂ (b C)) := fun hp => by
          have hmem : C ∈ ch₂' := Finset.mem_filter.mpr ⟨hC, hp⟩; rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
        linarith [hw₂0 (b C) (Finset.mem_image_of_mem b hC)]
      rw [← Finset.sum_image (fun C₁ h1 C₂ h2 heq => hb_inj (hch₂.2.1 C₁ h1) (hch₂.2.1 C₂ h2) heq)] at this
      linarith
    have hsum1' : ∑ C ∈ ch₁', w₁ (b C) = 1 := by
      rw [← hw₁1, Finset.sum_image (fun C₁ h1 C₂ h2 heq => hb_inj (hch₁.2.1 C₁ h1) (hch₁.2.1 C₂ h2) heq)]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro C hC hn; have : ¬ (0 < w₁ (b C)) := fun hp => hn (Finset.mem_filter.mpr ⟨hC, hp⟩)
      linarith [hw₁0 (b C) (Finset.mem_image_of_mem b hC)]
    have hsum2' : ∑ C ∈ ch₂', w₂ (b C) = 1 := by
      rw [← hw₂1, Finset.sum_image (fun C₁ h1 C₂ h2 heq => hb_inj (hch₂.2.1 C₁ h1) (hch₂.2.1 C₂ h2) heq)]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro C hC hn; have : ¬ (0 < w₂ (b C)) := fun hp => hn (Finset.mem_filter.mpr ⟨hC, hp⟩)
      linarith [hw₂0 (b C) (Finset.mem_image_of_mem b hC)]
    have hxe1' : ∑ C ∈ ch₁', w₁ (b C) • b C = x := by
      rw [← hxe₁, Finset.sum_image (fun C₁ h1 C₂ h2 heq => hb_inj (hch₁.2.1 C₁ h1) (hch₁.2.1 C₂ h2) heq)]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro C hC hn; have : ¬ (0 < w₁ (b C)) := fun hp => hn (Finset.mem_filter.mpr ⟨hC, hp⟩)
      have : w₁ (b C) = 0 := by linarith [hw₁0 (b C) (Finset.mem_image_of_mem b hC)]
      simp [this]
    have hxe2' : ∑ C ∈ ch₂', w₂ (b C) • b C = x := by
      rw [← hxe₂, Finset.sum_image (fun C₁ h1 C₂ h2 heq => hb_inj (hch₂.2.1 C₁ h1) (hch₂.2.1 C₂ h2) heq)]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro C hC hn; have : ¬ (0 < w₂ (b C)) := fun hp => hn (Finset.mem_filter.mpr ⟨hC, hp⟩)
      have : w₂ (b C) = 0 := by linarith [hw₂0 (b C) (Finset.mem_image_of_mem b hC)]
      simp [this]
    obtain ⟨hch_eq, _⟩ := hbary_unique _ ch₁' ch₂' (fun C => w₁ (b C)) (fun C => w₂ (b C)) rfl
      ⟨hch₁'_ne, fun C hC => hch₁.2.1 C (Finset.mem_filter.mp hC).1,
       fun C₁ h1 C₂ h2 => hch₁.2.2 C₁ (Finset.mem_filter.mp h1).1 C₂ (Finset.mem_filter.mp h2).1⟩
      ⟨hch₂'_ne, fun C hC => hch₂.2.1 C (Finset.mem_filter.mp hC).1,
       fun C₁ h1 C₂ h2 => hch₂.2.2 C₁ (Finset.mem_filter.mp h1).1 C₂ (Finset.mem_filter.mp h2).1⟩
      (fun C hC => (Finset.mem_filter.mp hC).2) (fun C hC => (Finset.mem_filter.mp hC).2)
      hsum1' hsum2' (hxe1'.trans hxe2'.symm)
    have hsub : (ch₁'.image b : Set E) ⊆ ((ch₁.image b : Set E) ∩ (ch₂.image b : Set E)) := by
      intro p hp
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      exact ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem b (Finset.mem_filter.mp hC).1),
        Finset.mem_coe.mpr (Finset.mem_image_of_mem b (Finset.mem_filter.mp (show C ∈ ch₂' by rw [← hch_eq]; exact hC)).1)⟩
    refine convexHull_mono hsub ?_
    rw [Finset.mem_convexHull']
    refine ⟨w₁, fun p hp => hw₁0 p (Finset.image_subset_image (Finset.filter_subset _ _) hp),
      by rw [Finset.sum_image (fun C₁ h1 C₂ h2 heq => hb_inj (hch₁.2.1 C₁ (Finset.mem_filter.mp h1).1) (hch₁.2.1 C₂ (Finset.mem_filter.mp h2).1) heq)]; exact hsum1',
      by rw [Finset.sum_image (fun C₁ h1 C₂ h2 heq => hb_inj (hch₁.2.1 C₁ (Finset.mem_filter.mp h1).1) (hch₁.2.1 C₂ (Finset.mem_filter.mp h2).1) heq)]; exact hxe1'⟩
  let K : Geometry.SimplicialComplex ℝ E :=
    Geometry.SimplicialComplex.ofErase (insert ∅ K_faces) hK_indep hK_lower hK_inter
  refine ⟨K, ?_, ?_⟩
  · exact (hK_fin.insert ∅).subset diff_subset
  · ext x
    rw [Geometry.SimplicialComplex.mem_space_iff]
    constructor
    · rintro ⟨σ, hσ, hxσ⟩
      have hσK : σ ∈ K_faces := by
        rcases hσ.1 with rfl | h
        · exact absurd rfl hσ.2
        · exact h
      obtain ⟨ch, hch, rfl⟩ := hσK
      obtain ⟨M, hM, hMmax⟩ := hchain_max ch hch
      have hsub : (ch.image b : Set E) ⊆ M := by
        intro p hp
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
        exact hMmax C hC (hb_mem C (hch.2.1 C hC)).1
      have hxM : x ∈ M := convexHull_min hsub (h𝒞_convex M (hch.2.1 M hM)) hxσ
      have hxU : x ∈ ⋃ C ∈ 𝒞, C := mem_iUnion₂.mpr ⟨M, hch.2.1 M hM, hxM⟩
      rwa [h𝒞_union] at hxU
    · intro hfx
      obtain ⟨C, ⟨hC, hxC⟩, _⟩ := hcell_min x hfx
      obtain ⟨ch, w, hch, _, hw_pos, hw_sum, hcomb⟩ := hbary_exists _ C hC rfl x hxC
      have hne : ch.image b ≠ ∅ := (Finset.image_nonempty.mpr hch.1).ne_empty
      refine ⟨ch.image b, ⟨Or.inr ⟨ch, hch, rfl⟩, hne⟩, ?_⟩
      rw [Finset.mem_convexHull']
      let w' : E → ℝ := fun p => if hp : ∃ C ∈ ch, b C = p then w (Classical.choose hp) else 0
      have hw'_b : ∀ C ∈ ch, w' (b C) = w C := fun C hC => by
        have hex : ∃ C' ∈ ch, b C' = b C := ⟨C, hC, rfl⟩
        simp only [w', dif_pos hex]
        rw [hb_inj (hch.2.1 _ (Classical.choose_spec hex).1) (hch.2.1 C hC) (Classical.choose_spec hex).2]
      refine ⟨w', fun p hp => by obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hp; rw [hw'_b C hC]; exact (hw_pos C hC).le,
        by rw [Finset.sum_image (fun C₁ h1 C₂ h2 heq => hb_inj (hch.2.1 C₁ h1) (hch.2.1 C₂ h2) heq), Finset.sum_congr rfl hw'_b]; exact hw_sum,
        by rw [Finset.sum_image (fun C₁ h1 C₂ h2 heq => hb_inj (hch.2.1 C₁ h1) (hch.2.1 C₂ h2) heq)]; exact (Finset.sum_congr rfl fun C hC => by rw [hw'_b C hC]).trans hcomb⟩

end OMA.P_mo_197950

open Set Metric Filter Topology in
open scoped ContDiff BigOperators Classical in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_197950.main := by
  classical
  intro n Ω hB hLip
  let E := EuclideanSpace ℝ (Fin (n + 1))
  obtain ⟨V, ρ₀, ε₀, δ₀, M_V, L_V, hV_cd, hV_bound, hL_V, hρ₀, hε₀, hε₀_le, hδ₀, hM_V, hcone⟩ :=
    OMA.P_mo_197950.exists_smooth_transverse_field hB hLip
  -- Choose δ independent of ε
  let δ : ℝ := min (min (δ₀ / 4) (1 / (8 * ((L_V : ℝ) + 1))))
    (min (ε₀ / (8 * ((L_V : ℝ) + 1) * (M_V + 1))) (ρ₀ / (64 * (M_V + 1))))
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  have hδ_lt : 2 * δ < δ₀ := by
    have : δ ≤ δ₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδ_L : δ * (L_V : ℝ) < 1 / 4 := by
    have h1 : δ ≤ 1 / (8 * ((L_V : ℝ) + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    have hpos : (0 : ℝ) < (L_V : ℝ) + 1 := by positivity
    calc δ * (L_V : ℝ) ≤ (1 / (8 * ((L_V : ℝ) + 1))) * (L_V : ℝ) := by gcongr
      _ < (1 / (8 * ((L_V : ℝ) + 1))) * ((L_V : ℝ) + 1) := by gcongr; linarith
      _ = 1 / 8 := by field_simp
      _ < 1 / 4 := by norm_num
  have hδ_LM : 2 * δ * (L_V : ℝ) * M_V < ε₀ / 2 := by
    have h1 : δ ≤ ε₀ / (8 * ((L_V : ℝ) + 1) * (M_V + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have hpos1 : (0 : ℝ) < (L_V : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < M_V + 1 := by positivity
    calc 2 * δ * (L_V : ℝ) * M_V
        ≤ 2 * (ε₀ / (8 * ((L_V : ℝ) + 1) * (M_V + 1))) * (L_V : ℝ) * M_V := by gcongr
      _ ≤ 2 * (ε₀ / (8 * ((L_V : ℝ) + 1) * (M_V + 1))) * ((L_V : ℝ) + 1) * (M_V + 1) := by
          gcongr <;> linarith
      _ = ε₀ / 4 := by field_simp; ring
      _ < ε₀ / 2 := by linarith
  have hδ_M : 4 * δ * (M_V + 1) < ρ₀ / 8 := by
    have h1 : δ ≤ ρ₀ / (64 * (M_V + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hpos : (0 : ℝ) < M_V + 1 := by positivity
    calc 4 * δ * (M_V + 1) ≤ 4 * (ρ₀ / (64 * (M_V + 1))) * (M_V + 1) := by gcongr
      _ = ρ₀ / 16 := by field_simp; ring
      _ < ρ₀ / 8 := by linarith
  -- Choose ε
  let ε : ℝ := min (ρ₀ / 16) (ε₀ * δ / 32)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_lt : ε < ρ₀ / 8 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_δ : 2 * ε < ε₀ * δ / 8 := by
    have : ε ≤ ε₀ * δ / 32 := min_le_right _ _
    linarith
  let f := OMA.P_mo_197950.mollifiedDist Ω ε hε
  have hf_cd : ContDiff ℝ ∞ f := OMA.P_mo_197950.mollifiedDist_contDiff Ω ε hε
  have hf_lip : LipschitzWith 2 f := OMA.P_mo_197950.lipschitzWith_mollifiedDist Ω ε hε
  -- Compact neighborhood N_cpt of frontier Ω where fderiv ℝ f is uniformly continuous
  have hF_ne := OMA.P_mo_197950.frontier_nonempty_of_isBounded_isLipschitz hB hLip
  have hF_cpt : IsCompact (frontier Ω) :=
    isCompact_of_isClosed_isBounded isClosed_frontier (hB.closure.subset frontier_subset_closure)
  let N_cpt : Set E := {y | infDist y (frontier Ω) ≤ ρ₀}
  have hN_cpt : IsCompact N_cpt := by
    apply isCompact_of_isClosed_isBounded (isClosed_le (continuous_infDist_pt _) continuous_const)
    obtain ⟨R, hR⟩ := hB.closure.subset_closedBall 0
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R + ρ₀, fun y hy => ?_⟩
    obtain ⟨p, hp, hdp⟩ := hF_cpt.exists_infDist_eq_dist hF_ne y
    have hpR : dist p 0 ≤ R := by simpa [mem_closedBall] using hR (frontier_subset_closure hp)
    rw [mem_closedBall]
    calc dist y 0 ≤ dist y p + dist p 0 := dist_triangle _ _ _
      _ ≤ ρ₀ + R := by linarith [show infDist y (frontier Ω) ≤ ρ₀ from hy]
      _ = R + ρ₀ := add_comm _ _
  have hfderiv_ucont : UniformContinuousOn (fderiv ℝ f) N_cpt :=
    hN_cpt.uniformContinuousOn_of_continuous (hf_cd.continuous_fderiv (by simp)).continuousOn
  let ω_target : ℝ := ε₀ / (4 * ((n + 1 : ℝ) * M_V))
  have hω_pos : 0 < ω_target := by positivity
  obtain ⟨r_uc, hr_uc, huc⟩ := Metric.uniformContinuousOn_iff.mp hfderiv_ucont ω_target hω_pos
  -- Choose h > 0
  let sqn : ℝ := Real.sqrt (n + 1)
  have hsqn : 0 < sqn := Real.sqrt_pos.mpr (by positivity)
  let h : ℝ := min (min (ε₀ * δ / (64 * sqn)) (r_uc / (4 * sqn))) (ρ₀ / (8 * sqn))
  have hh : 0 < h := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hh_err : 2 * sqn * h < ε₀ * δ / 16 := by
    have h1 : h ≤ ε₀ * δ / (64 * sqn) := (min_le_left _ _).trans (min_le_left _ _)
    calc 2 * sqn * h ≤ 2 * sqn * (ε₀ * δ / (64 * sqn)) := by gcongr
      _ = ε₀ * δ / 32 := by field_simp [hsqn.ne']; ring
      _ < ε₀ * δ / 16 := by linarith
  have hh_uc : 2 * sqn * h < r_uc := by
    have h1 : h ≤ r_uc / (4 * sqn) := (min_le_left _ _).trans (min_le_right _ _)
    calc 2 * sqn * h ≤ 2 * sqn * (r_uc / (4 * sqn)) := by gcongr
      _ = r_uc / 2 := by field_simp [hsqn.ne']; ring
      _ < r_uc := half_lt_self hr_uc
  have hh_ρ : 2 * sqn * h ≤ ρ₀ / 4 := by
    have h1 : h ≤ ρ₀ / (8 * sqn) := min_le_right _ _
    calc 2 * sqn * h ≤ 2 * sqn * (ρ₀ / (8 * sqn)) := by gcongr
      _ = ρ₀ / 4 := by field_simp [hsqn.ne']; ring
  -- Choose K_box large enough to contain {y | f y ≤ 1} + buffer
  obtain ⟨R₀, hR₀⟩ := hB.closure.subset_closedBall 0
  let R_box : ℝ := max R₀ 0 + ρ₀ + 2 * ε + 2 + 2 * h
  let K_box : ℕ := Nat.ceil (R_box / h) + 4
  let Z_box : Finset (Fin (n + 1) → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-(K_box : ℤ)) (K_box : ℤ)
  -- Choose η ∈ (0, ε₀ * δ / 16) not in Z_box.image (f ∘ lat h)
  have hη_ex : ∃ η ∈ Ioo (0 : ℝ) (ε₀ * δ / 16), η ∉ (Z_box.image (fun u => f (OMA.P_mo_197950.lat h u)) : Set ℝ) := by
    have hinf : (Ioo (0 : ℝ) (ε₀ * δ / 16)).Infinite := Ioo_infinite (by positivity)
    exact (hinf.diff (Finset.finite_toSet _)).nonempty
  obtain ⟨η, hη_mem, hη_notMem⟩ := hη_ex
  let g : E → ℝ := fun y => f y - η
  let f_h : E → ℝ := OMA.P_mo_197950.plInterp h hh g
  have hg_cd : ContDiff ℝ 1 g := (hf_cd.of_le (by simp)).sub contDiff_const
  have hg_lip : LipschitzWith 2 g := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y
    simpa [g, Real.dist_eq] using hf_lip.dist_le_mul x y
  have hf_h_cont : Continuous f_h := OMA.P_mo_197950.plInterp_continuous hh g
  have hf_h_close : ∀ y, |f_h y - f y| < ε₀ * δ / 8 := by
    intro y
    have h1 := OMA.P_mo_197950.plInterp_error_le hh hg_lip y
    simp only [NNReal.coe_ofNat] at h1
    have htri : |f_h y - f y| ≤ |f_h y - g y| + |g y - f y| := by
      calc |f_h y - f y| = |(f_h y - g y) + (g y - f y)| := by ring_nf
        _ ≤ |f_h y - g y| + |g y - f y| := abs_add_le _ _
    have h2 : |g y - f y| = η := by simp [g, abs_of_pos hη_mem.1]
    linarith [hη_mem.2]
  -- Prove StrictMonoOn (fun t => f_h (x + t • V x)) (Icc (-δ) δ) for x with f x = 0
  have hf_h_mono : ∀ x, f x = 0 → StrictMonoOn (fun t => f_h (x + t • V x)) (Icc (-δ) δ) := by
    intro x hx t₁ ht₁ t₂ ht₂ hlt
    have hx_near : infDist x (frontier Ω) < ρ₀ / 4 := by
      have h1 := OMA.P_mo_197950.mollifiedDist_dist_le Ω ε hε x
      have h2 := OMA.P_mo_197950.abs_signedDist_eq_infDist_frontier hB hLip x
      have hx0 : OMA.P_mo_197950.mollifiedDist Ω ε hε x = 0 := hx
      rw [hx0, zero_sub, abs_neg] at h1
      rw [← h2]; linarith
    -- Show h_aux t := f_h (x + t • V x) - (ε₀ / 4) * t satisfies local right-hand increase
    let h_aux : ℝ → ℝ := fun t => f_h (x + t • V x) - (ε₀ / 4) * t
    have h_aux_le : h_aux t₁ ≤ h_aux t₂ := by
      apply OMA.P_mo_197950.monotone_of_local_right_le hlt.le
      · exact (hf_h_cont.comp (by fun_prop)).sub (by fun_prop) |>.continuousOn
      · intro t ht
        set p := x + t • V x
        have htIcc : t ∈ Icc (-δ) δ := ⟨le_trans ht₁.1 ht.1, le_trans ht.2.le ht₂.2⟩
        have hp_near : infDist p (frontier Ω) < ρ₀ / 2 := by
          have ht_abs : |t| ≤ δ := abs_le.mpr htIcc
          calc infDist p (frontier Ω) ≤ infDist x (frontier Ω) + dist p x := infDist_le_infDist_add_dist
            _ = infDist x (frontier Ω) + |t| * ‖V x‖ := by
                rw [dist_eq_norm, show p - x = t • V x by simp [p], norm_smul, Real.norm_eq_abs]
            _ < ρ₀ / 4 + δ * M_V := by linarith [mul_le_mul ht_abs (hV_bound x) (norm_nonneg _) hδ.le]
            _ < ρ₀ / 2 := by nlinarith
        -- Finite set of Kuhn simplices covering closedBall p h
        let Kp : ℤ := ⌈(‖p‖ + 2 * h) / h⌉ + 2
        let Zp : Finset (Fin (n + 1) → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-Kp) Kp
        let Tp : Finset (Finset (Fin (n + 1) → ℤ)) := Zp.powerset.filter OMA.P_mo_197950.IsKuhnChain
        let Tp_out := Tp.filter (fun s => p ∉ convexHull ℝ ((s.image (OMA.P_mo_197950.lat h) : Finset E) : Set E))
        let U_out : Set E := ⋃ s ∈ Tp_out, convexHull ℝ ((s.image (OMA.P_mo_197950.lat h) : Finset E) : Set E)
        have hU_closed : IsClosed U_out := isClosed_biUnion_finset fun s _ =>
          ((Finset.finite_toSet _).isClosed_convexHull ℝ)
        have hp_not_U : p ∉ U_out := by
          simp only [U_out, mem_iUnion, exists_prop, not_exists, not_and]
          intro s hs; exact (Finset.mem_filter.mp hs).2
        obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.isOpen_iff.mp hU_closed.isOpen_compl p hp_not_U
        let r := min (r₀ / (2 * (M_V + 1))) (h / (2 * (M_V + 1)))
        have hr : 0 < r := lt_min (by positivity) (by positivity)
        refine ⟨r, hr, fun s hs => ?_⟩
        by_cases hst : s = t
        · subst hst; exact le_rfl
        · have hst_pos : 0 < s - t := sub_pos.mpr (lt_of_le_of_ne hs.1 (Ne.symm hst))
          set q := x + s • V x
          have hqp_eq : q - p = (s - t) • V x := by dsimp only [p, q]; module
          have hqp_dist : dist q p < min r₀ h := by
            rw [dist_eq_norm, hqp_eq, norm_smul, Real.norm_of_nonneg hst_pos.le]
            have hst_le : s - t ≤ r := by linarith [hs.2, min_le_left (t + r) t₂]
            have hc : (0 : ℝ) < 2 * (M_V + 1) := by linarith
            have hr1 : r * (2 * (M_V + 1)) ≤ r₀ := (le_div_iff₀ hc).mp (min_le_left _ _)
            have hr2 : r * (2 * (M_V + 1)) ≤ h := (le_div_iff₀ hc).mp (min_le_right _ _)
            have hmul : (s - t) * ‖V x‖ ≤ r * M_V := mul_le_mul hst_le (hV_bound x) (norm_nonneg _) hr.le
            refine lt_min ?_ ?_ <;> linarith
          -- q lies in some Kuhn simplex σ ∈ Tp; since q ∉ U_out, p ∈ σ too!
          obtain ⟨σ, wσ, hσK, hwσ, hsumσ, hqσ⟩ := OMA.P_mo_197950.kuhn_exists_rep hh q
          have hσZp : σ ⊆ Zp := by
            intro u hu
            rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
            have hqnorm : ‖q‖ ≤ ‖p‖ + h := by
              calc ‖q‖ ≤ ‖q - p‖ + ‖p‖ := norm_le_norm_sub_add q p
                _ ≤ h + ‖p‖ := by rw [← dist_eq_norm]; linarith [(lt_min_iff.mp hqp_dist).2]
                _ = ‖p‖ + h := add_comm _ _
            have hqi : |q i| ≤ ‖p‖ + h := (PiLp.norm_apply_le q i).trans hqnorm
            have hdist_u : |h * (u i : ℝ) - q i| ≤ h := by
              have hqi_eq : q i = ∑ v ∈ σ, wσ v * (h * (v i : ℝ)) := by
                have := congrFun (congrArg (fun z : E => (z : Fin (n + 1) → ℝ)) hqσ.symm) i
                simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, OMA.P_mo_197950.lat_apply] using this
              rw [hqi_eq]
              have hsub : h * (u i : ℝ) - ∑ v ∈ σ, wσ v * (h * (v i : ℝ)) =
                  ∑ v ∈ σ, wσ v * (h * ((u i : ℝ) - (v i : ℝ))) := by
                calc h * (u i : ℝ) - ∑ v ∈ σ, wσ v * (h * (v i : ℝ))
                    = (∑ v ∈ σ, wσ v) * (h * (u i : ℝ)) - ∑ v ∈ σ, wσ v * (h * (v i : ℝ)) := by rw [hsumσ, one_mul]
                  _ = ∑ v ∈ σ, (wσ v * (h * (u i : ℝ)) - wσ v * (h * (v i : ℝ))) := by
                      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                  _ = ∑ v ∈ σ, wσ v * (h * ((u i : ℝ) - (v i : ℝ))) := by
                      apply Finset.sum_congr rfl; intro v _; ring
              rw [hsub]
              calc |∑ v ∈ σ, wσ v * (h * ((u i : ℝ) - (v i : ℝ)))|
                  ≤ ∑ v ∈ σ, |wσ v * (h * ((u i : ℝ) - (v i : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ v ∈ σ, wσ v * h := by
                    apply Finset.sum_le_sum; intro v hv
                    rw [abs_mul, abs_mul, abs_of_pos (hwσ v hv), abs_of_pos hh]
                    have h1 := hσK.2.2 u hu v hv i; have h2 := hσK.2.2 v hv u hu i
                    have : |(u i : ℝ) - (v i : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega)
                    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hh.le this) (hwσ v hv).le
                _ = h := by rw [← Finset.sum_mul, hsumσ, one_mul]
            have hui : |(u i : ℝ)| ≤ (‖p‖ + 2 * h) / h := by
              rw [le_div_iff₀ hh]
              have := abs_sub_abs_le_abs_sub (h * (u i : ℝ)) (q i)
              rw [abs_mul, abs_of_pos hh] at this; linarith
            have habsK : |(u i : ℝ)| ≤ (Kp : ℝ) := hui.trans (by dsimp only [Kp]; push_cast; linarith [Int.le_ceil ((‖p‖ + 2 * h) / h)])
            rw [abs_le] at habsK
            exact ⟨by exact_mod_cast habsK.1, by exact_mod_cast habsK.2⟩
          have hq_in_σ : q ∈ convexHull ℝ ((σ.image (OMA.P_mo_197950.lat h) : Finset E) : Set E) := by
            rw [← hqσ]
            exact OMA.P_mo_197950.lat_weights_mem_convexHull h σ wσ (fun u hu => (hwσ u hu).le) hsumσ
          have hp_in_σ : p ∈ convexHull ℝ ((σ.image (OMA.P_mo_197950.lat h) : Finset E) : Set E) := by
            by_contra hpnot
            have hσ_out : σ ∈ Tp_out := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hσZp, hσK⟩, hpnot⟩
            exact hr₀_ball (lt_min_iff.mp hqp_dist).1 (mem_iUnion₂.mpr ⟨σ, hσ_out, hq_in_σ⟩)
          have hslope := OMA.P_mo_197950.plInterp_directional_slope hh hg_cd hσK hp_in_σ hq_in_σ (Mω := ω_target) (by
            intro ξ hξ
            have hξN : ξ ∈ N_cpt := by
              change infDist ξ (frontier Ω) ≤ ρ₀
              calc infDist ξ (frontier Ω) ≤ infDist p (frontier Ω) + dist ξ p := infDist_le_infDist_add_dist
                _ ≤ ρ₀ / 2 + 2 * sqn * h := by linarith [show dist ξ p ≤ 2 * sqn * h from hξ]
                _ ≤ ρ₀ := by linarith
            have hpN : p ∈ N_cpt := hp_near.le.trans (by linarith)
            have hfg_eq : ∀ z, fderiv ℝ g z = fderiv ℝ f z := fun z => by
              change fderiv ℝ (fun y => f y - η) z = fderiv ℝ f z
              exact (hf_cd.differentiable (by simp) z).hasFDerivAt.sub_const η |>.fderiv
            rw [hfg_eq ξ, hfg_eq p]
            have hdist : dist ξ p < r_uc := lt_of_le_of_lt (show dist ξ p ≤ 2 * sqn * h from hξ) hh_uc
            rw [← dist_eq_norm]
            exact (huc ξ hξN p hpN hdist).le)
          -- Lower bound fderiv ℝ g p (V x) ≥ ε₀ / 2
          have hderiv_lb : fderiv ℝ g p (V x) ≥ ε₀ / 2 := by
            have hfg_p : fderiv ℝ g p = fderiv ℝ f p :=
              (hf_cd.differentiable (by simp) p).hasFDerivAt.sub_const η |>.fderiv
            rw [hfg_p]
            have hhasDeriv : HasDerivAt (fun τ : ℝ => f (p + τ • V x)) (fderiv ℝ f p (V x)) 0 := by
              have h1 : HasDerivAt (fun τ : ℝ => p + τ • V x) (V x) 0 := by
                simpa using (hasDerivAt_id (0 : ℝ)).smul_const (V x) |>.const_add p
              have hp0 : p + (0 : ℝ) • V x = p := by rw [zero_smul, add_zero]
              have h2 : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • V x) := by
                rw [hp0]; exact (hf_cd.differentiable (by simp) p).hasFDerivAt
              exact h2.comp_hasDerivAt (0 : ℝ) h1
            have htend := hhasDeriv.tendsto_slope_zero_right
            have hev : ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ),
                ε₀ / 2 ≤ τ⁻¹ • (f (p + (0 + τ) • V x) - f (p + (0 : ℝ) • V x)) := by
              let τ₀ := min (δ₀ / 2) (ρ₀ / (4 * (M_V + 1)))
              filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < τ₀ by positivity)] with τ hτ
              rw [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hτ.1]
              have hVx_eq : V x = V p + (V x - V p) := by abel
              have hu_norm : ‖V x - V p‖ < ε₀ / 2 := by
                have hL := hL_V.dist_le_mul x p
                rw [dist_eq_norm, dist_eq_norm, show x - p = (-t) • V x by dsimp only [p]; module,
                  norm_smul, Real.norm_eq_abs, abs_neg] at hL
                have ht_abs : |t| ≤ δ := abs_le.mpr htIcc
                calc ‖V x - V p‖ ≤ (L_V : ℝ) * (|t| * ‖V x‖) := hL
                  _ ≤ (L_V : ℝ) * (δ * M_V) := by
                      apply mul_le_mul_of_nonneg_left _ L_V.coe_nonneg
                      exact mul_le_mul ht_abs (hV_bound x) (norm_nonneg _) hδ.le
                  _ < ε₀ / 2 := by linarith
              have hcone' : ∀ z' ∈ ball p (2 * ρ₀), ∀ u' ∈ ball (0 : E) (ε₀ / 2),
                  ∀ s' : ℝ, 0 < s' → s' < δ₀ →
                    (z' ∈ closure Ω → z' - s' • (V x + u') ∈ Ω) ∧
                    (z' ∉ Ω → z' + s' • (V x + u') ∉ closure Ω) := by
                intro z' hz' u' hu' s' hs' hs'δ
                rw [hVx_eq, add_assoc]
                apply hcone p (by linarith) z' hz' ((V x - V p) + u') _ s' hs' hs'δ
                rw [mem_ball_zero_iff] at hu' ⊢
                calc ‖(V x - V p) + u'‖ ≤ ‖V x - V p‖ + ‖u'‖ := norm_add_le _ _
                  _ < ε₀ / 2 + ε₀ / 2 := add_lt_add hu_norm hu'
                  _ = ε₀ := add_halves ε₀
              have hτw : ‖τ • V x‖ < ρ₀ / 4 := by
                rw [norm_smul, Real.norm_of_nonneg hτ.1.le]
                have hc4 : (0 : ℝ) < 4 * (M_V + 1) := by linarith
                have hτ_le : τ < ρ₀ / (4 * (M_V + 1)) := lt_of_lt_of_le hτ.2 (min_le_right _ _)
                have hτ_mul : τ * (4 * (M_V + 1)) < ρ₀ := (lt_div_iff₀ hc4).mp hτ_le
                have hmul := mul_le_mul_of_nonneg_left (hV_bound x) hτ.1.le
                linarith [hτ.1]
              have hgr := OMA.P_mo_197950.mollifiedDist_growth hB hLip hρ₀ (half_pos hε₀) hε (by linarith)
                hτ.1 (lt_of_lt_of_le hτ.2 (by linarith [min_le_left (δ₀ / 2) (ρ₀ / (4 * (M_V + 1)))])) hτw hcone' hp_near
              exact hgr
            exact ge_of_tendsto htend hev
          have hfd_qp : fderiv ℝ g p (q - p) ≥ (ε₀ / 2) * (s - t) := by
            rw [hqp_eq, map_smul, smul_eq_mul]
            have := mul_le_mul_of_nonneg_left hderiv_lb hst_pos.le
            linarith
          have herr_qp : (n + 1 : ℝ) * ‖q - p‖ * ω_target ≤ (ε₀ / 4) * (s - t) := by
            rw [hqp_eq, norm_smul, Real.norm_of_nonneg hst_pos.le]
            have h1 : (n + 1 : ℝ) * ((s - t) * ‖V x‖) * ω_target ≤ (n + 1 : ℝ) * ((s - t) * M_V) * ω_target := by
              gcongr; exact hV_bound x
            have h2 : (n + 1 : ℝ) * ((s - t) * M_V) * ω_target = (ε₀ / 4) * (s - t) := by
              dsimp only [ω_target]; first | (field_simp; ring) | field_simp
            linarith
          have hlb := (abs_le.mp hslope).1
          dsimp only [h_aux]
          linarith
    have h_aux_le' : f_h (x + t₁ • V x) - (ε₀ / 4) * t₁ ≤ f_h (x + t₂ • V x) - (ε₀ / 4) * t₂ := h_aux_le
    have hpos4 := mul_pos (show (0 : ℝ) < ε₀ / 4 by linarith) (sub_pos.mpr hlt)
    show f_h (x + t₁ • V x) < f_h (x + t₂ • V x)
    linarith
  -- Apply homeomorph_closure_of_approx
  obtain ⟨e_homeo⟩ := OMA.P_mo_197950.homeomorph_closure_of_approx hB hLip
    hV_cd.continuous hV_bound hL_V hρ₀ hε₀ hε₀_le hδ₀ hM_V hcone
    hδ hε hδ_lt hδ_L hδ_LM hδ_M hε_lt hε_δ hf_h_cont hf_h_close hf_h_mono
  -- Verify hcover for exists_simplicialComplex_sublevel
  have hcover_sub : ∀ y, f_h y ≤ 0 →
      ∃ s ⊆ Z_box, OMA.P_mo_197950.IsKuhnChain s ∧
        y ∈ convexHull ℝ ((s.image (OMA.P_mo_197950.lat h) : Finset E) : Set E) := by
    intro y hy
    have hfy_le : f y ≤ 1 := by
      have h1 := (abs_lt.mp (hf_h_close y)).1
      have h2 : ε₀ * δ / 8 < 1 := by
        have h3 : δ < 1 := by
          have : δ ≤ 1 / (8 * ((L_V : ℝ) + 1)) := (min_le_left _ _).trans (min_le_right _ _)
          have : (0 : ℝ) < (L_V : ℝ) + 1 := by positivity
          have : 1 / (8 * ((L_V : ℝ) + 1)) ≤ 1 / 8 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith [L_V.coe_nonneg]
          linarith
        nlinarith
      linarith [show f_h y ≤ 0 from hy]
    have hynorm : ‖y‖ ≤ max R₀ 0 + ρ₀ + 2 * ε + 2 := by
      have hd_le : OMA.P_mo_197950.signedDist Ω y ≤ 1 + 2 * ε := by
        have h1 := (abs_le.mp (OMA.P_mo_197950.mollifiedDist_dist_le Ω ε hε y)).1
        have hfy' : OMA.P_mo_197950.mollifiedDist Ω ε hε y ≤ 1 := hfy_le
        linarith
      have hinf_le : infDist y (closure Ω) ≤ 1 + 2 * ε := by
        by_cases hycl : y ∈ closure Ω
        · rw [infDist_zero_of_mem hycl]; positivity
        · have h1 : infDist y Ωᶜ = 0 := infDist_zero_of_mem fun hmem => hycl (subset_closure hmem)
          rw [OMA.P_mo_197950.signedDist, h1, sub_zero] at hd_le
          exact hd_le
      obtain ⟨p, hp, hdp⟩ := isClosed_closure.exists_infDist_eq_dist hLip.2.1.nonempty.closure y
      have hpR : ‖p‖ ≤ max R₀ 0 := by
        have := hR₀ hp; rw [mem_closedBall_zero_iff] at this; exact this.trans (le_max_left _ _)
      calc ‖y‖ = dist y 0 := (dist_zero_right y).symm
        _ ≤ dist y p + dist p 0 := dist_triangle _ _ _
        _ = infDist y (closure Ω) + ‖p‖ := by rw [← hdp, dist_zero_right]
        _ ≤ (1 + 2 * ε) + max R₀ 0 := add_le_add hinf_le hpR
        _ ≤ max R₀ 0 + ρ₀ + 2 * ε + 2 := by linarith
    obtain ⟨s, w, hsK, hw, hsum, hy_eq⟩ := OMA.P_mo_197950.kuhn_exists_rep hh y
    have hsZ : s ⊆ Z_box := by
      intro u hu
      rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
      have hyi : |y i| ≤ max R₀ 0 + ρ₀ + 2 * ε + 2 := (PiLp.norm_apply_le y i).trans hynorm
      have hdist_u : |h * (u i : ℝ) - y i| ≤ h := by
        have hyi_eq : y i = ∑ v ∈ s, w v * (h * (v i : ℝ)) := by
          have := congrFun (congrArg (fun z : E => (z : Fin (n + 1) → ℝ)) hy_eq.symm) i
          simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, OMA.P_mo_197950.lat_apply] using this
        rw [hyi_eq]
        have hsub : h * (u i : ℝ) - ∑ v ∈ s, w v * (h * (v i : ℝ)) =
            ∑ v ∈ s, w v * (h * ((u i : ℝ) - (v i : ℝ))) := by
          calc h * (u i : ℝ) - ∑ v ∈ s, w v * (h * (v i : ℝ))
              = (∑ v ∈ s, w v) * (h * (u i : ℝ)) - ∑ v ∈ s, w v * (h * (v i : ℝ)) := by rw [hsum, one_mul]
            _ = ∑ v ∈ s, (w v * (h * (u i : ℝ)) - w v * (h * (v i : ℝ))) := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            _ = ∑ v ∈ s, w v * (h * ((u i : ℝ) - (v i : ℝ))) := by
                apply Finset.sum_congr rfl; intro v _; ring
        rw [hsub]
        calc |∑ v ∈ s, w v * (h * ((u i : ℝ) - (v i : ℝ)))|
            ≤ ∑ v ∈ s, |w v * (h * ((u i : ℝ) - (v i : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ v ∈ s, w v * h := by
              apply Finset.sum_le_sum; intro v hv
              rw [abs_mul, abs_mul, abs_of_pos (hw v hv), abs_of_pos hh]
              have h1 := hsK.2.2 u hu v hv i; have h2 := hsK.2.2 v hv u hu i
              have : |(u i : ℝ) - (v i : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega)
              exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hh.le (by assumption)) (hw v hv).le
          _ = h := by rw [← Finset.sum_mul, hsum, one_mul]
      have hui : |(u i : ℝ)| ≤ R_box / h := by
        rw [le_div_iff₀ hh]
        have := abs_sub_abs_le_abs_sub (h * (u i : ℝ)) (y i)
        rw [abs_mul, abs_of_pos hh] at this
        dsimp only [R_box]; linarith
      have habsK : |(u i : ℝ)| ≤ (K_box : ℝ) := hui.trans (by
        dsimp only [K_box]; push_cast; linarith [Nat.le_ceil (R_box / h)])
      rw [abs_le] at habsK
      exact ⟨by exact_mod_cast habsK.1, by exact_mod_cast habsK.2⟩
    refine ⟨s, hsZ, hsK, ?_⟩
    rw [Finset.mem_convexHull']
    let w' : E → ℝ := fun z => if hz : ∃ u ∈ s, OMA.P_mo_197950.lat h u = z then w (Classical.choose hz) else 0
    have hw'_lat : ∀ u ∈ s, w' (OMA.P_mo_197950.lat h u) = w u := fun u hu => by
      have hex : ∃ u' ∈ s, OMA.P_mo_197950.lat h u' = OMA.P_mo_197950.lat h u := ⟨u, hu, rfl⟩
      simp only [w', dif_pos hex]; rw [OMA.P_mo_197950.lat_injective hh (Classical.choose_spec hex).2]
    refine ⟨w', fun z hz => by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz; rw [hw'_lat u hu]; exact (hw u hu).le,
      by rw [Finset.sum_image (fun a _ b _ hab => OMA.P_mo_197950.lat_injective hh hab), Finset.sum_congr rfl hw'_lat]; exact hsum,
      by rw [Finset.sum_image (fun a _ b _ hab => OMA.P_mo_197950.lat_injective hh hab)]; exact (Finset.sum_congr rfl fun u hu => by rw [hw'_lat u hu]).trans hy_eq⟩
  have hnonzero : ∀ u ∈ Z_box, g (OMA.P_mo_197950.lat h u) ≠ 0 := by
    intro u hu heq
    apply hη_notMem
    rw [Finset.mem_coe]
    refine Finset.mem_image.mpr ⟨u, hu, ?_⟩
    dsimp only [g] at heq; linarith
  obtain ⟨K, hK_fin, hK_space⟩ := OMA.P_mo_197950.exists_simplicialComplex_sublevel hh g K_box hnonzero hcover_sub
  exact ⟨n + 1, K, hK_fin, ⟨(Homeomorph.setCongr hK_space).trans e_homeo⟩⟩

