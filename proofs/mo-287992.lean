import OMAStatements.S_mo_287992
import Mathlib

open OMA.S_mo_287992

open Set Topology Filter

namespace OMA.P_mo_287992

lemma holo_tendsto {n : ℕ} {Z : Set (Point n)} {g : Point n → ℂ} (hg : Holomorphic Z g)
    {x : Point n} (hx : x ∈ Z) : Tendsto g (𝓝[Z] x) (𝓝 (g x)) := by
  obtain ⟨G, hG, hgG⟩ := hg x hx
  have hGx : g x = G x := hgG.eq_of_nhdsWithin hx
  have hc : ContinuousAt G x := hG.self_of_nhds.continuousAt
  rw [hGx]
  exact (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' hgG.symm

lemma holo_coord {n : ℕ} (Z : Set (Point n)) (i : Fin n) :
    Holomorphic Z (fun y => y i) := by
  intro x _
  exact ⟨fun y => y i, Eventually.of_forall (fun y => differentiableAt_apply i y),
    EventuallyEq.rfl⟩

lemma hull_bdd {n : ℕ} (Z K : Set (Point n)) (hK : IsCompact K) :
    Bornology.IsBounded (HolHull Z K) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  refine isBounded_iff_forall_norm_le.2 ⟨max C 0, fun z hz => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 (fun i => ?_)
  have := hz.2 (fun y => y i) (holo_coord Z i) C
    (fun w hw => (norm_le_pi_norm w i).trans (hC w hw))
  exact this.trans (le_max_left _ _)

lemma closure_hull_inter {n r : ℕ} (U : Set (Point n)) (f : Fin r → Point n → ℂ)
    (hU : IsOpen U) (hf : ∀ i, DifferentiableOn ℂ (f i) U) (K : Set (Point n))
    {x : Point n} (hxU : x ∈ U) (hx : x ∈ closure (HolHull (ZeroLocus U f) K)) :
    x ∈ HolHull (ZeroLocus U f) K := by
  have hne : (𝓝[HolHull (ZeroLocus U f) K] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have hxZ : x ∈ ZeroLocus U f := by
    refine ⟨hxU, fun i => ?_⟩
    have hc : ContinuousAt (f i) x := ((hf i).differentiableAt (hU.mem_nhds hxU)).continuousAt
    have h1 : Tendsto (f i) (𝓝[HolHull (ZeroLocus U f) K] x) (𝓝 (f i x)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (f i) (𝓝[HolHull (ZeroLocus U f) K] x) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hy.1.2 i).symm
    exact tendsto_nhds_unique h1 h2
  refine ⟨hxZ, fun g hg c hc => ?_⟩
  have h1 : Tendsto g (𝓝[HolHull (ZeroLocus U f) K] x) (𝓝 (g x)) :=
    (holo_tendsto hg hxZ).mono_left (nhdsWithin_mono _ (fun z hz => hz.1))
  have h2 : Tendsto (fun y => ‖g y‖) (𝓝[HolHull (ZeroLocus U f) K] x) (𝓝 ‖g x‖) := h1.norm
  apply le_of_tendsto h2
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact hy.2 g hg c hc

lemma part2_K {n r : ℕ} (U : Set (Point n)) (f : Fin r → Point n → ℂ)
    (hU : IsOpen U) (hf : ∀ i, DifferentiableOn ℂ (f i) U) (K : Set (Point n))
    (hK : IsCompact K) :
    IsCompact (HolHull (ZeroLocus U f) K) ↔
      Disjoint (closure (HolHull (ZeroLocus U f) K)) (frontier U) := by
  have hHU : HolHull (ZeroLocus U f) K ⊆ U := fun z hz => hz.1.1
  constructor
  · intro hc
    rw [hc.isClosed.closure_eq, Set.disjoint_left]
    intro x hx hxf
    rw [hU.frontier_eq] at hxf
    exact hxf.2 (hHU hx)
  · intro hd
    apply Metric.isCompact_of_isClosed_isBounded _ (hull_bdd _ _ hK)
    apply isClosed_of_closure_subset
    intro x hx
    have hxU : x ∈ U := by
      by_contra hxU
      have : x ∈ frontier U := by
        rw [hU.frontier_eq]; exact ⟨closure_mono hHU hx, hxU⟩
      exact Set.disjoint_left.1 hd hx this
    exact closure_hull_inter U f hU hf K hxU hx

def phi (t w : ℂ) : Point 2 := fun i => if i = 0 then w else t

lemma phi_diff (t : ℂ) : Differentiable ℂ (phi t) := by
  intro w
  apply differentiableAt_pi.2
  intro i
  by_cases h : i = 0
  · simp only [phi, h, if_true]; exact differentiableAt_id
  · simp only [phi, h, if_false]; exact differentiableAt_const _

lemma phi_cont : Continuous (fun t : ℂ => phi t 0) := by
  apply continuous_pi
  intro i
  by_cases h : i = 0
  · simp only [phi, h, if_true]; exact continuous_const
  · simp only [phi, h, if_false]; exact continuous_id

lemma phi_one (t w : ℂ) : phi t w 1 = t := by simp [phi]
lemma phi_zero (t w : ℂ) : phi t w 0 = w := by simp [phi]

lemma part1 : ∃ (n r : ℕ) (U : Set (Point n)) (f : Fin r → Point n → ℂ),
      IsOpen U ∧ IsConnected U ∧ (∀ i, DifferentiableOn ℂ (f i) U) ∧
      ¬ Stein (ZeroLocus U f) := by
  refine ⟨2, 0, {0}ᶜ, fun i => i.elim0, isOpen_compl_singleton, ?_, fun i => i.elim0, ?_⟩
  · apply isConnected_compl_singleton_of_one_lt_rank
    rw [rank_pi]
    simp only [Complex.rank_real_complex, Cardinal.sum_const, Cardinal.mk_fin,
      Cardinal.lift_ofNat, Cardinal.lift_id]
    exact_mod_cast (show (1 : ℕ) < 2 * 2 by norm_num)
  · set Z := ZeroLocus ({0}ᶜ : Set (Point 2)) (fun i : Fin 0 => i.elim0) with hZdef
    have hZ : ∀ z : Point 2, z ≠ 0 → z ∈ Z := fun z hz => ⟨hz, fun i => i.elim0⟩
    have hZo : IsOpen Z := by
      have : Z = {0}ᶜ := by
        ext z; exact ⟨fun h => h.1, fun h => hZ z h⟩
      rw [this]; exact isOpen_compl_singleton
    intro hS
    set K : Set (Point 2) := {z | ‖z 0‖ = 1 ∧ ‖z 1‖ ≤ 1} with hKdef
    have hKZ : K ⊆ Z := by
      intro z hz
      apply hZ
      rintro rfl
      simp [hKdef] at hz
    have hKc : IsCompact K := by
      apply (isCompact_closedBall (0 : Point 2) 1).of_isClosed_subset
      · exact (isClosed_eq (continuous_apply 0).norm continuous_const).inter
          (isClosed_le (continuous_apply 1).norm continuous_const)
      · intro z hz
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_two]
        exact ⟨hz.1.le, hz.2⟩
    have hH := hS K hKZ hKc
    have hmem : ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ 1 → phi t 0 ∈ HolHull Z K := by
      intro t ht0 ht1
      have hne : ∀ w, phi t w ∈ Z := by
        intro w; apply hZ; intro h
        have := congrFun h 1
        rw [phi_one] at this
        exact ht0 this
      refine ⟨hne 0, fun g hg c hc => ?_⟩
      have hgd : ∀ w, DifferentiableAt ℂ g (phi t w) := by
        intro w
        obtain ⟨G, hG, hgG⟩ := hg (phi t w) (hne w)
        rw [hZo.nhdsWithin_eq (hne w)] at hgG
        exact hG.self_of_nhds.congr_of_eventuallyEq hgG
      have hFd : Differentiable ℂ (fun w => g (phi t w)) :=
        fun w => (hgd w).comp w (phi_diff t w)
      have := Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball)
        (hFd.diffContOnCl (s := Metric.ball (0 : ℂ) 1)) (C := c) ?_
        (subset_closure (Metric.mem_ball_self one_pos))
      · exact this
      · intro w hw
        rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hw
        apply hc
        exact ⟨by rw [phi_zero]; exact hw, by rw [phi_one]; exact ht1⟩
    have h0 : (0 : Point 2) ∈ closure (HolHull Z K) := by
      have ht : Tendsto (fun t : ℂ => phi t 0) (𝓝[≠] 0) (𝓝 0) := by
        have : phi 0 0 = 0 := by funext i; simp [phi]
        rw [← this]
        exact phi_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      apply mem_closure_of_tendsto ht
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)] with t ht0 ht1
      exact hmem t ht0 (mem_closedBall_zero_iff.1 ht1)
    have := hH.isClosed.closure_eq ▸ h0
    exact this.1.1 rfl

end OMA.P_mo_287992

theorem OMA.solution : type_of% @OMA.S_mo_287992.main := by
  refine ⟨OMA.P_mo_287992.part1, fun n r U f hU _ hf => ?_⟩
  exact forall₂_congr fun K _ => imp_congr_right fun hK => OMA.P_mo_287992.part2_K U f hU hf K hK
