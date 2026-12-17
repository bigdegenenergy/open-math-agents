import OMAStatements.S_mo_412675

open OMA.S_mo_412675 Set
open scoped ContDiff

namespace OMA.P_mo_412675

private def forward (t : ℝ) : ℝ := t + 2

private def backward (t : ℝ) : ℝ := 3 - t

private lemma forward_image : forward '' cube = Icc 2 3 := by
  ext x
  constructor
  · rintro ⟨t, ⟨h₀, h₁⟩, rfl⟩
    change 2 ≤ t + 2 ∧ t + 2 ≤ 3
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₂, h₃⟩
    refine ⟨x - 2, ⟨by linarith, by linarith⟩, ?_⟩
    unfold forward
    ring

private lemma backward_image : backward '' cube = Icc 2 3 := by
  ext x
  constructor
  · rintro ⟨t, ⟨h₀, h₁⟩, rfl⟩
    change 2 ≤ 3 - t ∧ 3 - t ≤ 3
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₂, h₃⟩
    refine ⟨3 - x, ⟨by linarith, by linarith⟩, ?_⟩
    unfold backward
    ring

private lemma forward_deriv (t : ℝ) : deriv forward t = 1 := by
  change deriv (fun y : ℝ => y + 2) t = 1
  simpa only [id_eq, deriv_id] using
    (deriv_add_const (f := id) (x := t) (2 : ℝ))

private lemma backward_deriv (t : ℝ) : deriv backward t = -1 :=
  deriv_const_sub_id 3

private lemma admissible_pair (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (eg : Isometry g)
    (dg : ∀ t, deriv g t ≠ 0) (ig : g '' cube = Icc 2 3) :
    admissible [(1, id), (1, g)] := by
  have hsep : Disjoint (id '' cube) (g '' cube) := by
    rw [image_id, ig, Set.disjoint_left]
    intro x hx hy
    exact (show ¬ (2 : ℝ) ≤ 1 by norm_num) (hy.1.trans hx.2)
  constructor
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨Or.inl rfl, contDiff_id.contDiffOn, Topology.IsEmbedding.subtypeVal, by simp⟩
    · exact ⟨Or.inl rfl, hg.contDiffOn, eg.isEmbedding.comp
        Topology.IsEmbedding.subtypeVal, fun t _ => dg t⟩
  · apply List.Pairwise.cons
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      exact ⟨hsep.mono (image_mono Ioo_subset_Icc_self) (image_mono Ioo_subset_Icc_self),
        Or.inl hsep⟩
    · exact List.pairwise_singleton _ _

private lemma forward_admissible : admissible [(1, id), (1, forward)] := by
  apply admissible_pair forward (contDiff_id.add contDiff_const) _ _ forward_image
  · apply Isometry.of_dist_eq
    intro x y
    simp only [forward, Real.dist_eq]
    rw [show x + 2 - (y + 2) = x - y by ring]
  · intro t
    rw [forward_deriv]
    norm_num

private lemma backward_admissible : admissible [(1, id), (1, backward)] := by
  apply admissible_pair backward (contDiff_const.sub contDiff_id) _ _ backward_image
  · apply Isometry.of_dist_eq
    intro x y
    simp only [backward, Real.dist_eq]
    rw [show 3 - x - (3 - y) = -(x - y) by ring, abs_neg]
  · intro t
    rw [backward_deriv]
    norm_num

private lemma same_image : imageSet [(1, id), (1, forward)] =
    imageSet [(1, id), (1, backward)] := by
  have pair_image (g : ℝ → ℝ) : imageSet [(1, id), (1, g)] = cube ∪ (g '' cube) := by
    ext x
    simp [imageSet]
  rw [pair_image, pair_image, forward_image, backward_image]

private lemma forward_integral : chainIntegral [(1, id), (1, forward)] (fun _ => 1) = 2 := by
  norm_num [chainIntegral, deriv_id, forward_deriv, intervalIntegral.integral_const]

private lemma backward_integral : chainIntegral [(1, id), (1, backward)] (fun _ => 1) = 0 := by
  norm_num [chainIntegral, deriv_id, backward_deriv, intervalIntegral.integral_const]

theorem insufficient : ¬ (type_of% @main) := by
  intro h
  obtain ⟨ε, _, hε⟩ := h _ _ forward_admissible backward_admissible same_image
  have heq := hε (fun _ => 1) contDiff_const
  rw [forward_integral, backward_integral, mul_zero] at heq
  norm_num at heq

end OMA.P_mo_412675

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412675.main) :=
  OMA.P_mo_412675.insufficient
