import OMAStatements.S_mo_103646
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

open OMA.S_mo_103646

namespace OMA.P_mo_103646

open Metric Set
open scoped RealInnerProductSpace ContDiff

noncomputable abbrev e : Space := EuclideanSpace.single 0 1

noncomputable abbrev F : Space → ℝ := ⇑(innerSL ℝ e)

lemma perp_image (R : Space ≃ₗᵢ[ℝ] Space) (u v : Space) (h : R u = v) :
    (R : Space → Space) '' {x | ⟪u, x⟫ = 0} = {x | ⟪v, x⟫ = 0} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [mem_setOf_eq] at *
    rw [← h, LinearIsometryEquiv.inner_map_map]
    exact hx
  · intro hy
    refine ⟨R.symm y, ?_, by simp⟩
    simp only [mem_setOf_eq] at *
    rw [← R.inner_map_map, h, R.apply_symm_apply]
    exact hy

lemma proj_comm (R : Space ≃ₗᵢ[ℝ] Space) (n m : Direction) (h : R n.val = m.val) (x : Space) :
    R (project n x) = project m (R x) := by
  rw [project, project, map_sub, map_smul, ← h, LinearIsometryEquiv.inner_map_map]

lemma contour_image (R : Space ≃ₗᵢ[ℝ] Space) (n m : Direction) (h : R n.val = m.val)
    (S T : Set Space) (hST : (R : Space → Space) '' S = T) :
    (R : Space → Space) '' (project n '' S) = project m '' T := by
  rw [← hST, image_image, image_image]
  exact image_congr (fun x _ => proj_comm R n m h x)

lemma S_eq (n : Direction) :
    {x | F x = 0 ∧ fderiv ℝ F x n.val = 0} = {x | ⟪e, x⟫ = 0 ∧ ⟪e, n.val⟫ = 0} := by
  ext x
  simp only [F, ContinuousLinearMap.fderiv, innerSL_apply_apply, mem_setOf_eq]

lemma contour_empty_iff (n : Direction) : contour F n = ∅ ↔ ⟪e, n.val⟫ ≠ 0 := by
  rw [contour, S_eq, image_eq_empty]
  constructor
  · intro h h0
    have : (0 : Space) ∈ {x : Space | ⟪e, x⟫ = 0 ∧ ⟪e, n.val⟫ = 0} := ⟨inner_zero_right _, h0⟩
    rw [h] at this
    exact this
  · intro h
    ext x
    simp [h]

lemma rel_of (n m : Direction) (h : ⟪e, n.val⟫ = 0 ↔ ⟪e, m.val⟫ = 0) (k : ℕ∞ω) :
    (types F k).r n m := by
  have hnm : ‖n.val‖ = ‖m.val‖ := by
    rw [mem_sphere_zero_iff_norm.mp n.2, mem_sphere_zero_iff_norm.mp m.2]
  let R : Space ≃ₗᵢ[ℝ] Space := Submodule.reflection (ℝ ∙ (n.val - m.val))ᗮ
  have hR : R n.val = m.val := Submodule.reflection_sub hnm
  refine ⟨R.toHomeomorph, ?_, ?_, ?_, ?_⟩
  · rw [LinearIsometryEquiv.coe_toHomeomorph]
    exact R.contDiff
  · rw [← LinearIsometryEquiv.toHomeomorph_symm, LinearIsometryEquiv.coe_toHomeomorph]
    exact R.symm.contDiff
  · rw [LinearIsometryEquiv.coe_toHomeomorph]
    exact perp_image R n.val m.val hR
  · rw [LinearIsometryEquiv.coe_toHomeomorph]
    unfold contour
    apply contour_image R n m hR
    rw [S_eq, S_eq]
    by_cases hn : ⟪e, n.val⟫ = 0
    · have hm := h.mp hn
      have hRe : R e = e := by
        apply Submodule.reflection_mem_subspace_eq_self
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left,
          real_inner_comm, hn, real_inner_comm, hm, sub_zero]
      simp only [hn, hm, and_true]
      exact perp_image R e e hRe
    · have hm : ⟪e, m.val⟫ ≠ 0 := fun hm => hn (h.mpr hm)
      simp [hn, hm]

end OMA.P_mo_103646

open OMA.P_mo_103646 Metric Set in
open scoped RealInnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_103646.main := by
  haveI : CompactSpace Direction := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hrank : 1 < Module.rank ℝ Space := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace]
    norm_num
  haveI : PathConnectedSpace Direction :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 zero_le_one)
  refine ⟨fun f _ k => ⟨inferInstance, inferInstance, ?_, ?_⟩, ?_⟩
  · constructor
    · intro hT n
      have hc := isClosed_singleton (x := Quotient.mk (types f k) n)
      rw [← (isQuotientMap_quotient_mk' (s := types f k)).isClosed_preimage] at hc
      convert hc using 1
      ext m
      exact (Quotient.eq (r := types f k)).symm
    · intro h
      constructor
      intro x
      induction x using Quotient.inductionOn with
      | h n =>
        apply (isQuotientMap_quotient_mk' (s := types f k)).isClosed_preimage.mp
        convert h n using 1
        ext m
        exact Quotient.eq (r := types f k)
  · intro j hj
    have hle : ∀ n m, (types f k).r n m → (types f j).r n m := by
      rintro n m ⟨h, hs, ht, hp, hc⟩
      exact ⟨h, hs.of_le hj, ht.of_le hj, hp, hc⟩
    refine ⟨Quotient.lift (fun n => Quotient.mk (types f j) n)
      (fun a b hab => Quotient.sound (hle a b hab)), ?_, fun n => rfl⟩
    exact Topology.IsQuotientMap.of_comp (f := Quotient.mk (types f k)) continuous_quotient_mk'
      (continuous_quotient_mk'.quotient_lift _) isQuotientMap_quotient_mk'
  · refine ⟨F, ⟨(innerSL ℝ e).contDiff, ?_⟩, fun k => ?_⟩
    · intro x _
      rw [ContinuousLinearMap.fderiv]
      intro t
      exact ⟨t • e, by simp⟩
    · let ne : Direction := ⟨e, by simp⟩
      let n1 : Direction := ⟨EuclideanSpace.single 1 1, by simp⟩
      have he : ⟪e, ne.val⟫ ≠ 0 := by simp [ne]
      have h1 : ⟪e, n1.val⟫ = 0 := by simp [n1, EuclideanSpace.inner_single_left]
      have inv : ∀ n m, (types F k).r n m → (contour F n = ∅ ↔ contour F m = ∅) := by
        rintro n m ⟨h, -, -, -, hc⟩
        rw [← hc, image_eq_empty]
      have cls : ∀ n, Quotient.mk (types F k) n = Quotient.mk _ ne ↔ contour F n = ∅ := by
        intro n
        constructor
        · intro hq
          rw [inv n ne (Quotient.exact hq), contour_empty_iff]
          exact he
        · intro hc
          apply Quotient.sound
          apply rel_of
          rw [contour_empty_iff] at hc
          exact ⟨fun h => absurd h hc, fun h => absurd h he⟩
      have cls1 : ∀ n, Quotient.mk (types F k) n = Quotient.mk _ n1 ↔ ⟪e, n.val⟫ = 0 := by
        intro n
        constructor
        · intro hq
          have h2 := inv n n1 (Quotient.exact hq)
          have h3 : contour F n1 ≠ ∅ := by
            rw [Ne, contour_empty_iff, not_not]
            exact h1
          by_contra hn
          exact h3 (h2.mp ((contour_empty_iff n).mpr hn))
        · intro hn
          apply Quotient.sound
          apply rel_of
          exact ⟨fun _ => h1, fun _ => hn⟩
      refine ⟨Quotient.mk _ ne, Quotient.mk _ n1, ?_, ?_, ?_, ?_, cls⟩
      · intro hq
        exact he ((cls1 ne).mp hq)
      · intro c
        induction c using Quotient.inductionOn with
        | h n =>
          by_cases hn : ⟪e, n.val⟫ = 0
          · right
            exact (cls1 n).mpr hn
          · left
            apply Quotient.sound
            apply rel_of
            exact ⟨fun h => absurd h hn, fun h => absurd h he⟩
      · rw [← (isQuotientMap_quotient_mk' (s := types F k)).isOpen_preimage]
        have hpre : (Quotient.mk (types F k)) ⁻¹' {Quotient.mk _ ne}
            = {n : Direction | ⟪e, n.val⟫ ≠ 0} := by
          ext n
          simp only [mem_preimage, mem_singleton_iff, mem_setOf_eq]
          rw [← contour_empty_iff]
          exact cls n
        erw [hpre]
        exact isOpen_ne_fun (continuous_const.inner continuous_subtype_val) continuous_const
      · rw [← (isQuotientMap_quotient_mk' (s := types F k)).isOpen_preimage]
        have hpre : (Quotient.mk (types F k)) ⁻¹' {Quotient.mk _ n1}
            = {n : Direction | ⟪e, n.val⟫ = 0} := by
          ext n
          simp only [mem_preimage, mem_singleton_iff, mem_setOf_eq]
          exact cls1 n
        erw [hpre]
        intro hopen
        have hcl : IsClosed {n : Direction | ⟪e, n.val⟫ = 0} :=
          isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const
        rcases isClopen_iff.mp ⟨hcl, hopen⟩ with h0 | h0
        · have : n1 ∈ {n : Direction | ⟪e, n.val⟫ = 0} := h1
          rw [h0] at this
          exact this
        · have : ne ∈ {n : Direction | ⟪e, n.val⟫ = 0} := by rw [h0]; exact mem_univ _
          exact he this
