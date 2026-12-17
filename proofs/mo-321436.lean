import OMAStatements.S_mo_321436
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Convex

open OMA.S_mo_321436

namespace OMA.P_mo_321436

open Set Topology

theorem not_bih (U : Set SurfaceModel) (c : ℂ) (hc : ∀ z ∈ U, 1 < ‖z.1 - c‖)
    (p q : SurfaceModel) (hp : p ∈ U) (hq : q ∈ U) (hpq : p.1 ≠ q.1) :
    ¬ Biholomorphic univ U := by
  rintro ⟨f, g, hf, hg, hinv, hdf, hdg⟩
  have hne : ∀ w, (f w).1 - c ≠ 0 := by
    intro w h
    have := hc _ (hf (mem_univ w))
    rw [h, norm_zero] at this
    linarith
  set h : SurfaceModel → ℂ := fun w => ((f w).1 - c)⁻¹ with hh
  have hd : Differentiable ℂ h := by
    intro w
    have hfw : DifferentiableAt ℂ f w :=
      (hdf w (mem_univ w)).differentiableAt (by simp)
    exact ((hfw.fst).sub_const c).inv (hne w)
  have hb : Bornology.IsBounded (range h) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, ?_⟩
    rintro _ ⟨w, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, hh, norm_inv]
    have := hc _ (hf (mem_univ w))
    exact (inv_le_one₀ (by linarith)).2 this.le
  have key := hd.apply_eq_apply_of_bounded hb (g p) (g q)
  simp only [hh] at key
  have e1 : f (g p) = p := hinv.2 hp
  have e2 : f (g q) = q := hinv.2 hq
  rw [e1, e2] at key
  have := inv_injective key
  exact hpq (by linear_combination this)

end OMA.P_mo_321436

open Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_321436.main := by
  let e : SurfaceModel ≃L[ℝ] (ℝ × ℝ) × ℂ :=
    Complex.equivRealProdCLM.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)
  have he : ∀ z : SurfaceModel, (e z).1.1 = z.1.re := fun z => rfl
  refine ⟨{w : ℂ | w.re < 1} ×ˢ univ, {w : ℂ | -1 < w.re} ×ˢ univ, univ, e, ?_⟩
  simp only [he]
  refine ⟨?_, ?_, ?_, ?_, isOpen_univ, isConnected_univ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (isOpen_lt Complex.continuous_re continuous_const).prod isOpen_univ
  · refine IsConnected.prod ⟨⟨0, by simp⟩, (convex_halfSpace_re_lt 1).isPreconnected⟩
      isConnected_univ
  · exact (isOpen_lt continuous_const Complex.continuous_re).prod isOpen_univ
  · refine IsConnected.prod ⟨⟨0, by simp⟩, (convex_halfSpace_re_gt (-1)).isPreconnected⟩
      isConnected_univ
  · exact ⟨(0, 0), by simp⟩
  · ext z; simp only [mem_inter_iff, mem_prod, mem_setOf_eq, mem_univ, and_true]
    constructor <;> rintro ⟨-, h⟩ <;> exact ⟨by rw [h]; norm_num, h⟩
  · refine ⟨subset_univ _, subset_univ _, ?_⟩
    apply IsClosedMap.isQuotientMap
    · apply IsClosedMap.sumElim
      · have hAc : IsClosed (({w : ℂ | w.re < 1} ×ˢ univ) ∩ {z : SurfaceModel | z.1.re ≤ 0}) := by
          convert isClosed_le (Complex.continuous_re.comp continuous_fst) continuous_const
            using 1
          ext z; simp only [mem_inter_iff, mem_prod, mem_setOf_eq, mem_univ, and_true,
            Function.comp_apply]
          constructor
          · exact fun h => h.2
          · intro h; exact ⟨by linarith, h⟩
        exact hAc.isClosedMap_inclusion _
      · have hBc : IsClosed (({w : ℂ | -1 < w.re} ×ˢ univ) ∩ {z : SurfaceModel | 0 ≤ z.1.re}) := by
          convert isClosed_le continuous_const (Complex.continuous_re.comp continuous_fst)
            using 1
          ext z; simp only [mem_inter_iff, mem_prod, mem_setOf_eq, mem_univ, and_true,
            Function.comp_apply]
          constructor
          · exact fun h => h.2
          · intro h; exact ⟨by linarith, h⟩
        exact hBc.isClosedMap_inclusion _
    · exact continuous_sum_dom.2 ⟨continuous_inclusion (subset_univ _),
        continuous_inclusion (subset_univ _)⟩
    · rintro ⟨z, -⟩
      rcases le_total z.1.re 0 with h | h
      · exact ⟨Sum.inl ⟨z, ⟨by simp; linarith, by simp⟩, h⟩, rfl⟩
      · exact ⟨Sum.inr ⟨z, ⟨by simp; linarith, by simp⟩, h⟩, rfl⟩
  · refine OMA.P_mo_321436.not_bih _ 2 ?_ (0, 0) (-1, 0) (by simp) (by simp) (by norm_num)
    rintro z ⟨hz, -⟩
    simp only [mem_setOf_eq] at hz
    calc (1 : ℝ) < |(z.1 - 2).re| := by
          rw [Complex.sub_re]; simp; rw [abs_of_neg (by linarith)]; linarith
      _ ≤ ‖z.1 - 2‖ := Complex.abs_re_le_norm _
  · refine OMA.P_mo_321436.not_bih _ (-2) ?_ (0, 0) (1, 0) (by simp) (by simp) (by norm_num)
    rintro z ⟨hz, -⟩
    simp only [mem_setOf_eq] at hz
    calc (1 : ℝ) < |(z.1 - -2).re| := by
          rw [Complex.sub_re]; simp; rw [abs_of_pos (by linarith)]; linarith
      _ ≤ ‖z.1 - -2‖ := Complex.abs_re_le_norm _
