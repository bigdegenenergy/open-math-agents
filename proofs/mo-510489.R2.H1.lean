import OMAReductions.R_mo_510489_R2
import Mathlib

-- Credit: @bigdegenenergy

open Set
open scoped BigOperators
open OMA.S_mo_510489 (Plane Curve IsPath IsCrosscut remainder LengthLE ComponentsQuasiconvex)

namespace LShapeCrosscut

private theorem affine_length (x y : Plane) :
    LengthLE (fun t : ℝ => x + t • (y - x)) (dist x y) := by
  intro n t hm h₀ h₁
  have step (i : Fin n) :
      dist (x + t i.castSucc • (y - x)) (x + t i.succ • (y - x)) =
        (t i.succ - t i.castSucc) * dist x y := by
    have hi : i.castSucc < i.succ := by
      change i.val < i.val + 1
      omega
    rw [dist_comm x y, dist_eq_norm, dist_eq_norm]
    have he : x + t i.castSucc • (y - x) - (x + t i.succ • (y - x)) =
        (t i.castSucc - t i.succ) • (y - x) := by
      rw [sub_smul]
      abel
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hm hi).le)]
    ring
  have ht : (∑ i : Fin n, (t i.succ - t i.castSucc)) = 1 := by
    rw [Finset.sum_sub_distrib]
    have hs := Fin.sum_univ_succ t
    rw [Fin.sum_univ_castSucc t, h₀, h₁] at hs
    linarith
  simp only [step, ← Finset.sum_mul, ht, one_mul, le_refl]

private theorem convex_path {W : Set Plane} (hW : Convex ℝ W) {x y : Plane}
    (hx : x ∈ W) (hy : y ∈ W) :
    ∃ γ : Curve, IsPath W x y γ ∧ LengthLE γ (dist x y) := by
  refine ⟨fun t => x + t • (y - x), ⟨?_, ?_, by simp, by simp⟩, affine_length x y⟩
  · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  · intro t ht
    have hm : (1 - t) • x + t • y ∈ W :=
      hW hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    change x + t • (y - x) ∈ W
    convert hm using 1
    rw [smul_sub, sub_smul, one_smul]
    abel

private theorem coord_cont (i : Fin 2) : Continuous (fun p : Plane => p i) :=
  PiLp.continuous_apply _ _ i

private theorem coord_lin (i : Fin 2) : IsLinearMap ℝ (fun p : Plane => p i) :=
  ⟨fun _ _ => PiLp.add_apply _ _ _ i, fun _ _ => PiLp.smul_apply _ _ _ i⟩

private theorem zero_on_path {V : Set Plane} {x y : Plane} {f : Curve}
    (hf : IsPath V x y f) (hx : x 0 < 0 ∧ 0 < y 0 ∨ 0 < x 0 ∧ y 0 < 0) :
    ∃ p ∈ V, p 0 = 0 := by
  have hc : ContinuousOn (fun t => (f t) 0) (Icc (0 : ℝ) 1) :=
    (coord_cont 0).comp_continuousOn hf.1
  have hm : (0 : ℝ) ∈ (fun t => (f t) 0) '' Icc (0 : ℝ) 1 := by
    rcases hx with h | h
    · apply intermediate_value_Icc (by norm_num) hc
      rw [mem_Icc, hf.2.2.1, hf.2.2.2]
      exact ⟨h.1.le, h.2.le⟩
    · apply intermediate_value_Icc' (by norm_num) hc
      rw [mem_Icc, hf.2.2.1, hf.2.2.2]
      exact ⟨h.2.le, h.1.le⟩
  obtain ⟨t, ht, hz⟩ := hm
  exact ⟨f t, hf.2.1 ht, hz⟩

end LShapeCrosscut

open LShapeCrosscut

theorem OMA.solution : OMA.R_mo_510489_R2.H1 := by
  intro a b c d ha hb hc hd
  dsimp only
  let R : Set Plane := {p | -a < p 0 ∧ p 0 < b ∧ -c < p 1 ∧ p 1 < d}
  let U : Set Plane := {p | p ∈ R ∧ (p 0 < 0 ∨ p 1 < 0)}
  let A : Set Plane := {p | p ∈ R ∧ p 0 < 0}
  let B : Set Plane := {p | p ∈ R ∧ (0 < p 0 ∧ p 1 < 0)}
  let S : Set Plane := {p | p 0 = 0 ∧ -c < p 1 ∧ p 1 < 0}
  let e : Plane := EuclideanSpace.single 1 1
  let γ : Curve := fun t => (c * t - c) • e
  have hUeq : U = {p : Plane | -a < p 0 ∧ p 0 < b ∧ -c < p 1 ∧ p 1 < d ∧
      (p 0 < 0 ∨ p 1 < 0)} := by
    ext p
    simp only [U, R, mem_ofPred_eq, and_assoc]
  rw [← hUeq]
  change ∃ f : Curve, IsCrosscut U f ∧ f '' Ioo 0 1 = S ∧
    IsOpen (remainder U {f}) ∧ ComponentsQuasiconvex (remainder U {f}) 1
  have hR : IsOpen R :=
    (isOpen_lt continuous_const (coord_cont 0)).inter
      ((isOpen_lt (coord_cont 0) continuous_const).inter
        ((isOpen_lt continuous_const (coord_cont 1)).inter
          (isOpen_lt (coord_cont 1) continuous_const)))
  have hU : IsOpen U := hR.inter
    ((isOpen_lt (coord_cont 0) continuous_const).union
      (isOpen_lt (coord_cont 1) continuous_const))
  have hγ : Continuous γ :=
    ((continuous_const.mul continuous_id).sub continuous_const).smul continuous_const
  have hγ₀ (t : ℝ) : (γ t) 0 = 0 := by
    simp [γ, e, PiLp.smul_apply]
  have hγ₁ (t : ℝ) : (γ t) 1 = c * t - c := by
    simp [γ, e, PiLp.smul_apply, smul_eq_mul]
  have hS : γ '' Ioo 0 1 = S := by
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      change (γ t) 0 = 0 ∧ -c < (γ t) 1 ∧ (γ t) 1 < 0
      rw [hγ₀, hγ₁]
      exact ⟨rfl, by linarith [mul_pos hc ht.1], by linarith [mul_lt_mul_of_pos_left ht.2 hc]⟩
    · rintro (hp : p 0 = 0 ∧ -c < p 1 ∧ p 1 < 0)
      let t := (p 1 + c) / c
      refine ⟨t, ⟨div_pos (by linarith [hp.2.1]) hc, (div_lt_one hc).mpr (by linarith [hp.2.2])⟩, ?_⟩
      ext i
      fin_cases i
      · exact (hγ₀ t).trans hp.1.symm
      · change (γ t) 1 = p 1
        rw [hγ₁]
        dsimp [t]
        field_simp [hc.ne']
        <;> ring
  have hSU : S ⊆ U := by
    rintro p (hp : p 0 = 0 ∧ -c < p 1 ∧ p 1 < 0)
    exact ⟨⟨by linarith [hp.1], by linarith [hp.1], hp.2.1, hp.2.2.trans hd⟩,
      Or.inr hp.2.2⟩
  have hclosure {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ closure U := by
    apply closure_mono hSU
    rw [← hS]
    apply closure_subset_preimage_closure_image hγ
    rwa [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  have hcut : IsCrosscut U γ := by
    refine ⟨hγ.continuousOn, ?_, ?_, ?_, ?_⟩
    · intro s _ t _ hst
      have he := congrArg (fun p : Plane => p 1) hst
      change (γ s) 1 = (γ t) 1 at he
      rw [hγ₁, hγ₁] at he
      exact mul_left_cancel₀ hc.ne' (by linarith only [he])
    · rw [hU.frontier_eq]
      refine ⟨hclosure (by norm_num), ?_⟩
      intro h
      have hh : -c < (γ 0) 1 := h.1.2.2.1
      rw [hγ₁, mul_zero, zero_sub] at hh
      exact (lt_irrefl _) hh
    · rw [hU.frontier_eq]
      refine ⟨hclosure (by norm_num), ?_⟩
      intro h
      have hh : (γ 1) 0 < 0 ∨ (γ 1) 1 < 0 := h.2
      simp only [hγ₀, hγ₁, mul_one, sub_self, lt_irrefl, or_false] at hh
    · intro t ht
      exact hSU (hS ▸ mem_image_of_mem γ ht)
  have hV : remainder U {γ} = A ∪ B := by
    have hsingle : (⋃ f ∈ ({γ} : Set Curve), f '' Ioo 0 1) = S := by simpa using hS
    unfold remainder
    rw [hsingle]
    ext p
    change ((p ∈ R ∧ (p 0 < 0 ∨ p 1 < 0)) ∧ ¬ (p 0 = 0 ∧ -c < p 1 ∧ p 1 < 0)) ↔
      (p ∈ R ∧ p 0 < 0) ∨ (p ∈ R ∧ (0 < p 0 ∧ p 1 < 0))
    have hp : p ∈ R → -c < p 1 := fun h => h.2.2.1
    rcases lt_trichotomy (p 0) 0 with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp only [h, lt_irrefl, false_or, true_and, false_and, and_false, or_false, iff_false]
      rintro ⟨⟨hr, hy⟩, hn⟩
      exact hn ⟨hp hr, hy⟩
    · simp [h, h.ne', not_lt.mpr h.le]
  refine ⟨γ, hcut, hS, ?_, ?_⟩
  · rw [hV]
    exact (hR.inter (isOpen_lt (coord_cont 0) continuous_const)).union
      (hR.inter ((isOpen_lt continuous_const (coord_cont 0)).inter
        (isOpen_lt (coord_cont 1) continuous_const)))
  · rw [hV]
    have hRc : Convex ℝ R :=
      (convex_halfSpace_gt (coord_lin 0) (-a)).inter
        ((convex_halfSpace_lt (coord_lin 0) b).inter
          ((convex_halfSpace_gt (coord_lin 1) (-c)).inter
            (convex_halfSpace_lt (coord_lin 1) d)))
    have hAc : Convex ℝ A := hRc.inter (convex_halfSpace_lt (coord_lin 0) 0)
    have hBc : Convex ℝ B := hRc.inter ((convex_halfSpace_gt (coord_lin 0) 0).inter
      (convex_halfSpace_lt (coord_lin 1) 0))
    have hneg {p : Plane} (h : p ∈ A) : p 0 < 0 := h.2
    have hpos {p : Plane} (h : p ∈ B) : 0 < p 0 := h.2.1
    have hnz {p : Plane} (h : p ∈ A ∪ B) : p 0 ≠ 0 :=
      h.elim (fun h => (hneg h).ne) (fun h => (hpos h).ne')
    intro x hx y hy ⟨f, hf⟩ ε hε
    have same : (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) := by
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact Or.inl ⟨hx, hy⟩
      · obtain ⟨p, hp, hz⟩ := zero_on_path hf (Or.inl ⟨hneg hx, hpos hy⟩)
        exact (hnz hp hz).elim
      · obtain ⟨p, hp, hz⟩ := zero_on_path hf (Or.inr ⟨hpos hx, hneg hy⟩)
        exact (hnz hp hz).elim
      · exact Or.inr ⟨hx, hy⟩
    have hpath {W : Set Plane} (hW : Convex ℝ W) (hs : W ⊆ A ∪ B)
        (hxW : x ∈ W) (hyW : y ∈ W) :
        ∃ g : Curve, IsPath (A ∪ B) x y g ∧ LengthLE g (1 * dist x y + ε) := by
      obtain ⟨g, hg, hl⟩ := convex_path hW hxW hyW
      refine ⟨g, ⟨hg.1, fun _ ht => hs (hg.2.1 ht), hg.2.2⟩, ?_⟩
      intro n t hm h₀ h₁
      exact (hl n t hm h₀ h₁).trans (by linarith)
    rcases same with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact hpath hAc subset_union_left hx hy
    · exact hpath hBc subset_union_right hx hy
