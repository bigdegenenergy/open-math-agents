import OMAStatements.S_mo_363506
import Mathlib.Analysis.Complex.Liouville

open OMA.S_mo_363506
open Set Filter Function
open scoped Topology

namespace OMA.P_mo_363506

theorem extend_bounded (F : Finset ℂ) (g : ℂ → ℂ)
    (hd : DifferentiableOn ℂ g (F : Set ℂ)ᶜ)
    (hb : ∀ z, z ∉ F → ‖g z‖ ≤ 1) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z, ‖f z‖ ≤ 1) ∧ (∀ z, z ∉ F → f z = g z) := by
  classical
  induction F using Finset.induction_on generalizing g with
  | empty =>
    exact ⟨g, differentiableOn_univ.mp (by simpa using hd),
      fun z => hb z (by simp), fun _ _ => rfl⟩
  | @insert a F ha ih =>
    let s : Set ℂ := (F : Set ℂ)ᶜ
    have hs : IsOpen s := (Finset.finite_toSet F).isClosed.isOpen_compl
    have has : a ∈ s := ha
    have he : s \ {a} = ((↑(insert a F)) : Set ℂ)ᶜ := by
      ext z
      simp [s, Finset.mem_insert, not_or, and_comm]
    let L := limUnder (𝓝[≠] a) g
    let u := update g a L
    have hu : DifferentiableOn ℂ u s := by
      apply Complex.differentiableOn_update_limUnder_of_bddAbove (hs.mem_nhds has)
      · rwa [he]
      · refine ⟨1, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        rw [he] at hz
        exact hb z hz
    have hL : ‖L‖ ≤ 1 := by
      have hlim : Tendsto g (𝓝[≠] a) (𝓝 L) :=
        continuousAt_update_same.mp (hu.differentiableAt (hs.mem_nhds has)).continuousAt
      apply le_of_tendsto hlim.norm
      have hnear : ∀ᶠ z in 𝓝[≠] a, z ∈ s :=
        eventually_nhdsWithin_of_eventually_nhds (hs.mem_nhds has)
      filter_upwards [hnear, eventually_mem_nhdsWithin (a := a) (s := ({a} : Set ℂ)ᶜ)] with z hz hza
      have hz' : z ∈ s \ {a} := ⟨hz, hza⟩
      rw [he] at hz'
      exact hb z hz'
    have hub : ∀ z, z ∉ F → ‖u z‖ ≤ 1 := by
      intro z hz
      by_cases hza : z = a
      · subst z
        simpa [u] using hL
      · rw [show u z = g z from update_of_ne hza L g]
        exact hb z (by simp [Finset.mem_insert, hza, hz])
    obtain ⟨f, hf, hfb, hfu⟩ := ih u hu hub
    refine ⟨f, hf, hfb, fun z hz => ?_⟩
    have hz' : z ≠ a ∧ z ∉ F := by simpa [Finset.mem_insert, not_or] using hz
    exact (hfu z hz'.2).trans (update_of_ne hz'.1 L g)

end OMA.P_mo_363506

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363506.main) := by
  rintro ⟨F, g, hd, hb, hsurj⟩
  obtain ⟨f, hf, hfb, hfg⟩ := OMA.P_mo_363506.extend_bounded F g hd
    (fun z hz => le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hb z hz))
  have hbound : Bornology.IsBounded (range f) := by
    refine Metric.isBounded_closedBall.subset (show range f ⊆ Metric.closedBall 0 1 from ?_)
    rintro _ ⟨z, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hfb z
  obtain ⟨x, hx, hx0⟩ := hsurj 0 (by simp [Metric.mem_ball])
  obtain ⟨y, hy, hy1⟩ := hsurj (1 / 2) (by
    simp [Metric.mem_ball, dist_zero_right, norm_div]
    norm_num)
  have he := hf.apply_eq_apply_of_bounded hbound x y
  rw [hfg x hx, hfg y hy, hx0, hy1] at he
  norm_num at he
