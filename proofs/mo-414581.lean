import OMAStatements.S_mo_414581
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

open OMA.S_mo_414581

namespace OMA.P_mo_414581

theorem separate {D : Type*} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    {a b : D} (hab : a ≠ b) : ∃ f : C(D, ℝ), f a ≠ f b := by
  have hd : Disjoint ({a} : Set D) {b} :=
    Set.disjoint_singleton_left.mpr (by simpa using hab)
  obtain ⟨f, ha, hb, _⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton hd
  have h₀ : f a = 0 := ha (Set.mem_singleton a)
  have h₁ : f b = 1 := hb (Set.mem_singleton b)
  exact ⟨f, by rw [h₀, h₁]; exact zero_ne_one⟩

end OMA.P_mo_414581

theorem OMA.solution : type_of% @OMA.S_mo_414581.main := by
  intro D _ _ _
  apply ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
  intro x y hxy
  by_cases hfst : x.1 = y.1
  · have hsnd : x.2 ≠ y.2 := fun h => hxy (Prod.ext hfst h)
    obtain ⟨g, hg⟩ := OMA.P_mo_414581.separate hsnd
    let f : C(D, ℝ) := 1
    let h := f.comp ContinuousMap.fst * g.comp ContinuousMap.snd
    have hm : h ∈ separableSubalgebra D := Algebra.subset_adjoin ⟨f, g, rfl⟩
    refine ⟨(h : D × D → ℝ), ⟨h, hm, rfl⟩, ?_⟩
    change (1 : ℝ) * g x.2 ≠ 1 * g y.2
    simpa only [one_mul] using hg
  · obtain ⟨f, hf⟩ := OMA.P_mo_414581.separate hfst
    let g : C(D, ℝ) := 1
    let h := f.comp ContinuousMap.fst * g.comp ContinuousMap.snd
    have hm : h ∈ separableSubalgebra D := Algebra.subset_adjoin ⟨f, g, rfl⟩
    refine ⟨(h : D × D → ℝ), ⟨h, hm, rfl⟩, ?_⟩
    change f x.1 * (1 : ℝ) ≠ f y.1 * 1
    simpa only [mul_one] using hf
