import OMAStatements.S_mo_433491
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_433491

theorem OMA.solution : type_of% @OMA.S_mo_433491.main := by
  intro n
  let V := EuclideanSpace ℝ (Fin n)
  have anti (A B : AddSubgroup V) (h : A ≤ B) : polar B ≤ polar A := by
    intro x hx y hy
    exact hx y (h hy)
  have bidual (A : AddSubgroup V) : A ≤ polar (polar A) := by
    intro x hx y hy
    obtain ⟨k, hk⟩ := hy x hx
    exact ⟨k, (real_inner_comm y x).trans hk⟩
  refine ⟨anti, bidual, fun A => le_antisymm (anti A _ (bidual A)) (bidual (polar A)), ?_⟩
  apply le_antisymm
  · intro x hx i
    have hsingle : EuclideanSpace.single i (1 : ℝ) ∈ intLattice n := by
      intro j
      by_cases h : j = i
      · exact ⟨1, by simp [PiLp.single_apply, h]⟩
      · exact ⟨0, by simp [PiLp.single_apply, h]⟩
    obtain ⟨k, hk⟩ := hx _ hsingle
    exact ⟨k, by simpa [EuclideanSpace.inner_single_right] using hk⟩
  · intro x hx y hy
    classical
    change ∀ i, ∃ k : ℤ, x i = (k : ℝ) at hx
    change ∀ i, ∃ k : ℤ, y i = (k : ℝ) at hy
    choose a ha using hx
    choose b hb using hy
    change ∃ k : ℤ, inner ℝ x y = (k : ℝ)
    refine ⟨∑ i : Fin n, a i * b i, ?_⟩
    simp only [PiLp.inner_apply, Real.inner_apply, Int.cast_sum, Int.cast_mul, ha, hb]
