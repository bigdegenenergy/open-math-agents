import OMAStatements.S_mo_85591
import Mathlib.Analysis.Real.Sqrt

open OMA.S_mo_85591 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_85591.main := by
  intro X _ μ ρ hfix hcongr
  have hpos (f : BoundedMeasurable X) (hf : ∀ᵐ x ∂μ, 0 ≤ (f : X → ℝ) x) :
      ∀ x, 0 ≤ (ρ f : X → ℝ) x := by
    have hmem : Measurable (f : X → ℝ) ∧
        ∃ C : ℝ, ∀ x, |(f : X → ℝ) x| ≤ C := f.property
    obtain ⟨hfm, C, hC⟩ := hmem
    let g : BoundedMeasurable X :=
      ⟨fun x => Real.sqrt ((f : X → ℝ) x),
        ⟨Real.continuous_sqrt.measurable.comp hfm, Real.sqrt C, fun x => by
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hC x))⟩⟩
    have heq : ρ (g * g) = ρ f := by
      apply hcongr
      filter_upwards [hf] with x hx
      exact Real.mul_self_sqrt hx
    rw [← heq, map_mul]
    intro x
    change 0 ≤ (ρ g : X → ℝ) x * (ρ g : X → ℝ) x
    exact mul_self_nonneg _
  have hmono (f g : BoundedMeasurable X)
      (hfg : ∀ᵐ x ∂μ, (f : X → ℝ) x ≤ (g : X → ℝ) x) :
      ∀ x, (ρ f : X → ℝ) x ≤ (ρ g : X → ℝ) x := by
    have hd : ∀ᵐ x ∂μ, 0 ≤ ((g - f : BoundedMeasurable X) : X → ℝ) x := by
      filter_upwards [hfg] with x hx
      exact sub_nonneg.mpr hx
    have hp := hpos (g - f) hd
    rw [map_sub] at hp
    intro x
    exact sub_nonneg.mp (hp x)
  refine ⟨fun f => hcongr (ρ f) f (hfix f), hpos, hmono, ?_⟩
  intro f c hf x
  have hc := hmono f (algebraMap ℝ (BoundedMeasurable X) c) hf x
  rw [ρ.commutes] at hc
  exact hc
