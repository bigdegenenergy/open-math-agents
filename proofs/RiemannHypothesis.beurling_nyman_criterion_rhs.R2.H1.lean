import OMAReductions.R_RiemannHypothesis_beurling_nyman_criterion_rhs_R2

/-! # Exact lifts of upper-half step functions

Credit: @bigdegenenergy.
-/

open Set RiemannHypothesis
open scoped BigOperators

private lemma upperHalfJump (a t x : ℝ) (ht : t ∈ Ico (1 / 2) 1)
    (hx : x ∈ Ioc (1 / 2) 1) :
    a * (fractScalarInv t x - fractScalarInv 1 x +
      (2 * (1 - t)) * fractScalarInv (1 / 2) x) =
      (Ioi t).indicator (fun _ => a) x := by
  classical
  have hx0 : 0 < x := lt_trans (by norm_num) hx.1
  have htwo : (1 : ℝ) < 2 * x := by linarith [hx.1]
  have hf1 : ⌊(1 : ℝ) / x⌋ = 1 := by
    apply Int.floor_eq_iff.mpr
    norm_num
    have hlo : (1 : ℝ) ≤ 1 / x := (le_div_iff₀ hx0).mpr (by simpa only [one_mul] using hx.2)
    have hhi : (1 : ℝ) / x < 2 := (div_lt_iff₀ hx0).mpr htwo
    simpa only [one_div] using And.intro hlo hhi
  have hfhalf : ⌊(1 / 2 : ℝ) / x⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨by positivity, (div_lt_iff₀ hx0).mpr (by simpa using hx.1)⟩
  unfold fractScalarInv Int.fract
  rw [hf1, hfhalf]
  by_cases htx : t < x
  · have hf : ⌊t / x⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨div_nonneg (le_trans (by norm_num) ht.1) hx0.le,
        (div_lt_iff₀ hx0).mpr (by simpa using htx)⟩
    rw [hf, indicator_of_mem (show x ∈ Ioi t from htx)]
    push_cast
    ring
  · have hf : ⌊t / x⌋ = 1 := by
      apply Int.floor_eq_iff.mpr
      norm_num
      exact ⟨(le_div_iff₀ hx0).mpr (by simpa using le_of_not_gt htx),
        (div_lt_iff₀ hx0).mpr (ht.2.trans htwo)⟩
    rw [hf, indicator_of_notMem (show x ∉ Ioi t from htx)]
    push_cast
    ring

theorem OMA.solution : OMA.R_RiemannHypothesis_beurling_nyman_criterion_rhs_R2.H1 := by
  intro m a t ht
  let b : Fin m → ℝ := fun i => a i * (2 * (1 - t i))
  let c : Fin (m + 2) → ℝ := Fin.cons (-(∑ i, a i)) (Fin.cons (∑ i, b i) a)
  let θ : Fin (m + 2) → ℝ := Fin.cons 1 (Fin.cons (1 / 2) t)
  refine ⟨m + 2, c, θ, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · norm_num [θ, mem_Ioc]
    · norm_num [θ, mem_Ioc]
    · simpa only [θ, Fin.cons_succ] using
        (show t k ∈ Ioc (0 : ℝ) 1 from ⟨lt_of_lt_of_le (by norm_num) (ht k).1, (ht k).2.le⟩)
  · simp only [c, θ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_one]
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    dsimp [b]
    ring
  · intro x hx
    simp only [c, θ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [neg_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← upperHalfJump (a i) (t i) x (ht i) hx]
    dsimp [b]
    ring
