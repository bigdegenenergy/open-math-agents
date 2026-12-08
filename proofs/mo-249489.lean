import OMAStatements.S_mo_249489

open OMA.S_mo_249489

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_249489.main := by
  intro X E f l hl hf hs
  -- r k x is the ratio divided by l
  set r : X → ℕ → ℂ := fun x k ↦ f (E^[k + 1] x) / f (E^[k] x) / l with hr
  have hrne : ∀ x k, r x k ≠ 0 := fun x k ↦
    div_ne_zero (div_ne_zero (hf _) (hf _)) hl
  have hsum : ∀ x, Summable (fun k ↦ Complex.log (r x k)) := by
    intro x
    have h1 : Summable (fun k ↦ r x k - 1) := by
      have h2 : Summable (fun k ↦ (f (E^[k + 1] x) / f (E^[k] x) - l) / l) := by
        apply Summable.of_norm
        have := (hs x).div_const ‖l‖
        refine this.congr (fun k ↦ ?_)
        rw [norm_div]
      refine h2.congr (fun k ↦ ?_)
      simp only [hr]
      field_simp
    have := Complex.summable_log_one_add_of_summable h1
    refine this.congr (fun k ↦ ?_)
    simp
  have hprod : ∀ x n, f (E^[n] x) / l ^ n =
      f x * Complex.exp (∑ k ∈ Finset.range n, Complex.log (r x k)) := by
    intro x n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Complex.exp_add, Complex.exp_log (hrne x n), ← mul_assoc, ← ih]
      simp only [hr]
      have := hf (E^[n] x)
      field_simp
      ring
  have htend : ∀ x, Tendsto (fun n : ℕ ↦ f (E^[n] x) / l ^ n) atTop
      (nhds (f x * Complex.exp (∑' k, Complex.log (r x k)))) := by
    intro x
    simp_rw [hprod x]
    exact ((Complex.continuous_exp.tendsto _).comp
      (hsum x).hasSum.tendsto_sum_nat).const_mul (f x)
  refine ⟨fun x ↦ f x * Complex.exp (∑' k, Complex.log (r x k)), fun x ↦
    ⟨mul_ne_zero (hf x) (Complex.exp_ne_zero _), htend x⟩, fun x ↦ ?_⟩
  have h1 := htend (E x)
  have h2 : Tendsto (fun n : ℕ ↦ f (E^[n] (E x)) / l ^ n) atTop
      (nhds (l * (f x * Complex.exp (∑' k, Complex.log (r x k))))) := by
    have h3 := ((htend x).comp (tendsto_add_atTop_nat 1)).const_mul l
    refine h3.congr (fun n ↦ ?_)
    simp only [Function.comp_apply, ← Function.iterate_succ_apply, pow_succ]
    field_simp
  exact tendsto_nhds_unique h1 h2
