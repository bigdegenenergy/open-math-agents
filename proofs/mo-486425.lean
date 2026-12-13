import OMAStatements.S_mo_486425
import Mathlib.Tactic.Linarith

open OMA.S_mo_486425

theorem OMA.solution : type_of% @OMA.S_mo_486425.main := by
  classical
  constructor
  · intro N K k hKN M lam f hlam hf hcut
    unfold kPointSum topKPointSum
    symm
    apply Finset.sum_subset
    · intro τ hτ
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hτ).1, (Finset.mem_filter.mp hτ).2.1⟩
    · intro τ hτ hout
      have hbad : ¬ ∀ r : Fin k, (τ r).val < K := by
        intro hall
        exact hout (Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hτ).1, (Finset.mem_filter.mp hτ).2, hall⟩)
      obtain ⟨r, hr⟩ := not_forall.mp hbad
      exact hf _ ⟨r, lt_of_le_of_lt (hlam (show (⟨K, hKN⟩ : Fin N) ≤ τ r
        from le_of_not_gt hr)) hcut⟩
  · intro E_full E_trunc L_trunc L htrunc hlimit huniform
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    have hthird : 0 < ε / 3 := by linarith
    obtain ⟨K₀, hK₀⟩ := huniform (ε / 3) hthird
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hlimit (ε / 3) hthird
    let K := max K₀ K₁
    have h₁ := hK₁ K (le_max_right K₀ K₁)
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp (htrunc K) (ε / 3) hthird
    refine ⟨n₀, fun n hn => ?_⟩
    have h₀ : dist (E_full n) (E_trunc K n) ≤ ε / 3 := by
      simpa only [Real.dist_eq] using hK₀ K (le_max_left K₀ K₁) n
    have h₂ := hn₀ n hn
    have htriangle := dist_triangle4 (E_full n) (E_trunc K n) (L_trunc K) L
    linarith
