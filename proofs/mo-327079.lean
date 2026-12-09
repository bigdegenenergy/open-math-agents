import OMAStatements.S_mo_327079

open OMA.S_mo_327079
open Set Filter WithZero MonoidWithZeroHom.ValueGroup₀
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_327079.main := by
  intro K _ _ h
  letI : LocallyCompactSpace (LaurentSeries K) := h
  obtain ⟨s, hs, _, hc⟩ := local_compact_nhds (x := (0 : LaurentSeries K)) univ_mem
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hs
  let t : ℤᵐ⁰ := embedding γ.val
  have ht : t ≠ 0 := by
    dsimp [t]
    intro hz
    apply Units.ne_zero γ
    apply embedding_injective
    simpa using hz
  let d : ℤ := -log t + 1
  have hd : exp (-d) < t := by
    rw [← exp_log ht, exp_lt_exp]
    dsimp [d]
    omega
  have hm (a : K) : (HahnSeries.single d a : LaurentSeries K) ∈ s := by
    apply hγ
    change Valued.v.restrict (HahnSeries.single d a : LaurentSeries K) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding]
    refine lt_of_le_of_lt ((LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K).mpr ?_) hd
    intro n hn
    exact HahnSeries.coeff_single_of_ne (ne_of_lt hn)
  letI : UniformSpace K := ⊥
  have hcont : Continuous (fun f : LaurentSeries K => f.coeff d) :=
    (LaurentSeries.uniformContinuous_coeff d).continuous
  have he : (fun f : LaurentSeries K => f.coeff d) '' s = (univ : Set K) := by
    apply eq_univ_of_forall
    intro a
    exact ⟨HahnSeries.single d a, hm a, HahnSeries.coeff_single_same d a⟩
  have hc' := hc.image hcont
  rw [he] at hc'
  letI : CompactSpace K := ⟨hc'⟩
  letI : Finite K := finite_of_compact_of_discrete
  exact Infinite.not_finite (inferInstance : Finite K)
