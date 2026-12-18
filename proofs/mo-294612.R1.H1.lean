import OMAReductions.R_mo_294612_R1

/-! Credit: @bigdegenenergy. -/

open MeasureTheory Set
open scoped ENNReal
open OMA.S_mo_294612 (Euclidean Subanalytic)

private abbrev coord : Euclidean 1 →L[ℝ] ℝ := PiLp.proj _ _ (0 : Fin 1)

private def endpoints : Set (Euclidean 1) := coord ⁻¹' ({-1, 1} : Set ℝ)

private theorem endpoints_finite : endpoints.Finite := by
  apply Set.Finite.preimage (f := coord)
  · intro a _ b _ hab
    apply PiLp.ext
    intro j
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    exact hab
  · exact (finite_singleton (1 : ℝ)).insert (-1)

private theorem endpoints_subanalytic : Subanalytic endpoints := by
  classical
  let D : Set (Euclidean 1 × Euclidean 0) := endpoints ×ˢ univ
  intro x
  refine ⟨univ, 0, D, isOpen_univ, mem_univ _, ?_, ?_, ?_⟩
  · letI : Subsingleton (Euclidean 0) := ⟨fun _ _ => PiLp.ext fun j => Fin.elim0 j⟩
    have hc : IsCompact D := endpoints_finite.isCompact.prod isCompact_univ
    exact hc.closure
  · intro z
    let c : Fin 2 → ℝ := fun i => if i = 0 then -1 else 1
    have ha : ∀ w : Euclidean 1 × Euclidean 0, AnalyticAt ℝ (fun w => coord w.1) w :=
      fun w => (coord.comp (ContinuousLinearMap.fst ℝ _ _)).analyticAt w
    refine ⟨univ, isOpen_univ, mem_univ _, 2, (fun _ => 1), (fun _ => 0),
      (fun i _ w => coord w.1 - c i), (fun _ _ _ => 0), ?_, ?_, ?_⟩
    · intro i j w _
      exact (ha w).sub analyticAt_const
    · intro i j
      exact Fin.elim0 j
    · intro w _
      simp only [D, mem_prod, mem_univ, and_true]
      change w.1 0 ∈ ({-1, 1} : Set ℝ) ↔ _
      simp only [mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro (h | h)
        · exact ⟨0, fun j => sub_eq_zero.mpr (by simpa [c] using h), Fin.elim0⟩
        · exact ⟨1, fun j => sub_eq_zero.mpr (by simpa [c] using h), Fin.elim0⟩
      · rintro ⟨i, hi, _⟩
        have h : w.1 0 = c i := sub_eq_zero.mp (hi 0)
        by_cases hi' : i = 0
        · exact Or.inl (by simpa [c, hi'] using h)
        · exact Or.inr (by simpa [c, hi'] using h)
  · change endpoints ∩ univ = Prod.fst '' (endpoints ×ˢ univ)
    ext y
    constructor
    · intro hy
      exact ⟨(y, 0), ⟨hy.1, mem_univ _⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw.1, mem_univ _⟩

theorem OMA.solution : OMA.R_mo_294612_R1.H1 := by
  classical
  intro n K H G hK hH hG I B f
  have hf : ∀ y, f y = I.indicator (fun z => (∫ x in K, H x) * G z) y := by
    intro y
    change (∫ x in {x | (x, y) ∈ K ×ˢ I}, H x * G y) = _
    by_cases hy : y ∈ I
    · have hs : {x | (x, y) ∈ K ×ˢ I} = K := by ext x; simp [hy]
      rw [hs, indicator_of_mem hy, integral_mul_const]
    · have hs : {x | (x, y) ∈ K ×ˢ I} = ∅ := by ext x; simp [hy]
      rw [hs, setIntegral_empty, indicator_of_notMem hy]
  refine ⟨hf, endpoints_subanalytic, ?_, ?_⟩
  · change dimH endpoints < 1
    rw [endpoints_finite.dimH_zero]
    exact zero_lt_one
  · intro y hy
    by_cases hyI : y ∈ I
    · have hI : (-1 : ℝ) ≤ y 0 ∧ y 0 ≤ 1 := hyI
      have hB : ¬ (y 0 = -1 ∨ y 0 = 1) := by
        simpa only [mem_compl_iff, B, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff] using hy
      have hy' : y ∈ coord ⁻¹' Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hI.1 (Ne.symm (fun e => hB (Or.inl e))),
          lt_of_le_of_ne hI.2 (fun e => hB (Or.inr e))⟩
      have hn := (isOpen_Ioo.preimage coord.continuous).mem_nhds hy'
      apply ((analyticAt_const (v := ∫ x in K, H x)).mul (hG y (mem_univ y))).congr
      filter_upwards [hn] with z hz
      have hzI : z ∈ I := ⟨le_of_lt hz.1, le_of_lt hz.2⟩
      rw [hf z, indicator_of_mem hzI]
      rfl
    · have hc : IsClosed I := isClosed_Icc.preimage coord.continuous
      have hn := hc.isOpen_compl.mem_nhds (show y ∈ Iᶜ from hyI)
      apply (analyticAt_const (v := (0 : ℝ))).congr
      filter_upwards [hn] with z hz
      rw [hf z, indicator_of_notMem (show z ∉ I from hz)]
