import OMAStatements.S_mo_339034
import Mathlib.MeasureTheory.Integral.Bochner.Set

open OMA.S_mo_339034
open MeasureTheory Set
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_339034.main := by
  classical
  intro n d b hb
  have hbox (i : Fin n) : anchoredBox b i = Icc (0 : Fin d → ℝ) (b i) := by
    exact pi_univ_Icc (0 : Fin d → ℝ) (b i)
  have hmeas (i : Fin n) : MeasurableSet (anchoredBox b i) := by
    rw [hbox]
    exact measurableSet_Icc
  have hfin (i : Fin n) : volume (anchoredBox b i) ≠ ⊤ := by
    rw [hbox, Real.volume_Icc_pi]
    exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
  have hbound (S : Finset (Fin n)) (hS : S.Nonempty) :
      (0 : Fin d → ℝ) ≤ boxInf b S := by
    intro j
    change 0 ≤ boxInf b S j
    rw [boxInf, dif_pos hS]
    exact (Finset.le_inf'_iff hS _).2 (fun i _ => hb i j)
  have hinter (S : Finset (Fin n)) (hS : S.Nonempty) :
      (⋂ i ∈ S, anchoredBox b i) = Icc (0 : Fin d → ℝ) (boxInf b S) := by
    ext x
    simp only [mem_iInter₂, hbox, mem_Icc]
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · obtain ⟨i, hi⟩ := hS
        exact (hx i hi).1
      · intro j
        change x j ≤ boxInf b S j
        rw [boxInf, dif_pos hS]
        exact (Finset.le_inf'_iff hS _).2 (fun k hk => (hx k hk).2 j)
    · intro hx i hi
      refine ⟨hx.1, ?_⟩
      intro j
      have hj : x j ≤ boxInf b S j := hx.2 j
      rw [boxInf, dif_pos hS] at hj
      exact hj.trans (Finset.inf'_le (fun k => b k j) hi)
  have hindex :
      ((Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty) =
        (Finset.univ : Finset (Fin n)).powerset.erase ∅ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.nonempty_iff_ne_empty, and_comm]
  have hIE := measureReal_biUnion_eq_sum_powerset
    (μ := (volume : Measure (Fin d → ℝ))) (t := Finset.univ)
    (s := anchoredBox b) (fun i _ => hmeas i) (fun i _ => hfin i)
  simp only [Finset.mem_univ, iUnion_true, measureReal_def, hindex] at hIE
  rw [hIE]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hn : S.Nonempty := Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 hS).1
  rw [hinter S hn, Real.volume_Icc_pi_toReal (hbound S hn)]
  simp
