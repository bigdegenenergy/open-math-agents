import OMAStatements.S_mo_218884

open OMA.S_mo_218884
open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_218884.main := by
  intro n r a b _ hab hcover
  have hsubset : Icc (-r) r ⊆ ⋃ i, Icc (a i) (b i) := by
    intro x hx
    have hx2 : x ^ 2 ≤ r ^ 2 := sq_le_sq' hx.1 hx.2
    obtain ⟨i, hi⟩ := hcover x 0 (by simpa using hx2)
    exact mem_iUnion.mpr ⟨i, hi⟩
  have hwidth : ∀ i, 0 ≤ b i - a i := fun i => sub_nonneg.mpr (hab i)
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => hwidth i)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hwidth i)]
  calc
    ENNReal.ofReal (2 * r) = volume (Icc (-r) r) := by rw [Real.volume_Icc]; ring_nf
    _ ≤ volume (⋃ i, Icc (a i) (b i)) := measure_mono hsubset
    _ ≤ ∑ i, ENNReal.ofReal (b i - a i) := by
      simpa only [Real.volume_Icc] using
        measure_iUnion_fintype_le volume (fun i => Icc (a i) (b i))
