import OMAStatements.S_mo_486078
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Order.Archimedean

open OMA.S_mo_486078

namespace OMA.P_mo_486078

abbrev Circle := AddCircle (1 : ℝ)

def ratPoint (q : ℚ) : Circle := ((q : ℝ) : Circle)

theorem ratPoint_dense : DenseRange ratPoint := by
  have h : Function.Surjective (fun x : ℝ => (x : Circle)) :=
    QuotientAddGroup.mk_surjective
  exact h.denseRange.comp Rat.denseRange_cast (AddCircle.continuous_mk' (1 : ℝ))

theorem ratPoint_torsion (q : ℚ) : IsOfFinAddOrder (ratPoint q) := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mpr ⟨q, (div_one _).symm⟩

theorem sqrt_not_torsion : ¬ IsOfFinAddOrder ((Real.sqrt 2 : ℝ) : Circle) := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  intro h
  obtain ⟨q, hq⟩ := AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mp h
  exact irrational_sqrt_two ⟨q, hq.trans (div_one _)⟩

end OMA.P_mo_486078

open OMA.P_mo_486078

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486078.main) := by
  have ht : torsionLocus = (AddCommGroup.torsion (Circle × Circle) : Set _) := by
    ext x
    exact isOfFinAddOrder_iff_nsmul_eq_zero.symm
  have hd : Dense torsionLocus := by
    apply (ratPoint_dense.prodMap ratPoint_dense).mono
    rintro _ ⟨⟨q, r⟩, rfl⟩
    rw [ht]
    exact IsOfFinAddOrder.prod_iff.mpr ⟨ratPoint_torsion q, ratPoint_torsion r⟩
  have hp : (((Real.sqrt 2 : ℝ) : Circle), (0 : Circle)) ∉ torsionLocus := by
    rw [ht]
    intro h
    exact sqrt_not_torsion (IsOfFinAddOrder.prod_iff.mp h).1
  have hc : ¬ IsClosed torsionLocus := by
    intro h
    exact hp (by rw [← h.closure_eq, hd.closure_eq]; trivial)
  have ho : ¬ IsOpen torsionLocus := by
    intro h
    apply hc
    rw [ht] at h ⊢
    exact AddSubgroup.isClosed_of_isOpen _ h
  rintro (h | h | h | h)
  · exact ho h
  · exact hc h
  · exact hc h.isClosed
  · exact ho (by simpa only [compl_compl] using h.isClosed.isOpen_compl)
