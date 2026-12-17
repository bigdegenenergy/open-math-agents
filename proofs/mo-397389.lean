import OMAStatements.S_mo_397389

open OMA.S_mo_397389
open scoped BigOperators

namespace OMA.P_mo_397389

lemma sum_topDifferential {m : ℕ} (a : OmittedPair m → ℤ) :
    (∑ i, topDifferential m a i) = 0 := by
  change (∑ i, (∑ p : OmittedPair m,
    a p • (Pi.single p.1.1 1 - Pi.single p.1.2 1) : Fin (m + 1) → ℤ) i) = 0
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [Fintype.sum_pi_single', sub_self, mul_zero]

end OMA.P_mo_397389

theorem OMA.solution : type_of% @OMA.S_mo_397389.main := by
  intro m
  apply Submodule.Quotient.nontrivial_iff.mpr
  intro htop
  let e : Fin (m + 1) → ℤ := Pi.single 0 1
  have he : e ∈ LinearMap.range (topDifferential m) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨a, ha⟩ := he
  have h := OMA.P_mo_397389.sum_topDifferential a
  rw [ha] at h
  simp only [e, Fintype.sum_pi_single', one_ne_zero] at h
