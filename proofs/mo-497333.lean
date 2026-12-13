import OMAStatements.S_mo_497333
import Mathlib.Data.Fintype.EquivFin

open OMA.S_mo_497333
open scoped DirectSum

namespace OMA.P_mo_497333

lemma sum_of (M : Type) [AddCommGroup M] [Module ProdInt M]
    (i : ℤ) (a : weightSummand M i) :
    sumMap M (DirectSum.of (fun j => ↥(weightSummand M j)) i a) = (a : M) := by
  exact DirectSum.toModule_lof (M := fun j : ℤ => ↥(weightSummand M j))
    (φ := fun j => (weightSummand M j).subtype) ProdInt i a

lemma coordinates (M : Type) [AddCommGroup M] [Module ProdInt M]
    (x : ⨁ i : ℤ, weightSummand M i) (n : ℤ) :
    projMap M (sumMap M x) n = x n := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp
  · intro i a
    rw [sum_of]
    by_cases h : n = i
    · subst n
      rw [DirectSum.of_eq_same]
      apply Subtype.ext
      exact a.property
    · rw [DirectSum.of_eq_of_ne (β := fun j => ↥(weightSummand M j)) i n a h]
      apply Subtype.ext
      change coordIdem n • (a : M) = 0
      have hmul : coordIdem n * coordIdem i = 0 := by
        funext k
        by_cases hk : k = n
        · subst k
          simp [coordIdem, h]
        · simp [coordIdem, hk]
      have ha : coordIdem i • (a : M) = (a : M) := a.property
      rw [← ha, smul_smul, hmul, zero_smul]
  · intro x y hx hy
    rw [map_add, map_add, Pi.add_apply, DirectSum.add_apply, hx, hy]

lemma finite_image (M : Type) [AddCommGroup M] [Module ProdInt M]
    (x : ⨁ i : ℤ, weightSummand M i) :
    ∃ s : Finset ℤ, sumMap M x = ∑ n ∈ s, coordIdem n • sumMap M x := by
  classical
  refine ⟨x.support, ?_⟩
  calc
    sumMap M x = sumMap M (∑ n ∈ x.support, DirectSum.of (fun j => ↥(weightSummand M j)) n (x n)) :=
      congrArg (sumMap M) (DirectSum.sum_support_of x).symm
    _ = ∑ n ∈ x.support, (x n : M) := by
      simp only [map_sum, sum_of]
    _ = ∑ n ∈ x.support, coordIdem n • sumMap M x := by
      apply Finset.sum_congr rfl
      intro n _
      exact (congrArg Subtype.val (coordinates M x n)).symm

end OMA.P_mo_497333

open OMA.P_mo_497333

theorem OMA.solution : type_of% @OMA.S_mo_497333.main := by
  constructor
  · intro M _ _
    have hinj : Function.Injective (sumMap M) := by
      intro x y h
      apply DFinsupp.ext
      intro n
      rw [← coordinates M x n, ← coordinates M y n, h]
    refine ⟨hinj, coordinates M, ?_⟩
    constructor
    · intro h m
      obtain ⟨x, rfl⟩ := h.surjective m
      exact finite_image M x
    · intro h
      refine ⟨hinj, fun m => ?_⟩
      obtain ⟨s, hs⟩ := h m
      refine ⟨∑ n ∈ s, DirectSum.of (fun j => ↥(weightSummand M j)) n (projMap M m n), ?_⟩
      simp only [map_sum, sum_of]
      exact hs.symm
  · intro h
    obtain ⟨x, hx⟩ := h 1
    obtain ⟨s, hs⟩ := finite_image ProdInt x
    rw [hx] at hs
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset s
    have hval := congrFun hs k
    rw [Finset.sum_apply] at hval
    have hz : (∑ n ∈ s, (coordIdem n • (1 : ProdInt)) k) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hne : k ≠ n := fun he => hk (he.symm ▸ hn)
      simp [coordIdem, hne]
    rw [hz] at hval
    exact one_ne_zero hval
