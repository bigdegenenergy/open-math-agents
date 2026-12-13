import OMAStatements.S_mo_376899
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic

open OMA.S_mo_376899
open CategoryTheory BigOperators

namespace OMA.P_mo_376899

theorem coface_comp {D : Type} [Category D] (G : Comonad D) (n : ℕ) (X : D)
    (i j : Fin (n + 1)) (h : i ≤ j) :
    coface G n i X ≫ coface G (n + 1) j.succ X =
      coface G n j X ≫ coface G (n + 1) i.castSucc X := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.eq_zero _
    have hj : j = 0 := Fin.eq_zero _
    subst i
    subst j
    exact G.coassoc X
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact G.coassoc (iterObj G n X)
      | succ j => exact (Comonad.delta_naturality D G (coface G n j X)).symm
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_zero] at h
        omega
      | succ j =>
        have hij : i ≤ j := Fin.succ_le_succ_iff.mp h
        change G.map (coface G n i X) ≫ G.map (coface G (n + 1) j.succ X) =
          G.map (coface G n j X) ≫ G.map (coface G (n + 1) i.castSucc X)
        rw [← G.toFunctor.map_comp, ← G.toFunctor.map_comp, ih i j hij]

theorem coboundary_comp {D : Type} [Category D] [Preadditive D] (G : Comonad D)
    (n : ℕ) (X : D) : coboundary G n X ≫ coboundary G (n + 1) X = 0 := by
  classical
  simp only [coboundary, Preadditive.sum_comp]
  simp only [Preadditive.comp_sum, ← Finset.sum_product']
  let P := Fin (n + 1) × Fin (n + 2)
  let S : Finset P := Finset.univ.filter (fun ij => (ij.2 : ℕ) ≤ (ij.1 : ℕ))
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let pair : ∀ ij : P, ij ∈ S → P := fun ij h =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp h).2 ij.1.isLt), ij.1.succ)
  apply Finset.sum_bij pair
  · intro ij h
    simp only [S, pair, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT, not_le] at h ⊢
    omega
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [pair] using congrArg Prod.snd h,
      by simpa [pair, Fin.castSucc_castLT] using
        congrArg Fin.castSucc (congrArg Prod.fst h)⟩
  · rintro ⟨i, j⟩ h
    simp only [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at h
    refine ⟨(j.pred ?_, i.castSucc), ?_, ?_⟩
    · rintro rfl
      simp at h
    · simpa [S] using Nat.le_sub_one_of_lt h
    · simp only [pair, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i, j⟩ h
    let k := (pair (i, j) h).1
    have hk : k.castSucc = j := Fin.castSucc_castLT _ _
    have hki : k ≤ i := (Finset.mem_filter.mp h).2
    change ((-1 : ℤ) ^ i.val • coface G n i X) ≫
        ((-1 : ℤ) ^ j.val • coface G (n + 1) j X) =
      -(((-1 : ℤ) ^ k.val • coface G n k X) ≫
        ((-1 : ℤ) ^ i.succ.val • coface G (n + 1) i.succ X))
    rw [← hk]
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
      ← neg_smul, Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_neg]
    rw [coface_comp G n X k i hki]
    congr 1
    ring

end OMA.P_mo_376899

theorem OMA.solution : type_of% @OMA.S_mo_376899.main := by
  constructor
  · intros
    rfl
  · intro D _ _ G n X
    exact ⟨OMA.P_mo_376899.coface_comp G n X, OMA.P_mo_376899.coboundary_comp G n X⟩
