import OMAStatements.S_mo_280674
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators

open OMA.S_mo_280674

namespace OMA.P_mo_280674

lemma square {M I V : Type*} [AddCommGroup V] (p : ℕ)
    (c : (Fin (p + 1) → I) → M → V) (σ : Fin (p + 3) → I) (x : M) :
    cechDiff (cechDiff c) σ x = 0 := by
  classical
  let g (q : Fin (p + 3) × Fin (p + 2)) :=
    (q.1.succAbove q.2, q.2.predAbove q.1)
  simp only [cechDiff, Finset.smul_sum, smul_smul, ← pow_add, ← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution g ?_ ?_ (fun _ => Finset.mem_univ _) ?_
  · rintro ⟨i, j⟩
    have ht : (σ ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove =
        (σ ∘ i.succAbove) ∘ j.succAbove := by
      funext k
      exact congrArg σ (Fin.succAbove_succAbove_succAbove_predAbove i j k)
    have hs : (i : ℕ) + (j : ℕ) = (i.succAbove j : ℕ) + (j.predAbove i : ℕ) + 1 ∨
        (i.succAbove j : ℕ) + (j.predAbove i : ℕ) = (i : ℕ) + (j : ℕ) + 1 := by
      rcases lt_or_ge j.castSucc i with h | h
      · left
        rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
        simp only [Fin.val_castSucc, Fin.val_pred]
        have : (j : ℕ) < (i : ℕ) := h
        omega
      · right
        rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
        simp only [Fin.val_succ, Fin.coe_castPred]
        omega
    change ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) • c _ x +
      ((-1 : ℤ) ^ ((i.succAbove j : ℕ) + (j.predAbove i : ℕ))) • c _ x = 0
    rw [ht]
    rcases hs with h | h <;> simp [h, pow_succ]
  · rintro ⟨i, j⟩ _ h
    exact Fin.succAbove_ne i j (congrArg Prod.fst h)
  · rintro ⟨i, j⟩
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j)
      (Fin.predAbove_predAbove_succAbove i j)

lemma cons_face {I : Type*} {n : ℕ} (a : I) (σ : Fin (n + 1) → I) (j : Fin (n + 1)) :
    Fin.cons a σ ∘ j.succ.succAbove = Fin.cons a (σ ∘ j.succAbove) := by
  funext k
  refine Fin.cases ?_ (fun l => ?_) k
  · simp [Function.comp_apply, Fin.succ_succAbove_zero]
  · simp [Function.comp_apply, Fin.succ_succAbove_succ]

lemma average {I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (r : I →₀ R) (hr : r.sum (fun _ t => t) = 1)
    (v : I → V) (b : V) (h : ∀ i ∈ r.support, v i = b) :
    r.sum (fun i t => t • v i) = b := by
  unfold Finsupp.sum at *
  calc
    _ = ∑ i ∈ r.support, r i • b :=
      Finset.sum_congr rfl (fun i hi => congrArg (fun w => r i • w) (h i hi))
    _ = b := by rw [← Finset.sum_smul, hr, one_smul]

lemma degreeZero {M I V : Type*} [AddCommGroup V] (c : (Fin 1 → I) → M → V)
    (σ : Fin 2 → I) (x : M) :
    cechDiff c σ x = c (fun _ => σ 1) x - c (fun _ => σ 0) x := by
  simp only [cechDiff, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  have h (j : Fin 2) : σ ∘ j.succAbove = fun _ => σ (j.succAbove 0) :=
    funext fun k => congrArg _ (Subsingleton.elim k 0)
  rw [h, h]
  simp [Fin.succ_zero_eq_one, sub_eq_add_neg]

lemma glue {M I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {U : I → Set M} {ρ : M → (I →₀ R)} (hρ : IsPartitionOfUnity U ρ)
    {c : (Fin 1 → I) → M → V}
    (hc : ∀ σ x, x ∈ CechOverlap U σ → cechDiff c σ x = 0)
    (i : I) (x : M) (hi : x ∈ U i) :
    cechGlue ρ c x = c (fun _ => i) x := by
  apply average _ (hρ.2 x)
  intro a ha
  have hx := hρ.1 x a (Finsupp.mem_support_iff.mp ha)
  have h := hc (Fin.cons i (fun _ => a)) x (by
    simpa [CechOverlap, Fin.forall_fin_succ] using And.intro hi hx)
  apply sub_eq_zero.mp
  simpa [degreeZero, Fin.succ_zero_eq_one] using h

lemma contract {M I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {U : I → Set M} {ρ : M → (I →₀ R)} (hρ : IsPartitionOfUnity U ρ)
    (p : ℕ) (c : (Fin (p + 2) → I) → M → V) :
    (IsAlternatingCochain c → IsAlternatingCochain (cechHomotopy ρ c)) ∧
    ((∀ σ x, x ∈ CechOverlap U σ → cechDiff c σ x = 0) →
      ∀ σ x, x ∈ CechOverlap U σ → cechDiff (cechHomotopy ρ c) σ x = c σ x) := by
  constructor
  · intro hc
    constructor
    · intro σ i j hij he x
      apply Finset.sum_eq_zero
      intro a _
      have h := hc.1 (Fin.cons a σ) i.succ j.succ (by simpa using hij)
        (by simpa using he) x
      simp [h]
    · intro σ i x
      have h (a : I) : c (Fin.cons a (σ ∘ Equiv.swap i.castSucc i.succ)) x =
          - c (Fin.cons a σ) x := by
        exact (congrArg (fun t => c t x) (Matrix.cons_swap a σ i.castSucc i.succ)).trans
          (hc.2 (Fin.cons a σ) i.succ x)
      simp only [cechHomotopy, Finsupp.sum, h, smul_neg, Finset.sum_neg_distrib]
  · intro hc σ x hx
    simp only [cechDiff, cechHomotopy, Finsupp.sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp_rw [smul_comm ((-1 : ℤ) ^ (_ : ℕ)) (ρ x _), ← Finset.smul_sum]
    apply average _ (hρ.2 x)
    intro a ha
    have h := hc (Fin.cons a σ) x (by
      simp only [CechOverlap, Set.mem_iInter, Fin.forall_fin_succ, Fin.cons_zero,
        Fin.cons_succ] at hx ⊢
      exact ⟨hρ.1 x a (Finsupp.mem_support_iff.mp ha), hx⟩)
    unfold cechDiff at h
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, one_zsmul,
      Fin.succAbove_zero, Fin.cons_comp_succ, cons_face, Fin.val_succ,
      pow_succ, mul_neg_one, neg_zsmul, Finset.sum_neg_distrib] at h
    symm
    simpa only [neg_neg] using add_eq_zero_iff_eq_neg.mp h

end OMA.P_mo_280674

open OMA.P_mo_280674

theorem OMA.solution : type_of% @OMA.S_mo_280674.main := by
  classical
  refine ⟨fun _ _ _ _ => square, ?_, ?_, ?_⟩
  · intro M I R V _ _ _ U ρ hρ
    refine ⟨fun f σ x => by simp [degreeZero, cechAug], ?_, contract hρ⟩
    intro c hc
    refine ⟨glue hρ hc, fun g hg => funext fun x => ?_⟩
    symm
    exact average _ (hρ.2 x) _ _ fun i hi => (hg i x (hρ.1 x i (Finsupp.mem_support_iff.mp hi))).symm
  · intro M I _ _ U P h
    obtain ⟨J, hJ, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable U h.1.1
    refine ⟨J, hJ, ⟨fun j => h.1.1 j, ?_⟩, ?_⟩
    · rw [Set.iUnion_subtype, hcover, h.1.2]
    · intro s hs hn
      have he : (⋂ i ∈ s.image Subtype.val, U i) = ⋂ j ∈ s, U j.val := by
        ext x
        simp only [Set.mem_iInter, Finset.mem_image]
        exact ⟨fun h j hj => h j ⟨j, hj, rfl⟩,
          fun h i ⟨j, hj, he⟩ => he ▸ h j hj⟩
      rw [← he] at hn ⊢
      exact h.2 _ (hs.image _) hn
  · intro M I R V _ _ _ U J ρ ρJ hρ hJ c hc
    funext x
    exact average _ (hJ.2 x) _ _ fun j hj =>
      (glue hρ hc j x (hJ.1 x j (Finsupp.mem_support_iff.mp hj))).symm
