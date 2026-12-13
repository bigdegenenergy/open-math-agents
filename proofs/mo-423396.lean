import OMAStatements.S_mo_423396
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Hom.Set

open OMA.S_mo_423396
open Matrix Function

namespace OMA.P_mo_423396

def reindex {l n : ℕ} (p : (Fin l ↪o Fin n) × Equiv.Perm (Fin l)) :
    {f : Fin l → Fin n // Injective f} :=
  ⟨p.1 ∘ p.2, p.1.injective.comp p.2.injective⟩

theorem reindex_bijective {l n : ℕ} : Bijective (@reindex l n) := by
  classical
  constructor
  · rintro ⟨K, σ⟩ ⟨L, τ⟩ h
    have hfun : (K : Fin l → Fin n) ∘ σ = (L : Fin l → Fin n) ∘ τ :=
      congrArg Subtype.val h
    have hKL : K = L := by
      apply OrderEmbedding.range_inj.mp
      rw [← σ.surjective.range_comp K, ← τ.surjective.range_comp L, hfun]
    subst L
    have hστ : σ = τ := Equiv.ext fun i => K.injective (congrFun hfun i)
    subst τ
    rfl
  · rintro ⟨f, hf⟩
    let s : Finset (Fin n) := Finset.univ.image f
    have hs : s.card = l := by simp [s, Finset.card_image_of_injective _ hf]
    let K := s.orderEmbOfFin hs
    have hr : Set.range f = Set.range K := by
      rw [Finset.range_orderEmbOfFin]
      ext x
      simp [s]
    let σ := (Equiv.ofInjective f hf).trans
      ((Equiv.setCongr hr).trans (Equiv.ofInjective K K.injective).symm)
    refine ⟨(K, σ), Subtype.ext (funext fun i => ?_)⟩
    change K (σ i) = f i
    exact Equiv.apply_ofInjective_symm K.injective _

theorem rectangular {l n : ℕ} (A : Matrix (Fin l) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin l) ℝ) :
    (A * B).det = ∑ K : Fin l ↪o Fin n,
      (A.submatrix id K).det * (B.submatrix K id).det := by
  classical
  let term (f : Fin l → Fin n) : ℝ :=
    (∏ i, A i (f i)) * (B.submatrix f id).det
  calc
    (A * B).det = ∑ f : Fin l → Fin n, term f := by
      let D := (detRowAlternating : (Fin l → ℝ) [⋀^Fin l]→ₗ[ℝ] ℝ).toMultilinearMap
      have hAB : A * B = fun i => ∑ j, A i j • B j := by
        ext i k
        simp [Matrix.mul_apply, Finset.sum_apply]
      change D (A * B) = _
      rw [hAB, D.map_sum (fun i j => A i j • B j)]
      apply Finset.sum_congr rfl
      intro f _
      exact D.map_smul_univ (fun i => A i (f i)) (fun i => B (f i))
    _ = ∑ f : {f : Fin l → Fin n // Injective f}, term f.val := by
      rw [← Finset.sum_subtype (Finset.univ.filter Injective) (fun _ => by simp) term]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro f _ hn
      have hf : ¬ Injective f := by simpa using hn
      obtain ⟨i, j, hij, hne⟩ := not_injective_iff.mp hf
      have hd : (B.submatrix f id).det = 0 :=
        det_zero_of_row_eq hne (by
          change B (f i) = B (f j)
          rw [hij])
      simp [term, hd]
    _ = ∑ p : (Fin l ↪o Fin n) × Equiv.Perm (Fin l), term (reindex p).val :=
      (Fintype.sum_bijective reindex reindex_bijective _ _ fun _ => rfl).symm
    _ = ∑ K : Fin l ↪o Fin n, (A.submatrix id K).det * (B.submatrix K id).det := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro K _
      calc
        (∑ σ : Equiv.Perm (Fin l), term (reindex (K, σ)).val) =
            (∑ σ : Equiv.Perm (Fin l),
              (Equiv.Perm.sign σ : ℝ) * ∏ i, A i (K (σ i))) * (B.submatrix K id).det := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro σ _
          change (∏ i, A i (K (σ i))) * ((B.submatrix K id).submatrix σ id).det = _
          rw [Matrix.det_permute]
          ring
        _ = _ := by
          rw [← Matrix.det_transpose (A.submatrix id K),
            Matrix.det_apply' ((A.submatrix id K)ᵀ)]
          simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]

end OMA.P_mo_423396

theorem OMA.solution : type_of% @OMA.S_mo_423396.main := by
  have formula : ∀ {k n m l : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
      (B : Matrix (Fin n) (Fin m) ℝ) (I : Fin l ↪o Fin k) (J : Fin l ↪o Fin m),
      ((A * B).submatrix I J).det =
        ∑ K : Fin l ↪o Fin n, (A.submatrix I K).det * (B.submatrix K J).det := by
    intro k n m l A B I J
    exact OMA.P_mo_423396.rectangular (A.submatrix I id) (B.submatrix id J)
  refine ⟨@formula, ?_⟩
  intro k n m A B hA hB l I J
  rw [formula]
  exact Finset.sum_nonneg fun K _ => mul_nonneg (hA l I K) (hB l K J)
