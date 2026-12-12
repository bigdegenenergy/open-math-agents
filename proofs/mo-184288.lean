import OMAStatements.S_mo_184288
import Mathlib.Analysis.LocallyConvex.HahnBanach

open OMA.S_mo_184288

namespace OMA.P_mo_184288

theorem small {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (Z : Submodule ℂ (H × X)) (ε : ℝ) (hc : IsClosed (Z : Set (H × X))) (he : ε < 1)
    (hs : ∀ z ∈ Z, ‖z.2‖ ≤ ε * ‖z‖) :
    ∃ P : (H × X) →L[ℂ] (H × X),
      (∀ w, P (P w) = P w) ∧ (∀ w, P w ∈ Z) ∧ (∀ z ∈ Z, P z = z) ∧
      (∀ w, ‖P w‖ ≤ ‖w‖) := by
  haveI := hc.completeSpace_coe
  let fstZ := (ContinuousLinearMap.fst ℂ H X).comp Z.subtypeL
  let f : Z →ₗᵢ[ℂ] H :=
    { fstZ.toLinearMap with
      norm_map' := fun z => by
        change ‖(z : H × X).1‖ = ‖(z : H × X)‖
        by_cases hz : ‖(z : H × X)‖ = 0
        · exact le_antisymm (norm_fst_le _) (hz.symm ▸ norm_nonneg _)
        have hlt := (hs z z.property).trans_lt
          (mul_lt_mul_of_pos_right he (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)))
        rw [one_mul] at hlt
        have hle : ‖(z : H × X).2‖ ≤ ‖(z : H × X).1‖ := by
          by_contra! hn
          rw [Prod.norm_def, max_eq_right hn.le] at hlt
          exact (lt_irrefl _) hlt
        exact (max_eq_left hle).symm }
  let K := LinearMap.range f.toLinearMap
  have hK : IsClosed (K : Set H) := f.isometry.isClosedEmbedding.isClosed_range
  haveI := hK.completeSpace_coe
  let e := f.equivRange
  let P := Z.subtypeL.comp (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (K.orthogonalProjectionOnto.comp (ContinuousLinearMap.fst ℂ H X)))
  have hm (w) : P w ∈ Z := Subtype.property _
  have hf (z : H × X) (hz : z ∈ Z) : P z = z := by
    let x : Z := ⟨z, hz⟩
    change (e.symm (K.orthogonalProjectionOnto (e x : H)) : H × X) = z
    rw [K.orthogonalProjectionOnto_mem_subspace_eq_self (e x), e.symm_apply_apply]
  refine ⟨P, fun w => hf _ (hm w), hm, hf, fun w => ?_⟩
  change ‖e.symm (K.orthogonalProjectionOnto w.1)‖ ≤ ‖w‖
  rw [e.symm.norm_map]
  exact (K.norm_orthogonalProjectionOnto_apply_le _).trans (norm_fst_le _)

theorem finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : Submodule ℂ E) (hf : FiniteDimensional ℂ F) : OMA.S_mo_184288.IsComplemented F := by
  obtain ⟨Q, hQ⟩ := Submodule.ClosedComplemented.of_finiteDimensional F
  let P := F.subtypeL.comp Q
  have hm (x) : P x ∈ F := (Q x).property
  have hp (x) (hx : x ∈ F) : P x = x := congrArg Subtype.val (hQ ⟨x, hx⟩)
  exact ⟨P, fun x => hp _ (hm x), hm, hp⟩

theorem extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z₁ Z₂ : Submodule ℂ E) (h₁ : OMA.S_mo_184288.IsComplemented Z₁) (h₂ : FiniteDimensional ℂ Z₂) :
    OMA.S_mo_184288.IsComplemented (Z₁ ⊔ Z₂) := by
  obtain ⟨P, _, hm, hp⟩ := h₁
  let R := ContinuousLinearMap.id ℂ E - P
  let F := Z₂.map R.toLinearMap
  have hF : FiniteDimensional ℂ F := inferInstance
  obtain ⟨Q, _, hq, hfix⟩ := finite F hF
  let S := P + Q.comp R
  have hs (x) : S x ∈ Z₁ ⊔ Z₂ := by
    obtain ⟨y, hy, hyq⟩ := Submodule.mem_map.mp (hq (R x))
    change R y = Q (R x) at hyq
    have hyr : R y ∈ Z₁ ⊔ Z₂ :=
      Submodule.sub_mem _ (Submodule.mem_sup_right hy) (Submodule.mem_sup_left (hm y))
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hm x)) (hyq ▸ hyr)
  have ht (x) (hx : x ∈ Z₁ ⊔ Z₂) : S x = x := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    have hra : R a = 0 := by
      change a - P a = 0
      rw [hp a ha, sub_self]
    have hr : R (a + b) ∈ F := by
      rw [map_add, hra, zero_add]
      exact Submodule.mem_map.mpr ⟨b, hb, rfl⟩
    change P (a + b) + Q (R (a + b)) = a + b
    rw [hfix _ hr]
    change P (a + b) + (a + b - P (a + b)) = a + b
    abel
  exact ⟨S, fun x => ht _ (hs x), hs, ht⟩

theorem split {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (T : H →L[ℂ] X) (ε : ℝ)
    (hT : IsFiniteRankApprox T) (he : 0 < ε) :
    ∃ K₁ K₂ : Submodule ℂ H,
      IsClosed (K₁ : Set H) ∧ FiniteDimensional ℂ K₂ ∧ K₁ ⊔ K₂ = ⊤ ∧
      ∀ u ∈ K₁, ‖T u‖ ≤ ε * ‖u‖ := by
  obtain ⟨F, hF, hbound⟩ := hT ε he
  obtain ⟨K, hK⟩ := F.ker.exists_isCompl
  have hdim := F.ker.quotientEquivOfIsCompl K hK
  haveI := F.toLinearMap.quotKerEquivRange.symm.finiteDimensional
  refine ⟨F.ker, K, F.isClosed_ker, hdim.finiteDimensional, hK.sup_eq_top, ?_⟩
  intro u hu
  change F u = 0 at hu
  simpa [hu] using hbound u

end OMA.P_mo_184288

open OMA.P_mo_184288

theorem OMA.solution : type_of% @OMA.S_mo_184288.main := by
  refine ⟨@small, @finite, @extend, ?_, ?_⟩
  · intro H X _ _ _ _ _
    exact split
  intro H H₀ X _ _ _ _ _ _ _ _ _ Z e hZ hT
  obtain ⟨δ, hδ, hδe⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 by norm_num)
    ‖e.symm.toContinuousLinearMap‖
  let A := Z.subtypeL.comp e.toContinuousLinearMap
  obtain ⟨K₁, K₂, hc, hd, hsup, hbound⟩ :=
    split ((ContinuousLinearMap.snd ℂ H X).comp A) δ hT hδ
  let Z₁ := K₁.map A.toLinearMap
  let Z₂ := K₂.map A.toLinearMap
  have hclosed : IsClosed (Z₁ : Set (H × X)) := by
    change IsClosed (A '' (K₁ : Set H₀))
    exact (hZ.isClosedEmbedding_subtypeVal.isClosedMap.comp e.toHomeomorph.isClosedMap) _ hc
  obtain ⟨P, hi, hm, hf, _⟩ := small Z₁ (‖e.symm.toContinuousLinearMap‖ * δ) hclosed hδe
    (by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hz
      change ‖(A u).2‖ ≤ (‖e.symm.toContinuousLinearMap‖ * δ) * ‖A u‖
      have he : ‖u‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖A u‖ := by
        simpa [A] using e.symm.toContinuousLinearMap.le_opNorm (e u)
      calc
        ‖(A u).2‖ ≤ δ * ‖u‖ := hbound u hu
        _ ≤ δ * (‖e.symm.toContinuousLinearMap‖ * ‖A u‖) :=
          mul_le_mul_of_nonneg_left he hδ.le
        _ = _ := by ring)
  have hsum : Z₁ ⊔ Z₂ = Z := by
    change K₁.map A.toLinearMap ⊔ K₂.map A.toLinearMap = Z
    rw [← Submodule.map_sup, hsup, Submodule.map_top]
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact (e u).property
    · intro hz
      exact ⟨e.symm ⟨z, hz⟩, congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)⟩
  rw [← hsum]
  exact extend Z₁ Z₂ ⟨P, hi, hm, hf⟩ inferInstance
