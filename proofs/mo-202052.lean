import OMAStatements.S_mo_202052

open OMA.S_mo_202052
open scoped Matrix

namespace OMA.P_mo_202052

private lemma complex_simple : IsSimpleCStar ℂ :=
  ⟨inferInstance, fun I _ _ => eq_bot_or_eq_top I⟩

private def zeroProjection : Projections ℂ :=
  ⟨0, by simp [isStarProjection_iff']⟩

private def oneProjection : Projections ℂ :=
  ⟨1, by simp [isStarProjection_iff']⟩

private lemma finite_projections : Finite (Projections ℂ) := by
  let f : Bool → Projections ℂ := fun b => if b then oneProjection else zeroProjection
  apply Finite.of_surjective f
  intro p
  have hp : (p : ℂ) * p = p := p.property.isIdempotentElem
  have hz : (p : ℂ) * ((p : ℂ) - 1) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  rcases mul_eq_zero.mp hz with h | h
  · exact ⟨false, Subtype.ext h.symm⟩
  · exact ⟨true, Subtype.ext (sub_eq_zero.mp h).symm⟩

private lemma component_subsingleton (p : Projections ℂ) :
    Subsingleton (connectedComponent p) := by
  let := finite_projections
  constructor
  intro x y
  apply Subtype.ext
  have h : connectedComponent p = {p} := connectedComponent_eq_singleton p
  have hx : x.val = p := by simpa only [h, Set.mem_singleton_iff] using x.property
  have hy : y.val = p := by simpa only [h, Set.mem_singleton_iff] using y.property
  exact hx.trans hy.symm

private lemma full_projection_eq_one (p : Grass 2 2) :
    (p : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := p
  have hdim : Module.finrank ℂ (LinearMap.range P.mulVecLin) =
      Module.finrank ℂ (Fin 2 → ℂ) := by
    change P.rank = _
    rw [p.property.2]
    simp
  have hsurj := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hdim)
  have hp : P * P = P := p.property.1.isIdempotentElem
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨w, hw⟩ := hsurj v
  change P *ᵥ w = v at hw
  change P *ᵥ v = 1 *ᵥ v
  rw [Matrix.one_mulVec, ← hw, Matrix.mulVec_mulVec, hp]

private lemma has_full_grass : HasGrassComponent ℂ 2 2 := by
  let p₀ : connectedComponent zeroProjection := ⟨zeroProjection, mem_connectedComponent⟩
  let g₀ : Grass 2 2 := ⟨1, by simp [isStarProjection_iff']⟩
  let := component_subsingleton zeroProjection
  let : Subsingleton (Grass 2 2) :=
    ⟨fun x y => Subtype.ext ((full_projection_eq_one x).trans (full_projection_eq_one y).symm)⟩
  exact ⟨zeroProjection, ⟨{
    toFun := fun _ => g₀
    invFun := fun _ => p₀
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _
    continuous_toFun := continuous_const
    continuous_invFun := continuous_const }⟩⟩

private noncomputable def lineProjection (i : Fin 2) : Grass 1 2 := by
  classical
  let d : Fin 2 → ℂ := fun j => if j = i then 1 else 0
  refine ⟨Matrix.diagonal d, ?_, ?_⟩
  · rw [isStarProjection_iff']
    constructor
    · rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext j
      by_cases h : j = i <;> simp [d, h]
    · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      congr 1
      funext j
      by_cases h : j = i <;> simp [d, h]
  · rw [Matrix.rank_diagonal]
    let : Unique {j // d j ≠ 0} :=
      { default := ⟨i, by simp [d]⟩
        uniq := fun j => Subtype.ext (by simpa [d] using j.property) }
    exact Fintype.card_unique

private lemma distinct_lines : lineProjection 0 ≠ lineProjection 1 := by
  intro h
  have hEntry := congrArg (fun p : Grass 1 2 => p.val 0 0) h
  norm_num [lineProjection, Matrix.diagonal] at hEntry

theorem disprove : ¬ (type_of% @OMA.S_mo_202052.main) := by
  intro h
  obtain ⟨p, ⟨e⟩⟩ := h ℂ complex_simple 2 2 le_rfl has_full_grass 1 (by omega)
  let := component_subsingleton p
  exact distinct_lines (e.symm.injective (Subsingleton.elim _ _))

end OMA.P_mo_202052

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202052.main) :=
  OMA.P_mo_202052.disprove
