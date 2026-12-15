import OMAStatements.S_mo_283119
import Mathlib.Tactic.Abel

open OMA.S_mo_283119

theorem OMA.solution : type_of% @OMA.S_mo_283119.main := by
  intro E_X F_X E_Z F_Z E_t F_t _ _ _ _ _ _ _ _ _ _ _ _ L L_Z L_t D
  rintro ⟨P_Z, hZR, hZL⟩ ⟨P_t, htR, htL⟩
  let P := D.η_Z.comp (P_Z.comp D.β_Z) + D.η_t.comp (P_t.comp D.β_t)
  have hRight : IsCompactOperator (L.comp P - ContinuousLinearMap.id ℝ F_X : F_X → F_X) := by
    rw [← D.partition_F]
    have hZ := (D.comm_right_Z.comp_clm (P_Z.comp D.β_Z)).add
      ((hZR.comp_clm D.β_Z).clm_comp D.η_Z')
    have ht := (D.comm_right_t.comp_clm (P_t.comp D.β_t)).add
      ((htR.comp_clm D.β_t).clm_comp D.η_t')
    refine Eq.mpr (congrArg (fun f : F_X → F_X => IsCompactOperator f) ?_) (hZ.add ht)
    funext x
    simp only [P, FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
      Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      map_add, map_sub]
    abel
  have hLeft : IsCompactOperator (P.comp L - ContinuousLinearMap.id ℝ E_X : E_X → E_X) := by
    rw [← D.partition_E]
    have hZ := (D.comm_left_Z.clm_comp (D.η_Z.comp P_Z)).add
      ((hZL.comp_clm D.β_Z').clm_comp D.η_Z)
    have ht := (D.comm_left_t.clm_comp (D.η_t.comp P_t)).add
      ((htL.comp_clm D.β_t').clm_comp D.η_t)
    refine Eq.mpr (congrArg (fun f : E_X → E_X => IsCompactOperator f) ?_) (hZ.add ht)
    funext x
    simp only [P, FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
      Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      map_add, map_sub]
    abel
  refine ⟨⟨P, hRight, hLeft⟩, FiniteDimensional.of_isCompactOperator_id ?_⟩
  let K := ContinuousLinearMap.id ℝ E_X - P.comp L
  have hK : IsCompactOperator (K.toLinearMap : E_X → E_X) := by
    change IsCompactOperator (⇑(ContinuousLinearMap.id ℝ E_X - P.comp L))
    simpa only [FunLike.coe_sub, neg_sub] using hLeft.neg
  have hFix (x : E_X) (hx : x ∈ L.ker) : K x = x := by
    have hz : L x = 0 := hx
    simp [K, hz]
  have hPreserve (x : E_X) (hx : x ∈ L.ker) : K.toLinearMap x ∈ L.ker := by
    change K x ∈ L.ker
    rw [hFix x hx]
    exact hx
  have hCompact := hK.restrict hPreserve L.isClosed_ker
  have hId : (⇑(K.toLinearMap.restrict hPreserve) : L.ker → L.ker) = id := by
    funext x
    exact Subtype.ext (hFix x x.property)
  rw [← hId]
  exact hCompact
