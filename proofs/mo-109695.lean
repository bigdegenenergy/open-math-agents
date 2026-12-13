import OMAStatements.S_mo_109695

open OMA.S_mo_109695

namespace OMA.P_mo_109695

def successorLevel (x : Set.Iio Ordinal.omega0.{0}) : Set.Iio Ordinal.omega0.{0} :=
  ⟨Order.succ x.val, Ordinal.isSuccLimit_omega0.succ_lt x.property⟩

def limitEquiv : InvLimitAtOmega ≃ (Set.Iio Ordinal.omega0.{0} → Bool) where
  toFun s x := (s.val (successorLevel x)).val ⟨x.val, Order.lt_succ x.val⟩
  invFun f :=
    ⟨fun β => ⟨fun x => f ⟨x.val, lt_trans (Set.mem_Iio.mp x.property) (Set.mem_Iio.mp β.property)⟩,
      fun h => (not_le_of_gt β.property h).elim⟩, fun _ _ _ _ => rfl⟩
  left_inv s := by
    apply Subtype.ext
    funext β
    apply Subtype.ext
    funext x
    exact Eq.symm (s.property (successorLevel ⟨x.val, lt_trans (Set.mem_Iio.mp x.property) (Set.mem_Iio.mp β.property)⟩) β
      (Order.succ_le_of_lt x.property) ⟨x.val, Order.lt_succ x.val⟩)
  right_inv _ := by
    funext x
    rfl

end OMA.P_mo_109695

theorem OMA.solution : type_of% @OMA.S_mo_109695.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β h f hf
    change (Ordinal.omega0 ≤ α → ∀ x, f x = false) at hf
    exact fun hβ x => hf (hβ.trans h) ⟨x.val, x.property.trans_le h⟩
  · intro α _
    refine ⟨⟨fun _ => false, fun _ _ => rfl⟩, ?_⟩
    apply lt_trans _ (Order.lt_succ Cardinal.aleph0)
    by_cases h : α < Ordinal.omega0
    · refine lt_of_le_of_lt (Cardinal.mk_subtype_le _) ?_
      rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.lift_two, Cardinal.lift_uzero,
        Cardinal.mk_Iio_ordinal]
      apply Cardinal.power_lt_aleph0
      · exact Cardinal.nat_lt_aleph0 2
      · rw [← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_lt]
        exact Cardinal.lt_ord.mp (Cardinal.ord_aleph0.symm ▸ h)
    · apply lt_of_le_of_lt _ Cardinal.one_lt_aleph0
      apply Cardinal.mk_le_one_iff_set_subsingleton.mpr
      intro f hf g hg
      change (Ordinal.omega0 ≤ α → ∀ x, f x = false) at hf
      change (Ordinal.omega0 ≤ α → ∀ x, g x = false) at hg
      exact funext fun x => (hf (le_of_not_gt h) x).trans (hg (le_of_not_gt h) x).symm
  · have hc : Cardinal.mk InvLimitAtOmega = 2 ^ Cardinal.aleph0.{1} := by
      have he := Cardinal.mk_congr_lift OMA.P_mo_109695.limitEquiv
      simpa only [Cardinal.lift_id, Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.lift_two,
        Cardinal.lift_uzero, Cardinal.mk_Iio_ordinal, Ordinal.card_omega0,
        Cardinal.lift_aleph0] using he
    exact ⟨hc, hc.symm ▸ Order.succ_le_of_lt (Cardinal.cantor Cardinal.aleph0)⟩
