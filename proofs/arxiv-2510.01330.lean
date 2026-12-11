import OMAStatements.S_arxiv_2510_01330

open OMA.S_arxiv_2510_01330
open DihedralGroup Subgroup

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_01330.main := by
  intro q hq
  letI : NeZero (2 * q) := ⟨by omega⟩
  have hrot : Nat.card (zpowers (r (1 : ZMod (2 * q)))) = 2 * q := by
    rw [Nat.card_zpowers, orderOf_r_one]
  refine ⟨inferInstance, hrot, ?_⟩
  intro K hK hcard
  obtain ⟨g, hg⟩ := K.isCyclic_iff_exists_zpowers_eq_top.mp hK
  apply Subgroup.eq_of_le_of_card_ge _ (hrot.trans hcard.symm).le
  rw [← hg, zpowers_le]
  cases g with
  | r i =>
      simpa only [r_one_pow, ZMod.natCast_zmod_val] using
        (npow_mem_zpowers (r (1 : ZMod (2 * q))) i.val)
  | sr i =>
      rw [← hg, Nat.card_zpowers, orderOf_sr] at hcard
      omega
