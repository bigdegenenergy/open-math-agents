import OMAStatements.S_mo_403372

open OMA.S_mo_403372

namespace OMA.P_mo_403372

lemma card_remaining (n : ℕ) [NeZero n] (a b : ZMod n) (hab : a ≠ b) :
    (Finset.univ \ ({a, b} : Finset (ZMod n))).card = n - 2 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    ZMod.card, Finset.card_pair_eq_two_iff.mpr hab]

end OMA.P_mo_403372

theorem OMA.solution : type_of% @OMA.S_mo_403372.main := by
  intro p q _ _ hpq a b c d hab hcd
  let e := (ZMod.chineseRemainder hpq).toEquiv
  let s := Finset.univ \ ({a, b} : Finset (ZMod p))
  let t := Finset.univ \ ({c, d} : Finset (ZMod q))
  have h : survivors p q hpq a b c d = (s ×ˢ t).map e.symm.toEmbedding := by
    ext x
    rw [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_product]
    simp only [survivors, Finset.mem_filter, Finset.mem_univ, true_and,
      s, t, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    change (e x).1 ≠ a ∧ (e x).1 ≠ b ∧ (e x).2 ≠ c ∧ (e x).2 ≠ d ↔
      (¬ ((e x).1 = a ∨ (e x).1 = b)) ∧ (¬ ((e x).2 = c ∨ (e x).2 = d))
    tauto
  rw [h, Finset.card_map, Finset.card_product,
    OMA.P_mo_403372.card_remaining p a b hab, OMA.P_mo_403372.card_remaining q c d hcd]
