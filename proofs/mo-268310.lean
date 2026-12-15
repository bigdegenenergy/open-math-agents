import OMAStatements.S_mo_268310

open OMA.S_mo_268310
open Cardinal Ordinal

namespace OMA.P_mo_268310

theorem card_countable_subsets (α : Type) (hα : ℵ₀ ≤ #α) :
    #(CountableSubsets α) = (#α) ^ ℵ₀ := by
  classical
  have hfun : #(ℕ → α) = (#α) ^ ℵ₀ := by simp [Cardinal.mk_arrow, Cardinal.mk_nat]
  rw [← hfun]
  apply le_antisymm
  · let enumerate (s : CountableSubsets α) : ℕ ≃ s.val :=
      (Cardinal.eq.mp (Cardinal.mk_nat.trans s.property.symm)).some
    let encode (s : CountableSubsets α) (n : ℕ) : α := (enumerate s n).val
    have hrange (s : CountableSubsets α) : Set.range (encode s) = s.val := by
      apply Set.Subset.antisymm
      · rintro x ⟨n, rfl⟩
        exact (enumerate s n).property
      · intro x hx
        obtain ⟨n, hn⟩ := (enumerate s).surjective ⟨x, hx⟩
        exact ⟨n, congrArg Subtype.val hn⟩
    apply Cardinal.mk_le_of_injective (f := encode)
    intro s t h
    apply Subtype.ext
    rw [← hrange s, ← hrange t, h]
  · have hprod : #(ℕ × α) = #α := by
      simpa [Cardinal.mk_prod, Cardinal.mk_nat] using Cardinal.aleph0_mul_eq hα
    let e : ℕ × α ≃ α := (Cardinal.eq.mp hprod).some
    let graph (f : ℕ → α) (n : ℕ) := e (n, f n)
    have hgraph (f : ℕ → α) : Function.Injective (graph f) := by
      intro m n h
      exact congrArg Prod.fst (e.injective h)
    let encode (f : ℕ → α) : CountableSubsets α :=
      ⟨Set.range (graph f), (Cardinal.mk_range_eq (graph f) (hgraph f)).trans Cardinal.mk_nat⟩
    apply Cardinal.mk_le_of_injective (f := encode)
    intro f g h
    funext n
    have hn : graph f n ∈ (encode g).val := by
      rw [← h]
      exact ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := hn
    have hp : (m, g m) = (n, f n) := e.injective hm
    have hmn : m = n := congrArg Prod.fst hp
    subst m
    exact (congrArg Prod.snd hp).symm

end OMA.P_mo_268310

theorem OMA.solution : type_of% @OMA.S_mo_268310.main := by
  intro α hα
  have hcard := OMA.P_mo_268310.card_countable_subsets α hα
  have hcof : ℵ₀ < ((#α) ^ ℵ₀).ord.cof :=
    Cardinal.lt_cof_ord_power le_rfl (Cardinal.one_lt_aleph0.trans_le hα)
  refine ⟨hcard, hcof, ?_, ?_, ?_⟩
  · change ¬ #(Set.univ : Set (CountableSubsets α)) < (#α) ^ ℵ₀
    rw [Cardinal.mk_univ, hcard]
    exact lt_irrefl _
  · intro X Y hXY hY
    exact (Cardinal.mk_le_mk_of_subset hXY).trans_lt hY
  · intro f hf
    change #(⋃ n, f n) < (#α) ^ ℵ₀
    have hn : #ℕ < ((#α) ^ ℵ₀).ord.cof := Cardinal.mk_nat.symm ▸ hcof
    have hlt := hn.trans_le (Ordinal.cof_ord_le ((#α) ^ ℵ₀))
    have hsup : (⨆ n, #(f n)) < (#α) ^ ℵ₀ :=
      Cardinal.iSup_lt_of_lt_cof_ord hn hf
    exact (Cardinal.mk_iUnion_le f).trans_lt
      (Cardinal.mul_lt_of_lt ((Cardinal.mk_nat ▸ hlt).le) hlt hsup)
