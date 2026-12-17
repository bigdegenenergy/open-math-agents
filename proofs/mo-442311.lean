import OMAStatements.S_mo_442311
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.SchroederBernstein

open OMA.S_mo_442311

namespace OMA.P_mo_442311

universe u

theorem wop : WOP.{u} := by
  intro α
  refine ⟨WellOrderingRel, ?_, ?_, ?_, ?_⟩
  · intro a; exact irrefl_of WellOrderingRel a
  · intro a b c h1 h2; exact trans_of WellOrderingRel h1 h2
  · intro a b; exact trichotomous_of WellOrderingRel a b
  · exact (WellOrderingRel.isWellOrder (α := α)).wf

theorem le_of_emb {A B : Type u} (f : A ↪ B) : CardLe A B := by
  refine ⟨fun a b => f a = b, ?_, ?_⟩
  · intro a; exact ⟨f a, rfl, fun b' h => h.symm⟩
  · intro a₁ a₂ b h1 h2; exact f.injective (h1.trans h2.symm)

theorem comp (A B : Type u) : CardComp A B := by
  rcases Function.Embedding.total A B with hf | hf
  · obtain ⟨f⟩ := hf
    exact Or.inl (le_of_emb f)
  · obtain ⟨f⟩ := hf
    exact Or.inr (le_of_emb f)

theorem dle_of_emb {A B : Type u} (f : A ↪ B) : DualCardLe A B := by
  by_cases hA : Nonempty A
  · right
    obtain ⟨a0⟩ := hA
    haveI : Nonempty A := ⟨a0⟩
    classical
    refine ⟨fun b a => (∃ x, f x = b) ∧ a = Function.invFun f b ∨ (¬ ∃ x, f x = b) ∧ a = a0,
      ?_, ?_⟩
    · intro b
      by_cases hb : ∃ x, f x = b
      · refine ⟨Function.invFun f b, Or.inl ⟨hb, rfl⟩, ?_⟩
        intro a' h
        rcases h with ⟨_, h⟩ | ⟨h1, _⟩
        · exact h
        · exact absurd hb h1
      · refine ⟨a0, Or.inr ⟨hb, rfl⟩, ?_⟩
        intro a' h
        rcases h with ⟨h1, _⟩ | ⟨_, h⟩
        · exact absurd h1 hb
        · exact h
    · intro a
      refine ⟨f a, Or.inl ⟨⟨a, rfl⟩, ?_⟩⟩
      exact (Function.leftInverse_invFun f.injective a).symm
  · left
    intro a; exact hA ⟨a⟩

theorem dcomp (A B : Type u) : DualCardComp A B := by
  rcases Function.Embedding.total A B with hf | hf
  · obtain ⟨f⟩ := hf
    exact Or.inl (dle_of_emb f)
  · obtain ⟨f⟩ := hf
    exact Or.inr (dle_of_emb f)

theorem gen_of_two {κ : Type u} (i j : κ) (h : i ≠ j) :
    GenTrichotomy κ ∧ DualGenTrichotomy κ :=
  ⟨fun F => ⟨i, j, h, comp _ _⟩, fun F => ⟨i, j, h, dcomp _ _⟩⟩

theorem two_of_gen {κ : Type u} (h : GenTrichotomy κ) : ∃ i j : κ, i ≠ j := by
  obtain ⟨i, j, hij, _⟩ := h (fun _ => PUnit)
  exact ⟨i, j, hij⟩

theorem two_of_dgen {κ : Type u} (h : DualGenTrichotomy κ) : ∃ i j : κ, i ≠ j := by
  obtain ⟨i, j, hij, _⟩ := h (fun _ => PUnit)
  exact ⟨i, j, hij⟩

theorem two_of_le {κ₁ κ₂ : Type u} (hle : CardLe κ₁ κ₂) (h : ∃ i j : κ₁, i ≠ j) :
    ∃ i j : κ₂, i ≠ j := by
  obtain ⟨R, ⟨hf, hinj⟩⟩ := hle
  obtain ⟨i, j, hij⟩ := h
  obtain ⟨bi, hbi, _⟩ := hf i
  obtain ⟨bj, hbj, _⟩ := hf j
  refine ⟨bi, bj, ?_⟩
  intro he
  subst he
  exact hij (hinj i j bi hbi hbj)

theorem two_of_not_le {κ ι : Type u} (c : ι) (h : ¬ CardLe κ ι) : ∃ i j : κ, i ≠ j := by
  classical
  by_contra hc
  push_neg at hc
  apply h
  refine ⟨fun _ b => b = c, ?_, ?_⟩
  · intro a; exact ⟨c, rfl, fun b' h => h⟩
  · intro a₁ a₂ _ _ _; exact hc a₁ a₂

end OMA.P_mo_442311

open OMA.P_mo_442311 in
theorem OMA.solution : type_of% @OMA.S_mo_442311.main := by
  intro _
  refine ⟨⟨fun _ => comp, fun _ => wop⟩, ⟨fun _ => dcomp, fun _ => wop⟩,
    ?_, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨fun _ => wop, fun _ F => ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, comp _ _⟩⟩
    intro h; have := congrArg Fin.val h; simp at this
  · intro n hn
    refine ⟨fun _ => wop, fun _ F => ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, dcomp _ _⟩⟩
    intro h; have := congrArg Fin.val h; simp at this
  · intro κ₁ κ₂ hle
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨i, j, hij⟩ := two_of_le hle (two_of_gen h)
      exact (gen_of_two i j hij).1
    · obtain ⟨i, j, hij⟩ := two_of_le hle (two_of_dgen h)
      exact (gen_of_two i j hij).2
  · intro ι B hB
    obtain ⟨c, _⟩ := hB.2 PUnit
    refine ⟨fun κ hκ => ?_, ?_⟩
    · obtain ⟨i, j, hij⟩ := two_of_not_le c hκ
      exact gen_of_two i j hij
    · refine gen_of_two (fun _ => True) (fun _ => False) ?_
      intro h
      have := congrFun h c
      simp at this
