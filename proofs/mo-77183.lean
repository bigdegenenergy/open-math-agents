import OMAStatements.S_mo_77183
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

open OMA.S_mo_77183

theorem OMA.solution : type_of% @OMA.S_mo_77183.main := by
  intro V _ _ E depth D val hEdge hDepth
  let B := {p : ↥E × Fin D // depth p.1.val.1 < p.2.val ∧ p.2.val < depth p.1.val.2}
  letI : Fintype B := inferInstanceAs (Fintype {p : ↥E × Fin D //
    depth p.1.val.1 < p.2.val ∧ p.2.val < depth p.1.val.2})
  let level : V ⊕ B → ℕ
    | .inl v => depth v
    | .inr b => b.val.2.val
  let output : V ⊕ B → Bool
    | .inl v => val v
    | .inr b => val b.val.1.val.1
  let connects : V ⊕ B → V ⊕ B → Prop
    | .inl u, .inl v => (u, v) ∈ E
    | .inl u, .inr b => u = b.val.1.val.1
    | .inr a, .inl v => a.val.1.val.2 = v
    | .inr a, .inr b => a.val.1 = b.val.1
  let edge (a b : V ⊕ B) := level b = level a + 1 ∧ connects a b
  refine ⟨V ⊕ B, inferInstance, edge, level, output, Sum.inl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    cases h
    rfl
  · intro v
    exact ⟨rfl, rfl⟩
  · intro a
    cases a with
    | inl v => exact hDepth v
    | inr b => exact Nat.le_of_lt b.val.2.isLt
  · intro a b h
    exact h.1
  · intro e he
    rcases e with ⟨u, v⟩
    have huv := hEdge (u, v) he
    change depth u < depth v at huv
    by_cases hadj : depth v = depth u + 1
    · exact ⟨Sum.inl u, ⟨hadj, he⟩, rfl⟩
    · have hi : depth v - 1 < depth v := by omega
      have hj : depth u < depth v - 1 := by omega
      let b : B := ⟨⟨⟨(u, v), he⟩, ⟨depth v - 1, hi.trans_le (hDepth v)⟩⟩, hj, hi⟩
      refine ⟨Sum.inr b, ⟨?_, rfl⟩, rfl⟩
      change depth v = (depth v - 1) + 1
      omega
  · intro b hab
    cases b with
    | inl v => exact (hab v rfl).elim
    | inr b =>
      have hlow := b.property.1
      have hhigh := b.property.2
      refine ⟨?_, ?_⟩
      · by_cases hadj : b.val.2.val = depth b.val.1.val.1 + 1
        · exact ⟨Sum.inl b.val.1.val.1, hadj, rfl⟩
        · have hi : b.val.2.val - 1 < b.val.2.val := by omega
          have hj : depth b.val.1.val.1 < b.val.2.val - 1 := by omega
          let a : B := ⟨⟨b.val.1, ⟨b.val.2.val - 1, hi.trans b.val.2.isLt⟩⟩,
            hj, hi.trans hhigh⟩
          refine ⟨Sum.inr a, ?_, rfl⟩
          change b.val.2.val = (b.val.2.val - 1) + 1
          omega
      · intro a h
        cases a with
        | inl u =>
          have hsource : u = b.val.1.val.1 := h.2
          exact (congrArg val hsource).symm
        | inr a =>
          have hsame : a.val.1 = b.val.1 := h.2
          exact (congrArg (fun e : ↥E => val e.val.1) hsame).symm
  · rw [Fintype.card_sum]
    apply Nat.add_le_add_left
    calc
      Fintype.card B ≤ Fintype.card (↥E × Fin D) :=
        Fintype.card_le_of_injective (fun b : B => b.val) Subtype.val_injective
      _ = E.card * D := by rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
