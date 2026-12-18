import OMAReductions.R_Green14_W_3_18_R3

-- Credit: @bigdegenenergy.
open Set

theorem OMA.solution : OMA.R_Green14_W_3_18_R3.H1 := by
  classical
  intro c hc
  by_contra h
  -- If no block is all blue, choose one red point from each block.
  have hex (j : Fin 17) : ∃ x : Icc (1 : ℕ) 312,
      (18 * j.val + 1 ≤ x.val ∧ x.val ≤ 18 * j.val + 18) ∧ c x = 0 := by
    by_contra hn
    apply h
    refine ⟨j, fun x hl hu => ?_⟩
    have hz : c x ≠ 0 := fun hz => hn ⟨x, ⟨hl, hu⟩, hz⟩
    have ht : ∀ b : Fin 2, b ≠ 0 → b = 1 := by decide
    exact ht (c x) hz
  choose p hp using hex
  let f : Fin 17 → {x : Icc (1 : ℕ) 312 // c x = 0} :=
    fun j => ⟨p j, (hp j).2⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he : (p i).val = (p j).val :=
      congrArg (fun x : {x : Icc (1 : ℕ) 312 // c x = 0} => x.val.val) hij
    have hi := (hp i).1
    have hj := (hp j).1
    apply Fin.ext
    omega
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fin] at hcard
  omega
