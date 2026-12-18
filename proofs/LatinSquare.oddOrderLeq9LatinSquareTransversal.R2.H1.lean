import OMAReductions.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R2

-- Credit: @bigdegenenergy

private theorem fin_double_injective_of_odd {n : ℕ} (hn : Odd n) :
    Function.Injective (fun x : Fin n => x + x) := by
  intro a b hab
  have hm := congrArg Fin.val hab
  simp only [Fin.val_add] at hm
  have ha := a.isLt
  have hb := b.isLt
  obtain ⟨k, hk⟩ := hn
  have mod_double (x : ℕ) (hx : x < n) :
      (x + x) % n = if x + x < n then x + x else x + x - n := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ x + x)]
      exact Nat.mod_eq_of_lt (by omega)
  rw [mod_double _ ha, mod_double _ hb] at hm
  apply Fin.ext
  split_ifs at hm <;> omega

theorem OMA.solution : OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R2.H1 := by
  intro n _ hn L hiso
  obtain ⟨r, c, s, h⟩ := hiso
  let σ : Fin n → Fin n := fun i => c.symm (r i)
  have hσ (i : Fin n) : c (σ i) = r i := c.apply_symm_apply (r i)
  refine ⟨σ, c.symm.injective.comp r.injective, ?_⟩
  intro i j hij
  apply r.injective
  apply fin_double_injective_of_odd hn
  change L.mat i (σ i) = L.mat j (σ j) at hij
  have hs := congrArg (fun x => s x) hij
  rwa [h, h, hσ, hσ] at hs
