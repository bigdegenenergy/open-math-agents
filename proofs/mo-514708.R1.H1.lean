import OMAReductions.R_mo_514708_R1

/-! Credit: @bigdegenenergy. -/

private theorem rotate_to_exception {a b m : ℕ} {l : List ℕ}
    (h : l.Perm (b :: List.replicate m a)) :
    List.IsRotated l (b :: List.replicate m a) := by
  have hb : b ∈ l := h.mem_iff.mpr (by simp)
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hb
  have hr : List.IsRotated (u ++ b :: v) (b :: (v ++ u)) :=
    List.isRotated_append
  have ht : (v ++ u).Perm (List.replicate m a) := (hr.perm.symm.trans h).cons_inv
  have hlen : (v ++ u).length = m := by simpa using ht.length_eq
  have he : v ++ u = List.replicate m a := by
    rw [← hlen]
    apply List.eq_replicate_length.mpr
    intro x hx
    exact List.eq_of_mem_replicate (ht.mem_iff.mp hx)
  rwa [he] at hr

theorem OMA.solution : OMA.R_mo_514708_R1.H1 := by
  intro p hp hd hprime
  refine ⟨hp, ?_⟩
  intro l hl
  obtain ⟨a, b, i, j, he⟩ := hd
  have hr : List.IsRotated (Nat.digits 10 p) (b :: List.replicate (j + i) a) := by
    rw [he, List.replicate_add]
    exact List.isRotated_append
  have hlr := rotate_to_exception (hl.trans hr.perm)
  obtain ⟨k, hk⟩ := hr.trans hlr.symm
  rw [← hk]
  exact hprime k
