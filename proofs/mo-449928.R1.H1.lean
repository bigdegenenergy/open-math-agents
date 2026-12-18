import OMAReductions.R_mo_449928_R1

/- Credit: @bigdegenenergy. -/

theorem OMA.solution : OMA.R_mo_449928_R1.H1 := by
  intro n T hT ha hu
  obtain ⟨k, e, _⟩ := hT
  obtain ⟨u, p, hp, huniq⟩ := hu
  refine ⟨p, ?_⟩
  intro t
  have hcomm : u * t = t * u := by
    obtain ⟨a, rfl⟩ := e.surjective u
    obtain ⟨b, rfl⟩ := e.surjective t
    rw [← e.map_mul, ← e.map_mul, mul_comm]
  have htp : (t : Equiv.Perm (Fin n → ℂ)) p = p := by
    apply huniq
    have h := congrArg (fun s : T => (s : Equiv.Perm (Fin n → ℂ)) p) hcomm
    change (u : Equiv.Perm (Fin n → ℂ)) ((t : Equiv.Perm (Fin n → ℂ)) p) =
      (t : Equiv.Perm (Fin n → ℂ)) ((u : Equiv.Perm (Fin n → ℂ)) p) at h
    exact h.trans (congrArg (fun x => (t : Equiv.Perm (Fin n → ℂ)) x) hp)
  obtain ⟨l, b, hl⟩ := ha t
  have hbase : l p + b = p := (hl p).symm.trans htp
  refine ⟨l, ?_⟩
  ext x i
  change ((t : Equiv.Perm (Fin n → ℂ)) (x + p) - p) i = (l x) i
  rw [hl, map_add, add_assoc, hbase, add_sub_cancel_right]
