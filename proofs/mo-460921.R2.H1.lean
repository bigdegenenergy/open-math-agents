import OMAReductions.R_mo_460921_R2

/- Credit: @bigdegenenergy. -/

theorem OMA.solution : OMA.R_mo_460921_R2.H1 := by
  classical
  intro k n m hk G e hAdj
  let z : Fin k := ⟨0, by omega⟩
  let rep : Fin m × Bool ↪ Fin n :=
    ⟨fun p => e.symm (p.1, (p.2, z)), by
      intro p q hpq
      have h := e.symm.injective hpq
      exact Prod.ext (congrArg (fun r : Fin m × (Bool × Fin k) => r.1) h)
        (congrArg (fun r : Fin m × (Bool × Fin k) => r.2.1) h)⟩
  have hrep (p : Fin m × Bool) : e (rep p) = (p.1, (p.2, z)) :=
    e.apply_symm_apply _
  refine ⟨Finset.univ.map rep, ?_, ?_⟩
  · intro v
    let p : Fin m × Bool := ((e v).1, !(e v).2.1)
    right
    refine ⟨rep p, Finset.mem_map.mpr ⟨p, Finset.mem_univ _, rfl⟩, ?_⟩
    apply (hAdj _ _).mpr
    rw [hrep]
    refine ⟨rfl, ?_⟩
    change (!(e v).2.1) ≠ (e v).2.1
    cases (e v).2.1 <;> decide
  · have hn := Fintype.card_congr e
    simpa [Fintype.card_prod, Nat.mul_assoc] using hn.symm
