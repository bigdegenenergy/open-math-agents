import OMAStatements.S_mo_512638

open OMA.S_mo_512638

theorem OMA.solution : type_of% @OMA.S_mo_512638.main := by
  intro A P hne _ hdisj
  refine ⟨fun s => (hne s.1 s.2).some, ?_, fun s => (hne s.1 s.2).some_mem⟩
  intro s t hst
  apply Subtype.ext
  exact hdisj.elim_set s.2 t.2 (hne s.1 s.2).some (hne s.1 s.2).some_mem
    (by simp only at hst; rw [hst]; exact (hne t.1 t.2).some_mem)
