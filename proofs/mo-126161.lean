import OMAStatements.S_mo_126161

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_126161.main := by
  intro m n
  refine ⟨Ioc 0 m ×ˢ Ioc 0 n, by simp, ?_⟩
  intro ⟨x, y⟩ h
  simp only [mem_product, mem_Ioc] at h
  obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := h
  refine ⟨hx1, hy1, ?_⟩
  nlinarith
