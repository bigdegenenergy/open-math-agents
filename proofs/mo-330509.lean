import OMAStatements.S_mo_330509

open OMA.S_mo_330509

theorem OMA.solution : type_of% @OMA.S_mo_330509.main := by
  intro n G h
  classical
  unfold edgeCount vertexDegree at *
  have hs := G.sum_degrees_eq_twice_card_edges
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  exact hs.symm
