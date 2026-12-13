import OMAStatements.S_mo_310072

open OMA.S_mo_310072

theorem OMA.solution : type_of% @OMA.S_mo_310072.main := by
  intro V _ _ G _ g b hgb hdegree hthree hone
  have hfilter :
      (Finset.univ.filter fun v : V => ¬ G.degree v = 3) =
        (Finset.univ.filter fun v : V => G.degree v = 1) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hdegree v with hv | hv <;> simp [hv]
  have hvertices := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset V)) (fun v => G.degree v = 3)
  rw [hfilter, hthree, hone, Finset.card_univ] at hvertices
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun v => G.degree v = 3),
    hfilter] at hsum
  rw [Finset.sum_const_nat (fun v hv => (Finset.mem_filter.mp hv).2),
    Finset.sum_const_nat (fun v hv => (Finset.mem_filter.mp hv).2),
    hthree, hone] at hsum
  exact ⟨by omega, by omega, by omega⟩
