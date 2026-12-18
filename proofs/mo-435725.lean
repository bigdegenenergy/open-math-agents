import OMAStatements.S_mo_435725

open OMA.S_mo_435725

theorem OMA.solution : type_of% @OMA.S_mo_435725.main := by
  classical
  intro V _ D hD p hp U u v hgap σ hcost
  have hperm : (∑ x, p (σ x)) = ∑ x, p x := Equiv.sum_comp σ p
  have hbound (a : V) : D a (σ a) - p a - p (σ a) ≤ U - 2 * (∑ x, p x) := by
    have hsingle := Finset.single_le_sum
      (f := fun x => D x (σ x) - p x - p (σ x))
      (fun x _ => by linarith [hp x (σ x)]) (Finset.mem_univ a)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hperm] at hsingle
    linarith
  constructor
  · intro huv
    have h := hbound u
    rw [huv] at h
    exact (not_lt_of_ge h) hgap
  · intro hvu
    have h := hbound v
    rw [hvu, hD v u] at h
    linarith
