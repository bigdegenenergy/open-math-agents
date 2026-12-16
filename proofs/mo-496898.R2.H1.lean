import OMAReductions.R_mo_496898_R2

/- Credit: @bigdegenenergy. -/

theorem OMA.solution : OMA.R_mo_496898_R2.H1 := by
  intro n x m b hm hb
  let P : ℕ := ∏ j ∈ Finset.range n, (x + b j)
  have hP : 0 < P := Finset.prod_pos fun j hj =>
    lt_trans Nat.zero_lt_one (hb j (Finset.mem_range.mp hj))
  have hd : 0 < m * P := Nat.mul_pos hm hP
  refine ⟨m * P, hd, ⟨P, rfl⟩, ?_⟩
  intro t ht j hj
  have hfactor : (x + b j) ∣ P :=
    Finset.dvd_prod_of_mem (fun k => x + b k) (Finset.mem_range.mpr hj)
  have hmultiple : (x + b j) ∣ t * (m * P) :=
    hfactor.trans ⟨t * m, by ac_rfl⟩
  have hsum : (x + b j) ∣ (x + t * (m * P)) + b j := by
    rw [Nat.add_right_comm x]
    exact dvd_add (dvd_refl (x + b j)) hmultiple
  have hlt : x + b j < (x + t * (m * P)) + b j := by
    have hpos := Nat.mul_pos ht hd
    omega
  refine ⟨(hb j hj).trans hlt, fun hp => ?_⟩
  exact hlt.ne ((Nat.dvd_prime_two_le hp (hb j hj)).mp hsum)
