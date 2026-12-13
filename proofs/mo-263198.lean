import OMAStatements.S_mo_263198

open OMA.S_mo_263198

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263198.main) := by
  intro h
  let A : NNReal → ENNReal := fun m => if m ≤ 1 then 0 else ⊤
  have hzero (m : NNReal) (hm : m ≤ 1) : A m = 0 := by
    simp [A, hm]
  have htop (m : NNReal) (hm : 1 < m) : A m = ⊤ := by
    simp [A, not_le.mpr hm]
  have hmono : Monotone A := by
    intro x y hxy
    by_cases hy : y ≤ 1
    · rw [hzero y hy, hzero x (hxy.trans hy)]
    · rw [htop y (lt_of_not_ge hy)]
      exact le_top
  have hleft (x : NNReal) :
      Filter.Tendsto A (nhdsWithin x (Set.Iio x)) (nhds (A x)) := by
    apply Filter.Tendsto.congr' (f₁ := fun _ => A x) _ tendsto_const_nhds
    by_cases hx : x ≤ 1
    · filter_upwards [eventually_mem_nhdsWithin (a := x) (s := Set.Iio x)] with y hy
      rw [hzero x hx, hzero y ((Set.mem_Iio.mp hy).le.trans hx)]
    · have hx' : 1 < x := lt_of_not_ge hx
      have hev : Set.Ioi (1 : NNReal) ∈ nhdsWithin x (Set.Iio x) :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hx')
      filter_upwards [hev] with y hy
      rw [htop x hx', htop y (Set.mem_Ioi.mp hy)]
  have hfinite : ∃ ε : NNReal, 0 < ε ∧ A ε < ⊤ := by
    exact ⟨1, zero_lt_one, by rw [hzero 1 le_rfl]; exact ENNReal.zero_lt_top⟩
  obtain ⟨m₀, _, hbelow, habove⟩ := h A hmono hleft hfinite
  have hlt : ((1 : NNReal) : ENNReal) < m₀ := by
    apply lt_of_not_ge
    intro hm
    have heq := habove 1 hm
    rw [hzero 1 le_rfl] at heq
    exact ENNReal.zero_lt_top.ne heq
  obtain ⟨m, hm, hmm₀⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hfin := hbelow m hmm₀
  rw [htop m (ENNReal.coe_lt_coe.mp hm)] at hfin
  exact (lt_irrefl _ hfin)
