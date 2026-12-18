import OMAReductions.R_mo_510858_R1

/- Credit: @bigdegenenergy. -/

open SimpleGraph OMA.S_mo_510858

theorem OMA.solution : OMA.R_mo_510858_R1.H1 := by
  intro V G m e hc hm hadj
  -- Unit increments in the labeling are edges.
  have hline (a : ℤ) (n : ℕ) : G.dist (e.symm a) (e.symm (a + n)) ≤ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : G.Adj (e.symm (a + n)) (e.symm (a + (n + 1 : ℕ))) := by
        apply (hadj _ _).2
        simp only [Equiv.apply_symm_apply, Nat.cast_add, Nat.cast_one]
        have hdiff : (a + (n : ℤ)) - (a + ((n : ℤ) + 1)) = -1 := by omega
        rw [hdiff]
        exact ⟨by decide, hm⟩
      calc
        _ ≤ G.dist (e.symm a) (e.symm (a + n)) +
            G.dist (e.symm (a + n)) (e.symm (a + (n + 1 : ℕ))) := hc.dist_triangle
        _ ≤ n + 1 := add_le_add ih (le_of_eq (dist_eq_one_iff_adj.mpr hstep))
  have hord (x y : V) (hxy : e x ≤ e y) : G.dist x y ≤ (e y - e x).natAbs := by
    have hz : e x + ((e y - e x).natAbs : ℤ) = e y := by
      rw [Int.natAbs_of_nonneg (sub_nonneg.mpr hxy)]
      omega
    simpa only [hz, Equiv.symm_apply_apply] using hline (e x) (e y - e x).natAbs
  have hflip (a b : ℤ) : (a - b).natAbs = (b - a).natAbs := by
    rw [← Int.natAbs_neg (a - b), neg_sub]
  have hlower (x y : V) : G.dist x y ≤ (e x - e y).natAbs := by
    rcases le_total (e x) (e y) with h | h
    · rw [hflip]
      exact hord x y h
    · rw [SimpleGraph.dist_comm]
      exact hord y x h
  -- In the other direction, each walk edge contributes at most m.
  have hwalk {x y : V} (p : G.Walk x y) : (e x - e y).natAbs ≤ m * p.length := by
    induction p with
    | nil => simp
    | @cons x z y h p ih =>
      calc
        (e x - e y).natAbs = ((e x - e z) + (e z - e y)).natAbs := by
          rw [sub_add_sub_cancel]
        _ ≤ (e x - e z).natAbs + (e z - e y).natAbs := Int.natAbs_add_le _ _
        _ ≤ m + m * p.length := add_le_add ((hadj _ _).1 h).2 ih
        _ = m * (Walk.cons h p).length := by simp [Nat.mul_add, Nat.add_comm]
  have hupper (x y : V) : (e x - e y).natAbs ≤ m * G.dist x y := by
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
    exact hp ▸ hwalk p
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨fun x _ => e x, (m : ℝ), 0, hm', le_rfl, ?_, ?_⟩
  · intro x y
    simp only [latticeDistance, Fin.sum_univ_one, sub_zero, add_zero]
    constructor
    · calc
        (G.dist x y : ℝ) / (m : ℝ) ≤ (G.dist x y : ℝ) := div_le_self (by positivity) hm'
        _ ≤ ((e x - e y).natAbs : ℝ) := by exact_mod_cast hlower x y
    · exact_mod_cast hupper x y
  · intro z
    refine ⟨e.symm (z 0), ?_⟩
    simp [latticeDistance]
