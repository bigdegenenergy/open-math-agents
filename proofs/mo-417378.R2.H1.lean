import OMAReductions.R_mo_417378_R2

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_417378 (edges cutSize)
open scoped BigOperators

private theorem count_separating_colors (a b : Fin 3) (hne : a ≠ b) :
    (∑ i : Fin 3, if decide (a = i) ≠ decide (b = i) then (1 : ℕ) else 0) = 2 := by
  fin_cases a <;> fin_cases b <;> first | decide | exact (hne rfl).elim

theorem OMA.solution : OMA.R_mo_417378_R2.H1 := by
  classical
  intro n G hG
  obtain ⟨c⟩ := hG
  let side (i : Fin 3) (v : Fin n) : Bool := decide (c v = i)
  have hcount (i : Fin 3) :
      cutSize G (side i) =
        ∑ e ∈ edges G, if side i e.1 ≠ side i e.2 then (1 : ℕ) else 0 := by
    exact (Finset.sum_boole _ _).symm
  have htotal : (∑ i : Fin 3, cutSize G (side i)) = 2 * (edges G).card := by
    calc
      (∑ i : Fin 3, cutSize G (side i)) =
          ∑ i : Fin 3, ∑ e ∈ edges G,
            if side i e.1 ≠ side i e.2 then (1 : ℕ) else 0 := by
              exact Finset.sum_congr rfl (fun i _ => hcount i)
      _ = ∑ e ∈ edges G, ∑ i : Fin 3,
            if side i e.1 ≠ side i e.2 then (1 : ℕ) else 0 := Finset.sum_comm
      _ = ∑ _e ∈ edges G, (2 : ℕ) := by
            apply Finset.sum_congr rfl
            intro e he
            have hadj : G.Adj e.1 e.2 := (Finset.mem_filter.mp he).2.2
            exact count_separating_colors (c e.1) (c e.2) (c.valid hadj)
      _ = 2 * (edges G).card := by simp [Nat.mul_comm]
  by_contra h
  have hlt (i : Fin 3) : 3 * cutSize G (side i) < 2 * (edges G).card :=
    lt_of_not_ge (fun hi => h ⟨side i, hi⟩)
  have hsum := htotal
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
  have h0 := hlt 0
  have h1 := hlt 1
  have h2 := hlt 2
  change cutSize G (side 0) + (cutSize G (side 1) + cutSize G (side 2)) = _ at hsum
  omega
