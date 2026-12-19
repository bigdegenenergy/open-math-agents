import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R2
import Mathlib.Data.Nat.Prime.Factorial

/-! Neither the index nor its predecessor is prime in a nontrivial factorial solution. -/

-- Credit: @bigdegenenergy

private lemma prime_not_dvd_factorial_list {p : ℕ} (hp : Nat.Prime p)
    (l : List ℕ) (hlt : ∀ a ∈ l, a < p) : ¬ p ∣ (l.map Nat.factorial).prod := by
  induction l with
  | nil => simpa using hp.not_dvd_one
  | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, hp.dvd_mul]
      rintro (ha | hl)
      · exact (not_le_of_gt (hlt a List.mem_cons_self)) (hp.dvd_factorial.mp ha)
      · exact ih (fun b hb => hlt b (List.mem_cons_of_mem _ hb)) hl

theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_maximal_solution_R2.H1 := by
  intro n l hs
  rcases hs with ⟨heq, hsrt, hhead, _⟩
  have hlt : ∀ a ∈ l, a < n - 1 := by
    cases l with
    | nil => simp
    | cons b l =>
        change b < n - 1 at hhead
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hhead
        · exact lt_of_le_of_lt ((List.pairwise_cons.mp hsrt).1 a ha) hhead
  have exclude : ∀ p : ℕ, n - 1 ≤ p → p ≤ n → ¬ Nat.Prime p := by
    intro p hlo hhi hp
    have hd := hp.dvd_factorial.mpr hhi
    rw [heq] at hd
    exact prime_not_dvd_factorial_list hp l (fun a ha => lt_of_lt_of_le (hlt a ha) hlo) hd
  exact ⟨exclude n (Nat.sub_le n 1) le_rfl, exclude (n - 1) le_rfl (Nat.sub_le n 1)⟩
