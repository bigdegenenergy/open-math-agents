import OMAReductions.R_mo_44865_R2

-- Credit: @bigdegenenergy

open OMA.S_mo_44865 (d p IsFullyComposite IsLargelyComposite)

private lemma prime_values {n : ℕ} (hn : n.Prime) : d n = 2 ∧ p n = n := by
  simp [d, p, hn.divisors, Ne.symm hn.ne_one]

private lemma even_product_lower_bound {m : ℕ} (hm : 2 < m) (he : 2 ∣ m) :
    2 * m ≤ p m := by
  have hsub : ({2, m} : Finset ℕ) ⊆ m.divisors := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨he, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hprod : (∏ k ∈ ({2, m} : Finset ℕ), k) ≤ p m :=
    Finset.prod_le_prod_of_subset_of_one_le' hsub fun k hk _ =>
      Nat.pos_of_mem_divisors hk
  have hne : 2 ≠ m := by omega
  simpa [hne] using hprod

theorem OMA.solution : OMA.R_mo_44865_R2.H1 := by
  intro n hn
  obtain ⟨hd, hp⟩ := prime_values hn
  by_cases hs : n ≤ 3
  · have hL : IsLargelyComposite n := by
      intro m hm hmn
      have hcases : m = 1 ∨ m = 2 := by omega
      rw [hd]
      rcases hcases with rfl | rfl <;> decide
    have hF : IsFullyComposite n := by
      intro m hm hmn
      have hcases : m = 1 ∨ m = 2 := by omega
      rw [hp]
      rcases hcases with rfl | rfl
      · exact (show p 1 ≤ 1 by decide).trans (by omega)
      · exact (show p 2 ≤ 2 by decide).trans hmn.le
    exact ⟨fun _ => hL, fun _ => hF⟩
  · have ho : n % 2 = 1 := hn.eq_two_or_odd.resolve_left (by omega)
    have h4 : 4 < n := by omega
    have hL : ¬ IsLargelyComposite n := by
      intro h
      have h' := h 4 (by decide) h4
      rw [hd] at h'
      exact (show ¬ d 4 ≤ 2 by decide) h'
    have hF : ¬ IsFullyComposite n := by
      intro h
      have he : 2 ∣ n - 1 := by omega
      have hb := even_product_lower_bound (m := n - 1) (by omega) he
      have h' := h (n - 1) (by omega) (by omega)
      rw [hp] at h'
      omega
    exact ⟨fun h => (hF h).elim, fun h => (hL h).elim⟩
