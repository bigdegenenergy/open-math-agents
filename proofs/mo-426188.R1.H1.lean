import OMAReductions.R_mo_426188_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_426188 (goldbachPrimes)

 theorem OMA.solution : OMA.R_mo_426188_R1.H1 := by
  intro n
  let s := (goldbachPrimes n).filter (fun p => p % 4 = 3 ∧ (n - p) % 4 = 3)
  let f (p : ℕ) : ℤ :=
    if h : (n - p).Prime then
      letI : Fact (n - p).Prime := ⟨h⟩
      legendreSym (n - p) (p : ℤ)
    else 0
  change (∑ p ∈ s, f p) = 0
  have hs (p : ℕ) : p ∈ s ↔
      p < n + 1 ∧ (p.Prime ∧ (n - p).Prime) ∧
        (p % 4 = 3 ∧ (n - p) % 4 = 3) := by
    simp only [s, goldbachPrimes, Finset.mem_filter, Finset.mem_range, and_assoc]
  have hinv (p : ℕ) (hp : p ∈ s) : n - (n - p) = p := by
    have h := ((hs p).mp hp).1
    omega
  have hmem (p : ℕ) (hp : p ∈ s) : n - p ∈ s := by
    obtain ⟨_, ⟨hp', hq'⟩, hp4, hq4⟩ := (hs p).mp hp
    exact (hs (n - p)).mpr ⟨by omega, ⟨hq', by rwa [hinv p hp]⟩,
      hq4, by rwa [hinv p hp]⟩
  have hneg (p : ℕ) (hp : p ∈ s) : f p = -f (n - p) := by
    obtain ⟨_, ⟨hp', hq'⟩, hp4, hq4⟩ := (hs p).mp hp
    letI : Fact p.Prime := ⟨hp'⟩
    letI : Fact (n - p).Prime := ⟨hq'⟩
    simpa only [f, hinv p hp, dif_pos hp', dif_pos hq'] using
      (legendreSym.quadratic_reciprocity_three_mod_four hp4 hq4)
  have heq : (∑ p ∈ s, f p) = ∑ p ∈ s, -f p :=
    Finset.sum_nbij' (fun p : ℕ => n - p) (fun p : ℕ => n - p)
      hmem hmem hinv hinv hneg
  rw [Finset.sum_neg_distrib] at heq
  omega
