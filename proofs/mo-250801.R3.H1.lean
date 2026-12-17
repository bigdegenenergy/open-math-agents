import OMAReductions.R_mo_250801_R3

/- Credit: @bigdegenenergy. -/

private theorem parity_sq (u : ℤ) : u ^ 2 % 2 = u % 2 := by
  have hu : u = 2 * (u / 2) + u % 2 := by omega
  rcases (show u % 2 = 0 ∨ u % 2 = 1 by omega) with h | h
  · have hh : u ^ 2 = 2 * (2 * (u / 2) ^ 2) := by
      rw [h] at hu
      conv_lhs => rw [hu]
      ring
    omega
  · have hh : u ^ 2 = 2 * (2 * (u / 2) ^ 2 + 2 * (u / 2)) + 1 := by
      rw [h] at hu
      conv_lhs => rw [hu]
      ring
    omega

private def Q (x y z w : ℤ) := x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 8 * w ^ 2

-- Replace an even square by 4z² and use the sum and difference of the paired roots.
private theorem pair_rep (m e p q : ℤ) (he : e % 2 = 0)
    (hpq₂ : p % 2 = q % 2) (hpq₄ : p % 4 = q % 4) :
    ∃ x y z w : ℤ, Q x y z w = m ^ 2 + e ^ 2 + p ^ 2 + q ^ 2 := by
  let y := (p + q) / 2
  let z := e / 2
  let w := (p - q) / 4
  have hp : p = y + 2 * w := by dsimp [y, w]; omega
  have hq : q = y - 2 * w := by dsimp [y, w]; omega
  have hz : e = 2 * z := by dsimp [z]; omega
  refine ⟨m, y, z, w, ?_⟩
  rw [hp, hq, hz]
  unfold Q
  ring

private theorem same_parity_residues (b c d : ℤ)
    (hbc : b % 2 = c % 2) (hbd : b % 2 = d % 2) :
    b % 4 = c % 4 ∨ b % 4 = d % 4 ∨ c % 4 = d % 4 := by
  have hr (u : ℤ) : u % 4 = u % 2 ∨ u % 4 = u % 2 + 2 := by
    have h : (u % 4) % 2 = u % 2 := Int.emod_emod_of_dvd _ (by decide : (2 : ℤ) ∣ 4)
    omega
  have hb := hr b
  have hc := hr c
  have hd := hr d
  omega

private theorem majority_rep (a b c d : ℤ)
    (hab : a % 2 ≠ b % 2) (hbc : b % 2 = c % 2) (hbd : b % 2 = d % 2) :
    ∃ x y z w : ℤ, Q x y z w = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  have rem (p q r : ℤ) (h₂ : p % 2 = q % 2) (h₄ : p % 4 = q % 4)
      (hr : r % 2 = b % 2) :
      ∃ x y z w : ℤ, Q x y z w = a ^ 2 + r ^ 2 + p ^ 2 + q ^ 2 := by
    by_cases ha : a % 2 = 0
    · obtain ⟨x, y, z, w, hw⟩ := pair_rep r a p q ha h₂ h₄
      exact ⟨x, y, z, w, by linear_combination hw⟩
    · exact pair_rep a r p q (by omega) h₂ h₄
  rcases same_parity_residues b c d hbc hbd with h | h | h
  · obtain ⟨x, y, z, w, hw⟩ := rem b c d hbc h hbd.symm
    exact ⟨x, y, z, w, by linear_combination hw⟩
  · obtain ⟨x, y, z, w, hw⟩ := rem b d c hbd h hbc.symm
    exact ⟨x, y, z, w, by linear_combination hw⟩
  · exact rem c d b (hbc.symm.trans hbd) h rfl

private theorem odd_rep (a b c d : ℤ)
    (h : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 2 = 1) :
    ∃ x y z w : ℤ, Q x y z w = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [Int.add_emod, Int.add_emod (a ^ 2 + b ^ 2) (c ^ 2), Int.add_emod (a ^ 2) (b ^ 2),
    parity_sq, parity_sq, parity_sq, parity_sq] at h
  have hcases :
      (a % 2 ≠ b % 2 ∧ b % 2 = c % 2 ∧ b % 2 = d % 2) ∨
      (b % 2 ≠ a % 2 ∧ a % 2 = c % 2 ∧ a % 2 = d % 2) ∨
      (c % 2 ≠ a % 2 ∧ a % 2 = b % 2 ∧ a % 2 = d % 2) ∨
      (d % 2 ≠ a % 2 ∧ a % 2 = b % 2 ∧ a % 2 = c % 2) := by
    have parity (u : ℤ) : u % 2 = 0 ∨ u % 2 = 1 := by omega
    rcases parity a with ha | ha <;> rcases parity b with hb | hb <;>
      rcases parity c with hc | hc <;> rcases parity d with hd | hd <;>
      norm_num [ha, hb, hc, hd] at h <;> norm_num [ha, hb, hc, hd]
  rcases hcases with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact majority_rep a b c d h₁ h₂ h₃
  · obtain ⟨x, y, z, w, hw⟩ := majority_rep b a c d h₁ h₂ h₃
    exact ⟨x, y, z, w, by linear_combination hw⟩
  · obtain ⟨x, y, z, w, hw⟩ := majority_rep c a b d h₁ h₂ h₃
    exact ⟨x, y, z, w, by linear_combination hw⟩
  · obtain ⟨x, y, z, w, hw⟩ := majority_rep d a b c h₁ h₂ h₃
    exact ⟨x, y, z, w, by linear_combination hw⟩

private theorem universal (n : ℕ) : ∃ x y z w : ℤ, Q x y z w = (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h₀ : n = 0
    · subst n
      exact ⟨0, 0, 0, 0, by norm_num [Q]⟩
    by_cases h₂ : n % 2 = 0
    · obtain ⟨x, y, z, w, hw⟩ := ih (n / 2) (by omega)
      have hn : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := by omega
      refine ⟨2 * y, x, 2 * w, z, ?_⟩
      calc
        Q (2 * y) x (2 * w) z = 2 * Q x y z w := by unfold Q; ring
        _ = (n : ℤ) := by rw [hw, ← hn]
    · obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares n
      have hs : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = (n : ℤ) := by
        exact_mod_cast habcd
      obtain ⟨x, y, z, w, hw⟩ := odd_rep a b c d (by rw [hs]; omega)
      exact ⟨x, y, z, w, hw.trans hs⟩

private theorem rep_nonneg (n : ℤ) (hn : 0 ≤ n) : ∃ x y z w : ℤ, Q x y z w = n := by
  simpa only [Int.toNat_of_nonneg hn] using universal n.toNat

theorem OMA.solution : OMA.R_mo_250801_R3.H1 := by
  intro a b c ha hb hc h
  rcases h with ⟨h₁, h₂⟩
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with h₂ | h₂ | h₂
  all_goals first | (norm_num at h₂; done) | subst_vars
  · obtain ⟨x, y, z, w, hr⟩ := rep_nonneg c hc.le
    refine ⟨![x, z, y, w, 1, 0], ?_⟩
    simp
    unfold Q at hr
    linear_combination hr
  · obtain ⟨x, y, z, w, hr⟩ := rep_nonneg b hb.le
    refine ⟨![x, z, 1, 0, y, w], ?_⟩
    simp
    unfold Q at hr
    linear_combination hr
  · obtain ⟨x, y, z, w, hr⟩ := rep_nonneg c hc.le
    refine ⟨![y, w, x, z, 1, 0], ?_⟩
    simp
    unfold Q at hr
    linear_combination hr
  · obtain ⟨x, y, z, w, hr⟩ := rep_nonneg a ha.le
    refine ⟨![1, 0, x, z, y, w], ?_⟩
    simp
    unfold Q at hr
    linear_combination hr
  · obtain ⟨x, y, z, w, hr⟩ := rep_nonneg b hb.le
    refine ⟨![y, w, 1, 0, x, z], ?_⟩
    simp
    unfold Q at hr
    linear_combination hr
  · obtain ⟨x, y, z, w, hr⟩ := rep_nonneg a ha.le
    refine ⟨![1, 0, y, w, x, z], ?_⟩
    simp
    unfold Q at hr
    linear_combination hr
