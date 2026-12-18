import OMAReductions.R_mo_415812_R2

-- Credit: @bigdegenenergy

private lemma cube_den (q : ℚ) : (q ^ 3).den = q.den ^ 3 := by
  rcases q with ⟨n, d, hd, hr⟩
  change (Rat.mk' n d hd hr ^ 3).den = d ^ 3
  rw [Rat.mk'_pow]

private lemma int_of_cube_int {q : ℚ} {n : ℤ} (h : q ^ 3 = (n : ℚ)) :
    ∃ z : ℤ, (z : ℚ) = q := by
  have hd : q.den ^ 3 = 1 := by
    rw [← cube_den, h]
    rfl
  have hm : StrictMono (fun a : ℕ => a ^ 3) := Nat.pow_left_strictMono (by decide)
  have h1 : q.den = 1 := hm.injective (by simpa using hd)
  refine ⟨q.num, ?_⟩
  simpa [h1] using Rat.num_div_den q

private lemma no_cube_between (a z : ℤ) (hl : a ^ 3 < z ^ 3)
    (hr : z ^ 3 < (a + 1) ^ 3) : False := by
  have hm : StrictMono (fun b : ℤ => b ^ 3) := (show Odd (3 : ℕ) by decide).strictMono_pow
  have h₁ : a < z := hm.lt_iff_lt.mp hl
  have h₂ : z < a + 1 := hm.lt_iff_lt.mp hr
  omega

private lemma cube_le_fourth (s : ℤ) (hs : 1 ≤ s) : s ^ 3 ≤ s ^ 4 := by
  have h₀ : 0 ≤ s := by omega
  have h := mul_nonneg (pow_nonneg h₀ 3) (sub_nonneg.mpr hs)
  nlinarith only [h]

private lemma cube_eq_one {y : ℚ} (h : y ^ 3 = 1) : y = 1 := by
  have hm : StrictMono (fun b : ℚ => b ^ 3) := (show Odd (3 : ℕ) by decide).strictMono_pow
  exact hm.injective (by simpa using h)

theorem OMA.solution : OMA.R_mo_415812_R2.H1 := by
  intro t y h
  rcases int_of_cube_int (n := (t ^ 3) ^ 4 + t ^ 3 + 1) (by exact_mod_cast h) with ⟨z, hz⟩
  have he : z ^ 3 = (t ^ 3) ^ 4 + t ^ 3 + 1 := by
    rw [← hz] at h
    exact_mod_cast h
  have hm : StrictMono (fun a : ℤ => a ^ 3) := (show Odd (3 : ℕ) by decide).strictMono_pow
  by_cases ht : t = -1
  · subst t
    norm_num at h ⊢
    exact cube_eq_one h
  by_cases ht' : t = 0
  · subst t
    norm_num at h ⊢
    exact cube_eq_one h
  exfalso
  by_cases hp : 1 ≤ t
  · let a : ℤ := t ^ 4
    have ht3 : 1 ≤ t ^ 3 := hm.monotone (show (1 : ℤ) ≤ t from hp)
    have hba : t ^ 3 ≤ a := cube_le_fourth t hp
    have ha : 1 ≤ a := by omega
    have e : z ^ 3 = a ^ 3 + t ^ 3 + 1 := by
      rw [he]
      dsimp [a]
      ring
    apply no_cube_between a z
    · linarith only [e, ht3]
    · nlinarith only [e, hba, ha, sq_nonneg a]
  · let s : ℤ := -t
    have hs : 2 ≤ s := by dsimp [s]; omega
    let a : ℤ := s ^ 4
    have hs3 : 8 ≤ s ^ 3 := hm.monotone (show (2 : ℤ) ≤ s from hs)
    have hba : s ^ 3 ≤ a := cube_le_fourth s (by omega)
    have ha : 2 ≤ a := by omega
    have e : z ^ 3 = a ^ 3 - s ^ 3 + 1 := by
      rw [he]
      dsimp [a, s]
      ring
    have hsq : 0 ≤ a * (a - 2) := mul_nonneg (by omega) (by omega)
    apply no_cube_between (a - 1) z
    · nlinarith only [e, hba, ha, hsq]
    · rw [sub_add_cancel]
      linarith only [e, hs3]
