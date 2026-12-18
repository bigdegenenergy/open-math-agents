import OMAReductions.R_mse_5153990_R2

/- Credit: @bigdegenenergy. -/

private theorem area_dvd_three {N : ℕ} (h : OMA.S_mse_5153990.IsPythagorean N) :
    3 ∣ N := by
  rcases h with ⟨_, a, b, c, _, _, _, hs, hp⟩
  have hmod : (a : ZMod 3) ^ 2 + (b : ZMod 3) ^ 2 = (c : ZMod 3) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_pow] using congrArg (fun t : ℕ => (t : ZMod 3)) hs
  have hcheck : ∀ x y z : ZMod 3, x ^ 2 + y ^ 2 = z ^ 2 → x * y = 0 := by
    decide
  have hz := hcheck (a : ZMod 3) (b : ZMod 3) (c : ZMod 3) hmod
  have hm : (a : ZMod 3) * (b : ZMod 3) = 2 * (N : ZMod 3) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun t : ℕ => (t : ZMod 3)) hp
  have htwo : (2 : ZMod 3) ≠ 0 := by decide
  exact (ZMod.natCast_eq_zero_iff N 3).mp
    ((mul_eq_zero.mp (hm.symm.trans hz)).resolve_left htwo)

private theorem index_dvd_four {n : ℕ} (h : 3 ∣ Nat.fib n) : 4 ∣ n := by
  have hf : Nat.fib 4 = 3 := by decide
  have hg : 3 ∣ Nat.fib (Nat.gcd 4 n) := by
    rw [← Nat.isStrongDvdSequence_fib 4 n, hf]
    exact Nat.dvd_gcd (dvd_refl 3) h
  have hl := Nat.gcd_dvd_left 4 n
  have hr := Nat.gcd_dvd_right 4 n
  have hle : Nat.gcd 4 n ≤ 4 := Nat.le_of_dvd (by decide) hl
  have hcheck : ∀ d : Fin 5, (d : ℕ) ∣ 4 → 3 ∣ Nat.fib (d : ℕ) → (d : ℕ) = 4 := by
    decide
  have he : Nat.gcd 4 n = 4 := hcheck ⟨Nat.gcd 4 n, by omega⟩ hl hg
  simpa only [he] using hr

theorem OMA.solution : OMA.R_mse_5153990_R2.H1 := by
  intro n hn h
  exact hn (index_dvd_four (area_dvd_three h))
