import OMAReductions.R_mo_428490_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_428490 (V N S idx test)

private theorem vCongr {n x y : ℤ} (h : x ≡ y [ZMOD n]) :
    ∀ k, V k x ≡ V k y [ZMOD n]
  | 0 => Int.ModEq.refl _
  | 1 => h
  | k + 2 => (h.mul (vCongr h (k + 1))).sub (vCongr h k)

private def residue (a s n : ℤ) : ℕ → ℤ
  | 0 => s
  | i + 1 => V a.natAbs (residue a s n i) % n

private theorem residue_congr (a s n : ℤ) (i : ℕ) :
    residue a s n i ≡ S a s i [ZMOD n] := by
  induction i with
  | zero => exact Int.ModEq.refl _
  | succ i ih =>
    rw [residue, S]
    exact (show _ ≡ _ [ZMOD n] from Int.emod_emod _ _).trans (vCongr ih _)

private theorem reject {a s c m : ℤ} {p : ℕ}
    (h : ¬ residue a s (N a p) (p - 1) ≡ V (idx a m) c [ZMOD N a p]) :
    ¬ test a s c m p :=
  fun ht => h ((residue_congr a s (N a p) (p - 1)).trans ht)

-- Only the parity of the exponent in `idx` is needed, even when `m = N a p`.
private theorem negOne_pow_mod_two (k : ℕ) : (-1 : ℤ) ^ k = (-1) ^ (k % 2) := by
  calc
    (-1 : ℤ) ^ k = (-1) ^ (k % 2 + 2 * (k / 2)) :=
      congrArg (fun j : ℕ => (-1 : ℤ) ^ j) (Nat.mod_add_div k 2).symm
    _ = _ := by rw [pow_add, pow_mul]; norm_num

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_mo_428490_R1.H1 := by
  intro p hp hlo hhi
  interval_cases p <;> try (norm_num at hp)
  all_goals repeat' apply And.intro
  all_goals intro ht
  all_goals first
    | (exfalso
       refine reject ?_ ht
       unfold idx
       rw [negOne_pow_mod_two]
       decide)
    | norm_num [N]
