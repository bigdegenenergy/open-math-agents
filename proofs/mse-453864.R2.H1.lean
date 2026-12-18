import OMAReductions.R_mse_453864_R2

-- Credit: @bigdegenenergy

namespace LucasBounded453864

open OMA.S_mse_453864 (lucas)

private def lucasPair (n : ℕ) : ℤ × ℤ :=
  (List.range n).foldl (fun (s : ℤ × ℤ) _ => (s.2, s.2 + s.1)) (2, 1)

private theorem lucasPair_spec (n : ℕ) : lucasPair n = (lucas n, lucas (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold lucasPair at ih ⊢
    rw [List.range_succ, List.foldl_append, ih]
    rfl

private def sameSign (p : ℕ) (y : ℤ) : Prop :=
  y ≡ ((p : ℤ) - 1) / 2 [ZMOD 8] ∨ y ≡ -(((p : ℤ) - 1) / 2) [ZMOD 8]

private instance (p : ℕ) (y : ℤ) : Decidable (sameSign p y) := by
  unfold sameSign
  infer_instance

private theorem sameSign_abs (p : ℕ) (y : ℤ) : sameSign p |y| ↔ sameSign p y := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    unfold sameSign
    simp only [Int.ModEq]
    omega

-- For this range the absolute coordinates are at most 28 and 12.
-- Each pair of coordinates determines the candidate prime, so only 377
-- pairs need checking. The Lucas values are computed by a linear fold.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem table :
    ∀ (a : Fin 29) (b : Fin 13),
      let s := a.val ^ 2 + 5 * b.val ^ 2
      let p := s / 2
      p < 400 → s % 2 = 0 → p.Prime → (p % 20 = 3 ∨ p % 20 = 7) →
        let k := (p + 1) / 4
        if sameSign p (b.val : ℤ) then
          (lucasPair k).1 ≡ (-2 : ℤ) ^ k [ZMOD (p : ℤ)]
        else
          (lucasPair k).1 ≡ -((-2 : ℤ) ^ k) [ZMOD (p : ℤ)] := by
  decide

end LucasBounded453864

open LucasBounded453864 in
theorem OMA.solution : OMA.R_mse_453864_R2.H1 := by
  intro p hp hprime hres x y hxy
  have hp' : (p : ℤ) < 400 := by exact_mod_cast hp
  have heq : 2 * (p : ℤ) = |x| ^ 2 + 5 * |y| ^ 2 := by
    simpa only [sq_abs] using hxy
  have hx : |x| < 29 := by
    by_contra! h
    have hm := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ |x| + 29 by positivity)
    nlinarith [sq_nonneg |y|]
  have hy : |y| < 13 := by
    by_contra! h
    have hm := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ |y| + 13 by positivity)
    nlinarith [sq_nonneg |x|]
  have hxcast : (((|x|).toNat : ℕ) : ℤ) = |x| := Int.toNat_of_nonneg (abs_nonneg x)
  have hycast : (((|y|).toNat : ℕ) : ℤ) = |y| := Int.toNat_of_nonneg (abs_nonneg y)
  let a : Fin 29 := ⟨(|x|).toNat, by omega⟩
  let b : Fin 13 := ⟨(|y|).toNat, by omega⟩
  have hs : 2 * p = a.val ^ 2 + 5 * b.val ^ 2 := by
    have hcast : 2 * (p : ℤ) = (a.val : ℤ) ^ 2 + 5 * (b.val : ℤ) ^ 2 := by
      change 2 * (p : ℤ) = (((|x|).toNat : ℕ) : ℤ) ^ 2 + 5 * (((|y|).toNat : ℕ) : ℤ) ^ 2
      rw [hxcast, hycast]
      exact heq
    exact_mod_cast hcast
  have ht := table a b
  dsimp only at ht
  rw [← hs] at ht
  have hdiv : (2 * p) / 2 = p := by omega
  have heven : (2 * p) % 2 = 0 := by omega
  rw [hdiv] at ht
  specialize ht hp heven hprime hres
  dsimp only at ht ⊢
  rw [lucasPair_spec] at ht
  change (if sameSign p (((|y|).toNat : ℕ) : ℤ) then _ else _) at ht
  change (if sameSign p y then _ else _)
  rw [hycast] at ht
  simpa only [sameSign_abs] using ht
