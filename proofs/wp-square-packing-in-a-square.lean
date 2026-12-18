import OMAStatements.S_wp_square_packing_in_a_square

open OMA.S_wp_square_packing_in_a_square

namespace OMA.P_wp_square_packing_in_a_square

lemma close_of_same_floor {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ⌊x⌋₊ = ⌊y⌋₊) : |x - y| < 1 := by
  have hx₀ := Nat.floor_le hx
  have hx₁ := Nat.lt_floor_add_one x
  have hy₀ := Nat.floor_le hy
  have hy₁ := Nat.lt_floor_add_one y
  rw [h] at hx₀ hx₁
  rw [abs_lt]
  constructor <;> linarith

lemma separated_cast {m n : ℕ} (h : m ≠ n) : 1 ≤ |(m : ℝ) - n| := by
  rcases lt_or_gt_of_ne h with hmn | hnm
  · have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m by omega)
    rw [abs_of_nonneg (by linarith)]
    linarith

end OMA.P_wp_square_packing_in_a_square

open OMA.P_wp_square_packing_in_a_square

theorem OMA.solution : type_of% @OMA.S_wp_square_packing_in_a_square.main := by
  intro a
  constructor
  · rintro ⟨p, hp, hsep⟩
    by_contra! ha
    let f : Fin 12 → Fin 3 × Fin 3 := fun i =>
      (⟨⌊(p i).1⌋₊, (Nat.floor_lt (hp i).1).2 (by norm_num; linarith [(hp i).2.1])⟩,
       ⟨⌊(p i).2⌋₊, (Nat.floor_lt (hp i).2.2.1).2 (by norm_num; linarith [(hp i).2.2.2])⟩)
    have hf : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hx : ⌊(p i).1⌋₊ = ⌊(p j).1⌋₊ :=
        congrArg (fun t : Fin 3 × Fin 3 => t.1.val) hij
      have hy : ⌊(p i).2⌋₊ = ⌊(p j).2⌋₊ :=
        congrArg (fun t : Fin 3 × Fin 3 => t.2.val) hij
      rcases hsep i j hne with hs | hs
      · exact (not_le.mpr (close_of_same_floor (hp i).1 (hp j).1 hx)) hs
      · exact (not_le.mpr (close_of_same_floor (hp i).2.2.1 (hp j).2.2.1 hy)) hs
    have hc := Fintype.card_le_of_injective f hf
    norm_num [Fintype.card_prod] at hc
  · intro ha
    refine ⟨fun i => (↑(i.val % 4), ↑(i.val / 4)), ?_, ?_⟩
    · intro i
      have hi := i.isLt
      have hx : (↑(i.val % 4) : ℝ) + 1 ≤ 4 := by
        exact_mod_cast (show i.val % 4 + 1 ≤ 4 by omega)
      have hy : (↑(i.val / 4) : ℝ) + 1 ≤ 4 := by
        exact_mod_cast (show i.val / 4 + 1 ≤ 4 by omega)
      exact ⟨Nat.cast_nonneg _, hx.trans ha, Nat.cast_nonneg _, hy.trans ha⟩
    · intro i j hij
      change 1 ≤ |(↑(i.val % 4) : ℝ) - ↑(j.val % 4)| ∨
        1 ≤ |(↑(i.val / 4) : ℝ) - ↑(j.val / 4)|
      by_cases hx : i.val % 4 = j.val % 4
      · right
        apply separated_cast
        intro hy
        exact hij (Fin.ext (by omega))
      · exact Or.inl (separated_cast hx)
