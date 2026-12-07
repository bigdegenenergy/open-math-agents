import OMAStatements.S_mo_218280

open OMA.S_mo_218280

namespace OMA.P_mo_218280

lemma exists_bound (ρ : LevelDistance) : ∃ A : ℕ → ℕ, ∀ x z : DyckWord,
    x.semilength = z.semilength → ρ.dist x z ≤ A x.semilength := by
  have key : ∀ n : ℕ, ∃ B : ℕ, ∀ x z : DyckWord, x.semilength = n → z.semilength = n →
      ρ.dist x z ≤ B := by
    intro n
    refine ⟨∑ a : {p : DyckWord // p.semilength = n},
      ∑ b : {p : DyckWord // p.semilength = n}, ρ.dist a.1 b.1, fun x z hx hz => ?_⟩
    have h1 : ρ.dist x z ≤ ∑ b : {p : DyckWord // p.semilength = n}, ρ.dist x b.1 :=
      Finset.single_le_sum (f := fun b : {p : DyckWord // p.semilength = n} => ρ.dist x b.1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨z, hz⟩ : {p : DyckWord // p.semilength = n}))
    have h2 : (∑ b : {p : DyckWord // p.semilength = n}, ρ.dist x b.1) ≤
        ∑ a : {p : DyckWord // p.semilength = n},
          ∑ b : {p : DyckWord // p.semilength = n}, ρ.dist a.1 b.1 :=
      Finset.single_le_sum (f := fun a : {p : DyckWord // p.semilength = n} =>
          ∑ b : {p : DyckWord // p.semilength = n}, ρ.dist a.1 b.1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨x, hx⟩ : {p : DyckWord // p.semilength = n}))
    exact le_trans h1 h2
  choose A hA using key
  exact ⟨A, fun x z h => hA _ x z rfl h.symm⟩

lemma exists_pen : ∃ p : DyckWord → ℝ, (∀ x, 0 < p x) ∧ (∀ x, p x ≤ 1) ∧
    (∀ y z, depth z < depth y → p y < p z) := by
  refine ⟨fun x => 1 / (1 + (depth x : ℝ)), fun x => ?_, fun x => ?_, fun y z h => ?_⟩
  · have : (0 : ℝ) ≤ (depth x : ℝ) := Nat.cast_nonneg _
    show 0 < 1 / (1 + (depth x : ℝ))
    positivity
  · have h0 : (0 : ℝ) ≤ (depth x : ℝ) := Nat.cast_nonneg _
    show 1 / (1 + (depth x : ℝ)) ≤ 1
    rw [div_le_one (by linarith)]
    linarith
  · have h0 : (0 : ℝ) ≤ (depth z : ℝ) := Nat.cast_nonneg _
    have h1 : (depth z : ℝ) < (depth y : ℝ) := Nat.cast_lt.mpr h
    show 1 / (1 + (depth y : ℝ)) < 1 / (1 + (depth z : ℝ))
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

lemma sl_single : singlePair.semilength = 1 := by
  first
    | decide
    | rfl
    | simp [singlePair, nestedTriple, flatTriple, DyckWord.semilength, DyckWord.nest]

lemma sl_nested : nestedTriple.semilength = 3 := by
  first
    | decide
    | rfl
    | simp [singlePair, nestedTriple, flatTriple, DyckWord.semilength, DyckWord.nest]

lemma sl_flat : flatTriple.semilength = 3 := by
  first
    | decide
    | rfl
    | simp [singlePair, nestedTriple, flatTriple, DyckWord.semilength, DyckWord.nest]

lemma depth_lt : depth flatTriple < depth nestedTriple := by
  first
    | decide
    | simp [depth, singlePair, nestedTriple, flatTriple, DyckWord.nest]

end OMA.P_mo_218280

theorem OMA.solution : type_of% @OMA.S_mo_218280.main := by
  intro ρ
  obtain ⟨A, hA⟩ := OMA.P_mo_218280.exists_bound ρ
  obtain ⟨p, hp0, hp1, hpm⟩ := OMA.P_mo_218280.exists_pen
  obtain ⟨d, hsame, hdiff⟩ : ∃ d : DyckWord → DyckWord → ℝ,
      (∀ x y, x.semilength = y.semilength → d x y = ρ.dist x y) ∧
      (∀ x y, x.semilength ≠ y.semilength →
        d x y = (A x.semilength : ℝ) + (A y.semilength : ℝ) + p x + p y) :=
    ⟨fun x y => if x.semilength = y.semilength then (ρ.dist x y : ℝ)
      else (A x.semilength : ℝ) + (A y.semilength : ℝ) + p x + p y,
      fun x y h => if_pos h, fun x y h => if_neg h⟩
  have hAn : ∀ n : ℕ, (0 : ℝ) ≤ (A n : ℝ) := fun n => Nat.cast_nonneg _
  have hlip : ∀ x y : DyckWord, x.semilength = y.semilength →
      p x ≤ (ρ.dist x y : ℝ) + p y := by
    intro x y hxy
    by_cases e : x = y
    · subst e
      have : (0 : ℝ) ≤ (ρ.dist x x : ℝ) := Nat.cast_nonneg _
      linarith
    · have h1 : 1 ≤ ρ.dist x y :=
        Nat.one_le_iff_ne_zero.mpr (fun h0 => e (ρ.eq_of_zero x y hxy h0))
      have h2 : (1 : ℝ) ≤ (ρ.dist x y : ℝ) := by exact_mod_cast h1
      linarith [hp1 x, hp0 y]
  have h6 : ∀ x y z : DyckWord, x.semilength ≠ y.semilength → y.semilength = z.semilength →
      depth z < depth y → d x y < d x z := by
    intro x y z hxy hyz hlt
    have hxz : x.semilength ≠ z.semilength := fun h => hxy (h.trans hyz.symm)
    rw [hdiff x y hxy, hdiff x z hxz, hyz]
    linarith [hpm y z hlt]
  refine ⟨d, ?_, ?_, ?_, ?_, hsame, h6, ?_⟩
  · intro x y
    by_cases h : x.semilength = y.semilength
    · rw [hsame x y h]
      exact Nat.cast_nonneg _
    · rw [hdiff x y h]
      linarith [hAn x.semilength, hAn y.semilength, hp0 x, hp0 y]
  · intro x y
    constructor
    · intro h0
      by_cases h : x.semilength = y.semilength
      · rw [hsame x y h] at h0
        exact ρ.eq_of_zero x y h (by exact_mod_cast h0)
      · rw [hdiff x y h] at h0
        exfalso
        linarith [hAn x.semilength, hAn y.semilength, hp0 x, hp0 y]
    · intro e
      subst e
      rw [hsame x x rfl, ρ.self x]
      exact Nat.cast_zero
  · intro x y
    by_cases h : x.semilength = y.semilength
    · rw [hsame x y h, hsame y x h.symm, ρ.symm x y h]
    · rw [hdiff x y h, hdiff y x (Ne.symm h)]
      ring
  · intro x y z
    by_cases hxy : x.semilength = y.semilength
    · by_cases hyz : y.semilength = z.semilength
      · rw [hsame x z (hxy.trans hyz), hsame x y hxy, hsame y z hyz]
        exact_mod_cast ρ.triangle x y z hxy hyz
      · have hxz : x.semilength ≠ z.semilength := fun h => hyz (hxy.symm.trans h)
        rw [hdiff x z hxz, hsame x y hxy, hdiff y z hyz, hxy]
        linarith [hlip x y hxy]
    · by_cases hyz : y.semilength = z.semilength
      · have hxz : x.semilength ≠ z.semilength := fun h => hxy (h.trans hyz.symm)
        have hs : (ρ.dist y z : ℝ) = (ρ.dist z y : ℝ) := by rw [ρ.symm y z hyz]
        rw [hdiff x z hxz, hdiff x y hxy, hsame y z hyz, hyz]
        linarith [hlip z y hyz.symm]
      · by_cases hxz : x.semilength = z.semilength
        · have hb : (ρ.dist x z : ℝ) ≤ (A x.semilength : ℝ) := by
            exact_mod_cast hA x z hxz
          rw [hsame x z hxz, hdiff x y hxy, hdiff y z hyz]
          linarith [hAn y.semilength, hAn z.semilength, hp0 x, hp0 y, hp0 z]
        · rw [hdiff x z hxz, hdiff x y hxy, hdiff y z hyz]
          linarith [hAn y.semilength, hp0 y]
  · refine h6 _ _ _ ?_ ?_ OMA.P_mo_218280.depth_lt
    · rw [OMA.P_mo_218280.sl_single, OMA.P_mo_218280.sl_nested]
      decide
    · rw [OMA.P_mo_218280.sl_nested, OMA.P_mo_218280.sl_flat]
