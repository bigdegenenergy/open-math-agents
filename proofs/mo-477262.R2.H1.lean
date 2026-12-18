import OMAReductions.R_mo_477262_R2

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_477262 (Practical)

private def Represented (q : ℚ) : Prop :=
  ∃ l : List ℕ, (∀ n ∈ l, 0 < n ∧ Practical (2 * n)) ∧
    (l.map fun n : ℕ => ((n : ℚ) + 1) / n).prod = q

private theorem represented_one : Represented 1 :=
  ⟨[], by simp, rfl⟩

private theorem represented_mul {x y : ℚ} (hx : Represented x) (hy : Represented y) :
    Represented (x * y) := by
  obtain ⟨l, hl, hxl⟩ := hx
  obtain ⟨k, hk, hyk⟩ := hy
  refine ⟨l ++ k, ?_, ?_⟩
  · intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · exact hl n hn
    · exact hk n hn
  · rw [List.map_append, List.prod_append, hxl, hyk]

private theorem represented_pow {x : ℚ} (hx : Represented x) (i : ℕ) :
    Represented (x ^ i) := by
  induction i with
  | zero => simpa only [pow_zero] using represented_one
  | succ i ih => simpa only [pow_succ] using represented_mul ih hx

private theorem practical_fin (n : ℕ) (hn : 0 < n)
    (h : ∀ m : Fin (n + 1), 1 ≤ (m : ℕ) →
      ∃ s ∈ n.divisors.powerset, ∑ d ∈ s, d = (m : ℕ)) : Practical n := by
  refine ⟨hn, ?_⟩
  intro m hm hmn
  obtain ⟨s, hs, hsum⟩ := h ⟨m, Nat.lt_succ_of_le hmn⟩ hm
  exact ⟨s, Finset.mem_powerset.mp hs, hsum⟩

private theorem two_practical : Practical 2 :=
  practical_fin 2 (by decide) (by decide)

private theorem six_practical : Practical 6 :=
  practical_fin 6 (by decide) (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem eighteen_practical : Practical 18 :=
  practical_fin 18 (by decide) (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem thirty_practical : Practical 30 :=
  practical_fin 30 (by decide) (by decide)

private theorem represented_two : Represented 2 := by
  refine ⟨[1], ?_, by norm_num⟩
  intro n hn
  simp only [List.mem_singleton] at hn
  subst n
  exact ⟨by decide, two_practical⟩

private theorem represented_four_thirds : Represented (4 / 3) := by
  refine ⟨[3], ?_, by norm_num⟩
  intro n hn
  simp only [List.mem_singleton] at hn
  subst n
  exact ⟨by decide, six_practical⟩

private theorem represented_block : Represented (32 / 27) := by
  refine ⟨[9, 15], ?_, by norm_num⟩
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl
  · exact ⟨by decide, eighteen_practical⟩
  · exact ⟨by decide, thirty_practical⟩

theorem OMA.solution : OMA.R_mo_477262_R2.H1 := by
  intro a b hab _
  let k := b / 3
  let t := b % 3
  have hb : b = 3 * k + t := by dsimp [k, t]; omega
  have ht : t < 3 := Nat.mod_lt b (by decide)
  have ha : 5 * k + 2 * t ≤ a := by omega
  let c := a - (5 * k + 2 * t)
  have hac : a = c + 5 * k + 2 * t := by dsimp [c]; omega
  have hp := represented_mul (represented_mul (represented_pow represented_two c)
    (represented_pow represented_block k)) (represented_pow represented_four_thirds t)
  have heq : (2 : ℚ)^c * ((32 : ℚ) / 27)^k * ((4 : ℚ) / 3)^t =
      (2 : ℚ)^a / (3 : ℚ)^b := by
    have h32 : (32 : ℚ) / 27 = (2 : ℚ)^5 / (3 : ℚ)^3 := by norm_num
    have h4 : (4 : ℚ) / 3 = (2 : ℚ)^2 / 3 := by norm_num
    conv_rhs => rw [hac, hb]
    rw [h32, h4, div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_add, pow_add,
      pow_add]
    field_simp <;> ring
  rw [heq] at hp
  exact hp
