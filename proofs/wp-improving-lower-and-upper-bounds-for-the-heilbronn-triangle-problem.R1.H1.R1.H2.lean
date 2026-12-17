import OMAReductions.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H1_R1

/-!
Fixed-size sampling for a sparse three-uniform hypergraph, by double counting.
Each triple lies in choose (N - 3) (k - 3) of the choose N k subsets of size k = 2 m.
If every such subset contained more than m triples of F, then
(m + 1) N (N - 1) (N - 2) ≤ |F| k (k - 1) (k - 2), which contradicts 8 m² |F| ≤ N³.
-/

theorem heilbronnChooseKey (n j : ℕ) :
    Nat.choose (n + 3) (j + 3) * ((j + 3) * (j + 2) * (j + 1)) =
      (n + 3) * (n + 2) * (n + 1) * Nat.choose n j := by
  have h1 : (n + 3) * Nat.choose (n + 2) (j + 2) = Nat.choose (n + 3) (j + 3) * (j + 3) :=
    Nat.add_one_mul_choose_eq (n + 2) (j + 2)
  have h2 : (n + 2) * Nat.choose (n + 1) (j + 1) = Nat.choose (n + 2) (j + 2) * (j + 2) :=
    Nat.add_one_mul_choose_eq (n + 1) (j + 1)
  have h3 : (n + 1) * Nat.choose n j = Nat.choose (n + 1) (j + 1) * (j + 1) :=
    Nat.add_one_mul_choose_eq n j
  calc Nat.choose (n + 3) (j + 3) * ((j + 3) * (j + 2) * (j + 1))
      = (Nat.choose (n + 3) (j + 3) * (j + 3)) * ((j + 2) * (j + 1)) := by ring
    _ = ((n + 3) * Nat.choose (n + 2) (j + 2)) * ((j + 2) * (j + 1)) := by rw [h1]
    _ = (n + 3) * (Nat.choose (n + 2) (j + 2) * (j + 2)) * (j + 1) := by ring
    _ = (n + 3) * ((n + 2) * Nat.choose (n + 1) (j + 1)) * (j + 1) := by rw [h2]
    _ = (n + 3) * (n + 2) * (Nat.choose (n + 1) (j + 1) * (j + 1)) := by ring
    _ = (n + 3) * (n + 2) * ((n + 1) * Nat.choose n j) := by rw [h3]
    _ = (n + 3) * (n + 2) * (n + 1) * Nat.choose n j := by ring

theorem heilbronnArith (m N : ℤ) (hm : 2 ≤ m) (hN : 2 * m ≤ N) :
    N ^ 3 * (2 * m * (2 * m - 1) * (2 * m - 2)) <
      8 * m ^ 2 * (m + 1) * (N * (N - 1) * (N - 2)) := by
  have key : 8 * m ^ 2 * (m + 1) * (N * (N - 1) * (N - 2)) -
      N ^ 3 * (2 * m * (2 * m - 1) * (2 * m - 2)) =
      4 * m * N * (4 * m * (2 * m - 1) * (m - 1) + (14 * m ^ 2 - 10 * m) * (N - 2 * m) +
        (5 * m - 1) * (N - 2 * m) ^ 2) := by ring
  have hmpos : (0 : ℤ) < m := by linarith
  have hNpos : (0 : ℤ) < N := by linarith
  have hd : (0 : ℤ) ≤ N - 2 * m := by linarith
  have t1 : (0 : ℤ) < 4 * m * (2 * m - 1) * (m - 1) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have t2 : (0 : ℤ) ≤ (14 * m ^ 2 - 10 * m) * (N - 2 * m) := by
    have e : (14 * m ^ 2 - 10 * m) = 2 * m * (7 * m - 5) := by ring
    rw [e]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hd
  have t3 : (0 : ℤ) ≤ (5 * m - 1) * (N - 2 * m) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hpos : (0 : ℤ) < 4 * m * N * (4 * m * (2 * m - 1) * (m - 1) +
      (14 * m ^ 2 - 10 * m) * (N - 2 * m) + (5 * m - 1) * (N - 2 * m) ^ 2) :=
    mul_pos (mul_pos (by linarith) hNpos) (by linarith)
  linarith

theorem OMA.solution :
    OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H1_R1.H2 := by
  intro m S F hm hS hF hcount
  by_contra hcon
  obtain ⟨j, hj⟩ : ∃ j, 2 * m = j + 3 := ⟨2 * m - 3, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, S.card = n + 3 := ⟨S.card - 3, by omega⟩
  have hjn : j ≤ n := by omega
  have hall : ∀ T ∈ S.powersetCard (2 * m),
      m + 1 ≤ (F.bipartiteAbove (fun (T e : Finset (ℤ × ℤ)) => e ⊆ T) T).card := by
    intro T hT
    have hT' := Finset.mem_powersetCard.mp hT
    by_contra hlt
    have hle0 : (F.bipartiteAbove (fun (T e : Finset (ℤ × ℤ)) => e ⊆ T) T).card ≤ m := by omega
    have hle : (F.filter fun e => e ⊆ T).card ≤ m := hle0
    exact hcon ⟨T, hT'.1, hT'.2, by first | exact hle | convert hle⟩
  have hcardP : (S.powersetCard (2 * m)).card = Nat.choose (n + 3) (j + 3) := by
    rw [Finset.card_powersetCard, hn, hj]
  have hL : (m + 1) * Nat.choose (n + 3) (j + 3) ≤
      ∑ T ∈ S.powersetCard (2 * m),
        (F.bipartiteAbove (fun (T e : Finset (ℤ × ℤ)) => e ⊆ T) T).card := by
    calc (m + 1) * Nat.choose (n + 3) (j + 3)
        = ∑ _T ∈ S.powersetCard (2 * m), (m + 1) := by
          rw [Finset.sum_const, hcardP, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum hall
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := S.powersetCard (2 * m)) (t := F) (fun (T e : Finset (ℤ × ℤ)) => e ⊆ T)
  have hfib : ∀ e ∈ F,
      ((S.powersetCard (2 * m)).bipartiteBelow
        (fun (T e : Finset (ℤ × ℤ)) => e ⊆ T) e).card = Nat.choose n j := by
    intro e he
    have he' := Finset.mem_powersetCard.mp (hF he)
    have h := Finset.card_filter_powersetCard_subset e S (2 * m) he'.1 (by omega)
    have e1 : S.card - e.card = n := by omega
    have e2 : 2 * m - e.card = j := by omega
    rw [e1, e2] at h
    first
      | exact h
      | (unfold Finset.bipartiteBelow; convert h)
  have hR : ∑ e ∈ F, ((S.powersetCard (2 * m)).bipartiteBelow
      (fun (T e : Finset (ℤ × ℤ)) => e ⊆ T) e).card = F.card * Nat.choose n j := by
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have h1 : (m + 1) * Nat.choose (n + 3) (j + 3) ≤ F.card * Nat.choose n j :=
    le_trans hL (le_of_eq (hdc.trans hR))
  have hApos : 0 < Nat.choose (n + 3) (j + 3) := Nat.choose_pos (by omega)
  have key := heilbronnChooseKey n j
  have hmid : (m + 1) * ((n + 3) * (n + 2) * (n + 1)) ≤
      F.card * ((j + 3) * (j + 2) * (j + 1)) := by
    apply Nat.le_of_mul_le_mul_left _ hApos
    calc Nat.choose (n + 3) (j + 3) * ((m + 1) * ((n + 3) * (n + 2) * (n + 1)))
        = ((m + 1) * Nat.choose (n + 3) (j + 3)) * ((n + 3) * (n + 2) * (n + 1)) := by ring
      _ ≤ (F.card * Nat.choose n j) * ((n + 3) * (n + 2) * (n + 1)) :=
          Nat.mul_le_mul_right _ h1
      _ = F.card * ((n + 3) * (n + 2) * (n + 1) * Nat.choose n j) := by ring
      _ = F.card * (Nat.choose (n + 3) (j + 3) * ((j + 3) * (j + 2) * (j + 1))) := by rw [key]
      _ = Nat.choose (n + 3) (j + 3) * (F.card * ((j + 3) * (j + 2) * (j + 1))) := by ring
  rw [hn] at hcount
  have hfin : 8 * m ^ 2 * (m + 1) * ((n + 3) * (n + 2) * (n + 1)) ≤
      (n + 3) ^ 3 * ((j + 3) * (j + 2) * (j + 1)) := by
    calc 8 * m ^ 2 * (m + 1) * ((n + 3) * (n + 2) * (n + 1))
        = 8 * m ^ 2 * ((m + 1) * ((n + 3) * (n + 2) * (n + 1))) := by ring
      _ ≤ 8 * m ^ 2 * (F.card * ((j + 3) * (j + 2) * (j + 1))) := Nat.mul_le_mul_left _ hmid
      _ = (8 * m ^ 2 * F.card) * ((j + 3) * (j + 2) * (j + 1)) := by ring
      _ ≤ (n + 3) ^ 3 * ((j + 3) * (j + 2) * (j + 1)) := Nat.mul_le_mul_right _ hcount
  have hmZ : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hNZ : 2 * (m : ℤ) ≤ (n : ℤ) + 3 := by
    have h : 2 * m ≤ n + 3 := by omega
    exact_mod_cast h
  have hZ := heilbronnArith (m : ℤ) ((n : ℤ) + 3) hmZ hNZ
  have hfinZ : 8 * (m : ℤ) ^ 2 * ((m : ℤ) + 1) *
      (((n : ℤ) + 3) * ((n : ℤ) + 2) * ((n : ℤ) + 1)) ≤
      ((n : ℤ) + 3) ^ 3 * (((j : ℤ) + 3) * ((j : ℤ) + 2) * ((j : ℤ) + 1)) := by
    exact_mod_cast hfin
  have hjZ : (j : ℤ) = 2 * (m : ℤ) - 3 := by omega
  rw [hjZ] at hfinZ
  linarith
