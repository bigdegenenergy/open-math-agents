import OMAReductions.R_mo_226124_R2

/-! Credit: @bigdegenenergy.

A move in the full strip can be answered by leaving row lengths `(n+1, n)`.
Every non-poison move from such a pair can be answered by leaving a smaller
pair of the same form. The case `n = 0` leaves only the poison.
-/

namespace OMA.ChompStrip

open OMA.S_mo_226124 (Cell chomp Wins)

private def rows (A B : ℕ → Prop) : Set Cell :=
  {p | p.1 = 0 ∧ (p.2.1 = 0 ∧ A p.2.2 ∨ p.2.1 = 1 ∧ B p.2.2)}

private def cap (A : ℕ → Prop) (k : ℕ) : ℕ → Prop :=
  fun t => A t ∧ t < k

private theorem cut_bottom (A B : ℕ → Prop) (k : ℕ) :
    chomp (rows A B) (0, 0, k) = rows (cap A k) (cap B k) := by
  ext ⟨i, j, t⟩
  simp [rows, chomp, cap]
  tauto

private theorem cut_top (A B : ℕ → Prop) (k : ℕ) :
    chomp (rows A B) (0, 1, k) = rows A (cap B k) := by
  ext ⟨i, j, t⟩
  fin_cases j <;> simp [rows, chomp, cap] <;> tauto

private theorem cap_eq (A : ℕ → Prop) (k : ℕ) (h : ∀ t < k, A t) :
    cap A k = (· < k) := by
  funext t
  exact propext ⟨And.right, fun ht => ⟨h t ht, ht⟩⟩

private theorem cap_prefix (a b : ℕ) (h : a ≤ b) :
    cap (· < a) b = (· < a) := by
  funext t
  change (t < a ∧ t < b) = (t < a)
  apply propext
  omega

private def stairs (n : ℕ) : Set Cell :=
  rows (· < n + 1) (· < n)

private def EveryMoveWins (S : Set Cell) : Prop :=
  ∀ d ∈ S, d ≠ (0, 0, 0) → Wins (chomp S d)

-- A bottom-row cut at n+1 can be answered by cutting the top row at n.
private theorem answer_bottom (A B : ℕ → Prop) (n : ℕ)
    (hA : ∀ t < n + 1, A t) (hB : ∀ t < n + 1, B t)
    (h : EveryMoveWins (stairs n)) : Wins (chomp (rows A B) (0, 0, n + 1)) := by
  rw [cut_bottom, cap_eq A _ hA, cap_eq B _ hB]
  refine Wins.move (0, 1, n) ?_ ?_ ?_
  · simp [rows]
  · simp
  · rw [cut_top, cap_eq _ n (fun t ht => by omega)]
    exact h

-- A top-row cut at n can be answered by cutting the bottom row at n+1.
private theorem answer_top (A B : ℕ → Prop) (n : ℕ)
    (hA : ∀ t ≤ n + 1, A t) (hB : ∀ t < n, B t)
    (h : EveryMoveWins (stairs n)) : Wins (chomp (rows A B) (0, 1, n)) := by
  rw [cut_top, cap_eq B _ hB]
  refine Wins.move (0, 0, n + 1) ?_ ?_ ?_
  · simp [rows, hA (n + 1) le_rfl]
  · simp
  · rw [cut_bottom, cap_eq A _ (fun t ht => hA t (Nat.le_of_lt ht)),
      cap_prefix n (n + 1) (by omega)]
    exact h

private theorem stairs_losing (n : ℕ) : EveryMoveWins (stairs n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro ⟨i, j, k⟩ hd hne
    change i = 0 ∧ (j = 0 ∧ k < n + 1 ∨ j = 1 ∧ k < n) at hd
    rcases hd with ⟨rfl, ⟨rfl, hk⟩ | ⟨rfl, hk⟩⟩
    · cases k with
      | zero => exact (hne rfl).elim
      | succ m =>
        exact answer_bottom (· < n + 1) (· < n) m
          (fun t ht => by omega) (fun t ht => by omega) (ih m (by omega))
    · exact answer_top (· < n + 1) (· < n) k
        (fun t ht => by omega) (fun t ht => by omega) (ih k hk)

private theorem full_strip : EveryMoveWins (rows (fun _ => True) (fun _ => True)) := by
  rintro ⟨i, j, k⟩ hd hne
  change i = 0 ∧ (j = 0 ∧ True ∨ j = 1 ∧ True) at hd
  rcases hd with ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
  · cases k with
    | zero => exact (hne rfl).elim
    | succ m =>
      exact answer_bottom _ _ m (fun _ _ => trivial) (fun _ _ => trivial) (stairs_losing m)
  · exact answer_top _ _ k (fun _ _ => trivial) (fun _ _ => trivial) (stairs_losing k)

private theorem strip_eq :
    {p : Cell | p.1 = 0 ∧ p.2.1 ≤ 1} = rows (fun _ => True) (fun _ => True) := by
  ext ⟨i, j, k⟩
  fin_cases j <;> simp [rows]

end OMA.ChompStrip

theorem OMA.solution : OMA.R_mo_226124_R2.H1 := by
  unfold OMA.R_mo_226124_R2.H1
  rw [OMA.ChompStrip.strip_eq]
  exact OMA.ChompStrip.full_strip
