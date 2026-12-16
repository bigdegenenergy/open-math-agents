import OMAStatements.S_mo_450771
import Mathlib

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_450771_R2

private lemma twice_eq (n k : ℕ) (h : n.factorial + 1 = k * (k + 1) / 2) :
    k * (k + 1) = 2 * (n.factorial + 1) := by
  have he : (k * (k + 1)) % 2 = 0 := by
    rw [Nat.mul_mod]
    by_cases hk : k % 2 = 0
    · simp [hk]
    · have hk' : (k + 1) % 2 = 0 := by omega
      simp [hk']
  omega

private lemma no_between (j m k : ℕ) (hlo : j * (j + 1) < m)
    (hhi : m < (j + 1) * (j + 2)) : k * (k + 1) ≠ m := by
  intro h
  by_cases hk : k ≤ j
  · have hh : k * (k + 1) ≤ j * (j + 1) :=
      Nat.mul_le_mul hk (by omega)
    omega
  · have hh : (j + 1) * (j + 2) ≤ k * (k + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

private lemma small_cases (n k : ℕ) (hn : n < 9)
    (h : k * (k + 1) = 2 * (n.factorial + 1)) : n.factorial + 1 = 3 := by
  interval_cases n
  · exact (no_between 1 4 k (by decide) (by decide) h).elim
  · exact (no_between 1 4 k (by decide) (by decide) h).elim
  · decide
  · exact (no_between 3 14 k (by decide) (by decide) h).elim
  · exact (no_between 6 50 k (by decide) (by decide) h).elim
  · exact (no_between 15 242 k (by decide) (by decide) h).elim
  · exact (no_between 37 1442 k (by decide) (by decide) h).elim
  · exact (no_between 99 10082 k (by decide) (by decide) h).elim
  · exact (no_between 283 80642 k (by decide) (by decide) h).elim

private lemma residue_cases (r : ℕ) (hr : r < 27)
    (h : (r * (r + 1)) % 27 = 2) : r % 9 = 1 ∨ r % 9 = 7 := by
  interval_cases r <;> norm_num at h <;> decide

/-- The modularly excluded residue classes. -/
def H1 : Prop :=
  ∀ n k : ℕ, n.factorial + 1 = k * (k + 1) / 2 →
    k % 9 ≠ 1 → k % 9 ≠ 7 → n.factorial + 1 = 3

/-- The complementary residue classes, left open. -/
def H2 : Prop :=
  ∀ n k : ℕ, n.factorial + 1 = k * (k + 1) / 2 →
    (k % 9 = 1 ∨ k % 9 = 7) → n.factorial + 1 = 3

theorem modular_case : H1 := by
  intro n k h h1 h7
  have ht := twice_eq n k h
  by_cases hn : n < 9
  · exact small_cases n k hn ht
  · have hd : 27 ∣ n.factorial :=
      dvd_trans (by decide : 27 ∣ (9 : ℕ).factorial) (Nat.factorial_dvd_factorial (by omega))
    have hm : n.factorial % 27 = 0 := Nat.mod_eq_zero_of_dvd hd
    have hp : (k * (k + 1)) % 27 = 2 := by
      rw [ht, Nat.mul_mod, Nat.add_mod n.factorial 1 27, hm]
    have hr : ((k % 27) * (k % 27 + 1)) % 27 = 2 := by
      calc
        _ = (k % 27 * ((k % 27 + 1) % 27)) % 27 := by
          rw [Nat.mul_mod, Nat.mod_mod]
        _ = (k * (k + 1)) % 27 := by
          rw [Nat.mul_mod k (k + 1) 27, Nat.add_mod k 1 27]
        _ = 2 := hp
    have hred : (k % 27) % 9 = k % 9 :=
      Nat.ModEq.of_dvd (by decide : 9 ∣ 27)
        (show k % 27 ≡ k [MOD 27] from Nat.mod_mod k 27)
    have hres := residue_cases (k % 27) (Nat.mod_lt _ (by decide)) hr
    rw [hred] at hres
    rcases hres with h' | h'
    · exact (h1 h').elim
    · exact (h7 h').elim

theorem main : H1 → H2 → type_of% @OMA.S_mo_450771.main := by
  intro h1 h2 n k h
  by_cases hres : k % 9 = 1 ∨ k % 9 = 7
  · exact h2 n k h hres
  · exact h1 n k h (fun h' => hres (Or.inl h')) (fun h' => hres (Or.inr h'))

end OMA.R_mo_450771_R2
