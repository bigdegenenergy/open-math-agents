import OMAStatements.S_mo_318749

/-!
Credit: @bigdegenenergy.

For an even `n ≥ 4`, the divisor `2` is proper, and `φ(2) < 2`. Comparing
`φ(d)` with `d` over the proper divisors and using `∑ d ∣ n, φ(d) = n`
shows `n < step n`. Thus an orbit that starts at or above `4` and stays
even grows strictly. The existence of such an orbit is left as the second
hypothesis; the reduction does not assert that every even orbit stays even.
-/

namespace OMA.R_mo_318749_R1

open OMA.S_mo_318749 (step)

/-- An orbit starting at or above `4` and staying even is unbounded. -/
def H1 : Prop :=
  ∀ a : ℕ, 4 ≤ a → (∀ j : ℕ, Even (step^[j] a)) →
    ¬ BddAbove (Set.range fun j : ℕ => step^[j] a)

/-- Some orbit starting at or above `4` stays even at every iterate (including zero). -/
def H2 : Prop :=
  ∃ a : ℕ, 4 ≤ a ∧ ∀ j : ℕ, Even (step^[j] a)

private theorem step_gt_of_even {n : ℕ} (hn : 4 ≤ n) (he : Even n) : n < step n := by
  have hne : n ≠ 0 := by omega
  have htwo : 2 ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨even_iff_two_dvd.mp he, by omega⟩
  have hlt : (∑ d ∈ n.properDivisors, Nat.totient d) < (∑ d ∈ n.properDivisors, d) :=
    Finset.sum_lt_sum (fun d _ => Nat.totient_le d)
      ⟨2, htwo, by rw [Nat.totient_two]; decide⟩
  have htot := Nat.sum_totient n
  rw [← Nat.insert_self_properDivisors hne, Finset.sum_insert] at htot
  · rw [step, ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  · exact fun hm => (Nat.lt_irrefl n) (Nat.mem_properDivisors.mp hm).2

/-- The growth part of the reduction, without assuming the existence of an even orbit. -/
theorem evenOrbitsUnbounded : H1 := by
  intro a ha he
  have hlarge (j : ℕ) : 4 ≤ step^[j] a := by
    induction j with
    | zero => simpa only [Function.iterate_zero_apply] using ha
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (step_gt_of_even ih (he j)).le
  have hmono : StrictMono (fun j : ℕ => step^[j] a) := by
    apply strictMono_nat_of_lt_succ
    intro j
    rw [Function.iterate_succ_apply']
    exact step_gt_of_even (hlarge j) (he j)
  exact hmono.not_bddAbove_range_of_wellFoundedLT

theorem main : H1 → H2 → type_of% @OMA.S_mo_318749.main := by
  intro h1 h2
  obtain ⟨a, ha, he⟩ := h2
  exact ⟨a, h1 a ha he⟩

end OMA.R_mo_318749_R1
