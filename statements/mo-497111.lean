import Mathlib

/-!
Source: https://mathoverflow.net/questions/497111
Answer: https://mathoverflow.net/a/516105
Paper: https://arxiv.org/abs/2609.01874

In Permutation Wordle the secret is a uniformly random permutation. Each guess is
a permutation, and the feedback consists of precisely the matching positions.
As in the answer, count guesses up to and including the first correct guess.
CircularShift starts at the identity and moves each incorrect value to the next
incorrect position in cyclic order, keeping correct values fixed. This strategy
minimizes the expected number of guesses, and its expectation is `(n + 1) / 2`
for every positive size `n`.
-/

namespace OMA.S_mo_497111

abbrev Secret (n : ℕ) := Equiv.Perm (Fin n)

def feedback {n : ℕ} (g w : Secret n) : Finset (Fin n) :=
  Finset.univ.filter fun i => g i = w i

/-- A deterministic strategy, represented by its run on each secret.
The next guess depends only on earlier feedback. After success we repeat the
winning guess, which does not affect the number of guesses until success. -/
structure Strategy (n : ℕ) where
  guess : ℕ → Secret n → Secret n
  adaptive : ∀ r u v, (∀ j < r, feedback (guess j u) u = feedback (guess j v) v) →
    guess r u = guess r v
  stays : ∀ r w, guess r w = w → guess (r + 1) w = w

def IsCost {n : ℕ} (g : ℕ → Secret n → Secret n) (t : Secret n → ℕ) : Prop :=
  ∀ r w, g r w = w ↔ t w ≤ r

noncomputable def expectedGuesses {n : ℕ} (t : Secret n → ℕ) : ℚ :=
  (∑ w : Secret n, ((t w : ℚ) + 1)) / Nat.factorial n

noncomputable def rotate {n : ℕ} (s : Finset (Fin n)) : Secret n :=
  let e := (s.orderIsoOfFin rfl).toEquiv
  Equiv.Perm.ofSubtype ((e.symm.trans (finRotate s.card)).trans e)

noncomputable def circularGuess {n : ℕ} : ℕ → Secret n → Secret n
  | 0, _ => 1
  | r + 1, w =>
    let g := circularGuess r w
    g * (rotate (feedback g w)ᶜ)⁻¹

theorem main : ∀ n : ℕ, 0 < n →
    (∃ s : Strategy n, s.guess = circularGuess ∧
      ∃ t : Secret n → ℕ, IsCost s.guess t ∧ expectedGuesses t = (n + 1 : ℚ) / 2) ∧
    (∀ (s : Strategy n) (t : Secret n → ℕ),
      IsCost s.guess t → (n + 1 : ℚ) / 2 ≤ expectedGuesses t) := by
  sorry

end OMA.S_mo_497111
