import OMAReductions.R_oeis_a145376_R2

/-!
Write `P = 2a + 1`. The factor pair `(P, 2q)` of `2qP` gives `j, k` with
`k(k+1) = j(j+1) + 2qP`: `k = q + a`, `j = q - a - 1` if `2q > P`, and
`k = a + q`, `j = a - q` if `2q < P`. The window inequality is exactly
`j(j+1) < 2k`, i.e. `T(k-1) < qP ≤ T(k)`. So `triCeil (qP) = T(k)` and
`triCeil (qP) - qP = T(j)` is triangular.
-/

open OMA.S_oeis_a145376

namespace OMA.Sol_oeis_a145376_R2_H3

theorem two_tri (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)

theorem key (N j k : ℕ) (h1 : k * (k + 1) = j * (j + 1) + 2 * N)
    (h2 : j * (j + 1) < 2 * k) : IsTriangular (triCeil N - N) := by
  have ek := two_tri k
  have hT : triCeil N = k * (k + 1) / 2 := by
    unfold triCeil
    apply le_antisymm
    · apply Nat.sInf_le
      exact ⟨⟨k, rfl⟩, by omega⟩
    · apply le_csInf (⟨k * (k + 1) / 2, ⟨k, rfl⟩, by omega⟩ :
        {t : ℕ | IsTriangular t ∧ N ≤ t}.Nonempty)
      rintro t ⟨⟨m, rfl⟩, ht⟩
      have em := two_tri m
      by_contra hlt
      push_neg at hlt
      have hm : m < k := by
        by_contra hmk
        push_neg at hmk
        have : k * (k + 1) ≤ m * (m + 1) := Nat.mul_le_mul hmk (by omega)
        omega
      have h3 : m * (m + 1) + 2 * k ≤ k * (k + 1) := by nlinarith
      omega
  refine ⟨j, ?_⟩
  have ej := two_tri j
  omega

end OMA.Sol_oeis_a145376_R2_H3

theorem OMA.solution : OMA.R_oeis_a145376_R2.H3 := by
  intro P q hP hP3 _hq hw1 hw2
  obtain ⟨a, rfl⟩ := hP.odd_of_ne_two (by omega)
  rcases Nat.lt_or_ge (2 * a + 1) (2 * q) with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, q = a + 1 + j := ⟨q - a - 1, by omega⟩
    apply OMA.Sol_oeis_a145376_R2_H3.key _ j (2 * a + j + 1)
    · ring
    · have e1 : 2 * (a + 1 + j) - (2 * a + 1 + 2) = 2 * j - 1 := by omega
      rw [e1] at hw2
      rcases j with _ | i
      · omega
      · have e2 : 2 * (i + 1) - 1 = 2 * i + 1 := by omega
        rw [e2] at hw2
        nlinarith
  · obtain ⟨j, rfl⟩ : ∃ j, a = q + j := ⟨a - q, by omega⟩
    apply OMA.Sol_oeis_a145376_R2_H3.key _ j (2 * q + j)
    · ring
    · have e1 : 2 * (q + j) + 1 - (2 * q + 2) = 2 * j - 1 := by omega
      rw [e1] at hw1
      rcases j with _ | i
      · omega
      · have e2 : 2 * (i + 1) - 1 = 2 * i + 1 := by omega
        rw [e2] at hw1
        nlinarith
