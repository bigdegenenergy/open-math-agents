import OMAStatements.S_mo_119215
import Mathlib.Algebra.Polynomial.Roots

open OMA.S_mo_119215
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_119215.main := by
  classical
  intro k _ _ n a
  constructor
  · intro invariant i j
    by_cases hij : i = j
    · exact congrArg a hij
    have hji : j ≠ i := fun h => hij h.symm
    let v : Fin n → k := fun l => if l = i then 1 else if l = j then -1 else 0
    have sum_v (f : Fin n → k) : (∑ l : Fin n, f l * v l) = f i - f j := by
      calc
        (∑ l : Fin n, f l * v l) = ∑ l ∈ ({i, j} : Finset (Fin n)), f l * v l := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro l _ hl
          have hli : l ≠ i := fun h => hl (by simp [h])
          have hlj : l ≠ j := fun h => hl (by simp [h])
          simp [v, hli, hlj]
        _ = f i - f j := by
          rw [Finset.sum_pair hij]
          simp [v, hji, sub_eq_add_neg]
    have hv : (∑ l : Fin n, v l * (1 : k)) = 0 := by
      simpa only [one_mul, mul_one, sub_self] using sum_v (fun _ => 1)
    have powers (t : k) (ht : t ≠ 0) : t ^ a i = t ^ a j := by
      have h := invariant t ht v (fun _ => 1) hv
      simp only [mul_one, sum_v, sub_eq_zero] at h
      exact h
    have hpoly : (Polynomial.X : Polynomial k) ^ (a i + 1) =
        Polynomial.X ^ (a j + 1) := by
      apply Polynomial.funext
      intro t
      simp only [Polynomial.eval_X_pow]
      simp only [pow_succ]
      by_cases ht : t = 0
      · simp [ht]
      · rw [powers t ht]
    simpa only [Polynomial.natDegree_X_pow, Nat.add_right_cancel_iff] using
      congrArg Polynomial.natDegree hpoly
  · intro equal t _ v ξ h
    rcases isEmpty_or_nonempty (Fin n) with empty | nonempty
    · simp
    obtain ⟨j⟩ := nonempty
    calc
      (∑ i : Fin n, (t ^ a i * v i) * ξ i) =
          ∑ i : Fin n, t ^ a j * (v i * ξ i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [equal i j, mul_assoc]
      _ = 0 := by rw [← Finset.mul_sum, h, mul_zero]
