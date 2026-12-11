import OMAStatements.S_mo_467342
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_467342

namespace OMA.P_mo_467342

variable (R : DiffRing)

@[simp] lemma dz : R.D 0 = 0 := by
  have h := R.D_add 0 0
  rw [add_zero] at h
  exact add_left_cancel (show R.D 0 + R.D 0 = R.D 0 + 0 by rw [add_zero]; exact h.symm)

lemma dn (a : R.carrier) : R.D (-a) = -R.D a := by
  have h := R.D_add a (-a)
  rw [add_neg_cancel, dz] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h.symm)

lemma ds {ι : Type} (s : Finset ι) (f : ι → R.carrier) :
    R.D (∑ i ∈ s, f i) = ∑ i ∈ s, R.D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, R.D_add, ih]

lemma signD (m : ℕ) (a : R.carrier) :
    R.D ((-1 : R.carrier) ^ m * a) = (-1 : R.carrier) ^ m * R.D a := by
  induction m with
  | zero => simp
  | succ m ih => simp [pow_succ', neg_mul, dn, ih]

lemma iter_add (m : ℕ) (a b : R.carrier) :
    iterD R m (a + b) = iterD R m a + iterD R m b := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [iterD, ih, R.D_add]

lemma iter_comm (m : ℕ) (a : R.carrier) : iterD R m (R.D a) = iterD R (m+1) a := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [iterD, ih]

def tailSum (ω : ℕ → R.carrier) (n j : ℕ) : R.carrier :=
  ∑ m ∈ Finset.range n, (-1 : R.carrier) ^ m * iterD R m (ω (j+m))

lemma tail_step (ω : ℕ → R.carrier) (n j : ℕ) :
    tailSum R ω (n+1) j = ω j - R.D (tailSum R ω n (j+1)) := by
  unfold tailSum
  rw [Finset.sum_range_succ', ds, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [Nat.add_zero, pow_zero, iterD, one_mul, signD, pow_succ', neg_mul, ← Nat.add_assoc]
  ac_rfl

lemma bd (r : ℕ) (ω : ℕ → R.carrier) (j : ℕ) :
    boundaryCurrent R r ω j = tailSum R ω (r-j) (j+1) := by
  by_cases h : j < r
  · simp [boundaryCurrent, h, tailSum]
  · simp [boundaryCurrent, h, tailSum, show r-j = 0 by omega]

lemma vanish (r : ℕ) (ω : ℕ → R.carrier) (j : ℕ) (h : r ≤ j) :
    boundaryCurrent R r ω j = 0 := by simp [boundaryCurrent, show ¬ j < r by omega]

lemma splitForm (r : ℕ) (ω : ℕ → R.carrier) (h : HasOrderLe R r ω) (j : ℕ) :
    ω j = sourceForm R (eulerLagrange R r ω) j + horizDiff R (boundaryCurrent R r ω) j := by
  cases j with
  | zero =>
    have he : eulerLagrange R r ω = tailSum R ω (r+1) 0 := by
      simp [eulerLagrange, tailSum]
    simp only [sourceForm, horizDiff, he, bd, Nat.sub_zero, tail_step]
    ring
  | succ j =>
    simp only [sourceForm, horizDiff, zero_add]
    by_cases hj : j < r
    · rw [bd R r ω j, show r-j = (r-(j+1))+1 by omega, tail_step, ← bd]
      ring
    · rw [h (j+1) (by omega), vanish R r ω j (by omega), vanish R r ω (j+1) (by omega), dz, add_zero]

lemma contract_step (r : ℕ) (q : R.carrier) (η : ℕ → R.carrier) :
    contractEvol R (r+1) q η = contractEvol R r q η + η (r+1) * iterD R (r+1) q := by
  simp only [contractEvol, Finset.sum_range_succ]

lemma contract_diff (r : ℕ) (q : R.carrier) (η : ℕ → R.carrier) :
    contractEvol R r q (horizDiff R η) =
      R.D (contractEvol R r q η) - η r * iterD R (r+1) q := by
  induction r with
  | zero => simp [contractEvol, horizDiff, iterD, R.D_mul]
  | succ r ih =>
    rw [contract_step, contract_step R r q η, ih, R.D_add, R.D_mul, horizDiff]
    simp only [iterD]
    ring

lemma exactness (r : ℕ) (η : ℕ → R.carrier) (h : HasOrderLe R r η) :
    eulerLagrange R (r+1) (horizDiff R η) = 0 := by
  let f (k : ℕ) := (-1 : R.carrier) ^ k * iterD R (k+1) (η k)
  have hz : f (r+1) = 0 := by
    have iz (k : ℕ) : iterD R k 0 = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => simp [iterD, ih]
    simp [f, h (r+1) (by omega), iz]
  unfold eulerLagrange
  rw [Finset.sum_range_succ']
  have hs : (∑ k ∈ Finset.range (r+1),
      (-1 : R.carrier) ^ (k+1) * iterD R (k+1) (horizDiff R η (k+1))) =
      ∑ k ∈ Finset.range (r+1), (f (k+1) - f k) := by
    apply Finset.sum_congr rfl
    intro k _
    simp only [horizDiff, iter_add, iter_comm, f, pow_succ', neg_mul]
    ring
  rw [hs, Finset.sum_range_sub, hz]
  simp [f, iterD, horizDiff]

lemma commute2 (R : DiffRing2) (η : ℕ → R.carrier) (j : ℕ) :
    horizDiff1 R (horizDiff2 R η) j = horizDiff2 R (horizDiff1 R η) j := by
  rcases j with _ | (_ | j)
  all_goals simp only [horizDiff1, horizDiff2, R.D₁_add, R.D₂_add, R.D_comm]
  all_goals ring

end OMA.P_mo_467342

open OMA.P_mo_467342

theorem OMA.solution : type_of% @OMA.S_mo_467342.main := by
  refine ⟨fun R r ω h => ⟨fun j hj => vanish R r ω j hj, splitForm R r ω h⟩,
    ?_, exactness, ?_, ?_, ?_⟩
  · intro R r q ω h
    have he := splitForm R r ω h
    have hs : contractEvol R r q ω =
        contractEvol R r q (sourceForm R (eulerLagrange R r ω)) +
        contractEvol R r q (horizDiff R (boundaryCurrent R r ω)) := by
      unfold contractEvol
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← add_mul, ← he]
    rw [hs, contract_diff, vanish R r ω r le_rfl, zero_mul, sub_zero]
    simp [contractEvol, Finset.sum_range_succ', sourceForm, iterD]
  · intro R r e₁ e₂ Θ₁ Θ₂ h₁ h₂ he
    have hd (n : ℕ) : ∀ j, r+1 ≤ j+n → Θ₁ j = Θ₂ j := by
      induction n with
      | zero => intro j hj; rw [h₁ j (by omega), h₂ j (by omega)]
      | succ n ih =>
        intro j hj
        have hn := ih (j+1) (by omega)
        have hh := he (j+1)
        simpa [sourceForm, horizDiff, hn] using hh
    have ht : Θ₁ = Θ₂ := funext fun j => hd (r+1) j (by omega)
    exact ⟨by simpa [ht, sourceForm, horizDiff] using he 0, ht⟩
  · intro R Θ₁ Θ₂ Λ j
    have subD (a b : R.carrier) : R.D₂ (a-b) = R.D₂ a - R.D₂ b := by
      apply (eq_sub_iff_add_eq).2
      rw [← R.D₂_add, sub_add_cancel]
    have hc := commute2 R Λ j
    cases j with
    | zero =>
      simp only [horizDiff1, horizDiff2, R.D₁_add, subD] at *
      rw [hc]
      ring
    | succ j =>
      simp only [horizDiff1, horizDiff2, R.D₁_add, subD] at *
      linear_combination hc
  · refine ⟨⟨ℤ, inferInstance, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩,
      fun _ => 1, ?_, ?_⟩
    · intros; simp
    · intros; simp
    · intros; simp
    · intros; simp
    · intros; rfl
    · exact ⟨1, by decide⟩
    · intro j
      exact sub_eq_zero.mpr (commute2 _ _ j)
