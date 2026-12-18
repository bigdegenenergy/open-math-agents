import OMAStatements.S_mo_309604
import Mathlib

open OMA.S_mo_309604
open scoped BigOperators

namespace OMA.P_mo_309604

theorem sum_eq {n : Nat} (f : Fin n → Int) : sumFinInt f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih => rw [sumFinInt, ih, Fin.sum_univ_castSucc]; rfl

variable {r : Nat → Nat} {bd : ∀ k, Fin (r k) → Fin (r (k + 1)) → Int}
variable {k : Nat}

theorem cob_add (f g : Fin (r k) → Int) (j : Fin (r (k + 1))) :
    cobd bd k (fun i => f i + g i) j = cobd bd k f j + cobd bd k g j := by
  simp [cobd, sum_eq, mul_add, Finset.sum_add_distrib]

theorem cob_mul (d : Int) (f : Fin (r k) → Int) (j : Fin (r (k + 1))) :
    cobd bd k (fun i => d * f i) j = d * cobd bd k f j := by
  simp [cobd, sum_eq, Finset.mul_sum, mul_left_comm]

theorem cob_cob (h : IsChainComplex r bd) (f : Fin (r k) → Int)
    (j : Fin (r (k + 2))) : cobd bd (k + 1) (cobd bd k f) j = 0 := by
  simp only [cobd, sum_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have hz : (∑ t, bd k i t * bd (k + 1) t j) = 0 := by
    simpa only [sum_eq] using h k i j
  simp_rw [← mul_assoc, mul_comm (bd (k + 1) _ j), ← Finset.sum_mul, hz, zero_mul]

theorem factor {x d : Int} (h : x % d = 0) : x = d * (x / d) := by
  simpa [h] using (Int.emod_add_mul_ediv x d).symm

theorem restore {d x y : Int} (hd : d ≠ 0) (h : x = d * y) : x / d = y :=
  Int.ediv_eq_of_eq_mul_right hd h

end OMA.P_mo_309604

open OMA.P_mo_309604

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_309604.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n r bd hc
    let d : Int := ((2 ^ n : Nat) : Int)
    have hd : d ≠ 0 := by dsimp [d]; positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k f hf j
      let q := fun i => cobd bd k f i / d
      have hq : cobd bd k f = fun i => d * q i := funext fun i => factor (hf i)
      have hz := cob_cob hc f j
      rw [hq, cob_mul] at hz
      have hz' := (mul_eq_zero.mp hz).resolve_left hd
      have hm : q = fun i => q i % 2 + 2 * (q i / 2) :=
        funext fun i => (Int.emod_add_mul_ediv (q i) 2).symm
      rw [hm, cob_add, cob_mul] at hz'
      change cobd bd (k + 1) (fun i => q i % 2) j % 2 = 0
      omega
    · intro k f g hf he
      let q := fun i => (g i - f i) / d
      have hg : g = fun i => f i + d * q i := by
        funext i
        have hi : g i - f i = d * q i := factor (he i)
        omega
      refine ⟨q, fun j => ?_⟩
      have hdiv : cobd bd k g j / d = cobd bd k f j / d + cobd bd k q j := by
        apply restore hd
        calc
          cobd bd k g j = cobd bd k f j + d * cobd bd k q j := by
            rw [hg, cob_add, cob_mul]
          _ = _ := by rw [mul_add, ← factor (hf j)]
      change ((cobd bd k g j / d) % 2 - (cobd bd k f j / d) % 2 -
        cobd bd k q j) % 2 = 0
      rw [hdiv]
      omega
    · intro k f hf
      obtain ⟨g, hg⟩ := hf
      let q := fun i => (f i - cobd bd k g i) / d
      have h : f = fun i => cobd bd k g i + d * q i := by
        funext i
        have hi : f i - cobd bd k g i = d * q i := factor (hg i)
        omega
      refine ⟨q, fun j => ?_⟩
      have hdiv : cobd bd (k + 1) f j / d = cobd bd (k + 1) q j := by
        apply restore hd
        rw [h, cob_add, cob_mul, cob_cob hc, zero_add]
      change ((cobd bd (k + 1) f j / d) % 2 - cobd bd (k + 1) q j) % 2 = 0
      rw [hdiv]
      omega
    · intro k f g hf hg j
      have h : cobd bd k (fun i => f i + g i) j / d =
          cobd bd k f j / d + cobd bd k g j / d := by
        apply restore hd
        rw [cob_add, mul_add, ← factor (hf j), ← factor (hg j)]
      unfold bockstein
      change ((cobd bd k (fun i => f i + g i) j / d) % 2 -
        ((cobd bd k f j / d) % 2 + (cobd bd k g j / d) % 2)) % 2 = 0
      rw [h]
      omega
  · refine ⟨?_, ?_, by unfold IsCocycleMod; decide, ?_, ?_, ?_⟩
    · intro k
      by_cases hk : k ≤ 5
      · interval_cases k <;> decide
      · obtain ⟨t, rfl⟩ : ∃ t, k = t + 6 := ⟨k - 6, by omega⟩
        exact fun i => Fin.elim0 i
    · intro k
      by_cases hk : k ≤ 5
      · interval_cases k <;> decide
      · obtain ⟨t, rfl⟩ : ∃ t, k = t + 6 := ⟨k - 6, by omega⟩
        exact fun i => Fin.elim0 i
    · intro ⟨f, hf⟩
      have h := hf 0
      norm_num [bockstein, cobd, bdRP5, cocycleRP5, sumFinInt] at h
    · intro a ha ⟨f, hf⟩
      have h := hf 0
      norm_num [bockstein, cobd, bdRP5, sumFinInt] at h
      exact ha (by simpa using h)
    · intro c h
      have hc := congrFun h 0
      norm_num [bdApply, bdRP4, sumFinInt] at hc
      exact hc
  · refine ⟨?_, ?_, ?_, ?_, by decide⟩
    · intro k
      by_cases hk : k ≤ 5
      · interval_cases k <;> decide
      · obtain ⟨t, rfl⟩ : ∃ t, k = t + 6 := ⟨k - 6, by omega⟩
        exact fun i => Fin.elim0 i
    · intro c
      funext i
      simp [bdApply, bdM, sumFinInt]
    · intro k hk
      interval_cases k <;> decide
    · intro f hf j
      simp [bockstein, cobd, bdM, sumFinInt]
  · refine ⟨by unfold IsCocycleMod; decide, ?_⟩
    intro ⟨f, hf⟩
    have h := hf 1
    norm_num [bockstein, cobd, bdM, cocycleU, sumFinInt, rM] at h
    obtain ⟨z, hz⟩ := h
    omega
  · refine ⟨?_, ?_, by unfold IsCocycleInt; decide, by unfold IsCocycleMod; decide,
      ?_, by decide, ?_, ?_, by decide, by decide, ?_⟩
    · intro k i j
      simp [bdCP2, sum_eq]
    · intro k
      by_cases hk : k ≤ 5
      · interval_cases k <;> decide
      · obtain ⟨t, rfl⟩ : ∃ t, k = t + 6 := ⟨k - 6, by omega⟩
        exact fun i => Fin.elim0 i
    · intro ⟨f, hf⟩
      have h := hf 0
      norm_num [cobd, bdM, cocycleA, sumFinInt] at h
    · intro j
      rfl
    · funext i
      exact Fin.elim0 i
    · intro j
      exact Fin.elim0 j
