import OMAReductions.R_Erdos1109_erdos_1109_variants_polylog_R2
import Mathlib

/- Credit: @bigdegenenergy. -/

open scoped Pointwise

private lemma hit_multiple_of_nine (a d : ℕ) (hd : ¬ 3 ∣ d) :
    ∃ k : ℕ, k < 9 ∧ 9 ∣ 2 * a + k * d := by
  have cert : ∀ x r : Fin 9, ¬ 3 ∣ r.val →
      ∃ k : Fin 9, 9 ∣ x.val + k.val * r.val := by decide
  let x : Fin 9 := ⟨(2 * a) % 9, Nat.mod_lt _ (by decide)⟩
  let r : Fin 9 := ⟨d % 9, Nat.mod_lt _ (by decide)⟩
  have hr : ¬ 3 ∣ r.val := by
    change ¬ 3 ∣ d % 9
    omega
  obtain ⟨k, hk⟩ := cert x r hr
  refine ⟨k.val, k.isLt, ?_⟩
  have hm : x.val + k.val * r.val ≡ 2 * a + k.val * d [MOD 9] :=
    (Nat.mod_modEq (2 * a) 9).add (Nat.ModEq.mul (Nat.ModEq.refl k.val) (Nat.mod_modEq d 9))
  exact Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr hk))

theorem OMA.solution : OMA.R_Erdos1109_erdos_1109_variants_polylog_R2.H1 := by
  intro A hsf hprog
  obtain ⟨a, d, _, hd, hA⟩ := hprog
  by_contra! hc
  have hnd : ¬ 3 ∣ d := (Nat.prime_three.coprime_iff_not_dvd).mp hd.symm
  obtain ⟨k, hk, hdiv⟩ := hit_multiple_of_nine a d hnd
  let i := min k 4
  let j := k - i
  have hij : i + j = k := by dsimp [i, j]; omega
  have hi : i < A.card := by dsimp [i]; omega
  have hj : j < A.card := by dsimp [j, i]; omega
  have memA (l : ℕ) (hl : l < A.card) : a + l * d ∈ A := by
    rw [hA]
    exact Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr hl, rfl⟩
  have hsq := hsf _ (Finset.add_mem_add (memA i hi) (memA j hj))
  have heq : (a + i * d) + (a + j * d) = 2 * a + k * d := by
    rw [← hij]
    ring
  rw [heq] at hsq
  exact (by decide : ¬ IsUnit (3 : ℕ)) (hsq 3 (by simpa only [show (3 : ℕ) * 3 = 9 by decide] using hdiv))
