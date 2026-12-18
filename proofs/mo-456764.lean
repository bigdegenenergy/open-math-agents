import OMAStatements.S_mo_456764

open OMA.S_mo_456764

namespace OMA.P_mo_456764

lemma dvd_polynomial (d : ℕ) (hd : 0 < d) (p q : ℕ)
    (h : ∀ r : Fin d, (d : ℤ) ∣ (r.val : ℤ) ^ p * ((r.val : ℤ) ^ q - 1))
    (a : ℤ) : (d : ℤ) ∣ a ^ p * (a ^ q - 1) := by
  have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
  have h₀ := Int.emod_nonneg a (ne_of_gt hd')
  have h₁ := Int.emod_lt_of_pos a hd'
  have hr : ((a % (d : ℤ)).toNat : ℤ) = a % (d : ℤ) := Int.toNat_of_nonneg h₀
  let r : Fin d := ⟨(a % (d : ℤ)).toNat, by
    rw [← hr] at h₁
    exact_mod_cast h₁⟩
  have he : Int.ModEq (d : ℤ) (r.val : ℤ) a := by
    change Int.ModEq (d : ℤ) ((a % (d : ℤ)).toNat : ℤ) a
    rw [hr]
    exact Int.mod_modEq a d
  exact ((he.pow p).mul ((he.pow q).sub (Int.ModEq.refl 1))).dvd_iff.mp (h r)

end OMA.P_mo_456764

theorem OMA.solution : type_of% @OMA.S_mo_456764.main := by
  intro k hk hk' a
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · obtain ⟨m, hm⟩ := OMA.P_mo_456764.dvd_polynomial 12 (by decide) 2 2
      (by decide +kernel) a
    refine ⟨m, ?_⟩
    norm_num only [Nat.reduceAdd, Nat.reduceMul, Nat.cast_one, Nat.cast_ofNat, mul_one]
    have hm' : (a : ℚ)^2 * ((a : ℚ)^2 - 1) = 12 * (m : ℚ) := by
      exact_mod_cast hm
    rw [bernoulli_two, hm']
    ring
  · obtain ⟨m, hm⟩ := OMA.P_mo_456764.dvd_polynomial 120 (by decide) 3 4
      (by decide +kernel) a
    refine ⟨-m, ?_⟩
    norm_num only [Nat.reduceAdd, Nat.reduceMul, Nat.cast_one, Nat.cast_ofNat, mul_one]
    have hm' : (a : ℚ)^3 * ((a : ℚ)^4 - 1) = 120 * (m : ℚ) := by
      exact_mod_cast hm
    rw [show bernoulli 4 = -1 / 30 by decide +kernel, hm', Int.cast_neg]
    ring
