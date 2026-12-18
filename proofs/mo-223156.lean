import OMAStatements.S_mo_223156

open OMA.S_mo_223156

namespace OMA.P_mo_223156

theorem squares : S 2 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro n
  let q := n / 2
  rcases Int.emod_two_eq_zero_or_one n with hn | hn
  · refine ⟨q + 1, q, 1, 1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl, ?_⟩
    calc
      n = 2 * q := by dsimp [q]; omega
      _ = _ := by ring
  · refine ⟨q + 3, q + 2, 2, 1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl, ?_⟩
    calc
      n = 2 * q + 1 := by dsimp [q]; omega
      _ = _ := by ring

theorem signedResidue {k M : ℕ} {residues : List ℤ} (hM : 0 < M)
    (hpow : ∀ i : Fin M, ((i.val : ℤ) ^ k) % (M : ℤ) ∈ residues ∧
      (-1 * (i.val : ℤ) ^ k) % (M : ℤ) ∈ residues)
    (x a : ℤ) (ha : a = 1 ∨ a = -1) :
    (a * x ^ k) % (M : ℤ) ∈ residues := by
  have hm : 0 < (M : ℤ) := by exact_mod_cast hM
  have hnonneg := Int.emod_nonneg x hm.ne'
  have hlt := Int.emod_lt_of_pos x hm
  let i : Fin M := ⟨(x % (M : ℤ)).toNat, by omega⟩
  have hi : (i.val : ℤ) = x % (M : ℤ) := Int.toNat_of_nonneg hnonneg
  have hx : x ≡ (i.val : ℤ) [ZMOD (M : ℤ)] := by
    rw [hi]
    exact (Int.mod_modEq x (M : ℤ)).symm
  have hterm := (hx.pow k).mul_left a
  change (a * x ^ k) % (M : ℤ) = (a * (i.val : ℤ) ^ k) % (M : ℤ) at hterm
  rw [hterm]
  rcases ha with rfl | rfl
  · simpa only [one_mul] using (hpow i).1
  · exact (hpow i).2

theorem avoids_of_residues {k M : ℕ} {bad : List ℤ} (residues : List ℤ) (hM : 0 < M)
    (hpow : ∀ i : Fin M, ((i.val : ℤ) ^ k) % (M : ℤ) ∈ residues ∧
      (-1 * (i.val : ℤ) ^ k) % (M : ℤ) ∈ residues)
    (hsum : ∀ i j l : Fin residues.length,
      (residues.get i + residues.get j + residues.get l) % (M : ℤ) ∉ bad) :
    Avoids k M bad := by
  rintro n ⟨x, y, z, a, b, c, ha, hb, hc, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (signedResidue hM hpow x a ha)
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp (signedResidue hM hpow y b hb)
  obtain ⟨l, hl⟩ := List.mem_iff_get.mp (signedResidue hM hpow z c hc)
  specialize hsum i j l
  rw [hi, hj, hl] at hsum
  have hx := (Int.mod_modEq (a * x ^ k) (M : ℤ)).symm
  have hy := (Int.mod_modEq (b * y ^ k) (M : ℤ)).symm
  have hz := (Int.mod_modEq (c * z ^ k) (M : ℤ)).symm
  have heq := (hx.add hy).add hz
  change _ % (M : ℤ) = _ % (M : ℤ) at heq
  rw [heq]
  exact hsum

end OMA.P_mo_223156

open OMA.P_mo_223156

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_223156.main := by
  refine ⟨squares, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact avoids_of_residues [0, 1, 8] (by decide) (by decide +kernel) (by decide +kernel)
  · exact avoids_of_residues [0, 1, 7] (by decide) (by decide +kernel) (by decide +kernel)
  · exact avoids_of_residues [0, 1, 10] (by decide) (by decide +kernel) (by decide +kernel)
  · exact avoids_of_residues [0, 1, 8] (by decide) (by decide +kernel) (by decide +kernel)
  · exact avoids_of_residues [0, 1, 12] (by decide) (by decide +kernel) (by decide +kernel)
  · exact avoids_of_residues [0, 1, 12, 17, 28] (by decide) (by decide +kernel) (by decide +kernel)
  · exact avoids_of_residues [0, 1, 6, 7, 36, 37, 42] (by decide) (by decide +kernel) (by decide +kernel)
  · exact avoids_of_residues [0, 1, 18, 19, 30, 31, 48] (by decide) (by decide +kernel) (by decide +kernel)
