import OMAStatements.S_mo_295406
import Mathlib

open OMA.S_mo_295406

namespace OMA.P_mo_295406

theorem strictBound (p : ℕ) (a : ℤ) (hp : Nat.Prime p)
    (ha : a ^ 2 ≤ 4 * (p : ℤ)) : a ^ 2 < 4 * (p : ℤ) := by
  refine lt_of_le_of_ne ha ?_
  intro he
  have heven : Even (a ^ 2) := ⟨2 * (p : ℤ), by rw [he]; ring⟩
  obtain ⟨k, hk⟩ := (Int.even_pow' (by decide : (2 : ℕ) ≠ 0)).mp heven
  have hs : (p : ℤ) = k * k := by
    rw [hk] at he
    nlinarith only [he]
  have habs := congrArg Int.natAbs hs
  exact hp.prime.not_isSquare ⟨k.natAbs, by simpa [Int.natAbs_mul] using habs⟩

theorem frobPair {R : Type} [Ring R] [CharZero R] (p : ℕ) (a : ℤ) (π : R)
    (ha : a ^ 2 < 4 * (p : ℤ))
    (hπ : π * π - (a : R) * π + (p : R) = 0)
    (m n : ℤ) (h : (m : R) + (n : R) * π = 0) : m = 0 ∧ n = 0 := by
  have hrel : (n : R) * π = ((-m : ℤ) : R) := by
    rw [Int.cast_neg]
    apply eq_neg_of_add_eq_zero_left
    rwa [add_comm]
  have hπ' : π * π = (a : R) * π - (p : R) := by
    apply sub_eq_zero.mp
    convert hπ using 1 <;> abel
  have hsq : (n : R) * ((n : R) * (π * π)) = ((-m : ℤ) : R) * ((-m : ℤ) : R) := by
    rw [← mul_assoc (n : R) π π, hrel,
      (Int.cast_commute n ((-m : ℤ) : R)).left_comm, hrel]
  have hz := congrArg (fun x : R => (n : R) * ((n : R) * x)) hπ'
  change (n : R) * ((n : R) * (π * π)) =
    (n : R) * ((n : R) * ((a : R) * π - (p : R))) at hz
  rw [hsq, mul_sub, mul_sub,
    (Int.cast_commute n (a : R)).left_comm π,
    (Int.cast_commute n (a : R)).left_comm ((n : R) * π), hrel] at hz
  have hzInt : (-m) * (-m) = a * (n * (-m)) - n * (n * (p : ℤ)) := by
    exact_mod_cast hz
  have hn : n = 0 := by
    by_contra hn
    have hpos := mul_pos (sub_pos.mpr ha) (sq_pos_of_ne_zero hn)
    have heq : (2 * m + a * n) ^ 2 + (4 * (p : ℤ) - a ^ 2) * n ^ 2 = 0 := by
      linear_combination 4 * hzInt
    linarith [sq_nonneg (2 * m + a * n)]
  have hm : (m : R) = 0 := by simpa [hn] using h
  exact ⟨by exact_mod_cast hm, hn⟩

theorem frobFour {R : Type} [Ring R] (π : R)
    (hpair : ∀ m n : ℤ, (m : R) + (n : R) * π = 0 → m = 0 ∧ n = 0) :
    ZLinearIndep4 (nsFrobClasses π) := by
  intro c h i
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change c 0 • ((1, 0, 0) : ℤ × ℤ × R) + (c 1 • ((0, 1, 0) : ℤ × ℤ × R) +
    (c 2 • ((0, 0, 1) : ℤ × ℤ × R) + c 3 • ((0, 0, π) : ℤ × ℤ × R))) = 0 at h
  have h₀ : c 0 = 0 := by simpa [zsmul_eq_mul] using congrArg Prod.fst h
  have h₁ : c 1 = 0 := by simpa [zsmul_eq_mul] using congrArg (fun x => x.2.1) h
  have hlast : (c 2 : R) + (c 3 : R) * π = 0 := by
    simpa [zsmul_eq_mul] using congrArg (fun x => x.2.2) h
  obtain ⟨h₂, h₃⟩ := hpair _ _ hlast
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

theorem rankObstruction {M : Type} [AddCommGroup M] (w : Fin 4 → M)
    (hw : ZLinearIndep4 w) : ¬ ∃ φ : (Fin 3 → ℤ) →+ M, Function.Surjective φ := by
  rintro ⟨φ, hφ⟩
  choose v hv using fun i => hφ (w i)
  have hlin : LinearIndependent ℤ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply hw c
    simpa only [map_sum, map_zsmul, hv, map_zero] using congrArg φ hc
  have hle := hlin.fintype_card_le_finrank
  simpa [Module.finrank_pi] using hle

end OMA.P_mo_295406

open OMA.P_mo_295406

theorem OMA.solution : type_of% @OMA.S_mo_295406.main := by
  refine ⟨strictBound, ?_, rankObstruction, ?_, ?_, ?_⟩
  · intro R _ _ p a π hp ha hπ
    have hpair := frobPair p a π (strictBound p a hp ha) hπ
    exact ⟨hpair, frobFour π hpair⟩
  · intro R _ _ p a π hp ha hπ
    exact rankObstruction _ (frobFour π (frobPair p a π (strictBound p a hp ha) hπ))
  · constructor
    · rintro ⟨z, hz⟩
      have hq := (div_eq_iff (by norm_num : (11 : ℚ) ≠ 0)).mp hz
      have hi : (-4096 : ℤ) = z * 11 := by exact_mod_cast hq
      omega
    · decide +kernel
  · intro d m_plus m_minus r_cyc r_noncyc h
    have he : Even (m_plus + m_minus + 2 * r_cyc) := ⟨d - r_noncyc, by omega⟩
    refine ⟨he, ?_⟩
    intro ρ hρ hEq
    exact (Nat.not_even_iff_odd.mpr hρ) (hEq ▸ he)
