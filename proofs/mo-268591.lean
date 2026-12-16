import OMAStatements.S_mo_268591
import Mathlib

open OMA.S_mo_268591

namespace OMA.P_mo_268591

theorem emodIff (a b : ℤ) (p : ℕ) :
    a % (p : ℤ) = b % (p : ℤ) ↔ (a : ZMod p) = (b : ZMod p) :=
  (ZMod.intCast_eq_intCast_iff' a b p).symm

theorem valKey (p v m x : ℕ) (hp : p.Prime) (hm0 : 0 < m) (h : p ^ v ∣ x ^ m)
    (hm : ¬ m ∣ v) : p ^ (v + 1) ∣ x ^ m := by
  haveI := Fact.mk hp
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [zero_pow (by omega)]
    exact dvd_zero _
  · have hxm : x ^ m ≠ 0 := pow_ne_zero _ hx.ne'
    rw [padicValNat_dvd_iff_le hxm, padicValNat.pow] at h ⊢
    rcases Nat.lt_or_ge v (m * padicValNat p x) with h1 | h1
    · exact h1
    · exact absurd ⟨padicValNat p x, le_antisymm h h1⟩ hm

theorem one_ne (p : ℕ) (hp : 2 ≤ p) : (1 : ZMod p) ≠ 0 := by
  haveI : Fact (1 < p) := ⟨by omega⟩
  exact one_ne_zero

theorem two_ne (p : ℕ) (hp : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℤ) : ZMod p) = 0 := by exact_mod_cast h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h'
  have := Int.le_of_dvd (by norm_num) hd
  omega

theorem one_emod (p : ℕ) (hp : 2 ≤ p) : (1 : ℤ) % (p : ℤ) = 1 :=
  Int.emod_eq_of_lt (by norm_num) (by omega)

theorem part1 : ∀ (p : Nat) (n : Int), IsPrimeNat p →
      mat2Det p (unipMat p n) = 1 ∧
      (∀ k : Nat, mat2Pow p (unipMat p n) k = unipMat p ((k : Int) * n)) ∧
      ((p : Int) ∣ n → HasExactOrder p (unipMat p n) 1) ∧
      (¬ ((p : Int) ∣ n) → HasExactOrder p (unipMat p n) p) := by
  intro p n hp
  have hpp : p.Prime := Nat.prime_def.mpr hp
  have h2 : 2 ≤ p := hp.1
  have hpow : ∀ k : Nat, mat2Pow p (unipMat p n) k = unipMat p ((k : Int) * n) := by
    intro k
    induction k with
    | zero =>
      simp only [mat2Pow, mat2Id, unipMat, mat2Mod, Prod.mk.injEq, true_and, and_true]
      try and_intros
      all_goals (rw [emodIff]; push_cast [ZMod.intCast_mod]; try ring)
    | succ k ih =>
      simp only [mat2Pow] at ih ⊢
      rw [ih]
      simp only [mat2Mul, unipMat, mat2Mod, Prod.mk.injEq, true_and, and_true]
      try and_intros
      all_goals (rw [emodIff]; push_cast [ZMod.intCast_mod]; try ring)
  refine ⟨?_, hpow, ?_, ?_⟩
  · refine Eq.trans ?_ (one_emod p h2)
    simp only [mat2Det, unipMat, mat2Mod]
    rw [emodIff]; push_cast [ZMod.intCast_mod]; ring
  · intro hdvd
    have hz : (n : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr hdvd
    unfold HasExactOrder
    refine ⟨by norm_num, ?_, fun k hk1 hk2 => by omega⟩
    rw [hpow]
    simp only [unipMat, mat2Id, mat2Mod, Prod.mk.injEq, true_and, and_true]
    try and_intros
    all_goals (rw [emodIff]; push_cast [ZMod.intCast_mod]; try simp [hz])
  · intro hnd
    unfold HasExactOrder
    refine ⟨by omega, ?_, ?_⟩
    · rw [hpow]
      simp only [unipMat, mat2Id, mat2Mod, Prod.mk.injEq, true_and, and_true]
      try and_intros
      all_goals (rw [emodIff]; push_cast [ZMod.intCast_mod]; try simp)
    · intro k hk1 hk2 h
      rw [hpow] at h
      have hb := congrArg (fun M : Mat2 => M.2.1) h
      simp only [unipMat, mat2Id, mat2Mod] at hb
      try rw [Int.zero_emod] at hb
      have hd : (p : ℤ) ∣ (k : ℤ) * n := Int.dvd_of_emod_eq_zero hb
      rcases Int.Prime.dvd_mul' hpp hd with hk | hk
      · have hk' : p ∣ k := Int.natCast_dvd_natCast.mp hk
        have := Nat.le_of_dvd hk1 hk'
        omega
      · exact hnd hk

theorem part2 : ∀ (v e : Nat), 12 ∣ e * v ↔ minGoodRedIndex v ∣ e := by
  intro v e
  have key : ∀ a < 12, ∀ b < 12, (12 ∣ a * b ↔ 12 / Nat.gcd 12 b ∣ a) := by decide
  unfold minGoodRedIndex
  have hg : Nat.gcd 12 v = Nat.gcd 12 (v % 12) := by
    rw [Nat.gcd_rec 12 v, Nat.gcd_comm]
  rw [hg, ← Nat.dvd_mod_iff (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left 12 (v % 12)))]
  have h12 : 12 ∣ e * v ↔ 12 ∣ (e % 12) * (v % 12) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero (m := 12) (n := (e % 12) * (v % 12)),
      Nat.mul_mod e v]
  rw [h12]
  exact key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))

theorem part3 : ∀ (l v : Nat) (A B : Int),
      IsPrimeNat l → 5 ≤ l →
      IsValAt l v (weierstrassD A B) →
      ((l : Int) ^ v ∣ A * A * A) →
      (2 ∣ v ∨ 3 ∣ v) ∧
      (minGoodRedIndex v = 1 ∨ minGoodRedIndex v = 2 ∨
       minGoodRedIndex v = 3 ∨ minGoodRedIndex v = 4 ∨ minGoodRedIndex v = 6) := by
  intro l v A B hl h5 hval hA
  have hlp : l.Prime := Nat.prime_def.mpr hl
  obtain ⟨-, hdv, hndv⟩ := hval
  have h23 : 2 ∣ v ∨ 3 ∣ v := by
    by_contra hcon
    push_neg at hcon
    apply hndv
    have hB : (l : ℤ) ^ v ∣ 27 * (B * B) := by
      have : 27 * (B * B) = weierstrassD A B - 4 * (A * A * A) := by
        unfold weierstrassD; ring
      rw [this]
      exact dvd_sub hdv (dvd_mul_of_dvd_right hA 4)
    have hBn : l ^ v ∣ 27 * B.natAbs ^ 2 := by
      have := Int.natAbs_dvd_natAbs.mpr hB
      simpa [Int.natAbs_mul, Int.natAbs_pow, pow_two] using this
    have hAn : l ^ v ∣ A.natAbs ^ 3 := by
      have := Int.natAbs_dvd_natAbs.mpr hA
      have e3 : A.natAbs ^ 3 = A.natAbs * A.natAbs * A.natAbs := by ring
      rw [e3]
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hcop : Nat.Coprime (l ^ v) 27 := by
      apply Nat.Coprime.pow_left
      have : Nat.Coprime l 3 := (Nat.coprime_primes hlp Nat.prime_three).mpr (by omega)
      simpa using Nat.Coprime.pow_right 3 this
    have hB2 : l ^ v ∣ B.natAbs ^ 2 := (Nat.Coprime.dvd_mul_left hcop).mp hBn
    have hA' := valKey l v 3 A.natAbs hlp (by norm_num) hAn hcon.2
    have hB' := valKey l v 2 B.natAbs hlp (by norm_num) hB2 hcon.1
    have hAi : (l : ℤ) ^ (v + 1) ∣ A * A * A := by
      rw [← Int.natAbs_dvd_natAbs]
      have e3 : A.natAbs ^ 3 = A.natAbs * A.natAbs * A.natAbs := by ring
      rw [e3] at hA'
      simpa [Int.natAbs_mul, Int.natAbs_pow] using hA'
    have hBi : (l : ℤ) ^ (v + 1) ∣ B * B := by
      rw [← Int.natAbs_dvd_natAbs]
      rw [pow_two] at hB'
      simpa [Int.natAbs_mul, Int.natAbs_pow] using hB'
    have : weierstrassD A B = 4 * (A * A * A) + 27 * (B * B) := by
      unfold weierstrassD; ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right hAi 4) (dvd_mul_of_dvd_right hBi 27)
  refine ⟨h23, ?_⟩
  have key : ∀ b < 12, (2 ∣ b ∨ 3 ∣ b) →
      (12 / Nat.gcd 12 b = 1 ∨ 12 / Nat.gcd 12 b = 2 ∨ 12 / Nat.gcd 12 b = 3 ∨
        12 / Nat.gcd 12 b = 4 ∨ 12 / Nat.gcd 12 b = 6) := by decide
  unfold minGoodRedIndex
  have hg : Nat.gcd 12 v = Nat.gcd 12 (v % 12) := by
    rw [Nat.gcd_rec 12 v, Nat.gcd_comm]
  rw [hg]
  exact key _ (Nat.mod_lt _ (by norm_num)) (by omega)

theorem part4 : ∀ p : Nat, IsPrimeNat p → 3 ≤ p →
      (mat2Det p (tameMat2 p) = 1 ∧ HasExactOrder p (tameMat2 p) 2) ∧
      (mat2Det p (tameMat3 p) = 1 ∧ HasExactOrder p (tameMat3 p) 3) ∧
      (mat2Det p (tameMat4 p) = 1 ∧ HasExactOrder p (tameMat4 p) 4) ∧
      (mat2Det p (tameMat6 p) = 1 ∧ HasExactOrder p (tameMat6 p) 6) := by
  intro p hp h3
  have h2 : 2 ≤ p := by omega
  have hp1 := one_ne p h2
  have hp2 := two_ne p h3
  unfold HasExactOrder
  refine ⟨⟨?_, by norm_num, ?_, ?_⟩, ⟨?_, by norm_num, ?_, ?_⟩,
    ⟨?_, by norm_num, ?_, ?_⟩, ⟨?_, by norm_num, ?_, ?_⟩⟩
  all_goals first
    | (refine Eq.trans ?_ (one_emod p h2)
       simp only [mat2Det, tameMat2, tameMat3, tameMat4, tameMat6, mat2Mod]
       rw [emodIff]; push_cast [ZMod.intCast_mod]; ring)
    | (simp only [mat2Pow, mat2Mul, mat2Id, mat2Mod, tameMat2, tameMat3, tameMat4, tameMat6,
         Prod.mk.injEq, true_and, and_true]
       try and_intros
       all_goals (rw [emodIff]; push_cast [ZMod.intCast_mod]; try ring))
    | (intro k hk1 hk2 h
       interval_cases k
       all_goals
         have h1 := congrArg (fun M : Mat2 => M.1) h
         have h2 := congrArg (fun M : Mat2 => M.2.1) h
         have h4 := congrArg (fun M : Mat2 => M.2.2.2) h
         simp only [mat2Pow, mat2Mul, mat2Id, mat2Mod, tameMat2, tameMat3, tameMat4,
           tameMat6] at h1 h2 h4
         simp only [emodIff] at h1 h2 h4
         push_cast [ZMod.intCast_mod] at h1 h2 h4
         first
           | exact hp1 (by linear_combination h1)
           | exact hp1 (by linear_combination -h1)
           | exact hp2 (by linear_combination -h1)
           | exact hp1 (by linear_combination h2)
           | exact hp1 (by linear_combination -h2)
           | exact hp1 (by linear_combination h4)
           | exact hp1 (by linear_combination -h4)
           | exact hp2 (by linear_combination -h4))

end OMA.P_mo_268591

open OMA.P_mo_268591 in
theorem OMA.solution : type_of% @OMA.S_mo_268591.main := by
  have hP3 : IsPrimeNat 3 := Nat.prime_def.mp Nat.prime_three
  have hP7 : IsPrimeNat 7 := Nat.prime_def.mp (by norm_num)
  refine ⟨part1, part2, part3, part4, ?_⟩
  refine ⟨?_, by norm_num, (part1 3 3 hP3).2.2.1 (by norm_num),
    (part1 7 3 hP7).2.2.2 (by norm_num), ?_, by decide, ?_, by decide, ?_, by decide, ?_,
    by decide⟩
  all_goals first
    | decide
    | norm_num [IsValAt, weierstrassD]
