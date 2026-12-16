import OMAStatements.S_mo_369136
import Mathlib

open OMA.S_mo_369136

namespace OMA.P_mo_369136

theorem natFact_eq (k : ℕ) : natFact k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => rw [natFact, ih, Nat.factorial_succ]

theorem ds_zero (p : ℕ) : digitSum p 0 = 0 := by
  rw [digitSum]; simp

theorem ds_pos {p k : ℕ} (hp : 2 ≤ p) (hk : 0 < k) :
    digitSum p k = k % p + digitSum p (k / p) := by
  rw [digitSum, if_pos ⟨hp, hk⟩]

theorem lv_zero (p : ℕ) : legVal p 0 = 0 := by
  rw [legVal]; simp

theorem lv_pos {p k : ℕ} (hp : 2 ≤ p) (hk : 0 < k) :
    legVal p k = k / p + legVal p (k / p) := by
  rw [legVal, if_pos ⟨hp, hk⟩]

theorem leg_id {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    (p - 1) * legVal p k + digitSum p k = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [ds_zero, lv_zero]
    · rw [ds_pos hp hk, lv_pos hp hk]
      have h1 := ih (k / p) (Nat.div_lt_self hk (by omega))
      have h2 := Nat.div_add_mod k p
      obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h1 ⊢
      nlinarith

theorem ds_ge {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (hk : 0 < k) : 1 ≤ digitSum p k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [ds_pos hp hk]
    by_cases hr : k % p = 0
    · have h2 := Nat.div_add_mod k p
      have hq : 0 < k / p := by
        rcases Nat.eq_zero_or_pos (k / p) with h | h
        · rw [h, hr] at h2; omega
        · exact h
      have := ih (k / p) (Nat.div_lt_self hk (by omega)) hq
      omega
    · omega

theorem fact_mul_dvd (p q : ℕ) (hp : 1 ≤ p) :
    p ^ q * q.factorial ∣ (p * q).factorial := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : p * (q + 1) = (p * q + (p - 1)) + 1 := by
      obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    have h1 : (p * q).factorial ∣ (p * q + (p - 1)).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    rw [e, Nat.factorial_succ (p * q + (p - 1)), ← e, pow_succ, Nat.factorial_succ q]
    have : p ^ q * p * ((q + 1) * q.factorial) = (p * (q + 1)) * (p ^ q * q.factorial) := by
      ring
    rw [this]
    exact mul_dvd_mul_left _ (ih.trans h1)

theorem lv_dvd {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : p ^ legVal p k ∣ k.factorial := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [lv_zero]
    · rw [lv_pos hp hk, pow_add]
      have h1 := ih (k / p) (Nat.div_lt_self hk (by omega))
      have h2 := fact_mul_dvd p (k / p) (by omega)
      have h3 : (p * (k / p)).factorial ∣ k.factorial :=
        Nat.factorial_dvd_factorial (Nat.mul_div_le k p)
      exact (mul_dvd_mul_left _ h1).trans (h2.trans h3)

theorem ds_two_pow (r : ℕ) : digitSum 2 (2 ^ r) = 1 := by
  induction r with
  | zero => rw [ds_pos le_rfl (by norm_num)]; simp [ds_zero]
  | succ r ih =>
    rw [ds_pos le_rfl (by positivity)]
    have : 2 ^ (r + 1) / 2 = 2 ^ r := by rw [pow_succ]; simp
    rw [this, ih]; simp [pow_succ]

theorem go_eq {m k n : ℕ} (A : Fin m → Fin k → ℤ) (B : Fin k → Fin n → ℤ) (i : Fin m) (j : Fin n)
    (s : ℕ) : matMul.go A B i j s =
      ∑ t ∈ Finset.range s, (if h : t < k then A i ⟨t, h⟩ * B ⟨t, h⟩ j else 0) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Finset.sum_range_succ, ← ih, matMul.go]
    split_ifs <;> simp

theorem mm_eq {m k n : ℕ} (A : Fin m → Fin k → ℤ) (B : Fin k → Fin n → ℤ) (i : Fin m) (j : Fin n) :
    matMul A B i j = ∑ t : Fin k, A i t * B t j := by
  show matMul.go A B i j k = _
  rw [go_eq, Finset.sum_range]
  simp

theorem mv_eq {m k : ℕ} (A : Fin m → Fin k → ℤ) (v : Fin k → ℤ) (i : Fin m) :
    matVec A v i = ∑ t : Fin k, A i t * v t := by
  simp [matVec, mm_eq]

theorem mm_dvd {m k n : ℕ} {M d0 : ℤ} (hM : M ∣ d0 * d0) (A : Fin m → Fin k → ℤ)
    (B : Fin k → Fin n → ℤ) (hA : matInIdeal d0 A) (hB : matInIdeal d0 B) (i j) :
    M ∣ matMul A B i j := by
  rw [mm_eq]
  exact Finset.dvd_sum fun t _ => hM.trans (mul_dvd_mul (hA _ _) (hB _ _))

end OMA.P_mo_369136

open OMA.P_mo_369136

theorem OMA.solution : type_of% @OMA.S_mo_369136.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p k hp
    exact ⟨leg_id hp k, natFact_eq k ▸ lv_dvd hp k, ds_ge hp k⟩
  · intro p n h
    have hp : 2 ≤ p := by omega
    have hb : ∀ k, (p - 1) * legVal p k ≤ k := fun k => by
      have := leg_id hp k; omega
    have hb1 : ∀ k, legVal p k ≤ k := fun k => by
      have := hb k
      have : legVal p k ≤ (p - 1) * legVal p k := Nat.le_mul_of_pos_left _ (by omega)
      omega
    refine ⟨fun k => ?_, fun m => ⟨2 * m, fun k hk => ?_⟩⟩
    · have := hb1 k
      have : k ≤ n * k := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · rcases h with ⟨h3, hn⟩ | ⟨rfl, hn⟩
      · have h2 : 2 * legVal p k ≤ (p - 1) * legVal p k := Nat.mul_le_mul_right _ (by omega)
        have := hb k
        have : k ≤ n * k := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · have := hb1 k
        have : 2 * k ≤ n * k := Nat.mul_le_mul_right _ hn
        omega
  · have hr : ∀ r : ℕ, legVal 2 (2 ^ r) = 2 ^ r - 1 := fun r => by
      have := leg_id le_rfl (2 ^ r)
      rw [ds_two_pow] at this
      omega
    refine ⟨hr, fun m hm ⟨K, hK⟩ => ?_⟩
    have h1 := hK (2 ^ K) (Nat.lt_two_pow_self).le
    rw [hr] at h1
    have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    omega
  · intro d c M d0 E hM ⟨hX, hY, hA, hZ⟩
    have XX := mm_dvd hM _ _ hX hX
    have YA := mm_dvd hM _ _ hY hA
    have XY := mm_dvd hM _ _ hX hY
    have YZ := mm_dvd hM _ _ hY hZ
    have AX := mm_dvd hM _ _ hA hX
    have ZA := mm_dvd hM _ _ hZ hA
    have AY := mm_dvd hM _ _ hA hY
    have ZZ := mm_dvd hM _ _ hZ hZ
    constructor
    · rintro ⟨h1, -, -, h4⟩
      refine ⟨fun i j => ?_, fun i j => ?_⟩
      · have := h1 i j
        have e : E.X i j - 0 = (2 * E.X i j + matMul E.X E.X i j + matMul E.Y E.A i j - E.X i j)
            - matMul E.X E.X i j - matMul E.Y E.A i j := by ring
        rw [e]
        exact dvd_sub (dvd_sub this (XX i j)) (YA i j)
      · have := h4 i j
        have e : E.Z i j - 0 = matMul E.A E.Y i j + matMul E.Z E.Z i j
            - (matMul E.A E.Y i j + matMul E.Z E.Z i j - E.Z i j) := by ring
        rw [e]
        exact dvd_sub (dvd_add (AY i j) (ZZ i j)) this
    · rintro ⟨h1, h4⟩
      refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
      · have := h1 i j
        rw [sub_zero] at this
        have e : 2 * E.X i j + matMul E.X E.X i j + matMul E.Y E.A i j - E.X i j
            = E.X i j + matMul E.X E.X i j + matMul E.Y E.A i j := by ring
        rw [e]
        exact dvd_add (dvd_add this (XX i j)) (YA i j)
      · have e : E.Y i j + matMul E.X E.Y i j + matMul E.Y E.Z i j - E.Y i j
            = matMul E.X E.Y i j + matMul E.Y E.Z i j := by ring
        rw [e]
        exact dvd_add (XY i j) (YZ i j)
      · have e : E.A i j + matMul E.A E.X i j + matMul E.Z E.A i j - E.A i j
            = matMul E.A E.X i j + matMul E.Z E.A i j := by ring
        rw [e]
        exact dvd_add (AX i j) (ZA i j)
      · have := h4 i j
        rw [sub_zero] at this
        exact dvd_sub (dvd_add (AY i j) (ZZ i j)) this
  · intro d c M d0 A B Y hM hA hY
    refine ⟨fun u v i => ?_, ⟨fun h i j => ?_, fun h u i => ?_⟩⟩
    · rw [mv_eq, mv_eq, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun t _ => ?_
      have e : A i t * u t - A i t * (u t + matVec Y v t) = -(A i t * matVec Y v t) := by ring
      rw [e, dvd_neg]
      refine hM.trans (mul_dvd_mul (hA _ _) ?_)
      rw [mv_eq]
      exact Finset.dvd_sum fun s _ => dvd_mul_of_dvd_left (hY _ _) _
    · have := h (fun t => if t = j then 1 else 0) i
      simpa [mv_eq] using this
    · rw [mv_eq, mv_eq, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun t _ => ?_
      rw [← sub_mul]
      exact dvd_mul_of_dvd_left (h i t) _
  · intro c A B; funext i j; exact j.elim0
  · intro d A B; funext i; exact i.elim0
