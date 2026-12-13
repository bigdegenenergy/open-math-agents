import OMAStatements.S_mo_343823
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open OMA.S_mo_343823 Polynomial

namespace OMA.P_mo_343823

lemma powerCoeff {R : Type} [CommRing R] (d k : ℕ) :
    ((1 - X : Polynomial R) ^ d).coeff k = (-1 : R) ^ k * (d.choose k : R) := by
  induction d generalizing k with
  | zero => cases k <;> simp [coeff_one]
  | succ d ih =>
    rw [pow_succ', sub_mul, coeff_sub, one_mul]
    cases k with
    | zero => simp [coeff_X_mul_zero, ih]
    | succ k =>
      rw [coeff_X_mul, ih, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

lemma leading {R : Type} [CommRing R] (d : ℕ) :
    k0Eq 1 (hypClass (R := R) d) ((d : R) • X ^ 1) := by
  unfold k0Eq
  rw [X_pow_dvd_iff]
  intro k hk
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl
  · simp [hypClass, powerCoeff, smul_eq_C_mul, coeff_C_mul_X, coeff_one]
  · simp [hypClass, powerCoeff, smul_eq_C_mul, coeff_C_mul_X, coeff_one]

lemma mulLeading {R : Type} [CommRing R] {p q : ℕ} {y z : Polynomial R} {a b : R}
    (hy : k0Eq p y (a • X ^ p)) (hz : k0Eq q z (b • X ^ q)) :
    k0Eq (p + q) (y * z) ((a * b) • X ^ (p + q)) := by
  obtain ⟨u, hu⟩ := hy
  obtain ⟨v, hv⟩ := hz
  have ey : y = a • X ^ p + X ^ (p + 1) * u := by linear_combination hu
  have ez : z = b • X ^ q + X ^ (q + 1) * v := by linear_combination hv
  refine ⟨C a * v + u * C b + X * u * v, ?_⟩
  rw [ey, ez]
  simp only [smul_eq_C_mul, map_mul, pow_add, pow_one]
  ring

lemma prodLeading {R : Type} [CommRing R] (r : ℕ) (d : Fin r → ℕ) :
    k0Eq r (∏ i, hypClass (R := R) (d i)) ((∏ i, (d i : R)) • X ^ r) := by
  induction r with
  | zero => simp [k0Eq]
  | succ r ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simpa only [Nat.one_add] using
      mulLeading (leading (R := R) (d 0)) (ih (fun i => d i.succ))

lemma eulerEq (n : ℕ) (p q : Polynomial ℤ) (h : k0Eq n p q) :
    eulerChar n p = eulerChar n q := by
  unfold k0Eq at h
  rw [X_pow_dvd_iff] at h
  apply Finset.sum_congr rfl
  intro k hk
  exact sub_eq_zero.mp (by simpa only [coeff_sub] using h k (Finset.mem_range.mp hk))

lemma eulerTerm (n : ℕ) (a : ℤ) : eulerChar n (a • X ^ n) = a := by
  unfold eulerChar
  simp only [smul_eq_C_mul, coeff_C_mul_X_pow]
  simp

lemma eulerProd (n : ℕ) (d : Fin n → ℕ) :
    eulerChar n (∏ i, hypClass (R := ℤ) (d i)) = ∏ i, (d i : ℤ) :=
  (eulerEq _ _ _ (prodLeading n d)).trans (eulerTerm _ _)

lemma shiftSum (n : ℕ) (p : Polynomial ℤ) :
    eulerChar n (X * p) = ∑ k ∈ Finset.range n, p.coeff k := by
  induction n with
  | zero => simp [eulerChar, coeff_X_mul_zero]
  | succ n ih =>
    unfold eulerChar at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := p.coeff), coeff_X_mul, ih]

lemma eulerSub (n : ℕ) (p q : Polynomial ℤ) :
    eulerChar n (p - q) = eulerChar n p - eulerChar n q := by
  simp only [eulerChar, coeff_sub, Finset.sum_sub_distrib]

lemma eulerPower (n d : ℕ) :
    eulerChar n ((1 - X) ^ (d + 1)) = (-1 : ℤ) ^ n * (d.choose n : ℤ) := by
  rw [pow_succ', sub_mul, one_mul, eulerSub, shiftSum]
  unfold eulerChar
  rw [Finset.sum_range_succ, add_sub_cancel_left, powerCoeff]

end OMA.P_mo_343823

open OMA.P_mo_343823

theorem OMA.solution : type_of% @OMA.S_mo_343823.main := by
  refine ⟨⟨?_, fun d => prodLeading d⟩, ?_,
    ⟨eulerEq, eulerProd, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro R inst d
    simpa only [k0Eq, codimFiltration, pow_one] using leading (R := R) d
  · intro R inst n p q hpq y z rY rZ a b hy hY hz hZ
    subst n
    apply mulLeading
    · simpa only [k0Eq, codimFiltration, hy, add_sub_cancel_left] using hY
    · simpa only [k0Eq, codimFiltration, hz, add_sub_cancel_left] using hZ
  · intro n m hm hmn
    cases m with
    | zero => omega
    | succ d => rw [eulerPower, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  · intro n
    simp [eulerPower]
  · intro n d hd
    cases d with
    | zero => omega
    | succ d =>
      have hOne : eulerChar n (1 : Polynomial ℤ) = 1 := by
        simp [eulerChar, coeff_one]
      rw [hypClass, eulerSub, hOne, eulerPower, Nat.add_sub_cancel]
  · intro n d hd heq
    have hz := eulerEq _ _ _ heq
    rw [eulerProd] at hz
    have hp : 0 < ∏ i : Fin n, (d i : ℤ) :=
      Finset.prod_pos (fun i _ => by exact_mod_cast hd i)
    simp [eulerChar] at hz
    omega
  · intro m hm
    refine ⟨?_, ZMod.intCast_surjective, ?_⟩
    · intro x y h
      exact mul_left_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hm)) h
    · intro x
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact exists_congr (fun y => eq_comm)
  · intro m hm
    letI : Fact (1 < m) := ⟨hm⟩
    exact zero_ne_one
  · intro G inst φ ha he r ms hp
    have hz (m : ℕ) (hm : 0 < m) : φ (0, [m]) = 0 := by
      apply add_left_cancel (a := φ (1, []))
      simpa only [add_zero] using (he m hm).symm
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      have hsplit := ha 0 r [m] ms
      simp only [zero_add, List.singleton_append] at hsplit
      rw [hsplit, hz m (hp m (by simp)), zero_add]
      exact ih (fun k hk => hp k (by simp [hk]))
