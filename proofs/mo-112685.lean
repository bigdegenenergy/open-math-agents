import OMAStatements.S_mo_112685
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

open OMA.S_mo_112685

namespace OMA.P_mo_112685

lemma norm_eq {D : ℤ} (a : QuadInt D) :
    quadNorm a * 4 = a.x * a.x - D * a.y * a.y :=
  Int.ediv_mul_cancel a.norm_int

lemma coeff_dvd (p : ℕ) {D : ℤ} (a : QuadInt D) :
    ((p : ℤ) ∣ 2 * (p : ℤ) + quadNorm a) ↔ (p : ℤ) ∣ quadNorm a := by
  have h : (p : ℤ) ∣ 2 * (p : ℤ) := dvd_mul_left _ _
  refine ⟨fun hd => ?_, dvd_add h⟩
  have hs := dvd_sub hd h
  rwa [add_sub_cancel_left] at hs

lemma square_relation (p : ℕ) {D : ℤ} (a : QuadInt D) (h : (p : ℤ) ∣ quadNorm a) :
    (a.x : ZMod p) * (a.x : ZMod p) = (D : ZMod p) * (a.y : ZMod p) * (a.y : ZMod p) := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h
  have he := congrArg (fun j : ℤ => (j : ZMod p)) (norm_eq a)
  push_cast at he
  rw [hz, zero_mul] at he
  exact sub_eq_zero.mp he.symm

lemma root_of_relation {p : ℕ} [Fact (Nat.Prime p)] {D : ℤ} {x y : ZMod p}
    (h : x * x = (D : ZMod p) * y * y) (hy : y ≠ 0) :
    ∃ r : ℤ, (r : ZMod p) = x / y ∧ (p : ℤ) ∣ r * r - D := by
  obtain ⟨r, hr⟩ := ZMod.intCast_surjective (x / y)
  refine ⟨r, hr, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ?_⟩
  push_cast
  rw [hr, sub_eq_zero]
  field_simp
  simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using h

lemma small_dvd {p : ℕ} {a : ℤ} (hp : 16 < p) (ha : a * a ≤ 16 * (p : ℤ))
    (hd : (p : ℤ) ∣ a) : a = 0 := by
  obtain ⟨k, rfl⟩ := hd
  by_contra hn
  have hk : k ≠ 0 := by rintro rfl; simp at hn
  have hkk : 1 ≤ k * k := by
    have : 0 < k * k := mul_self_pos.mpr hk
    omega
  have hp' : (16 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hmul := mul_nonneg (sq_nonneg (p : ℤ)) (sub_nonneg.mpr hkk)
  nlinarith

end OMA.P_mo_112685

open OMA.P_mo_112685

theorem OMA.solution : type_of% @OMA.S_mo_112685.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p D a T
    have hn := norm_eq a
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold frobPoly quadTr
      linear_combination T ^ 2 * hn
    · refine ⟨2 * T ^ 2 - quadTr a * T + (p : ℤ), ?_⟩
      unfold frobPoly
      ring
    · simp only [IsOrdinary, coeff_dvd]
    · simp only [IsAlmostOrdinary, coeff_dvd]
    · simp only [IsPRankZero, coeff_dvd]
  · intro p D hp hp2
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    constructor
    · rintro ⟨a, ha⟩
      have hx : (a.x : ZMod p) ≠ 0 :=
        fun hz => ha.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hz)
      have he := square_relation p a ((coeff_dvd p a).1 ha.1)
      have hy : (a.y : ZMod p) ≠ 0 := by
        intro hz
        simp [hz, hx] at he
      obtain ⟨r, hr, hd⟩ := root_of_relation he hy
      exact ⟨r, hd, fun h => (div_ne_zero hx hy)
        (hr.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h))⟩
    · rintro ⟨r, hr, hn⟩
      let a : QuadInt D := ⟨2 * r, 2, ⟨r * r - D, by ring⟩⟩
      have he : quadNorm a = r * r - D := by
        have h := norm_eq a
        change quadNorm a * 4 = (2 * r) * (2 * r) - D * 2 * 2 at h
        linarith
      have htwo : (2 : ZMod p) ≠ 0 := by
        intro hz
        have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).1 (by simpa using hz)
        have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hd
        have hpge := hp.two_le
        omega
      refine ⟨a, (coeff_dvd p a).2 (he.symm ▸ hr), ?_⟩
      intro hd
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
      change ((2 * r : ℤ) : ZMod p) = 0 at hz
      push_cast at hz
      exact hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
        ((mul_eq_zero.mp hz).resolve_left htwo))
  · intro p D a hp hp16 hD hi hw
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    have hzero : ¬ IsOrdinary p a ↔ a.x = 0 ∧ a.y = 0 := by
      rw [IsOrdinary, not_not, coeff_dvd]
      constructor
      · intro hd
        have he := square_relation p a hd
        have hy : (a.y : ZMod p) = 0 := by
          by_contra hn
          obtain ⟨r, _, hr⟩ := root_of_relation he hn
          exact hi r hr
        have hx : (a.x : ZMod p) = 0 := by simpa [hy] using he
        unfold SatisfiesWeilBound at hw
        have hyy := mul_nonneg (show 0 ≤ D - 1 by omega) (sq_nonneg a.y)
        have hxx := sq_nonneg a.x
        refine ⟨small_dvd hp16 (by nlinarith)
          ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hx), ?_⟩
        exact small_dvd hp16 (by nlinarith) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hy)
      · rintro ⟨hx, hy⟩
        simp [quadNorm, hx, hy]
    refine ⟨hzero, ?_⟩
    intro h T
    obtain ⟨hx, hy⟩ := hzero.mp h
    simp [frobPoly, quadTr, quadNorm, hx, hy]
    ring
  · intro p D a hp hp16 hD hw hr
    unfold SatisfiesWeilBound at hw
    have hyy := mul_nonneg hD.le (sq_nonneg a.y)
    have hx : quadTr a = 0 := small_dvd hp16 (by unfold quadTr; nlinarith) hr.2
    exact ⟨hx, fun T => by simp [frobPoly, hx]⟩
