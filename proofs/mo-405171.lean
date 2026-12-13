import OMAStatements.S_mo_405171
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.Perm.Cycle.Type

open OMA.S_mo_405171

theorem OMA.solution : type_of% @OMA.S_mo_405171.main := by
  intro F _ _
  classical
  have hcard : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card]
  constructor
  · intro d hd
    constructor
    · intro h
      have hinj := Finite.injective_iff_surjective.mpr h
      apply Nat.coprime_of_dvd
      intro p hp hpd hpn
      letI : Fact p.Prime := ⟨hp⟩
      rw [← hcard] at hpn
      obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := Fˣ) p hpn
      have hup : u ^ d = 1 := orderOf_dvd_iff_pow_eq_one.mp (hu.symm ▸ hpd)
      have hval : (u : F) ^ d = (1 : F) ^ d := by
        simpa using congrArg (fun a : Fˣ => (a : F)) hup
      have huone : u = 1 := Units.ext (hinj hval)
      exact hp.ne_one (hu.symm.trans (orderOf_eq_one_iff.mpr huone))
    · intro h y
      by_cases hy : y = 0
      · exact ⟨0, by simp [hy, show d ≠ 0 by omega]⟩
      · have hc : (Nat.card Fˣ).Coprime d := hcard.symm ▸ h.symm
        obtain ⟨u, hu⟩ := hc.pow_left_bijective.surjective (Units.mk0 y hy)
        exact ⟨(u : F), congrArg (fun a : Fˣ => (a : F)) hu⟩
  · intro p _ _
    exact bijective_frobenius F p
