import OMAStatements.S_mo_250110
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Tactic

open OMA.S_mo_250110 MvPolynomial

namespace OMA.P_mo_250110

theorem cancelPowers {A : Type*} [CommRing A] [IsDomain A] {a r : A}
    (ha : Prime a) (hr : ¬ a ∣ r) (n : ℕ) (f : A)
    (h : r ∣ a ^ n * f) : r ∣ f := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    obtain ⟨g, hg⟩ := h
    have hd : a ∣ r * g := ⟨a ^ n * f, by rw [← hg, pow_succ]; ring⟩
    obtain ⟨t, rfl⟩ := (ha.dvd_mul.mp hd).resolve_left hr
    apply ih
    refine ⟨t, mul_left_cancel₀ ha.ne_zero ?_⟩
    calc
      a * (a ^ n * f) = a ^ (n + 1) * f := by rw [pow_succ]; ring
      _ = r * (a * t) := hg
      _ = a * (r * t) := by ring

theorem notDvdRel (k : Type) [CommRing k] [IsDomain k] :
    ¬ (X (0 : Fin 6) : MvPolynomial (Fin 6) k) ∣ pluckerRel k := by
  intro h
  let e : MvPolynomial (Fin 6) k →ₐ[k] k :=
    aeval fun i => if i = 1 ∨ i = 4 then 1 else 0
  have he := map_dvd e h
  norm_num [e, pluckerRel, Fin.ext_iff] at he

noncomputable def minor (k : Type) [CommRing k] (i j : Fin 4) :
    MvPolynomial (Fin 2 × Fin 4) k :=
  X (0, i) * X (1, j) - X (0, j) * X (1, i)

theorem relZero (k : Type) [CommRing k] : pluckerHom k (pluckerRel k) = 0 := by
  simp only [pluckerRel, map_add, map_sub, map_mul, pluckerHom, aeval_X]
  change minor k 0 1 * minor k 2 3 - minor k 0 2 * minor k 1 3 +
    minor k 0 3 * minor k 1 2 = 0
  unfold minor
  ring

theorem composeSpecialization (k A : Type) [CommRing k] [CommRing A] [Algebra k A]
    (q : MvPolynomial (Fin 6) k →ₐ[k] A) (s : A)
    (hs : q (X 0) * s = 1) (hr : q (pluckerRel k) = 0) :
    let e : Fin 2 × Fin 4 → A := fun p =>
      if p.1 = 0 then
        if p.2 = 0 then 1 else if p.2 = 1 then 0 else
          if p.2 = 2 then -(q (X 3) * s) else -(q (X 4) * s)
      else
        if p.2 = 0 then 0 else if p.2 = 1 then q (X 0) else
          if p.2 = 2 then q (X 1) else q (X 2)
    (aeval e).comp (pluckerHom k) = q := by
  intro e
  apply MvPolynomial.algHom_ext
  intro i
  have hminor (i j : Fin 4) :
      aeval e (minor k i j) = e (0, i) * e (1, j) - e (0, j) * e (1, i) := by
    simp only [minor, map_sub, map_mul, aeval_X]
  simp only [AlgHom.comp_apply, pluckerHom, aeval_X]
  fin_cases i
  · change aeval e (minor k 0 1) = q (X 0)
    rw [hminor]
    change 1 * q (X 0) - 0 * 0 = q (X 0)
    ring
  · change aeval e (minor k 0 2) = q (X 1)
    rw [hminor]
    change 1 * q (X 1) - (-(q (X 3) * s)) * 0 = q (X 1)
    ring
  · change aeval e (minor k 0 3) = q (X 2)
    rw [hminor]
    change 1 * q (X 2) - (-(q (X 4) * s)) * 0 = q (X 2)
    ring
  · change aeval e (minor k 1 2) = q (X 3)
    rw [hminor]
    change 0 * q (X 1) - (-(q (X 3) * s)) * q (X 0) = q (X 3)
    linear_combination q (X 3) * hs
  · change aeval e (minor k 1 3) = q (X 4)
    rw [hminor]
    change 0 * q (X 2) - (-(q (X 4) * s)) * q (X 0) = q (X 4)
    linear_combination q (X 4) * hs
  · change aeval e (minor k 2 3) = q (X 5)
    rw [hminor]
    change (-(q (X 3) * s)) * q (X 2) - (-(q (X 4) * s)) * q (X 1) = q (X 5)
    simp only [pluckerRel, map_add, map_sub, map_mul] at hr
    linear_combination -s * hr + q (X 5) * hs

end OMA.P_mo_250110

open OMA.P_mo_250110

theorem OMA.solution : type_of% @OMA.S_mo_250110.main := by
  intro k _ _
  let P := MvPolynomial (Fin 6) k
  let a : P := X 0
  let I : Ideal P := Ideal.span {pluckerRel k}
  let L := Localization.Away a
  let J : Ideal L := I.map (algebraMap P L)
  let q : P →ₐ[k] L ⧸ J := (Ideal.Quotient.mkₐ k J).comp (IsScalarTower.toAlgHom k P L)
  let s : L ⧸ J := Ideal.Quotient.mk J (IsLocalization.Away.invSelf (S := L) a)
  have hs : q (X 0) * s = 1 := by
    change Ideal.Quotient.mk J (algebraMap P L a) * s = 1
    rw [show s = _ from rfl, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hr : q (pluckerRel k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp : pluckerRel k ∈ {pluckerRel k})))
  apply le_antisymm
  · intro f hf
    have hf' : pluckerHom k f = 0 := hf
    have hz : q f = 0 := by
      rw [← composeSpecialization k (L ⧸ J) q s hs hr, AlgHom.comp_apply, hf', map_zero]
    have hm : algebraMap P L f ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hz
    obtain ⟨m, hm, hf⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers a) L I f).mp hm
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff m a).mp hm
    exact Ideal.mem_span_singleton.mpr
      (cancelPowers (X_prime (i := (0 : Fin 6))) (notDvdRel k) n f (Ideal.mem_span_singleton.mp hf))
  · apply Ideal.span_le.mpr
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact relZero k
