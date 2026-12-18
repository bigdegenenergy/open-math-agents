import OMAStatements.S_mo_102531
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.Tactic

open OMA.S_mo_102531
open Polynomial

namespace OMA.P_mo_102531

theorem two_index {G : Type*} [Group G] (H : Subgroup G) (a : G)
    (ha : a ∉ H) (cover : ∀ b, b * a ∈ H ∨ b ∈ H) : H.index = 2 := by
  rcases (Nat.dvd_prime Nat.prime_two).mp (H.index_dvd_two_iff.mpr ⟨a, cover⟩) with h | h
  · exact (ha (by simp [Subgroup.index_eq_one.mp h])).elim
  · exact h

def minusPoint {k R : Type} [Field k] [CommRing R] [Algebra k[X] R] (d : k[X]) :
    NormTorus d R := ⟨-1, 0, by simp⟩

theorem minus_mul {k R : Type} [Field k] [CommRing R] [Algebra k[X] R] (d : k[X])
    (b : NormTorus d R) : (b * minusPoint d).x = -b.x := by
  change b.x * (-1) + algebraMap k[X] R d * b.y * 0 = -b.x
  simp

theorem minus_sq {k R : Type} [Field k] [CommRing R] [Algebra k[X] R] (d : k[X]) :
    (minusPoint d : NormTorus d R) * minusPoint d = 1 := by
  change (⟨(-1) * (-1) + algebraMap k[X] R d * 0 * 0, (-1) * 0 + 0 * (-1), _⟩ :
    NormTorus d R) = ⟨1, 0, _⟩
  congr 1 <;> simp

theorem minus_not_mem {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (d : k[X])
    (p : Ideal k[X]) [p.IsPrime]
    (hd : algebraMap k[X] (Localization.AtPrime p) d ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime p)) :
    minusPoint d ∉ localIdentityComponent d p hd := by
  intro h
  change (-1 : Localization.AtPrime p) - 1 ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p) at h
  have hu : IsUnit (algebraMap k[X] (Localization.AtPrime p) (C (-(2 : k)))) :=
    (IsUnit.mk0 _ (neg_ne_zero.mpr h2)).map ((algebraMap k[X] (Localization.AtPrime p)).comp C)
  have he : algebraMap k[X] (Localization.AtPrime p) (C (-(2 : k))) =
      (-1 : Localization.AtPrime p) - 1 := by
    rw [map_neg, map_ofNat, map_neg, map_ofNat]
    ring
  exact (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime p)).ne_top
    ((IsLocalRing.maximalIdeal _).eq_top_of_isUnit_mem h (he ▸ hu))

theorem local_index {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (d : k[X])
    (p : Ideal k[X]) [p.IsPrime]
    (hd : algebraMap k[X] (Localization.AtPrime p) d ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime p)) :
    (localIdentityComponent d p hd).index = 2 := by
  apply two_index _ (minusPoint d) (minus_not_mem h2 d p hd)
  intro b
  let m := IsLocalRing.maximalIdeal (Localization.AtPrime p)
  have h : (b.x - 1) * (b.x + 1) ∈ m := by
    convert m.mul_mem_right (b.y ^ 2) hd using 1
    linear_combination b.norm_eq_one
  rcases (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime p)).isPrime.mem_or_mem h with hp | hn
  · exact Or.inr hp
  · refine Or.inl ?_
    change (b * minusPoint d).x - 1 ∈ m
    rw [minus_mul, show -b.x - 1 = -(b.x + 1) by ring]
    exact m.neg_mem hn

theorem integral_coordinate {k : Type} [Field k] (z : FractionRing k[X])
    (h : ∀ (p : Ideal k[X]) [p.IsPrime], p ≠ ⊥ →
      ∃ w : Localization.AtPrime p, atPrimeToFrac p w = z) :
    ∃ a : k[X], algebraMap k[X] (FractionRing k[X]) a = z := by
  let f := algebraMap k[X] (FractionRing k[X])
  let I : Ideal k[X] :=
    { carrier := {s | ∃ a, f a = z * f s}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro s t ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, by simp [map_add, ha, hb, mul_add]⟩
      smul_mem' := by
        rintro s t ⟨a, ha⟩
        exact ⟨s * a, by simp [smul_eq_mul, map_mul, ha, mul_left_comm]⟩ }
  have step (p : Ideal k[X]) [p.IsPrime] (w : Localization.AtPrime p)
      (hw : atPrimeToFrac p w = z) : ∃ s ∈ I, s ∉ p := by
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl w
    have e := congrArg (atPrimeToFrac p) (IsLocalization.mk'_spec (Localization.AtPrime p) a s)
    rw [map_mul, hw, AlgHom.commutes, AlgHom.commutes] at e
    exact ⟨s, ⟨a, e.symm⟩, s.property⟩
  have hit (p : Ideal k[X]) [p.IsPrime] : ∃ s ∈ I, s ∉ p := by
    by_cases hp : p = ⊥
    · obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors k[X]) z
      exact ⟨s, ⟨a, (IsLocalization.mk'_spec _ a s).symm⟩,
        by simpa [hp] using nonZeroDivisors.ne_zero s.property⟩
    · obtain ⟨w, hw⟩ := h p hp
      exact step p w hw
  have ht : I = ⊤ := by
    by_contra hn
    obtain ⟨p, hm, hle⟩ := Ideal.ne_top_iff_exists_maximal.mp hn
    letI : p.IsPrime := hm.isPrime
    obtain ⟨s, hs, hsp⟩ := hit p
    exact hsp (hle hs)
  obtain ⟨a, ha⟩ : ∃ a, f a = z * f 1 := show (1 : k[X]) ∈ I by simp [ht]
  exact ⟨a, by simpa using ha⟩

theorem glue {k : Type} [Field k] (d : k[X]) (z : NormTorus d (FractionRing k[X]))
    (h : ∀ (p : Ideal k[X]) [p.IsPrime], p ≠ ⊥ →
      ∃ w : NormTorus d (Localization.AtPrime p), NormTorus.map (atPrimeToFrac p) w = z) :
    ∃ a : NormTorus d k[X], NormTorus.map (Algebra.ofId k[X] (FractionRing k[X])) a = z := by
  obtain ⟨x, hx⟩ := integral_coordinate z.x (by
    intro p _ hp
    obtain ⟨w, hw⟩ := h p hp
    exact ⟨w.x, congrArg NormTorus.x hw⟩)
  obtain ⟨y, hy⟩ := integral_coordinate z.y (by
    intro p _ hp
    obtain ⟨w, hw⟩ := h p hp
    exact ⟨w.y, congrArg NormTorus.y hw⟩)
  have hn : x ^ 2 - algebraMap k[X] k[X] d * y ^ 2 = 1 := by
    apply IsFractionRing.injective k[X] (FractionRing k[X])
    simpa [map_sub, map_pow, map_mul, hx, hy] using z.norm_eq_one
  cases z with
  | mk zx zy hz =>
    refine ⟨⟨x, y, hn⟩, ?_⟩
    change (⟨_, _, _⟩ : NormTorus d (FractionRing k[X])) = ⟨zx, zy, hz⟩
    congr 1

theorem global_points {k : Type} [Field k] (c : k) (hc : ¬ IsSquare c)
    (a : NormTorus (C c * X * (X - 1)) k[X]) : a = 1 ∨ a = minusPoint _ := by
  have hc0 : c ≠ 0 := fun h => hc (h ▸ IsSquare.zero)
  have hm : Monic (X - 1 : k[X]) := by simpa using monic_X_sub_C (1 : k)
  have ha : a.x ^ 2 = 1 + C c * X * (X - 1) * a.y ^ 2 := by
    simpa [add_comm] using sub_eq_iff_eq_add.mp a.norm_eq_one
  have hy : a.y = 0 := by
    by_contra hy
    have hd : 0 < degree (C c * X * (X - 1) * a.y ^ 2) := by
      apply natDegree_pos_iff_degree_pos.mp
      rw [natDegree_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc0) X_ne_zero) hm.ne_zero)
        (pow_ne_zero _ hy), natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc0) X_ne_zero) hm.ne_zero,
        natDegree_mul (C_ne_zero.mpr hc0) X_ne_zero]
      simp
    have hl := congrArg leadingCoeff ha
    rw [leadingCoeff_add_of_degree_lt (by simpa using hd), leadingCoeff_pow,
      leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X,
      hm.leadingCoeff, mul_one, mul_one, leadingCoeff_pow] at hl
    apply hc
    have hly : a.y.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hy
    refine ⟨a.x.leadingCoeff / a.y.leadingCoeff, ?_⟩
    rw [← pow_two, div_pow, eq_comm, div_eq_iff (pow_ne_zero _ hly)]
    exact hl
  have hx : a.x = 1 ∨ a.x = -1 := by simpa [hy] using ha
  cases a
  rcases hx with hx | hx
  · exact Or.inl (by cases hx; cases hy; rfl)
  · exact Or.inr (by cases hx; cases hy; rfl)

theorem localized_mem {k : Type} [Field k] (p : Ideal k[X]) [p.IsPrime]
    (d : k[X]) (h : d ∈ p) :
    algebraMap k[X] (Localization.AtPrime p) d ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime p) :=
  (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p d).mpr h

end OMA.P_mo_102531

open OMA.P_mo_102531

theorem OMA.solution : type_of% @OMA.S_mo_102531.main := by
  constructor
  · intro G _ ι _ L _ φ H _
    let f : G →* (∀ i, L i ⧸ H i) :=
      { toFun := fun g i => QuotientGroup.mk' (H i) (φ i g)
        map_one' := by ext i; simp
        map_mul' := by intro a b; ext i; simp }
    have hk : f.ker = ⨅ i, (H i).comap (φ i) := by
      ext g
      rw [MonoidHom.mem_ker, Subgroup.mem_iInf]
      exact funext_iff.trans (forall_congr' fun i => QuotientGroup.eq_one_iff (φ i g))
    rw [← hk, Subgroup.index_ker]
    change Nat.card f.range ∣ ∏ i, Nat.card (L i ⧸ H i)
    rw [← Nat.card_pi]
    exact Subgroup.card_dvd_of_injective f.range.subtype Subtype.val_injective
  · intro k _ _ h2
    have hchar : ringChar k ≠ 2 := by
      intro he
      apply h2
      simpa only [he, Nat.cast_ofNat] using (ringChar.Nat.cast_ringChar (R := k))
    obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare hchar
    refine ⟨c, fun h => hc (h ▸ IsSquare.zero), ?_⟩
    let d : k[X] := C c * X * (X - 1)
    have e0 : primeAtZero k = RingHom.ker (evalRingHom (0 : k)) := by
      simp [primeAtZero, ker_evalRingHom]
    have e1 : primeAtOne k = RingHom.ker (evalRingHom (1 : k)) := by
      simp [primeAtOne, ker_evalRingHom]
    letI hp0 : (primeAtZero k).IsPrime := by
      rw [e0]
      exact RingHom.ker_isPrime (evalRingHom (0 : k))
    letI hp1 : (primeAtOne k).IsPrime := by
      rw [e1]
      exact RingHom.ker_isPrime (evalRingHom (1 : k))
    have hd0 := localized_mem (primeAtZero k) d (by simp [e0, d, RingHom.mem_ker])
    have hd1 := localized_mem (primeAtOne k) d (by simp [e1, d, RingHom.mem_ker])
    refine ⟨hp0, hp1, hd0, hd1, ?_, glue d, ?_⟩
    · intro he
      have hx : (X : k[X]) ∈ primeAtOne k := he ▸ Ideal.subset_span (Set.mem_singleton _)
      simpa [e1, RingHom.mem_ker] using hx
    dsimp only
    rw [local_index h2, local_index h2]
    let H := (localIdentityComponent d (primeAtZero k) hd0).comap
        (NormTorus.map (Algebra.ofId k[X] (Localization.AtPrime (primeAtZero k)))) ⊓
      (localIdentityComponent d (primeAtOne k) hd1).comap
        (NormTorus.map (Algebra.ofId k[X] (Localization.AtPrime (primeAtOne k))))
    have hm : minusPoint d ∉ H := by
      intro h
      apply minus_not_mem h2 d (primeAtZero k) hd0
      have h0 := (Subgroup.mem_inf.mp h).1
      let R := Localization.AtPrime (primeAtZero k)
      let f := Algebra.ofId k[X] R
      change NormTorus.map f (minusPoint d) ∈ localIdentityComponent d (primeAtZero k) hd0 at h0
      have he : NormTorus.map f (minusPoint d) = (minusPoint d : NormTorus d R) := by
        change (⟨f (-1), f 0, _⟩ : NormTorus d R) = ⟨-1, 0, _⟩
        congr 1 <;> simp
      exact he ▸ h0
    have hH : H.index = 2 := by
      apply two_index H (minusPoint d) hm
      intro b
      rcases global_points c hc b with hb | hb
      · exact Or.inr (hb.symm ▸ H.one_mem)
      · exact Or.inl (by rw [hb, minus_sq]; exact H.one_mem)
    exact ⟨rfl, rfl, hH, by rw [show _ = 2 from hH]; decide⟩
