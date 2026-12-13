import OMAStatements.S_mo_486496
import Mathlib

open OMA.S_mo_486496
open scoped BigOperators

namespace OMA.P_mo_486496

lemma residue {p : ℕ} [NeZero p] (a : ℤ) :
    isQuadResMod a p ↔ IsSquare (a : ZMod p) := by
  simp only [isQuadResMod, IsSquare, ← Int.dvd_iff_emod_eq_zero,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_eq_zero]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.val, hx.symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x.val, x.val_lt⟩, by simpa using hx.symm⟩

lemma oneModFour (p : ℕ) [Fact p.Prime] (h : p ≠ 2) :
    isQuadResMod (-1) p ↔ p % 4 = 1 := by
  have ho := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : p.Prime)).mpr h
  rw [residue, Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff]
  omega

lemma modFour (L : List ℕ) (h : ∀ p ∈ L, Nat.Prime p ∧ p ≠ 2) :
    (L.filter (fun p => p % 4 == 1)).length = omegaQuad (-1) L - omegaQ L ∧
    (L.filter (fun p => p % 4 == 3)).length = 2 * omegaQ L - omegaQuad (-1) L := by
  induction L with
  | nil => simp [omegaQuad, omegaQ]
  | cons p L ih =>
    have hp := h p (by simp)
    letI : Fact p.Prime := ⟨hp.1⟩
    have ho := (Nat.Prime.mod_two_eq_one_iff_ne_two hp.1).mpr hp.2
    obtain ⟨h1, h3⟩ := ih (fun q hq => h q (by simp [hq]))
    have hb : omegaQ L ≤ omegaQuad (-1) L ∧ omegaQuad (-1) L ≤ 2 * omegaQ L := by
      clear h h1 h3 ih
      induction L with
      | nil => simp [omegaQ, omegaQuad]
      | cons q L ih =>
        simp only [omegaQ, omegaQuad, List.length_cons, List.map_cons, List.sum_cons,
          quadSplitCount] at *
        split <;> omega
    have hc : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hc with hc | hc <;>
      simp only [omegaQ, omegaQuad, List.length_cons, List.map_cons, List.sum_cons,
        List.filter_cons, quadSplitCount, oneModFour p hp.2, hc] at * <;>
      simp at * <;> omega

lemma modEight (L : List ℕ) (h : ∀ p ∈ L, Nat.Prime p ∧ p ≠ 2) :
    (2 : ℤ) * ((L.filter (fun p => p % 8 == 1)).length : ℤ) =
      (omegaQuad (-1) L : ℤ) + (omegaQuad 2 L : ℤ) + (omegaQuad (-2) L : ℤ) - 4 * (omegaQ L : ℤ) ∧
    (2 : ℤ) * ((L.filter (fun p => p % 8 == 3)).length : ℤ) =
      2 * (omegaQ L : ℤ) - (omegaQuad (-1) L : ℤ) - (omegaQuad 2 L : ℤ) + (omegaQuad (-2) L : ℤ) ∧
    (2 : ℤ) * ((L.filter (fun p => p % 8 == 5)).length : ℤ) =
      2 * (omegaQ L : ℤ) + (omegaQuad (-1) L : ℤ) - (omegaQuad 2 L : ℤ) - (omegaQuad (-2) L : ℤ) ∧
    (2 : ℤ) * ((L.filter (fun p => p % 8 == 7)).length : ℤ) =
      2 * (omegaQ L : ℤ) - (omegaQuad (-1) L : ℤ) + (omegaQuad 2 L : ℤ) - (omegaQuad (-2) L : ℤ) := by
  induction L with
  | nil => simp [omegaQ, omegaQuad]
  | cons p L ih =>
    have hp := h p (by simp)
    letI : Fact p.Prime := ⟨hp.1⟩
    have ho := (Nat.Prime.mod_two_eq_one_iff_ne_two hp.1).mpr hp.2
    have h2 : isQuadResMod 2 p ↔ p % 8 = 1 ∨ p % 8 = 7 := by
      rw [residue, Int.cast_ofNat, ZMod.exists_sq_eq_two_iff hp.2]
    have hn : isQuadResMod (-2) p ↔ p % 8 = 1 ∨ p % 8 = 3 := by
      rw [residue, Int.cast_neg, Int.cast_ofNat, ZMod.exists_sq_eq_neg_two_iff hp.2]
    obtain ⟨e1,e3,e5,e7⟩ := ih (fun q hq => h q (by simp [hq]))
    have hc : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases hc with hc | hc | hc | hc <;>
      have h4 : p % 4 = (p % 8) % 4 := by omega
    all_goals
      simp [omegaQ, omegaQuad, List.filter_cons, quadSplitCount, oneModFour p hp.2,
        h2, hn, h4, hc] at e1 e3 e5 e7 ⊢
      omega

lemma sign_eq (p : ℕ) [Fact p.Prime] (a : ℤ) (ha : (a : ZMod p) ≠ 0) :
    quadCharSign a p = legendreSym p a := by
  by_cases h : isQuadResMod a p
  · rw [quadCharSign, if_pos h, (legendreSym.eq_one_iff p ha).mpr ((residue a).mp h)]
  · rw [quadCharSign, if_neg h, (legendreSym.eq_neg_one_iff p).mpr (fun hh => h ((residue a).mpr hh))]

lemma signed (a : ℤ) (p : ℕ) : 2 * (quadSplitCount a p : ℤ) - 3 = quadCharSign a p := by
  by_cases h : isQuadResMod a p <;> simp [quadSplitCount, quadCharSign, h]

lemma walshPoint (k : ℕ) (d e : Fin k → ℤ) (p : ℕ) [Fact p.Prime]
    (he : ∀ j, e j = 1 ∨ e j = -1) (hd : ∀ j, ¬ ((p : ℤ) ∣ d j)) :
    (if ∀ j, quadCharSign (d j) p = e j then (2 : ℤ) ^ k else 0) =
      ∑ S : Finset (Fin k), (∏ j ∈ S, e j) * quadCharSign (∏ j ∈ S, d j) p := by
  classical
  have nz (j : Fin k) : (d j : ZMod p) ≠ 0 := fun h => hd j ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have pm (S : Finset (Fin k)) :
      quadCharSign (∏ j ∈ S, d j) p = ∏ j ∈ S, quadCharSign (d j) p := by
    rw [sign_eq p _ (by push_cast; exact Finset.prod_ne_zero_iff.mpr fun j _ => nz j)]
    simp_rw [sign_eq p (d _) (nz _)]
    exact map_prod (legendreSym.hom p) d S
  simp_rw [pm, ← Finset.prod_mul_distrib]
  have hu : (Finset.univ : Finset (Finset (Fin k))) = (Finset.univ : Finset (Fin k)).powerset := by
    ext S
    simp
  rw [hu, ← Finset.prod_one_add]
  have term (j : Fin k) : 1 + e j * quadCharSign (d j) p =
      if quadCharSign (d j) p = e j then 2 else 0 := by
    rcases he j with hj | hj <;> by_cases hs : isQuadResMod (d j) p <;> simp [hj, quadCharSign, hs]
  simp_rw [term]
  split_ifs with h
  · simp [h]
  · push_neg at h
    obtain ⟨j, hj⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)).symm

lemma walsh (k : ℕ) (d e : Fin k → ℤ) (L : List ℕ)
    (he : ∀ j, e j = 1 ∨ e j = -1)
    (hd : ∀ p ∈ L, Nat.Prime p ∧ ∀ j, ¬ ((p : ℤ) ∣ d j)) :
    (2 : ℤ) ^ k * ((L.filter (fun p => decide (∀ j, quadCharSign (d j) p = e j))).length : ℤ) =
      ∑ S : Finset (Fin k), (∏ j ∈ S, e j) *
        (2 * (omegaQuad (∏ j ∈ S, d j) L : ℤ) - 3 * (omegaQ L : ℤ)) := by
  induction L with
  | nil => simp [omegaQuad, omegaQ]
  | cons p L ih =>
    obtain ⟨hp, hp'⟩ := hd p (by simp)
    letI : Fact p.Prime := ⟨hp⟩
    specialize ih (fun q hq => hd q (by simp [hq]))
    have step (S : Finset (Fin k)) :
        2 * (omegaQuad (∏ j ∈ S, d j) (p :: L) : ℤ) - 3 * (omegaQ (p :: L) : ℤ) =
          quadCharSign (∏ j ∈ S, d j) p +
            (2 * (omegaQuad (∏ j ∈ S, d j) L : ℤ) - 3 * (omegaQ L : ℤ)) := by
      simp only [omegaQuad, omegaQ, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      rw [← signed (∏ j ∈ S, d j) p]
      ring
    have hpoint := walshPoint k d e p he hp'
    simp_rw [step, mul_add, Finset.sum_add_distrib, ← hpoint, ← ih]
    by_cases h : ∀ j, quadCharSign (d j) p = e j <;>
      simp [List.filter_cons, h, mul_add, add_comm]

lemma reciprocity (p l : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hl : Nat.Prime l) (hl2 : l ≠ 2) (hpl : p ≠ l) :
    quadSplitCount (primeDisc l) p = 2 ↔ isQuadResMod (p : ℤ) l := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact l.Prime := ⟨hl⟩
  have hp' : ((l : ℤ) : ZMod p) ≠ 0 := by exact_mod_cast ZMod.prime_ne_zero p l hpl
  have hl' : ((p : ℤ) : ZMod l) ≠ 0 := by exact_mod_cast ZMod.prime_ne_zero l p hpl.symm
  have hd : (primeDisc l : ZMod p) ≠ 0 := by
    unfold primeDisc
    push_cast
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (by simpa using hp')
  have hr : legendreSym p (primeDisc l) = legendreSym l (p : ℤ) := by
    rw [primeDisc, legendreSym.mul, show legendreSym p ((-1) ^ (l / 2)) =
      legendreSym p (-1) ^ (l / 2) from map_pow (legendreSym.hom p) _ _,
      legendreSym.at_neg_one hp2, ZMod.χ₄_eq_neg_one_pow ((Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2),
      ← pow_mul, ← legendreSym.quadratic_reciprocity' hp2 hl2]
  have hsplit : quadSplitCount (primeDisc l) p = 2 ↔ isQuadResMod (primeDisc l) p := by
    by_cases h : isQuadResMod (primeDisc l) p <;> simp [quadSplitCount, h]
  rw [hsplit, residue, residue, ← legendreSym.eq_one_iff p hd, ← legendreSym.eq_one_iff l hl', hr]

lemma crtLift {p q : ℕ} (h : p.Coprime q) (u : ZMod p) (v : ZMod q) :
    ∃ a : ℤ, (a : ZMod p) = u ∧ (a : ZMod q) = v := by
  let f := ZMod.chineseRemainder h
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (f.symm (u,v))
  have hh : f (a : ZMod (p * q)) = (u,v) := by rw [ha, RingEquiv.apply_symm_apply]
  rw [map_intCast] at hh
  exact ⟨a, congrArg Prod.fst hh, congrArg Prod.snd hh⟩

lemma dvdPair {p q : ℕ} (h : p.Coprime q) (a : ℤ) :
    ((p * q : ℕ) : ℤ) ∣ a ↔ (a : ZMod p) = 0 ∧ (a : ZMod q) = 0 := by
  let f := ZMod.chineseRemainder h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← f.injective.eq_iff, map_intCast, map_zero]
  exact Prod.ext_iff

lemma gcdPair {p q : ℕ} {a : ℤ} (hq : q.Prime) (hp : (p : ℤ) ∣ a) (hn : ¬ (q : ℤ) ∣ a) :
    Int.gcd a ((p * q : ℕ) : ℤ) = p := by
  obtain ⟨b, rfl⟩ := hp
  have hb : ¬ q ∣ b.natAbs := by
    intro hb
    have hb' : (q : ℤ) ∣ b := Int.natAbs_dvd_natAbs.mp (by simpa using hb)
    exact hn (dvd_mul_of_dvd_right hb' _)
  have hc := (hq.coprime_iff_not_dvd.mpr hb).symm
  simp [Int.gcd, Int.natAbs_mul, Nat.gcd_mul_left, hc.gcd_eq_one]

lemma separate (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hpq : p ≠ q) :
    (∃ d : ℤ, ¬ ((p : ℤ) ∣ d) ∧ ¬ ((q : ℤ) ∣ d) ∧ omegaQuad d [p, q] = 3) ∧
    (∀ a : ℤ, ¬ ((p : ℤ) ∣ a) → ¬ ((q : ℤ) ∣ a) → omegaQuad a [p, q] = 4 →
      ∃ x y : ℤ, ((p * q : ℕ) : ℤ) ∣ (x * x - a) ∧ ((p * q : ℕ) : ℤ) ∣ (y * y - a) ∧
        ¬ (((p * q : ℕ) : ℤ) ∣ (x - y)) ∧ ¬ (((p * q : ℕ) : ℤ) ∣ (x + y)) ∧
        Int.gcd (x - y) ((p * q : ℕ) : ℤ) = p ∧ Int.gcd (x + y) ((p * q : ℕ) : ℤ) = q) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  have hc := (Nat.coprime_primes hp hq).mpr hpq
  have hqchar : ringChar (ZMod q) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  constructor
  · obtain ⟨v, hv⟩ := FiniteField.exists_nonsquare hqchar
    obtain ⟨d, dp, dq⟩ := crtLift hc 1 v
    refine ⟨d, ?_, ?_, ?_⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, dp]; exact one_ne_zero
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, dq]; exact fun h => hv (h.symm ▸ IsSquare.zero)
    · simp [omegaQuad, quadSplitCount, residue, dp, dq, hv]
  · intro a ha hb hh
    have hs : isQuadResMod a p ∧ isQuadResMod a q := by
      by_cases h₁ : isQuadResMod a p <;> by_cases h₂ : isQuadResMod a q <;>
        simp_all [omegaQuad, quadSplitCount]
    obtain ⟨u, hu⟩ := (residue a).mp hs.1
    obtain ⟨v, hv⟩ := (residue a).mp hs.2
    obtain ⟨x, xp, xq⟩ := crtLift hc u v
    obtain ⟨y, yp, yq⟩ := crtLift hc u (-v)
    have nzu : u ≠ 0 := by
      intro hz
      exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [hu, hz]))
    have nzv : v ≠ 0 := by
      intro hz
      exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [hv, hz]))
    have twice {r : ℕ} [Fact r.Prime] (hr : r ≠ 2) (z : ZMod r) (hz : z ≠ 0) : z + z ≠ 0 := by
      rw [← two_mul]
      exact mul_ne_zero (by exact_mod_cast ZMod.prime_ne_zero r 2 hr) hz
    have hsub : ¬ ((q : ℤ) ∣ (x - y)) := by
      simpa [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, xq, yq, sub_neg_eq_add] using twice hq2 v nzv
    have hadd : ¬ ((p : ℤ) ∣ (x + y)) := by
      simpa [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, xp, yp] using twice hp2 u nzu
    refine ⟨x, y, ?_, ?_, ?_, ?_, gcdPair hq ?_ hsub, ?_⟩
    · rw [dvdPair hc]
      simp [Int.cast_sub, Int.cast_mul, xp, xq, hu, hv]
    · rw [dvdPair hc]
      simp [Int.cast_sub, Int.cast_mul, yp, yq, hu, hv]
    · exact fun h => hsub (dvd_trans (by push_cast; exact dvd_mul_left _ _) h)
    · exact fun h => hadd (dvd_trans (by push_cast; exact dvd_mul_right _ _) h)
    · simp [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, xp, yp]
    · rw [Nat.mul_comm]
      exact gcdPair hp (by simp [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, xq, yq]) hadd

end OMA.P_mo_486496

open OMA.P_mo_486496

theorem OMA.solution : type_of% @OMA.S_mo_486496.main := by
  exact ⟨modFour, modEight, ⟨walsh, reciprocity⟩, separate⟩
