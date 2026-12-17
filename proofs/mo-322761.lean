import OMAStatements.S_mo_322761
import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.PrimePow

open OMA.S_mo_322761

namespace OMA.P_mo_322761

/-! ### Section 1: Discriminant predicate and projection -/

abbrev isDisc (D : ℤ) : Prop := D % 4 = 0 ∨ D % 4 = 1

def proj (c : ℤ → ℚ) (D : ℤ) : ℚ :=
  if isDisc D then c D else 0

lemma isDisc_mul_sq (m : ℕ) {D : ℤ} (hD : isDisc D) : isDisc ((m : ℤ) ^ 2 * D) := by
  have hm : ((m : ℤ) ^ 2) % 4 = 0 ∨ ((m : ℤ) ^ 2) % 4 = 1 := by
    have h := Int.emod_nonneg (m : ℤ) (by norm_num : (4 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (m : ℤ) (by norm_num : (0 : ℤ) < 4)
    have hsq : ((m : ℤ) ^ 2) % 4 = (((m : ℤ) % 4) ^ 2) % 4 := by
      rw [sq, sq, Int.mul_emod]
    have hm4 : (m : ℤ) % 4 = 0 ∨ (m : ℤ) % 4 = 1 ∨ (m : ℤ) % 4 = 2 ∨ (m : ℤ) % 4 = 3 := by omega
    rw [hsq]
    rcases hm4 with hm4 | hm4 | hm4 | hm4 <;> simp [hm4]
  have hmul : ((m : ℤ) ^ 2 * D) % 4 = (((m : ℤ) ^ 2 % 4) * (D % 4)) % 4 := Int.mul_emod _ _ _
  rw [isDisc, hmul]
  rcases hm with hm | hm <;> rcases hD with hD | hD <;> simp [hm, hD]

lemma odd_sq_mod_four {q : ℕ} (hq : q % 2 = 1) : ((q : ℤ) ^ 2) % 4 = 1 := by
  have h : (q : ℤ) % 4 = 1 ∨ (q : ℤ) % 4 = 3 := by omega
  have hsq : ((q : ℤ) ^ 2) % 4 = (((q : ℤ) % 4) ^ 2) % 4 := by
    rw [sq, sq, Int.mul_emod]
  rw [hsq]
  rcases h with h | h <;> simp [h]

lemma isDisc_mul_odd_sq_iff {q : ℕ} (hq : q % 2 = 1) (D : ℤ) :
    isDisc ((q : ℤ) ^ 2 * D) ↔ isDisc D := by
  have hq4 := odd_sq_mod_four hq
  have hmul : ((q : ℤ) ^ 2 * D) % 4 = D % 4 := by
    rw [Int.mul_emod, hq4, one_mul, Int.emod_emod]
  simp [isDisc, hmul]

lemma isDisc_div_odd_sq {p : ℕ} (hp : p % 2 = 1) {D : ℤ} (hD : isDisc D)
    (hd : (p : ℤ) ^ 2 ∣ D) : isDisc (D / (p : ℤ) ^ 2) := by
  rw [← isDisc_mul_odd_sq_iff hp, Int.mul_ediv_cancel' hd]
  exact hD

lemma proj_eq_of_isDisc (c : ℤ → ℚ) {D : ℤ} (hD : isDisc D) : proj c D = c D := by
  simp [proj, hD]

lemma proj_eq_zero_of_not_isDisc (c : ℤ → ℚ) {D : ℤ} (hD : ¬ isDisc D) : proj c D = 0 := by
  simp [proj, hD]

lemma proj_idem (c : ℤ → ℚ) : proj (proj c) = proj c := by
  funext D
  by_cases hD : isDisc D <;> simp [proj, hD]

lemma proj_add (c₁ c₂ : ℤ → ℚ) (D : ℤ) :
    proj (fun x => c₁ x + c₂ x) D = proj c₁ D + proj c₂ D := by
  by_cases hD : isDisc D <;> simp [proj, hD]

lemma proj_smul (a : ℚ) (c : ℤ → ℚ) (D : ℤ) :
    proj (fun x => a * c x) D = a * proj c D := by
  by_cases hD : isDisc D <;> simp [proj, hD]

lemma heckePrime_proj (k p : ℕ) (c : ℤ → ℚ) (D : ℤ) :
    heckePrime k p (proj c) D = heckePrime k p c D := by
  unfold heckePrime
  by_cases hD : isDisc D
  · simp only [hD, ↓reduceIte, proj]
    have h1 : isDisc ((p : ℤ) ^ 2 * D) := isDisc_mul_sq p hD
    simp only [h1, ↓reduceIte]
    split_ifs with h2 h3
    · rfl
    · exfalso; exact h3 h2.2
    · rfl
  · simp only [hD, ↓reduceIte]

lemma proj_heckePrime (k p : ℕ) (c : ℤ → ℚ) (D : ℤ) :
    proj (heckePrime k p c) D = heckePrime k p c D := by
  by_cases hD : isDisc D
  · simp [proj, hD]
  · simp only [proj, heckePrime, hD, ↓reduceIte]

lemma heckePrime_add (k p : ℕ) (c₁ c₂ : ℤ → ℚ) (D : ℤ) :
    heckePrime k p (fun x => c₁ x + c₂ x) D = heckePrime k p c₁ D + heckePrime k p c₂ D := by
  unfold heckePrime
  by_cases hD : isDisc D
  · simp only [hD, ↓reduceIte]
    split_ifs <;> ring
  · simp only [hD, ↓reduceIte]; ring

lemma heckePrime_smul (k p : ℕ) (a : ℚ) (c : ℤ → ℚ) (D : ℤ) :
    heckePrime k p (fun x => a * c x) D = a * heckePrime k p c D := by
  unfold heckePrime
  by_cases hD : isDisc D
  · simp only [hD, ↓reduceIte]
    split_ifs <;> ring
  · simp only [hD, ↓reduceIte]; ring

lemma heckePrimePow_proj (k p a : ℕ) (c : ℤ → ℚ) :
    heckePrimePow k p a (proj c) = heckePrimePow k p a c := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    match a with
    | 0 =>
      funext D
      simp only [heckePrimePow]
      exact congrFun (proj_idem c) D
    | 1 =>
      funext D
      exact heckePrime_proj k p c D
    | a + 2 =>
      funext D
      simp only [heckePrimePow]
      rw [ih (a + 1) (by omega), ih a (by omega)]

lemma proj_heckePrimePow (k p a : ℕ) (c : ℤ → ℚ) :
    proj (heckePrimePow k p a c) = heckePrimePow k p a c := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    match a with
    | 0 =>
      funext D
      exact congrFun (proj_idem c) D
    | 1 =>
      funext D
      exact proj_heckePrime k p c D
    | a + 2 =>
      funext D
      simp only [heckePrimePow]
      by_cases hD : isDisc D
      · simp [proj, hD]
      · simp only [proj, hD, ↓reduceIte]
        have h1 : heckePrime k p (heckePrimePow k p (a + 1) c) D = 0 := by
          simp only [heckePrime, hD, ↓reduceIte]
        have h2 : heckePrimePow k p a c D = 0 := by
          have := congrFun (ih a (by omega)) D
          simpa [proj, hD] using this.symm
        rw [h1, h2]
        ring

lemma heckePrimePow_add (k p a : ℕ) (c₁ c₂ : ℤ → ℚ) :
    heckePrimePow k p a (fun x => c₁ x + c₂ x) =
      fun x => heckePrimePow k p a c₁ x + heckePrimePow k p a c₂ x := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    match a with
    | 0 =>
      funext D
      exact proj_add c₁ c₂ D
    | 1 =>
      funext D
      exact heckePrime_add k p c₁ c₂ D
    | a + 2 =>
      funext D
      simp only [heckePrimePow]
      rw [ih (a + 1) (by omega), ih a (by omega), heckePrime_add]
      ring

lemma heckePrimePow_smul (k p a : ℕ) (r : ℚ) (c : ℤ → ℚ) :
    heckePrimePow k p a (fun x => r * c x) = fun x => r * heckePrimePow k p a c x := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    match a with
    | 0 =>
      funext D
      exact proj_smul r c D
    | 1 =>
      funext D
      exact heckePrime_smul k p r c D
    | a + 2 =>
      funext D
      simp only [heckePrimePow]
      rw [ih (a + 1) (by omega), ih a (by omega), heckePrime_smul]
      ring

lemma heckeOp_add (k n : ℕ) (c₁ c₂ : ℤ → ℚ) :
    heckeOp k n (fun x => c₁ x + c₂ x) = fun x => heckeOp k n c₁ x + heckeOp k n c₂ x := by
  unfold heckeOp
  have hgen : ∀ (L : List ℕ) (f₁ f₂ : ℤ → ℚ),
      L.foldl (fun acc p => heckePrimePow k p (n.factorization p) acc) (fun x => f₁ x + f₂ x) =
        fun x => L.foldl (fun acc p => heckePrimePow k p (n.factorization p) acc) f₁ x +
          L.foldl (fun acc p => heckePrimePow k p (n.factorization p) acc) f₂ x := by
    intro L
    induction L with
    | nil => intro f₁ f₂; rfl
    | cons p ps ih =>
      intro f₁ f₂
      simp only [List.foldl_cons]
      rw [heckePrimePow_add]
      exact ih _ _
  have hinit : (fun D => if D % 4 = 0 ∨ D % 4 = 1 then c₁ D + c₂ D else 0) =
      (fun D => (if D % 4 = 0 ∨ D % 4 = 1 then c₁ D else 0) +
        (if D % 4 = 0 ∨ D % 4 = 1 then c₂ D else 0)) := by
    funext D
    exact proj_add c₁ c₂ D
  rw [hinit]
  exact hgen _ _ _

lemma heckeOp_smul (k n : ℕ) (r : ℚ) (c : ℤ → ℚ) :
    heckeOp k n (fun x => r * c x) = fun x => r * heckeOp k n c x := by
  unfold heckeOp
  have hgen : ∀ (L : List ℕ) (f : ℤ → ℚ),
      L.foldl (fun acc p => heckePrimePow k p (n.factorization p) acc) (fun x => r * f x) =
        fun x => r * L.foldl (fun acc p => heckePrimePow k p (n.factorization p) acc) f x := by
    intro L
    induction L with
    | nil => intro f; rfl
    | cons p ps ih =>
      intro f
      simp only [List.foldl_cons]
      rw [heckePrimePow_smul]
      exact ih _
  have hinit : (fun D => if D % 4 = 0 ∨ D % 4 = 1 then r * c D else 0) =
      (fun D => r * (if D % 4 = 0 ∨ D % 4 = 1 then c D else 0)) := by
    funext D
    exact proj_smul r c D
  rw [hinit]
  exact hgen _ _

lemma heckeOp_zero (k n : ℕ) : heckeOp k n (fun _ => 0) = fun _ => 0 := by
  have h := heckeOp_smul k n 0 (fun _ => 0)
  simpa using h

lemma heckeOp_sum {ι : Type*} (k n : ℕ) (s : Finset ι) (f : ι → ℤ → ℚ) (D : ℤ) :
    heckeOp k n (fun x => ∑ i ∈ s, f i x) D = ∑ i ∈ s, heckeOp k n (f i) D := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [heckeOp_zero]
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) =
        (fun x => f a x + ∑ i ∈ s, f i x) := by
      funext x
      exact Finset.sum_insert ha
    rw [hfun, heckeOp_add, Finset.sum_insert ha]
    dsimp only
    rw [ih]

/-! ### Section 2: Kronecker symbol and Hecke algebra relations (C2, C3) -/

lemma odd_sq_mod_eight {q : ℕ} (hq : q % 2 = 1) : ((q : ℤ) ^ 2) % 8 = 1 := by
  have h : (q : ℤ) % 8 = 1 ∨ (q : ℤ) % 8 = 3 ∨ (q : ℤ) % 8 = 5 ∨ (q : ℤ) % 8 = 7 := by omega
  have hsq : ((q : ℤ) ^ 2) % 8 = (((q : ℤ) % 8) ^ 2) % 8 := by
    rw [sq, sq, Int.mul_emod]
  rw [hsq]
  rcases h with h | h | h | h <;> simp [h]

lemma kroneckerPrime_mul_sq_of_coprime {p q : ℕ} (hp : p.Prime) (hcop : Nat.Coprime q p) (D : ℤ) :
    kroneckerPrime ((q : ℤ) ^ 2 * D) p = kroneckerPrime D p := by
  unfold kroneckerPrime
  by_cases hp2 : p = 2
  · subst hp2
    have hqodd : q % 2 = 1 := by
      have := hcop.symm
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two] at this
      omega
    have hq8 := odd_sq_mod_eight hqodd
    have hmod8 : ((q : ℤ) ^ 2 * D) % 8 = D % 8 := by
      rw [Int.mul_emod, hq8, one_mul, Int.emod_emod]
    have hmod2 : ((q : ℤ) ^ 2 * D) % 2 = D % 2 := by
      have : ((q : ℤ) ^ 2) % 2 = 1 := by omega
      rw [Int.mul_emod, this, one_mul, Int.emod_emod]
    simp [hmod2, hmod8]
  · simp only [hp2, ↓reduceIte]
    have : Fact p.Prime := ⟨hp⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym]
    rw [legendreSym.mul]
    have hqne : ((q : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
      exact (hp.coprime_iff_not_dvd.mp hcop.symm)
    rw [legendreSym.sq_one' p hqne, one_mul]

lemma kroneckerPrime_div_sq_of_coprime {p q : ℕ} (hp : p.Prime) (hcop : Nat.Coprime q p)
    {D : ℤ} (hd : (q : ℤ) ^ 2 ∣ D) :
    kroneckerPrime (D / (q : ℤ) ^ 2) p = kroneckerPrime D p := by
  have h := kroneckerPrime_mul_sq_of_coprime hp hcop (D / (q : ℤ) ^ 2)
  rw [Int.mul_ediv_cancel' hd] at h
  exact h.symm

lemma kroneckerPrime_eq_zero_of_dvd {p : ℕ} (hp : p.Prime) {D : ℤ} (hd : (p : ℤ) ∣ D) :
    kroneckerPrime D p = 0 := by
  unfold kroneckerPrime
  by_cases hp2 : p = 2
  · subst hp2
    have h2 : D % 2 = 0 := Int.emod_eq_zero_of_dvd hd
    simp [h2]
  · simp only [hp2, ↓reduceIte]
    have : Fact p.Prime := ⟨hp⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hd

lemma kroneckerPrime_ne_zero_not_dvd {p : ℕ} (hp : p.Prime) {D : ℤ}
    (hne : kroneckerPrime D p ≠ 0) : ¬ ((p : ℤ) ∣ D) := by
  intro hd
  exact hne (kroneckerPrime_eq_zero_of_dvd hp hd)

lemma kroneckerPrime_sq_eq_one {p : ℕ} (hp : p.Prime) {D : ℤ}
    (hne : kroneckerPrime D p ≠ 0) : kroneckerPrime D p * kroneckerPrime D p = 1 := by
  unfold kroneckerPrime at hne ⊢
  by_cases hp2 : p = 2
  · subst hp2
    simp only [↓reduceIte] at hne ⊢
    split_ifs at hne ⊢
    · exact absurd rfl hne
    · norm_num
    · norm_num
  · simp only [hp2, ↓reduceIte] at hne ⊢
    have : Fact p.Prime := ⟨hp⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym] at hne ⊢
    have h0 : (D : ZMod p) ≠ 0 := by
      intro h
      exact hne ((legendreSym.eq_zero_iff p D).mpr h)
    have hsq := legendreSym.sq_one p h0
    simpa [sq] using hsq

lemma heckePrime_comm (k : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (c : ℤ → ℚ) (D : ℤ) :
    heckePrime k p (heckePrime k q c) D = heckePrime k q (heckePrime k p c) D := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop_sq_int : IsCoprime ((p : ℤ) ^ 2) ((q : ℤ) ^ 2) := by
    exact (Nat.isCoprime_iff_coprime.mpr (hcop.pow 2 2))
  by_cases hD : isDisc D
  · have hpD : isDisc ((p : ℤ) ^ 2 * D) := isDisc_mul_sq p hD
    have hqD : isDisc ((q : ℤ) ^ 2 * D) := isDisc_mul_sq q hD
    have hp_dvd_qD : ((p : ℤ) ^ 2 ∣ (q : ℤ) ^ 2 * D) ↔ ((p : ℤ) ^ 2 ∣ D) :=
      ⟨fun h => hcop_sq_int.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩
    have hq_dvd_pD : ((q : ℤ) ^ 2 ∣ (p : ℤ) ^ 2 * D) ↔ ((q : ℤ) ^ 2 ∣ D) :=
      ⟨fun h => hcop_sq_int.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩
    have hp_cond_qD :
        (((p : ℤ) ^ 2 ∣ (q : ℤ) ^ 2 * D) ∧ isDisc (((q : ℤ) ^ 2 * D) / (p : ℤ) ^ 2)) ↔
        (((p : ℤ) ^ 2 ∣ D) ∧ isDisc (D / (p : ℤ) ^ 2)) := by
      constructor
      · rintro ⟨hd, hdisc⟩
        have hd' : (p : ℤ) ^ 2 ∣ D := hp_dvd_qD.mp hd
        refine ⟨hd', ?_⟩
        by_cases hp2 : p = 2
        · subst hp2
          have hqodd : q % 2 = 1 := by
            have := hq.eq_two_or_odd
            rcases this with rfl | hodd
            · exact absurd rfl hpq
            · exact hodd
          rw [Int.mul_ediv_assoc _ hd'] at hdisc
          exact (isDisc_mul_odd_sq_iff hqodd _).mp hdisc
        · have hpodd : p % 2 = 1 := by
            rcases hp.eq_two_or_odd with rfl | hodd
            · exact absurd rfl hp2
            · exact hodd
          exact isDisc_div_odd_sq hpodd hD hd'
      · rintro ⟨hd, hdisc⟩
        refine ⟨hp_dvd_qD.mpr hd, ?_⟩
        rw [Int.mul_ediv_assoc _ hd]
        exact isDisc_mul_sq q hdisc
    have hq_cond_pD :
        (((q : ℤ) ^ 2 ∣ (p : ℤ) ^ 2 * D) ∧ isDisc (((p : ℤ) ^ 2 * D) / (q : ℤ) ^ 2)) ↔
        (((q : ℤ) ^ 2 ∣ D) ∧ isDisc (D / (q : ℤ) ^ 2)) := by
      constructor
      · rintro ⟨hd, hdisc⟩
        have hd' : (q : ℤ) ^ 2 ∣ D := hq_dvd_pD.mp hd
        refine ⟨hd', ?_⟩
        by_cases hq2 : q = 2
        · subst hq2
          have hpodd : p % 2 = 1 := by
            rcases hp.eq_two_or_odd with rfl | hodd
            · exact absurd rfl hpq
            · exact hodd
          rw [Int.mul_ediv_assoc _ hd'] at hdisc
          exact (isDisc_mul_odd_sq_iff hpodd _).mp hdisc
        · have hqodd : q % 2 = 1 := by
            rcases hq.eq_two_or_odd with rfl | hodd
            · exact absurd rfl hq2
            · exact hodd
          exact isDisc_div_odd_sq hqodd hD hd'
      · rintro ⟨hd, hdisc⟩
        refine ⟨hq_dvd_pD.mpr hd, ?_⟩
        rw [Int.mul_ediv_assoc _ hd]
        exact isDisc_mul_sq p hdisc
    have hboth_p :
        (((p : ℤ) ^ 2 ∣ D) ∧ isDisc (D / (p : ℤ) ^ 2)) →
        ((((q : ℤ) ^ 2 ∣ D / (p : ℤ) ^ 2) ∧ isDisc ((D / (p : ℤ) ^ 2) / (q : ℤ) ^ 2)) ↔
         (((q : ℤ) ^ 2 ∣ D) ∧ isDisc (D / (q : ℤ) ^ 2))) := by
      rintro ⟨hpd, hpdisc⟩
      have hqd_iff : ((q : ℤ) ^ 2 ∣ D / (p : ℤ) ^ 2) ↔ ((q : ℤ) ^ 2 ∣ D) := by
        constructor
        · intro h
          rw [← Int.mul_ediv_cancel' hpd]
          exact dvd_mul_of_dvd_right h _
        · intro h
          have h1 : (q : ℤ) ^ 2 ∣ (p : ℤ) ^ 2 * (D / (p : ℤ) ^ 2) := by
            rwa [Int.mul_ediv_cancel' hpd]
          exact hcop_sq_int.symm.dvd_of_dvd_mul_left h1
      constructor
      · rintro ⟨hqd, hdisc⟩
        have hqd' : (q : ℤ) ^ 2 ∣ D := hqd_iff.mp hqd
        refine ⟨hqd', ?_⟩
        have heq : (D / (p : ℤ) ^ 2) / (q : ℤ) ^ 2 = (D / (q : ℤ) ^ 2) / (p : ℤ) ^ 2 := by
          rw [Int.ediv_ediv_of_nonneg (sq_nonneg _),
              Int.ediv_ediv_of_nonneg (sq_nonneg _), mul_comm]
        rw [heq] at hdisc
        have hp_dvd_Dq : (p : ℤ) ^ 2 ∣ D / (q : ℤ) ^ 2 := by
          have h1 : (p : ℤ) ^ 2 ∣ (q : ℤ) ^ 2 * (D / (q : ℤ) ^ 2) := by
            rwa [Int.mul_ediv_cancel' hqd']
          exact hcop_sq_int.dvd_of_dvd_mul_left h1
        have := isDisc_mul_sq p hdisc
        rwa [Int.mul_ediv_cancel' hp_dvd_Dq] at this
      · rintro ⟨hqd, hqdisc⟩
        have hqd' : (q : ℤ) ^ 2 ∣ D / (p : ℤ) ^ 2 := hqd_iff.mpr hqd
        refine ⟨hqd', ?_⟩
        by_cases hq2 : q = 2
        · subst hq2
          have hpodd : p % 2 = 1 := by
            rcases hp.eq_two_or_odd with rfl | hodd
            · exact absurd rfl hpq
            · exact hodd
          have heq : (D / (p : ℤ) ^ 2) / ((2 : ℕ) : ℤ) ^ 2 = (D / ((2 : ℕ) : ℤ) ^ 2) / (p : ℤ) ^ 2 := by
            rw [Int.ediv_ediv_of_nonneg (sq_nonneg _),
                Int.ediv_ediv_of_nonneg (sq_nonneg _), mul_comm]
          rw [heq]
          have hp_dvd_Dq : (p : ℤ) ^ 2 ∣ D / ((2 : ℕ) : ℤ) ^ 2 := by
            have h1 : (p : ℤ) ^ 2 ∣ ((2 : ℕ) : ℤ) ^ 2 * (D / ((2 : ℕ) : ℤ) ^ 2) := by
              rwa [Int.mul_ediv_cancel' hqd]
            exact hcop_sq_int.dvd_of_dvd_mul_left h1
          exact isDisc_div_odd_sq hpodd hqdisc hp_dvd_Dq
        · have hqodd : q % 2 = 1 := by
            rcases hq.eq_two_or_odd with rfl | hodd
            · exact absurd rfl hq2
            · exact hodd
          exact isDisc_div_odd_sq hqodd hpdisc hqd'
    have hboth_q :
        (((q : ℤ) ^ 2 ∣ D) ∧ isDisc (D / (q : ℤ) ^ 2)) →
        ((((p : ℤ) ^ 2 ∣ D / (q : ℤ) ^ 2) ∧ isDisc ((D / (q : ℤ) ^ 2) / (p : ℤ) ^ 2)) ↔
         (((p : ℤ) ^ 2 ∣ D) ∧ isDisc (D / (p : ℤ) ^ 2))) := by
      rintro ⟨hqd, hqdisc⟩
      have hpd_iff : ((p : ℤ) ^ 2 ∣ D / (q : ℤ) ^ 2) ↔ ((p : ℤ) ^ 2 ∣ D) := by
        constructor
        · intro h
          rw [← Int.mul_ediv_cancel' hqd]
          exact dvd_mul_of_dvd_right h _
        · intro h
          have h1 : (p : ℤ) ^ 2 ∣ (q : ℤ) ^ 2 * (D / (q : ℤ) ^ 2) := by
            rwa [Int.mul_ediv_cancel' hqd]
          exact hcop_sq_int.dvd_of_dvd_mul_left h1
      constructor
      · rintro ⟨hpd, hdisc⟩
        have hpd' : (p : ℤ) ^ 2 ∣ D := hpd_iff.mp hpd
        refine ⟨hpd', ?_⟩
        have heq : (D / (q : ℤ) ^ 2) / (p : ℤ) ^ 2 = (D / (p : ℤ) ^ 2) / (q : ℤ) ^ 2 := by
          rw [Int.ediv_ediv_of_nonneg (sq_nonneg _),
              Int.ediv_ediv_of_nonneg (sq_nonneg _), mul_comm]
        rw [heq] at hdisc
        have hq_dvd_Dp : (q : ℤ) ^ 2 ∣ D / (p : ℤ) ^ 2 := by
          have h1 : (q : ℤ) ^ 2 ∣ (p : ℤ) ^ 2 * (D / (p : ℤ) ^ 2) := by
            rwa [Int.mul_ediv_cancel' hpd']
          exact hcop_sq_int.symm.dvd_of_dvd_mul_left h1
        have := isDisc_mul_sq q hdisc
        rwa [Int.mul_ediv_cancel' hq_dvd_Dp] at this
      · rintro ⟨hpd, hpdisc⟩
        have hpd' : (p : ℤ) ^ 2 ∣ D / (q : ℤ) ^ 2 := hpd_iff.mpr hpd
        refine ⟨hpd', ?_⟩
        by_cases hp2 : p = 2
        · subst hp2
          have hqodd : q % 2 = 1 := by
            rcases hq.eq_two_or_odd with rfl | hodd
            · exact absurd rfl hpq
            · exact hodd
          have heq : (D / (q : ℤ) ^ 2) / ((2 : ℕ) : ℤ) ^ 2 = (D / ((2 : ℕ) : ℤ) ^ 2) / (q : ℤ) ^ 2 := by
            rw [Int.ediv_ediv_of_nonneg (sq_nonneg _),
                Int.ediv_ediv_of_nonneg (sq_nonneg _), mul_comm]
          rw [heq]
          have hq_dvd_Dp : (q : ℤ) ^ 2 ∣ D / ((2 : ℕ) : ℤ) ^ 2 := by
            have h1 : (q : ℤ) ^ 2 ∣ ((2 : ℕ) : ℤ) ^ 2 * (D / ((2 : ℕ) : ℤ) ^ 2) := by
              rwa [Int.mul_ediv_cancel' hpd]
            exact hcop_sq_int.symm.dvd_of_dvd_mul_left h1
          exact isDisc_div_odd_sq hqodd hpdisc hq_dvd_Dp
        · have hpodd : p % 2 = 1 := by
            rcases hp.eq_two_or_odd with rfl | hodd
            · exact absurd rfl hp2
            · exact hodd
          exact isDisc_div_odd_sq hpodd hqdisc hpd'
    unfold heckePrime
    simp only [hD, hpD, hqD, ↓reduceIte]
    have hkp : kroneckerPrime ((p : ℤ) ^ 2 * D) q = kroneckerPrime D q :=
      kroneckerPrime_mul_sq_of_coprime hq hcop D
    have hkq : kroneckerPrime ((q : ℤ) ^ 2 * D) p = kroneckerPrime D p :=
      kroneckerPrime_mul_sq_of_coprime hp hcop.symm D
    rw [hkp, hkq]
    have hmul_comm : (q : ℤ) ^ 2 * ((p : ℤ) ^ 2 * D) = (p : ℤ) ^ 2 * ((q : ℤ) ^ 2 * D) := by ring
    rw [hmul_comm]
    have hdiv_comm : (D / (p : ℤ) ^ 2) / (q : ℤ) ^ 2 = (D / (q : ℤ) ^ 2) / (p : ℤ) ^ 2 := by
      rw [Int.ediv_ediv_of_nonneg (sq_nonneg _),
          Int.ediv_ediv_of_nonneg (sq_nonneg _), mul_comm]
    by_cases hpc : ((p : ℤ) ^ 2 ∣ D) ∧ isDisc (D / (p : ℤ) ^ 2) <;>
    by_cases hqc : ((q : ℤ) ^ 2 ∣ D) ∧ isDisc (D / (q : ℤ) ^ 2)
    · have h1 := hq_cond_pD.mpr hqc
      have h2 := hp_cond_qD.mpr hpc
      have h3 := (hboth_p hpc).mpr hqc
      have h4 := (hboth_q hqc).mpr hpc
      simp only [hpc, hqc, h1, h2, h3, h4, and_self, ↓reduceIte, hpc.2, hqc.2]
      rw [kroneckerPrime_div_sq_of_coprime hq hcop hpc.1,
          kroneckerPrime_div_sq_of_coprime hp hcop.symm hqc.1,
          Int.mul_ediv_assoc _ hqc.1, Int.mul_ediv_assoc _ hpc.1, hdiv_comm]
      ring
    · have h1 : ¬(((q : ℤ) ^ 2 ∣ (p : ℤ) ^ 2 * D) ∧ isDisc (((p : ℤ) ^ 2 * D) / (q : ℤ) ^ 2)) :=
        fun h => hqc (hq_cond_pD.mp h)
      have h2 := hp_cond_qD.mpr hpc
      have h3 : ¬(((q : ℤ) ^ 2 ∣ D / (p : ℤ) ^ 2) ∧ isDisc ((D / (p : ℤ) ^ 2) / (q : ℤ) ^ 2)) :=
        fun h => hqc ((hboth_p hpc).mp h)
      simp only [hpc, hqc, h1, h2, h3, and_self, ↓reduceIte, hpc.2]
      rw [kroneckerPrime_div_sq_of_coprime hq hcop hpc.1, Int.mul_ediv_assoc _ hpc.1]
      ring
    · have h1 := hq_cond_pD.mpr hqc
      have h2 : ¬(((p : ℤ) ^ 2 ∣ (q : ℤ) ^ 2 * D) ∧ isDisc (((q : ℤ) ^ 2 * D) / (p : ℤ) ^ 2)) :=
        fun h => hpc (hp_cond_qD.mp h)
      have h4 : ¬(((p : ℤ) ^ 2 ∣ D / (q : ℤ) ^ 2) ∧ isDisc ((D / (q : ℤ) ^ 2) / (p : ℤ) ^ 2)) :=
        fun h => hpc ((hboth_q hqc).mp h)
      simp only [hpc, hqc, h1, h2, h4, and_self, ↓reduceIte, hqc.2]
      rw [kroneckerPrime_div_sq_of_coprime hp hcop.symm hqc.1, Int.mul_ediv_assoc _ hqc.1]
      ring
    · have h1 : ¬(((q : ℤ) ^ 2 ∣ (p : ℤ) ^ 2 * D) ∧ isDisc (((p : ℤ) ^ 2 * D) / (q : ℤ) ^ 2)) :=
        fun h => hqc (hq_cond_pD.mp h)
      have h2 : ¬(((p : ℤ) ^ 2 ∣ (q : ℤ) ^ 2 * D) ∧ isDisc (((q : ℤ) ^ 2 * D) / (p : ℤ) ^ 2)) :=
        fun h => hpc (hp_cond_qD.mp h)
      simp only [hpc, hqc, h1, h2, ↓reduceIte]
      ring
  · simp only [heckePrime, hD, ↓reduceIte]

lemma heckePrime_heckePrimePow_comm (k : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (b : ℕ) (c : ℤ → ℚ) :
    heckePrime k p (heckePrimePow k q b c) = heckePrimePow k q b (heckePrime k p c) := by
  induction b using Nat.strong_induction_on generalizing c with
  | h b ih =>
    match b with
    | 0 =>
      funext D
      change heckePrime k p (proj c) D = proj (heckePrime k p c) D
      rw [heckePrime_proj, proj_heckePrime]
    | 1 =>
      funext D
      exact heckePrime_comm k hp hq hpq c D
    | b + 2 =>
      funext D
      have h1 : heckePrimePow k q (b + 2) c =
          fun x => heckePrime k q (heckePrimePow k q (b + 1) c) x +
            (-((q : ℚ) ^ (2 * k - 3))) * heckePrimePow k q b c x := by
        funext x; simp [heckePrimePow]; ring
      rw [h1, heckePrime_add, heckePrime_smul]
      rw [heckePrime_comm k hp hq hpq, ih (b + 1) (by omega), ih b (by omega)]
      simp [heckePrimePow]
      ring

lemma heckePrimePow_comm (k : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (a b : ℕ) (c : ℤ → ℚ) :
    heckePrimePow k p a (heckePrimePow k q b c) = heckePrimePow k q b (heckePrimePow k p a c) := by
  induction a using Nat.strong_induction_on generalizing c with
  | h a ih =>
    match a with
    | 0 =>
      change proj (heckePrimePow k q b c) = heckePrimePow k q b (proj c)
      rw [proj_heckePrimePow, heckePrimePow_proj]
    | 1 =>
      exact heckePrime_heckePrimePow_comm k hp hq hpq b c
    | a + 2 =>
      funext D
      have h1 : heckePrimePow k p (a + 2) (heckePrimePow k q b c) D =
          heckePrime k p (heckePrimePow k p (a + 1) (heckePrimePow k q b c)) D -
            ((p : ℚ) ^ (2 * k - 3)) * heckePrimePow k p a (heckePrimePow k q b c) D := rfl
      rw [h1, ih (a + 1) (by omega), ih a (by omega)]
      rw [heckePrime_heckePrimePow_comm k hp hq hpq b]
      have h2 : heckePrimePow k p (a + 2) c =
          fun x => heckePrime k p (heckePrimePow k p (a + 1) c) x +
            (-((p : ℚ) ^ (2 * k - 3))) * heckePrimePow k p a c x := by
        funext x; simp [heckePrimePow]; ring
      rw [h2, heckePrimePow_add, heckePrimePow_smul]
      ring

lemma foldl_perm_comm {α β : Type*} (f : β → α → β) (l₁ l₂ : List α) (hperm : l₁.Perm l₂)
    (hcomm : ∀ a b, a ∈ l₁ → b ∈ l₁ → a ≠ b → ∀ acc, f (f acc a) b = f (f acc b) a)
    (hnd : l₁.Nodup) (init : β) :
    l₁.foldl f init = l₂.foldl f init := by
  induction hperm generalizing init with
  | nil => rfl
  | cons x h ih =>
    simp only [List.foldl_cons]
    have hnd' := (List.nodup_cons.mp hnd).2
    exact ih (fun a b ha hb hab acc =>
      hcomm a b (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb) hab acc) hnd' (f init x)
  | swap x y l =>
    simp only [List.foldl_cons]
    have hxy : y ≠ x := by
      intro h
      subst h
      exact (List.nodup_cons.mp hnd).1 (List.mem_cons_self)
    rw [hcomm y x (List.mem_cons_self) (List.mem_cons_of_mem _ List.mem_cons_self) hxy init]
  | trans h₁ h₂ ih₁ ih₂ =>
    have hnd₂ := h₁.nodup_iff.mp hnd
    have hcomm₂ := fun a b ha hb hab acc =>
      hcomm a b (h₁.mem_iff.mpr ha) (h₁.mem_iff.mpr hb) hab acc
    rw [ih₁ hcomm hnd init, ih₂ hcomm₂ hnd₂ init]

lemma heckeOp_mul (k : ℕ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n)
    (c : ℤ → ℚ) (D : ℤ) :
    heckeOp k (m * n) c D = heckeOp k m (heckeOp k n c) D := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  let Lm := m.primeFactors.sort (· ≤ ·)
  let Ln := n.primeFactors.sort (· ≤ ·)
  let Lmn := (m * n).primeFactors.sort (· ≤ ·)
  have hdisj : Disjoint m.primeFactors n.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpm hpn
    have hp := Nat.prime_of_mem_primeFactors hpm
    have hd1 := Nat.dvd_of_mem_primeFactors hpm
    have hd2 := Nat.dvd_of_mem_primeFactors hpn
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hd1 hd2)
  have hpf : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors :=
    Nat.primeFactors_mul hm0 hn0
  have hperm : Lmn.Perm (Ln ++ Lm) := by
    rw [List.perm_ext_iff_of_nodup]
    · intro p
      simp only [Lmn, Ln, Lm, List.mem_append, Finset.mem_sort, hpf, Finset.mem_union, or_comm]
    · exact Finset.sort_nodup _ _
    · rw [List.nodup_append]
      refine ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, ?_⟩
      intro p hp1 p' hp2 hpp
      subst hpp
      rw [Finset.mem_sort] at hp1 hp2
      exact Finset.disjoint_left.mp hdisj hp2 hp1
  have hfold_perm :
      Lmn.foldl (fun acc p => heckePrimePow k p ((m * n).factorization p) acc) (proj c) =
      (Ln ++ Lm).foldl (fun acc p => heckePrimePow k p ((m * n).factorization p) acc) (proj c) := by
    apply foldl_perm_comm _ Lmn (Ln ++ Lm) hperm
    · intro p q hp hq hpq acc
      rw [Finset.mem_sort] at hp hq
      exact heckePrimePow_comm k (Nat.prime_of_mem_primeFactors hq)
        (Nat.prime_of_mem_primeFactors hp) hpq.symm _ _ acc
    · exact Finset.sort_nodup _ _
  have hfact_n : ∀ p ∈ Ln, (m * n).factorization p = n.factorization p := by
    intro p hp
    rw [Finset.mem_sort] at hp
    rw [Nat.factorization_mul hm0 hn0, Finsupp.coe_add, Pi.add_apply]
    have hpm : p ∉ m.primeFactors := Finset.disjoint_right.mp hdisj hp
    have h0 : m.factorization p = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      right; left
      intro hd
      exact hpm (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hm0⟩)
    omega
  have hfact_m : ∀ p ∈ Lm, (m * n).factorization p = m.factorization p := by
    intro p hp
    rw [Finset.mem_sort] at hp
    rw [Nat.factorization_mul hm0 hn0, Finsupp.coe_add, Pi.add_apply]
    have hpn : p ∉ n.primeFactors := Finset.disjoint_left.mp hdisj hp
    have h0 : n.factorization p = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      right; left
      intro hd
      exact hpn (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hn0⟩)
    omega
  have hfold_congr : ∀ {L : List ℕ} {f g : (ℤ → ℚ) → ℕ → (ℤ → ℚ)} (init : ℤ → ℚ),
      (∀ acc, ∀ p ∈ L, f acc p = g acc p) → L.foldl f init = L.foldl g init := by
    intro L
    induction L with
    | nil => intros; rfl
    | cons x xs ih =>
      intro f g init h
      simp only [List.foldl_cons]
      rw [h init x List.mem_cons_self]
      exact ih _ (fun acc p hp => h acc p (List.mem_cons_of_mem x hp))
  have hproj_heckeOp : proj (heckeOp k n c) = heckeOp k n c := by
    unfold heckeOp
    have hgen : ∀ (L : List ℕ) (init : ℤ → ℚ), proj init = init →
        proj (L.foldl (fun acc p => heckePrimePow k p (n.factorization p) acc) init) =
        L.foldl (fun acc p => heckePrimePow k p (n.factorization p) acc) init := by
      intro L
      induction L with
      | nil => intro init h; exact h
      | cons x xs ih =>
        intro init _
        simp only [List.foldl_cons]
        exact ih _ (proj_heckePrimePow k x (n.factorization x) init)
    exact hgen _ (proj c) (proj_idem c)
  change (Lmn.foldl (fun acc p => heckePrimePow k p ((m * n).factorization p) acc) (proj c)) D =
    (Lm.foldl (fun acc p => heckePrimePow k p (m.factorization p) acc) (proj (heckeOp k n c))) D
  rw [hfold_perm, List.foldl_append, hproj_heckeOp]
  have hstep1 :
      Ln.foldl (fun acc p => heckePrimePow k p ((m * n).factorization p) acc) (proj c) =
      heckeOp k n c := by
    unfold heckeOp
    exact hfold_congr (proj c) (fun acc p hp => by rw [hfact_n p hp])
  rw [hstep1]
  have hstep2 :
      Lm.foldl (fun acc p => heckePrimePow k p ((m * n).factorization p) acc) (heckeOp k n c) =
      Lm.foldl (fun acc p => heckePrimePow k p (m.factorization p) acc) (heckeOp k n c) :=
    hfold_congr (heckeOp k n c) (fun acc p hp => by rw [hfact_m p hp])
  rw [hstep2]

lemma heckeOp_prime_pow (k : ℕ) {p : ℕ} (hp : p.Prime) (a : ℕ) (c : ℤ → ℚ) (D : ℤ) :
    heckeOp k (p ^ a) c D = heckePrimePow k p a c D := by
  unfold heckeOp
  cases a with
  | zero =>
    simp [heckePrimePow]
  | succ a =>
    have hpf : (p ^ (a + 1)).primeFactors = {p} := Nat.primeFactors_prime_pow (Nat.succ_ne_zero a) hp
    have hsort : ((p ^ (a + 1)).primeFactors.sort (· ≤ ·)) = [p] := by
      rw [hpf]
      simp
    rw [hsort]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hp.factorization_pow, Finsupp.single_eq_same]
    exact congrFun (heckePrimePow_proj k p (a + 1) c) D

lemma heckeOp_prime_pow_rec (k : ℕ) {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (c : ℤ → ℚ) (D : ℤ) :
    heckeOp k (p ^ (a + 1)) c D =
      heckePrime k p (heckeOp k (p ^ a) c) D -
        ((p : ℚ) ^ (2 * k - 3)) * heckeOp k (p ^ (a - 1)) c D := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have heq : heckeOp k (p ^ (b + 1)) c = heckePrimePow k p (b + 1) c := by
    funext x; exact heckeOp_prime_pow k hp (b + 1) c x
  rw [heckeOp_prime_pow k hp (b + 1 + 1) c D, heq,
      show b + 1 - 1 = b by omega, heckeOp_prime_pow k hp b c D]
  rfl

/-! ### Section 3: Solution count `nu u X` -/

def nu (u : ℕ) (X : ℤ) : ℕ :=
  ((Finset.range (2 * u)).filter (fun s : ℕ => (4 * (u : ℤ)) ∣ (s : ℤ) ^ 2 - X)).card

lemma nu_eq_zero_of_not_isDisc {u : ℕ} (hu : 1 ≤ u) {X : ℤ} (hX : ¬ isDisc X) : nu u X = 0 := by
  unfold nu
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _ hdvd
  have h4 : (4 : ℤ) ∣ (s : ℤ) ^ 2 - X := dvd_trans (dvd_mul_right 4 (u : ℤ)) hdvd
  have hmod : X % 4 = ((s : ℤ) ^ 2) % 4 := by
    have : ((s : ℤ) ^ 2 - X) % 4 = 0 := Int.emod_eq_zero_of_dvd h4
    omega
  have hsq : ((s : ℤ) ^ 2) % 4 = 0 ∨ ((s : ℤ) ^ 2) % 4 = 1 := by
    have h := Int.emod_nonneg (s : ℤ) (by norm_num : (4 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (s : ℤ) (by norm_num : (0 : ℤ) < 4)
    have h3 : ((s : ℤ) ^ 2) % 4 = (((s : ℤ) % 4) ^ 2) % 4 := by
      rw [sq, sq, Int.mul_emod]
    have hm : (s : ℤ) % 4 = 0 ∨ (s : ℤ) % 4 = 1 ∨ (s : ℤ) % 4 = 2 ∨ (s : ℤ) % 4 = 3 := by omega
    rw [h3]
    rcases hm with hm | hm | hm | hm <;> simp [hm]
  exact hX (by rw [isDisc, hmod]; exact hsq)

lemma nu_one (X : ℤ) : nu 1 X = if isDisc X then 1 else 0 := by
  unfold nu
  have hr : Finset.range (2 * 1) = {0, 1} := by decide
  rw [hr]
  by_cases h0 : X % 4 = 0
  · have h1 : isDisc X := Or.inl h0
    have hd0 : (4 * (1 : ℤ)) ∣ (0 : ℤ) ^ 2 - X := by omega
    have hd1 : ¬ ((4 * (1 : ℤ)) ∣ (1 : ℤ) ^ 2 - X) := by omega
    simp only [h1, ↓reduceIte, Finset.filter_insert, Finset.filter_singleton,
      Nat.cast_zero, Nat.cast_one, hd0, hd1]
    norm_num
  · by_cases h1 : X % 4 = 1
    · have hd : isDisc X := Or.inr h1
      have hd0 : ¬ ((4 * (1 : ℤ)) ∣ (0 : ℤ) ^ 2 - X) := by omega
      have hd1 : (4 * (1 : ℤ)) ∣ (1 : ℤ) ^ 2 - X := by omega
      simp only [hd, ↓reduceIte, Finset.filter_insert, Finset.filter_singleton,
        Nat.cast_zero, Nat.cast_one, hd0, hd1]
      norm_num
    · have hnd : ¬ isDisc X := by simp [isDisc, h0, h1]
      have hd0 : ¬ ((4 * (1 : ℤ)) ∣ (0 : ℤ) ^ 2 - X) := by omega
      have hd1 : ¬ ((4 * (1 : ℤ)) ∣ (1 : ℤ) ^ 2 - X) := by omega
      simp only [hnd, ↓reduceIte, Finset.filter_insert, Finset.filter_singleton,
        Nat.cast_zero, Nat.cast_one, hd0, hd1]
      norm_num

lemma nu_odd_eq_card_zmod {u : ℕ} [NeZero u] (hu : u % 2 = 1) {X : ℤ} (hX : isDisc X) :
    nu u X = (Finset.univ.filter (fun t : ZMod u => t ^ 2 = (X : ZMod u))).card := by
  unfold nu
  apply Finset.card_bij (fun (s : ℕ) _ => (s : ZMod u))
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hdu : (u : ℤ) ∣ (s : ℤ) ^ 2 - X := dvd_trans (dvd_mul_left (u : ℤ) 4) hs.2
    rw [← sub_eq_zero]
    have : (((s : ℤ) ^ 2 - X : ℤ) : ZMod u) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdu
    simpa using this
  · intro s₁ hs₁ s₂ hs₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hs₁ hs₂
    have h1 : s₁ % u = s₂ % u := by
      have := congrArg ZMod.val heq
      simpa [ZMod.val_natCast] using this
    have h4₁ : (4 : ℤ) ∣ (s₁ : ℤ) ^ 2 - X := dvd_trans (dvd_mul_right 4 (u : ℤ)) hs₁.2
    have h4₂ : (4 : ℤ) ∣ (s₂ : ℤ) ^ 2 - X := dvd_trans (dvd_mul_right 4 (u : ℤ)) hs₂.2
    have hpar : s₁ % 2 = s₂ % 2 := by
      have ha : ((s₁ : ℤ) ^ 2) % 4 = X % 4 := by
        have := Int.emod_eq_zero_of_dvd h4₁; omega
      have hb : ((s₂ : ℤ) ^ 2) % 4 = X % 4 := by
        have := Int.emod_eq_zero_of_dvd h4₂; omega
      have hsq1 : ((s₁ : ℤ) ^ 2) % 4 = (((s₁ : ℤ) % 4) ^ 2) % 4 := by
        rw [sq, sq, Int.mul_emod]
      have hsq2 : ((s₂ : ℤ) ^ 2) % 4 = (((s₂ : ℤ) % 4) ^ 2) % 4 := by
        rw [sq, sq, Int.mul_emod]
      have hm1 : (s₁ : ℤ) % 4 = 0 ∨ (s₁ : ℤ) % 4 = 1 ∨ (s₁ : ℤ) % 4 = 2 ∨ (s₁ : ℤ) % 4 = 3 := by omega
      have hm2 : (s₂ : ℤ) % 4 = 0 ∨ (s₂ : ℤ) % 4 = 1 ∨ (s₂ : ℤ) % 4 = 2 ∨ (s₂ : ℤ) % 4 = 3 := by omega
      rcases hm1 with hm1 | hm1 | hm1 | hm1 <;> rcases hm2 with hm2 | hm2 | hm2 | hm2 <;>
        simp [hm1, hm2] at hsq1 hsq2 <;> omega
    have h12 : s₁ ≡ s₂ [MOD 2 * u] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hu))).mp ⟨hpar, h1⟩
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hs₁.1, Nat.mod_eq_of_lt hs₂.1] at h12
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    let r := t.val
    have hr_lt : r < u := ZMod.val_lt t
    let s := if (r % 2 = 0 ↔ X % 4 = 0) then r else r + u
    refine ⟨s, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by dsimp [s]; split_ifs <;> omega, ?_⟩
      have hdu : (u : ℤ) ∣ (s : ℤ) ^ 2 - X := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hs_eq : (s : ZMod u) = t := by
          dsimp [s, r]
          split_ifs <;> simp [ZMod.natCast_zmod_val]
        simp [hs_eq, ht]
      have hd4 : (4 : ℤ) ∣ (s : ℤ) ^ 2 - X := by
        have hpar : (s % 2 = 0 ∧ X % 4 = 0) ∨ (s % 2 = 1 ∧ X % 4 = 1) := by
          dsimp [s]
          rcases hX with hX0 | hX1
          · split_ifs with h
            · left; exact ⟨h.mpr hX0, hX0⟩
            · left; refine ⟨?_, hX0⟩; omega
          · split_ifs with h
            · right; refine ⟨?_, hX1⟩; omega
            · right; refine ⟨?_, hX1⟩; omega
        rcases hpar with ⟨hs0, hX0⟩ | ⟨hs1, hX1⟩
        · have : ((s : ℤ) ^ 2) % 4 = 0 := by
            have : (s : ℤ) % 2 = 0 := by omega
            have h2 : (s : ℤ) = 2 * ((s : ℤ) / 2) := by omega
            rw [h2]; ring_nf; omega
          omega
        · have : ((s : ℤ) ^ 2) % 4 = 1 := odd_sq_mod_four hs1
          omega
      have hcop4u : IsCoprime (4 : ℤ) (u : ℤ) := by
        have h4 : Nat.Coprime 4 u := by
          change Nat.Coprime (2 ^ 2) u
          exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hu)).pow_left 2
        exact Nat.isCoprime_iff_coprime.mpr h4
      exact hcop4u.mul_dvd hd4 hdu
    · dsimp [s, r]
      split_ifs <;> simp [ZMod.natCast_zmod_val]

lemma nu_two {X : ℤ} (hX : isDisc X) : (nu 2 X : ℤ) = 1 + kroneckerPrime X 2 := by
  unfold nu kroneckerPrime
  have hr : Finset.range (2 * 2) = {0, 1, 2, 3} := by decide
  rw [hr]
  have hmod : X % 8 = 0 ∨ X % 8 = 1 ∨ X % 8 = 4 ∨ X % 8 = 5 := by
    rcases hX with h | h <;> omega
  rcases hmod with h | h | h | h
  · have h2 : X % 2 = 0 := by omega
    have h0 : (4 * (2 : ℤ)) ∣ (0 : ℤ) ^ 2 - X := by omega
    have h1 : ¬ ((4 * (2 : ℤ)) ∣ (1 : ℤ) ^ 2 - X) := by omega
    have h2' : ¬ ((4 * (2 : ℤ)) ∣ (2 : ℤ) ^ 2 - X) := by omega
    have h3 : ¬ ((4 * (2 : ℤ)) ∣ (3 : ℤ) ^ 2 - X) := by omega
    simp only [h2, ↓reduceIte, Finset.filter_insert, Finset.filter_singleton,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, h0, h1, h2', h3,
      Finset.card_singleton, add_zero]
    norm_num
  · have h2 : X % 2 ≠ 0 := by omega
    have h0 : ¬ ((4 * (2 : ℤ)) ∣ (0 : ℤ) ^ 2 - X) := by omega
    have h1 : (4 * (2 : ℤ)) ∣ (1 : ℤ) ^ 2 - X := by omega
    have h2' : ¬ ((4 * (2 : ℤ)) ∣ (2 : ℤ) ^ 2 - X) := by omega
    have h3 : (4 * (2 : ℤ)) ∣ (3 : ℤ) ^ 2 - X := by omega
    simp only [h, h2, ↓reduceIte, true_or, Finset.filter_insert, Finset.filter_singleton,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, h0, h1, h2', h3,
      Finset.card_insert_of_notMem, Finset.mem_singleton, OfNat.one_ne_ofNat,
      not_false_eq_true, Finset.card_singleton]
    norm_num
  · have h2 : X % 2 = 0 := by omega
    have h0 : ¬ ((4 * (2 : ℤ)) ∣ (0 : ℤ) ^ 2 - X) := by omega
    have h1 : ¬ ((4 * (2 : ℤ)) ∣ (1 : ℤ) ^ 2 - X) := by omega
    have h2' : (4 * (2 : ℤ)) ∣ (2 : ℤ) ^ 2 - X := by omega
    have h3 : ¬ ((4 * (2 : ℤ)) ∣ (3 : ℤ) ^ 2 - X) := by omega
    simp only [h2, ↓reduceIte, Finset.filter_insert, Finset.filter_singleton,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, h0, h1, h2', h3,
      Finset.card_singleton, add_zero]
    norm_num
  · have h2 : X % 2 ≠ 0 := by omega
    have h0 : ¬ ((4 * (2 : ℤ)) ∣ (0 : ℤ) ^ 2 - X) := by omega
    have h1 : ¬ ((4 * (2 : ℤ)) ∣ (1 : ℤ) ^ 2 - X) := by omega
    have h2' : ¬ ((4 * (2 : ℤ)) ∣ (2 : ℤ) ^ 2 - X) := by omega
    have h3 : ¬ ((4 * (2 : ℤ)) ∣ (3 : ℤ) ^ 2 - X) := by omega
    simp only [h, h2, ↓reduceIte, Finset.filter_insert, Finset.filter_singleton,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, h0, h1, h2', h3,
      Finset.card_empty]
    norm_num

lemma nu_prime {p : ℕ} (hp : p.Prime) {X : ℤ} (hX : isDisc X) :
    (nu p X : ℤ) = 1 + kroneckerPrime X p := by
  by_cases hp2 : p = 2
  · subst hp2; exact nu_two hX
  · have hpodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hp2
      · exact hodd
    have : Fact p.Prime := ⟨hp⟩
    rw [nu_odd_eq_card_zmod hpodd hX]
    unfold kroneckerPrime
    simp only [hp2, ↓reduceIte]
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    by_cases h0 : (X : ZMod p) = 0
    · rw [(legendreSym.eq_zero_iff p X).mpr h0]
      have hset : Finset.univ.filter (fun t : ZMod p => t ^ 2 = (X : ZMod p)) = {0} := by
        ext t
        simp [h0]
      rw [hset]
      norm_num
    · by_cases hsq : IsSquare (X : ZMod p)
      · rw [(legendreSym.eq_one_iff p h0).mpr hsq]
        rcases hsq with ⟨r, hr⟩
        have hr0 : r ≠ 0 := by
          intro h; rw [h, mul_zero] at hr; exact h0 hr
        have hrne : r ≠ -r := by
          intro h
          have h2r : (2 : ZMod p) * r = 0 := by
            calc (2 : ZMod p) * r = r + r := by ring
              _ = r + (-r) := by nth_rw 2 [h]
              _ = 0 := add_neg_cancel r
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h2z
            have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
            have := Nat.le_of_dvd (by norm_num) this
            have := hp.two_le
            omega
          exact hr0 ((mul_eq_zero.mp h2r).resolve_left h2ne)
        have hset : Finset.univ.filter (fun t : ZMod p => t ^ 2 = (X : ZMod p)) = {r, -r} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
        rw [hset, Finset.card_pair hrne]
        norm_num
      · rw [(legendreSym.eq_neg_one_iff p).mpr hsq]
        have hset : Finset.univ.filter (fun t : ZMod p => t ^ 2 = (X : ZMod p)) = ∅ := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro ht
          exact hsq ⟨t, by rw [← sq, ht]⟩
        rw [hset]
        norm_num

lemma nu_prime_pow_succ_of_not_dvd {p : ℕ} (hp : p.Prime) {δ : ℕ} (hδ : 1 ≤ δ)
    {X : ℤ} (hnd : ¬ ((p : ℤ) ∣ X)) :
    nu (p ^ (δ + 1)) X = nu (p ^ δ) X := by
  have hp0 : 0 < p := hp.pos
  have hpd_pos : 0 < p ^ δ := pow_pos hp0 δ
  unfold nu
  apply Finset.card_bij (fun s _ => s % (2 * p ^ δ))
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
    refine ⟨Nat.mod_lt s (by positivity), ?_⟩
    have hdiv : (4 * ((p ^ δ : ℕ) : ℤ)) ∣ (s : ℤ) ^ 2 - X := by
      refine dvd_trans ?_ hs.2
      push_cast
      rw [pow_succ]
      exact ⟨(p : ℤ), by ring⟩
    have hmod_eq : (s : ℤ) = ((s % (2 * p ^ δ) : ℕ) : ℤ) + (2 * (p ^ δ : ℤ)) * ((s / (2 * p ^ δ) : ℕ) : ℤ) := by
      calc (s : ℤ)
          = ((s % (2 * p ^ δ) + 2 * p ^ δ * (s / (2 * p ^ δ)) : ℕ) : ℤ) := by rw [Nat.mod_add_div]
        _ = ((s % (2 * p ^ δ) : ℕ) : ℤ) + (2 * (p ^ δ : ℤ)) * ((s / (2 * p ^ δ) : ℕ) : ℤ) := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have hdiff : (s : ℤ) ^ 2 - ((s % (2 * p ^ δ) : ℕ) : ℤ) ^ 2 =
        4 * ((p ^ δ : ℕ) : ℤ) * (((s / (2 * p ^ δ) : ℕ) : ℤ) * ((s % (2 * p ^ δ) : ℕ) : ℤ) +
          ((p ^ δ : ℕ) : ℤ) * ((s / (2 * p ^ δ) : ℕ) : ℤ) ^ 2) := by
      rw [hmod_eq]
      push_cast
      ring
    have hsub : ((s % (2 * p ^ δ) : ℕ) : ℤ) ^ 2 - X =
        ((s : ℤ) ^ 2 - X) - ((s : ℤ) ^ 2 - ((s % (2 * p ^ δ) : ℕ) : ℤ) ^ 2) := by ring
    rw [hsub]
    exact dvd_sub hdiv ⟨_, hdiff⟩
  · intro s₁ hs₁ s₂ hs₂ hmod
    simp only [Finset.mem_filter, Finset.mem_range] at hs₁ hs₂
    set r := s₁ % (2 * p ^ δ)
    set t₁ := s₁ / (2 * p ^ δ)
    set t₂ := s₂ / (2 * p ^ δ)
    have ht1_lt : t₁ < p := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hs₁.1
    have ht2_lt : t₂ < p := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hs₂.1
    have hs1_eq : (s₁ : ℤ) = (r : ℤ) + 2 * (p ^ δ : ℤ) * (t₁ : ℤ) := by
      calc (s₁ : ℤ)
          = ((s₁ % (2 * p ^ δ) + 2 * p ^ δ * (s₁ / (2 * p ^ δ)) : ℕ) : ℤ) := by rw [Nat.mod_add_div]
        _ = (r : ℤ) + 2 * (p ^ δ : ℤ) * (t₁ : ℤ) := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have hs2_eq : (s₂ : ℤ) = (r : ℤ) + 2 * (p ^ δ : ℤ) * (t₂ : ℤ) := by
      calc (s₂ : ℤ)
          = ((s₂ % (2 * p ^ δ) + 2 * p ^ δ * (s₂ / (2 * p ^ δ)) : ℕ) : ℤ) := by rw [Nat.mod_add_div]
        _ = (r : ℤ) + 2 * (p ^ δ : ℤ) * (t₂ : ℤ) := by
            rw [← hmod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have hdiff : (4 * ((p ^ (δ + 1) : ℕ) : ℤ)) ∣ (s₁ : ℤ) ^ 2 - (s₂ : ℤ) ^ 2 := by
      have : (s₁ : ℤ) ^ 2 - (s₂ : ℤ) ^ 2 = ((s₁ : ℤ) ^ 2 - X) - ((s₂ : ℤ) ^ 2 - X) := by ring
      rw [this]
      exact dvd_sub hs₁.2 hs₂.2
    have hexp : (s₁ : ℤ) ^ 2 - (s₂ : ℤ) ^ 2 =
        4 * (p : ℤ) ^ δ * ((t₁ : ℤ) - (t₂ : ℤ)) * (r : ℤ) +
        4 * (p : ℤ) ^ (δ + 1) * ((p : ℤ) ^ (δ - 1) * ((t₁ : ℤ) ^ 2 - (t₂ : ℤ) ^ 2)) := by
      rw [hs1_eq, hs2_eq]
      have hpow : (p : ℤ) ^ (δ + 1) * (p : ℤ) ^ (δ - 1) = (p : ℤ) ^ δ * (p : ℤ) ^ δ := by
        rw [← pow_add, ← pow_add]
        congr 1; omega
      linear_combination -(4 * ((t₁ : ℤ) ^ 2 - (t₂ : ℤ) ^ 2)) * hpow
    rw [hexp] at hdiff
    have hd1 : (4 * (p : ℤ) ^ (δ + 1)) ∣ 4 * (p : ℤ) ^ δ * ((t₁ : ℤ) - (t₂ : ℤ)) * (r : ℤ) := by
      have h2 : (4 * (p : ℤ) ^ (δ + 1)) ∣
          4 * (p : ℤ) ^ (δ + 1) * ((p : ℤ) ^ (δ - 1) * ((t₁ : ℤ) ^ 2 - (t₂ : ℤ) ^ 2)) :=
        dvd_mul_right _ _
      have hdiff' : (4 * (p : ℤ) ^ (δ + 1)) ∣
          4 * (p : ℤ) ^ δ * ((t₁ : ℤ) - (t₂ : ℤ)) * (r : ℤ) +
          4 * (p : ℤ) ^ (δ + 1) * ((p : ℤ) ^ (δ - 1) * ((t₁ : ℤ) ^ 2 - (t₂ : ℤ) ^ 2)) := by
        simpa using hdiff
      exact (dvd_add_left h2).mp hdiff'
    have hpd : (p : ℤ) ∣ ((t₁ : ℤ) - (t₂ : ℤ)) * (r : ℤ) := by
      rcases hd1 with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hpos : (4 * (p : ℤ) ^ δ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hpos
      calc 4 * (p : ℤ) ^ δ * (((t₁ : ℤ) - (t₂ : ℤ)) * (r : ℤ))
          = 4 * (p : ℤ) ^ δ * ((t₁ : ℤ) - (t₂ : ℤ)) * (r : ℤ) := by ring
        _ = 4 * (p : ℤ) ^ (δ + 1) * c := hc
        _ = 4 * (p : ℤ) ^ δ * ((p : ℤ) * c) := by rw [pow_succ]; ring
    have hr_nd : ¬ ((p : ℤ) ∣ (r : ℤ)) := by
      intro hrp
      have hp_dvd_s1 : (p : ℤ) ∣ (s₁ : ℤ) := by
        rw [hs1_eq]
        refine dvd_add hrp ?_
        have : (p : ℤ) ∣ (p : ℤ) ^ δ := dvd_pow_self _ (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right this 2) _
      have hp_dvd_diff : (p : ℤ) ∣ (s₁ : ℤ) ^ 2 - X := by
        refine dvd_trans ?_ hs₁.2
        have : (p : ℤ) ∣ (p : ℤ) ^ (δ + 1) := dvd_pow_self _ (by omega)
        simpa using dvd_mul_of_dvd_right this 4
      have : (p : ℤ) ∣ X := by
        have := dvd_sub (dvd_pow hp_dvd_s1 (by norm_num : 2 ≠ 0)) hp_dvd_diff
        simpa using this
      exact hnd this
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have ht_dvd : (p : ℤ) ∣ (t₁ : ℤ) - (t₂ : ℤ) :=
      (hp_int.dvd_or_dvd hpd).resolve_right hr_nd
    have ht_eq : t₁ = t₂ := by
      rcases ht_dvd with ⟨c, hc⟩
      have hc0 : c = 0 := by nlinarith
      rw [hc0, mul_zero] at hc
      omega
    calc s₁ = r + 2 * p ^ δ * t₁ := (Nat.mod_add_div s₁ (2 * p ^ δ)).symm
      _ = s₂ % (2 * p ^ δ) + 2 * p ^ δ * t₂ := by rw [hmod, ht_eq]
      _ = s₂ := Nat.mod_add_div s₂ (2 * p ^ δ)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    rcases hr.2 with ⟨q, hq⟩
    have hr_nd : ¬ ((p : ℤ) ∣ (r : ℤ)) := by
      intro hrp
      have hp_dvd_diff : (p : ℤ) ∣ (r : ℤ) ^ 2 - X := by
        refine dvd_trans ?_ ⟨q, hq⟩
        have : (p : ℤ) ∣ (p : ℤ) ^ δ := dvd_pow_self _ (by omega)
        simpa using dvd_mul_of_dvd_right this 4
      have : (p : ℤ) ∣ X := by
        have := dvd_sub (dvd_pow hrp (by norm_num : 2 ≠ 0)) hp_dvd_diff
        simpa using this
      exact hnd this
    have : Fact p.Prime := ⟨hp⟩
    have hr_ne : ((r : ℤ) : ZMod p) ≠ 0 := by
      intro h
      exact hr_nd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    let t_zmod : ZMod p := -(q : ZMod p) * ((r : ℤ) : ZMod p)⁻¹
    let t : ℕ := t_zmod.val
    have ht_lt : t < p := ZMod.val_lt t_zmod
    have ht_dvd : (p : ℤ) ∣ q + (t : ℤ) * (r : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have ht_cast : (t : ZMod p) = t_zmod := ZMod.natCast_zmod_val t_zmod
      rw [ht_cast]
      have hr_ne' : (r : ZMod p) ≠ 0 := by simpa using hr_ne
      dsimp [t_zmod]
      rw [Int.cast_natCast, neg_mul, neg_mul, mul_assoc, inv_mul_cancel₀ hr_ne', mul_one,
          add_neg_cancel]
    refine ⟨r + 2 * p ^ δ * t, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · calc r + 2 * p ^ δ * t < 2 * p ^ δ + 2 * p ^ δ * t := by omega
          _ = 2 * p ^ δ * (t + 1) := by ring
          _ ≤ 2 * p ^ δ * p := Nat.mul_le_mul_left _ ht_lt
          _ = 2 * p ^ (δ + 1) := by rw [pow_succ]; ring
      · rcases ht_dvd with ⟨c, hc⟩
        refine ⟨c + (p : ℤ) ^ (δ - 1) * (t : ℤ) ^ 2, ?_⟩
        have hpow : (p : ℤ) ^ (δ + 1) * (p : ℤ) ^ (δ - 1) = (p : ℤ) ^ δ * (p : ℤ) ^ δ := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        push_cast
        have hq' : (r : ℤ) ^ 2 - X = 4 * (p : ℤ) ^ δ * q := by simpa using hq
        calc ((r : ℤ) + 2 * (p : ℤ) ^ δ * (t : ℤ)) ^ 2 - X
            = ((r : ℤ) ^ 2 - X) + 4 * (p : ℤ) ^ δ * ((t : ℤ) * (r : ℤ)) +
                4 * ((p : ℤ) ^ δ * (p : ℤ) ^ δ) * (t : ℤ) ^ 2 := by ring
          _ = 4 * (p : ℤ) ^ δ * (q + (t : ℤ) * (r : ℤ)) +
                4 * ((p : ℤ) ^ (δ + 1) * (p : ℤ) ^ (δ - 1)) * (t : ℤ) ^ 2 := by rw [hq', hpow]; ring
          _ = 4 * (p : ℤ) ^ δ * ((p : ℤ) * c) +
                4 * ((p : ℤ) ^ (δ + 1) * (p : ℤ) ^ (δ - 1)) * (t : ℤ) ^ 2 := by rw [hc]
          _ = 4 * (p : ℤ) ^ (δ + 1) * (c + (p : ℤ) ^ (δ - 1) * (t : ℤ) ^ 2) := by rw [pow_succ]; ring
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr.1]

lemma nu_prime_pow_of_kronecker_ne_zero {p : ℕ} (hp : p.Prime) {δ : ℕ} (hδ : 1 ≤ δ)
    {X : ℤ} (hX : isDisc X) (hne : kroneckerPrime X p ≠ 0) :
    (nu (p ^ δ) X : ℤ) = 1 + kroneckerPrime X p := by
  have hnd := kroneckerPrime_ne_zero_not_dvd hp hne
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hδ
  induction m with
  | zero =>
    simpa using nu_prime hp hX
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 by omega]
    rw [nu_prime_pow_succ_of_not_dvd hp (by omega) hnd]
    exact ih (by omega)

lemma nu_prime_pow_of_dvd {p : ℕ} (hp : p.Prime) (δ : ℕ) {X : ℤ} (hd : (p : ℤ) ∣ X) :
    nu (p ^ (δ + 2)) X =
      if (p : ℤ) ^ 2 ∣ X then p * nu (p ^ δ) (X / (p : ℤ) ^ 2) else 0 := by
  have hp0 : 0 < p := hp.pos
  split_ifs with hd2
  · unfold nu
    have hcard :
        ((Finset.range (2 * p ^ (δ + 2))).filter
          (fun s : ℕ => (4 * ((p ^ (δ + 2) : ℕ) : ℤ)) ∣ (s : ℤ) ^ 2 - X)).card =
        ((Finset.range p ×ˢ
          (Finset.range (2 * p ^ δ)).filter
            (fun r : ℕ => (4 * ((p ^ δ : ℕ) : ℤ)) ∣ (r : ℤ) ^ 2 - X / (p : ℤ) ^ 2))).card := by
      apply Finset.card_bij (fun s _ => ((s / p) / (2 * p ^ δ), (s / p) % (2 * p ^ δ)))
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_range] at hs
        have hp_dvd_s : p ∣ s := by
          have hp_dvd_s2 : (p : ℤ) ∣ (s : ℤ) ^ 2 := by
            have h1 : (p : ℤ) ∣ (s : ℤ) ^ 2 - X := by
              refine dvd_trans ?_ hs.2
              have : (p : ℤ) ∣ (p : ℤ) ^ (δ + 2) := dvd_pow_self _ (by omega)
              simpa using dvd_mul_of_dvd_right this 4
            have := dvd_add h1 hd
            simpa using this
          have hp_int := Nat.prime_iff_prime_int.mp hp
          have := hp_int.dvd_of_dvd_pow hp_dvd_s2
          exact Int.natCast_dvd_natCast.mp this
        have hs_lt : s / p < 2 * p ^ (δ + 1) := by
          rw [Nat.div_lt_iff_lt_mul hp0]
          simpa [pow_succ, mul_assoc] using hs.1
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter]
        refine ⟨?_, Nat.mod_lt _ (by positivity), ?_⟩
        · rw [Nat.div_lt_iff_lt_mul (by positivity)]
          simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hs_lt
        · have hs_eq : (s : ℤ) = (p : ℤ) * ((s / p : ℕ) : ℤ) := by
            have := Nat.mul_div_cancel' hp_dvd_s; omega
          have h4d : (4 * ((p ^ δ : ℕ) : ℤ)) ∣ ((s / p : ℕ) : ℤ) ^ 2 - X / (p : ℤ) ^ 2 := by
            rcases hs.2 with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            have hp2_ne : (p : ℤ) ^ 2 ≠ 0 := by positivity
            apply mul_left_cancel₀ hp2_ne
            calc (p : ℤ) ^ 2 * (((s / p : ℕ) : ℤ) ^ 2 - X / (p : ℤ) ^ 2)
                = ((p : ℤ) * ((s / p : ℕ) : ℤ)) ^ 2 - (p : ℤ) ^ 2 * (X / (p : ℤ) ^ 2) := by ring
              _ = (s : ℤ) ^ 2 - X := by rw [← hs_eq, Int.mul_ediv_cancel' hd2]
              _ = 4 * ((p ^ (δ + 2) : ℕ) : ℤ) * c := hc
              _ = (p : ℤ) ^ 2 * (4 * ((p ^ δ : ℕ) : ℤ) * c) := by
                push_cast; rw [pow_add]; ring
          set u := s / p
          have hu_eq : (u : ℤ) = ((u % (2 * p ^ δ) : ℕ) : ℤ) +
              (2 * ((p ^ δ : ℕ) : ℤ)) * ((u / (2 * p ^ δ) : ℕ) : ℤ) := by
            calc (u : ℤ)
                = ((u % (2 * p ^ δ) + 2 * p ^ δ * (u / (2 * p ^ δ)) : ℕ) : ℤ) := by rw [Nat.mod_add_div]
              _ = ((u % (2 * p ^ δ) : ℕ) : ℤ) + (2 * ((p ^ δ : ℕ) : ℤ)) * ((u / (2 * p ^ δ) : ℕ) : ℤ) := by
                  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
          have hdiff : (u : ℤ) ^ 2 - ((u % (2 * p ^ δ) : ℕ) : ℤ) ^ 2 =
              4 * ((p ^ δ : ℕ) : ℤ) * (((u / (2 * p ^ δ) : ℕ) : ℤ) * ((u % (2 * p ^ δ) : ℕ) : ℤ) +
                ((p ^ δ : ℕ) : ℤ) * ((u / (2 * p ^ δ) : ℕ) : ℤ) ^ 2) := by
            rw [hu_eq]; ring
          have hsub : ((u % (2 * p ^ δ) : ℕ) : ℤ) ^ 2 - X / (p : ℤ) ^ 2 =
              ((u : ℤ) ^ 2 - X / (p : ℤ) ^ 2) - ((u : ℤ) ^ 2 - ((u % (2 * p ^ δ) : ℕ) : ℤ) ^ 2) := by
            ring
          rw [hsub]
          exact dvd_sub h4d ⟨_, hdiff⟩
      · intro s₁ hs₁ s₂ hs₂ heq
        simp only [Prod.mk.injEq] at heq
        simp only [Finset.mem_filter, Finset.mem_range] at hs₁ hs₂
        have hp_dvd : ∀ s : ℕ, (4 * ((p ^ (δ + 2) : ℕ) : ℤ)) ∣ (s : ℤ) ^ 2 - X → p ∣ s := by
          intro s hsd
          have h1 : (p : ℤ) ∣ (s : ℤ) ^ 2 - X := by
            refine dvd_trans ?_ hsd
            have : (p : ℤ) ∣ (p : ℤ) ^ (δ + 2) := dvd_pow_self _ (by omega)
            simpa using dvd_mul_of_dvd_right this 4
          have hp_dvd_s2 : (p : ℤ) ∣ (s : ℤ) ^ 2 := by
            have := dvd_add h1 hd; simpa using this
          exact Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hp_dvd_s2)
        have h1 := hp_dvd s₁ hs₁.2
        have h2 := hp_dvd s₂ hs₂.2
        have hu1 := Nat.div_add_mod (s₁ / p) (2 * p ^ δ)
        have hu2 := Nat.div_add_mod (s₂ / p) (2 * p ^ δ)
        have hd1 := Nat.mul_div_cancel' h1
        have hd2' := Nat.mul_div_cancel' h2
        have hdiv_eq : s₁ / p = s₂ / p := by
          rw [← hu1, ← hu2, heq.1, heq.2]
        calc s₁ = p * (s₁ / p) := hd1.symm
          _ = p * (s₂ / p) := by rw [hdiv_eq]
          _ = s₂ := hd2'
      · rintro ⟨q, r⟩ hqr
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hqr
        rcases hqr with ⟨hq_lt, hr_lt, hr_dvd⟩
        refine ⟨p * (2 * p ^ δ * q + r), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, ?_⟩
          · have h1 : 2 * p ^ δ * q + r < 2 * p ^ δ * p := by
              calc 2 * p ^ δ * q + r < 2 * p ^ δ * q + 2 * p ^ δ := by omega
                _ = 2 * p ^ δ * (q + 1) := by ring
                _ ≤ 2 * p ^ δ * p := Nat.mul_le_mul_left _ hq_lt
            calc p * (2 * p ^ δ * q + r) < p * (2 * p ^ δ * p) := Nat.mul_lt_mul_of_pos_left h1 hp0
              _ = 2 * p ^ (δ + 2) := by rw [pow_add]; ring
          · rcases hr_dvd with ⟨c, hc⟩
            refine ⟨c + ((q : ℤ) * (r : ℤ) + ((p ^ δ : ℕ) : ℤ) * (q : ℤ) ^ 2), ?_⟩
            have hXeq : X = (p : ℤ) ^ 2 * (X / (p : ℤ) ^ 2) := (Int.mul_ediv_cancel' hd2).symm
            push_cast
            calc ((p : ℤ) * (2 * (p : ℤ) ^ δ * (q : ℤ) + (r : ℤ))) ^ 2 - X
                = ((p : ℤ) * (2 * (p : ℤ) ^ δ * (q : ℤ) + (r : ℤ))) ^ 2 -
                    (p : ℤ) ^ 2 * (X / (p : ℤ) ^ 2) := by rw [Int.mul_ediv_cancel' hd2]
              _ = (p : ℤ) ^ 2 * (((r : ℤ) ^ 2 - X / (p : ℤ) ^ 2) +
                    4 * (p : ℤ) ^ δ * ((q : ℤ) * (r : ℤ) + (p : ℤ) ^ δ * (q : ℤ) ^ 2)) := by ring
              _ = (p : ℤ) ^ 2 * (4 * (p : ℤ) ^ δ * c +
                    4 * (p : ℤ) ^ δ * ((q : ℤ) * (r : ℤ) + (p : ℤ) ^ δ * (q : ℤ) ^ 2)) := by
                  have hc' : (r : ℤ) ^ 2 - X / (p : ℤ) ^ 2 = 4 * (p : ℤ) ^ δ * c := by simpa using hc
                  rw [hc']
              _ = 4 * (p : ℤ) ^ (δ + 2) * (c + ((q : ℤ) * (r : ℤ) + (p : ℤ) ^ δ * (q : ℤ) ^ 2)) := by
                  rw [pow_add]; ring
        · rw [Nat.mul_div_right _ hp0]
          ext
          · dsimp
            rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr_lt, add_zero]
          · dsimp
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    rw [hcard, Finset.card_product, Finset.card_range]
  · unfold nu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ hsd
    have h1 : (p : ℤ) ∣ (s : ℤ) ^ 2 - X := by
      refine dvd_trans ?_ hsd
      have : (p : ℤ) ∣ (p : ℤ) ^ (δ + 2) := dvd_pow_self _ (by omega)
      simpa using dvd_mul_of_dvd_right this 4
    have hp_dvd_s2 : (p : ℤ) ∣ (s : ℤ) ^ 2 := by
      have := dvd_add h1 hd; simpa using this
    have hp_dvd_s : (p : ℤ) ∣ (s : ℤ) := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hp_dvd_s2
    have hp2_dvd_s2 : (p : ℤ) ^ 2 ∣ (s : ℤ) ^ 2 := pow_dvd_pow_of_dvd hp_dvd_s 2
    have hp2_dvd_diff : (p : ℤ) ^ 2 ∣ (s : ℤ) ^ 2 - X := by
      refine dvd_trans ?_ hsd
      have : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ (δ + 2) := by
        rw [pow_add]; exact dvd_mul_left _ _
      simpa using dvd_mul_of_dvd_right this 4
    exact hd2 (by have := dvd_sub hp2_dvd_s2 hp2_dvd_diff; simpa using this)

lemma nu_prime_pow_rec {p : ℕ} (hp : p.Prime) (δ : ℕ) {X : ℤ} (hX : isDisc X) :
    (nu (p ^ (δ + 2)) X : ℚ) =
      (kroneckerPrime X p : ℚ) * (nu (p ^ (δ + 1)) X : ℚ) +
        if (p : ℤ) ^ 2 ∣ X then (p : ℚ) * (nu (p ^ δ) (X / (p : ℤ) ^ 2) : ℚ) else 0 := by
  by_cases hne : kroneckerPrime X p ≠ 0
  · have hnd := kroneckerPrime_ne_zero_not_dvd hp hne
    have hnd2 : ¬ ((p : ℤ) ^ 2 ∣ X) := fun h => hnd (dvd_trans (dvd_pow_self _ (by norm_num)) h)
    have h1 : (nu (p ^ (δ + 2)) X : ℚ) = 1 + (kroneckerPrime X p : ℚ) := by
      have := nu_prime_pow_of_kronecker_ne_zero hp (by omega : 1 ≤ δ + 2) hX hne
      exact_mod_cast this
    have h2 : (nu (p ^ (δ + 1)) X : ℚ) = 1 + (kroneckerPrime X p : ℚ) := by
      have := nu_prime_pow_of_kronecker_ne_zero hp (by omega : 1 ≤ δ + 1) hX hne
      exact_mod_cast this
    have hsq : (kroneckerPrime X p : ℚ) * (kroneckerPrime X p : ℚ) = 1 := by
      exact_mod_cast kroneckerPrime_sq_eq_one hp hne
    simp only [hnd2, ↓reduceIte, add_zero, h1, h2]
    linear_combination -hsq
  · push Not at hne
    have hd : (p : ℤ) ∣ X := by
      unfold kroneckerPrime at hne
      by_cases hp2 : p = 2
      · subst hp2
        simp only [↓reduceIte] at hne
        split_ifs at hne with h2
        · exact Int.dvd_of_emod_eq_zero h2
        · norm_num at hne
      · simp only [hp2, ↓reduceIte] at hne
        have : Fact p.Prime := ⟨hp⟩
        rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff,
            ZMod.intCast_zmod_eq_zero_iff_dvd] at hne
        exact hne
    rw [hne, Int.cast_zero, zero_mul, zero_add]
    rw [nu_prime_pow_of_dvd hp δ hd]
    split_ifs <;> push_cast <;> rfl

lemma nu_prime_pow_mul_sq {p : ℕ} (hp : p.Prime) (δ : ℕ) (X : ℤ) :
    nu (p ^ (δ + 2)) ((p : ℤ) ^ 2 * X) = p * nu (p ^ δ) X := by
  have hd : (p : ℤ) ∣ (p : ℤ) ^ 2 * X := dvd_mul_of_dvd_left (dvd_pow_self _ (by norm_num)) X
  have hd2 : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ 2 * X := dvd_mul_right _ _
  rw [nu_prime_pow_of_dvd hp δ hd, if_pos hd2]
  have hp2 : (p : ℤ) ^ 2 ≠ 0 := by have := hp.pos; positivity
  rw [Int.mul_ediv_cancel_left X hp2]

lemma nu_mul_sq_of_coprime {u m : ℕ} (hu : 1 ≤ u) (hcop : Nat.Coprime m u)
    {X : ℤ} (hX : isDisc X) :
    nu u ((m : ℤ) ^ 2 * X) = nu u X := by
  by_cases hu_odd : u % 2 = 1
  · have hX' : isDisc ((m : ℤ) ^ 2 * X) := isDisc_mul_sq m hX
    have : NeZero u := ⟨by omega⟩
    rw [nu_odd_eq_card_zmod hu_odd hX', nu_odd_eq_card_zmod hu_odd hX]
    let mu : (ZMod u)ˣ := ZMod.unitOfCoprime m hcop
    apply Finset.card_bij (fun t _ => (mu⁻¹ : ZMod u) * t)
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      have hmu : (mu : ZMod u) = (m : ZMod u) := ZMod.coe_unitOfCoprime m hcop
      have hsq : ((mu⁻¹ : ZMod u) * t) ^ 2 = (mu⁻¹ : ZMod u) ^ 2 * t ^ 2 := by ring
      rw [hsq, ht]
      push_cast
      rw [← hmu]
      calc (mu⁻¹ : ZMod u) ^ 2 * ((mu : ZMod u) ^ 2 * (X : ZMod u))
          = ((mu⁻¹ : ZMod u) * (mu : ZMod u)) ^ 2 * (X : ZMod u) := by ring
        _ = (X : ZMod u) := by simp
    · intro t₁ _ t₂ _ heq
      have := congrArg (fun x => (mu : ZMod u) * x) heq
      simpa [mul_assoc] using this
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨(mu : ZMod u) * t, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmu : (mu : ZMod u) = (m : ZMod u) := ZMod.coe_unitOfCoprime m hcop
      push_cast
      rw [mul_pow, ht, hmu]
  · have hm_odd : m % 2 = 1 := by
      have h2u : 2 ∣ u := by omega
      have h2m : ¬ (2 ∣ m) := fun h => by
        have := Nat.dvd_gcd h h2u
        rw [hcop] at this
        omega
      omega
    have hcop2u : Nat.Coprime m (2 * u) :=
      Nat.Coprime.mul_right (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hm_odd)) hcop
    have hcop4u : IsCoprime (m : ℤ) (4 * (u : ℤ)) := by
      have h4 : Nat.Coprime m (4 * u) :=
        Nat.Coprime.mul_right (by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
          exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hm_odd)).pow_right 2) hcop
      exact Nat.isCoprime_iff_coprime.mpr h4
    have hcop4u_sq : IsCoprime ((m : ℤ) ^ 2) (4 * (u : ℤ)) := hcop4u.pow_left
    unfold nu
    symm
    apply Finset.card_bij (fun s _ => (m * s) % (2 * u))
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
      refine ⟨Nat.mod_lt _ (by omega), ?_⟩
      have h1 : (4 * (u : ℤ)) ∣ ((m : ℤ) * (s : ℤ)) ^ 2 - (m : ℤ) ^ 2 * X := by
        have : ((m : ℤ) * (s : ℤ)) ^ 2 - (m : ℤ) ^ 2 * X = (m : ℤ) ^ 2 * ((s : ℤ) ^ 2 - X) := by ring
        rw [this]
        exact dvd_mul_of_dvd_right hs.2 _
      have hmod : ((m * s : ℕ) : ℤ) = (((m * s) % (2 * u) : ℕ) : ℤ) +
          (2 * (u : ℤ)) * (((m * s) / (2 * u) : ℕ) : ℤ) := by
        calc ((m * s : ℕ) : ℤ)
            = (((m * s) % (2 * u) + 2 * u * ((m * s) / (2 * u)) : ℕ) : ℤ) := by
              rw [Nat.mod_add_div]
          _ = (((m * s) % (2 * u) : ℕ) : ℤ) + (2 * (u : ℤ)) * (((m * s) / (2 * u) : ℕ) : ℤ) := by
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      have hdiff : ((m : ℤ) * (s : ℤ)) ^ 2 - (((m * s) % (2 * u) : ℕ) : ℤ) ^ 2 =
          4 * (u : ℤ) * ((((m * s) / (2 * u) : ℕ) : ℤ) * (((m * s) % (2 * u) : ℕ) : ℤ) +
            (u : ℤ) * (((m * s) / (2 * u) : ℕ) : ℤ) ^ 2) := by
        have : (m : ℤ) * (s : ℤ) = ((m * s : ℕ) : ℤ) := by push_cast; rfl
        rw [this, hmod]; ring
      have hsub : (((m * s) % (2 * u) : ℕ) : ℤ) ^ 2 - (m : ℤ) ^ 2 * X =
          (((m : ℤ) * (s : ℤ)) ^ 2 - (m : ℤ) ^ 2 * X) -
            (((m : ℤ) * (s : ℤ)) ^ 2 - (((m * s) % (2 * u) : ℕ) : ℤ) ^ 2) := by ring
      rw [hsub]
      exact dvd_sub h1 ⟨_, hdiff⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hs₁ hs₂
      have : NeZero (2 * u) := ⟨by omega⟩
      have hzm : ((m : ZMod (2 * u)) * (s₁ : ZMod (2 * u))) =
          ((m : ZMod (2 * u)) * (s₂ : ZMod (2 * u))) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
        exact heq
      let mu : (ZMod (2 * u))ˣ := ZMod.unitOfCoprime m hcop2u
      have hmu : (mu : ZMod (2 * u)) = (m : ZMod (2 * u)) := ZMod.coe_unitOfCoprime m hcop2u
      rw [← hmu] at hzm
      have hs_zm : (s₁ : ZMod (2 * u)) = (s₂ : ZMod (2 * u)) := by
        have := congrArg (fun x => (mu⁻¹ : ZMod (2 * u)) * x) hzm
        simpa [mul_assoc] using this
      have := congrArg ZMod.val hs_zm
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hs₁.1, Nat.mod_eq_of_lt hs₂.1] using this
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range] at ht
      have : NeZero (2 * u) := ⟨by omega⟩
      let mu : (ZMod (2 * u))ˣ := ZMod.unitOfCoprime m hcop2u
      let s := ((mu⁻¹ : ZMod (2 * u)) * (t : ZMod (2 * u))).val
      have hs_lt : s < 2 * u := ZMod.val_lt _
      have hms_mod : (m * s) % (2 * u) = t := by
        have hzm : ((m * s : ℕ) : ZMod (2 * u)) = (t : ZMod (2 * u)) := by
          push_cast
          have hmu : (mu : ZMod (2 * u)) = (m : ZMod (2 * u)) := ZMod.coe_unitOfCoprime m hcop2u
          rw [← hmu, ZMod.natCast_zmod_val]
          simp
        have := congrArg ZMod.val hzm
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ht.1] at this
        exact this
      refine ⟨s, ?_, hms_mod⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hs_lt, ?_⟩
      have hmod : ((m * s : ℕ) : ℤ) = (t : ℤ) + (2 * (u : ℤ)) * (((m * s) / (2 * u) : ℕ) : ℤ) := by
        calc ((m * s : ℕ) : ℤ)
            = (((m * s) % (2 * u) + 2 * u * ((m * s) / (2 * u)) : ℕ) : ℤ) := by
              rw [Nat.mod_add_div]
          _ = (t : ℤ) + (2 * (u : ℤ)) * (((m * s) / (2 * u) : ℕ) : ℤ) := by
              rw [hms_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      have hdiff : ((m : ℤ) * (s : ℤ)) ^ 2 - (t : ℤ) ^ 2 =
          4 * (u : ℤ) * ((((m * s) / (2 * u) : ℕ) : ℤ) * (t : ℤ) +
            (u : ℤ) * (((m * s) / (2 * u) : ℕ) : ℤ) ^ 2) := by
        have : (m : ℤ) * (s : ℤ) = ((m * s : ℕ) : ℤ) := by push_cast; rfl
        rw [this, hmod]; ring
      have hms_dvd : (4 * (u : ℤ)) ∣ (m : ℤ) ^ 2 * ((s : ℤ) ^ 2 - X) := by
        have : (m : ℤ) ^ 2 * ((s : ℤ) ^ 2 - X) =
            (((m : ℤ) * (s : ℤ)) ^ 2 - (t : ℤ) ^ 2) + ((t : ℤ) ^ 2 - (m : ℤ) ^ 2 * X) := by ring
        rw [this]
        exact dvd_add ⟨_, hdiff⟩ ht.2
      exact hcop4u_sq.symm.dvd_of_dvd_mul_left hms_dvd

lemma nu_mul_of_coprime_odd {u₁ u₂ : ℕ} (hu₁ : 1 ≤ u₁) (hu₂ : u₂ % 2 = 1)
    (hcop : Nat.Coprime u₁ u₂) {X : ℤ} (hX : isDisc X) :
    nu (u₁ * u₂) X = nu u₁ X * nu u₂ X := by
  have : NeZero u₂ := ⟨by omega⟩
  rw [nu_odd_eq_card_zmod hu₂ hX]
  have hcop2 : Nat.Coprime (2 * u₁) u₂ :=
    Nat.Coprime.mul_left (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hu₂)) hcop
  have hcop4 : IsCoprime (4 * (u₁ : ℤ)) (u₂ : ℤ) := by
    have : Nat.Coprime (4 * u₁) u₂ :=
      Nat.Coprime.mul_left (by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hu₂)).pow_left 2) hcop
    exact Nat.isCoprime_iff_coprime.mpr this
  unfold nu
  rw [← Finset.card_product]
  refine Finset.card_bij (fun s _ => (s % (2 * u₁), (s : ZMod u₂))) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and]
    refine ⟨⟨Nat.mod_lt s (by omega), ?_⟩, ?_⟩
    · have hd1 : (4 * (u₁ : ℤ)) ∣ (s : ℤ) ^ 2 - X := by
        refine dvd_trans ?_ hs.2
        push_cast; exact ⟨(u₂ : ℤ), by ring⟩
      have hmod : (s : ℤ) = ((s % (2 * u₁) : ℕ) : ℤ) + (2 * (u₁ : ℤ)) * ((s / (2 * u₁) : ℕ) : ℤ) := by
        calc (s : ℤ)
            = ((s % (2 * u₁) + 2 * u₁ * (s / (2 * u₁)) : ℕ) : ℤ) := by rw [Nat.mod_add_div]
          _ = ((s % (2 * u₁) : ℕ) : ℤ) + (2 * (u₁ : ℤ)) * ((s / (2 * u₁) : ℕ) : ℤ) := by
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      have hdiff : (s : ℤ) ^ 2 - ((s % (2 * u₁) : ℕ) : ℤ) ^ 2 =
          4 * (u₁ : ℤ) * (((s / (2 * u₁) : ℕ) : ℤ) * ((s % (2 * u₁) : ℕ) : ℤ) +
            (u₁ : ℤ) * ((s / (2 * u₁) : ℕ) : ℤ) ^ 2) := by
        rw [hmod]; ring
      have hsub : ((s % (2 * u₁) : ℕ) : ℤ) ^ 2 - X =
          ((s : ℤ) ^ 2 - X) - ((s : ℤ) ^ 2 - ((s % (2 * u₁) : ℕ) : ℤ) ^ 2) := by ring
      rw [hsub]
      exact dvd_sub hd1 ⟨_, hdiff⟩
    · have hd2 : (u₂ : ℤ) ∣ (s : ℤ) ^ 2 - X := by
        refine dvd_trans ?_ hs.2
        push_cast; exact ⟨4 * (u₁ : ℤ), by ring⟩
      rw [← sub_eq_zero]
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((s : ℤ) ^ 2 - X) u₂).mpr hd2
      simpa using this
  · intro s₁ hs₁ s₂ hs₂ heq
    simp only [Prod.mk.injEq] at heq
    simp only [Finset.mem_filter, Finset.mem_range] at hs₁ hs₂
    have h1 : s₁ ≡ s₂ [MOD 2 * u₁] := heq.1
    have h2 : s₁ ≡ s₂ [MOD u₂] := (ZMod.natCast_eq_natCast_iff s₁ s₂ u₂).mp heq.2
    have h12 : s₁ ≡ s₂ [MOD (2 * u₁) * u₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop2).mp ⟨h1, h2⟩
    have hlt1 : s₁ < (2 * u₁) * u₂ := by rw [mul_assoc]; exact hs₁.1
    have hlt2 : s₂ < (2 * u₁) * u₂ := by rw [mul_assoc]; exact hs₂.1
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h12
  · rintro ⟨s₁, t₂⟩ hst
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
      true_and] at hst
    rcases hst with ⟨⟨hs1_lt, hs1_dvd⟩, ht2⟩
    let cr := Nat.chineseRemainder hcop2 s₁ t₂.val
    let s := cr.1 % (2 * u₁ * u₂)
    have hs_mod1 : s % (2 * u₁) = s₁ := by
      have h1 : s ≡ cr.1 [MOD 2 * u₁] := by
        have : s ≡ cr.1 [MOD 2 * u₁ * u₂] := Nat.mod_modEq cr.1 (2 * u₁ * u₂)
        exact this.of_dvd (dvd_mul_right _ _)
      have h2 : cr.1 ≡ s₁ [MOD 2 * u₁] := cr.2.1
      have h3 : s ≡ s₁ [MOD 2 * u₁] := h1.trans h2
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hs1_lt] at h3
    have hs_mod2 : (s : ZMod u₂) = t₂ := by
      have h1 : s ≡ cr.1 [MOD u₂] := by
        have : s ≡ cr.1 [MOD 2 * u₁ * u₂] := Nat.mod_modEq cr.1 (2 * u₁ * u₂)
        exact this.of_dvd (dvd_mul_left _ _)
      have h2 : cr.1 ≡ t₂.val [MOD u₂] := cr.2.2
      have h3 : s ≡ t₂.val [MOD u₂] := h1.trans h2
      rw [(ZMod.natCast_eq_natCast_iff s t₂.val u₂).mpr h3, ZMod.natCast_zmod_val]
    refine ⟨s, ?_, Prod.ext hs_mod1 hs_mod2⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    have hu2_pos : 0 < u₂ := by omega
    refine ⟨by rw [← mul_assoc]; exact Nat.mod_lt _ (by positivity), ?_⟩
    have hd1 : (4 * (u₁ : ℤ)) ∣ (s : ℤ) ^ 2 - X := by
      have hmod : (s : ℤ) = (s₁ : ℤ) + (2 * (u₁ : ℤ)) * ((s / (2 * u₁) : ℕ) : ℤ) := by
        calc (s : ℤ)
            = ((s % (2 * u₁) + 2 * u₁ * (s / (2 * u₁)) : ℕ) : ℤ) := by rw [Nat.mod_add_div]
          _ = (s₁ : ℤ) + (2 * (u₁ : ℤ)) * ((s / (2 * u₁) : ℕ) : ℤ) := by
              rw [hs_mod1, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      have hdiff : (s : ℤ) ^ 2 - (s₁ : ℤ) ^ 2 =
          4 * (u₁ : ℤ) * (((s / (2 * u₁) : ℕ) : ℤ) * (s₁ : ℤ) +
            (u₁ : ℤ) * ((s / (2 * u₁) : ℕ) : ℤ) ^ 2) := by
        rw [hmod]; ring
      have : (s : ℤ) ^ 2 - X = ((s : ℤ) ^ 2 - (s₁ : ℤ) ^ 2) + ((s₁ : ℤ) ^ 2 - X) := by ring
      rw [this]
      exact dvd_add ⟨_, hdiff⟩ hs1_dvd
    have hd2 : (u₂ : ℤ) ∣ (s : ℤ) ^ 2 - X := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [hs_mod2, ht2]
    have := hcop4.mul_dvd hd1 hd2
    simpa [mul_assoc] using this

lemma nu_mul_of_coprime {u₁ u₂ : ℕ} (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂)
    (hcop : Nat.Coprime u₁ u₂) {X : ℤ} (hX : isDisc X) :
    nu (u₁ * u₂) X = nu u₁ X * nu u₂ X := by
  by_cases h2 : u₂ % 2 = 1
  · exact nu_mul_of_coprime_odd hu₁ h2 hcop hX
  · have h1 : u₁ % 2 = 1 := by
      have h2u2 : 2 ∣ u₂ := by omega
      have h2u1 : ¬ (2 ∣ u₁) := fun h => by
        have := Nat.dvd_gcd h h2u2
        rw [hcop] at this
        omega
      omega
    rw [mul_comm u₁ u₂, mul_comm (nu u₁ X) (nu u₂ X)]
    exact nu_mul_of_coprime_odd hu₂ h1 hcop.symm hX

/-! ### Section 4: Quadruple formula for `W`, multiplicativity (C4), and prime case (C5) -/

def W (k N : ℕ) (c : ℤ → ℚ) (D : ℤ) : ℚ :=
  VNStar k N (VN k N c) D

def quads (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((N.divisors ×ˢ N.divisors) ×ˢ (N.divisors ×ˢ N.divisors)).filter
    (fun q => q.1.1 * q.1.2 * q.2.1 * q.2.2 = N ∧ Nat.Coprime q.1.2 q.2.1)

def W_quad (k N : ℕ) (c : ℤ → ℚ) (D : ℤ) : ℚ :=
  if isDisc D then
    ∑ q ∈ quads N,
      if (q.2.1 : ℤ) ^ 2 ∣ D then
        ((q.2.1 * q.2.2 : ℕ) : ℚ) ^ (k - 2) * ((q.1.1 * q.2.1 : ℕ) : ℚ) ^ (k - 1) *
          (nu q.2.2 (D / (q.2.1 : ℤ) ^ 2) : ℚ) *
          c ((q.1.2 : ℤ) ^ 2 * (D / (q.2.1 : ℤ) ^ 2))
      else 0
  else 0

lemma W_eq_W_quad (k : ℕ) {N : ℕ} (hN : 1 ≤ N) (c : ℤ → ℚ) (D : ℤ) :
    W k N c D = W_quad k N c D := by
  have hN0 : N ≠ 0 := by omega
  unfold W W_quad VNStar
  by_cases hD : isDisc D
  · simp only [hD, ↓reduceIte]
    have hstep1 :
        ∑ d ∈ N.divisors,
          ((d : ℚ) ^ (k - 2)) *
            ∑ s ∈ Finset.range (2 * d),
              (if (4 * (d : ℤ)) ∣ (s : ℤ) ^ 2 - D then
                VN k N c (((N / d : ℕ) : ℤ) ^ 2 * D) (((N / d : ℕ) : ℤ) * (s : ℤ))
              else 0) =
        ∑ d ∈ N.divisors, ∑ e ∈ N.divisors,
          ((d : ℚ) ^ (k - 2)) * ((e : ℚ) ^ (k - 1)) *
            (((Finset.range (2 * d)).filter (fun s : ℕ =>
              (4 * (d : ℤ)) ∣ (s : ℤ) ^ 2 - D ∧
              e ∣ Int.gcd (((N / d : ℕ) : ℤ) * (s : ℤ)) N ∧
              (4 * (N : ℤ) * (e : ℤ)) ∣ (((N / d : ℕ) : ℤ) * (s : ℤ)) ^ 2 -
                (((N / d : ℕ) : ℤ) ^ 2 * D))).card : ℚ) *
            c ((((N / d : ℕ) : ℤ) ^ 2 * D) / ((e : ℤ) ^ 2)) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd_dvd : d ∣ N := Nat.dvd_of_mem_divisors hd
      have hm_mul : (N / d) * d = N := Nat.div_mul_cancel hd_dvd
      have hinner :
          ∑ s ∈ Finset.range (2 * d),
            (if (4 * (d : ℤ)) ∣ (s : ℤ) ^ 2 - D then
              VN k N c (((N / d : ℕ) : ℤ) ^ 2 * D) (((N / d : ℕ) : ℤ) * (s : ℤ))
            else 0) =
          ∑ s ∈ Finset.range (2 * d), ∑ e ∈ N.divisors,
            if (4 * (d : ℤ)) ∣ (s : ℤ) ^ 2 - D ∧
               e ∣ Int.gcd (((N / d : ℕ) : ℤ) * (s : ℤ)) N ∧
               (4 * (N : ℤ) * (e : ℤ)) ∣ (((N / d : ℕ) : ℤ) * (s : ℤ)) ^ 2 -
                 (((N / d : ℕ) : ℤ) ^ 2 * D) then
              ((e : ℚ) ^ (k - 1)) * c ((((N / d : ℕ) : ℤ) ^ 2 * D) / ((e : ℤ) ^ 2))
            else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases h4d : (4 * (d : ℤ)) ∣ (s : ℤ) ^ 2 - D
        · simp only [h4d, ↓reduceIte, true_and]
          unfold VN
          have h4N : (4 * (N : ℤ)) ∣ (((N / d : ℕ) : ℤ) * (s : ℤ)) ^ 2 -
              (((N / d : ℕ) : ℤ) ^ 2 * D) := by
            rcases h4d with ⟨q, hq⟩
            refine ⟨((N / d : ℕ) : ℤ) * q, ?_⟩
            have hN_eq : (N : ℤ) = ((N / d : ℕ) : ℤ) * (d : ℤ) := by exact_mod_cast hm_mul.symm
            rw [hN_eq]
            calc (((N / d : ℕ) : ℤ) * (s : ℤ)) ^ 2 - ((N / d : ℕ) : ℤ) ^ 2 * D
                = ((N / d : ℕ) : ℤ) ^ 2 * ((s : ℤ) ^ 2 - D) := by ring
              _ = ((N / d : ℕ) : ℤ) ^ 2 * (4 * (d : ℤ) * q) := by rw [hq]
              _ = 4 * (((N / d : ℕ) : ℤ) * (d : ℤ)) * (((N / d : ℕ) : ℤ) * q) := by ring
          simp only [h4N, ↓reduceIte]
          have hsub : (Int.gcd (((N / d : ℕ) : ℤ) * (s : ℤ)) N).divisors ⊆ N.divisors := by
            intro e he
            rw [Nat.mem_divisors] at he ⊢
            exact ⟨dvd_trans he.1 (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)), hN0⟩
          rw [← Finset.sum_subset hsub]
          · apply Finset.sum_congr rfl
            intro e he
            have hed : e ∣ Int.gcd (((N / d : ℕ) : ℤ) * (s : ℤ)) N := Nat.dvd_of_mem_divisors he
            simp only [hed, true_and]
          · intro e he hnot
            have : ¬ (e ∣ Int.gcd (((N / d : ℕ) : ℤ) * (s : ℤ)) N) := by
              intro h
              have hgcd_pos : Int.gcd (((N / d : ℕ) : ℤ) * (s : ℤ)) N ≠ 0 := by
                intro hz
                have : (N : ℤ) = 0 := by
                  have h1 : Int.gcd (((N / d : ℕ) : ℤ) * (s : ℤ)) N = 0 := hz
                  have := Int.gcd_eq_zero_iff.mp h1
                  exact_mod_cast this.2
                omega
              exact hnot (Nat.mem_divisors.mpr ⟨h, hgcd_pos⟩)
            simp only [this, false_and, ↓reduceIte]
        · simp [h4d]
      rw [hinner, Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hstep1, ← Finset.sum_product']
    have hcount_eq : ∀ d ∈ N.divisors, ∀ e ∈ N.divisors,
        let m := N / d
        let g := Nat.gcd e m
        let a := m / g
        let b := e / g
        (((Finset.range (2 * d)).filter (fun s : ℕ =>
          (4 * (d : ℤ)) ∣ (s : ℤ) ^ 2 - D ∧
          e ∣ Int.gcd (((N / d : ℕ) : ℤ) * (s : ℤ)) N ∧
          (4 * (N : ℤ) * (e : ℤ)) ∣ (((N / d : ℕ) : ℤ) * (s : ℤ)) ^ 2 -
            (((N / d : ℕ) : ℤ) ^ 2 * D))).card : ℚ) =
        if b ∣ d ∧ (b : ℤ) ^ 2 ∣ D then (nu (d / b) (D / (b : ℤ) ^ 2) : ℚ) else 0 := by
      intro d hd e he
      dsimp only
      set m := N / d
      set g := Nat.gcd e m
      set a := m / g
      set b := e / g
      have hd_dvd : d ∣ N := Nat.dvd_of_mem_divisors hd
      have he_dvd : e ∣ N := Nat.dvd_of_mem_divisors he
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have he_pos : 0 < e := Nat.pos_of_mem_divisors he
      have hm_mul : m * d = N := Nat.div_mul_cancel hd_dvd
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · rw [h0, zero_mul] at hm_mul; omega
        · exact hpos
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m he_pos
      have ha_mul : g * a = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right e m)
      have hb_mul : g * b = e := Nat.mul_div_cancel' (Nat.gcd_dvd_left e m)
      have hb_pos : 0 < b := by
        rcases Nat.eq_zero_or_pos b with h0 | hpos
        · rw [h0, mul_zero] at hb_mul; omega
        · exact hpos
      have ha_pos : 0 < a := by
        rcases Nat.eq_zero_or_pos a with h0 | hpos
        · rw [h0, mul_zero] at ha_mul; omega
        · exact hpos
      have hcop_ba : Nat.Coprime b a := by
        have := Nat.coprime_div_gcd_div_gcd hg_pos
        exact this
      have hb_dvd_d : b ∣ d := by
        have h1 : g * b ∣ g * (a * d) := by
          rw [hb_mul, ← mul_assoc, ha_mul, hm_mul]; exact he_dvd
        have h2 : b ∣ a * d := (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
        exact hcop_ba.dvd_of_dvd_mul_left h2
      have hcond_iff : ∀ s : ℕ,
          ((4 * (d : ℤ)) ∣ (s : ℤ) ^ 2 - D ∧
           e ∣ Int.gcd ((m : ℤ) * (s : ℤ)) N ∧
           (4 * (N : ℤ) * (e : ℤ)) ∣ ((m : ℤ) * (s : ℤ)) ^ 2 - ((m : ℤ) ^ 2 * D)) ↔
          (b ∣ s ∧ (4 * (d : ℤ) * (b : ℤ)) ∣ (s : ℤ) ^ 2 - D) := by
        intro s
        have he_gcd : (e ∣ Int.gcd ((m : ℤ) * (s : ℤ)) N) ↔ (b ∣ s) := by
          have hN_part : e ∣ N := he_dvd
          have hgcd_nat : Int.gcd ((m : ℤ) * (s : ℤ)) N = Nat.gcd (m * s) N := by
            unfold Int.gcd
            rw [← Nat.cast_mul, Int.natAbs_natCast, Int.natAbs_natCast]
          rw [hgcd_nat, Nat.dvd_gcd_iff]
          refine ⟨fun h => ?_, fun h => ⟨?_, hN_part⟩⟩
          · have h1 : g * b ∣ g * (a * s) := by
              rw [hb_mul, ← mul_assoc, ha_mul]; exact h.1
            have h2 : b ∣ a * s := (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
            exact hcop_ba.dvd_of_dvd_mul_left h2
          · rw [← hb_mul, ← ha_mul, mul_assoc]
            exact Nat.mul_dvd_mul_left g (dvd_mul_of_dvd_right h a)
        have h4_iff : ((4 * (d : ℤ)) ∣ (s : ℤ) ^ 2 - D ∧
            (4 * (N : ℤ) * (e : ℤ)) ∣ ((m : ℤ) * (s : ℤ)) ^ 2 - ((m : ℤ) ^ 2 * D)) ↔
            (4 * (d : ℤ) * (b : ℤ)) ∣ (s : ℤ) ^ 2 - D := by
          have hN_eq : (N : ℤ) = (m : ℤ) * (d : ℤ) := by exact_mod_cast hm_mul.symm
          have hm_eq : (m : ℤ) = (g : ℤ) * (a : ℤ) := by exact_mod_cast ha_mul.symm
          have he_eq : (e : ℤ) = (g : ℤ) * (b : ℤ) := by exact_mod_cast hb_mul.symm
          constructor
          · rintro ⟨h4d, h4Ne⟩
            rcases h4d with ⟨q, hq⟩
            have hdiv : (b : ℤ) ∣ (a : ℤ) * q := by
              rcases h4Ne with ⟨c, hc⟩
              refine ⟨c, ?_⟩
              have hpos : (4 * (d : ℤ) * (m : ℤ) * (g : ℤ)) ≠ 0 := by positivity
              apply mul_left_cancel₀ hpos
              calc 4 * (d : ℤ) * (m : ℤ) * (g : ℤ) * ((a : ℤ) * q)
                  = (m : ℤ) ^ 2 * (4 * (d : ℤ) * q) := by rw [hm_eq]; ring
                _ = (m : ℤ) ^ 2 * ((s : ℤ) ^ 2 - D) := by rw [hq]
                _ = ((m : ℤ) * (s : ℤ)) ^ 2 - (m : ℤ) ^ 2 * D := by ring
                _ = 4 * (N : ℤ) * (e : ℤ) * c := hc
                _ = 4 * (d : ℤ) * (m : ℤ) * (g : ℤ) * ((b : ℤ) * c) := by rw [hN_eq, he_eq]; ring
            have hbq : (b : ℤ) ∣ q :=
              (Nat.isCoprime_iff_coprime.mpr hcop_ba).dvd_of_dvd_mul_left hdiv
            rcases hbq with ⟨q', hq'⟩
            refine ⟨q', ?_⟩
            rw [hq, hq']; ring
          · intro h4db
            refine ⟨dvd_trans (dvd_mul_right _ _) h4db, ?_⟩
            rcases h4db with ⟨q, hq⟩
            refine ⟨(a : ℤ) * q, ?_⟩
            calc ((m : ℤ) * (s : ℤ)) ^ 2 - (m : ℤ) ^ 2 * D
                = (m : ℤ) ^ 2 * ((s : ℤ) ^ 2 - D) := by ring
              _ = (m : ℤ) ^ 2 * (4 * (d : ℤ) * (b : ℤ) * q) := by rw [hq]
              _ = 4 * (N : ℤ) * (e : ℤ) * ((a : ℤ) * q) := by rw [hN_eq, he_eq, hm_eq]; ring
        rw [he_gcd]
        tauto
      by_cases hb2 : (b : ℤ) ^ 2 ∣ D
      · rw [if_pos ⟨hb_dvd_d, hb2⟩]
        apply congrArg (fun n : ℕ => (n : ℚ))
        unfold nu
        refine Finset.card_bij (fun s _ => s / b) ?_ ?_ ?_
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
          have hc := (hcond_iff s).mp hs.2
          refine ⟨?_, ?_⟩
          · rw [Nat.div_lt_iff_lt_mul hb_pos]
            have : 2 * (d / b) * b = 2 * d := by
              rw [mul_assoc, Nat.div_mul_cancel hb_dvd_d]
            omega
          · rcases hc.2 with ⟨q, hq⟩
            refine ⟨q, ?_⟩
            have hs_eq : (s : ℤ) = (b : ℤ) * ((s / b : ℕ) : ℤ) := by
              have := Nat.mul_div_cancel' hc.1; omega
            have hd_eq : (d : ℤ) = (b : ℤ) * ((d / b : ℕ) : ℤ) := by
              have := Nat.mul_div_cancel' hb_dvd_d; omega
            have hb2_ne : (b : ℤ) ^ 2 ≠ 0 := by positivity
            apply mul_left_cancel₀ hb2_ne
            calc (b : ℤ) ^ 2 * (((s / b : ℕ) : ℤ) ^ 2 - D / (b : ℤ) ^ 2)
                = ((b : ℤ) * ((s / b : ℕ) : ℤ)) ^ 2 - (b : ℤ) ^ 2 * (D / (b : ℤ) ^ 2) := by ring
              _ = (s : ℤ) ^ 2 - D := by rw [← hs_eq, Int.mul_ediv_cancel' hb2]
              _ = 4 * (d : ℤ) * (b : ℤ) * q := hq
              _ = (b : ℤ) ^ 2 * (4 * ((d / b : ℕ) : ℤ) * q) := by rw [hd_eq]; ring
        · intro s₁ hs₁ s₂ hs₂ heq
          simp only [Finset.mem_filter, Finset.mem_range] at hs₁ hs₂
          have h1 := ((hcond_iff s₁).mp hs₁.2).1
          have h2 := ((hcond_iff s₂).mp hs₂.2).1
          calc s₁ = b * (s₁ / b) := (Nat.mul_div_cancel' h1).symm
            _ = b * (s₂ / b) := by rw [heq]
            _ = s₂ := Nat.mul_div_cancel' h2
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_range] at hr
          refine ⟨b * r, ?_, Nat.mul_div_right r hb_pos⟩
          simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, (hcond_iff (b * r)).mpr ⟨dvd_mul_right b r, ?_⟩⟩
          · calc b * r < b * (2 * (d / b)) := Nat.mul_lt_mul_of_pos_left hr.1 hb_pos
              _ = 2 * (b * (d / b)) := by ring
              _ = 2 * d := by rw [Nat.mul_div_cancel' hb_dvd_d]
          · rcases hr.2 with ⟨q, hq⟩
            refine ⟨q, ?_⟩
            have hd_eq : (d : ℤ) = (b : ℤ) * ((d / b : ℕ) : ℤ) := by
              have := Nat.mul_div_cancel' hb_dvd_d; omega
            have hD_eq : D = (b : ℤ) ^ 2 * (D / (b : ℤ) ^ 2) := (Int.mul_ediv_cancel' hb2).symm
            push_cast
            calc ((b : ℤ) * (r : ℤ)) ^ 2 - D
                = (b : ℤ) ^ 2 * (r : ℤ) ^ 2 - (b : ℤ) ^ 2 * (D / (b : ℤ) ^ 2) := by
                  rw [mul_pow, Int.mul_ediv_cancel' hb2]
              _ = (b : ℤ) ^ 2 * ((r : ℤ) ^ 2 - D / (b : ℤ) ^ 2) := by ring
              _ = (b : ℤ) ^ 2 * (4 * ((d / b : ℕ) : ℤ) * q) := by rw [hq]
              _ = 4 * (d : ℤ) * (b : ℤ) * q := by rw [hd_eq]; ring
      · rw [if_neg (fun h => hb2 h.2)]
        rw [Nat.cast_eq_zero]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s _ hs
        have hc := (hcond_iff s).mp hs
        have hbs : (b : ℤ) ∣ (s : ℤ) := Int.natCast_dvd_natCast.mpr hc.1
        have hb2_s2 : (b : ℤ) ^ 2 ∣ (s : ℤ) ^ 2 := pow_dvd_pow_of_dvd hbs 2
        have hb2_diff : (b : ℤ) ^ 2 ∣ (s : ℤ) ^ 2 - D := by
          refine dvd_trans ?_ hc.2
          have hd_eq : (d : ℤ) = (b : ℤ) * ((d / b : ℕ) : ℤ) := by
            have := Nat.mul_div_cancel' hb_dvd_d; omega
          rw [hd_eq]
          exact ⟨4 * ((d / b : ℕ) : ℤ), by ring⟩
        exact hb2 (by have := dvd_sub hb2_s2 hb2_diff; simpa using this)
    apply Finset.sum_bij (fun de _ =>
      let d := de.1
      let e := de.2
      let m := N / d
      let g := Nat.gcd e m
      ((g, m / g), (e / g, d / (e / g))))
    · intro de hde
      simp only [Finset.mem_product] at hde
      rcases hde with ⟨hd, he⟩
      have hd_dvd : de.1 ∣ N := Nat.dvd_of_mem_divisors hd
      have he_dvd : de.2 ∣ N := Nat.dvd_of_mem_divisors he
      have hd_pos : 0 < de.1 := Nat.pos_of_mem_divisors hd
      have he_pos : 0 < de.2 := Nat.pos_of_mem_divisors he
      set m := N / de.1
      set g := Nat.gcd de.2 m
      set a := m / g
      set b := de.2 / g
      have hm_mul : m * de.1 = N := Nat.div_mul_cancel hd_dvd
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m he_pos
      have ha_mul : g * a = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right de.2 m)
      have hb_mul : g * b = de.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left de.2 m)
      have hcop_ba : Nat.Coprime b a := Nat.coprime_div_gcd_div_gcd hg_pos
      have hb_dvd_d : b ∣ de.1 := by
        have h1 : g * b ∣ g * (a * de.1) := by
          rw [hb_mul, ← mul_assoc, ha_mul, hm_mul]; exact he_dvd
        exact hcop_ba.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg_pos).mp h1)
      have hprod : g * a * b * (de.1 / b) = N := by
        rw [ha_mul, mul_assoc, Nat.mul_div_cancel' hb_dvd_d, hm_mul]
      simp only [quads, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
      refine ⟨⟨⟨⟨?_, hN0⟩, ⟨?_, hN0⟩⟩, ⟨⟨?_, hN0⟩, ⟨?_, hN0⟩⟩⟩, hprod, hcop_ba.symm⟩
      · change g ∣ N; exact ⟨a * b * (de.1 / b), hprod.symm.trans (by ring)⟩
      · change a ∣ N; exact ⟨g * b * (de.1 / b), hprod.symm.trans (by ring)⟩
      · change b ∣ N; exact ⟨g * a * (de.1 / b), hprod.symm.trans (by ring)⟩
      · change de.1 / b ∣ N; exact ⟨g * a * b, hprod.symm.trans (by ring)⟩
    · intro de₁ hde₁ de₂ hde₂ heq
      simp only [Prod.mk.injEq] at heq
      simp only [Finset.mem_product] at hde₁ hde₂
      rcases heq with ⟨⟨hg, ha⟩, ⟨hb, hu⟩⟩
      have hd1_dvd : de₁.1 ∣ N := Nat.dvd_of_mem_divisors hde₁.1
      have hd2_dvd : de₂.1 ∣ N := Nat.dvd_of_mem_divisors hde₂.1
      have he1_dvd : de₁.2 ∣ N := Nat.dvd_of_mem_divisors hde₁.2
      have he2_dvd : de₂.2 ∣ N := Nat.dvd_of_mem_divisors hde₂.2
      have hg1_pos : 0 < Nat.gcd de₁.2 (N / de₁.1) :=
        Nat.gcd_pos_of_pos_left _ (Nat.pos_of_mem_divisors hde₁.2)
      have hg2_pos : 0 < Nat.gcd de₂.2 (N / de₂.1) :=
        Nat.gcd_pos_of_pos_left _ (Nat.pos_of_mem_divisors hde₂.2)
      have he_eq : de₁.2 = de₂.2 := by
        have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left de₁.2 (N / de₁.1))
        have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left de₂.2 (N / de₂.1))
        rw [← h1, ← h2, hb, hg]
      have hb1_dvd : de₁.2 / Nat.gcd de₁.2 (N / de₁.1) ∣ de₁.1 := by
        have h1 : Nat.gcd de₁.2 (N / de₁.1) * (de₁.2 / Nat.gcd de₁.2 (N / de₁.1)) ∣
            Nat.gcd de₁.2 (N / de₁.1) * ((N / de₁.1 / Nat.gcd de₁.2 (N / de₁.1)) * de₁.1) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), ← mul_assoc,
              Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), Nat.div_mul_cancel hd1_dvd]
          exact he1_dvd
        exact (Nat.coprime_div_gcd_div_gcd hg1_pos).dvd_of_dvd_mul_left
          ((Nat.mul_dvd_mul_iff_left hg1_pos).mp h1)
      have hb2_dvd : de₂.2 / Nat.gcd de₂.2 (N / de₂.1) ∣ de₂.1 := by
        have h1 : Nat.gcd de₂.2 (N / de₂.1) * (de₂.2 / Nat.gcd de₂.2 (N / de₂.1)) ∣
            Nat.gcd de₂.2 (N / de₂.1) * ((N / de₂.1 / Nat.gcd de₂.2 (N / de₂.1)) * de₂.1) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), ← mul_assoc,
              Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), Nat.div_mul_cancel hd2_dvd]
          exact he2_dvd
        exact (Nat.coprime_div_gcd_div_gcd hg2_pos).dvd_of_dvd_mul_left
          ((Nat.mul_dvd_mul_iff_left hg2_pos).mp h1)
      have hd_eq : de₁.1 = de₂.1 := by
        have h1 := Nat.mul_div_cancel' hb1_dvd
        have h2 := Nat.mul_div_cancel' hb2_dvd
        rw [← h1, ← h2, hu, hb]
      exact Prod.ext hd_eq he_eq
    · rintro ⟨⟨g, a⟩, ⟨b, u⟩⟩ hq
      simp only [quads, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hq
      rcases hq with ⟨⟨⟨⟨hg, _⟩, ⟨ha, _⟩⟩, ⟨⟨hb, _⟩, ⟨hu, _⟩⟩⟩, hprod, hcop⟩
      have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg (by omega)
      have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hb (by omega)
      have hu_pos : 0 < u := Nat.pos_of_dvd_of_pos hu (by omega)
      refine ⟨(b * u, g * b), ?_, ?_⟩
      · simp only [Finset.mem_product, Nat.mem_divisors]
        refine ⟨⟨⟨g * a, by linarith [hprod]⟩, hN0⟩, ⟨⟨a * u, by linarith [hprod]⟩, hN0⟩⟩
      · have hNd : N / (b * u) = g * a := by
          rw [← hprod, mul_assoc (g * a), Nat.mul_div_cancel _ (by positivity)]
        have hgcd : Nat.gcd (g * b) (g * a) = g := by
          rw [Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one]
        dsimp only
        rw [hNd, hgcd, Nat.mul_div_right a hg_pos, Nat.mul_div_right b hg_pos,
            Nat.mul_div_right u hb_pos]
    · intro de hde
      simp only [Finset.mem_product] at hde
      rw [hcount_eq de.1 hde.1 de.2 hde.2]
      set d := de.1
      set e := de.2
      set m := N / d
      set g := Nat.gcd e m
      set a := m / g
      set b := e / g
      have hd_dvd : d ∣ N := Nat.dvd_of_mem_divisors hde.1
      have he_dvd : e ∣ N := Nat.dvd_of_mem_divisors hde.2
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m (Nat.pos_of_mem_divisors hde.2)
      have ha_mul : g * a = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right e m)
      have hb_mul : g * b = e := Nat.mul_div_cancel' (Nat.gcd_dvd_left e m)
      have hcop_ba : Nat.Coprime b a := Nat.coprime_div_gcd_div_gcd hg_pos
      have hb_dvd_d : b ∣ d := by
        have h1 : g * b ∣ g * (a * d) := by
          rw [hb_mul, ← mul_assoc, ha_mul, Nat.div_mul_cancel hd_dvd]; exact he_dvd
        exact hcop_ba.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg_pos).mp h1)
      have hd_eq : b * (d / b) = d := Nat.mul_div_cancel' hb_dvd_d
      simp only [hb_dvd_d, true_and]
      split_ifs with hb2
      · rw [hd_eq, hb_mul]
        have harg : (((m : ℤ) ^ 2 * D) / (e : ℤ) ^ 2) = (a : ℤ) ^ 2 * (D / (b : ℤ) ^ 2) := by
          have hm_eq : (m : ℤ) = (g : ℤ) * (a : ℤ) := by exact_mod_cast ha_mul.symm
          have he_eq : (e : ℤ) = (g : ℤ) * (b : ℤ) := by exact_mod_cast hb_mul.symm
          have hg2 : (g : ℤ) ^ 2 ≠ 0 := by positivity
          rw [hm_eq, he_eq]
          calc ((g : ℤ) * (a : ℤ)) ^ 2 * D / ((g : ℤ) * (b : ℤ)) ^ 2
              = ((g : ℤ) ^ 2 * ((a : ℤ) ^ 2 * D)) / ((g : ℤ) ^ 2 * (b : ℤ) ^ 2) := by ring_nf
            _ = ((a : ℤ) ^ 2 * D) / (b : ℤ) ^ 2 := Int.mul_ediv_mul_of_pos _ _ (by positivity)
            _ = (a : ℤ) ^ 2 * (D / (b : ℤ) ^ 2) := Int.mul_ediv_assoc _ hb2
        rw [harg]
      · simp
  · simp only [hD, ↓reduceIte]

lemma gcd_mul_gcd_of_dvd_mul {x M N : ℕ} (hcop : Nat.Coprime M N) (hx : x ∣ M * N) :
    Nat.gcd x M * Nat.gcd x N = x := by
  have hcop_g : Nat.Coprime (Nat.gcd x M) (Nat.gcd x N) :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_right x M)).coprime_dvd_right (Nat.gcd_dvd_right x N)
  have hd1 : Nat.gcd x M * Nat.gcd x N ∣ x :=
    hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left x M) (Nat.gcd_dvd_left x N)
  have hd2 : x ∣ Nat.gcd x M * Nat.gcd x N := by
    have h1 : x ∣ M * Nat.gcd x N := by
      have h3 : Nat.gcd (M * x) (M * N) = M * Nat.gcd x N := Nat.gcd_mul_left M x N
      rw [← h3]
      exact Nat.dvd_gcd (dvd_mul_left x M) hx
    have h2 : x ∣ x * Nat.gcd x N := dvd_mul_right x _
    have h3 : Nat.gcd (x * Nat.gcd x N) (M * Nat.gcd x N) = Nat.gcd x M * Nat.gcd x N :=
      Nat.gcd_mul_right x (Nat.gcd x N) M
    rw [← h3]
    exact Nat.dvd_gcd h2 h1
  exact Nat.dvd_antisymm hd1 hd2

lemma W_mul_coprime (k : ℕ) {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hcop : Nat.Coprime M N)
    (c : ℤ → ℚ) (D : ℤ) :
    W k (M * N) c D = W k M (W k N c) D := by
  have hMN : 1 ≤ M * N := Nat.mul_pos (by omega) (by omega)
  rw [W_eq_W_quad k hMN, W_eq_W_quad k hM]
  have hWN : W k N c = W_quad k N c := by
    funext x; exact W_eq_W_quad k hN c x
  rw [hWN]
  unfold W_quad
  by_cases hD : isDisc D
  swap
  · rw [if_neg hD, if_neg hD]
  · simp only [hD, ↓reduceIte]
    have hexpand :
        ∑ q₁ ∈ quads M,
          (if (q₁.2.1 : ℤ) ^ 2 ∣ D then
            ((q₁.2.1 * q₁.2.2 : ℕ) : ℚ) ^ (k - 2) * ((q₁.1.1 * q₁.2.1 : ℕ) : ℚ) ^ (k - 1) *
              (nu q₁.2.2 (D / (q₁.2.1 : ℤ) ^ 2) : ℚ) *
              (if isDisc ((q₁.1.2 : ℤ) ^ 2 * (D / (q₁.2.1 : ℤ) ^ 2)) then
                ∑ q₂ ∈ quads N,
                  if (q₂.2.1 : ℤ) ^ 2 ∣ (q₁.1.2 : ℤ) ^ 2 * (D / (q₁.2.1 : ℤ) ^ 2) then
                    ((q₂.2.1 * q₂.2.2 : ℕ) : ℚ) ^ (k - 2) * ((q₂.1.1 * q₂.2.1 : ℕ) : ℚ) ^ (k - 1) *
                      (nu q₂.2.2 (((q₁.1.2 : ℤ) ^ 2 * (D / (q₁.2.1 : ℤ) ^ 2)) / (q₂.2.1 : ℤ) ^ 2) : ℚ) *
                      c ((q₂.1.2 : ℤ) ^ 2 * (((q₁.1.2 : ℤ) ^ 2 * (D / (q₁.2.1 : ℤ) ^ 2)) / (q₂.2.1 : ℤ) ^ 2))
                  else 0
              else 0)
          else 0) =
        ∑ q ∈ quads M ×ˢ quads N,
          if (q.1.2.1 : ℤ) ^ 2 ∣ D ∧
             isDisc ((q.1.1.2 : ℤ) ^ 2 * (D / (q.1.2.1 : ℤ) ^ 2)) ∧
             (q.2.2.1 : ℤ) ^ 2 ∣ (q.1.1.2 : ℤ) ^ 2 * (D / (q.1.2.1 : ℤ) ^ 2) then
            ((q.1.2.1 * q.1.2.2 : ℕ) : ℚ) ^ (k - 2) * ((q.1.1.1 * q.1.2.1 : ℕ) : ℚ) ^ (k - 1) *
              (nu q.1.2.2 (D / (q.1.2.1 : ℤ) ^ 2) : ℚ) *
            (((q.2.2.1 * q.2.2.2 : ℕ) : ℚ) ^ (k - 2) * ((q.2.1.1 * q.2.2.1 : ℕ) : ℚ) ^ (k - 1) *
              (nu q.2.2.2 (((q.1.1.2 : ℤ) ^ 2 * (D / (q.1.2.1 : ℤ) ^ 2)) / (q.2.2.1 : ℤ) ^ 2) : ℚ) *
              c ((q.2.1.2 : ℤ) ^ 2 * (((q.1.1.2 : ℤ) ^ 2 * (D / (q.1.2.1 : ℤ) ^ 2)) / (q.2.2.1 : ℤ) ^ 2)))
          else 0 := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro q₁ _
      by_cases hb1 : (q₁.2.1 : ℤ) ^ 2 ∣ D
      · simp only [hb1, ↓reduceIte, true_and]
        by_cases hdisc1 : isDisc ((q₁.1.2 : ℤ) ^ 2 * (D / (q₁.2.1 : ℤ) ^ 2))
        · simp only [hdisc1, ↓reduceIte, true_and, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q₂ _
          split_ifs <;> ring
        · simp [hdisc1]
      · simp [hb1]
    rw [hexpand]
    symm
    apply Finset.sum_bij (fun p _ =>
      ((p.1.1.1 * p.2.1.1, p.1.1.2 * p.2.1.2), (p.1.2.1 * p.2.2.1, p.1.2.2 * p.2.2.2)))
    · rintro ⟨⟨⟨g₁, a₁⟩, ⟨b₁, u₁⟩⟩, ⟨⟨g₂, a₂⟩, ⟨b₂, u₂⟩⟩⟩ hp
      simp only [Finset.mem_product, quads, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨⟨⟨⟨hg₁, _⟩, ⟨ha₁, _⟩⟩, ⟨⟨hb₁, _⟩, ⟨hu₁, _⟩⟩⟩, hprod₁, hcop₁⟩,
                      ⟨⟨⟨⟨hg₂, _⟩, ⟨ha₂, _⟩⟩, ⟨⟨hb₂, _⟩, ⟨hu₂, _⟩⟩⟩, hprod₂, hcop₂⟩⟩
      have hMN0 : M * N ≠ 0 := by positivity
      refine ⟨⟨⟨⟨mul_dvd_mul hg₁ hg₂, hMN0⟩, ⟨mul_dvd_mul ha₁ ha₂, hMN0⟩⟩,
                ⟨⟨mul_dvd_mul hb₁ hb₂, hMN0⟩, ⟨mul_dvd_mul hu₁ hu₂, hMN0⟩⟩⟩, ?_, ?_⟩
      · calc g₁ * g₂ * (a₁ * a₂) * (b₁ * b₂) * (u₁ * u₂)
            = (g₁ * a₁ * b₁ * u₁) * (g₂ * a₂ * b₂ * u₂) := by ring
          _ = M * N := by rw [hprod₁, hprod₂]
      · exact (hcop₁.mul_right (hcop.coprime_dvd_left ha₁ |>.coprime_dvd_right hb₂)).mul_left
          ((hcop.symm.coprime_dvd_left ha₂ |>.coprime_dvd_right hb₁).mul_right hcop₂)
    · rintro ⟨⟨⟨g₁, a₁⟩, ⟨b₁, u₁⟩⟩, ⟨⟨g₂, a₂⟩, ⟨b₂, u₂⟩⟩⟩ hp₁
             ⟨⟨⟨g₁', a₁'⟩, ⟨b₁', u₁'⟩⟩, ⟨⟨g₂', a₂'⟩, ⟨b₂', u₂'⟩⟩⟩ hp₂ heq
      simp only [Prod.mk.injEq] at heq
      simp only [Finset.mem_product, quads, Finset.mem_filter, Nat.mem_divisors] at hp₁ hp₂
      have hrec : ∀ x₁ x₂ y₁ y₂ : ℕ, x₁ ∣ M → x₂ ∣ N → y₁ ∣ M → y₂ ∣ N →
          x₁ * x₂ = y₁ * y₂ → x₁ = y₁ ∧ x₂ = y₂ := by
        intro x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ h
        have hc1 : Nat.Coprime x₁ y₂ := (hcop.coprime_dvd_left hx₁).coprime_dvd_right hy₂
        have hc2 : Nat.Coprime y₁ x₂ := (hcop.coprime_dvd_left hy₁).coprime_dvd_right hx₂
        have h1 : x₁ ∣ y₁ := hc1.dvd_of_dvd_mul_right ⟨x₂, h.symm⟩
        have h2 : y₁ ∣ x₁ := hc2.dvd_of_dvd_mul_right ⟨y₂, h⟩
        have hx : x₁ = y₁ := Nat.dvd_antisymm h1 h2
        have hx1_pos : 0 < x₁ := Nat.pos_of_dvd_of_pos hx₁ (by omega)
        exact ⟨hx, Nat.eq_of_mul_eq_mul_left hx1_pos (hx ▸ h)⟩
      rcases heq with ⟨⟨hg, ha⟩, ⟨hb, hu⟩⟩
      have hg' := hrec g₁ g₂ g₁' g₂' hp₁.1.1.1.1.1 hp₁.2.1.1.1.1 hp₂.1.1.1.1.1 hp₂.2.1.1.1.1 hg
      have ha' := hrec a₁ a₂ a₁' a₂' hp₁.1.1.1.2.1 hp₁.2.1.1.2.1 hp₂.1.1.1.2.1 hp₂.2.1.1.2.1 ha
      have hb' := hrec b₁ b₂ b₁' b₂' hp₁.1.1.2.1.1 hp₁.2.1.2.1.1 hp₂.1.1.2.1.1 hp₂.2.1.2.1.1 hb
      have hu' := hrec u₁ u₂ u₁' u₂' hp₁.1.1.2.2.1 hp₁.2.1.2.2.1 hp₂.1.1.2.2.1 hp₂.2.1.2.2.1 hu
      simp [hg'.1, hg'.2, ha'.1, ha'.2, hb'.1, hb'.2, hu'.1, hu'.2]
    · rintro ⟨⟨g, a⟩, ⟨b, u⟩⟩ hq
      simp only [quads, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hq
      rcases hq with ⟨⟨⟨⟨hg, _⟩, ⟨ha, _⟩⟩, ⟨⟨hb, _⟩, ⟨hu, _⟩⟩⟩, hprod, hcop_ab⟩
      have hsplit : ∀ x, x ∣ M * N → Nat.gcd x M * Nat.gcd x N = x := fun x hx =>
        gcd_mul_gcd_of_dvd_mul hcop hx
      refine ⟨(((Nat.gcd g M, Nat.gcd a M), (Nat.gcd b M, Nat.gcd u M)),
               ((Nat.gcd g N, Nat.gcd a N), (Nat.gcd b N, Nat.gcd u N))), ?_, ?_⟩
      · simp only [Finset.mem_product, quads, Finset.mem_filter, Nat.mem_divisors]
        have hM0 : M ≠ 0 := by omega
        have hN0 : N ≠ 0 := by omega
        have hprodM : Nat.gcd g M * Nat.gcd a M * Nat.gcd b M * Nat.gcd u M = M := by
          have h1 := hsplit g hg
          have h2 := hsplit a ha
          have h3 := hsplit b hb
          have h4 := hsplit u hu
          have hmul : (Nat.gcd g M * Nat.gcd a M * Nat.gcd b M * Nat.gcd u M) *
              (Nat.gcd g N * Nat.gcd a N * Nat.gcd b N * Nat.gcd u N) = M * N := by
            calc _ = (Nat.gcd g M * Nat.gcd g N) * (Nat.gcd a M * Nat.gcd a N) *
                     (Nat.gcd b M * Nat.gcd b N) * (Nat.gcd u M * Nat.gcd u N) := by ring
              _ = g * a * b * u := by rw [h1, h2, h3, h4]
              _ = M * N := hprod
          have hcop_MN : Nat.Coprime (Nat.gcd g N * Nat.gcd a N * Nat.gcd b N * Nat.gcd u N) M := by
            refine (((hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right g N)).mul_left
              (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right a N))).mul_left
              (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right b N))).mul_left
              (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right u N))
          have hd1 : M ∣ Nat.gcd g M * Nat.gcd a M * Nat.gcd b M * Nat.gcd u M :=
            hcop_MN.symm.dvd_of_dvd_mul_right ⟨N, hmul⟩
          have hd2 : Nat.gcd g M * Nat.gcd a M * Nat.gcd b M * Nat.gcd u M ∣ M := by
            have hcop_NM : Nat.Coprime (Nat.gcd g M * Nat.gcd a M * Nat.gcd b M * Nat.gcd u M) N := by
              refine (((hcop.coprime_dvd_left (Nat.gcd_dvd_right g M)).mul_left
                (hcop.coprime_dvd_left (Nat.gcd_dvd_right a M))).mul_left
                (hcop.coprime_dvd_left (Nat.gcd_dvd_right b M))).mul_left
                (hcop.coprime_dvd_left (Nat.gcd_dvd_right u M))
            exact hcop_NM.dvd_of_dvd_mul_right ⟨_, hmul.symm⟩
          exact Nat.dvd_antisymm hd2 hd1
        have hprodN : Nat.gcd g N * Nat.gcd a N * Nat.gcd b N * Nat.gcd u N = N := by
          have h1 := hsplit g hg
          have h2 := hsplit a ha
          have h3 := hsplit b hb
          have h4 := hsplit u hu
          have hmul : (Nat.gcd g M * Nat.gcd a M * Nat.gcd b M * Nat.gcd u M) *
              (Nat.gcd g N * Nat.gcd a N * Nat.gcd b N * Nat.gcd u N) = M * N := by
            calc _ = (Nat.gcd g M * Nat.gcd g N) * (Nat.gcd a M * Nat.gcd a N) *
                     (Nat.gcd b M * Nat.gcd b N) * (Nat.gcd u M * Nat.gcd u N) := by ring
              _ = g * a * b * u := by rw [h1, h2, h3, h4]
              _ = M * N := hprod
          rw [hprodM] at hmul
          exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
        refine ⟨⟨⟨⟨⟨Nat.gcd_dvd_right _ _, hM0⟩, ⟨Nat.gcd_dvd_right _ _, hM0⟩⟩,
                  ⟨⟨Nat.gcd_dvd_right _ _, hM0⟩, ⟨Nat.gcd_dvd_right _ _, hM0⟩⟩⟩,
                 hprodM, (hcop_ab.coprime_dvd_left (Nat.gcd_dvd_left a M)).coprime_dvd_right (Nat.gcd_dvd_left b M)⟩,
                ⟨⟨⟨⟨Nat.gcd_dvd_right _ _, hN0⟩, ⟨Nat.gcd_dvd_right _ _, hN0⟩⟩,
                  ⟨⟨Nat.gcd_dvd_right _ _, hN0⟩, ⟨Nat.gcd_dvd_right _ _, hN0⟩⟩⟩,
                 hprodN, (hcop_ab.coprime_dvd_left (Nat.gcd_dvd_left a N)).coprime_dvd_right (Nat.gcd_dvd_left b N)⟩⟩
      · simp [hsplit g hg, hsplit a ha, hsplit b hb, hsplit u hu]
    · rintro ⟨⟨⟨g₁, a₁⟩, ⟨b₁, u₁⟩⟩, ⟨⟨g₂, a₂⟩, ⟨b₂, u₂⟩⟩⟩ hp
      simp only [Finset.mem_product, quads, Finset.mem_filter, Nat.mem_divisors] at hp
      rcases hp with ⟨⟨⟨⟨⟨hg₁, _⟩, ⟨ha₁, _⟩⟩, ⟨⟨hb₁, _⟩, ⟨hu₁, _⟩⟩⟩, _, _⟩,
                      ⟨⟨⟨⟨hg₂, _⟩, ⟨ha₂, _⟩⟩, ⟨⟨hb₂, _⟩, ⟨hu₂, _⟩⟩⟩, _, _⟩⟩
      have hu1_pos : 1 ≤ u₁ := Nat.pos_of_dvd_of_pos hu₁ (by omega)
      have hu2_pos : 1 ≤ u₂ := Nat.pos_of_dvd_of_pos hu₂ (by omega)
      have hcop_b2_a1 : Nat.Coprime b₂ a₁ := (hcop.symm.coprime_dvd_left hb₂).coprime_dvd_right ha₁
      have hcop_b1_b2 : Nat.Coprime b₁ b₂ := (hcop.coprime_dvd_left hb₁).coprime_dvd_right hb₂
      have hcop_b2_u1 : Nat.Coprime b₂ u₁ := (hcop.symm.coprime_dvd_left hb₂).coprime_dvd_right hu₁
      have hcop_a1_u2 : Nat.Coprime a₁ u₂ := (hcop.coprime_dvd_left ha₁).coprime_dvd_right hu₂
      have hcop_u1_u2 : Nat.Coprime u₁ u₂ := (hcop.coprime_dvd_left hu₁).coprime_dvd_right hu₂
      have hdvd_iff : ((b₁ : ℤ) ^ 2 ∣ D ∧ (b₂ : ℤ) ^ 2 ∣ (a₁ : ℤ) ^ 2 * (D / (b₁ : ℤ) ^ 2)) ↔
          ((b₁ * b₂ : ℕ) : ℤ) ^ 2 ∣ D := by
        have hcop_b2_a1_sq : IsCoprime ((b₂ : ℤ) ^ 2) ((a₁ : ℤ) ^ 2) :=
          Nat.isCoprime_iff_coprime.mpr (hcop_b2_a1.pow 2 2)
        have hcop_b1_b2_sq : IsCoprime ((b₁ : ℤ) ^ 2) ((b₂ : ℤ) ^ 2) :=
          Nat.isCoprime_iff_coprime.mpr (hcop_b1_b2.pow 2 2)
        push_cast
        rw [mul_pow]
        constructor
        · rintro ⟨h1, h2⟩
          have h2' : (b₂ : ℤ) ^ 2 ∣ D / (b₁ : ℤ) ^ 2 := hcop_b2_a1_sq.dvd_of_dvd_mul_left h2
          rcases h2' with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have := Int.mul_ediv_cancel' h1
          rw [hq] at this
          linarith
        · intro h12
          have h1 : (b₁ : ℤ) ^ 2 ∣ D := dvd_trans (dvd_mul_right _ _) h12
          refine ⟨h1, ?_⟩
          rcases h12 with ⟨q, hq⟩
          have hb1_ne : (b₁ : ℤ) ^ 2 ≠ 0 := by
            have := Nat.pos_of_dvd_of_pos hb₁ (by omega); positivity
          have hdiv : D / (b₁ : ℤ) ^ 2 = (b₂ : ℤ) ^ 2 * q := by
            rw [hq, mul_assoc, Int.mul_ediv_cancel_left _ hb1_ne]
          rw [hdiv]
          exact ⟨(a₁ : ℤ) ^ 2 * q, by ring⟩
      dsimp only
      by_cases h12 : ((b₁ * b₂ : ℕ) : ℤ) ^ 2 ∣ D
      · obtain ⟨hb1_d, hb2_d⟩ := hdvd_iff.mpr h12
        have hb2_d' : (b₂ : ℤ) ^ 2 ∣ D / (b₁ : ℤ) ^ 2 :=
          (Nat.isCoprime_iff_coprime.mpr (hcop_b2_a1.pow 2 2)).dvd_of_dvd_mul_left hb2_d
        set X := D / ((b₁ * b₂ : ℕ) : ℤ) ^ 2
        have hX_eq1 : D / (b₁ : ℤ) ^ 2 = (b₂ : ℤ) ^ 2 * X := by
          have hb1_ne : (b₁ : ℤ) ^ 2 ≠ 0 := by
            have := Nat.pos_of_dvd_of_pos hb₁ (by omega); positivity
          have hX_def : D / (b₁ : ℤ) ^ 2 / (b₂ : ℤ) ^ 2 = X := by
            dsimp [X]
            rw [mul_pow, Int.ediv_ediv_of_nonneg (sq_nonneg _)]
          rw [← hX_def, Int.mul_ediv_cancel' hb2_d']
        have hX_eq2 : ((a₁ : ℤ) ^ 2 * (D / (b₁ : ℤ) ^ 2)) / (b₂ : ℤ) ^ 2 = (a₁ : ℤ) ^ 2 * X := by
          rw [hX_eq1, ← mul_assoc, mul_comm ((a₁ : ℤ) ^ 2) ((b₂ : ℤ) ^ 2), mul_assoc]
          have hb2_ne : (b₂ : ℤ) ^ 2 ≠ 0 := by
            have := Nat.pos_of_dvd_of_pos hb₂ (by omega); positivity
          rw [Int.mul_ediv_cancel_left _ hb2_ne]
        by_cases hX_disc : isDisc X
        · have hdisc1 : isDisc ((a₁ : ℤ) ^ 2 * (D / (b₁ : ℤ) ^ 2)) := by
            rw [hX_eq1]
            exact isDisc_mul_sq a₁ (isDisc_mul_sq b₂ hX_disc)
          simp only [h12, hb1_d, hdisc1, hb2_d, and_self, ↓reduceIte]
          rw [hX_eq2, hX_eq1]
          rw [nu_mul_sq_of_coprime hu1_pos hcop_b2_u1 hX_disc,
              nu_mul_sq_of_coprime hu2_pos hcop_a1_u2 hX_disc,
              nu_mul_of_coprime hu1_pos hu2_pos hcop_u1_u2 hX_disc]
          have harg : (a₂ : ℤ) ^ 2 * ((a₁ : ℤ) ^ 2 * X) = ((a₁ * a₂ : ℕ) : ℤ) ^ 2 * X := by
            push_cast; ring
          rw [harg]
          have hpow1 : (((b₁ * b₂) * (u₁ * u₂) : ℕ) : ℚ) ^ (k - 2) =
              ((b₁ * u₁ : ℕ) : ℚ) ^ (k - 2) * ((b₂ * u₂ : ℕ) : ℚ) ^ (k - 2) := by
            rw [← mul_pow]; congr 1; push_cast; ring
          have hpow2 : (((g₁ * g₂) * (b₁ * b₂) : ℕ) : ℚ) ^ (k - 1) =
              ((g₁ * b₁ : ℕ) : ℚ) ^ (k - 1) * ((g₂ * b₂ : ℕ) : ℚ) ^ (k - 1) := by
            rw [← mul_pow]; congr 1; push_cast; ring
          rw [hpow1, hpow2]
          push_cast
          ring
        · simp only [h12, hb1_d, hb2_d, ↓reduceIte, true_and, and_true]
          have hnu12 : nu (u₁ * u₂) X = 0 :=
            nu_eq_zero_of_not_isDisc (Nat.mul_pos hu1_pos hu2_pos) hX_disc
          rw [hnu12, Nat.cast_zero, mul_zero, zero_mul]
          split_ifs with hdisc1
          · by_cases hb2_odd : b₂ % 2 = 1
            · have hnd : ¬ isDisc (D / (b₁ : ℤ) ^ 2) := by
                rw [hX_eq1, isDisc_mul_odd_sq_iff hb2_odd]
                exact hX_disc
              rw [nu_eq_zero_of_not_isDisc hu1_pos hnd]
              simp
            · have ha1_odd : a₁ % 2 = 1 := by
                have h2b2 : 2 ∣ b₂ := by omega
                have h2a1 : ¬ (2 ∣ a₁) := fun h => by
                  have := Nat.dvd_gcd h2b2 h
                  rw [hcop_b2_a1] at this; omega
                omega
              have hnd : ¬ isDisc ((a₁ : ℤ) ^ 2 * X) := by
                rw [isDisc_mul_odd_sq_iff ha1_odd]
                exact hX_disc
              rw [hX_eq2, nu_eq_zero_of_not_isDisc hu2_pos hnd]
              simp
          · rfl
      · have hnot : ¬ ((b₁ : ℤ) ^ 2 ∣ D ∧ isDisc ((a₁ : ℤ) ^ 2 * (D / (b₁ : ℤ) ^ 2)) ∧
            (b₂ : ℤ) ^ 2 ∣ (a₁ : ℤ) ^ 2 * (D / (b₁ : ℤ) ^ 2)) := by
          rintro ⟨h1, _, h2⟩
          exact h12 (hdvd_iff.mp ⟨h1, h2⟩)
        rw [if_neg hnot, if_neg h12]

lemma quads_prime {p : ℕ} (hp : p.Prime) :
    quads p = {((p, 1), (1, 1)), ((1, p), (1, 1)), ((1, 1), (p, 1)), ((1, 1), (1, p))} := by
  ext ⟨⟨g, a⟩, ⟨b, u⟩⟩
  simp only [quads, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  have hp0 : p ≠ 0 := hp.ne_zero
  have hp1 : p ≠ 1 := hp.ne_one
  constructor
  · rintro ⟨⟨⟨⟨hg, _⟩, ⟨ha, _⟩⟩, ⟨⟨hb, _⟩, ⟨hu, _⟩⟩⟩, hprod, _⟩
    rcases (Nat.dvd_prime hp).mp hg with rfl | rfl <;>
    rcases (Nat.dvd_prime hp).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hp).mp hb with rfl | rfl <;>
    rcases (Nat.dvd_prime hp).mp hu with rfl | rfl <;>
    simp_all
  · rintro (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ |
            ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) <;>
    simp [hp0]

lemma W_prime {k : ℕ} (hk : 2 ≤ k) {p : ℕ} (hp : p.Prime) (c : ℤ → ℚ) (D : ℤ) :
    W k p c D =
      heckePrime k p c D +
        ((p : ℚ) + 1) * ((p : ℚ) ^ (k - 2)) * (if D % 4 = 0 ∨ D % 4 = 1 then c D else 0) := by
  rw [W_eq_W_quad k hp.one_le]
  unfold W_quad heckePrime
  by_cases hD : isDisc D
  · simp only [hD, ↓reduceIte]
    rw [quads_prime hp]
    have hp1 : p ≠ 1 := hp.ne_one
    have hsum :
        ∑ q ∈ ({((p, 1), (1, 1)), ((1, p), (1, 1)), ((1, 1), (p, 1)), ((1, 1), (1, p))} :
          Finset ((ℕ × ℕ) × (ℕ × ℕ))),
          (if (q.2.1 : ℤ) ^ 2 ∣ D then
            ((q.2.1 * q.2.2 : ℕ) : ℚ) ^ (k - 2) * ((q.1.1 * q.2.1 : ℕ) : ℚ) ^ (k - 1) *
              (nu q.2.2 (D / (q.2.1 : ℤ) ^ 2) : ℚ) *
              c ((q.1.2 : ℤ) ^ 2 * (D / (q.2.1 : ℤ) ^ 2))
          else 0) =
        ((p : ℚ) ^ (k - 1) * (nu 1 D : ℚ) * c D) +
        ((nu 1 D : ℚ) * c ((p : ℤ) ^ 2 * D)) +
        (if (p : ℤ) ^ 2 ∣ D then
          ((p : ℚ) ^ (k - 2)) * ((p : ℚ) ^ (k - 1)) * (nu 1 (D / (p : ℤ) ^ 2) : ℚ) * c (D / (p : ℤ) ^ 2)
        else 0) +
        (((p : ℚ) ^ (k - 2)) * (nu p D : ℚ) * c D) := by
      simp [hp1, add_assoc]
    rw [hsum, nu_one D, if_pos hD]
    have hnup : (nu p D : ℚ) = 1 + (kroneckerPrime D p : ℚ) := by
      exact_mod_cast nu_prime hp hD
    rw [hnup]
    have hpow1 : (p : ℚ) ^ (k - 1) = (p : ℚ) * (p : ℚ) ^ (k - 2) := by
      rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
    have hpow2 : (p : ℚ) ^ (k - 2) * (p : ℚ) ^ (k - 1) = (p : ℚ) ^ (2 * k - 3) := by
      rw [← pow_add, show k - 2 + (k - 1) = 2 * k - 3 by omega]
    rw [hpow2, hpow1]
    by_cases hp2 : (p : ℤ) ^ 2 ∣ D
    · rw [if_pos hp2, nu_one (D / (p : ℤ) ^ 2)]
      by_cases hdisc : isDisc (D / (p : ℤ) ^ 2)
      · simp only [hp2, hdisc, and_self, ↓reduceIte, Nat.cast_one]
        ring
      · simp only [hp2, hdisc, and_false, ↓reduceIte, Nat.cast_zero]
        ring
    · simp only [hp2, false_and, ↓reduceIte, Nat.cast_one]
      ring
  · simp only [hD, ↓reduceIte]
    ring

/-! ### Section 5: Prime-power reduction via `U_op` -/

def U_op (k p n : ℕ) (c : ℤ → ℚ) (D : ℤ) : ℚ :=
  if isDisc D then
    (∑ m ∈ Finset.range (n + 1),
      ((p : ℚ) ^ ((n - m) * (k - 2))) * (nu (p ^ (n - m)) D : ℚ) *
        c ((p : ℤ) ^ (2 * m) * D)) +
    (∑ m ∈ Finset.Icc 1 n,
      if (p : ℤ) ^ (2 * m) ∣ D then
        ((p : ℚ) ^ ((n - m) * (k - 2) + m * (2 * k - 3))) *
          (nu (p ^ (n - m)) (D / (p : ℤ) ^ (2 * m)) : ℚ) *
          c (D / (p : ℤ) ^ (2 * m))
      else 0)
  else 0

lemma U_op_zero (k p : ℕ) (c : ℤ → ℚ) (D : ℤ) :
    U_op k p 0 c D = heckePrimePow k p 0 c D := by
  unfold U_op heckePrimePow
  by_cases hD : isDisc D
  · simp only [hD, ↓reduceIte, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.sub_self, zero_mul, mul_zero, pow_zero, one_mul, nu_one, Nat.cast_one,
      Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty, add_zero]
  · simp only [hD, ↓reduceIte]

lemma U_op_one {k : ℕ} (_hk : 2 ≤ k) {p : ℕ} (hp : p.Prime) (c : ℤ → ℚ) (D : ℤ) :
    U_op k p 1 c D = heckePrime k p c D + ((p : ℚ) ^ (k - 2)) * heckePrimePow k p 0 c D := by
  unfold U_op heckePrime heckePrimePow
  by_cases hD : isDisc D
  · simp only [hD, ↓reduceIte]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_zero, Nat.sub_self, zero_mul,
      pow_zero, one_mul, mul_zero, mul_one, zero_add, pow_one]
    have hnup : (nu p D : ℚ) = 1 + (kroneckerPrime D p : ℚ) := by
      exact_mod_cast nu_prime hp hD
    rw [nu_one D, if_pos hD, hnup]
    by_cases hp2 : (p : ℤ) ^ 2 ∣ D
    · rw [if_pos hp2, nu_one (D / (p : ℤ) ^ 2)]
      by_cases hdisc : isDisc (D / (p : ℤ) ^ 2)
      · simp only [hp2, hdisc, and_self, ↓reduceIte, Nat.cast_one]
        ring
      · simp only [hp2, hdisc, and_false, ↓reduceIte, Nat.cast_zero]
        ring
    · simp only [hp2, false_and, ↓reduceIte, Nat.cast_one]
      ring
  · simp only [hD, ↓reduceIte]
    ring

lemma W_quad_prime_pow_sub {k : ℕ} (hk : 2 ≤ k) {p : ℕ} (hp : p.Prime) (n : ℕ)
    (c : ℤ → ℚ) (D : ℤ) :
    W_quad k (p ^ (n + 1)) c D - ((p : ℚ) ^ (k - 1)) * W_quad k (p ^ n) c D =
      U_op k p (n + 1) c D := by
  unfold W_quad U_op
  by_cases hD : isDisc D
  · simp only [hD, ↓reduceIte]
    let f : ((ℕ × ℕ) × (ℕ × ℕ)) → ℚ := fun q =>
      if (q.2.1 : ℤ) ^ 2 ∣ D then
        ((q.2.1 * q.2.2 : ℕ) : ℚ) ^ (k - 2) * ((q.1.1 * q.2.1 : ℕ) : ℚ) ^ (k - 1) *
          (nu q.2.2 (D / (q.2.1 : ℤ) ^ 2) : ℚ) *
          c ((q.1.2 : ℤ) ^ 2 * (D / (q.2.1 : ℤ) ^ 2))
      else 0
    have hsplit :
        ∑ q ∈ quads (p ^ (n + 1)), f q =
        (∑ q ∈ (quads (p ^ (n + 1))).filter (fun q => q.1.1 = 1), f q) +
        (∑ q ∈ (quads (p ^ (n + 1))).filter (fun q => q.1.1 ≠ 1), f q) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have htail :
        ∑ q ∈ (quads (p ^ (n + 1))).filter (fun q => q.1.1 ≠ 1), f q =
        ((p : ℚ) ^ (k - 1)) * ∑ q ∈ quads (p ^ n), f q := by
      rw [Finset.mul_sum]
      apply Finset.sum_bij (fun q _ => ((q.1.1 / p, q.1.2), (q.2.1, q.2.2)))
      · rintro ⟨⟨g, a⟩, ⟨b, u⟩⟩ hq
        simp only [Finset.mem_filter, quads, Finset.mem_product, Nat.mem_divisors] at hq ⊢
        rcases hq with ⟨⟨⟨⟨⟨hg, _⟩, ⟨ha, _⟩⟩, ⟨⟨hb, _⟩, ⟨hu, _⟩⟩⟩, hprod, hcop⟩, hg1⟩
        have hp_dvd_g : p ∣ g := by
          obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hg
          cases i with
          | zero => exact absurd rfl hg1
          | succ i => exact dvd_pow_self p (Nat.succ_ne_zero i)
        have hg_eq : p * (g / p) = g := Nat.mul_div_cancel' hp_dvd_g
        have hprod' : g / p * a * b * u = p ^ n := by
          apply Nat.eq_of_mul_eq_mul_left hp.pos
          calc p * (g / p * a * b * u) = p * (g / p) * a * b * u := by ring
            _ = g * a * b * u := by rw [hg_eq]
            _ = p ^ (n + 1) := hprod
            _ = p * p ^ n := by rw [pow_succ']
        have hpn0 : p ^ n ≠ 0 := pow_ne_zero n hp.ne_zero
        refine ⟨⟨⟨⟨⟨a * b * u, by linarith [hprod']⟩, hpn0⟩,
                  ⟨⟨g / p * b * u, by linarith [hprod']⟩, hpn0⟩⟩,
                ⟨⟨⟨g / p * a * u, by linarith [hprod']⟩, hpn0⟩,
                  ⟨⟨g / p * a * b, by linarith [hprod']⟩, hpn0⟩⟩⟩, hprod', hcop⟩
      · rintro ⟨⟨g₁, a₁⟩, ⟨b₁, u₁⟩⟩ hq₁ ⟨⟨g₂, a₂⟩, ⟨b₂, u₂⟩⟩ hq₂ heq
        simp only [Prod.mk.injEq] at heq
        simp only [Finset.mem_filter, quads, Finset.mem_product, Nat.mem_divisors] at hq₁ hq₂
        have hp1 : p ∣ g₁ := by
          obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hq₁.1.1.1.1.1
          cases i with
          | zero => exact absurd rfl hq₁.2
          | succ i => exact dvd_pow_self p (Nat.succ_ne_zero i)
        have hp2 : p ∣ g₂ := by
          obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hq₂.1.1.1.1.1
          cases i with
          | zero => exact absurd rfl hq₂.2
          | succ i => exact dvd_pow_self p (Nat.succ_ne_zero i)
        have hg_eq : g₁ = g₂ := by
          have := Nat.mul_div_cancel' hp1
          have := Nat.mul_div_cancel' hp2
          rw [heq.1.1] at *
          linarith
        simp [hg_eq, heq.1.2, heq.2.1, heq.2.2]
      · rintro ⟨⟨g, a⟩, ⟨b, u⟩⟩ hq
        simp only [quads, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hq
        rcases hq with ⟨⟨⟨⟨hg, _⟩, ⟨ha, _⟩⟩, ⟨⟨hb, _⟩, ⟨hu, _⟩⟩⟩, hprod, hcop⟩
        refine ⟨((p * g, a), (b, u)), ?_, by simp [Nat.mul_div_right g hp.pos]⟩
        simp only [Finset.mem_filter, quads, Finset.mem_product, Nat.mem_divisors]
        have hpn1 : p ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hp.ne_zero
        have hprod' : p * g * a * b * u = p ^ (n + 1) := by
          calc p * g * a * b * u = p * (g * a * b * u) := by ring
            _ = p * p ^ n := by rw [hprod]
            _ = p ^ (n + 1) := by rw [pow_succ']
        have hpg1 : p * g ≠ 1 := by
          have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg (pow_pos hp.pos n)
          have := hp.two_le
          nlinarith
        refine ⟨⟨⟨⟨⟨⟨a * b * u, by linarith [hprod']⟩, hpn1⟩,
                   ⟨⟨p * g * b * u, by linarith [hprod']⟩, hpn1⟩⟩,
                 ⟨⟨⟨p * g * a * u, by linarith [hprod']⟩, hpn1⟩,
                   ⟨⟨p * g * a * b, by linarith [hprod']⟩, hpn1⟩⟩⟩, hprod', hcop⟩, hpg1⟩
      · rintro ⟨⟨g, a⟩, ⟨b, u⟩⟩ hq
        simp only [Finset.mem_filter, quads, Finset.mem_product, Nat.mem_divisors] at hq
        have hp_dvd_g : p ∣ g := by
          obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hq.1.1.1.1.1
          cases i with
          | zero => exact absurd rfl hq.2
          | succ i => exact dvd_pow_self p (Nat.succ_ne_zero i)
        have hg_eq : p * (g / p) = g := Nat.mul_div_cancel' hp_dvd_g
        dsimp only [f]
        split_ifs with hb2
        · have hpow : ((g * b : ℕ) : ℚ) ^ (k - 1) =
              ((p : ℚ) ^ (k - 1)) * ((g / p * b : ℕ) : ℚ) ^ (k - 1) := by
            rw [← mul_pow]; congr 1
            have : g * b = p * (g / p * b) := by rw [← mul_assoc, hg_eq]
            exact_mod_cast this
          rw [hpow]
          ring
        · ring
    rw [hsplit, htail, add_sub_cancel_right]
    have hsplit2 :
        ∑ q ∈ (quads (p ^ (n + 1))).filter (fun q => q.1.1 = 1), f q =
        (∑ q ∈ ((quads (p ^ (n + 1))).filter (fun q => q.1.1 = 1)).filter (fun q => q.2.1 = 1), f q) +
        (∑ q ∈ ((quads (p ^ (n + 1))).filter (fun q => q.1.1 = 1)).filter (fun q => q.2.1 ≠ 1), f q) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit2]
    congr 1
    · symm
      apply Finset.sum_bij (fun m _ => ((1, p ^ m), (1, p ^ (n + 1 - m))))
      · intro m hm
        simp only [Finset.mem_range] at hm
        simp only [Finset.mem_filter, quads, Finset.mem_product, Nat.mem_divisors]
        have hpn1 : p ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hp.ne_zero
        have hprod : 1 * p ^ m * 1 * p ^ (n + 1 - m) = p ^ (n + 1) := by
          rw [one_mul, mul_one, ← pow_add, Nat.add_sub_of_le (by omega)]
        refine ⟨⟨⟨⟨⟨⟨one_dvd _, hpn1⟩, ⟨pow_dvd_pow p (by omega), hpn1⟩⟩,
                  ⟨⟨one_dvd _, hpn1⟩, ⟨pow_dvd_pow p (by omega), hpn1⟩⟩⟩,
                 hprod, Nat.coprime_one_right _⟩, trivial⟩, trivial⟩
      · intro m₁ _ m₂ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Nat.pow_right_injective hp.two_le heq.1.2
      · rintro ⟨⟨g, a⟩, ⟨b, u⟩⟩ hq
        simp only [Finset.mem_filter, quads, Finset.mem_product, Nat.mem_divisors] at hq
        rcases hq with ⟨⟨⟨⟨⟨_, ⟨ha, _⟩⟩, ⟨_, _⟩⟩, hprod, _⟩, hg1⟩, hb1⟩
        subst hg1 hb1
        obtain ⟨m, hm, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
        refine ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
        simp only [Prod.mk.injEq, true_and]
        have hu_eq : p ^ m * u = p ^ (n + 1) := by simpa using hprod
        have hu_pow : u = p ^ (n + 1 - m) := by
          apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos m)
          rw [hu_eq, ← pow_add, Nat.add_sub_of_le hm]
        exact hu_pow.symm
      · intro m _
        dsimp only [f]
        simp only [Nat.cast_one, one_pow, one_dvd, ↓reduceIte, one_mul, mul_one, Int.ediv_one]
        push_cast
        rw [← pow_mul, ← pow_mul, mul_comm m 2]
    · symm
      apply Finset.sum_bij (fun m _ => ((1, 1), (p ^ m, p ^ (n + 1 - m))))
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        simp only [Finset.mem_filter, quads, Finset.mem_product, Nat.mem_divisors]
        have hpn1 : p ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hp.ne_zero
        have hprod : 1 * 1 * p ^ m * p ^ (n + 1 - m) = p ^ (n + 1) := by
          rw [one_mul, one_mul, ← pow_add, Nat.add_sub_of_le hm.2]
        have hpm1 : p ^ m ≠ 1 := by
          intro h
          have : p ^ m ≥ p ^ 1 := Nat.pow_le_pow_right hp.pos hm.1
          rw [pow_one] at this
          have := hp.two_le
          omega
        refine ⟨⟨⟨⟨⟨⟨one_dvd _, hpn1⟩, ⟨one_dvd _, hpn1⟩⟩,
                  ⟨⟨pow_dvd_pow p hm.2, hpn1⟩, ⟨pow_dvd_pow p (by omega), hpn1⟩⟩⟩,
                 hprod, Nat.coprime_one_left _⟩, trivial⟩, hpm1⟩
      · intro m₁ _ m₂ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Nat.pow_right_injective hp.two_le heq.2.1
      · rintro ⟨⟨g, a⟩, ⟨b, u⟩⟩ hq
        simp only [Finset.mem_filter, quads, Finset.mem_product, Nat.mem_divisors] at hq
        rcases hq with ⟨⟨⟨⟨⟨_, ⟨ha, _⟩⟩, ⟨⟨hb, _⟩, _⟩⟩, hprod, hcop⟩, hg1⟩, hb1⟩
        subst hg1
        obtain ⟨m, hm, rfl⟩ := (Nat.dvd_prime_pow hp).mp hb
        have hm1 : 1 ≤ m := by
          cases m with
          | zero => exact absurd rfl hb1
          | succ m => omega
        have ha1 : a = 1 := by
          obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
          cases j with
          | zero => rfl
          | succ j =>
            exfalso
            have hd : p ∣ Nat.gcd (p ^ (j + 1)) (p ^ m) :=
              Nat.dvd_gcd (dvd_pow_self p (Nat.succ_ne_zero j)) (dvd_pow_self p (by omega))
            rw [hcop.gcd_eq_one] at hd
            exact hp.not_dvd_one hd
        subst ha1
        refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm⟩, ?_⟩
        simp only [Prod.mk.injEq, true_and]
        have hu_eq : p ^ m * u = p ^ (n + 1) := by simpa using hprod
        have hu_pow : u = p ^ (n + 1 - m) := by
          apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos m)
          rw [hu_eq, ← pow_add, Nat.add_sub_of_le hm]
        exact hu_pow.symm
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        dsimp only [f]
        have hsq : (((p ^ m : ℕ) : ℤ) ^ 2) = (p : ℤ) ^ (2 * m) := by
          push_cast; rw [← pow_mul, mul_comm]
        rw [hsq]
        split_ifs with hd
        · simp only [Nat.cast_one, one_pow, one_mul, Nat.cast_mul, Nat.cast_pow]
          have hpow : ((p : ℚ) ^ m * (p : ℚ) ^ (n + 1 - m)) ^ (k - 2) *
              ((p : ℚ) ^ m) ^ (k - 1) =
              (p : ℚ) ^ ((n + 1 - m) * (k - 2) + m * (2 * k - 3)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
            congr 1
            have : m * (k - 2) + m * (k - 1) = m * (2 * k - 3) := by
              rw [← mul_add]; congr 1; omega
            omega
          rw [hpow]
        · rfl
  · simp only [hD, ↓reduceIte]
    ring

lemma U_op_rec {k : ℕ} (hk : 2 ≤ k) {p : ℕ} (hp : p.Prime) (n : ℕ) (c : ℤ → ℚ) (D : ℤ) :
    U_op k p (n + 2) c D =
      heckePrime k p (U_op k p (n + 1) c) D -
        ((p : ℚ) ^ (2 * k - 3)) * U_op k p n c D := by
  by_cases hD : isDisc D
  · have hpD : isDisc ((p : ℤ) ^ 2 * D) := isDisc_mul_sq p hD
    unfold heckePrime
    simp only [hD, ↓reduceIte]
    -- Expand U_op at n+2, n+1 (at p^2 D, D, D/p^2), and n (at D)
    -- Step 1: U_op (n+1) at p^2 D
    have hU_mul :
        U_op k p (n + 1) c ((p : ℤ) ^ 2 * D) =
        (∑ m ∈ Finset.Icc 1 (n + 2),
          ((p : ℚ) ^ ((n + 2 - m) * (k - 2))) * (nu (p ^ (n + 2 - m)) ((p : ℤ) ^ 2 * D) : ℚ) *
            c ((p : ℤ) ^ (2 * m) * D)) +
        (((p : ℚ) ^ (n * (k - 2) + (2 * k - 3))) * (nu (p ^ n) D : ℚ) * c D) +
        (∑ m ∈ Finset.Icc 1 n,
          if (p : ℤ) ^ (2 * m) ∣ D then
            ((p : ℚ) ^ ((n - m) * (k - 2) + (m + 1) * (2 * k - 3))) *
              (nu (p ^ (n - m)) (D / (p : ℤ) ^ (2 * m)) : ℚ) *
              c (D / (p : ℤ) ^ (2 * m))
          else 0) := by
      unfold U_op
      simp only [hpD, ↓reduceIte]
      have hp2_ne : (p : ℤ) ^ 2 ≠ 0 := by have := hp.pos; positivity
      have h1 :
          ∑ m ∈ Finset.range (n + 1 + 1),
            ((p : ℚ) ^ ((n + 1 - m) * (k - 2))) * (nu (p ^ (n + 1 - m)) ((p : ℤ) ^ 2 * D) : ℚ) *
              c ((p : ℤ) ^ (2 * m) * ((p : ℤ) ^ 2 * D)) =
          ∑ m ∈ Finset.Icc 1 (n + 2),
            ((p : ℚ) ^ ((n + 2 - m) * (k - 2))) * (nu (p ^ (n + 2 - m)) ((p : ℤ) ^ 2 * D) : ℚ) *
              c ((p : ℤ) ^ (2 * m) * D) := by
        apply Finset.sum_bij (fun m _ => m + 1)
        · intro m hm; simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
        · intro m₁ _ m₂ _ h; omega
        · intro m hm
          simp only [Finset.mem_Icc] at hm
          exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m _
          have hsub : n + 2 - (m + 1) = n + 1 - m := by omega
          have hpow : (p : ℤ) ^ (2 * m) * ((p : ℤ) ^ 2 * D) = (p : ℤ) ^ (2 * (m + 1)) * D := by
            rw [← mul_assoc, ← pow_add, show 2 * m + 2 = 2 * (m + 1) by omega]
          rw [hsub, hpow]
      have h2 :
          ∑ m ∈ Finset.Icc 1 (n + 1),
            (if (p : ℤ) ^ (2 * m) ∣ (p : ℤ) ^ 2 * D then
              ((p : ℚ) ^ ((n + 1 - m) * (k - 2) + m * (2 * k - 3))) *
                (nu (p ^ (n + 1 - m)) (((p : ℤ) ^ 2 * D) / (p : ℤ) ^ (2 * m)) : ℚ) *
                c (((p : ℤ) ^ 2 * D) / (p : ℤ) ^ (2 * m))
            else 0) =
          (((p : ℚ) ^ (n * (k - 2) + (2 * k - 3))) * (nu (p ^ n) D : ℚ) * c D) +
          ∑ m ∈ Finset.Icc 1 n,
            if (p : ℤ) ^ (2 * m) ∣ D then
              ((p : ℚ) ^ ((n - m) * (k - 2) + (m + 1) * (2 * k - 3))) *
                (nu (p ^ (n - m)) (D / (p : ℤ) ^ (2 * m)) : ℚ) *
                c (D / (p : ℤ) ^ (2 * m))
            else 0 := by
        have hIcc : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        congr 1
        · simp [Int.mul_ediv_cancel_left D hp2_ne]
        · apply Finset.sum_bij (fun m _ => m - 1)
          · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
          · intro m₁ hm₁ m₂ hm₂ h
            simp only [Finset.mem_Icc] at hm₁ hm₂; omega
          · intro m hm
            simp only [Finset.mem_Icc] at hm
            exact ⟨m + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
          · intro m hm
            simp only [Finset.mem_Icc] at hm
            have hpow : (p : ℤ) ^ (2 * m) = (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * (m - 1)) := by
              rw [← pow_add]; congr 1; omega
            have hdvd_iff : ((p : ℤ) ^ (2 * m) ∣ (p : ℤ) ^ 2 * D) ↔ ((p : ℤ) ^ (2 * (m - 1)) ∣ D) := by
              rw [hpow]
              exact mul_dvd_mul_iff_left hp2_ne
            have hdiv : ((p : ℤ) ^ 2 * D) / (p : ℤ) ^ (2 * m) = D / (p : ℤ) ^ (2 * (m - 1)) := by
              rw [hpow]
              exact Int.mul_ediv_mul_of_pos D _ (by have := hp.pos; positivity)
            have hsub : n + 1 - m = n - (m - 1) := by omega
            have hm_eq : m - 1 + 1 = m := by omega
            simp only [hdvd_iff, hdiv, hsub, hm_eq]
      rw [h1, h2, add_assoc]
    -- Step 2: kroneckerPrime * U_op (n+1) at D: the Icc 1 (n+1) part vanishes!
    have hU_kron :
        ((p : ℚ) ^ (k - 2)) * (kroneckerPrime D p : ℚ) * U_op k p (n + 1) c D =
        ∑ m ∈ Finset.range (n + 2),
          ((p : ℚ) ^ ((n + 2 - m) * (k - 2))) * (kroneckerPrime D p : ℚ) *
            (nu (p ^ (n + 1 - m)) D : ℚ) * c ((p : ℤ) ^ (2 * m) * D) := by
      unfold U_op
      simp only [hD, ↓reduceIte]
      have hvanish :
          ((p : ℚ) ^ (k - 2)) * (kroneckerPrime D p : ℚ) *
          ∑ m ∈ Finset.Icc 1 (n + 1),
            (if (p : ℤ) ^ (2 * m) ∣ D then
              ((p : ℚ) ^ ((n + 1 - m) * (k - 2) + m * (2 * k - 3))) *
                (nu (p ^ (n + 1 - m)) (D / (p : ℤ) ^ (2 * m)) : ℚ) *
                c (D / (p : ℤ) ^ (2 * m))
            else 0) = 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_eq_zero
        intro m hm
        simp only [Finset.mem_Icc] at hm
        split_ifs with hd
        · have hp_dvd : (p : ℤ) ∣ D :=
            dvd_trans (dvd_pow_self (p : ℤ) (by omega : 2 * m ≠ 0)) hd
          rw [kroneckerPrime_eq_zero_of_dvd hp hp_dvd]
          simp
        · ring
      rw [mul_add, hvanish, add_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      simp only [Finset.mem_range] at hm
      have hpow : (p : ℚ) ^ (k - 2) * (p : ℚ) ^ ((n + 1 - m) * (k - 2)) =
          (p : ℚ) ^ ((n + 2 - m) * (k - 2)) := by
        rw [← pow_add]; congr 1
        have : n + 2 - m = 1 + (n + 1 - m) := by omega
        rw [this, add_mul, one_mul]
      linear_combination (kroneckerPrime D p : ℚ) * (nu (p ^ (n + 1 - m)) D : ℚ) *
        c ((p : ℤ) ^ (2 * m) * D) * hpow
    -- Step 3: p^(2k-3) * U_op (n+1) at D/p^2
    have hU_div :
        (if (p : ℤ) ^ 2 ∣ D ∧ isDisc (D / (p : ℤ) ^ 2) then
          ((p : ℚ) ^ (2 * k - 3)) * U_op k p (n + 1) c (D / (p : ℤ) ^ 2)
        else 0) =
        (∑ m ∈ Finset.range (n + 1),
          if (p : ℤ) ^ 2 ∣ D then
            ((p : ℚ) ^ ((n + 2 - m) * (k - 2))) * (p : ℚ) *
              (nu (p ^ (n - m)) (D / (p : ℤ) ^ 2) : ℚ) * c ((p : ℤ) ^ (2 * m) * D)
          else 0) +
        (∑ m ∈ Finset.Icc 1 (n + 2),
          if (p : ℤ) ^ (2 * m) ∣ D then
            ((p : ℚ) ^ ((n + 2 - m) * (k - 2) + m * (2 * k - 3))) *
              (nu (p ^ (n + 2 - m)) (D / (p : ℤ) ^ (2 * m)) : ℚ) *
              c (D / (p : ℤ) ^ (2 * m))
          else 0) := by
      have hIcc : Finset.Icc 1 (n + 2) = insert 1 (Finset.Icc 2 (n + 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      by_cases hp2 : (p : ℤ) ^ 2 ∣ D
      · by_cases hdisc : isDisc (D / (p : ℤ) ^ 2)
        · simp only [hp2, hdisc, and_self, ↓reduceIte]
          unfold U_op
          simp only [hdisc, ↓reduceIte, mul_add]
          rw [Finset.range_eq_Ico]
          have hrange_split : Finset.Ico 0 (n + 1 + 1) = insert 0 (Finset.Ico 1 (n + 2)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hrange_split, Finset.sum_insert (by simp), mul_add, hIcc, Finset.sum_insert (by simp)]
          have hterm0 :
              ((p : ℚ) ^ (2 * k - 3)) *
                (((p : ℚ) ^ ((n + 1 - 0) * (k - 2))) * (nu (p ^ (n + 1 - 0)) (D / (p : ℤ) ^ 2) : ℚ) *
                  c ((p : ℤ) ^ (2 * 0) * (D / (p : ℤ) ^ 2))) =
              if (p : ℤ) ^ (2 * 1) ∣ D then
                ((p : ℚ) ^ ((n + 2 - 1) * (k - 2) + 1 * (2 * k - 3))) *
                  (nu (p ^ (n + 2 - 1)) (D / (p : ℤ) ^ (2 * 1)) : ℚ) *
                  c (D / (p : ℤ) ^ (2 * 1))
              else 0 := by
            simp only [mul_one, hp2, ↓reduceIte, Nat.sub_zero, mul_zero, pow_zero, one_mul,
              show n + 2 - 1 = n + 1 by omega]
            rw [pow_add]
            ring
          have hpart1 :
              ((p : ℚ) ^ (2 * k - 3)) *
                ∑ m ∈ Finset.Ico 1 (n + 2),
                  ((p : ℚ) ^ ((n + 1 - m) * (k - 2))) *
                    (nu (p ^ (n + 1 - m)) (D / (p : ℤ) ^ 2) : ℚ) *
                    c ((p : ℤ) ^ (2 * m) * (D / (p : ℤ) ^ 2)) =
              ∑ m ∈ Finset.range (n + 1),
                ((p : ℚ) ^ ((n + 2 - m) * (k - 2))) * (p : ℚ) *
                  (nu (p ^ (n - m)) (D / (p : ℤ) ^ 2) : ℚ) * c ((p : ℤ) ^ (2 * m) * D) := by
            rw [Finset.mul_sum]
            apply Finset.sum_bij (fun m _ => m - 1)
            · intro m hm; simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega
            · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Ico] at hm₁ hm₂; omega
            · intro m hm
              simp only [Finset.mem_range] at hm
              exact ⟨m + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
            · intro m hm
              simp only [Finset.mem_Ico] at hm
              have hsub : n + 1 - m = n - (m - 1) := by omega
              have harg : (p : ℤ) ^ (2 * m) * (D / (p : ℤ) ^ 2) = (p : ℤ) ^ (2 * (m - 1)) * D := by
                have hpow : (p : ℤ) ^ (2 * m) = (p : ℤ) ^ (2 * (m - 1)) * (p : ℤ) ^ 2 := by
                  rw [← pow_add]; congr 1; omega
                rw [hpow, mul_assoc, Int.mul_ediv_cancel' hp2]
              have hpow : (p : ℚ) ^ (2 * k - 3) * (p : ℚ) ^ ((n - (m - 1)) * (k - 2)) =
                  (p : ℚ) ^ ((n + 2 - (m - 1)) * (k - 2)) * (p : ℚ) := by
                rw [← pow_add, ← pow_succ]
                congr 1
                have h1 : n + 2 - (m - 1) = (n - (m - 1)) + 2 := by omega
                rw [h1, add_mul]
                omega
              rw [hsub, harg]
              linear_combination (nu (p ^ (n - (m - 1))) (D / (p : ℤ) ^ 2) : ℚ) *
                c ((p : ℤ) ^ (2 * (m - 1)) * D) * hpow
          have hpart2 :
              ((p : ℚ) ^ (2 * k - 3)) *
                ∑ m ∈ Finset.Icc 1 (n + 1),
                  (if (p : ℤ) ^ (2 * m) ∣ D / (p : ℤ) ^ 2 then
                    ((p : ℚ) ^ ((n + 1 - m) * (k - 2) + m * (2 * k - 3))) *
                      (nu (p ^ (n + 1 - m)) ((D / (p : ℤ) ^ 2) / (p : ℤ) ^ (2 * m)) : ℚ) *
                      c ((D / (p : ℤ) ^ 2) / (p : ℤ) ^ (2 * m))
                  else 0) =
              ∑ m ∈ Finset.Icc 2 (n + 2),
                if (p : ℤ) ^ (2 * m) ∣ D then
                  ((p : ℚ) ^ ((n + 2 - m) * (k - 2) + m * (2 * k - 3))) *
                    (nu (p ^ (n + 2 - m)) (D / (p : ℤ) ^ (2 * m)) : ℚ) *
                    c (D / (p : ℤ) ^ (2 * m))
                else 0 := by
            rw [Finset.mul_sum]
            apply Finset.sum_bij (fun m _ => m + 1)
            · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
            · intro m₁ _ m₂ _ h; omega
            · intro m hm
              simp only [Finset.mem_Icc] at hm
              exact ⟨m - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
            · intro m hm
              simp only [Finset.mem_Icc] at hm
              have hpow_int : (p : ℤ) ^ (2 * (m + 1)) = (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * m) := by
                rw [← pow_add]; congr 1; omega
              have hdvd_iff : ((p : ℤ) ^ (2 * m) ∣ D / (p : ℤ) ^ 2) ↔ ((p : ℤ) ^ (2 * (m + 1)) ∣ D) := by
                rw [hpow_int]
                constructor
                · rintro ⟨q, hq⟩
                  refine ⟨q, ?_⟩
                  have := Int.mul_ediv_cancel' hp2
                  rw [hq] at this; linarith
                · rintro ⟨q, hq⟩
                  refine ⟨q, ?_⟩
                  have hp2_ne : (p : ℤ) ^ 2 ≠ 0 := by have := hp.pos; positivity
                  rw [hq, mul_assoc, Int.mul_ediv_cancel_left _ hp2_ne]
              have hdiv : (D / (p : ℤ) ^ 2) / (p : ℤ) ^ (2 * m) = D / (p : ℤ) ^ (2 * (m + 1)) := by
                rw [hpow_int, Int.ediv_ediv_of_nonneg (sq_nonneg _)]
              have hsub : n + 2 - (m + 1) = n + 1 - m := by omega
              simp only [hdvd_iff, hdiv, hsub]
              split_ifs
              · have hpow : (p : ℚ) ^ (2 * k - 3) *
                    (p : ℚ) ^ ((n + 1 - m) * (k - 2) + m * (2 * k - 3)) =
                    (p : ℚ) ^ ((n + 1 - m) * (k - 2) + (m + 1) * (2 * k - 3)) := by
                  rw [← pow_add]; congr 1; ring
                linear_combination (nu (p ^ (n + 1 - m)) (D / (p : ℤ) ^ (2 * (m + 1))) : ℚ) *
                  c (D / (p : ℤ) ^ (2 * (m + 1))) * hpow
              · ring
          rw [hterm0, hpart1, hpart2]
          ring
        · simp only [hp2, hdisc, and_false, ↓reduceIte]
          have h0_1 :
              ∑ m ∈ Finset.range (n + 1),
                ((p : ℚ) ^ ((n + 2 - m) * (k - 2))) * (p : ℚ) *
                  (nu (p ^ (n - m)) (D / (p : ℤ) ^ 2) : ℚ) * c ((p : ℤ) ^ (2 * m) * D) = 0 := by
            apply Finset.sum_eq_zero
            intro m _
            rw [nu_eq_zero_of_not_isDisc (pow_pos hp.pos _) hdisc]
            simp
          have h0_2 :
              ∑ m ∈ Finset.Icc 1 (n + 2),
                (if (p : ℤ) ^ (2 * m) ∣ D then
                  ((p : ℚ) ^ ((n + 2 - m) * (k - 2) + m * (2 * k - 3))) *
                    (nu (p ^ (n + 2 - m)) (D / (p : ℤ) ^ (2 * m)) : ℚ) *
                    c (D / (p : ℤ) ^ (2 * m))
                else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro m hm
            simp only [Finset.mem_Icc] at hm
            split_ifs with hd
            · have hnd : ¬ isDisc (D / (p : ℤ) ^ (2 * m)) := by
                intro hmd
                have hpow : (p : ℤ) ^ (2 * m) = (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * (m - 1)) := by
                  rw [← pow_add]; congr 1; omega
                have heq : D / (p : ℤ) ^ 2 = ((p ^ (m - 1) : ℕ) : ℤ) ^ 2 * (D / (p : ℤ) ^ (2 * m)) := by
                  have hp2_ne : (p : ℤ) ^ 2 ≠ 0 := by have := hp.pos; positivity
                  apply mul_left_cancel₀ hp2_ne
                  rw [Int.mul_ediv_cancel' hp2]
                  push_cast
                  rw [← pow_mul, mul_comm (m - 1) 2, ← mul_assoc, ← hpow, Int.mul_ediv_cancel' hd]
                rw [heq] at hdisc
                exact hdisc (isDisc_mul_sq (p ^ (m - 1)) hmd)
              rw [nu_eq_zero_of_not_isDisc (pow_pos hp.pos _) hnd]
              simp
            · rfl
          rw [h0_1, h0_2, add_zero]
      · simp only [hp2, false_and, ↓reduceIte]
        have h0_2 :
            ∑ m ∈ Finset.Icc 1 (n + 2),
              (if (p : ℤ) ^ (2 * m) ∣ D then
                ((p : ℚ) ^ ((n + 2 - m) * (k - 2) + m * (2 * k - 3))) *
                  (nu (p ^ (n + 2 - m)) (D / (p : ℤ) ^ (2 * m)) : ℚ) *
                  c (D / (p : ℤ) ^ (2 * m))
              else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro m hm
          simp only [Finset.mem_Icc] at hm
          have hnot : ¬ ((p : ℤ) ^ (2 * m) ∣ D) := by
            intro h
            exact hp2 (dvd_trans (pow_dvd_pow (p : ℤ) (by omega : 2 ≤ 2 * m)) h)
          simp [hnot]
        simp [h0_2]
    -- Step 4: p^(2k-3) * U_op n at D
    have hU_prev :
        ((p : ℚ) ^ (2 * k - 3)) * U_op k p n c D =
        (((p : ℚ) ^ (n * (k - 2) + (2 * k - 3))) * (nu (p ^ n) D : ℚ) * c D) +
        (∑ m ∈ Finset.Icc 1 n,
          ((p : ℚ) ^ ((n + 2 - m) * (k - 2))) * (p : ℚ) * (nu (p ^ (n - m)) D : ℚ) *
            c ((p : ℤ) ^ (2 * m) * D)) +
        (∑ m ∈ Finset.Icc 1 n,
          if (p : ℤ) ^ (2 * m) ∣ D then
            ((p : ℚ) ^ ((n - m) * (k - 2) + (m + 1) * (2 * k - 3))) *
              (nu (p ^ (n - m)) (D / (p : ℤ) ^ (2 * m)) : ℚ) *
              c (D / (p : ℤ) ^ (2 * m))
          else 0) := by
      unfold U_op
      simp only [hD, ↓reduceIte, mul_add]
      have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp), mul_add]
      have h0 :
          ((p : ℚ) ^ (2 * k - 3)) * (((p : ℚ) ^ ((n - 0) * (k - 2))) * (nu (p ^ (n - 0)) D : ℚ) *
            c ((p : ℤ) ^ (2 * 0) * D)) =
          ((p : ℚ) ^ (n * (k - 2) + (2 * k - 3))) * (nu (p ^ n) D : ℚ) * c D := by
        simp only [Nat.sub_zero, mul_zero, pow_zero, one_mul, pow_add]; ring
      have h1 :
          ((p : ℚ) ^ (2 * k - 3)) *
            ∑ m ∈ Finset.Icc 1 n,
              ((p : ℚ) ^ ((n - m) * (k - 2))) * (nu (p ^ (n - m)) D : ℚ) *
                c ((p : ℤ) ^ (2 * m) * D) =
          ∑ m ∈ Finset.Icc 1 n,
            ((p : ℚ) ^ ((n + 2 - m) * (k - 2))) * (p : ℚ) * (nu (p ^ (n - m)) D : ℚ) *
              c ((p : ℤ) ^ (2 * m) * D) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        simp only [Finset.mem_Icc] at hm
        have hpow : (p : ℚ) ^ (2 * k - 3) * (p : ℚ) ^ ((n - m) * (k - 2)) =
            (p : ℚ) ^ ((n + 2 - m) * (k - 2)) * (p : ℚ) := by
          rw [← pow_add, ← pow_succ]
          congr 1
          have h1 : n + 2 - m = (n - m) + 2 := by omega
          rw [h1, add_mul]
          omega
        linear_combination (nu (p ^ (n - m)) D : ℚ) * c ((p : ℤ) ^ (2 * m) * D) * hpow
      have h2 :
          ((p : ℚ) ^ (2 * k - 3)) *
            ∑ m ∈ Finset.Icc 1 n,
              (if (p : ℤ) ^ (2 * m) ∣ D then
                ((p : ℚ) ^ ((n - m) * (k - 2) + m * (2 * k - 3))) *
                  (nu (p ^ (n - m)) (D / (p : ℤ) ^ (2 * m)) : ℚ) *
                  c (D / (p : ℤ) ^ (2 * m))
              else 0) =
          ∑ m ∈ Finset.Icc 1 n,
            if (p : ℤ) ^ (2 * m) ∣ D then
              ((p : ℚ) ^ ((n - m) * (k - 2) + (m + 1) * (2 * k - 3))) *
                (nu (p ^ (n - m)) (D / (p : ℤ) ^ (2 * m)) : ℚ) *
                c (D / (p : ℤ) ^ (2 * m))
            else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        split_ifs
        · have hpow : (p : ℚ) ^ (2 * k - 3) *
              (p : ℚ) ^ ((n - m) * (k - 2) + m * (2 * k - 3)) =
              (p : ℚ) ^ ((n - m) * (k - 2) + (m + 1) * (2 * k - 3)) := by
            rw [← pow_add]; congr 1; ring
          linear_combination (nu (p ^ (n - m)) (D / (p : ℤ) ^ (2 * m)) : ℚ) *
            c (D / (p : ℤ) ^ (2 * m)) * hpow
        · ring
      rw [h0, h1, h2]
    -- Combine all four pieces!
    rw [hU_mul, hU_kron, hU_div, hU_prev]
    -- The Icc 1 (n+2) parts match identically and the two extra terms cancel!
    -- We are left to compare the range (n+3) sum in U_op (n+2) with the remaining sums!
    have hmain_sum :
        (∑ m ∈ Finset.range (n + 3),
          ((p : ℚ) ^ ((n + 2 - m) * (k - 2))) * (nu (p ^ (n + 2 - m)) D : ℚ) *
            c ((p : ℤ) ^ (2 * m) * D)) =
        (∑ m ∈ Finset.Icc 1 (n + 2),
          ((p : ℚ) ^ ((n + 2 - m) * (k - 2))) * (nu (p ^ (n + 2 - m)) ((p : ℤ) ^ 2 * D) : ℚ) *
            c ((p : ℤ) ^ (2 * m) * D)) +
        (∑ m ∈ Finset.range (n + 2),
          ((p : ℚ) ^ ((n + 2 - m) * (k - 2))) * (kroneckerPrime D p : ℚ) *
            (nu (p ^ (n + 1 - m)) D : ℚ) * c ((p : ℤ) ^ (2 * m) * D)) +
        (∑ m ∈ Finset.range (n + 1),
          if (p : ℤ) ^ 2 ∣ D then
            ((p : ℚ) ^ ((n + 2 - m) * (k - 2))) * (p : ℚ) *
              (nu (p ^ (n - m)) (D / (p : ℤ) ^ 2) : ℚ) * c ((p : ℤ) ^ (2 * m) * D)
          else 0) -
        (∑ m ∈ Finset.Icc 1 n,
          ((p : ℚ) ^ ((n + 2 - m) * (k - 2))) * (p : ℚ) * (nu (p ^ (n - m)) D : ℚ) *
            c ((p : ℤ) ^ (2 * m) * D)) := by
      -- Split each sum into m = 0, m ∈ Icc 1 n, m = n+1, m = n+2
      have hsplit_n3 : ∀ f : ℕ → ℚ,
          ∑ m ∈ Finset.range (n + 3), f m =
          f 0 + (∑ m ∈ Finset.Icc 1 n, f m) + f (n + 1) + f (n + 2) := by
        intro f
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hr : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hr, Finset.sum_insert (by simp)]
      have hsplit_n2 : ∀ f : ℕ → ℚ,
          ∑ m ∈ Finset.range (n + 2), f m =
          f 0 + (∑ m ∈ Finset.Icc 1 n, f m) + f (n + 1) := by
        intro f
        rw [Finset.sum_range_succ]
        have hr : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hr, Finset.sum_insert (by simp)]
      have hsplit_n1 : ∀ f : ℕ → ℚ,
          ∑ m ∈ Finset.range (n + 1), f m = f 0 + ∑ m ∈ Finset.Icc 1 n, f m := by
        intro f
        have hr : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hr, Finset.sum_insert (by simp)]
      have hsplit_icc : ∀ f : ℕ → ℚ,
          ∑ m ∈ Finset.Icc 1 (n + 2), f m =
          (∑ m ∈ Finset.Icc 1 n, f m) + f (n + 1) + f (n + 2) := by
        intro f
        have h1 : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h2 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp)]
        ring
      rw [hsplit_n3, hsplit_icc, hsplit_n2, hsplit_n1]
      -- Compare m = 0:
      have hm0 :
          ((p : ℚ) ^ ((n + 2 - 0) * (k - 2))) * (nu (p ^ (n + 2 - 0)) D : ℚ) * c ((p : ℤ) ^ (2 * 0) * D) =
          ((p : ℚ) ^ ((n + 2 - 0) * (k - 2))) * (kroneckerPrime D p : ℚ) * (nu (p ^ (n + 1 - 0)) D : ℚ) *
            c ((p : ℤ) ^ (2 * 0) * D) +
          (if (p : ℤ) ^ 2 ∣ D then
            ((p : ℚ) ^ ((n + 2 - 0) * (k - 2))) * (p : ℚ) * (nu (p ^ (n - 0)) (D / (p : ℤ) ^ 2) : ℚ) *
              c ((p : ℤ) ^ (2 * 0) * D)
          else 0) := by
        simp only [Nat.sub_zero, mul_zero, pow_zero, one_mul]
        rw [nu_prime_pow_rec hp n hD]
        split_ifs <;> ring
      -- Compare m = n + 1:
      have hmn1 :
          ((p : ℚ) ^ ((n + 2 - (n + 1)) * (k - 2))) * (nu (p ^ (n + 2 - (n + 1))) D : ℚ) *
            c ((p : ℤ) ^ (2 * (n + 1)) * D) =
          ((p : ℚ) ^ ((n + 2 - (n + 1)) * (k - 2))) * (nu (p ^ (n + 2 - (n + 1))) ((p : ℤ) ^ 2 * D) : ℚ) *
            c ((p : ℤ) ^ (2 * (n + 1)) * D) +
          ((p : ℚ) ^ ((n + 2 - (n + 1)) * (k - 2))) * (kroneckerPrime D p : ℚ) *
            (nu (p ^ (n + 1 - (n + 1))) D : ℚ) * c ((p : ℤ) ^ (2 * (n + 1)) * D) := by
        simp only [show n + 2 - (n + 1) = 1 by omega, Nat.sub_self, pow_one, pow_zero, one_mul]
        have h1 : (nu p D : ℚ) = 1 + (kroneckerPrime D p : ℚ) := by
          exact_mod_cast nu_prime hp hD
        have h2 : (nu p ((p : ℤ) ^ 2 * D) : ℚ) = 1 := by
          have hk0 : kroneckerPrime ((p : ℤ) ^ 2 * D) p = 0 :=
            kroneckerPrime_eq_zero_of_dvd hp (dvd_mul_of_dvd_left (dvd_pow_self _ (by norm_num)) D)
          have := nu_prime hp hpD
          rw [hk0] at this
          exact_mod_cast this
        rw [h1, h2, nu_one D, if_pos hD]
        simp only [Nat.cast_one]
        ring
      -- Compare m = n + 2:
      have hmn2 :
          ((p : ℚ) ^ ((n + 2 - (n + 2)) * (k - 2))) * (nu (p ^ (n + 2 - (n + 2))) D : ℚ) *
            c ((p : ℤ) ^ (2 * (n + 2)) * D) =
          ((p : ℚ) ^ ((n + 2 - (n + 2)) * (k - 2))) * (nu (p ^ (n + 2 - (n + 2))) ((p : ℤ) ^ 2 * D) : ℚ) *
            c ((p : ℤ) ^ (2 * (n + 2)) * D) := by
        simp only [Nat.sub_self, zero_mul, pow_zero, one_mul, nu_one, hD, hpD, ↓reduceIte]
      -- Compare m ∈ Icc 1 n:
      have hmid :
          ∑ m ∈ Finset.Icc 1 n,
            ((p : ℚ) ^ ((n + 2 - m) * (k - 2))) * (nu (p ^ (n + 2 - m)) D : ℚ) *
              c ((p : ℤ) ^ (2 * m) * D) =
          (∑ m ∈ Finset.Icc 1 n,
            ((p : ℚ) ^ ((n + 2 - m) * (k - 2))) * (nu (p ^ (n + 2 - m)) ((p : ℤ) ^ 2 * D) : ℚ) *
              c ((p : ℤ) ^ (2 * m) * D)) +
          (∑ m ∈ Finset.Icc 1 n,
            ((p : ℚ) ^ ((n + 2 - m) * (k - 2))) * (kroneckerPrime D p : ℚ) *
              (nu (p ^ (n + 1 - m)) D : ℚ) * c ((p : ℤ) ^ (2 * m) * D)) +
          (∑ m ∈ Finset.Icc 1 n,
            if (p : ℤ) ^ 2 ∣ D then
              ((p : ℚ) ^ ((n + 2 - m) * (k - 2))) * (p : ℚ) *
                (nu (p ^ (n - m)) (D / (p : ℤ) ^ 2) : ℚ) * c ((p : ℤ) ^ (2 * m) * D)
            else 0) -
          (∑ m ∈ Finset.Icc 1 n,
            ((p : ℚ) ^ ((n + 2 - m) * (k - 2))) * (p : ℚ) * (nu (p ^ (n - m)) D : ℚ) *
              c ((p : ℤ) ^ (2 * m) * D)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro m hm
        simp only [Finset.mem_Icc] at hm
        have hsub2 : n + 2 - m = (n - m) + 2 := by omega
        have hsub1 : n + 1 - m = (n - m) + 1 := by omega
        rw [hsub2, hsub1]
        have hmul_nu : (nu (p ^ ((n - m) + 2)) ((p : ℤ) ^ 2 * D) : ℚ) =
            (p : ℚ) * (nu (p ^ (n - m)) D : ℚ) := by
          exact_mod_cast nu_prime_pow_mul_sq hp (n - m) D
        rw [hmul_nu, nu_prime_pow_rec hp (n - m) hD]
        split_ifs <;> ring
      linarith [hm0, hmn1, hmn2, hmid]
    unfold U_op
    simp only [hD, ↓reduceIte]
    linarith [hmain_sum]
  · simp only [U_op, heckePrime, hD, ↓reduceIte]
    ring

lemma U_op_eq_heckePrimePow {k : ℕ} (hk : 2 ≤ k) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∀ (c : ℤ → ℚ) (D : ℤ),
      U_op k p (n + 1) c D =
        heckePrimePow k p (n + 1) c D + ((p : ℚ) ^ (k - 2)) * heckePrimePow k p n c D := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c D
    match n with
    | 0 =>
      exact U_op_one hk hp c D
    | 1 =>
      rw [U_op_rec hk hp 0 c D]
      have h1 : U_op k p 1 c =
          fun x => heckePrimePow k p 1 c x + ((p : ℚ) ^ (k - 2)) * heckePrimePow k p 0 c x := by
        funext x; exact U_op_one hk hp c x
      have h0 : U_op k p 0 c D = heckePrimePow k p 0 c D := U_op_zero k p c D
      rw [h1, h0, heckePrime_add, heckePrime_smul]
      have hT10 : heckePrime k p (heckePrimePow k p 0 c) D = heckePrime k p c D :=
        heckePrime_proj k p c D
      rw [hT10]
      simp only [heckePrimePow]
      ring
    | n + 2 =>
      rw [U_op_rec hk hp (n + 1) c D]
      have h1 : U_op k p (n + 2) c =
          fun x => heckePrimePow k p (n + 2) c x + ((p : ℚ) ^ (k - 2)) * heckePrimePow k p (n + 1) c x := by
        funext x; exact ih (n + 1) (by omega) c x
      have h0 : U_op k p (n + 1) c D =
          heckePrimePow k p (n + 1) c D + ((p : ℚ) ^ (k - 2)) * heckePrimePow k p n c D :=
        ih n (by omega) c D
      rw [h1, h0, heckePrime_add, heckePrime_smul]
      simp only [heckePrimePow]
      ring

/-! ### Section 6: Dedekind psi function and full Kohnen-Skoruppa identity (C1) -/

lemma dedekindPsi_one : dedekindPsi 1 = 1 := by
  simp [dedekindPsi]

lemma dedekindPsi_prime_pow {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 1 ≤ j) :
    dedekindPsi (p ^ j) = ((p : ℚ) + 1) * ((p : ℚ) ^ (j - 1)) := by
  unfold dedekindPsi
  rw [Nat.primeFactors_prime_pow (by omega) hp, Finset.prod_singleton]
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpow : ((p ^ j : ℕ) : ℚ) = (p : ℚ) * (p : ℚ) ^ (j - 1) := by
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hj]
  rw [hpow]
  field_simp [hp_ne]

lemma dedekindPsi_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    dedekindPsi (m * n) = dedekindPsi m * dedekindPsi n := by
  unfold dedekindPsi
  have hdisj : Disjoint m.primeFactors n.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpm hpn
    exact (Nat.prime_of_mem_primeFactors hpm).not_dvd_one
      (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpm) (Nat.dvd_of_mem_primeFactors hpn))
  rw [Nat.primeFactors_mul (by omega) (by omega), Finset.prod_union hdisj, Nat.cast_mul]
  ring

def KS_RHS (k N : ℕ) (c : ℤ → ℚ) (D : ℤ) : ℚ :=
  ∑ t ∈ N.divisors, dedekindPsi t * ((t : ℚ) ^ (k - 2)) * heckeOp k (N / t) c D

lemma W_prime_pow_eq_RHS {k : ℕ} (hk : 2 ≤ k) {p : ℕ} (hp : p.Prime) (n : ℕ)
    (c : ℤ → ℚ) (D : ℤ) :
    W k (p ^ n) c D = KS_RHS k (p ^ n) c D := by
  rw [W_eq_W_quad k (pow_pos hp.pos n)]
  induction n with
  | zero =>
    unfold W_quad KS_RHS
    simp only [pow_zero, Nat.divisors_one, Finset.sum_singleton, dedekindPsi_one, Nat.cast_one,
      one_pow, one_mul, Nat.div_one]
    have hq1 : quads 1 = {((1, 1), (1, 1))} := by
      ext ⟨⟨g, a⟩, ⟨b, u⟩⟩
      simp only [quads, Finset.mem_filter, Finset.mem_product, Nat.divisors_one,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, _, _⟩; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      · rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; simp
    rw [hq1, Finset.sum_singleton]
    have hhecke1 : heckeOp k 1 c D = proj c D := by
      rw [show (1 : ℕ) = p ^ 0 by simp, heckeOp_prime_pow k hp 0 c D]
      rfl
    rw [hhecke1]
    by_cases hD : isDisc D <;> simp [proj, hD, nu_one]
  | succ n ih =>
    have hsub := W_quad_prime_pow_sub hk hp n c D
    have hU := U_op_eq_heckePrimePow hk hp n c D
    rw [ih] at hsub
    have hW : W_quad k (p ^ (n + 1)) c D =
        ((p : ℚ) ^ (k - 1)) * KS_RHS k (p ^ n) c D +
          heckePrimePow k p (n + 1) c D + ((p : ℚ) ^ (k - 2)) * heckePrimePow k p n c D := by
      linarith [hsub, hU]
    rw [hW]
    unfold KS_RHS
    rw [Nat.divisors_prime_pow hp, Nat.divisors_prime_pow hp, Finset.sum_map, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hpow_div : ∀ m j, j ≤ m → p ^ m / p ^ j = p ^ (m - j) := by
      intro m j hjm
      apply Nat.div_eq_of_eq_mul_left (pow_pos hp.pos j)
      rw [← pow_add, Nat.sub_add_cancel hjm]
    have hRHS_succ :
        ∑ j ∈ Finset.range (n + 1 + 1),
          dedekindPsi (p ^ j) * (((p ^ j : ℕ) : ℚ) ^ (k - 2)) * heckeOp k (p ^ (n + 1) / p ^ j) c D =
        heckePrimePow k p (n + 1) c D +
        ∑ j ∈ Finset.range (n + 1),
          dedekindPsi (p ^ (j + 1)) * (((p ^ (j + 1) : ℕ) : ℚ) ^ (k - 2)) *
            heckePrimePow k p (n - j) c D := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, dedekindPsi_one, Nat.cast_one, one_pow, one_mul, Nat.div_one,
        heckeOp_prime_pow k hp]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_range] at hj
      rw [hpow_div (n + 1) (j + 1) (by omega), show n + 1 - (j + 1) = n - j by omega,
          heckeOp_prime_pow k hp]
    have hRHS_prev :
        ((p : ℚ) ^ (k - 1)) *
          ∑ j ∈ Finset.range (n + 1),
            dedekindPsi (p ^ j) * (((p ^ j : ℕ) : ℚ) ^ (k - 2)) * heckeOp k (p ^ n / p ^ j) c D =
        ((p : ℚ) ^ (k - 1)) * heckePrimePow k p n c D +
        ∑ j ∈ Finset.Icc 1 n,
          dedekindPsi (p ^ (j + 1)) * (((p ^ (j + 1) : ℕ) : ℚ) ^ (k - 2)) *
            heckePrimePow k p (n - j) c D := by
      have hr : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp), mul_add, Finset.mul_sum]
      congr 1
      · simp only [pow_zero, dedekindPsi_one, Nat.cast_one, one_pow, one_mul, Nat.div_one,
          heckeOp_prime_pow k hp]
      · apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.mem_Icc] at hj
        rw [hpow_div n j hj.2, heckeOp_prime_pow k hp]
        rw [dedekindPsi_prime_pow hp hj.1, dedekindPsi_prime_pow hp (by omega : 1 ≤ j + 1),
          Nat.add_sub_cancel]
        push_cast
        have hpow : (p : ℚ) ^ (k - 1) * ((p : ℚ) ^ (j - 1) * (p : ℚ) ^ (j * (k - 2))) =
            (p : ℚ) ^ j * (p : ℚ) ^ ((j + 1) * (k - 2)) := by
          rw [← pow_add, ← pow_add, ← pow_add]
          congr 1
          have h1 : (j + 1) * (k - 2) = j * (k - 2) + (k - 2) := by ring
          omega
        rw [← pow_mul, ← pow_mul]
        linear_combination ((p : ℚ) + 1) * heckePrimePow k p (n - j) c D * hpow
    rw [hRHS_succ, hRHS_prev]
    have hrange_split : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange_split, Finset.sum_insert (by simp)]
    have hpsip : dedekindPsi p = (p : ℚ) + 1 := by
      simpa using dedekindPsi_prime_pow hp (le_refl 1)
    simp only [zero_add, pow_one, Nat.sub_zero]
    rw [hpsip]
    have hpk : (p : ℚ) ^ (k - 1) = (p : ℚ) * (p : ℚ) ^ (k - 2) := by
      rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
    rw [hpk]
    ring

lemma KS_RHS_mul (k : ℕ) {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hcop : Nat.Coprime M N)
    (c : ℤ → ℚ) (D : ℤ) :
    KS_RHS k (M * N) c D = KS_RHS k M (KS_RHS k N c) D := by
  unfold KS_RHS
  have hexpand :
      ∑ t₁ ∈ M.divisors,
        dedekindPsi t₁ * ((t₁ : ℚ) ^ (k - 2)) *
          heckeOp k (M / t₁)
            (fun x => ∑ t₂ ∈ N.divisors, dedekindPsi t₂ * ((t₂ : ℚ) ^ (k - 2)) * heckeOp k (N / t₂) c x) D =
      ∑ t ∈ M.divisors ×ˢ N.divisors,
        dedekindPsi (t.1 * t.2) * (((t.1 * t.2 : ℕ) : ℚ) ^ (k - 2)) *
          heckeOp k ((M * N) / (t.1 * t.2)) c D := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro t₁ ht₁
    rw [heckeOp_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t₂ ht₂
    have ht1_dvd : t₁ ∣ M := Nat.dvd_of_mem_divisors ht₁
    have ht2_dvd : t₂ ∣ N := Nat.dvd_of_mem_divisors ht₂
    have ht1_pos : 1 ≤ t₁ := Nat.pos_of_mem_divisors ht₁
    have ht2_pos : 1 ≤ t₂ := Nat.pos_of_mem_divisors ht₂
    have hcop_t : Nat.Coprime t₁ t₂ := (hcop.coprime_dvd_left ht1_dvd).coprime_dvd_right ht2_dvd
    have hcop_q : Nat.Coprime (M / t₁) (N / t₂) :=
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd ht1_dvd)).coprime_dvd_right (Nat.div_dvd_of_dvd ht2_dvd)
    have hq1_pos : 1 ≤ M / t₁ := Nat.div_pos (Nat.le_of_dvd (by omega) ht1_dvd) ht1_pos
    have hq2_pos : 1 ≤ N / t₂ := Nat.div_pos (Nat.le_of_dvd (by omega) ht2_dvd) ht2_pos
    have hdiv_eq : (M * N) / (t₁ * t₂) = (M / t₁) * (N / t₂) := by
      apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos ht1_pos ht2_pos)
      calc M * N = (M / t₁ * t₁) * (N / t₂ * t₂) := by
            rw [Nat.div_mul_cancel ht1_dvd, Nat.div_mul_cancel ht2_dvd]
        _ = (M / t₁) * (N / t₂) * (t₁ * t₂) := by ring
    rw [heckeOp_smul, dedekindPsi_mul ht1_pos ht2_pos hcop_t, hdiv_eq,
        heckeOp_mul k hq1_pos hq2_pos hcop_q]
    push_cast
    rw [mul_pow]
    ring
  rw [hexpand]
  symm
  apply Finset.sum_bij (fun t _ => t.1 * t.2)
  · intro t ht
    simp only [Finset.mem_product, Nat.mem_divisors] at ht ⊢
    exact ⟨mul_dvd_mul ht.1.1 ht.2.1, mul_ne_zero ht.1.2 ht.2.2⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_product, Nat.mem_divisors] at ht₁ ht₂
    have hc1 : Nat.Coprime t₁.1 t₂.2 := (hcop.coprime_dvd_left ht₁.1.1).coprime_dvd_right ht₂.2.1
    have hc2 : Nat.Coprime t₂.1 t₁.2 := (hcop.coprime_dvd_left ht₂.1.1).coprime_dvd_right ht₁.2.1
    have h1 : t₁.1 ∣ t₂.1 := hc1.dvd_of_dvd_mul_right ⟨t₁.2, heq.symm⟩
    have h2 : t₂.1 ∣ t₁.1 := hc2.dvd_of_dvd_mul_right ⟨t₂.2, heq⟩
    have hx : t₁.1 = t₂.1 := Nat.dvd_antisymm h1 h2
    have hx_pos : 0 < t₁.1 := Nat.pos_of_dvd_of_pos ht₁.1.1 (by omega)
    exact Prod.ext hx (Nat.eq_of_mul_eq_mul_left hx_pos (hx ▸ heq))
  · intro t ht
    rw [Nat.mem_divisors] at ht
    refine ⟨(Nat.gcd t M, Nat.gcd t N), ?_, ?_⟩
    · simp only [Finset.mem_product, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right t M, by omega⟩, ⟨Nat.gcd_dvd_right t N, by omega⟩⟩
    · exact gcd_mul_gcd_of_dvd_mul hcop ht.1
  · intro t _; rfl

lemma W_eq_KS_RHS {k : ℕ} (hk : 2 ≤ k) :
    ∀ (N : ℕ), 1 ≤ N → ∀ (c : ℤ → ℚ) (D : ℤ), W k N c D = KS_RHS k N c D := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN c D
    by_cases hN1 : N = 1
    · subst hN1
      simpa using W_prime_pow_eq_RHS hk Nat.prime_two 0 c D
    · have hN2 : 2 ≤ N := by omega
      let p := N.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      let a := N.factorization p
      have ha : 1 ≤ a := by
        have hd : p ∣ N := Nat.minFac_dvd N
        exact Nat.Prime.factorization_pos_of_dvd hp (by omega) hd
      let M := p ^ a
      let K := N / M
      have hM_dvd : M ∣ N := Nat.ordProj_dvd N p
      have hM_pos : 1 ≤ M := pow_pos hp.pos a
      have hMK : M * K = N := Nat.mul_div_cancel' hM_dvd
      have hK_pos : 1 ≤ K := by
        rcases Nat.eq_zero_or_pos K with h0 | hpos
        · rw [h0, mul_zero] at hMK; omega
        · exact hpos
      have hcop : Nat.Coprime M K := by
        have hnotdvd : ¬ (p ∣ K) := by
          intro hpk
          have h1 : p ^ (a + 1) ∣ N := by
            rw [← hMK, pow_succ]
            exact mul_dvd_mul_left (p ^ a) hpk
          have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp h1
          omega
        exact (hp.coprime_iff_not_dvd.mpr hnotdvd).pow_left a
      by_cases hK1 : K = 1
      · have hN_eq : N = p ^ a := by rw [← hMK, hK1, mul_one]
        rw [hN_eq]
        exact W_prime_pow_eq_RHS hk hp a c D
      · have hK_lt : K < N := by
          have hM2 : 2 ≤ M := by
            calc 2 ≤ p := hp.two_le
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
          nlinarith
        rw [← hMK, W_mul_coprime k hM_pos hK_pos hcop, KS_RHS_mul k hM_pos hK_pos hcop]
        have hWK : W k K c = KS_RHS k K c := by
          funext x; exact ih K hK_lt hK_pos c x
        rw [hWK]
        exact W_prime_pow_eq_RHS hk hp a (KS_RHS k K c) D

end OMA.P_mo_322761

theorem OMA.solution : type_of% @OMA.S_mo_322761.main := by
  intro k hk c
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N hN D
    exact OMA.P_mo_322761.W_eq_KS_RHS hk N hN c D
  · intro m n hm hn hcop D
    exact OMA.P_mo_322761.heckeOp_mul k hm hn hcop c D
  · intro p a hp ha D
    exact OMA.P_mo_322761.heckeOp_prime_pow_rec k hp ha c D
  · intro M N hM hN hcop D
    exact OMA.P_mo_322761.W_mul_coprime k hM hN hcop c D
  · intro p hp D
    exact OMA.P_mo_322761.W_prime hk hp c D
