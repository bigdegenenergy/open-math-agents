import OMAStatements.S_mo_473774
import Mathlib

open OMA.S_mo_473774

namespace OMA.P_mo_473774

open Finset

theorem split_sum {α R : Type} [Fintype α] [DecidableEq α] [CommRing R]
    (lt : α → α → Prop) [DecidableRel lt]
    (htri : ∀ p q, lt p q ∨ p = q ∨ lt q p) (hasymm : ∀ p q, lt p q → ¬ lt q p)
    (g : α → α → R) :
    ∑ p, ∑ q, g p q = (∑ p, ∑ q, if lt p q then g p q else 0) +
      (∑ p, ∑ q, if lt p q then g q p else 0) + ∑ p, g p p := by
  have hirr : ∀ p, ¬ lt p p := fun p h => hasymm p p h h
  have h : ∀ p q, g p q = (if lt p q then g p q else 0) + (if lt q p then g p q else 0) +
      (if p = q then g p q else 0) := by
    intro p q
    rcases htri p q with h | h | h
    · have h1 := hasymm p q h
      have h2 : p ≠ q := by rintro rfl; exact hirr p h
      simp [h, h1, h2]
    · subst h; simp [hirr]
    · have h1 := hasymm q p h
      have h2 : p ≠ q := by rintro rfl; exact hirr p h
      simp [h, h1, h2]
  calc ∑ p, ∑ q, g p q = ∑ p, ∑ q, ((if lt p q then g p q else 0) + (if lt q p then g p q else 0) +
      (if p = q then g p q else 0)) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => h p q
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        congr 1
        · congr 1
          exact Finset.sum_comm
        · simp

theorem splitFin {R : Type} [CommRing R] {r : ℕ} (g : Fin r → Fin r → R) :
    ∑ i, ∑ j, g i j = (∑ i, ∑ j, if i < j then g i j else 0) +
      (∑ i, ∑ j, if i < j then g j i else 0) + ∑ i, g i i :=
  split_sum (· < ·) (fun p q => lt_trichotomy p q) (fun p q h => lt_asymm h) g

theorem keyK {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) :
    chern1 x ^ 2 = 2 * chern2 x + powerSum2 x := by
  have h := splitFin (fun i j => x i * x j)
  have h2 : (∑ i : Fin r, ∑ j : Fin r, if i < j then x j * x i else 0) = chern2 x := by
    unfold chern2
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  rw [chern1, sq, Finset.sum_mul_sum, h, h2]
  unfold chern2 powerSum2
  simp only [sq]
  ring

theorem discD {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) :
    bogomolovDisc r (chern1 x) (chern2 x) = chern1 x ^ 2 - (r : R) * powerSum2 x := by
  unfold bogomolovDisc
  linear_combination (-(r : R)) * keyK x

theorem rp2 {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) :
    (r : R) * powerSum2 x = (∑ i : Fin r, ∑ j : Fin r, if i < j then x i ^ 2 else 0) +
      (∑ i : Fin r, ∑ j : Fin r, if i < j then x j ^ 2 else 0) + powerSum2 x := by
  have h := splitFin (fun i j => x i ^ 2)
  have hl : ∑ i : Fin r, ∑ j : Fin r, x i ^ 2 = (r : R) * powerSum2 x := by
    simp [powerSum2, Finset.mul_sum]
  rw [← hl, h]
  rfl

theorem rc1 {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) :
    (r : R) * chern1 x = (∑ i : Fin r, ∑ j : Fin r, if i < j then x i else 0) +
      (∑ i : Fin r, ∑ j : Fin r, if i < j then x j else 0) + chern1 x := by
  have h := splitFin (fun i j => x i)
  have hl : ∑ i : Fin r, ∑ j : Fin r, x i = (r : R) * chern1 x := by
    simp [chern1, Finset.mul_sum]
  rw [← hl, h]
  rfl

def cntN (R : Type) [CommRing R] (r : ℕ) : R :=
  ∑ i : Fin r, ∑ j : Fin r, if i < j then (1 : R) else 0

theorem hN (R : Type) [CommRing R] (r : ℕ) : 2 * cntN R r = (r : R) * ((r : R) - 1) := by
  have h := splitFin (R := R) (r := r) (fun _ _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  unfold cntN
  linear_combination -h

theorem negQ {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) :
    bogomolovDisc r (chern1 x) (chern2 x) =
      -(∑ i : Fin r, ∑ j : Fin r, if i < j then (x i - x j) ^ 2 else 0) := by
  have hQ : (∑ i : Fin r, ∑ j : Fin r, if i < j then (x i - x j) ^ 2 else 0) =
      (∑ i : Fin r, ∑ j : Fin r, if i < j then x i ^ 2 else 0) +
      (∑ i : Fin r, ∑ j : Fin r, if i < j then x j ^ 2 else 0) - 2 * chern2 x := by
    unfold chern2
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [discD, hQ]
  linear_combination keyK x - rp2 x

theorem endC1 {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) : endChern1 x = 0 := by
  unfold endChern1 endRoots
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_sub_distrib, Finset.smul_sum]

theorem twoE2 {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) :
    2 * endChern2 x = 2 * bogomolovDisc r (chern1 x) (chern2 x) := by
  have h := split_sum (fun p q : Fin r × Fin r => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2))
    (by
      intro p q
      rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases lt_trichotomy p.2 q.2 with h2 | h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr (Or.inl (Prod.ext h1 h2))
        · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
      · exact Or.inr (Or.inr (Or.inl h1)))
    (by
      intro p q h h'
      simp only [Fin.lt_def, Fin.ext_iff] at h h'
      omega)
    (fun p q => endRoots x p * endRoots x q)
  have hsq : (∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r, endRoots x p * endRoots x q) = 0 := by
    rw [← Finset.sum_mul_sum]
    have := endC1 x
    unfold endChern1 at this
    rw [this, zero_mul]
  have h2 : (∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r,
      if (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) then endRoots x q * endRoots x p else 0) =
      endChern2 x := by
    unfold endChern2
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  have hd : (∑ p : Fin r × Fin r, endRoots x p * endRoots x p) =
      2 * (r : R) * powerSum2 x - 2 * chern1 x ^ 2 := by
    unfold endRoots
    rw [Fintype.sum_prod_type]
    have e : ∀ i j : Fin r, (x i - x j) * (x i - x j) = x i ^ 2 + x j ^ 2 - 2 * (x i * x j) := by
      intro i j; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sq (chern1 x), chern1, Finset.sum_mul_sum]
    simp only [powerSum2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  rw [hsq, h2] at h
  have h3 : endChern2 x = (∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r,
      if (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) then endRoots x p * endRoots x q else 0) := rfl
  rw [← h3, hd] at h
  rw [discD]
  linear_combination -h

theorem map_chern1 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {r : ℕ} (x : Fin r → R) :
    f (chern1 x) = chern1 (fun i => f (x i)) := by
  simp [chern1, map_sum]

theorem map_chern2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {r : ℕ} (x : Fin r → R) :
    f (chern2 x) = chern2 (fun i => f (x i)) := by
  simp only [chern2, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem map_endChern2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {r : ℕ}
    (x : Fin r → R) : f (endChern2 x) = endChern2 (fun i => f (x i)) := by
  simp only [endChern2, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [endRoots]

theorem map_disc {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : ℕ) (a b : R) :
    f (bogomolovDisc r a b) = bogomolovDisc r (f a) (f b) := by
  simp [bogomolovDisc, map_ofNat]

theorem endC2 {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) :
    endChern2 x = bogomolovDisc r (chern1 x) (chern2 x) := by
  let X : Fin r → MvPolynomial (Fin r) ℤ := fun i => MvPolynomial.X i
  have h2 : (2 : MvPolynomial (Fin r) ℤ) ≠ 0 := by
    exact two_ne_zero
  have hX : endChern2 X = bogomolovDisc r (chern1 X) (chern2 X) :=
    mul_left_cancel₀ h2 (twoE2 X)
  let f : MvPolynomial (Fin r) ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) x
  have hfx : (fun i => f (X i)) = x := by funext i; simp [f, X]
  have := congrArg f hX
  rw [map_endChern2, map_disc, map_chern1, map_chern2, hfx] at this
  exact this

theorem c1tw {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) (ℓ : R) :
    chern1 (twistRoots x ℓ) = chern1 x + (r : R) * ℓ := by
  simp [chern1, twistRoots, Finset.sum_add_distrib]

theorem c2tw {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) (ℓ : R) :
    chern2 (twistRoots x ℓ) = chern2 x + ((r : R) - 1) * chern1 x * ℓ + cntN R r * ℓ ^ 2 := by
  have e : ∀ i j : Fin r, (if i < j then (x i + ℓ) * (x j + ℓ) else 0) =
      (if i < j then x i * x j else 0) + ℓ * (if i < j then x i else 0) +
      ℓ * (if i < j then x j else 0) + ℓ ^ 2 * (if i < j then (1 : R) else 0) := by
    intro i j; split_ifs <;> ring
  have hS := rc1 x
  unfold chern2 twistRoots cntN
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination (-ℓ) * hS

theorem c1dual {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) :
    chern1 (dualRoots x) = - chern1 x := by
  simp [chern1, dualRoots]

theorem p2dual {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) :
    powerSum2 (dualRoots x) = powerSum2 x := by
  simp [powerSum2, dualRoots]

theorem c1append {R : Type} [CommRing R] {r₁ r₂ : ℕ} (x : Fin r₁ → R) (y : Fin r₂ → R) :
    chern1 (sumRoots x y) = chern1 x + chern1 y := by
  simp [chern1, sumRoots, Fin.sum_univ_add]

theorem p2append {R : Type} [CommRing R] {r₁ r₂ : ℕ} (x : Fin r₁ → R) (y : Fin r₂ → R) :
    powerSum2 (sumRoots x y) = powerSum2 x + powerSum2 y := by
  simp [powerSum2, sumRoots, Fin.sum_univ_add]

theorem tensorPart {R : Type} [CommRing R] (r₁ r₂ : ℕ) (x : Fin r₁ → R) (y : Fin r₂ → R) :
    bogomolovDisc (r₁ * r₂) (chern1 (tensorRoots x y)) (chern2 (tensorRoots x y)) =
        (r₂ : R) ^ 2 * bogomolovDisc r₁ (chern1 x) (chern2 x) +
        (r₁ : R) ^ 2 * bogomolovDisc r₂ (chern1 y) (chern2 y) := by
  rcases r₂ with _ | m
  · have : IsEmpty (Fin (r₁ * 0)) := by rw [Nat.mul_zero]; infer_instance
    simp [bogomolovDisc, chern1, chern2, Finset.univ_eq_empty]
  · have ht : ∀ (i : Fin r₁) (j : Fin (m + 1)),
        tensorRoots x y (finProdFinEquiv (i, j)) = x i + y j := by
      intro i j
      show x _ + y _ = x i + y j
      congr 2
      · ext
        simp only [finProdFinEquiv_apply_val]
        rw [Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.div_eq_of_lt j.isLt, zero_add]
      · ext
        simp only [finProdFinEquiv_apply_val]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    have hsum : ∀ F : Fin (r₁ * (m + 1)) → R,
        ∑ k, F k = ∑ i : Fin r₁, ∑ j : Fin (m + 1), F (finProdFinEquiv (i, j)) := by
      intro F
      rw [← Fintype.sum_prod_type']
      exact (Equiv.sum_comp finProdFinEquiv F).symm
    have hc : chern1 (tensorRoots x y) = ((m + 1 : ℕ) : R) * chern1 x + (r₁ : R) * chern1 y := by
      rw [chern1, hsum]
      simp only [ht, Finset.sum_add_distrib]
      simp [chern1, Finset.mul_sum]
    have hp : powerSum2 (tensorRoots x y) = ((m + 1 : ℕ) : R) * powerSum2 x +
        2 * chern1 x * chern1 y + (r₁ : R) * powerSum2 y := by
      rw [powerSum2, hsum]
      simp only [ht, add_sq, Finset.sum_add_distrib]
      have hm : ∑ i : Fin r₁, ∑ j : Fin (m + 1), 2 * x i * y j = 2 * chern1 x * chern1 y := by
        rw [mul_assoc, chern1, chern1, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hm]
      simp [powerSum2, Finset.mul_sum]
    rw [discD, discD, discD, hc, hp]
    push_cast
    ring

theorem trB {R : Type} [CommRing R] {r : ℕ} (A : Fin r → Fin r → R) :
    matTrace (traceFreeScaled A) = 0 := by
  simp [matTrace, traceFreeScaled, Finset.sum_sub_distrib, Finset.mul_sum]

theorem trB2 {R : Type} [CommRing R] {r : ℕ} (A : Fin r → Fin r → R) :
    matSqTrace (traceFreeScaled A) = (r : R) * ((r : R) * matSqTrace A - (matTrace A) ^ 2) := by
  have e : ∀ i j, traceFreeScaled A i j * traceFreeScaled A j i =
      (r : R) ^ 2 * (A i j * A j i) -
        (if i = j then 2 * (r : R) * matTrace A * A i i - matTrace A ^ 2 else 0) := by
    intro i j
    unfold traceFreeScaled
    by_cases h : i = j
    · subst h
      simp only [if_true]
      ring
    · have h' : j ≠ i := fun e => h e.symm
      simp only [h, h', if_false]
      ring
  unfold matSqTrace
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  unfold matTrace
  ring

theorem diagPart {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) :
    matSqTrace (traceFreeScaled (fun i j => if i = j then x i else 0)) =
      -(r : R) * bogomolovDisc r (chern1 x) (chern2 x) := by
  rw [trB2, discD]
  have h1 : matSqTrace (fun i j : Fin r => if i = j then x i else 0) = powerSum2 x := by
    unfold matSqTrace powerSum2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have h2 : matTrace (fun i j : Fin r => if i = j then x i else 0) = chern1 x := by
    simp [matTrace, chern1]
  rw [h1, h2]
  ring

theorem posPart {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (r : ℕ) (A : Fin r → Fin r → R) (hA : ∀ i j, A i j = A j i) :
    0 ≤ matSqTrace (traceFreeScaled A) ∧
      (matSqTrace (traceFreeScaled A) = 0 ↔
        ∀ i j, (r : R) * A i j = if i = j then matTrace A else 0) := by
  have hB : ∀ i j, traceFreeScaled A j i = traceFreeScaled A i j := by
    intro i j
    unfold traceFreeScaled
    rw [hA j i]
    by_cases h : i = j
    · subst h; rfl
    · rw [if_neg h, if_neg (fun e => h e.symm)]
  have hS : matSqTrace (traceFreeScaled A) =
      ∑ i, ∑ j, traceFreeScaled A i j * traceFreeScaled A i j := by
    unfold matSqTrace
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hB i j]
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      0 ≤ ∑ j, traceFreeScaled A i j * traceFreeScaled A i j :=
    fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  refine ⟨?_, ?_⟩
  · rw [hS]; exact Finset.sum_nonneg hnn
  · rw [hS, Finset.sum_eq_zero_iff_of_nonneg hnn]
    constructor
    · intro h i j
      have := h i (Finset.mem_univ _)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg _)] at this
      have := mul_self_eq_zero.mp (this j (Finset.mem_univ _))
      unfold traceFreeScaled at this
      exact sub_eq_zero.mp this
    · intro h i _
      apply Finset.sum_eq_zero
      intro j _
      have : traceFreeScaled A i j = 0 := by
        unfold traceFreeScaled; rw [h i j]; ring
      rw [this, mul_zero]

end OMA.P_mo_473774

open OMA.P_mo_473774 in
theorem OMA.solution : type_of% @OMA.S_mo_473774.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ r x
    exact ⟨endC1 x, endC2 x, negQ x, discD x⟩
  · intro R _ r
    refine ⟨?_, ?_⟩
    · intro x ℓ
      refine ⟨c1tw x ℓ, ?_, ?_, ?_⟩
      · rw [c2tw]
        linear_combination ℓ ^ 2 * hN R r
      · unfold bogomolovDisc
        rw [c2tw, c1tw]
        linear_combination ((r : R) * ℓ ^ 2) * hN R r
      · rw [discD, discD, c1dual, p2dual]
        ring
    · intro hr A B H
      have h0r : 0 < r := by omega
      let x0 : Fin r → R := fun i => if i = ⟨0, h0r⟩ then 1 else 0
      have hc0 : chern1 x0 = 1 := by simp [x0, chern1]
      have hz : chern1 (0 : Fin r → R) = 0 := by simp [chern1]
      have h1 := H x0 1
      have h0 := H 0 1
      rw [c2tw, c1tw, hc0] at h1
      rw [c2tw, c1tw, hz] at h0
      have hAB : 2 * (r : R) * B + ((r : R) - 1) * A = 0 := by
        linear_combination h1 - h0
      refine ⟨hAB, fun x => ?_⟩
      unfold bogomolovDisc
      linear_combination (chern1 x) ^ 2 * hAB
  · intro R _ r₁ r₂ x y
    refine ⟨?_, tensorPart r₁ r₂ x y⟩
    rw [discD, discD, discD, c1append, p2append]
    push_cast
    ring
  · refine ⟨fun R _ r A => ⟨trB A, trB2 A⟩, fun R _ r x => diagPart x, ?_⟩
    intro R _ _ _ r A hA
    exact posPart r A hA
