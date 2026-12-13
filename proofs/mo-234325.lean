import OMAStatements.S_mo_234325
import Mathlib.Tactic
import Mathlib.Data.Fin.VecNotation

open OMA.S_mo_234325
open scoped BigOperators

namespace OMA.P_mo_234325

variable {k : Type} [Field k] {m : ℕ}

lemma contract (A B : Fin m → Fin m → k)
    (h : ∀ i j, ∑ a, A i a * B a j = if i = j then 1 else 0)
    (f : Fin m → k) (j : Fin m) :
    (∑ a, B a j * ∑ i, f i * A i a) = f j := by
  calc
    _ = ∑ a, ∑ i, f i * (A i a * B a j) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, f i * ∑ a, A i a * B a j := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = f j := by simp [h, mul_ite]

lemma cancel (B R : Fin m → Fin m → k) (h : IsMatInv B R) (f : Fin m → k)
    (hf : ∀ a, ∑ i, R i a * f i = 0) (j : Fin m) : f j = 0 := by
  have h' := contract R B h.2 f j
  simp only [mul_comm (f _) (R _ _), hf, mul_zero, Finset.sum_const_zero] at h'
  exact h'.symm

def eval (F : Fin m → Fin m → Fin m → k) (x y z : Fin m → k) : k :=
  ∑ i, x i * ∑ j, y j * ∑ l, z l * F i j l

lemma rotate (F : Fin m → Fin m → Fin m → k) (x y z : Fin m → k) :
    eval (fun i j l => F j l i) x y z = eval F y z x := by
  simp only [eval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring

lemma reduction (L : LieStruct k m) (B R : Fin m → Fin m → k)
    (hR : IsSkew R) (h : IsMatInv B R) (a b c : Fin m) :
    eval (fun i j l => ∑ s, (L.c i j s * B s l + L.c j l s * B s i + L.c l i s * B s j))
      (fun i => R i a) (fun j => R j b) (fun l => R l c) =
    ∑ p, ∑ q, (R p b * R q c * L.c p q a +
      R a p * R q c * L.c p q b + R a p * R b q * L.c p q c) := by
  let F := fun i j l => ∑ s, L.c i j s * B s l
  have split (x y z : Fin m → k) :
      eval (fun i j l => ∑ s, (L.c i j s * B s l + L.c j l s * B s i + L.c l i s * B s j)) x y z =
        eval F x y z + eval (fun i j l => F j l i) x y z + eval (fun i j l => F l i j) x y z := by
    simp only [eval, F, Finset.sum_add_distrib, mul_add]
  have evaluate (u v w : Fin m) :
      eval F (fun i => R i u) (fun j => R j v) (fun l => R l w) =
        ∑ p, ∑ q, R p u * R q v * L.c p q w := by
    simp only [eval, F]
    simp_rw [contract B R h.1, Finset.mul_sum, mul_assoc]
  have rotateTwice (x y z : Fin m → k) :
      eval (fun i j l => F l i j) x y z = eval F z x y :=
    (rotate (fun i j l => F j l i) x y z).trans (rotate F y z x)
  rw [split, rotateTwice, rotate F, evaluate, evaluate, evaluate]
  have middle : (∑ p, ∑ q, R p c * R q a * L.c p q b) =
      ∑ p, ∑ q, R a p * R q c * L.c p q b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [hR p a, L.skew q p b]
      ring
  have last : (∑ p, ∑ q, R p a * R q b * L.c p q c) =
      ∑ p, ∑ q, R a p * R b q * L.c p q c :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [hR p a, hR q b]
      ring
  rw [middle, last]
  simp only [Finset.sum_add_distrib]
  ac_rfl

lemma correspondence (L : LieStruct k m) (B R : Fin m → Fin m → k)
    (hB : IsSkew B) (hR : IsSkew R) (h : IsMatInv B R) :
    Is2Cocycle L B ↔ IsCYBE L R := by
  constructor
  · intro hc
    refine ⟨hR, fun a b c => ?_⟩
    rw [← reduction L B R hR h]
    simp only [eval, hc.2, mul_zero, Finset.sum_const_zero]
  · intro hc
    refine ⟨hB, fun i j l => ?_⟩
    apply cancel B R h _ (fun c => ?_) l
    apply cancel B R h _ (fun b => ?_) j
    apply cancel B R h _ (fun a => ?_) i
    exact (reduction L B R hR h a b c).trans (hc.2 a b c)

lemma coboundary (L : LieStruct k m) (ell : Fin m → k) :
    Is2Cocycle L (coboundaryForm L ell) := by
  refine ⟨fun i j => ?_, fun i j l => ?_⟩
  · simp only [coboundaryForm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [L.skew i j s, neg_mul]
  · simp only [coboundaryForm, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    calc
      _ = ∑ t, (∑ s, (L.c i j s * L.c s l t + L.c j l s * L.c s i t +
          L.c l i s * L.c s j t)) * ell t := by
        simp only [Finset.sum_mul, add_mul, mul_assoc]
      _ = 0 := by simp [L.jacobi]

def upper (i j s : Fin 4) : ℚ :=
  if i = 0 ∧ j = s then (if j = 1 then 2 else if j = 0 then 0 else 1)
  else if i = 2 ∧ j = 3 ∧ s = 1 then 1 else 0

def L4 : LieStruct ℚ 4 where
  c i j s := upper i j s - upper j i s
  skew := by decide +kernel
  jacobi := by decide +kernel

def L2 : LieStruct ℚ 2 where
  c i j s := L4.c (Fin.castLE (by decide) i) (Fin.castLE (by decide) j) (Fin.castLE (by decide) s)
  skew := by decide +kernel
  jacobi := by decide +kernel

def unitEntry (a b : Fin 3) (h : a ≠ b) : SL3 where
  entry u v := if u = a ∧ v = b then 1 else 0
  trace_zero := by rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; interval_cases a <;> interval_cases b <;> simp_all

def e2 : Fin 2 → SL3 :=
  ![⟨fun u v => if u = v then ![(1 : ℚ), -1, 0] u else 0, by decide +kernel⟩, unitEntry 0 1 (by decide)]

def e4 : Fin 4 → SL3 :=
  ![⟨fun u v => if u = v then ![(1 : ℚ), 0, -1] u else 0, by decide +kernel⟩,
    unitEntry 0 2 (by decide), unitEntry 0 1 (by decide), unitEntry 1 2 (by decide)]

def ell (i : Fin m) : ℚ := if i.val = 1 then 1 else 0

def r (i j : Fin m) : ℚ :=
  let entry (p q : Fin m) : ℚ :=
    if p.val = 0 ∧ q.val = 1 then 1 / 2 else if p.val = 2 ∧ q.val = 3 then 1 else 0
  entry j i - entry i j

end OMA.P_mo_234325

open OMA.P_mo_234325

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_234325.main := by
  refine ⟨fun L B R => correspondence L B R, fun L ell => ⟨coboundary L ell, fun R hr h =>
    (correspondence L _ R (coboundary L ell).1 hr h).mp (coboundary L ell)⟩, ?_, ?_⟩
  · have hs : IsSkew (r (m := 2)) := by unfold IsSkew; decide +kernel
    have hi : IsMatInv (coboundaryForm L2 ell) r := by unfold IsMatInv; decide +kernel
    refine ⟨L2, e2, ell, r, ⟨?_, by decide +kernel⟩, hs, hi,
      (correspondence L2 _ _ (coboundary L2 ell).1 hs hi).mp (coboundary L2 ell)⟩
    intro f h i
    have h0 := h 0 0
    have h1 := h 0 1
    norm_num [e2, unitEntry, Fin.sum_univ_succ] at h0 h1
    fin_cases i <;> assumption
  · have hs : IsSkew (r (m := 4)) := by unfold IsSkew; decide +kernel
    have hi : IsMatInv (coboundaryForm L4 ell) r := by unfold IsMatInv; decide +kernel
    refine ⟨L4, e4, ell, r, ⟨?_, by decide +kernel⟩, hs, hi,
      (correspondence L4 _ _ (coboundary L4 ell).1 hs hi).mp (coboundary L4 ell)⟩
    intro f h i
    have h0 := h 0 0
    have h1 := h 0 2
    have h2 := h 0 1
    have h3 := h 1 2
    norm_num [e4, unitEntry, Fin.sum_univ_succ, (show (0 : Fin 3) ≠ 2 by decide),
      (show (2 : Fin 3) ≠ 1 by decide), (show (1 : Fin 3) ≠ 2 by decide)] at h0 h1 h2 h3
    fin_cases i <;> assumption
