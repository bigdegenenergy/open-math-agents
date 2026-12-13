import OMAStatements.S_mo_311115
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.List.FinRange
import Mathlib.Tactic

open OMA.S_mo_311115

namespace OMA.P_mo_311115

variable {I B : Type*} [DecidableEq I] [Ring B] (p : I → B)

def product (l : List I) := (l.map p).prod
def total (l : List I) := (l.map p).sum
def omitProd (l : List I) (i : I) := product p (l.filter (· ≠ i))
def omissions (l : List I) := (l.map (omitProd p l)).sum

theorem expansion {a b : B} (h : Commute a b) (ha : a * a = 0) (k : ℕ) :
    (a + b) ^ (k + 1) = b ^ (k + 1) + (k + 1) • (a * b ^ k) := by
  have scale (x y : B) (m : ℕ) : (m • x) * y = m • (x * y) := by
    induction m with
    | zero => simp
    | succ m ih => simp only [succ_nsmul, add_mul, ih]
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    have hz : a * b ^ k * a = 0 := by
      rw [mul_assoc, (h.pow_right k).symm.eq, ← mul_assoc, ha, zero_mul]
    rw [pow_succ (a + b), ih, add_mul, mul_add, mul_add, scale, scale, hz, nsmul_zero,
      zero_add, (h.pow_right (k + 1)).symm.eq, mul_assoc a, ← pow_succ, ← pow_succ]
    simp only [Nat.succ_eq_add_one, add_nsmul, one_nsmul]
    abel

theorem annihilate {x : B} (h : ∀ j, Commute x (p j)) {i : I}
    (hx : x * p i = 0) {l : List I} (hi : i ∈ l) : x * product p l = 0 := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    change x * (p j * product p l) = 0
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [← mul_assoc, hx, zero_mul]
    · rw [← mul_assoc, (h j).eq, mul_assoc, ih hi, mul_zero]

theorem extract (hc : ∀ i j, Commute (p i) (p j)) {i : I} {l : List I}
    (hl : l.Nodup) (hi : i ∈ l) : p i * omitProd p l i = product p l := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hi with rfl | hi
    · have hf : l.filter (· ≠ i) = l := List.filter_eq_self.mpr (by
        intro k hk
        simp only [decide_eq_true_eq]
        exact fun e => hj (e ▸ hk))
      simp only [omitProd, List.filter_cons, decide_eq_true_eq, ne_eq, eq_self, not_true_eq_false, if_false, hf,
        product, List.map_cons, List.prod_cons]
    · have hji : j ≠ i := fun e => hj (e ▸ hi)
      simp only [omitProd, List.filter_cons, decide_eq_true_eq, if_pos hji,
        product, List.map_cons, List.prod_cons] at ih ⊢
      rw [← mul_assoc, (hc i j).eq, mul_assoc, ih hl hi]

theorem scale_mul (a b : B) (k : ℕ) : a * (k • b) = k • (a * b) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [succ_nsmul, mul_add, ih]

theorem tops (hc : ∀ i j, Commute (p i) (p j)) (hs : ∀ i, p i * p i = 0)
    (l : List I) : total p l ^ l.length = l.length.factorial • product p l ∧
      total p l ^ (l.length + 1) = 0 := by
  induction l with
  | nil => simp [total, product]
  | cons i l ih =>
    have h : Commute (p i) (total p l) :=
      Commute.list_sum_right _ _ (by
        intro x hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        exact hc i j)
    have ht : total p (i :: l) ^ (l.length + 1) =
        (l.length + 1).factorial • product p (i :: l) := by
      change (p i + total p l) ^ (l.length + 1) = _
      rw [expansion h (hs i), ih.2, ih.1, zero_add, scale_mul, smul_smul, Nat.factorial_succ]
      rfl
    refine ⟨ht, ?_⟩
    change (p i + total p l) ^ ((l.length + 1) + 1) = 0
    rw [expansion h (hs i), pow_succ' (total p l) (l.length + 1), ih.2,
      mul_zero, mul_zero, nsmul_zero, add_zero]

theorem omissions_cons {i : I} {l : List I} (hi : i ∉ l) :
    omissions p (i :: l) = product p l + p i * omissions p l := by
  have hf : l.filter (· ≠ i) = l := List.filter_eq_self.mpr (by
    intro j hj
    simp only [decide_eq_true_eq]
    exact fun e => hi (e ▸ hj))
  unfold omissions
  rw [List.map_cons, List.sum_cons, ← List.sum_map_mul_left]
  congr 1
  · simp only [omitProd, List.filter_cons, decide_eq_true_eq, ne_eq, eq_self, not_true_eq_false, if_false, hf]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
    simp [omitProd, product, hij]

theorem penult (hc : ∀ i j, Commute (p i) (p j)) (hs : ∀ i, p i * p i = 0)
    (i : I) (l : List I) (hl : (i :: l).Nodup) :
    total p (i :: l) ^ l.length = l.length.factorial • omissions p (i :: l) := by
  induction l generalizing i with
  | nil => simp [total, omissions, omitProd, product]
  | cons j l ih =>
    obtain ⟨hi, hj⟩ := List.nodup_cons.mp hl
    have h : Commute (p i) (total p (j :: l)) :=
      Commute.list_sum_right _ _ (by
        intro x hx
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
        exact hc i k)
    change (p i + total p (j :: l)) ^ (l.length + 1) = _
    have ht := (tops p hc hs (j :: l)).1
    simp only [List.length_cons] at ht ⊢
    rw [expansion h (hs i), ih j hj, ht, omissions_cons p hi, nsmul_add, scale_mul,
      smul_smul, Nat.factorial_succ]

variable {n : ℕ}

theorem anti (a b : DarbouxSpace n) :
    ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b =
      -(ExteriorAlgebra.ι ℝ b * ExteriorAlgebra.ι ℝ a) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap a b)

theorem commute_pair (a : DarbouxSpace n) (i : Fin n) :
    Commute (ExteriorAlgebra.ι ℝ a) (pairForm i) := by
  change ExteriorAlgebra.ι ℝ a * (eForm i * fForm i) = (eForm i * fForm i) * _
  unfold eForm fForm
  rw [← mul_assoc, anti a, neg_mul, mul_assoc, anti a, mul_neg, neg_neg, ← mul_assoc]

theorem commute_pairs (i j : Fin n) : Commute (pairForm i) (pairForm j) :=
  (commute_pair _ j).mul_left (commute_pair _ j)

theorem e_zero (i : Fin n) : eForm i * pairForm i = 0 := by
  unfold pairForm eForm
  rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]

theorem f_zero (i : Fin n) : fForm i * pairForm i = 0 := by
  change ExteriorAlgebra.ι ℝ _ * pairForm i = 0
  rw [(commute_pair _ i).eq]
  unfold pairForm fForm
  rw [mul_assoc, ExteriorAlgebra.ι_sq_zero, mul_zero]

theorem pair_zero (i : Fin n) : pairForm i * pairForm i = 0 := by
  change eForm i * fForm i * pairForm i = 0
  rw [mul_assoc, f_zero, mul_zero]

theorem sum_single (l : List I) (hl : l.Nodup) (i : I) (hi : i ∈ l)
    (f : I → B) (hf : ∀ j ∈ l, j ≠ i → f j = 0) : (l.map f).sum = f i := by
  simpa [List.Nodup.count hl, hi] using List.sum_map_eq_nsmul_single (l := l) i f (fun j hn hm => hf j hm hn)

theorem cross (x y : DarbouxSpace n) (i j : Fin n) (hij : i ≠ j)
    (hx : ExteriorAlgebra.ι ℝ x * pairForm i = 0)
    (hy : ExteriorAlgebra.ι ℝ y * pairForm j = 0) :
    ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y * hodgeStarSymp n = 0 := by
  unfold hodgeStarSymp
  rw [← List.sum_map_mul_left]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz
  let l := (List.finRange n).filter (· ≠ k)
  change ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y * product pairForm l = 0
  by_cases hj : j = k
  · have hi : i ∈ l := by simpa [l, ← hj] using hij
    have hc : Commute (ExteriorAlgebra.ι ℝ y) (product pairForm l) :=
      Commute.list_prod_right _ _ (by
        intro z hz
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hz
        exact commute_pair y t)
    rw [mul_assoc, hc.eq, ← mul_assoc, annihilate pairForm (commute_pair x) hx hi, zero_mul]
  · have hj' : j ∈ l := by simpa [l] using hj
    rw [mul_assoc, annihilate pairForm (commute_pair y) hy hj', mul_zero]

end OMA.P_mo_311115

open OMA.P_mo_311115

theorem OMA.solution : type_of% @OMA.S_mo_311115.main := by
  constructor
  · intro n hn
    let l := List.finRange n
    have hl : l.Nodup := List.nodup_finRange n
    have hlen : l.length = n := by simp [l]
    have ht := (tops pairForm commute_pairs pair_zero l).1
    have hp : total pairForm l ^ (n - 1) = (n - 1).factorial • omissions pairForm l := by
      cases h : l with
      | nil => simp [h] at hlen; omega
      | cons i t =>
        rw [h] at hl hlen
        simp only [List.length_cons] at hlen
        have hk : n - 1 = t.length := by omega
        rw [hk]
        exact penult pairForm commute_pairs pair_zero i t hl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hlen, l, total, product, sympForm, volForm, Nat.cast_smul_eq_nsmul] using ht
    · change ((n - 1).factorial : ℝ)⁻¹ • total pairForm l ^ (n - 1) = omissions pairForm l
      rw [hp, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀]
      exact_mod_cast (Nat.factorial_ne_zero (n - 1))
    · intro i
      change pairForm i * (l.map (omitProd pairForm l)).sum = product pairForm l
      rw [← List.sum_map_mul_left, sum_single l hl i (by simp [l])]
      · exact extract pairForm commute_pairs hl (by simp [l])
      · intro j _ hji
        exact annihilate pairForm (commute_pairs i) (pair_zero i)
          (by simpa [l, Ne.symm hji])
    · intro i j
      by_cases h : i = j
      · subst j
        unfold eForm
        rw [ExteriorAlgebra.ι_sq_zero, zero_mul]
      · exact cross _ _ i j h (e_zero i) (e_zero j)
    · intro i j
      by_cases h : i = j
      · subst j
        unfold fForm
        rw [ExteriorAlgebra.ι_sq_zero, zero_mul]
      · exact cross _ _ i j h (f_zero i) (f_zero j)
    · intro i j h
      exact cross _ _ i j h (e_zero i) (f_zero j)
  · intro A _ _ d star s c n ω hd h1 hω hstar
    have hpow (k : ℕ) : d (ω ^ k) = 0 := by
      induction k with
      | zero => simpa using h1
      | succ k ih => simp [pow_succ, hd, hω, ih]
    have hs : d (star ω) = 0 := by simp [hstar, hpow]
    simp [hs, hω]
