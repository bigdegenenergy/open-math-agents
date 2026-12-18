import OMAReductions.R_mo_491655_R1_H1_R1
import Mathlib

/-!
# The Laurent period is the ordinary partial sum

Write `a = xu * yu` and `b = xv * yv`. Then `A = a + b - 1` and `B * E = a * b`.
* Hockey stick: `∑_{k<p} C(p,k+1) s_k = ∑_{n<p} ∑_{k≤n} C(n,k) s_k`.
* Binomial transform: `∑_{k≤n} C(n,k) seq k = ∑_j C(n,2j) C(2j,j) (ab)^j (a+b)^(n-2j)`.
* Multinomial regrouping and Vandermonde turn this into `∑_m C(n,m)^2 a^m b^(n-m)`.
* The double constant term of `a^m b^(n-m)` is `c^2`, where `c` is the constant term of
  `(1+s)^n (1+2/s)^m (2/s)^(n-m)`, and `C(n,m) c = ∑_i C(n,i)^2 C(i,n-m) 2^i`.
* Vandermonde once more gives `∑_m C(i,n-m) C(j,n-m) = C(i+j,i)`, which is `a n`.
-/

namespace OMA.MO491655H3

open Finset

theorem multi (n j r : ℕ) :
    n.choose (j + r) * (j + r).choose j * (n - (j + r)).choose j =
      n.choose (2 * j) * (2 * j).choose j * (n - 2 * j).choose r := by
  have h1 : n.choose (j + r) * (j + r).choose j = n.choose j * (n - j).choose r := by
    rw [Nat.choose_mul (Nat.le_add_right j r), Nat.add_sub_cancel_left]
  have h2 : n.choose (2 * j) * (2 * j).choose j = n.choose j * (n - j).choose j := by
    rw [Nat.choose_mul (show j ≤ 2 * j by omega), show 2 * j - j = j by omega]
  have h3 : (n - j).choose r * (n - j - r).choose j =
      (n - j).choose j * (n - j - j).choose r := by
    have a := Nat.choose_mul (n := n - j) (k := r + j) (s := r) (Nat.le_add_right r j)
    have b := Nat.choose_mul (n := n - j) (k := r + j) (s := j) (Nat.le_add_left j r)
    rw [Nat.add_sub_cancel_left] at a
    rw [Nat.add_sub_cancel] at b
    rw [← a, ← b, Nat.choose_symm_add]
  rw [h1, h2, show n - (j + r) = n - j - r by omega, show n - 2 * j = n - j - j by omega]
  calc n.choose j * (n - j).choose r * (n - j - r).choose j
      = n.choose j * ((n - j).choose r * (n - j - r).choose j) := by ring
    _ = n.choose j * ((n - j).choose j * (n - j - j).choose r) := by rw [h3]
    _ = _ := by ring

theorem shift_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (i d : ℕ)
    (hf : ∀ k < i, f k = 0) :
    ∑ k ∈ range (i + d + 1), f k = ∑ r ∈ range (d + 1), f (i + r) := by
  rw [show i + d + 1 = i + (d + 1) by omega, sum_range_add,
    sum_eq_zero (fun k hk => hf k (mem_range.mp hk)), zero_add]

theorem inner {K : Type*} [CommRing K] (n i : ℕ) (z : K) :
    ∑ k ∈ range (n + 1), ((n.choose k * k.choose i : ℕ) : K) * z ^ (k - i) =
      (n.choose i : K) * (z + 1) ^ (n - i) := by
  rcases lt_or_ge n i with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]
    refine sum_eq_zero fun k hk => ?_
    rw [Nat.choose_eq_zero_of_lt (show k < i by simp only [mem_range] at hk; omega)]
    simp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [shift_sum (fun k => (((i + d).choose k * k.choose i : ℕ) : K) * z ^ (k - i)) i d
      (fun k hk => by simp [Nat.choose_eq_zero_of_lt hk])]
    rw [show i + d - i = d by omega, add_pow, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [Nat.choose_mul (Nat.le_add_right i r)]
    simp only [Nat.add_sub_cancel_left]
    push_cast
    ring

theorem D1 {K : Type*} [CommRing K] (s : ℕ → K) (p : ℕ) :
    ∑ k ∈ range p, ((p.choose (k + 1) : ℕ) : K) * s k =
      ∑ n ∈ range p, ∑ k ∈ range (n + 1), (n.choose k : K) * s k := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h1 : ∑ k ∈ range (p + 1), (((p + 1).choose (k + 1) : ℕ) : K) * s k =
        ∑ k ∈ range (p + 1), (p.choose k : K) * s k +
          ∑ k ∈ range (p + 1), ((p.choose (k + 1) : ℕ) : K) * s k := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ]
      push_cast
      ring
    rw [h1, sum_range_succ (fun k => ((p.choose (k + 1) : ℕ) : K) * s k)]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    rw [ih, sum_range_succ (fun n => ∑ k ∈ range (n + 1), (n.choose k : K) * s k)]
    ring

theorem step2 {K : Type*} [CommRing K] (A Q : K) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : K) * ∑ j ∈ range (k / 2 + 1),
      (k.choose (2 * j) : K) * (Nat.centralBinom j : K) * Q ^ j * A ^ (k - 2 * j) =
      ∑ j ∈ range (n + 1),
        (n.choose (2 * j) : K) * (Nat.centralBinom j : K) * Q ^ j * (A + 1) ^ (n - 2 * j) := by
  have e : ∀ k ∈ range (n + 1), (n.choose k : K) * ∑ j ∈ range (k / 2 + 1),
      (k.choose (2 * j) : K) * (Nat.centralBinom j : K) * Q ^ j * A ^ (k - 2 * j) =
      ∑ j ∈ range (n + 1), (n.choose k : K) *
        ((k.choose (2 * j) : K) * (Nat.centralBinom j : K) * Q ^ j * A ^ (k - 2 * j)) := by
    intro k hk
    rw [mul_sum]
    apply sum_subset
    · intro j hj
      simp only [mem_range] at hj hk ⊢
      omega
    · intro j _ hj
      simp only [mem_range] at hj
      rw [Nat.choose_eq_zero_of_lt (show k < 2 * j by omega)]
      simp
  rw [sum_congr rfl e, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  calc ∑ k ∈ range (n + 1), (n.choose k : K) *
        ((k.choose (2 * j) : K) * (Nat.centralBinom j : K) * Q ^ j * A ^ (k - 2 * j))
      = ((Nat.centralBinom j : K) * Q ^ j) *
          ∑ k ∈ range (n + 1), ((n.choose k * k.choose (2 * j) : ℕ) : K) * A ^ (k - 2 * j) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        push_cast
        ring
    _ = _ := by
        rw [inner]
        ring

theorem vandR (n m : ℕ) (hm : m ≤ n) :
    n.choose m = ∑ j ∈ range (n + 1), m.choose j * (n - m).choose j := by
  have h := Nat.add_choose_eq m (n - m) (n - m)
  rw [Nat.add_sub_of_le hm, Nat.choose_symm hm,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [h]
  calc ∑ k ∈ range (n - m).succ, m.choose (k, n - m - k).1 * (n - m).choose (k, n - m - k).2
      = ∑ k ∈ range (n - m + 1), m.choose k * (n - m).choose k := by
        refine sum_congr rfl fun k hk => ?_
        simp only [mem_range] at hk
        dsimp only
        rw [Nat.choose_symm (show k ≤ n - m by omega)]
    _ = _ := by
        apply sum_subset
        · intro x hx
          simp only [mem_range] at hx ⊢
          omega
        · intro x _ hx
          simp only [mem_range] at hx
          rw [Nat.choose_eq_zero_of_lt (show n - m < x by omega)]
          simp

theorem identI {K : Type*} [CommRing K] (a b : K) (n : ℕ) :
    ∑ j ∈ range (n + 1),
      (n.choose (2 * j) : K) * (Nat.centralBinom j : K) * (a * b) ^ j * (a + b) ^ (n - 2 * j) =
      ∑ m ∈ range (n + 1), ((n.choose m ^ 2 : ℕ) : K) * (a ^ m * b ^ (n - m)) := by
  have rhs : ∑ m ∈ range (n + 1), ((n.choose m ^ 2 : ℕ) : K) * (a ^ m * b ^ (n - m)) =
      ∑ j ∈ range (n + 1), ∑ m ∈ range (n + 1),
        ((n.choose m * m.choose j * (n - m).choose j : ℕ) : K) * (a ^ m * b ^ (n - m)) := by
    rw [sum_comm]
    refine sum_congr rfl fun m hm => ?_
    have e : n.choose m ^ 2 = ∑ j ∈ range (n + 1), n.choose m * m.choose j * (n - m).choose j := by
      rw [sq]
      nth_rewrite 2 [vandR n m (by simp only [mem_range] at hm; omega)]
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [← sum_mul, e, Nat.cast_sum]
  rw [rhs]
  refine sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := by simp only [mem_range] at hj; omega
  calc (n.choose (2 * j) : K) * (Nat.centralBinom j : K) * (a * b) ^ j * (a + b) ^ (n - 2 * j)
      = ∑ r ∈ range (n - 2 * j + 1),
          ((n.choose (2 * j) * (2 * j).choose j * (n - 2 * j).choose r : ℕ) : K) *
            ((a * b) ^ j * (a ^ r * b ^ (n - 2 * j - r))) := by
        rw [add_pow, mul_sum, Nat.centralBinom_eq_two_mul_choose]
        refine sum_congr rfl fun r _ => ?_
        push_cast
        ring
    _ = ∑ r ∈ range (n - j + 1),
          ((n.choose (2 * j) * (2 * j).choose j * (n - 2 * j).choose r : ℕ) : K) *
            ((a * b) ^ j * (a ^ r * b ^ (n - 2 * j - r))) := by
        apply sum_subset
        · intro r hr
          simp only [mem_range] at hr ⊢
          omega
        · intro r _ hr
          simp only [mem_range] at hr
          rw [Nat.choose_eq_zero_of_lt (show n - 2 * j < r by omega)]
          simp
    _ = ∑ r ∈ range (n - j + 1),
          ((n.choose (j + r) * (j + r).choose j * (n - (j + r)).choose j : ℕ) : K) *
            (a ^ (j + r) * b ^ (n - (j + r))) := by
        refine sum_congr rfl fun r _ => ?_
        rw [multi]
        by_cases h : 2 * j + r ≤ n
        · congr 1
          rw [show n - (j + r) = j + (n - 2 * j - r) by omega]
          ring
        · have hz : n.choose (2 * j) * (2 * j).choose j * (n - 2 * j).choose r = 0 := by
            by_cases h2 : 2 * j ≤ n
            · rw [Nat.choose_eq_zero_of_lt (show n - 2 * j < r by omega)]
              simp
            · rw [Nat.choose_eq_zero_of_lt (show n < 2 * j by omega)]
              simp
          rw [hz]
          simp
    _ = ∑ m ∈ range (n + 1),
          ((n.choose m * m.choose j * (n - m).choose j : ℕ) : K) * (a ^ m * b ^ (n - m)) := by
        rw [show n + 1 = j + (n - j) + 1 by omega]
        exact (shift_sum (fun m => ((n.choose m * m.choose j * (n - m).choose j : ℕ) : K) *
          (a ^ m * b ^ (n - m))) j (n - j)
          (fun k hk => by simp [Nat.choose_eq_zero_of_lt hk])).symm

/-! ## Constant terms -/

/-- The constant term of `(1+s)^(α+β) (1+2/s)^α (2/s)^β`. -/
def cc (α β : ℕ) : ℕ :=
  ∑ xy ∈ antidiagonal (α + β), (α + β).choose xy.1 * (2 ^ (α - xy.2) * α.choose xy.2 * 2 ^ β)

theorem tl {K : Type*} [Semiring K] (f : Polynomial K) (N : ℕ) :
    (Polynomial.toLaurent f).coeff (N : ℤ) = f.coeff N := by
  rw [LaurentPolynomial.coeff_toLaurent, ← Polynomial.toFinsupp_apply]
  exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ N

theorem G {K : Type*} [CommRing K] (α β : ℕ) :
    (((1 + LaurentPolynomial.T 1) * (1 + 2 * LaurentPolynomial.T (-1)) :
        LaurentPolynomial K) ^ α *
      ((1 + LaurentPolynomial.T 1) * 2 * LaurentPolynomial.T (-1) : LaurentPolynomial K) ^ β).coeff 0 =
      (cc α β : K) := by
  have hT : (LaurentPolynomial.T (-1) : LaurentPolynomial K) * LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add]
    simp [LaurentPolynomial.T_zero]
  have h2 : (LaurentPolynomial.C (2 : K)) = 2 := map_ofNat _ 2
  have hu : ((1 + LaurentPolynomial.T 1) * (1 + 2 * LaurentPolynomial.T (-1)) : LaurentPolynomial K) =
      LaurentPolynomial.T (-1) *
        Polynomial.toLaurent ((1 + Polynomial.X) * (Polynomial.X + Polynomial.C (2 : K))) := by
    simp only [map_mul, map_add, map_one, Polynomial.toLaurent_X, Polynomial.toLaurent_C, h2]
    linear_combination (-(1 + LaurentPolynomial.T 1 : LaurentPolynomial K)) * hT
  have hv : ((1 + LaurentPolynomial.T 1) * 2 * LaurentPolynomial.T (-1) : LaurentPolynomial K) =
      LaurentPolynomial.T (-1) *
        Polynomial.toLaurent ((1 + Polynomial.X) * Polynomial.C (2 : K)) := by
    simp only [map_mul, map_add, map_one, Polynomial.toLaurent_X, Polynomial.toLaurent_C, h2]
    ring
  have hp : ((1 + Polynomial.X) * (Polynomial.X + Polynomial.C (2 : K))) ^ α *
      ((1 + Polynomial.X) * Polynomial.C (2 : K)) ^ β =
      (1 + Polynomial.X) ^ (α + β) *
        ((Polynomial.X + Polynomial.C (2 : K)) ^ α * Polynomial.C (2 ^ β)) := by
    rw [Polynomial.C_pow, mul_pow, mul_pow, pow_add]
    ring
  rw [hu, hv, mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, ← map_pow, ← map_pow, ← map_mul,
    LaurentPolynomial.T_pow, hp,
    show (LaurentPolynomial.T (((α + β : ℕ) : ℤ) * -1) : LaurentPolynomial K) =
      AddMonoidAlgebra.single (((α + β : ℕ) : ℤ) * -1) 1 from rfl,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul,
    show -(((α + β : ℕ) : ℤ) * -1) + 0 = ((α + β : ℕ) : ℤ) by ring, tl, Polynomial.coeff_mul]
  unfold cc
  push_cast
  refine sum_congr rfl fun xy _ => ?_
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_X_add_C_pow, Polynomial.coeff_one_add_X_pow]

theorem coeff_natCast_mul {K : Type*} [CommRing K] (n : ℕ) (g : LaurentPolynomial K) (m : ℤ) :
    ((n : LaurentPolynomial K) * g).coeff m = (n : K) * g.coeff m := by
  rw [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add]

theorem coeff_mul_C' {K : Type*} [CommRing K] (f : LaurentPolynomial K) (r : K) (m : ℤ) :
    (f * LaurentPolynomial.C r).coeff m = f.coeff m * r := by
  rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_mul_single_apply, neg_zero,
    add_zero]

theorem Phi_sum {ι : Type*} (s : Finset ι) (g : ι → LaurentPolynomial (LaurentPolynomial ℤ)) :
    ((∑ i ∈ s, g i).coeff 0).coeff 0 = ∑ i ∈ s, ((g i).coeff 0).coeff 0 := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]

theorem Phi_nat (n : ℕ) (g : LaurentPolynomial (LaurentPolynomial ℤ)) :
    (((n : LaurentPolynomial (LaurentPolynomial ℤ)) * g).coeff 0).coeff 0 =
      (n : ℤ) * (g.coeff 0).coeff 0 := by
  rw [coeff_natCast_mul, coeff_natCast_mul]

theorem Phi_mono (α β : ℕ) :
    (((((1 + LaurentPolynomial.T 1) * (1 + 2 * LaurentPolynomial.T (-1)) :
          LaurentPolynomial (LaurentPolynomial ℤ)) *
        LaurentPolynomial.C ((1 + LaurentPolynomial.T 1) * (1 + 2 * LaurentPolynomial.T (-1)) :
          LaurentPolynomial ℤ)) ^ α *
      (((1 + LaurentPolynomial.T 1) * 2 * LaurentPolynomial.T (-1) :
          LaurentPolynomial (LaurentPolynomial ℤ)) *
        LaurentPolynomial.C ((1 + LaurentPolynomial.T 1) * 2 * LaurentPolynomial.T (-1) :
          LaurentPolynomial ℤ)) ^ β).coeff 0).coeff 0 = ((cc α β : ℕ) : ℤ) ^ 2 := by
  have key : ∀ (x y : LaurentPolynomial (LaurentPolynomial ℤ)) (u v : LaurentPolynomial ℤ),
      (x * LaurentPolynomial.C u) ^ α * (y * LaurentPolynomial.C v) ^ β =
        (x ^ α * y ^ β) * LaurentPolynomial.C (u ^ α * v ^ β) := by
    intro x y u v
    rw [map_mul, map_pow, map_pow]
    ring
  rw [key, coeff_mul_C', G, coeff_natCast_mul, G, sq]

/-! ## The final binomial identity -/

theorem T1 (n m x : ℕ) (hm : m ≤ n) (hx : x ≤ n) :
    n.choose m * (n.choose x * (2 ^ (m - (n - x)) * m.choose (n - x) * 2 ^ (n - m))) =
      n.choose x ^ 2 * x.choose (n - m) * 2 ^ x := by
  rcases le_or_gt (n - x) m with h | h
  · have c1 : n.choose m * m.choose (n - x) = n.choose x * x.choose (n - m) := by
      rw [Nat.choose_mul h, Nat.choose_symm hx, show n - (n - x) = x by omega]
      congr 1
      rw [← Nat.choose_symm (show m - (n - x) ≤ x by omega)]
      congr 1
      omega
    have c2 : 2 ^ (m - (n - x)) * 2 ^ (n - m) = 2 ^ x := by
      rw [← pow_add]
      congr 1
      omega
    calc _ = n.choose x * (n.choose m * m.choose (n - x)) *
          (2 ^ (m - (n - x)) * 2 ^ (n - m)) := by ring
      _ = _ := by rw [c1, c2]; ring
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show x < n - m by omega)]
    ring

theorem E1 (n m : ℕ) (hm : m ≤ n) :
    n.choose m * cc m (n - m) =
      ∑ x ∈ range (n + 1), n.choose x ^ 2 * x.choose (n - m) * 2 ^ x := by
  unfold cc
  rw [Nat.add_sub_of_le hm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  simp only [mem_range] at hx
  exact T1 n m x hm (by omega)

theorem vand (n i j : ℕ) (hj : j ≤ n) :
    ∑ m ∈ range (n + 1), i.choose (n - m) * j.choose (n - m) = (i + j).choose i := by
  have hr := Finset.sum_range_reflect (fun m => i.choose m * j.choose m) (n + 1)
  simp only [Nat.add_sub_cancel] at hr
  rw [hr, Nat.choose_symm_add, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  calc ∑ k ∈ range j.succ, i.choose (k, j - k).1 * j.choose (k, j - k).2
      = ∑ k ∈ range (j + 1), i.choose k * j.choose k := by
        refine sum_congr rfl fun k hk => ?_
        simp only [mem_range] at hk
        dsimp only
        rw [Nat.choose_symm (show k ≤ j by omega)]
    _ = _ := by
        apply sum_subset
        · intro x hx
          simp only [mem_range] at hx ⊢
          omega
        · intro x _ hx
          simp only [mem_range] at hx
          rw [Nat.choose_eq_zero_of_lt (show j < x by omega)]
          simp

theorem natId (n : ℕ) :
    ∑ m ∈ range (n + 1), n.choose m ^ 2 * cc m (n - m) ^ 2 =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i * 2 ^ (i + j) := by
  have step : ∀ m ∈ range (n + 1), n.choose m ^ 2 * cc m (n - m) ^ 2 =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        (n.choose i ^ 2 * 2 ^ i) * (n.choose j ^ 2 * 2 ^ j) *
          (i.choose (n - m) * j.choose (n - m)) := by
    intro m hm
    simp only [mem_range] at hm
    rw [← mul_pow, E1 n m (by omega), sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl step, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hj
  rw [← mul_sum, vand n i j (by omega)]
  ring

end OMA.MO491655H3

open OMA.MO491655H3 in
theorem OMA.solution : OMA.R_mo_491655_R1_H1_R1.H3 := by
  intro p xu xv yu yv A B E seq S
  have hQ : B * E = (xu * yu) * (xv * yv) := by
    show xv * yu * (xu * yv) = _
    ring
  have hA1 : A + 1 = xu * yu + xv * yv := by
    show xu * yu + xv * yv - 1 + 1 = _
    ring
  have alg : ∑ k ∈ Finset.range p,
      ((p.choose (k + 1) : ℕ) : LaurentPolynomial (LaurentPolynomial ℤ)) * seq k =
      ∑ n ∈ Finset.range p, ∑ m ∈ Finset.range (n + 1),
        ((n.choose m ^ 2 : ℕ) : LaurentPolynomial (LaurentPolynomial ℤ)) *
          ((xu * yu) ^ m * (xv * yv) ^ (n - m)) := by
    rw [D1]
    refine Finset.sum_congr rfl fun n _ => ?_
    show ∑ k ∈ Finset.range (n + 1), (n.choose k : LaurentPolynomial (LaurentPolynomial ℤ)) *
        ∑ j ∈ Finset.range (k / 2 + 1), (k.choose (2 * j) : LaurentPolynomial (LaurentPolynomial ℤ)) *
          (Nat.centralBinom j : LaurentPolynomial (LaurentPolynomial ℤ)) * (B * E) ^ j *
            A ^ (k - 2 * j) = _
    rw [step2, hA1, hQ, identI]
  show ∑ k ∈ Finset.range p, ((p.choose (k + 1) : ℕ) : ℤ) * (((seq k).coeff 0).coeff 0) = _
  have lhs : ∑ k ∈ Finset.range p, ((p.choose (k + 1) : ℕ) : ℤ) * (((seq k).coeff 0).coeff 0) =
      (((∑ k ∈ Finset.range p,
        ((p.choose (k + 1) : ℕ) : LaurentPolynomial (LaurentPolynomial ℤ)) * seq k).coeff 0).coeff 0) := by
    rw [Phi_sum]
    exact Finset.sum_congr rfl fun k _ => (Phi_nat _ _).symm
  rw [lhs, alg, Phi_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Phi_sum]
  have hm : ∀ m ∈ Finset.range (n + 1),
      ((((n.choose m ^ 2 : ℕ) : LaurentPolynomial (LaurentPolynomial ℤ)) *
        ((xu * yu) ^ m * (xv * yv) ^ (n - m))).coeff 0).coeff 0 =
        ((n.choose m ^ 2 * cc m (n - m) ^ 2 : ℕ) : ℤ) := by
    intro m _
    rw [Phi_nat]
    have := Phi_mono m (n - m)
    rw [this]
    push_cast
    ring
  rw [Finset.sum_congr rfl hm, ← Nat.cast_sum, natId]
  unfold OMA.S_mo_491655.a
  push_cast
  rfl
