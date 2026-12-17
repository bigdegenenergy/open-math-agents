import OMAReductions.R_mo_491762_R2_H4_R1

/-!
# Step mo-491762.R2.H4.R1.H3

Finite reverse band `131 ≤ e ≤ 239`, `e < 2T`, `e(4T-e) < 480T` (so `66 ≤ T ≤ 390`).

Method. By `Polynomial.reflect_mul`, coefficient `4T-e` of `a(T-1) a(T+1) - a(T)^2` equals
`∑_{u+v=e} R(T-1,u) R(T+1,v) - ∑_{u+v=e} R(T,u) R(T,v)`, where `R n u` is the coefficient
of `x^(2n-u)` in `a n`. The kernel computes the first 240 reversed coefficients of each row
from the forward moment recursion, packs each row in base `2^4096`, multiplies the packed
rows, and compares the base-`2^4096` digits. Every row entry is checked `< 2^2000`, so no
digit of a product overflows.

The moment recursion (`RecurrenceMoments`, `MomentCost.next`, `MomentCost.rows`,
`MomentCost.rows_spec`, `MomentCost.mc00`) is copied from the merged proof
`proofs/mo-491762.R2.H3.lean` (credit @ywb10150011). `coeff_a` is the formula from the
merged reduction `reductions/mo-491762.R2.lean`.
-/

namespace MoRevH3

namespace RecurrenceMoments

open Finset

def weight (t k i : ℕ) : ℤ :=
  (t.choose i : ℤ)^2 * (t.choose (k-i) : ℤ)^2 * (k.choose i : ℤ)

def moment (t k a b : ℕ) : ℤ :=
  ∑ i ∈ range (k+1), weight t k i * (i : ℤ)^a * ((k-i : ℕ) : ℤ)^b

theorem moment_symm (t k a b : ℕ) : moment t k a b = moment t k b a := by
  unfold moment
  rw [← sum_range_reflect (fun i => weight t k i * (i : ℤ)^b * ((k-i : ℕ) : ℤ)^a) (k+1)]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [Nat.add_sub_cancel, weight, Nat.sub_sub_self h, Nat.choose_symm h]
  ring

theorem moment_raise (t k a b : ℕ) :
    (k:ℤ) * moment t k a b = moment t k (a+1) b + moment t k a (b+1) := by
  unfold moment
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [Nat.cast_sub h]
  ring

private theorem choose_lower (t j : ℕ) :
    (t.choose (j+1) : ℤ) * ((j : ℤ)+1) = (t.choose j : ℤ) * ((t:ℤ) - (j:ℤ)) := by
  by_cases h : j ≤ t
  · have h' := congrArg (fun n : ℕ => (n : ℤ)) (Nat.choose_succ_right_eq t j)
    simpa [Nat.cast_sub h] using h'
  · have h1 : t < j := by omega
    have h2 : t < j+1 := by omega
    simp [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2]

private theorem weight_lower (t k i : ℕ) (hi : i ≤ k) :
    weight t (k+1) i * (((k+1-i : ℕ):ℤ))^3 =
    ((k:ℤ)+1) * weight t k i * ((t:ℤ) - ((k-i : ℕ):ℤ))^2 := by
  let j := k-i
  have hs : k+1-i = j+1 := by dsimp [j]; omega
  have hk' := congrArg (fun n : ℕ => (n : ℤ)) (Nat.choose_mul_succ_eq k i)
  have hk : (k.choose i : ℤ) * ((k:ℤ)+1) = ((k+1).choose i : ℤ) * ((j:ℤ)+1) := by
    simpa [hs] using hk'
  change (t.choose i : ℤ)^2 * (t.choose (k+1-i):ℤ)^2 * ((k+1).choose i:ℤ) * _ =
    ((k:ℤ)+1) * ((t.choose i:ℤ)^2 * (t.choose j:ℤ)^2 * (k.choose i:ℤ)) * ((t:ℤ)-(j:ℤ))^2
  rw [hs, Nat.cast_add, Nat.cast_one]
  calc
    _ = (t.choose i:ℤ)^2 * ((t.choose (j+1):ℤ) * ((j:ℤ)+1))^2 *
      (((k+1).choose i:ℤ) * ((j:ℤ)+1)) := by ring
    _ = _ := by rw [choose_lower, ← hk]; ring

theorem moment_lower (t k a : ℕ) :
    moment t (k+1) a 3 = ((k:ℤ)+1) *
      (moment t k a 2 - 2*(t:ℤ)*moment t k a 1 + (t:ℤ)^2*moment t k a 0) := by
  unfold moment
  rw [sum_range_succ]
  simp only [Nat.sub_self, Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h := weight_lower t k i (Nat.lt_succ_iff.mp (mem_range.mp hi))
  calc
    _ = (weight t (k+1) i * (((k+1-i : ℕ):ℤ))^3) * (i:ℤ)^a := by ring
    _ = _ := by rw [h]; ring

theorem moment_zero (t a b : ℕ) : moment t 0 a b = (0 : ℤ)^a * (0 : ℤ)^b := by
  simp [moment, weight]

def lowered (t k a : ℕ) : ℤ :=
  moment t k a 2 - 2*(t:ℤ)*moment t k a 1 + (t:ℤ)^2*moment t k a 0

theorem moment_rules (t k : ℕ) :
    let M := moment t (k+1)
    let K : ℤ := k+1
    M 2 2 = 2*lowered t k 2 ∧
    K*M 1 2 = M 2 2 + K*lowered t k 1 ∧
    K*M 1 1 = 2*M 1 2 ∧
    K*M 0 2 = M 1 2 + K*lowered t k 0 ∧
    K*M 0 1 = M 1 1 + M 0 2 ∧
    K*M 0 0 = 2*M 0 1 := by
  dsimp only
  have r (a b : ℕ) := moment_raise t (k+1) a b
  simp only [Nat.cast_add, Nat.cast_one] at r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := r 2 2
    change _ = moment t (k+1) 3 2 + moment t (k+1) 2 3 at h
    rw [moment_symm t _ 3 2, moment_lower] at h
    apply mul_left_cancel₀ (a := (k:ℤ)+1) (by omega)
    rw [h]; unfold lowered; ring
  · exact (r 1 2).trans (by rw [show 2+1 = 3 by rfl, moment_lower]; rfl)
  · have h := r 1 1
    change _ = moment t (k+1) 2 1 + moment t (k+1) 1 2 at h
    rw [moment_symm t _ 2 1] at h
    simpa [two_mul] using h
  · exact (r 0 2).trans (by rw [show 2+1 = 3 by rfl, moment_lower]; rfl)
  · exact r 0 1
  · have h := r 0 0
    change _ = moment t (k+1) 1 0 + moment t (k+1) 0 1 at h
    rw [moment_symm t _ 1 0] at h
    simpa [two_mul] using h

end RecurrenceMoments

namespace MomentCost

structure Moments where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat

def next (t k : Nat) (p : Moments) : Moments :=
  let l0 := t*t*p.a + p.c - 2*t*p.b
  let l1 := t*t*p.b + p.e - 2*t*p.d
  let l2 := t*t*p.c + p.f - 2*t*p.e
  let f := 2*l2
  let e := f/k+l1
  let d := 2*e/k
  let c := e/k+l0
  let b := (c+d)/k
  ⟨2*b/k,b,c,d,e,f⟩

def rows (t m : Nat) : List Nat := Id.run do
  let mut p : Moments := ⟨1,0,0,0,0,0⟩
  let mut accum := [1]
  for j in [1:m+1] do
    p := next t j p
    accum := p.a :: accum
  return accum.reverse

open RecurrenceMoments

theorem moment_nonneg (t k a b : ℕ) : 0 ≤ moment t k a b := by
  unfold moment
  apply Finset.sum_nonneg
  intro i _
  dsimp [weight]
  positivity

theorem lower_nonneg (t k a : ℕ) : 0 ≤ lowered t k a := by
  by_contra! h
  have h' := mul_neg_of_pos_of_neg (show (0:ℤ) < (k:ℤ)+1 by omega) h
  unfold lowered at h'
  rw [← moment_lower] at h'
  have := moment_nonneg t (k+1) a 3
  omega

def mc (t k a b : ℕ) := (moment t k a b).toNat

theorem mc_cast (t k a b : ℕ) : (mc t k a b : ℤ) = moment t k a b :=
  Int.toNat_of_nonneg (moment_nonneg ..)

theorem mc_swap (t k a b : ℕ) : mc t k a b = mc t k b a :=
  congrArg Int.toNat (moment_symm ..)

def lc (t k a : ℕ) := t*t*mc t k a 0 + mc t k a 2 - 2*t*mc t k a 1

theorem lc_cast (t k a : ℕ) : (lc t k a : ℤ) = lowered t k a := by
  have h := lower_nonneg t k a
  unfold lowered at h
  have le : 2*t*mc t k a 1 ≤ t*t*mc t k a 0 + mc t k a 2 := by
    have z : ((2*t*mc t k a 1 : ℕ):ℤ) ≤ ((t*t*mc t k a 0 + mc t k a 2 : ℕ):ℤ) := by
      push_cast
      simp only [mc_cast, ← sq] at *
      omega
    exact_mod_cast z
  unfold lc lowered
  rw [Nat.cast_sub le]
  push_cast
  simp only [mc_cast]
  ring

def spec (t k : ℕ) : Moments :=
  ⟨mc t k 0 0, mc t k 0 1, mc t k 0 2, mc t k 1 1, mc t k 1 2, mc t k 2 2⟩

private theorem div_solve {K x y : ℕ} (hK : 0 < K) (h : K*x = y) : y/K = x := by
  rw [← h, Nat.mul_div_cancel_left x hK]

private theorem div_add_solve {K x y z : ℕ} (hK : 0 < K) (h : K*x = y + K*z) :
    y/K+z = x := by
  rw [← Nat.add_mul_div_left y z hK, ← h, Nat.mul_div_cancel_left x hK]

theorem next_spec (t k : ℕ) : next t (k+1) (spec t k) = spec t (k+1) := by
  have h := moment_rules t k
  rcases h with ⟨hf, he, hd, hc, hb, ha⟩
  have Fn : mc t (k+1) 2 2 = 2 * lc t k 2 := by
    exact_mod_cast (show (mc t (k+1) 2 2 : ℤ) = 2 * (lc t k 2 : ℤ) by simpa [mc_cast, lc_cast] using hf)
  have En : (k+1)*mc t (k+1) 1 2 = mc t (k+1) 2 2 + (k+1)*lc t k 1 := by
    exact_mod_cast (show ((k:ℤ)+1)*(mc t (k+1) 1 2 : ℤ) = (mc t (k+1) 2 2 : ℤ) + ((k:ℤ)+1)*(lc t k 1 : ℤ) by simpa [mc_cast, lc_cast] using he)
  have Dn : (k+1)*mc t (k+1) 1 1 = 2*mc t (k+1) 1 2 := by
    exact_mod_cast (show ((k:ℤ)+1)*(mc t (k+1) 1 1 : ℤ) = 2*(mc t (k+1) 1 2 : ℤ) by simpa [mc_cast] using hd)
  have Cn : (k+1)*mc t (k+1) 0 2 = mc t (k+1) 1 2 + (k+1)*lc t k 0 := by
    exact_mod_cast (show ((k:ℤ)+1)*(mc t (k+1) 0 2 : ℤ) = (mc t (k+1) 1 2 : ℤ) + ((k:ℤ)+1)*(lc t k 0 : ℤ) by simpa [mc_cast,lc_cast] using hc)
  have Bn : (k+1)*mc t (k+1) 0 1 = mc t (k+1) 1 1 + mc t (k+1) 0 2 := by
    exact_mod_cast (show ((k:ℤ)+1)*(mc t (k+1) 0 1 : ℤ) = (mc t (k+1) 1 1 : ℤ) + (mc t (k+1) 0 2 : ℤ) by simpa [mc_cast] using hb)
  have An : (k+1)*mc t (k+1) 0 0 = 2*mc t (k+1) 0 1 := by
    exact_mod_cast (show ((k:ℤ)+1)*(mc t (k+1) 0 0 : ℤ) = 2*(mc t (k+1) 0 1 : ℤ) by simpa [mc_cast] using ha)
  have hL1 : lc t k 1 = t*t*mc t k 0 1 + mc t k 1 2 - 2*t*mc t k 1 1 := by
    unfold lc; rw [mc_swap t k 1 0]
  have hL2 : lc t k 2 = t*t*mc t k 0 2 + mc t k 2 2 - 2*t*mc t k 1 2 := by
    unfold lc; rw [mc_swap t k 2 0, mc_swap t k 2 1]
  dsimp [next, spec]
  rw [← hL2, ← hL1, ← Fn, div_add_solve (by omega) En, div_solve (by omega) Dn]
  rw [← show lc t k 0 = t*t*mc t k 0 0 + mc t k 0 2 - 2*t*mc t k 0 1 from rfl]
  rw [div_add_solve (by omega) Cn, Nat.add_comm (mc t (k+1) 0 2) (mc t (k+1) 1 1), div_solve (by omega) Bn, div_solve (by omega) An]

theorem spec_zero (t : ℕ) : spec t 0 = ⟨1,0,0,0,0,0⟩ := by
  simp [spec, mc, moment_zero]

private def stepPair (t : ℕ) (p : Moments × List ℕ) (j : ℕ) : Moments × List ℕ :=
  (next t j p.1, (next t j p.1).a :: p.2)

private theorem fold_spec (t m : ℕ) :
    (List.range' 1 m).foldl (stepPair t) (⟨1,0,0,0,0,0⟩,[1]) =
    (spec t m, ((List.range (m+1)).map (fun i => mc t i 0 0)).reverse) := by
  induction m with
  | zero => simp [spec_zero, mc, moment_zero]
  | succ m ih =>
    rw [List.range'_concat, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, Nat.one_mul]
    rw [Nat.add_comm 1 m]
    simp only [stepPair, next_spec]
    rw [List.range_succ (n := m+1), List.map_append, List.reverse_append]
    rfl

theorem rows_spec (t m : ℕ) : rows t m = (List.range (m+1)).map (fun i => mc t i 0 0) := by
  unfold rows
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one]
  change (forIn (m := Id) (List.range' 1 m) ((⟨1,0,0,0,0,0⟩,[1]) : Moments × List ℕ)
    (fun j p => pure (.yield (stepPair t p j)))).2.reverse = _
  rw [List.forIn_pure_yield_eq_foldl (m := Id) (fun j p => stepPair t p j)]
  change ((List.range' 1 m).foldl (stepPair t) _).2.reverse = _
  rw [fold_spec, List.reverse_reverse]


lemma mc00 (n j : ℕ) : mc n j 0 0 =
    ∑ i ∈ Finset.range (j+1), n.choose i^2 * n.choose (j-i)^2 * j.choose i := by
  have hc := mc_cast n j 0 0
  simp only [RecurrenceMoments.moment, RecurrenceMoments.weight, pow_zero, mul_one] at hc
  exact_mod_cast hc


end MomentCost

open Finset Polynomial OMA.S_mo_491762 MomentCost

/-! ### Coefficients of `a n` and the reversed rows -/

theorem coeff_a (n m : ℕ) :
    (a n).coeff m =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
        ((n.choose ij.1 ^ 2 * n.choose ij.2 ^ 2 * (ij.1 + ij.2).choose ij.1 : ℕ) : ℤ) := by
  let box := range (n + 1) ×ˢ range (n + 1)
  let d := Finset.HasAntidiagonal.antidiagonal m
  have hfilter : box.filter (fun ij => m = ij.1 + ij.2) = d ∩ box := by
    ext ij
    simp [d, eq_comm, and_comm]
  calc
    (a n).coeff m =
        ∑ ij ∈ box,
          if m = ij.1 + ij.2 then
            ((n.choose ij.1 ^ 2 * n.choose ij.2 ^ 2 * (ij.1 + ij.2).choose ij.1 : ℕ) : ℤ)
          else 0 := by
      simp only [box, Finset.sum_product, a, finsetSum_coeff, coeff_C_mul_X_pow]
    _ = ∑ ij ∈ d ∩ box,
          ((n.choose ij.1 ^ 2 * n.choose ij.2 ^ 2 * (ij.1 + ij.2).choose ij.1 : ℕ) : ℤ) := by
      rw [← sum_filter, hfilter]
    _ = ∑ ij ∈ d,
          ((n.choose ij.1 ^ 2 * n.choose ij.2 ^ 2 * (ij.1 + ij.2).choose ij.1 : ℕ) : ℤ) := by
      refine sum_subset inter_subset_left ?_
      intro ij hd hnot
      have hb : ij ∉ box := fun h => hnot (mem_inter.mpr ⟨hd, h⟩)
      simp only [box, mem_product, mem_range, not_and_or] at hb
      rcases hb with hi | hj
      · simp [Nat.choose_eq_zero_of_lt (show n < ij.1 by omega)]
      · simp [Nat.choose_eq_zero_of_lt (show n < ij.2 by omega)]

theorem coeff_a_mc (n m : ℕ) : (a n).coeff m = (mc n m 0 0 : ℤ) := by
  rw [coeff_a, mc00, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  apply sum_congr rfl
  intro i hi
  have h : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [Nat.add_sub_cancel' h]

theorem natDegree_a (n : ℕ) : (a n).natDegree ≤ 2 * n := by
  unfold a
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_sum_le_of_forall_le
  intro j hj
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  simp only [mem_range] at hi hj
  omega

/-- Reversed coefficient: `R n u` is the coefficient of `x^(2n-u)` in `a n`. -/
def R (n u : ℕ) : ℕ := if u ≤ 2 * n then mc n (2 * n - u) 0 0 else 0

theorem coeff_reflect_a (n u : ℕ) : (reflect (2 * n) (a n)).coeff u = (R n u : ℤ) := by
  rw [coeff_reflect, R]
  split_ifs with h
  · rw [revAt_le h, coeff_a_mc]
  · rw [revAt_eq_self_of_lt (by omega), Nat.cast_zero]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_a n) (by omega))

/-- Coefficient `4T-e` of the gap polynomial as a difference of reversed convolutions. -/
theorem gap_eq (T e : ℕ) (hT : 0 < T) (he : e ≤ 4 * T) :
    (a (T - 1) * a (T + 1) - a T ^ 2).coeff (4 * T - e) =
      ((∑ ij ∈ antidiagonal e, R (T - 1) ij.1 * R (T + 1) ij.2 : ℕ) : ℤ) -
        ((∑ ij ∈ antidiagonal e, R T ij.1 * R T ij.2 : ℕ) : ℤ) := by
  have h1 : (a (T - 1) * a (T + 1)).coeff (4 * T - e) =
      (reflect (2 * (T - 1)) (a (T - 1)) * reflect (2 * (T + 1)) (a (T + 1))).coeff e := by
    rw [← reflect_mul _ _ (natDegree_a (T - 1)) (natDegree_a (T + 1)), coeff_reflect,
      revAt_le (by omega)]
    congr 1
    omega
  have h2 : (a T ^ 2).coeff (4 * T - e) =
      (reflect (2 * T) (a T) * reflect (2 * T) (a T)).coeff e := by
    rw [pow_two, ← reflect_mul _ _ (natDegree_a T) (natDegree_a T), coeff_reflect,
      revAt_le (by omega)]
    congr 1
    omega
  rw [coeff_sub, h1, h2, coeff_mul, coeff_mul]
  push_cast
  simp only [coeff_reflect_a]

/-! ### Packed reversed rows -/

/-- The first 240 reversed coefficients of `a n`, from the forward moment rows. -/
def revRow (n : ℕ) : List ℕ := ((rows n (2 * n)).reverse).take 240

theorem revRow_getD (n u : ℕ) (hu : u < 240) : (revRow n).getD u 0 = R n u := by
  rw [revRow, rows_spec, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hu, R]
  split_ifs with h
  · rw [List.getElem?_reverse (by simp; omega)]
    simp only [List.length_map, List.length_range, List.getElem?_map,
      List.getElem?_range (show 2 * n + 1 - 1 - u < 2 * n + 1 by omega), Option.map_some,
      Option.getD_some]
    congr 1
  · rw [List.getElem?_eq_none (by simp; omega)]
    rfl

def radix (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + (radix w xs <<< w)

theorem radix_sum (w : ℕ) : ∀ (l : List ℕ) (N : ℕ), l.length ≤ N →
    radix w l = ∑ u ∈ range N, l.getD u 0 * (2 ^ w) ^ u
  | [], N, _ => by simp [radix]
  | x :: xs, N, h => by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [sum_range_succ', radix, radix_sum w xs M (by simp at h; omega), Nat.shiftLeft_eq,
      sum_mul]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

/-- The packed polynomial of the first 240 reversed coefficients. -/
noncomputable def PR (n : ℕ) : ℕ[X] := ∑ u ∈ range 240, C (R n u) * X ^ u

theorem coeff_PR (n i : ℕ) : (PR n).coeff i = if i < 240 then R n i else 0 := by
  simp only [PR, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp [mem_range]

theorem radix_revRow (w n : ℕ) : radix w (revRow n) = (PR n).eval (2 ^ w) := by
  rw [radix_sum w (revRow n) 240 (by simp [revRow]), PR, eval_finsetSum]
  apply sum_congr rfl
  intro u hu
  rw [revRow_getD n u (mem_range.mp hu)]
  simp

/-- Base-`B` digit extraction from a polynomial evaluated at `B`. -/
theorem digit (B : ℕ) (hB : 0 < B) : ∀ (e : ℕ) (f : ℕ[X]),
    (∀ s ≤ e, f.coeff s < B) → f.eval B / B ^ e % B = f.coeff e
  | 0, f, h => by
    have hf := divX_mul_X_add f
    rw [← hf]
    simp only [eval_add, eval_mul, eval_X, eval_C, pow_zero, Nat.div_one, coeff_add,
      coeff_C_zero, mul_coeff_zero, coeff_X_zero, mul_zero, zero_add]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (h 0 le_rfl)]
  | e + 1, f, h => by
    have hf := divX_mul_X_add f
    have hq : f.eval B / B = (divX f).eval B := by
      conv_lhs => rw [← hf]
      simp only [eval_add, eval_mul, eval_X, eval_C]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (h 0 (by omega)),
        zero_add]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hq,
      digit B hB e (divX f) (fun s hs => by rw [coeff_divX]; exact h (s + 1) (by omega)),
      coeff_divX]

/-! ### The kernel checker -/

def good (l : List ℕ) : Bool := l.all (fun x => decide (x < 2 ^ 2000))

def slot (P e : ℕ) : ℕ := (P >>> (4096 * e)) % 2 ^ 4096

def okT (T P Q : ℕ) : Bool :=
  (List.range 240).all (fun e =>
    if 131 ≤ e ∧ e < 2 * T ∧ e * (4 * T - e) < 480 * T then decide (slot Q e ≤ slot P e)
    else true)

def chk (T : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | k + 1, lp, lc =>
    let ln := revRow (T + 1)
    good ln && okT T (radix 4096 lp * radix 4096 ln) (radix 4096 lc ^ 2) && chk (T + 1) k lc ln

def start (T k : ℕ) : Bool :=
  good (revRow (T - 1)) && good (revRow T) && chk T k (revRow (T - 1)) (revRow T)

/-! ### Soundness of the checker -/

theorem good_R {n : ℕ} (g : good (revRow n) = true) (u : ℕ) (hu : u < 240) :
    R n u < 2 ^ 2000 := by
  rw [← revRow_getD n u hu, List.getD_eq_getElem?_getD]
  cases hx : (revRow n)[u]? with
  | none =>
    simp only [Option.getD_none]
    exact Nat.two_pow_pos 2000
  | some x =>
    simp only [good, List.all_eq_true, decide_eq_true_eq] at g
    exact g x (List.mem_of_getElem? hx)

theorem coeff_PR_lt {n : ℕ} (g : good (revRow n) = true) (i : ℕ) : (PR n).coeff i < 2 ^ 2000 := by
  rw [coeff_PR]
  split_ifs with hi
  · exact good_R g i hi
  · exact Nat.two_pow_pos 2000

theorem coeff_PR_mul (p q s : ℕ) (hs : s < 240) :
    (PR p * PR q).coeff s = ∑ ij ∈ antidiagonal s, R p ij.1 * R q ij.2 := by
  rw [coeff_mul]
  apply sum_congr rfl
  intro ij hij
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rw [coeff_PR, coeff_PR, if_pos (by omega), if_pos (by omega)]

theorem coeff_PR_mul_lt {p q : ℕ} (gp : good (revRow p) = true) (gq : good (revRow q) = true)
    (s : ℕ) (hs : s < 240) : (PR p * PR q).coeff s < 2 ^ 4096 := by
  rw [coeff_mul]
  calc ∑ ij ∈ antidiagonal s, (PR p).coeff ij.1 * (PR q).coeff ij.2
      ≤ ∑ _ij ∈ antidiagonal s, 2 ^ 2000 * 2 ^ 2000 :=
        sum_le_sum fun ij _ => Nat.mul_le_mul (coeff_PR_lt gp _).le (coeff_PR_lt gq _).le
    _ = (s + 1) * 2 ^ 4000 := by
        rw [sum_const, Nat.card_antidiagonal, smul_eq_mul, ← pow_add]
    _ < 2 ^ 4096 := by
        calc (s + 1) * 2 ^ 4000 ≤ 240 * 2 ^ 4000 := Nat.mul_le_mul_right _ (by omega)
          _ < 2 ^ 8 * 2 ^ 4000 := Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.two_pow_pos _)
          _ = 2 ^ 4008 := by rw [← pow_add]
          _ ≤ 2 ^ 4096 := Nat.pow_le_pow_right (by norm_num) (by norm_num)

theorem slot_eq {p q : ℕ} (gp : good (revRow p) = true) (gq : good (revRow q) = true)
    (e : ℕ) (he : e < 240) :
    slot (radix 4096 (revRow p) * radix 4096 (revRow q)) e =
      ∑ ij ∈ antidiagonal e, R p ij.1 * R q ij.2 := by
  rw [slot, radix_revRow, radix_revRow, ← eval_mul, Nat.shiftRight_eq_div_pow, pow_mul,
    digit _ (by positivity) e _ (fun s hs => coeff_PR_mul_lt gp gq s (by omega)),
    coeff_PR_mul p q e he]

/-- The per-`T` target in reversed coordinates. -/
def Target (T : ℕ) : Prop :=
  ∀ e : ℕ, 131 ≤ e → e < 2 * T → e * (4 * T - e) < 480 * T →
    ∑ ij ∈ antidiagonal e, R T ij.1 * R T ij.2 ≤
      ∑ ij ∈ antidiagonal e, R (T - 1) ij.1 * R (T + 1) ij.2

theorem okT_sound {T : ℕ} (g0 : good (revRow (T - 1)) = true) (g1 : good (revRow T) = true)
    (g2 : good (revRow (T + 1)) = true)
    (h : okT T (radix 4096 (revRow (T - 1)) * radix 4096 (revRow (T + 1)))
      (radix 4096 (revRow T) ^ 2) = true) : Target T := by
  intro e h1 h2 h3
  have he : e < 240 := by
    by_contra hc
    have a1 : 240 * (4 * T - e) ≤ e * (4 * T - e) := Nat.mul_le_mul_right _ (by omega)
    omega
  simp only [okT, List.all_eq_true, List.mem_range] at h
  have := h e he
  rw [if_pos ⟨h1, h2, h3⟩, decide_eq_true_eq, pow_two, slot_eq g1 g1 e he, slot_eq g0 g2 e he]
    at this
  exact this

theorem chk_sound : ∀ (k T : ℕ), chk T k (revRow (T - 1)) (revRow T) = true →
    good (revRow (T - 1)) = true → good (revRow T) = true →
    ∀ T', T ≤ T' → T' < T + k → Target T'
  | 0, _, _, _, _, _, h1, h2 => by omega
  | k + 1, T, h, g0, g1, T', h1, h2 => by
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨⟨g2, ok⟩, rest⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact okT_sound g0 g1 g2 ok
    · have rest' : chk (T + 1) k (revRow (T + 1 - 1)) (revRow (T + 1)) = true := by
        simpa using rest
      exact chk_sound k (T + 1) rest' (by simpa using g1) g2 T' hlt (by omega)

theorem start_sound {T k : ℕ} (h : start T k = true) : ∀ T', T ≤ T' → T' < T + k → Target T' := by
  simp only [start, Bool.and_eq_true] at h
  exact chk_sound k T h.2 h.1.1 h.1.2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c0 : {_u : Unit // start (66 + 13 * 0) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c1 : {_u : Unit // start (66 + 13 * 1) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c2 : {_u : Unit // start (66 + 13 * 2) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c3 : {_u : Unit // start (66 + 13 * 3) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c4 : {_u : Unit // start (66 + 13 * 4) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c5 : {_u : Unit // start (66 + 13 * 5) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c6 : {_u : Unit // start (66 + 13 * 6) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c7 : {_u : Unit // start (66 + 13 * 7) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c8 : {_u : Unit // start (66 + 13 * 8) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c9 : {_u : Unit // start (66 + 13 * 9) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c10 : {_u : Unit // start (66 + 13 * 10) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c11 : {_u : Unit // start (66 + 13 * 11) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c12 : {_u : Unit // start (66 + 13 * 12) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c13 : {_u : Unit // start (66 + 13 * 13) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c14 : {_u : Unit // start (66 + 13 * 14) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c15 : {_u : Unit // start (66 + 13 * 15) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c16 : {_u : Unit // start (66 + 13 * 16) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c17 : {_u : Unit // start (66 + 13 * 17) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c18 : {_u : Unit // start (66 + 13 * 18) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c19 : {_u : Unit // start (66 + 13 * 19) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c20 : {_u : Unit // start (66 + 13 * 20) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c21 : {_u : Unit // start (66 + 13 * 21) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c22 : {_u : Unit // start (66 + 13 * 22) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c23 : {_u : Unit // start (66 + 13 * 23) 13 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c24 : {_u : Unit // start (66 + 13 * 24) 13 = true} := ⟨(), by decide +kernel⟩

theorem chunks_sound (T : ℕ) (h1 : 66 ≤ T) (h2 : T ≤ 390) : Target T := by
  have hall : ∀ j < 25, start (66 + 13 * j) 13 = true := by
    intro j hj
    interval_cases j
    exacts [c0.2, c1.2, c2.2, c3.2, c4.2, c5.2, c6.2, c7.2, c8.2, c9.2, c10.2, c11.2, c12.2, c13.2, c14.2, c15.2, c16.2, c17.2, c18.2, c19.2, c20.2, c21.2, c22.2, c23.2, c24.2]
  exact start_sound (hall ((T - 66) / 13) (by omega)) T (by omega) (by omega)

end MoRevH3

open MoRevH3 in
theorem OMA.solution : OMA.R_mo_491762_R2_H4_R1.H3 := by
  intro T e hT h1 _ h3 h4
  have hT390 : T ≤ 390 := by
    obtain ⟨x, hx⟩ : ∃ x, e = 131 + x := ⟨e - 131, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y, 4 * T - e = 131 + y := ⟨4 * T - e - 131, by omega⟩
    rw [hy, hx] at h4
    have hxy : (131 + x) * (131 + y) = 17161 + 131 * x + 131 * y + x * y := by ring
    omega
  rw [gap_eq T e hT (by omega)]
  have key := chunks_sound T (by omega) hT390 e h1 h3 h4
  have key' : ((∑ ij ∈ Finset.HasAntidiagonal.antidiagonal e, R T ij.1 * R T ij.2 : ℕ) : ℤ) ≤
      ((∑ ij ∈ Finset.HasAntidiagonal.antidiagonal e, R (T - 1) ij.1 * R (T + 1) ij.2 : ℕ) : ℤ) :=
    Int.ofNat_le.mpr key
  omega
