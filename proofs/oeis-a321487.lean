import OMAStatements.S_oeis_a321487

open OMA.S_oeis_a321487

namespace OMA.P_oeis_a321487

/-! ## Part 1: Reduction of `∑_{k=1}^{n-1} k^n (mod n^3)` for odd `n` -/

private lemma sum_Ico_reflect (n : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Ico 1 n, f k = ∑ k ∈ Finset.Ico 1 n, f (n - k) := by
  refine Finset.sum_nbij' (fun k => n - k) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    have h : n - (n - k) = k := by omega
    rw [h]

private lemma odd_pair_pow_mod (m k : ℕ) (hm : 1 ≤ m) (hk : k ≤ 2 * m + 1) :
    let n := 2 * m + 1
    ((k ^ n + (n - k) ^ n : ℕ) : ZMod (n ^ 3)) =
      (n : ZMod (n ^ 3)) ^ 2 * (k : ZMod (n ^ 3)) ^ (2 * m) := by
  intro n
  have hn3 : ((n : ZMod (n ^ 3)) ^ 3) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hcast : (((n - k : ℕ) : ZMod (n ^ 3))) = (n : ZMod (n ^ 3)) + (-(k : ZMod (n ^ 3))) := by
    rw [Nat.cast_sub hk, sub_eq_add_neg]
  push_cast
  rw [hcast, add_pow (n : ZMod (n ^ 3)) (-(k : ZMod (n ^ 3))) n]
  have hn_eq : n + 1 = (2 * m - 1) + 3 := by omega
  rw [hn_eq]
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  have htail :
      ∑ i ∈ Finset.range (2 * m - 1),
        (n : ZMod (n ^ 3)) ^ (i + 1 + 1 + 1) *
          (-(k : ZMod (n ^ 3))) ^ (n - (i + 1 + 1 + 1)) *
          ((n.choose (i + 1 + 1 + 1) : ℕ) : ZMod (n ^ 3)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hpow : (n : ZMod (n ^ 3)) ^ (i + 1 + 1 + 1) = (n : ZMod (n ^ 3)) ^ i * (n : ZMod (n ^ 3)) ^ 3 := by
      rw [← pow_add]
    rw [hpow, hn3, mul_zero, zero_mul, zero_mul]
  have hterm2 :
      (n : ZMod (n ^ 3)) ^ 2 * (-(k : ZMod (n ^ 3))) ^ (n - 2) *
        ((n.choose 2 : ℕ) : ZMod (n ^ 3)) = 0 := by
    have hchoose : n.choose 2 = n * m := by
      rw [Nat.choose_two_right]
      have h1 : n - 1 = 2 * m := by omega
      have h2 : n * (2 * m) = (n * m) * 2 := by ring
      rw [h1, h2, Nat.mul_div_cancel _ (by decide)]
    rw [hchoose, Nat.cast_mul]
    calc
      (n : ZMod (n ^ 3)) ^ 2 * (-(k : ZMod (n ^ 3))) ^ (n - 2) *
          ((n : ZMod (n ^ 3)) * (m : ZMod (n ^ 3)))
        = (n : ZMod (n ^ 3)) ^ 3 * ((-(k : ZMod (n ^ 3))) ^ (n - 2) * (m : ZMod (n ^ 3))) := by
          ring
      _ = 0 := by rw [hn3, zero_mul]
  have hterm1 :
      (n : ZMod (n ^ 3)) ^ 1 * (-(k : ZMod (n ^ 3))) ^ (n - 1) *
        ((n.choose 1 : ℕ) : ZMod (n ^ 3)) =
      (n : ZMod (n ^ 3)) ^ 2 * (k : ZMod (n ^ 3)) ^ (2 * m) := by
    have hsub1 : n - 1 = 2 * m := by omega
    rw [hsub1, Nat.choose_one_right, pow_one, Even.neg_pow (even_two_mul m)]
    ring
  have hterm0 :
      (n : ZMod (n ^ 3)) ^ 0 * (-(k : ZMod (n ^ 3))) ^ (n - 0) *
        ((n.choose 0 : ℕ) : ZMod (n ^ 3)) = -(k : ZMod (n ^ 3)) ^ n := by
    have hodd : Odd n := ⟨m, rfl⟩
    rw [Nat.sub_zero, Nat.choose_zero_right, pow_zero, one_mul, Nat.cast_one, mul_one,
      Odd.neg_pow hodd]
  rw [htail, zero_add, hterm2, zero_add, hterm1, hterm0]
  ring

private lemma dvd_cube_of_dvd_prev_pow (m : ℕ) (hm : 1 ≤ m)
    (hdiv : (2 * m + 1) ∣ ∑ k ∈ Finset.Ico 1 (2 * m + 1), k ^ (2 * m)) :
    (2 * m + 1) ^ 3 ∣ ∑ k ∈ Finset.Ico 1 (2 * m + 1), k ^ (2 * m + 1) := by
  set n := 2 * m + 1
  have hpair :
      2 * ∑ k ∈ Finset.Ico 1 n, k ^ n =
        ∑ k ∈ Finset.Ico 1 n, (k ^ n + (n - k) ^ n) := by
    rw [two_mul, Finset.sum_add_distrib]
    congr 1
    exact sum_Ico_reflect n (fun k => k ^ n)
  have hmod :
      ((2 * ∑ k ∈ Finset.Ico 1 n, k ^ n : ℕ) : ZMod (n ^ 3)) =
        ((n ^ 2 * ∑ k ∈ Finset.Ico 1 n, k ^ (2 * m) : ℕ) : ZMod (n ^ 3)) := by
    rw [hpair, Nat.cast_sum]
    have hsum :
        ∑ k ∈ Finset.Ico 1 n, ((k ^ n + (n - k) ^ n : ℕ) : ZMod (n ^ 3)) =
          ∑ k ∈ Finset.Ico 1 n, (n : ZMod (n ^ 3)) ^ 2 * (k : ZMod (n ^ 3)) ^ (2 * m) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkle : k ≤ n := (Finset.mem_Ico.mp hk).2.le
      exact odd_pair_pow_mod m k hm hkle
    rw [hsum, ← Finset.mul_sum]
    push_cast
    rfl
  have hmul_dvd : n ^ 3 ∣ n ^ 2 * ∑ k ∈ Finset.Ico 1 n, k ^ (2 * m) := by
    have hcube : n ^ 3 = n ^ 2 * n := by ring
    rw [hcube]
    exact mul_dvd_mul_left (n ^ 2) hdiv
  have hzero : ((2 * ∑ k ∈ Finset.Ico 1 n, k ^ n : ℕ) : ZMod (n ^ 3)) = 0 := by
    rw [hmod]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hmul_dvd
  have h2dvd : n ^ 3 ∣ 2 * ∑ k ∈ Finset.Ico 1 n, k ^ n :=
    (ZMod.natCast_eq_zero_iff _ _).mp hzero
  have hcop : Nat.Coprime (n ^ 3) 2 := by
    have hcop1 : Nat.Coprime n 2 := by
      rw [Nat.coprime_two_right]
      exact ⟨m, rfl⟩
    exact hcop1.pow_left 3
  exact hcop.dvd_of_dvd_mul_left h2dvd

/-! ## Part 2: Vanishing of power sums modulo `d` via unit scaling -/

private lemma sum_range_mul_zmod (d q : ℕ) (f : ZMod d → ZMod d) :
    ∑ k ∈ Finset.range (d * q), f (k : ZMod d) =
      (q : ZMod d) * ∑ r ∈ Finset.range d, f (r : ZMod d) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have hshift :
        ∑ r ∈ Finset.range d, f (((d * q + r : ℕ) : ZMod d)) =
          ∑ r ∈ Finset.range d, f (r : ZMod d) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Nat.cast_add, Nat.cast_mul]
    rw [hshift, Nat.cast_succ]
    ring

private lemma sum_range_eq_sum_univ_zmod (d : ℕ) [NeZero d] (f : ZMod d → ZMod d) :
    ∑ r ∈ Finset.range d, f (r : ZMod d) = ∑ x : ZMod d, f x := by
  refine Finset.sum_nbij' (fun r => (r : ZMod d)) ZMod.val ?_ ?_ ?_ ?_ ?_
  · intro r _; exact Finset.mem_univ _
  · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro r hr; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro r _; rfl

private lemma sum_pow_zmod_eq_zero_of_units (d e : ℕ) [NeZero d]
    (u : (ZMod d)ˣ) (v : (ZMod d)ˣ) (hv : (v : ZMod d) = (u : ZMod d) ^ e - 1) :
    ∑ x : ZMod d, x ^ e = 0 := by
  let eMul : ZMod d ≃ ZMod d :=
    { toFun := fun x => (u : ZMod d) * x
      invFun := fun x => (↑u⁻¹ : ZMod d) * x
      left_inv := fun x => by simp [← mul_assoc]
      right_inv := fun x => by simp [← mul_assoc] }
  have hcomp : ∑ x : ZMod d, ((u : ZMod d) * x) ^ e = ∑ x : ZMod d, x ^ e :=
    Equiv.sum_comp eMul (fun x => x ^ e)
  have hmul : (u : ZMod d) ^ e * ∑ x : ZMod d, x ^ e = ∑ x : ZMod d, x ^ e := by
    rw [Finset.mul_sum]
    simpa [mul_pow] using hcomp
  have hsub : ((u : ZMod d) ^ e - 1) * ∑ x : ZMod d, x ^ e = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  rw [← hv] at hsub
  calc
    ∑ x : ZMod d, x ^ e = (↑v⁻¹ : ZMod d) * ((v : ZMod d) * ∑ x : ZMod d, x ^ e) := by
      rw [← mul_assoc]
      simp
    _ = (↑v⁻¹ : ZMod d) * 0 := by rw [hsub]
    _ = 0 := mul_zero _

private lemma dvd_sum_Ico_pow_of_units (d q e : ℕ) [NeZero d] (hq : 1 ≤ q) (he : 1 ≤ e)
    (u : (ZMod d)ˣ) (v : (ZMod d)ˣ) (hv : (v : ZMod d) = (u : ZMod d) ^ e - 1) :
    d ∣ ∑ k ∈ Finset.Ico 1 (d * q), k ^ e := by
  have hpos : 0 < d * q := Nat.mul_pos (NeZero.pos d) (by omega)
  have hIco : ∑ k ∈ Finset.Ico 1 (d * q), k ^ e = ∑ k ∈ Finset.range (d * q), k ^ e := by
    have hsplit : Finset.range (d * q) = insert 0 (Finset.Ico 1 (d * q)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp), zero_pow (by omega), zero_add]
  rw [hIco, ← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  have hcast :
      ∑ k ∈ Finset.range (d * q), ((k ^ e : ℕ) : ZMod d) =
        ∑ k ∈ Finset.range (d * q), (k : ZMod d) ^ e := by
    refine Finset.sum_congr rfl fun k _ => by push_cast; rfl
  rw [hcast, sum_range_mul_zmod d q (fun x => x ^ e), sum_range_eq_sum_univ_zmod d (fun x => x ^ e),
    sum_pow_zmod_eq_zero_of_units d e u v hv, mul_zero]

/-! ## Part 3: Verification for `n = 275 = 5^2 * 11` -/

private lemma dvd_25_sum_274 : 25 ∣ ∑ k ∈ Finset.Ico 1 275, k ^ 274 := by
  have hu_mul : (2 : ZMod 25) * 13 = 1 := by decide
  have hu_mul' : (13 : ZMod 25) * 2 = 1 := by decide
  let u : (ZMod 25)ˣ := ⟨2, 13, hu_mul, hu_mul'⟩
  have hpow : (2 : ZMod 25) ^ 274 = 9 := by
    have h20 : (2 : ZMod 25) ^ 20 = 1 := by decide
    have h14 : (2 : ZMod 25) ^ 14 = 9 := by decide
    have hsplit : (274 : ℕ) = 20 * 13 + 14 := by norm_num
    rw [hsplit, pow_add, pow_mul, h20, one_pow, one_mul, h14]
  have hv_mul : ((2 : ZMod 25) ^ 274 - 1) * 22 = 1 := by
    rw [hpow]
    decide
  have hv_mul' : (22 : ZMod 25) * ((2 : ZMod 25) ^ 274 - 1) = 1 := by
    rw [hpow]
    decide
  let v : (ZMod 25)ˣ := ⟨(2 : ZMod 25) ^ 274 - 1, 22, hv_mul, hv_mul'⟩
  simpa using dvd_sum_Ico_pow_of_units 25 11 274 (by omega) (by omega) u v rfl

private lemma dvd_11_sum_274 : 11 ∣ ∑ k ∈ Finset.Ico 1 275, k ^ 274 := by
  have hu_mul : (2 : ZMod 11) * 6 = 1 := by decide
  have hu_mul' : (6 : ZMod 11) * 2 = 1 := by decide
  let u : (ZMod 11)ˣ := ⟨2, 6, hu_mul, hu_mul'⟩
  have hpow : (2 : ZMod 11) ^ 274 = 5 := by
    have h10 : (2 : ZMod 11) ^ 10 = 1 := by decide
    have h4 : (2 : ZMod 11) ^ 4 = 5 := by decide
    have hsplit : (274 : ℕ) = 10 * 27 + 4 := by norm_num
    rw [hsplit, pow_add, pow_mul, h10, one_pow, one_mul, h4]
  have hv_mul : ((2 : ZMod 11) ^ 274 - 1) * 3 = 1 := by
    rw [hpow]
    decide
  have hv_mul' : (3 : ZMod 11) * ((2 : ZMod 11) ^ 274 - 1) = 1 := by
    rw [hpow]
    decide
  let v : (ZMod 11)ˣ := ⟨(2 : ZMod 11) ^ 274 - 1, 3, hv_mul, hv_mul'⟩
  simpa using dvd_sum_Ico_pow_of_units 11 25 274 (by omega) (by omega) u v rfl

private lemma not_isSemiprime_275 : ¬ IsSemiprime 275 := by
  unfold IsSemiprime
  have hperm : ([5, 5, 11] : List ℕ).Perm (275 : ℕ).primeFactorsList := by
    refine Nat.primeFactorsList_unique (by norm_num) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  rw [← hperm.length_eq]
  decide

theorem main_proof :
    ∃ n : ℕ, 1 < n ∧ n ^ 3 ∣ ∑ k ∈ Finset.Ico 1 n, k ^ n ∧ ¬ IsSemiprime n := by
  refine ⟨275, by omega, ?_, not_isSemiprime_275⟩
  have h275 : (2 * 137 + 1) ∣ ∑ k ∈ Finset.Ico 1 (2 * 137 + 1), k ^ (2 * 137) := by
    have hcop : Nat.Coprime 25 11 := by decide
    have hd : 275 ∣ ∑ k ∈ Finset.Ico 1 275, k ^ 274 :=
      hcop.mul_dvd_of_dvd_of_dvd dvd_25_sum_274 dvd_11_sum_274
    have h1 : 2 * 137 + 1 = 275 := by norm_num
    have h2 : 2 * 137 = 274 := by norm_num
    rw [h1, h2]
    exact hd
  have hres := dvd_cube_of_dvd_prev_pow 137 (by omega) h275
  have h1 : 2 * 137 + 1 = 275 := by norm_num
  rw [h1] at hres
  exact hres

end OMA.P_oeis_a321487

theorem OMA.solution : type_of% @OMA.S_oeis_a321487.main :=
  OMA.P_oeis_a321487.main_proof
