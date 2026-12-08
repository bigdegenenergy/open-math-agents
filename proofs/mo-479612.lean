import OMAStatements.S_mo_479612
import Mathlib

open OMA.S_mo_479612
namespace OMA.P_mo_479612
theorem hext : ∀ {x y : RepO2}, x.m0p = y.m0p → x.m0m = y.m0m → x.mspin = y.mspin → x = y := by
  intro x y h1 h2 h3; cases x; cases y; congr

theorem hchar_coeff_zero : ∀ x : RepO2, (charMap x).1.coeff 0 = x.m0p + x.m0m := by
  intro x
  simp only [charMap, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
    Finsupp.add_apply, Finsupp.single_eq_same]
  have hsum0 : (x.mspin.sum (fun k c =>
      AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) c +
      AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) c)).coeff 0 = 0 := by
    rw [Finsupp.sum]
    have hlin : ∀ (s : Finset ℕ) (f : ℕ → AddMonoidAlgebra ℤ ℤ),
        (∑ k ∈ s, f k).coeff 0 = ∑ k ∈ s, (f k).coeff 0 := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
    rw [hlin]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (by omega),
      Finsupp.single_eq_of_ne (by omega), add_zero]
  rw [hsum0, add_zero]

theorem hchar_coeff_pos : ∀ (x : RepO2) (n : ℕ),
    (charMap x).1.coeff ((n + 1 : ℕ) : ℤ) = x.mspin n := by
  intro x n
  simp only [charMap, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
    Finsupp.add_apply, Finsupp.single_eq_of_ne (by omega : (0 : ℤ) ≠ ((n + 1 : ℕ) : ℤ)), zero_add]
  rw [Finsupp.sum]
  have hlin : ∀ (s : Finset ℕ) (f : ℕ → AddMonoidAlgebra ℤ ℤ),
      (∑ k ∈ s, f k).coeff ((n + 1 : ℕ) : ℤ) = ∑ k ∈ s, (f k).coeff ((n + 1 : ℕ) : ℤ) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  rw [hlin]
  have hterm : ∀ k : ℕ,
      (AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) (x.mspin k) +
       AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) (x.mspin k)).coeff ((n + 1 : ℕ) : ℤ) =
      if k = n then x.mspin k else 0 := by
    intro k
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne (by omega : ((n + 1 : ℕ) : ℤ) ≠ -((k + 1 : ℕ) : ℤ)), add_zero]
    by_cases hkn : k = n
    · subst hkn; rw [if_pos rfl, Finsupp.single_eq_same]
    · rw [if_neg hkn, Finsupp.single_eq_of_ne (by omega)]
  simp_rw [hterm]
  have hz : (Finsupp.single (0 : ℤ) (x.m0p + x.m0m)) ((n + 1 : ℕ) : ℤ) = 0 :=
    Finsupp.single_eq_of_ne (by omega)
  by_cases hn : n ∈ x.mspin.support
  · rw [Finset.sum_ite_eq', if_pos hn, hz, zero_add]
  · rw [Finset.sum_ite_eq', if_neg hn, Finsupp.notMem_support_iff.mp hn, hz, zero_add]

theorem hchar_inj : Function.Injective charMap := by
  intro x y hxy
  have h0 := congrArg (fun p : AddMonoidAlgebra ℤ ℤ × ℤ => p.1.coeff 0) hxy
  have hdiff := congrArg Prod.snd hxy
  rw [hchar_coeff_zero, hchar_coeff_zero] at h0
  change x.m0p - x.m0m = y.m0p - y.m0m at hdiff
  refine hext (by linarith) (by linarith) ?_
  ext n
  have hn := congrArg (fun p : AddMonoidAlgebra ℤ ℤ × ℤ => p.1.coeff ((n + 1 : ℕ) : ℤ)) hxy
  rw [hchar_coeff_pos, hchar_coeff_pos] at hn
  exact hn

theorem hspin_sum_add : ∀ (f g : ℕ →₀ ℤ),
    (f + g).sum (fun k c =>
      AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) c +
      AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) c) =
    f.sum (fun k c =>
      AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) c +
      AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) c) +
    g.sum (fun k c =>
      AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) c +
      AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) c) := fun f g =>
  Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [AddMonoidAlgebra.single_add, AddMonoidAlgebra.single_add]; abel)

theorem hspin_sum_smul : ∀ (r : ℤ) (f : ℕ →₀ ℤ),
    (r • f).sum (fun k c =>
      AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) c +
      AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) c) =
    AddMonoidAlgebra.single (0 : ℤ) r *
    f.sum (fun k c =>
      AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) c +
      AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) c) := by
  intro r f
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add u v ihu ihv =>
    rw [smul_add, hspin_sum_add, hspin_sum_add, mul_add, ihu, ihv]
  | single k c =>
    rw [Finsupp.smul_single, Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), mul_add,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      zero_add, zero_add, smul_eq_mul]

theorem hchar_add : ∀ x y : RepO2, charMap (repAdd x y) = charMap x + charMap y := by
  intro x y
  apply Prod.ext
  · simp only [charMap, repAdd, Prod.fst_add]
    rw [hspin_sum_add]
    have h0 : AddMonoidAlgebra.single (0 : ℤ) (x.m0p + y.m0p + (x.m0m + y.m0m)) =
        AddMonoidAlgebra.single (0 : ℤ) (x.m0p + x.m0m) +
        AddMonoidAlgebra.single (0 : ℤ) (y.m0p + y.m0m) := by
      rw [← AddMonoidAlgebra.single_add]; congr 1; ring
    rw [h0]; abel
  · change (x.m0p + y.m0p) - (x.m0m + y.m0m) = (x.m0p - x.m0m) + (y.m0p - y.m0m); ring

set_option maxHeartbeats 0 in
theorem hchar_mul : ∀ x y : RepO2, charMap (repMul x y) = charMap x * charMap y := by
  intro x y
  apply Prod.ext
  · simp only [charMap, repMul, Prod.fst_mul]
    rw [hspin_sum_add, hspin_sum_add, hspin_sum_smul, hspin_sum_smul]
    have hdiag : ∀ (f g : ℕ →₀ ℤ),
        AddMonoidAlgebra.single (0 : ℤ) (2 * f.sum (fun k c => c * g k)) +
        (f.sum (fun j a => g.sum (fun k b =>
          Finsupp.single (j + k + 1) (a * b) +
          if j = k then 0
          else if j < k then Finsupp.single (k - j - 1) (a * b)
          else Finsupp.single (j - k - 1) (a * b)))).sum
          (fun m c => AddMonoidAlgebra.single ((m + 1 : ℕ) : ℤ) c +
            AddMonoidAlgebra.single (-((m + 1 : ℕ) : ℤ)) c) =
        f.sum (fun j a => AddMonoidAlgebra.single ((j + 1 : ℕ) : ℤ) a +
          AddMonoidAlgebra.single (-((j + 1 : ℕ) : ℤ)) a) *
        g.sum (fun k b => AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) b +
          AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) b) := by
      intro f g
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add u v ihu ihv =>
        have h1 : (u + v).sum (fun k c => c * g k) =
            u.sum (fun k c => c * g k) + v.sum (fun k c => c * g k) :=
          Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)
        have h2 : (u + v).sum (fun j a => g.sum (fun k b =>
            Finsupp.single (j + k + 1) (a * b) +
            if j = k then 0
            else if j < k then Finsupp.single (k - j - 1) (a * b)
            else Finsupp.single (j - k - 1) (a * b))) =
            u.sum (fun j a => g.sum (fun k b =>
              Finsupp.single (j + k + 1) (a * b) +
              if j = k then 0
              else if j < k then Finsupp.single (k - j - 1) (a * b)
              else Finsupp.single (j - k - 1) (a * b))) +
            v.sum (fun j a => g.sum (fun k b =>
              Finsupp.single (j + k + 1) (a * b) +
              if j = k then 0
              else if j < k then Finsupp.single (k - j - 1) (a * b)
              else Finsupp.single (j - k - 1) (a * b))) :=
          Finsupp.sum_add_index'
            (fun _ => by simp)
            (fun _ _ _ => by
              rw [← Finsupp.sum_add]
              refine Finsupp.sum_congr fun k _ => ?_
              split_ifs <;> simp [add_mul, Finsupp.single_add] <;> abel)
        rw [h1, h2, hspin_sum_add, hspin_sum_add, add_mul, mul_add,
          AddMonoidAlgebra.single_add, ← ihu, ← ihv]
        abel
      | single j a =>
        induction g using Finsupp.induction_linear with
        | zero => simp
        | add u v ihu ihv =>
          have h1 : (Finsupp.single j a).sum (fun k c => c * (u + v) k) =
              (Finsupp.single j a).sum (fun k c => c * u k) +
              (Finsupp.single j a).sum (fun k c => c * v k) := by
            simp [Finsupp.sum_single_index, mul_add]
          have h2 : (Finsupp.single j a).sum (fun j' a' => (u + v).sum (fun k b =>
              Finsupp.single (j' + k + 1) (a' * b) +
              if j' = k then 0
              else if j' < k then Finsupp.single (k - j' - 1) (a' * b)
              else Finsupp.single (j' - k - 1) (a' * b))) =
              (Finsupp.single j a).sum (fun j' a' => u.sum (fun k b =>
                Finsupp.single (j' + k + 1) (a' * b) +
                if j' = k then 0
                else if j' < k then Finsupp.single (k - j' - 1) (a' * b)
                else Finsupp.single (j' - k - 1) (a' * b))) +
              (Finsupp.single j a).sum (fun j' a' => v.sum (fun k b =>
                Finsupp.single (j' + k + 1) (a' * b) +
                if j' = k then 0
                else if j' < k then Finsupp.single (k - j' - 1) (a' * b)
                else Finsupp.single (j' - k - 1) (a' * b))) := by
            rw [Finsupp.sum_single_index (by rw [Finsupp.sum]; exact Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp),
              Finsupp.sum_single_index (by rw [Finsupp.sum]; exact Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp),
              Finsupp.sum_single_index (by rw [Finsupp.sum]; exact Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp)]
            exact Finsupp.sum_add_index' (fun _ => by split_ifs <;> simp)
              (fun _ _ _ => by split_ifs <;> simp [mul_add, Finsupp.single_add] <;> abel)
          rw [h1, h2, hspin_sum_add, hspin_sum_add, mul_add, mul_add,
            AddMonoidAlgebra.single_add, ← ihu, ← ihv]
          abel
        | single k b =>
          have hsum_single : ∀ (m : ℕ) (c : ℤ),
              (Finsupp.single m c).sum (fun n r =>
                AddMonoidAlgebra.single ((n + 1 : ℕ) : ℤ) r +
                AddMonoidAlgebra.single (-((n + 1 : ℕ) : ℤ)) r) =
              AddMonoidAlgebra.single ((m + 1 : ℕ) : ℤ) c +
              AddMonoidAlgebra.single (-((m + 1 : ℕ) : ℤ)) c := fun m c =>
            Finsupp.sum_single_index (by simp)
          have hinner : (Finsupp.single j a).sum (fun j' a' => (Finsupp.single k b).sum (fun k' b' =>
              Finsupp.single (j' + k' + 1) (a' * b') +
              if j' = k' then 0
              else if j' < k' then Finsupp.single (k' - j' - 1) (a' * b')
              else Finsupp.single (j' - k' - 1) (a' * b'))) =
              Finsupp.single (j + k + 1) (a * b) +
              if j = k then 0
              else if j < k then Finsupp.single (k - j - 1) (a * b)
              else Finsupp.single (j - k - 1) (a * b) := by
            rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
            · split_ifs <;> simp
            · rw [Finsupp.sum_single_index] <;> split_ifs <;> simp
          rw [hinner, hsum_single, hsum_single, Finsupp.sum_single_index (by simp), Finsupp.single_apply]
          rw [add_mul, mul_add, mul_add,
            AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
            AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
          by_cases hjk : j = k
          · subst hjk
            rw [if_pos rfl, if_pos rfl, add_zero, hsum_single]
            have h1 : (((j + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ)) = ((j + j + 1 + 1 : ℕ) : ℤ) := by omega
            have h2 : (((j + 1 : ℕ) : ℤ) + -((j + 1 : ℕ) : ℤ)) = 0 := by omega
            have h3 : (-((j + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ)) = 0 := by omega
            have h4 : (-((j + 1 : ℕ) : ℤ) + -((j + 1 : ℕ) : ℤ)) = -((j + j + 1 + 1 : ℕ) : ℤ) := by omega
            have h5 : AddMonoidAlgebra.single (0 : ℤ) (2 * (a * b)) =
                AddMonoidAlgebra.single (0 : ℤ) (a * b) + AddMonoidAlgebra.single (0 : ℤ) (a * b) := by
              rw [← AddMonoidAlgebra.single_add]; congr 1; ring
            rw [h1, h2, h3, h4, h5]; abel
          · rw [if_neg (Ne.symm hjk), if_neg hjk, mul_zero, mul_zero,
              AddMonoidAlgebra.single_zero, zero_add]
            by_cases hlt : j < k
            · rw [if_pos hlt, hspin_sum_add, hsum_single, hsum_single]
              have h1 : (((j + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ)) = ((j + k + 1 + 1 : ℕ) : ℤ) := by omega
              have h2 : (((j + 1 : ℕ) : ℤ) + -((k + 1 : ℕ) : ℤ)) = -((k - j - 1 + 1 : ℕ) : ℤ) := by omega
              have h3 : (-((j + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ)) = ((k - j - 1 + 1 : ℕ) : ℤ) := by omega
              have h4 : (-((j + 1 : ℕ) : ℤ) + -((k + 1 : ℕ) : ℤ)) = -((j + k + 1 + 1 : ℕ) : ℤ) := by omega
              rw [h1, h2, h3, h4]; abel
            · rw [if_neg hlt, hspin_sum_add, hsum_single, hsum_single]
              have h1 : (((j + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ)) = ((j + k + 1 + 1 : ℕ) : ℤ) := by omega
              have h2 : (((j + 1 : ℕ) : ℤ) + -((k + 1 : ℕ) : ℤ)) = ((j - k - 1 + 1 : ℕ) : ℤ) := by omega
              have h3 : (-((j + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ)) = -((j - k - 1 + 1 : ℕ) : ℤ) := by omega
              have h4 : (-((j + 1 : ℕ) : ℤ) + -((k + 1 : ℕ) : ℤ)) = -((j + k + 1 + 1 : ℕ) : ℤ) := by omega
              rw [h1, h2, h3, h4]; abel
    have h0split :
        AddMonoidAlgebra.single (0 : ℤ)
          (x.m0p * y.m0p + x.m0m * y.m0m + x.mspin.sum (fun k c => c * y.mspin k) +
           (x.m0p * y.m0m + x.m0m * y.m0p + x.mspin.sum (fun k c => c * y.mspin k))) =
        AddMonoidAlgebra.single (0 : ℤ) (x.m0p + x.m0m) *
          AddMonoidAlgebra.single (0 : ℤ) (y.m0p + y.m0m) +
        AddMonoidAlgebra.single (0 : ℤ) (2 * x.mspin.sum (fun k c => c * y.mspin k)) := by
      rw [AddMonoidAlgebra.single_mul_single, zero_add, ← AddMonoidAlgebra.single_add]
      congr 1; ring
    rw [h0split]
    have hcomm : AddMonoidAlgebra.single (0 : ℤ) (y.m0p + y.m0m) *
        x.mspin.sum (fun k c =>
          AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) c +
          AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) c) =
        x.mspin.sum (fun k c =>
          AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) c +
          AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) c) *
        AddMonoidAlgebra.single (0 : ℤ) (y.m0p + y.m0m) := mul_comm _ _
    rw [hcomm, add_mul, mul_add, mul_add, ← hdiag x.mspin y.mspin]
    abel
  · change (x.m0p * y.m0p + x.m0m * y.m0m + x.mspin.sum (fun k c => c * y.mspin k)) -
      (x.m0p * y.m0m + x.m0m * y.m0p + x.mspin.sum (fun k c => c * y.mspin k)) =
      (x.m0p - x.m0m) * (y.m0p - y.m0m)
    ring

theorem hchar_one : charMap rep0p = 1 := by
  apply Prod.ext
  · change AddMonoidAlgebra.single (0 : ℤ) (1+0) + (0 : ℕ →₀ ℤ).sum _ = AddMonoidAlgebra.single 0 1
    simp
  · simp [charMap, rep0p]

theorem hchar_zero : charMap ⟨0, 0, 0⟩ = 0 := by
  apply Prod.ext <;> simp [charMap]

noncomputable def chars : RepO2 →+* (AddMonoidAlgebra ℤ ℤ × ℤ) where
  toFun := charMap
  map_one' := hchar_one
  map_zero' := hchar_zero
  map_add' := hchar_add
  map_mul' := hchar_mul

theorem hres (l : ℕ) (s : Bool) : chars (resO3ToO2 (l+1) s) =
    chars (resO3ToO2 l s) + chars (repSpin l) := by
  rw [← map_add]
  simp [resO3ToO2, Finset.sum_range_succ, add_assoc]

theorem hspin (l : ℕ) : chars (repSpin l) =
    (AddMonoidAlgebra.single ((l+1 : ℕ) : ℤ) 1 +
     AddMonoidAlgebra.single (-((l+1 : ℕ) : ℤ)) 1, 0) := by
  change charMap _ = _
  simp [charMap, repSpin, Finsupp.sum_single_index]

theorem hpoly (l : ℕ) (s : Bool) : (chars (resO3ToO2 l s)).1 =
    ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), AddMonoidAlgebra.single k 1 := by
  induction l with
  | zero =>
    cases s <;> simp [resO3ToO2, chars, charMap, rep0p, rep0m]
  | succ l ih =>
    rw [hres, Prod.fst_add, ih, hspin]
    have hset : Finset.Icc (-((l + 1 : ℕ) : ℤ)) ((l+1 : ℕ) : ℤ) =
      insert ((l+1 : ℕ) : ℤ) (insert (-((l+1 : ℕ) : ℤ)) (Finset.Icc (-(l : ℤ)) (l : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert, Finset.sum_insert]
    · abel
    · simp <;> omega
    · simp <;> omega

theorem hsgn (l : ℕ) (s : Bool) : (chars (resO3ToO2 l s)).2 =
    if s then 1 else -1 := by
  induction l with
  | zero => cases s <;> simp [resO3ToO2, chars, charMap, rep0p, rep0m]
  | succ l ih => rw [hres, Prod.snd_add, ih, hspin]; simp

theorem hweight (rs : List (ℕ × Bool)) (m : ℤ) :
    (chars (rs.map fun p => resO3ToO2 p.1 p.2).prod).1.coeff m =
      (weightCount (rs.map Prod.fst) m : ℤ) := by
  induction rs generalizing m with
  | nil =>
    simp only [List.map_nil, List.prod_nil, map_one, Prod.fst_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, weightCount]
    by_cases hm : m = 0 <;> simp [hm, eq_comm]
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, Prod.fst_mul, hpoly, weightCount,
      Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [AddMonoidAlgebra.coeff_single_mul_apply]
    simpa [sub_eq_add_neg, add_comm] using ih (m-k)

theorem hreflect (rs : List (ℕ × Bool)) :
    (chars (rs.map fun p => resO3ToO2 p.1 p.2).prod).2 =
      (rs.map fun p => if p.2 then (1 : ℤ) else -1).prod := by
  induction rs with
  | nil => simp
  | cons r rs ih => simp [map_mul, hsgn, ih]

theorem hsign (rs : List (ℕ × Bool)) :
    let v := (rs.map fun p => if p.2 then (1 : ℤ) else -1).prod
    v = 1 ∨ v = -1 := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    cases r.2 <;> simp_all <;> omega

theorem hout (ls : List ℕ) (m : ℤ) (h : m > (ls.sum : ℤ)) :
    weightCount ls m = 0 := by
  induction ls generalizing m with
  | nil => simp_all [weightCount]; omega
  | cons l ls ih =>
    rw [weightCount]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := (Finset.mem_Icc.mp hk).2
    apply ih
    simp only [List.sum_cons, Nat.cast_add] at h
    omega

theorem general (rs : List (ℕ × Bool)) :
    let ls := rs.map Prod.fst
    let sgn : ℤ := (rs.map fun p => if p.2 then (1 : ℤ) else -1).prod
    Odd (weightCount ls 0) ∧
    (rs.map fun p => resO3ToO2 p.1 p.2).prod = explicitDecomp rs ∧
    2 * ((rs.map fun p => resO3ToO2 p.1 p.2).prod).m0p = (weightCount ls 0 : ℤ) + sgn := by
  dsimp
  let x := (rs.map fun p => resO3ToO2 p.1 p.2).prod
  have hc := hweight rs 0
  change (charMap x).1.coeff 0 = _ at hc
  rw [hchar_coeff_zero] at hc
  have hr := hreflect rs
  change x.m0p - x.m0m = _ at hr
  have hs := hsign rs
  dsimp at hs
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.odd_iff]
    rcases hs with hs | hs <;> omega
  · apply hext
    · change x.m0p = (_ + _) / 2
      omega
    · change x.m0m = (_ - _) / 2
      omega
    · ext n
      have hn := hweight rs ((n+1 : ℕ) : ℤ)
      change (charMap x).1.coeff ((n+1 : ℕ) : ℤ) = _ at hn
      rw [hchar_coeff_pos] at hn
      change x.mspin n = (∑ i ∈ Finset.range _, Finsupp.single i (weightCount _ ((i+1 : ℕ) : ℤ) : ℤ)) n
      rw [hn, Finsupp.finsetSum_apply]
      simp only [Finsupp.single_apply, Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [hout]
        · simp
        · simp only [Finset.mem_range] at h
          omega
  · change 2 * x.m0p = _
    omega

theorem add_p (x y : RepO2) : (x+y).m0p = x.m0p+y.m0p := rfl
theorem add_m (x y : RepO2) : (x+y).m0m = x.m0m+y.m0m := rfl
theorem add_s (x y : RepO2) : (x+y).mspin = x.mspin+y.mspin := rfl
theorem smul_p (n : ℕ) (x : RepO2) : (n • x).m0p = (n : ℤ)*x.m0p := rfl
theorem smul_m (n : ℕ) (x : RepO2) : (n • x).m0m = (n : ℤ)*x.m0m := rfl
theorem smul_s (n : ℕ) (x : RepO2) : (n • x).mspin = (n : ℤ) • x.mspin := rfl

theorem ofNat_mul_s (n : ℕ) [n.AtLeastTwo] (x : RepO2) :
    ((OfNat.ofNat n : RepO2) * x).mspin = (n : ℤ) • x.mspin := by
  change ((n : RepO2) * x).mspin = _
  rw [← nsmul_eq_mul]
  rfl

theorem mspin_mul_3 (x : RepO2) : (3 * x).mspin = (3 : ℤ) • x.mspin :=
  ofNat_mul_s 3 x
theorem mspin_mul_4 (x : RepO2) : (4 * x).mspin = (4 : ℤ) • x.mspin :=
  ofNat_mul_s 4 x
theorem mspin_mul_6 (x : RepO2) : (6 * x).mspin = (6 : ℤ) • x.mspin :=
  ofNat_mul_s 6 x
theorem mspin_mul_9 (x : RepO2) : (9 * x).mspin = (9 : ℤ) • x.mspin :=
  ofNat_mul_s 9 x
theorem mspin_mul_10 (x : RepO2) : (10 * x).mspin = (10 : ℤ) • x.mspin :=
  ofNat_mul_s 10 x
theorem mspin_mul_15 (x : RepO2) : (15 * x).mspin = (15 : ℤ) • x.mspin :=
  ofNat_mul_s 15 x
theorem mspin_mul_16 (x : RepO2) : (16 * x).mspin = (16 : ℤ) • x.mspin :=
  ofNat_mul_s 16 x
theorem mspin_mul_18 (x : RepO2) : (18 * x).mspin = (18 : ℤ) • x.mspin :=
  ofNat_mul_s 18 x
theorem mspin_mul_20 (x : RepO2) : (20 * x).mspin = (20 : ℤ) • x.mspin :=
  ofNat_mul_s 20 x
theorem mspin_mul_35 (x : RepO2) : (35 * x).mspin = (35 : ℤ) • x.mspin :=
  ofNat_mul_s 35 x
theorem mspin_mul_42 (x : RepO2) : (42 * x).mspin = (42 : ℤ) • x.mspin :=
  ofNat_mul_s 42 x
theorem mspin_mul_43 (x : RepO2) : (43 * x).mspin = (43 : ℤ) • x.mspin :=
  ofNat_mul_s 43 x
theorem mspin_mul_52 (x : RepO2) : (52 * x).mspin = (52 : ℤ) • x.mspin :=
  ofNat_mul_s 52 x
theorem mspin_mul_68 (x : RepO2) : (68 * x).mspin = (68 : ℤ) • x.mspin :=
  ofNat_mul_s 68 x
theorem mspin_mul_80 (x : RepO2) : (80 * x).mspin = (80 : ℤ) • x.mspin :=
  ofNat_mul_s 80 x

theorem power (l : ℕ) (s : Bool) (n : ℕ) :
    (resO3ToO2 l s)^n = explicitDecomp (List.replicate n (l,s)) := by
  have h := (general (List.replicate n (l,s))).2.1
  simpa using h


end OMA.P_mo_479612
open OMA.P_mo_479612

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_mo_479612.main := by
  refine ⟨general, ?_⟩
  repeat' apply And.intro
  all_goals rw [power]
  all_goals first
    | (apply hext <;> try (simp only [explicitDecomp, List.map_replicate, List.sum_replicate, List.prod_replicate, add_p, add_m, ← nsmul_eq_mul, smul_p, smul_m, rep0p, rep0m, repSpin]; decide))
    | (simp only [explicitDecomp, List.map_replicate, List.prod_replicate]; decide)
  all_goals
    ext n
    simp only [explicitDecomp, List.map_replicate, List.sum_replicate, add_s, mspin_mul_3, mspin_mul_4, mspin_mul_6, mspin_mul_9, mspin_mul_10, mspin_mul_15, mspin_mul_16, mspin_mul_18, mspin_mul_20, mspin_mul_35, mspin_mul_42, mspin_mul_43, mspin_mul_52, mspin_mul_68, mspin_mul_80, one_mul,
      ← nsmul_eq_mul, smul_s, rep0p, rep0m, repSpin, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul, Finsupp.finsetSum_apply,
      Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range]
    by_cases hn : n < 8
    · interval_cases n <;> decide
    · have h0 : 0 ≠ n := by omega
      have h1 : 1 ≠ n := by omega
      have h2 : 2 ≠ n := by omega
      have h3 : 3 ≠ n := by omega
      have h4 : 4 ≠ n := by omega
      have h5 : 5 ≠ n := by omega
      have h6 : 6 ≠ n := by omega
      have h7 : 7 ≠ n := by omega
      have h3' : ¬ n < 3 := by omega
      have h4' : ¬ n < 4 := by omega
      have h6' : ¬ n < 6 := by omega
      norm_num [h0,h1,h2,h3,h4,h5,h6,h7,h3',h4',h6',hn]
