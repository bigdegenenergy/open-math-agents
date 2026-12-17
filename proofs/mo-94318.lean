import OMAStatements.S_mo_94318
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic

open OMA.S_mo_94318
open scoped BigOperators

namespace OMA.P_mo_94318

lemma sum_eq (d : ℕ) (f : Fin d → ℤ) : sumFin d f = ∑ i, f i := by
  induction d with
  | zero => simp [sumFin]
  | succ d ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl

lemma ray_zero (s n : ℕ) (k : Fin (s+1)) :
    rayVec (s+1) n 0 k = if k.val = s then -1 else 0 := by simp [rayVec]

lemma ray_last (s n : ℕ) (k : Fin (s+1)) :
    rayVec (s+1) n (Fin.last (s+1)) k = if k.val = s then (n : ℤ) else -1 := by
  simp [rayVec]

lemma ray_middle (s n : ℕ) (i : Fin s) (k : Fin (s+1)) :
    rayVec (s+1) n i.castSucc.succ k = if k.val = i.val then 1 else 0 := by
  simp [rayVec, Nat.ne_of_lt i.isLt]

lemma combo (s n : ℕ) (c : Fin (s+2) → ℤ) (k : Fin (s+1)) :
    sumFin (s+2) (fun j => c j * rayVec (s+1) n j k) =
      if k.val = s then (n : ℤ) * c (Fin.last (s+1)) - c 0
      else c k.succ - c (Fin.last (s+1)) := by
  rw [sum_eq, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  change c 0 * rayVec (s+1) n 0 k + ((∑ i : Fin s, c i.castSucc.succ *
    rayVec (s+1) n i.castSucc.succ k) + c (Fin.last (s+1)) * rayVec (s+1) n (Fin.last (s+1)) k) = _
  by_cases hk : k.val = s
  · simp [ray_zero, ray_middle, ray_last, hk, fun i : Fin s => Nat.ne_of_gt i.isLt] <;> ring
  · let t : Fin s := ⟨k.val, by omega⟩
    have hi (i : Fin s) : k.val = i.val ↔ i = t := by
      rw [Fin.ext_iff]; exact eq_comm
    have ht : t.castSucc = k := Fin.ext rfl
    simp [ray_zero, ray_middle, ray_last, hk, hi, mul_ite, ht, sub_eq_add_neg]

lemma dot_zero (s n : ℕ) (u : Fin (s+1) → ℤ) :
    dotInt u (rayVec (s+1) n 0) = -u (Fin.last s) := by
  rw [dotInt, sum_eq, Fin.sum_univ_castSucc]
  have h (i : Fin s) : i.val ≠ s := Nat.ne_of_lt i.isLt
  simp [ray_zero, h]

lemma dot_last (s n : ℕ) (u : Fin (s+1) → ℤ) :
    dotInt u (rayVec (s+1) n (Fin.last (s+1))) =
      u (Fin.last s) * n - ∑ i : Fin s, u i.castSucc := by
  rw [dotInt, sum_eq, Fin.sum_univ_castSucc]
  have h (i : Fin s) : i.val ≠ s := Nat.ne_of_lt i.isLt
  simp [ray_last, h, Finset.sum_neg_distrib]; ring

lemma dot_middle (s n : ℕ) (u : Fin (s+1) → ℤ) (i : Fin s) :
    dotInt u (rayVec (s+1) n i.castSucc.succ) = u i.castSucc := by
  rw [dotInt, sum_eq, Fin.sum_univ_castSucc]
  simp [ray_middle, Nat.ne_of_gt i.isLt, mul_ite, ← Fin.ext_iff]

lemma m_zero (s n : ℕ) (k : Fin (s+1)) :
    mCone (s+1) n 0 k = if k.val = s then ((s+1 : ℕ) : ℤ) else (n : ℤ) := by
  simp [mCone]

lemma m_last (s n : ℕ) (k : Fin (s+1)) :
    mCone (s+1) n (Fin.last (s+1)) k = if k.val = s then -1 else 1 := by
  simp [mCone]

lemma m_middle (s n : ℕ) (i : Fin s) (k : Fin (s+1)) :
    mCone (s+1) n i.castSucc.succ k =
      if k.val = s then -1 else if k.val = i.val then 1 - ((n : ℤ) + (s : ℤ) + 1) else 1 := by
  have h : i.val + 1 ≠ s + 1 := by omega
  simp [mCone, h]
  split <;> split <;> simp_all <;> ring

lemma den_zero (s n : ℕ) : coneDenom n (0 : Fin (s+2)) = n := by simp [coneDenom]
lemma den_last (s n : ℕ) : coneDenom n (Fin.last (s+1)) = 1 := by simp [coneDenom]
lemma den_middle (s n : ℕ) (i : Fin s) : coneDenom n i.castSucc.succ = 1 := by simp [coneDenom]

lemma convex (s n : ℕ) (hn : 1 ≤ n) (i : Fin (s+2)) :
    (∀ j, j ≠ i → dotInt (mCone (s+1) n i) (rayVec (s+1) n j) = coneDenom n i) ∧
    dotInt (mCone (s+1) n i) (rayVec (s+1) n i) < coneDenom n i := by
  have h (j : Fin s) : j.val ≠ s := Nat.ne_of_lt j.isLt
  have sum_mid (a : Fin s) :
      (∑ j : Fin s, mCone (s+1) n a.castSucc.succ j.castSucc) = (s : ℤ) - ((n : ℤ) + s + 1) := by
    have he (j : Fin s) : mCone (s+1) n a.castSucc.succ j.castSucc =
        1 - (if j = a then (n : ℤ) + s + 1 else 0) := by
      simp only [m_middle, Fin.val_castSucc, if_neg (h _), ← Fin.ext_iff]
      split <;> simp_all
    simp [he, Finset.sum_sub_distrib]
  have do_last (j : Fin (s+2)) :
      dotInt (mCone (s+1) n j) (rayVec (s+1) n (Fin.last (s+1))) =
        (mCone (s+1) n j (Fin.last s)) * n - ∑ t : Fin s, mCone (s+1) n j t.castSucc :=
    dot_last s n _
  refine Fin.cases ?_ (fun a => Fin.lastCases ?_ (fun a => ?_) a) i
  · constructor
    · intro j hj
      refine Fin.cases (fun z => (z rfl).elim) (fun b _ => Fin.lastCases ?_ (fun b => ?_) b) j hj
      · change dotInt _ (rayVec (s+1) n (Fin.last (s+1))) = _
        simp [do_last, m_zero, h, den_zero]; ring
      · simp [dot_middle, m_zero, h, den_zero]
    · simp [dot_zero, m_zero, den_zero]; omega
  · change (_ ∧ dotInt (mCone (s+1) n (Fin.last (s+1))) (rayVec (s+1) n (Fin.last (s+1))) < _)
    constructor
    · intro j hj
      refine Fin.cases ?_ (fun b z => Fin.lastCases (fun hz => (hz rfl).elim) (fun b _ => ?_) b z) j hj
      · intro _; simp [dot_zero, m_last, den_last]
      · simp [dot_middle, m_last, den_last, h]
    · simp [do_last, m_last, den_last, h]; omega
  · constructor
    · intro j hj
      refine Fin.cases ?_ (fun b z => Fin.lastCases (fun _ => ?_) (fun b hz => ?_) b z) j hj
      · intro _; simp [dot_zero, m_middle, den_middle]
      · change dotInt _ (rayVec (s+1) n (Fin.last (s+1))) = _
        simp [do_last, m_middle s n a (Fin.last s), sum_mid, den_middle]; ring
      · have hab : b.val ≠ a.val := fun eq => hz (Fin.ext (by simp [eq]))
        simp [dot_middle, m_middle, den_middle, h, hab]
    · simp [dot_middle, m_middle, den_middle, h]; omega

lemma relation (s n : ℕ) (k : Fin (s+1)) :
    sumFin (s+1) (fun j => rayVec (s+1) n j.succ k) =
      if k.val = s then (n : ℤ) else 0 := by
  have hc := combo s n (fun j => if j.val = 0 then 0 else 1) k
  rw [sum_eq, Fin.sum_univ_succ] at hc
  simp at hc
  rw [sum_eq]
  simpa using hc

lemma span_smooth (s n : ℕ) (i : Fin (s+2)) (hi : i.val ≠ 0) (w : Fin (s+1) → ℤ) :
    InConeZSpan (s+1) n i w := by
  let a : ℤ := if h : i.val = s+1 then 0 else -w ⟨i.val-1, by omega⟩
  let c : Fin (s+2) → ℤ := fun j => if hj : j.val = 0 then (n : ℤ)*a - w (Fin.last s)
    else if hj' : j.val = s+1 then a else w ⟨j.val-1, by omega⟩ + a
  refine ⟨c, ?_, fun k => ?_⟩
  · have h0 : i ≠ 0 := fun he => hi (by simp [he])
    by_cases h : i.val = s+1 <;> simp [c, a, hi, h, h0]
  · rw [combo]
    by_cases h : k.val = s
    · have hk : k = Fin.last s := Fin.ext h
      simp [c, h, hk]
    · have hk : k.succ.val ≠ s+1 := by simp; omega
      simp [c, h, hk]

lemma blowup (s n : ℕ) (hn : 2 ≤ n) :
    ¬ InConeZSpan (s+1) n 0 (blowupRay (s+1)) := by
  rintro ⟨c, hc, h⟩
  specialize h (Fin.last s)
  rw [combo] at h
  simp [hc, blowupRay] at h
  have h' : (2 : ℤ) ≤ n := by omega
  by_cases hneg : c (Fin.last (s+1)) ≤ 0
  · nlinarith
  · have : 1 ≤ c (Fin.last (s+1)) := by omega
    nlinarith

lemma discr (s n : ℕ) (w : Fin (s+1) → ℤ) :
    scaledLogDiscrep (s+1) n w =
      (n : ℤ) * (∑ k : Fin s, w k.castSucc) + (s+1 : ℕ) * w (Fin.last s) := by
  have h (k : Fin s) : k.val ≠ s := Nat.ne_of_lt k.isLt
  rw [scaledLogDiscrep, dotInt, sum_eq, Fin.sum_univ_castSucc, Finset.mul_sum]
  simp [m_zero, h]

lemma blowup_discr (s n : ℕ) :
    InSigma0 (s+1) n (blowupRay (s+1)) ∧ NonZeroVec (blowupRay (s+1)) ∧
    scaledLogDiscrep (s+1) n (blowupRay (s+1)) = (s+1 : ℕ) := by
  have h (k : Fin s) : k.val ≠ s := Nat.ne_of_lt k.isLt
  refine ⟨⟨?_, ?_⟩, ⟨Fin.last s, by simp [blowupRay]⟩, ?_⟩
  · intro k hk; simp [blowupRay, hk]
  · intro k l hk hl
    have hne : k.val + 1 ≠ s+1 := by omega
    simp [blowupRay, show k.val ≠ s by omega, hl]
  · simp [discr, blowupRay, h]

lemma discr_bound (s n : ℕ) (hn : 1 ≤ n) (w : Fin (s+1) → ℤ)
    (hw : InSigma0 (s+1) n w) (hz : NonZeroVec w) :
    min (n : ℤ) (s+1 : ℕ) ≤ scaledLogDiscrep (s+1) n w ∧ 0 < scaledLogDiscrep (s+1) n w := by
  let q := w (Fin.last s) / (n : ℤ)
  let r := w (Fin.last s) % (n : ℤ)
  have hn' : (0 : ℤ) < n := by omega
  have hqr : r + (n : ℤ)*q = w (Fin.last s) := Int.emod_add_mul_ediv _ _
  have hr : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hn')
  have hlt : r < n := Int.emod_lt_of_pos _ hn'
  have hq : 0 ≤ q := Int.ediv_nonneg (hw.1 (Fin.last s) rfl) hn'.le
  have hi (k : Fin s) : 0 ≤ w k.castSucc + q := by
    have hk := hw.2 k.castSucc (Fin.last s) (by simpa using Nat.succ_lt_succ k.isLt) rfl
    change 0 ≤ (n : ℤ) * w k.castSucc + w (Fin.last s) at hk
    by_contra! h
    have h' : (n : ℤ) * (w k.castSucc + q) ≤ -(n : ℤ) := by
      simpa using mul_le_mul_of_nonneg_left (show w k.castSucc + q ≤ -1 by omega) hn'.le
    have he : (n : ℤ) * (w k.castSucc + q) = (n : ℤ) * w k.castSucc + (n : ℤ)*q := mul_add .. 
    linarith only [h', hk, hqr, hlt, he]
  let t := ∑ k : Fin s, (w k.castSucc + q)
  have hsplit : scaledLogDiscrep (s+1) n w = (n : ℤ)*t + (s+1 : ℕ)*r + (n : ℤ)*q := by
    rw [discr]
    simp [t, Finset.sum_add_distrib, nsmul_eq_mul]
    push_cast
    linear_combination -((s : ℤ) + 1)*hqr
  have ht : 0 ≤ t := Finset.sum_nonneg (fun k _ => hi k)
  have hb : 0 < t + r + q := by
    by_contra! he
    have hq0 : q = 0 := by omega
    have hr0 : r = 0 := by omega
    obtain ⟨k, hk⟩ := hz
    apply hk
    refine Fin.lastCases ?_ (fun j => ?_) k
    · linarith only [hqr, hq0, hr0, show (n : ℤ) * q = 0 by simp [hq0]]
    · have hj := Finset.single_le_sum (f := fun j : Fin s => w j.castSucc + q)
          (fun j _ => hi j) (Finset.mem_univ j)
      have hj' := hi j
      change w j.castSucc + q ≤ t at hj
      omega
  rw [hsplit]
  have hm : 0 < min (n : ℤ) ((s+1 : ℕ) : ℤ) := lt_min hn' (by omega)
  have hbound : min (n : ℤ) ((s+1 : ℕ) : ℤ) ≤ (n : ℤ)*t + ((s+1 : ℕ) : ℤ)*r + (n : ℤ)*q := by
    calc
      _ ≤ min (n : ℤ) ((s+1 : ℕ) : ℤ) * (t + r + q) := by
        simpa using mul_le_mul_of_nonneg_left (show 1 ≤ t + r + q by omega) hm.le
      _ ≤ _ := by
        rw [mul_add, mul_add]
        gcongr <;> first | exact min_le_left _ _ | exact min_le_right _ _
  exact ⟨hbound, hm.trans_le hbound⟩

abbrev domRing {R : Type} (D : CharZeroDomain R) : CommRing R :=
  letI : Add R := ⟨D.add⟩
  letI : Mul R := ⟨D.mul⟩
  letI : Neg R := ⟨D.neg⟩
  letI : Zero R := ⟨D.zero⟩
  letI : One R := ⟨D.one⟩
  CommRing.ofMinimalAxioms D.add_assoc D.zero_add
    (fun a => (D.add_comm _ _).trans (D.add_neg a)) D.mul_assoc D.mul_comm D.one_mul D.mul_add

lemma list_nodup {R : Type} (L : List R) (h : OMA.S_mo_94318.NoDup L) : L.Nodup := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    exact List.nodup_cons.mpr ⟨fun hm => h.1 x hm rfl, ih h.2⟩

lemma root_bound {R : Type} [CommRing R] [IsDomain R] [DecidableEq R]
    (d n : ℕ) (hn : 0 < n) (L : List (Fin d → R)) (hL : L.Nodup)
    (c : Fin d → R) (hc : ∀ j, c j ≠ 0) (a : R)
    (h : ∀ x ∈ L, ∀ j, x j = 0 ∨ a + c j * x j ^ n = 0) :
    L.length ≤ (n+1)^d := by
  classical
  let p := fun j => Polynomial.C (c j) * (Polynomial.X : Polynomial R)^n + Polynomial.C a
  let S := fun j => insert 0 (p j).roots.toFinset
  have hp (j) : p j ≠ 0 := by
    intro he
    have hz := congrArg (fun q : Polynomial R => q.coeff n) he
    exact hc j (by simpa [p, Polynomial.coeff_C_of_ne_zero (Nat.ne_of_gt hn)] using hz)
  have hs (j) : (S j).card ≤ n+1 := by
    have hd : (p j).natDegree ≤ n :=
      (Polynomial.natDegree_add_le _ _).trans <| max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)) (by simp)
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hd)))
  rw [← List.toFinset_card_of_nodup hL]
  refine (Finset.card_le_card (t := Fintype.piFinset S) ?_).trans ?_
  · intro x hx
    apply Fintype.mem_piFinset.mpr
    intro j
    rcases h x (List.mem_toFinset.mp hx) j with hx | hx
    · simp [S, hx]
    · apply Finset.mem_insert_of_mem
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots (hp j)).mpr
      simpa [Polynomial.IsRoot, p, add_comm] using hx
  · rw [Fintype.card_piFinset]
    simpa using Finset.prod_le_prod' (s := Finset.univ) (fun j _ => hs j)

lemma domain_int : Nonempty (CharZeroDomain ℤ) := by
  refine ⟨⟨0, 1, (·+·), Neg.neg, (·*·), inferInstance, add_assoc, add_comm, zero_add,
    add_neg_cancel, mul_assoc, mul_comm, one_mul, mul_add, fun _ _ => mul_eq_zero.mp, ?_⟩⟩
  have h (k : ℕ) : domNatCast (0 : ℤ) 1 (·+·) k = k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [domNatCast, ih]; rfl
  intro k hk
  simpa [h] using hk

lemma domain_part {R : Type} (D : CharZeroDomain R) (d n : ℕ) (hd : 2 ≤ d) (hn : d < n) :
    (∀ x : Fin d → R, IsProjSing D d n x D.zero → ∀ j : Fin d, x j = D.zero) ∧
    IsAffineSing D d n (fun _ => D.zero) ∧
    (∀ L : List (Fin d → R),
      OMA.S_mo_94318.NoDup L → (∀ x ∈ L, IsAffineSing D d n x) → L.length ≤ (n + 1) ^ d) ∧
    ((d = 2 → d - 1 < 2) ∧ (3 ≤ d → 2 ≤ d - 1)) ∧
    (d = 3 → fermatG D 3 (witness3 D) = D.zero ∧ weightedH D 3 n (witness3 D) ≠ D.zero) := by
  letI : CommRing R := domRing D
  letI : DecidableEq R := D.decEq
  have cast_eq (k : ℕ) : domNatCast D.zero D.one D.add k = (k : R) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [domNatCast, ih, Nat.cast_succ]; rfl
  have cast_ne (k : ℕ) (hk : k ≠ 0) : (k : R) ≠ 0 := cast_eq k ▸ D.natCast_ne_zero k hk
  letI : Nontrivial R := ⟨⟨1, 0, by simpa using cast_ne 1 (by decide)⟩⟩
  letI : NoZeroDivisors R := ⟨fun h => D.mul_eq_zero _ _ h⟩
  letI : IsDomain R := NoZeroDivisors.to_isDomain R
  have pow_eq (x : R) (m : ℕ) : domPow D.one D.mul x m = x^m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [domPow, ih, pow_succ]; rfl
  have sum_dom (m : ℕ) (f : Fin m → R) : domSumFin D.zero D.add m f = ∑ j, f j := by
    induction m with
    | zero => simp [domSumFin]; rfl
    | succ m ih => rw [domSumFin, ih, Fin.sum_univ_castSucc]; rfl
  have px (x : Fin d → R) (y : R) (j : Fin d) :
      partialX D d n x y j =
        (d : R)*y*(x j)^(d-1) + (((d+n)*(j.val+1) : ℕ) : R)*(x j)^(d+n-1) := by
    simp only [partialX, cast_eq, pow_eq]; rfl
  have hg (m : ℕ) (x : Fin m → R) : fermatG D m x = ∑ j, (x j)^m := by
    simp only [fermatG, sum_dom, pow_eq]
  have hh (m : ℕ) (x : Fin m → R) :
      weightedH D m n x = ∑ j : Fin m, ((j.val+1 : ℕ) : R)*(x j)^(m+n) := by
    simp only [weightedH, sum_dom, cast_eq, pow_eq]; rfl
  have hc (j : Fin d) : (((d+n)*(j.val+1) : ℕ) : R) ≠ 0 :=
    cast_ne _ (Nat.mul_ne_zero (by omega) (by omega))
  have hd' : d-1 ≠ 0 := by omega
  have hn' : d+n-1 ≠ 0 := by omega
  change (∀ x, IsProjSing D d n x (0 : R) → ∀ j, x j = 0) ∧
    IsAffineSing D d n (fun _ => (0 : R)) ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ⟨by omega, by omega⟩, ?_⟩
  · intro x hx j
    have h := hx.2.2 j
    rw [px] at h
    change _ = (0 : R) at h
    have hp : (((d+n)*(j.val+1) : ℕ) : R)*(x j)^(d+n-1) = 0 := by
      simpa only [mul_zero, zero_mul, zero_add] using h
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hp).resolve_left (hc j))
  · refine ⟨?_, fun j => ?_⟩
    · unfold antiCanF
      rw [hg, hh]
      change (1 : R) * (∑ j : Fin d, (0 : R)^d) +
        (∑ j : Fin d, ((j.val+1 : ℕ) : R)*(0 : R)^(d+n)) = 0
      simp [zero_pow (show d ≠ 0 by omega), zero_pow (show d+n ≠ 0 by omega)]
    · rw [px]
      change (d : R)*1*(0 : R)^(d-1) + (((d+n)*(j.val+1) : ℕ) : R)*(0 : R)^(d+n-1) = 0
      simp [zero_pow hd', zero_pow hn']
  · intro L hL hx
    refine root_bound d n (by omega) L (list_nodup L hL) _ hc (d : R) ?_
    intro x hm j
    have h := (hx x hm).2 j
    rw [px, show d+n-1 = (d-1)+n by omega, pow_add] at h
    change (d : R)*1*(x j)^(d-1) + _ = 0 at h
    rw [mul_one, mul_comm (d : R) ((x j)^(d-1)), mul_comm _ ((x j)^(d-1) * (x j)^n), mul_assoc, ← mul_add,
      mul_comm ((x j)^n)] at h
    exact (mul_eq_zero.mp h).imp (fun hz => eq_zero_of_pow_eq_zero hz) id
  · intro _
    have hw : witness3 D 0 = (1 : R) ∧ witness3 D 1 = (-1 : R) ∧ witness3 D 2 = (0 : R) :=
      ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hg]
      change (∑ j, (witness3 D j)^3) = (0 : R)
      simp [Fin.sum_univ_three, hw.1, hw.2.1, hw.2.2] <;> ring
    · rw [hh]
      change (∑ j : Fin 3, ((j.val+1 : ℕ) : R)*(witness3 D j)^(3+n)) ≠ (0 : R)
      have h3 : (3 : R) ≠ 0 := by simpa using cast_ne 3 (by decide)
      have h1 : (1 : R) - 2 ≠ 0 := by rw [show (1 : R) - 2 = -1 by ring]; simp
      simp only [Fin.sum_univ_three, hw.1, hw.2.1, hw.2.2, one_pow,
        zero_pow (show 3+n ≠ 0 by omega), mul_zero, add_zero]
      rw [show (0 : Fin 3).val + 1 = 1 by decide, show (1 : Fin 3).val + 1 = 2 by decide,
        Nat.cast_one, Nat.cast_ofNat]
      rcases neg_one_pow_eq_or R (3+n) with h | h
      · rwa [h, mul_one, mul_one, show (1 : R) + 2 = 3 by ring]
      · rwa [h, mul_one, mul_neg_one, ← sub_eq_add_neg]

end OMA.P_mo_94318

open OMA.P_mo_94318

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_94318.main := by
  refine ⟨?_, ?_, ?_, ⟨domain_int, fun _ => domain_part⟩⟩
  · rintro (_ | s) n hd hn
    · omega
    refine ⟨fun k => ?_, convex s n hn, span_smooth s n, fun h => ⟨fun k => ?_, blowup s n h⟩⟩
    · change (n : ℤ) * rayVec (s+1) n 0 k + sumFin (s+1) (fun j => rayVec (s+1) n j.succ k) = 0
      rw [ray_zero, relation]
      split <;> simp_all
    · change (n : ℤ) * blowupRay (s+1) k = sumFin (s+1) (fun j => rayVec (s+1) n j.succ k)
      rw [relation]
      simp [blowupRay, mul_ite]
  · rintro (_ | s) n hd hn
    · omega
    have hb := blowup_discr s n
    refine ⟨discr_bound s n hn, hb, ⟨fun h => ?_, fun h w hw hz => ?_⟩⟩
    · specialize h _ hb.1 hb.2.1
      rw [hb.2.2] at h
      change (n : ℤ) ≤ ((s+1 : ℕ) : ℤ) at h
      exact_mod_cast h
    · change (n : ℤ) ≤ _
      exact (le_min le_rfl (by exact_mod_cast h)).trans (discr_bound s n hn w hw hz).1
  · rintro (_ | s) n hd hn
    · omega
    refine ⟨fun a m hm => ?_, ?_⟩
    · unfold weightedDeg at hm
      have h : m ≤ 1 := by nlinarith
      interval_cases m <;> simp_all <;> omega
    · change scaledLogDiscrep (s+1) n (blowupRay (s+1)) - (n : ℤ) - ((s+1 : ℕ) : ℤ) = -(n : ℤ)
      rw [(blowup_discr s n).2.2]; ring
