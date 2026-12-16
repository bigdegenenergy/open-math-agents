import OMAReductions.R_mo_499945_R2
import Mathlib

/-!
Credit: @bigdegenenergy.
A relation with a nonzero coefficient would have a unique term of largest total degree.
-/

open Polynomial

private lemma pow_degree {d : ℕ} {p : MvPolynomial (Fin d) ℝ} (hp : p ≠ 0) (n : ℕ) :
    (p ^ n).totalDegree = n * p.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero n hp) hp,
      ih, Nat.succ_mul]

private lemma composition_degree {d r : ℕ} (hr : 1 ≤ r) (a : Fin (r + 1) → ℝ)
    (ha : a (Fin.last r) ≠ 0) (p : MvPolynomial (Fin d) ℝ) (hp : p.totalDegree ≠ 0) :
    (aeval p (∑ j : Fin (r + 1), C (a j) * X ^ (j : ℕ))).totalDegree =
      r * p.totalDegree := by
  have hp0 : p ≠ 0 := by
    intro h
    exact hp (by simp [h])
  have hmp : 0 < p.totalDegree := Nat.pos_of_ne_zero hp
  simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X]
  change (∑ j : Fin (r + 1), MvPolynomial.C (a j) * p ^ (j : ℕ)).totalDegree = _
  rw [Fin.sum_univ_castSucc]
  change ((∑ j : Fin r, MvPolynomial.C (a j.castSucc) * p ^ (j : ℕ)) +
    MvPolynomial.C (a (Fin.last r)) * p ^ r).totalDegree = _
  have htop : (MvPolynomial.C (a (Fin.last r)) * p ^ r).totalDegree =
      r * p.totalDegree := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.C_ne_zero.mpr ha)
      (pow_ne_zero r hp0), MvPolynomial.totalDegree_C, zero_add, pow_degree hp0]
  have hlow : (∑ j : Fin r, MvPolynomial.C (a j.castSucc) * p ^ (j : ℕ)).totalDegree ≤
      (r - 1) * p.totalDegree := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    calc
      _ ≤ (MvPolynomial.C (a j.castSucc) : MvPolynomial (Fin d) ℝ).totalDegree +
          (p ^ (j : ℕ)).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ = (j : ℕ) * p.totalDegree := by rw [MvPolynomial.totalDegree_C, zero_add, pow_degree hp0]
      _ ≤ (r - 1) * p.totalDegree := Nat.mul_le_mul_right _ (by have := j.isLt; omega)
  rw [MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt, htop]
  rw [htop]
  exact hlow.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hmp)

private lemma independent_of_positive_distinct_degrees {k d : ℕ}
    (v : Fin k → MvPolynomial (Fin d) ℝ) (hpos : ∀ i, 0 < (v i).totalDegree)
    (hdeg : Function.Injective (fun i => (v i).totalDegree)) : LinearIndependent ℝ v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  by_contra hj
  let s := Finset.univ.filter (fun i => c i ≠ 0)
  have hs : s.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s (fun i => (v i).totalDegree) hs
  let f := fun i => c i • v i
  have hsum : ∑ l ∈ s, f l = 0 := by
    rw [Finset.sum_filter]
    calc
      _ = ∑ l, c l • v l := by
        apply Finset.sum_congr rfl
        intro l _
        by_cases hl : c l = 0 <;> simp [f, hl]
      _ = 0 := hc
  have hv0 : v i ≠ 0 := by
    intro he
    simpa [he] using hpos i
  have hci : c i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hfi : (f i).totalDegree = (v i).totalDegree := by
    change (c i • v i).totalDegree = (v i).totalDegree
    rw [MvPolynomial.smul_eq_C_mul,
      MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.C_ne_zero.mpr hci) hv0,
      MvPolynomial.totalDegree_C, zero_add]
  have hrest : (∑ l ∈ s.erase i, f l).totalDegree ≤ (v i).totalDegree - 1 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro l hl
    obtain ⟨hli, hls⟩ := Finset.mem_erase.mp hl
    have hlt : (v l).totalDegree < (v i).totalDegree :=
      lt_of_le_of_ne (hmax l hls) (fun he => hli (hdeg he))
    exact (MvPolynomial.totalDegree_smul_le (c l) (v l)).trans (by omega)
  have hstrict : (∑ l ∈ s.erase i, f l).totalDegree < (f i).totalDegree := by
    rw [hfi]
    exact hrest.trans_lt (by have := hpos i; omega)
  have he := Finset.sum_erase_add s f hi
  rw [hsum] at he
  have hzero := congrArg MvPolynomial.totalDegree he
  rw [MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt hstrict, hfi,
    MvPolynomial.totalDegree_zero] at hzero
  exact (Nat.ne_of_gt (hpos i)) hzero

theorem OMA.solution : OMA.R_mo_499945_R2.H1 := by
  intro k d r hr a ha p hp hdeg
  let v := fun i => aeval (p i) (∑ j : Fin (r + 1), C (a j) * X ^ (j : ℕ))
  have hv (i : Fin k) : (v i).totalDegree = r * (p i).totalDegree :=
    composition_degree hr a ha (p i) (hp i)
  apply independent_of_positive_distinct_degrees v
  · intro i
    rw [hv]
    exact Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (hp i))
  · intro i j hij
    change (v i).totalDegree = (v j).totalDegree at hij
    rw [hv, hv] at hij
    exact hdeg (Nat.eq_of_mul_eq_mul_left (by omega) hij)
