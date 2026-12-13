import OMAStatements.S_mo_242645
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

open OMA.S_mo_242645

namespace OMA.P_mo_242645

def weighted {ι K : Type} [DecidableEq ι] [Zero K] (e : Equiv.Perm ι)
    (w : ι → K) : Matrix ι ι K :=
  Matrix.of fun i j => if j = e i then w i else 0

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

lemma left_entry (e : Equiv.Perm ι) (w : ι → K) (A : Matrix ι ι K) (i j : ι) :
    (weighted e w * A) i j = w i * A (e i) j := by
  simp [Matrix.mul_apply, weighted, ite_mul]

lemma right_entry (e : Equiv.Perm ι) (w : ι → K) (A : Matrix ι ι K) (i j : ι) :
    (A * weighted e.symm (fun k => (w (e.symm k))⁻¹)) i j =
      A i (e j) * (w j)⁻¹ := by
  have h (k : ι) : j = e.symm k ↔ k = e j := by
    constructor
    · intro h
      rw [h, e.apply_symm_apply]
    · rintro rfl
      rw [e.symm_apply_apply]
  simp [Matrix.mul_apply, weighted, h, mul_ite]

lemma weighted_pow (p : K) (m : ℕ) :
    let e := finRotate (m + 1)
    let w : Fin (m + 1) → K := fun i => if i = Fin.last m then p else 1
    weighted e w ^ (m + 1) = p • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) := by
  intro e w
  have entry (t : ℕ) (ht : t ≤ m + 1) (i j : Fin (m + 1)) :
      (weighted e w ^ t) i j =
        if j.val = (if i.val + t < m + 1 then i.val + t else i.val + t - (m + 1))
        then (if i.val + t < m + 1 then 1 else p) else 0 := by
    induction t generalizing i with
    | zero =>
      have h : j.val = i.val ↔ i = j := by
        rw [eq_comm, Fin.val_inj]
      simp [Matrix.one_apply, i.isLt, h]
    | succ t ih =>
      rw [pow_succ', left_entry, ih (by omega)]
      by_cases hi : i = Fin.last m
      · subst i
        have ht' : t < m + 1 := by omega
        have hsum : m + (t + 1) - (m + 1) = t := by omega
        have hwrap : ¬ m + (t + 1) < m + 1 := by omega
        rcases eq_or_ne j.val t with hj | hj <;>
          simp [e, w, finRotate_last, hsum, hwrap, ht', hj]
      · have he : (e i).val = i.val + 1 := coe_finRotate_of_ne_last hi
        have hadd : i.val + 1 + t = i.val + (t + 1) := by omega
        simp [w, hi, he, hadd]
  ext i j
  have hwrap : ¬ i.val + (m + 1) < m + 1 := by omega
  have h : j.val = i.val ↔ i = j := by rw [eq_comm, Fin.val_inj]
  rw [entry _ le_rfl, if_neg hwrap, Nat.add_sub_cancel]
  change _ = p * (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) i j
  simp only [h, Matrix.one_apply]
  split <;> simp

def admissible {m : ℕ} (O : Subring K) (p : K)
    (A : Matrix (Fin m) (Fin m) K) : Prop :=
  (∀ i j, A i j ∈ O) ∧ (∀ i j, j < i → ∃ r ∈ O, A i j = p * r)

lemma rotate_admissible (O : Subring K) (p : K) (hp : p ∈ O) (hp0 : p ≠ 0)
    (m : ℕ) {A : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hA : admissible O p A) :
    let e := finRotate (m + 1)
    let w : Fin (m + 1) → K := fun i => if i = Fin.last m then p else 1
    admissible O p (weighted e w * A * weighted e.symm (fun k => (w (e.symm k))⁻¹)) := by
  intro e w
  have entry (i j : Fin (m + 1)) :
      ((weighted e w * A) * weighted e.symm (fun k => (w (e.symm k))⁻¹)) i j =
        w i * A (e i) (e j) * (w j)⁻¹ := by rw [right_entry, left_entry]
  have same (i j : Fin (m + 1)) (h : i = Fin.last m ↔ j = Fin.last m) :
      w i * A (e i) (e j) * (w j)⁻¹ = A (e i) (e j) := by
    by_cases hi : i = Fin.last m
    · simp [w, hi, h.mp hi, mul_right_comm p, hp0]
    · have hj : j ≠ Fin.last m := fun hj => hi (h.mpr hj)
      simp [w, hi, hj]
  have strip (i j : Fin (m + 1)) (hi : i ≠ Fin.last m) (hj : j = Fin.last m) :
      w i * A (e i) (e j) * (w j)⁻¹ ∈ O := by
    have he : (e i).val = i.val + 1 := coe_finRotate_of_ne_last hi
    have hz : (e j).val = 0 := by simp [e, hj, finRotate_last]
    obtain ⟨r, hr, hrA⟩ := hA.2 (e i) (e j) (by rw [Fin.lt_def, he, hz]; omega)
    rw [hrA, show w i = 1 from if_neg hi, show w j = p from if_pos hj,
      one_mul, mul_right_comm p r p⁻¹, mul_inv_cancel₀ hp0, one_mul]
    exact hr
  constructor
  · intro i j
    rw [entry]
    by_cases hi : i = Fin.last m <;> by_cases hj : j = Fin.last m
    · rw [same i j (by simp [hi, hj])]
      exact hA.1 _ _
    · simpa [w, hi, hj] using O.mul_mem hp (hA.1 (e i) (e j))
    · exact strip i j hi hj
    · rw [same i j (by simp [hi, hj])]
      exact hA.1 _ _
  · intro i j hij
    rw [entry]
    have hj : j ≠ Fin.last m := by
      intro h
      have hle := i.le_last
      rw [h] at hij
      exact (not_lt_of_ge hle) hij
    by_cases hi : i = Fin.last m
    · exact ⟨A (e i) (e j), hA.1 _ _, by simp [w, hi, hj]⟩
    · have hei : (e i).val = i.val + 1 := coe_finRotate_of_ne_last hi
      have hej : (e j).val = j.val + 1 := coe_finRotate_of_ne_last hj
      rw [same i j (by simp [hi, hj])]
      exact hA.2 _ _ (by rw [Fin.lt_def, hei, hej]; exact Nat.add_lt_add_right hij 1)

end OMA.P_mo_242645

open OMA.P_mo_242645

theorem OMA.solution : type_of% @OMA.S_mo_242645.main := by
  intro K _ O p hp hp0 hpInv n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let e := finRotate (m + 1)
  let w : Fin (m + 1) → K := fun i => if i = Fin.last m then p else 1
  have hw (i : Fin (m + 1)) : w i ≠ 0 := by simp only [w]; split <;> simp [hp0]
  let P : Matrix.GeneralLinearGroup (Fin (m + 1)) K :=
    ⟨weighted e w, weighted e.symm (fun k => (w (e.symm k))⁻¹), by
      ext i j
      rw [left_entry]
      simp only [weighted, Matrix.of_apply, e.symm_apply_apply, Matrix.one_apply]
      by_cases h : i = j <;> simp [h, eq_comm, mul_inv_cancel₀ (hw _)],
    by
      ext i j
      rw [left_entry]
      have h (i j : Fin (m + 1)) : j = e (e.symm i) ↔ i = j := by
        rw [e.apply_symm_apply, eq_comm]
      simp only [weighted, Matrix.of_apply, h, Matrix.one_apply]
      split <;> simp [hw]⟩
  refine ⟨P, weighted_pow p m, ?_, ?_⟩
  · intro A hA
    change admissible O p A.1 ∧ admissible O p A⁻¹.1 at hA
    change admissible O p (P * A * P⁻¹).1 ∧ admissible O p (P * A * P⁻¹)⁻¹.1
    constructor
    · exact rotate_admissible O p hp hp0 m hA.1
    · rw [mul_inv_rev, inv_inv, mul_inv_rev, ← mul_assoc]
      exact rotate_admissible O p hp hp0 m hA.2
  · intro c A hA heq
    change admissible O p A.1 ∧ admissible O p A⁻¹.1 at hA
    have h0 : (0 : Fin (m + 1)) ≠ Fin.last m := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      omega
    have hw0 : w 0 = 1 := if_neg h0
    have hlt : (0 : Fin (m + 1)) < e 0 := (lt_finRotate_iff_ne_last _).2 h0
    have hscaled : c • P.1 = weighted e (fun i => c * w i) := by
      ext i j
      change c * (if j = e i then w i else 0) = if j = e i then c * w i else 0
      split <;> simp
    have hc : c ∈ O := by
      have hc' := hA.1.1 0 (e 0)
      rw [← heq, hscaled] at hc'
      simpa [weighted, hw0] using hc'
    obtain ⟨r, hr, hrA⟩ := hA.2.2 (e 0) 0 hlt
    have prod := congrArg (fun B : Matrix (Fin (m + 1)) (Fin (m + 1)) K => B 0 0) A.val_inv
    change (A.1 * A⁻¹.1) 0 0 = _ at prod
    rw [← heq, hscaled, left_entry, hw0, mul_one, hrA, Matrix.one_apply_eq] at prod
    have hm : c * r * p = 1 := by rw [mul_right_comm c, mul_assoc, prod]
    have hinv : c * r = p⁻¹ := calc
      c * r = (c * r * p) * p⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hp0, mul_one]
      _ = p⁻¹ := by rw [hm, one_mul]
    exact hpInv (hinv ▸ O.mul_mem hc hr)
