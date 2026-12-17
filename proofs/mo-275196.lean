import OMAStatements.S_mo_275196
import Mathlib

open OMA.S_mo_275196

namespace OMA.P_mo_275196

theorem finSum_eq {k : Type*} [Field k] (m : ℕ) (f : Fin m → k) : finSum f = ∑ i, f i := by
  induction m with
  | zero => simp [finSum]
  | succ m ih => rw [finSum, ih, Fin.sum_univ_castSucc]

theorem matMul_eq {k : Type*} [Field k] {n : ℕ} (A B : Fin n → Fin n → k) (i j : Fin n) :
    matMul A B i j = ∑ r, A i r * B r j := by
  rw [matMul, finSum_eq]

theorem sum_mul_Y {k : Type*} [Field k] {n : ℕ} (A : Fin n → Fin n → k) (i j : Fin n) :
    (∑ r, A i r * regNilp r j) =
      if h : 0 < j.val then A i ⟨j.val - 1, by have := j.isLt; omega⟩ else 0 := by
  have hjn := j.isLt
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
    · simp only [regNilp]
      rw [if_pos, mul_one]
      show j.val - 1 + 1 = j.val
      omega
    · intro b _ hb
      have hb' : ¬ (b.val + 1 = j.val) := by
        intro e
        apply hb
        exact Fin.ext (show b.val = j.val - 1 by omega)
      simp only [regNilp]
      rw [if_neg hb', mul_zero]
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · apply Finset.sum_eq_zero
    intro r _
    have : ¬ (r.val + 1 = j.val) := by omega
    simp only [regNilp]
    rw [if_neg this, mul_zero]

theorem sum_Y_mul {k : Type*} [Field k] {n : ℕ} (A : Fin n → Fin n → k) (i j : Fin n) :
    (∑ r, regNilp i r * A r j) = if h : i.val + 1 < n then A ⟨i.val + 1, h⟩ j else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.val + 1, h⟩]
    · simp only [regNilp]
      rw [if_pos, one_mul]
      first | rfl | trivial
    · intro b _ hb
      have hb' : ¬ (i.val + 1 = b.val) := fun e => hb (Fin.ext e.symm)
      simp only [regNilp]
      rw [if_neg hb', zero_mul]
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · apply Finset.sum_eq_zero
    intro r _
    have : ¬ (i.val + 1 = r.val) := by have := r.isLt; omega
    simp only [regNilp]
    rw [if_neg this, zero_mul]

theorem toep_iff {k : Type*} [Field k] {n : ℕ} (A : Fin n → Fin n → k) :
    isUpperToeplitz A ↔ ∀ i j : Fin n,
      (if h : 0 < j.val then A i ⟨j.val - 1, by have := j.isLt; omega⟩ else 0) =
      (if h : i.val + 1 < n then A ⟨i.val + 1, h⟩ j else 0) := by
  constructor
  · rintro ⟨hlow, hsh⟩ i j
    have hin := i.isLt
    have hjn := j.isLt
    by_cases hj : 0 < j.val <;> by_cases hi : i.val + 1 < n
    · rw [dif_pos hj, dif_pos hi]
      have := hsh i ⟨j.val - 1, by omega⟩ hi (by show j.val - 1 + 1 < n; omega)
      rw [this]
      congr 1
      exact Fin.ext (by show j.val - 1 + 1 = j.val; omega)
    · rw [dif_pos hj, dif_neg hi]
      exact hlow _ _ (by show j.val - 1 < i.val; omega)
    · rw [dif_neg hj, dif_pos hi]
      exact (hlow _ _ (by show j.val < i.val + 1; omega)).symm
    · rw [dif_neg hj, dif_neg hi]
  · intro hP
    refine ⟨?_, ?_⟩
    · have key : ∀ d : ℕ, ∀ i j : Fin n, j.val = d → j.val < i.val → A i j = 0 := by
        intro d
        induction d using Nat.strong_induction_on with
        | _ d ih =>
          intro i j hjd hji
          have hin := i.isLt
          have hjn := j.isLt
          obtain ⟨i', hi'⟩ : ∃ i' : Fin n, i'.val + 1 = i.val :=
            ⟨⟨i.val - 1, by omega⟩, by show i.val - 1 + 1 = i.val; omega⟩
          have h := hP i' j
          rw [dif_pos (show i'.val + 1 < n by omega),
            show (⟨i'.val + 1, by omega⟩ : Fin n) = i from Fin.ext hi'] at h
          rw [← h]
          split_ifs with hj
          · exact ih (j.val - 1) (by omega) i' ⟨j.val - 1, by omega⟩ rfl
              (show j.val - 1 < i'.val by omega)
          · rfl
      intro i j hji
      exact key _ i j rfl hji
    · intro i j hi hj
      obtain ⟨j', hj'⟩ : ∃ j' : Fin n, j'.val = j.val + 1 := ⟨⟨j.val + 1, hj⟩, rfl⟩
      have h := hP i j'
      rw [dif_pos (show 0 < j'.val by omega), dif_pos hi] at h
      rw [show (⟨j.val + 1, hj⟩ : Fin n) = j' from Fin.ext hj'.symm, ← h]
      congr 1
      exact Fin.ext (by show j.val = j'.val - 1; omega)

theorem toep_iff_mat {k : Type*} [Field k] {n : ℕ} (A : Fin n → Fin n → k) :
    isUpperToeplitz A ↔
      (Matrix.of A * Matrix.of (regNilp (k := k) (n := n)) =
        Matrix.of (regNilp (k := k) (n := n)) * Matrix.of A) := by
  rw [toep_iff, ← Matrix.ext_iff]
  simp only [Matrix.mul_apply, Matrix.of_apply, sum_mul_Y, sum_Y_mul]

theorem bracket_X {k : Type*} [Field k] {n : ℕ} (lam : k) (A : Fin n → Fin n → k) (i j : Fin n) :
    matBracket A (fun i j => matScalar lam i j + regNilp i j) i j =
      (if h : 0 < j.val then A i ⟨j.val - 1, by have := j.isLt; omega⟩ else 0) -
      (if h : i.val + 1 < n then A ⟨i.val + 1, h⟩ j else 0) := by
  rw [matBracket, matMul_eq, matMul_eq]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, sum_mul_Y, sum_Y_mul]
  have e1 : ∑ r, A i r * matScalar lam r j = A i j * lam := by
    simp [matScalar]
  have e2 : ∑ r, matScalar lam i r * A r j = lam * A i j := by
    simp [matScalar]
  rw [e1, e2]
  ring

theorem diag_const {k : Type*} [Field k] {n : ℕ} {A : Fin n → Fin n → k}
    (hA : isUpperToeplitz A) (i : Fin n) :
    A i i = A ⟨0, by have := i.isLt; omega⟩ ⟨0, by have := i.isLt; omega⟩ := by
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih (by omega)]
    exact (hA.2 ⟨m, by omega⟩ ⟨m, by omega⟩ hm hm).symm

end OMA.P_mo_275196

open OMA.P_mo_275196 in
theorem OMA.solution : type_of% @OMA.S_mo_275196.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ n μ σ hσ hc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A B hA hB
      have h1 : ∀ (X Y : Fin n → Fin n → k), inParabolic μ X → inParabolic μ Y →
          inParabolic μ (matMul X Y) := by
        intro X Y hX hY i j hij
        rw [matMul_eq]
        apply Finset.sum_eq_zero
        intro r _
        by_cases h : μ i < μ r
        · rw [hX i r h, zero_mul]
        · rw [hY r j (by omega), mul_zero]
      exact ⟨h1 A B hA hB, fun i j hij => by
        rw [matBracket, h1 A B hA hB i j hij, h1 B A hB hA i j hij, sub_zero]⟩
    · intro A B hA hB
      have h1 : ∀ (X Y : Fin n → Fin n → k), inUnipRad μ X → inUnipRad μ Y →
          inUnipRad μ (matMul X Y) := by
        intro X Y hX hY i j hij
        rw [matMul_eq]
        apply Finset.sum_eq_zero
        intro r _
        by_cases h : μ i ≤ μ r
        · rw [hX i r h, zero_mul]
        · rw [hY r j (by omega), mul_zero]
      exact ⟨h1 A B hA hB, fun i j hij => by
        rw [matBracket, h1 A B hA hB i j hij, h1 B A hB hA i j hij, sub_zero]⟩
    · intro A B hA hB
      have h1 : ∀ (X Y : Fin n → Fin n → k), inBorel σ X → inBorel σ Y →
          inBorel σ (matMul X Y) := by
        intro X Y hX hY i j hij
        rw [matMul_eq]
        apply Finset.sum_eq_zero
        intro r _
        obtain ⟨s, rfl⟩ := hσ r
        by_cases h : s.val < i.val
        · rw [hX i s h, zero_mul]
        · rw [hY s j (by omega), mul_zero]
      exact ⟨h1 A B hA hB, fun i j hij => by
        rw [matBracket, h1 A B hA hB i j hij, h1 B A hB hA i j hij, sub_zero]⟩
    · intro A hA i j hij
      exact hA _ _ (hc j i (Nat.le_of_lt hij))
    · intro A hA a b hab
      obtain ⟨i, rfl⟩ := hσ a
      obtain ⟨j, rfl⟩ := hσ b
      by_cases h : j.val < i.val
      · exact hA i j h
      · have := hc i j (by omega)
        exact absurd hab (not_lt.mpr this)
    · refine ⟨?_, ?_⟩
      · intro i j hij
        have hij' : -(2 * (i.val : ℤ)) ≤ -(2 * (j.val : ℤ)) := hij
        simp only [regNilp]
        rw [if_neg]
        omega
      · intro A
        constructor
        · intro h i j hij
          exact h i j (show -(2 * (i.val : ℤ)) < -(2 * (j.val : ℤ)) by omega)
        · intro h i j hij
          have hij' : -(2 * (i.val : ℤ)) < -(2 * (j.val : ℤ)) := hij
          exact h i j (by omega)
  · intro k _ n hn hn0 lam hlam
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [matTrace, finSum_eq]
      simp [matScalar, regNilp, hn0]
    · intro A
      rw [toep_iff]
      constructor
      · intro h i j
        have := congrFun (congrFun h i) j
        rw [bracket_X] at this
        exact sub_eq_zero.mp this
      · intro h
        funext i j
        rw [bracket_X, h i j, sub_self]
    · intro A hA
      refine ⟨A ⟨0, by omega⟩ ⟨0, by omega⟩,
        fun i j => A i j - matScalar (A ⟨0, by omega⟩ ⟨0, by omega⟩) i j, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro i j hji
        have hne : ¬ (i = j) := fun e => by rw [e] at hji; exact lt_irrefl _ hji
        simp only [matScalar, if_neg hne, sub_zero]
        exact hA.1 i j hji
      · intro i j hi hj
        by_cases hij : i = j
        · subst hij
          simp only [matScalar, eq_self_iff_true, ↓reduceIte]
          rw [hA.2 i i hi hj]
        · have hne : ¬ ((⟨i.val + 1, hi⟩ : Fin n) = ⟨j.val + 1, hj⟩) := fun e =>
            hij (Fin.ext (by have := Fin.mk.inj e; omega))
          simp only [matScalar, if_neg hij, if_neg hne]
          rw [hA.2 i j hi hj]
      · intro i
        simp only [matScalar, eq_self_iff_true, ↓reduceIte]
        rw [diag_const hA i, sub_self]
      · intro i j
        exact (sub_add_cancel _ _).symm
    · rintro ⟨_, h⟩
      have := h ⟨0, by omega⟩
      simp [matScalar, regNilp, hlam] at this
    · intro g h hg hh
      refine ⟨?_, ?_⟩
      · have hm : Matrix.of (matMul g h) = Matrix.of g * Matrix.of h := by
          ext i j
          simp [matMul_eq, Matrix.mul_apply]
        rw [toep_iff_mat, hm, Matrix.mul_assoc, (toep_iff_mat h).1 hh.1, ← Matrix.mul_assoc,
          (toep_iff_mat g).1 hg.1, Matrix.mul_assoc]
      · intro i
        rw [matMul_eq, Finset.sum_eq_single i]
        · rw [hg.2 i, hh.2 i, mul_one]
        · intro r _ hr
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr) with h1 | h1
          · rw [hg.1.1 i r h1, zero_mul]
          · rw [hh.1.1 r i h1, mul_zero]
        · intro hh'
          exact absurd (Finset.mem_univ _) hh'
    · intro g hg i j hij
      exact hg.1.1 i j hij
    · intro i j hij
      have h1 : ¬ (i = j) := fun e => by rw [e] at hij; exact lt_irrefl _ hij
      have h2 : ¬ (i.val + 1 = j.val) := by omega
      simp only [id_eq, matScalar, regNilp, if_neg h1, if_neg h2, add_zero]
  · intro k _ h2 lam
    dsimp only
    intro g
    have x00 : matScalar lam (0 : Fin 2) 0 + regNilp (k := k) (0 : Fin 2) 0 = lam := by
      simp [matScalar, regNilp]
    have x01 : matScalar lam (0 : Fin 2) 1 + regNilp (k := k) (0 : Fin 2) 1 = 1 := by
      simp [matScalar, regNilp]
    have x10 : matScalar lam (1 : Fin 2) 0 + regNilp (k := k) (1 : Fin 2) 0 = 0 := by
      simp [matScalar, regNilp]
    have x11 : matScalar lam (1 : Fin 2) 1 + regNilp (k := k) (1 : Fin 2) 1 = lam := by
      simp [matScalar, regNilp]
    have e : ∀ i j : Fin 2, matBracket g (fun i j => matScalar lam i j + regNilp i j) i j =
        (g i 0 * (matScalar lam 0 j + regNilp 0 j) + g i 1 * (matScalar lam 1 j + regNilp 1 j)) -
        ((matScalar lam i 0 + regNilp i 0) * g 0 j + (matScalar lam i 1 + regNilp i 1) * g 1 j) := by
      intro i j
      rw [matBracket, matMul_eq, matMul_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have b00 : matBracket g (fun i j => matScalar lam i j + regNilp i j) 0 0 = -g 1 0 := by
      rw [e, x00, x10, x01]; ring
    have b01 : matBracket g (fun i j => matScalar lam i j + regNilp i j) 0 1 = g 0 0 - g 1 1 := by
      rw [e, x01, x11, x00]; ring
    have b10 : matBracket g (fun i j => matScalar lam i j + regNilp i j) 1 0 = 0 := by
      rw [e, x00, x10, x11]; ring
    have b11 : matBracket g (fun i j => matScalar lam i j + regNilp i j) 1 1 = g 1 0 := by
      rw [e, x01, x11, x10]; ring
    have key : matBracket g (fun i j => matScalar lam i j + regNilp i j) = (fun _ _ => 0) ↔
        g 1 0 = 0 ∧ g 0 0 = g 1 1 := by
      constructor
      · intro h
        have h00 : matBracket g (fun i j => matScalar lam i j + regNilp i j) 0 0 = 0 :=
          congrFun (congrFun h 0) 0
        have h01 : matBracket g (fun i j => matScalar lam i j + regNilp i j) 0 1 = 0 :=
          congrFun (congrFun h 0) 1
        rw [b00] at h00
        rw [b01] at h01
        exact ⟨neg_eq_zero.mp h00, sub_eq_zero.mp h01⟩
      · rintro ⟨h10, h0011⟩
        funext i j
        fin_cases i <;> fin_cases j
        · exact b00.trans (by rw [h10, neg_zero])
        · exact b01.trans (by rw [h0011, sub_self])
        · exact b10
        · exact b11.trans h10
    rw [key]
    constructor
    · rintro ⟨hdet, h10, h0011⟩
      have hsq : (g 0 0 - 1) ^ 2 = 0 := by
        linear_combination hdet + g 0 0 * h0011 + g 0 1 * h10 + (1 - g 0 0) * h2
      have h1 : g 0 0 = 1 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hsq)
      exact ⟨h1, h0011.symm.trans h1, h10⟩
    · rintro ⟨h00, h11, h10⟩
      refine ⟨by rw [h00, h11, h10]; ring, h10, by rw [h00, h11]⟩
