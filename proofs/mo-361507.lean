import OMAStatements.S_mo_361507
import Mathlib.Tactic

open OMA.S_mo_361507

namespace OMA.P_mo_361507

lemma isIndecomposable_of_chain {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hstep : ∀ k (hk : k + 1 < n),
      A ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ ≠ 0 ∧
      A ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ ≠ 0) :
    IsIndecomposable A := by
  intro S ⟨i, hi⟩ ⟨j, hj⟩
  have hnot : ¬ ∀ k (hk : k + 1 < n),
      (S ⟨k, Nat.lt_of_succ_lt hk⟩ ↔ S ⟨k + 1, hk⟩) := by
    intro hall
    have hconst : ∀ m (hm : m < n),
        S ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ ↔ S ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero => intro hm; rfl
      | succ m ih =>
        intro hm
        exact (ih (Nat.lt_of_succ_lt hm)).trans (hall m hm)
    have h0i := (hconst i.val i.isLt).2 hi
    have h0j := (hconst j.val j.isLt).1 h0i
    exact hj h0j
  obtain ⟨k, hk⟩ := Classical.not_forall.mp hnot
  obtain ⟨hklt, hne⟩ := Classical.not_forall.mp hk
  have ⟨h1, h2⟩ := hstep k hklt
  by_cases hSk : S ⟨k, Nat.lt_of_succ_lt hklt⟩
  · refine ⟨⟨k, Nat.lt_of_succ_lt hklt⟩, ⟨k + 1, hklt⟩, hSk, ?_, h1⟩
    intro hSk1
    exact hne ⟨fun _ => hSk1, fun _ => hSk⟩
  · have hSk1 : S ⟨k + 1, hklt⟩ := by
      by_contra hSk1
      exact hne ⟨fun h => absurd h hSk, fun h => absurd h hSk1⟩
    exact ⟨⟨k + 1, hklt⟩, ⟨k, Nat.lt_of_succ_lt hklt⟩, hSk1, hSk, h2⟩

lemma det_tridiag_step {m : ℕ} (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)
    (hrow : M 0 0 = 2 ∧ M 0 1 = -1 ∧ ∀ j : Fin (m + 2), 2 ≤ j.val → M 0 j = 0)
    (hcol : M 1 0 = -1 ∧ ∀ i : Fin (m + 2), 2 ≤ i.val → M i 0 = 0) :
    M.det = 2 * (M.submatrix Fin.succ Fin.succ).det -
      ((M.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hzero : ∀ j : Fin m,
      (-1 : ℤ) ^ (j.succ.succ : ℕ) * M 0 j.succ.succ *
        (M.submatrix Fin.succ j.succ.succ.succAbove).det = 0 := by
    intro j
    have hj : M 0 j.succ.succ = 0 := hrow.2.2 j.succ.succ (by simp)
    simp [hj]
  simp only [hzero, Finset.sum_const_zero, add_zero]
  have h0sa : (0 : Fin (m + 2)).succAbove = Fin.succ := funext Fin.zero_succAbove
  rw [h0sa]
  simp only [Fin.val_zero, pow_zero, one_mul, hrow.1]
  simp only [Fin.succ_zero_eq_one, Fin.val_one, pow_one, hrow.2.1]
  have hN : (M.submatrix Fin.succ (1 : Fin (m + 2)).succAbove).det =
      -((M.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hzeroN : ∀ i : Fin m,
        (-1 : ℤ) ^ (i.succ : ℕ) *
          (M.submatrix Fin.succ (1 : Fin (m + 2)).succAbove) i.succ 0 *
          ((M.submatrix Fin.succ (1 : Fin (m + 2)).succAbove).submatrix
            i.succ.succAbove Fin.succ).det = 0 := by
      intro i
      have hi0 : (M.submatrix Fin.succ (1 : Fin (m + 2)).succAbove) i.succ 0 = 0 := by
        simp only [Matrix.submatrix_apply]
        rw [← Fin.succ_zero_eq_one, Fin.succ_succAbove_zero]
        exact hcol.2 i.succ.succ (by simp)
      rw [hi0]
      simp
    simp only [hzeroN, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
    have h00 : (M.submatrix Fin.succ (1 : Fin (m + 2)).succAbove) 0 0 = -1 := by
      simp only [Matrix.submatrix_apply]
      rw [← Fin.succ_zero_eq_one, Fin.succ_succAbove_zero, Fin.succ_zero_eq_one]
      exact hcol.1
    rw [h00]
    have hsub : (M.submatrix Fin.succ (1 : Fin (m + 2)).succAbove).submatrix
        (0 : Fin (m + 1)).succAbove Fin.succ =
        (M.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.zero_succAbove]
      rw [← Fin.succ_zero_eq_one, Fin.succ_succAbove_succ, Fin.zero_succAbove]
    rw [hsub]
    ring
  rw [hN]
  ring

lemma cartanF_submatrix (n : ℕ) :
    (cartanF (n + 1)).submatrix Fin.succ Fin.succ = cartanF n := by
  ext i j
  dsimp [cartanF]
  have hi : i.succ.val = i.val + 1 := Fin.val_succ i
  have hj : j.succ.val = j.val + 1 := Fin.val_succ j
  split_ifs <;> omega

lemma cartanF_det_all : ∀ n : ℕ, 3 ≤ n → (cartanF n).det = 5 - (n : ℤ) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases (by omega : n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | hn5
    · decide
    · decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have h0 : (0 : Fin (m + 5)).val = 0 := Fin.val_zero _
      have h1 : (1 : Fin (m + 5)).val = 1 := Fin.val_one _
      have hstep := det_tridiag_step (cartanF (m + 5))
        (by
          refine ⟨?_, ?_, fun j hj => ?_⟩
          · dsimp [cartanF]; all_goals (first | rfl | (split_ifs <;> omega))
          · dsimp [cartanF]; all_goals (first | rfl | (split_ifs <;> omega))
          · dsimp [cartanF]; split_ifs <;> omega)
        (by
          refine ⟨?_, fun i hi => ?_⟩
          · dsimp [cartanF]; all_goals (first | rfl | (split_ifs <;> omega))
          · dsimp [cartanF]; split_ifs <;> omega)
      rw [cartanF_submatrix (m + 4), cartanF_submatrix (m + 3)] at hstep
      have h1' := ih (m + 4) (by omega) (by omega)
      have h2' := ih (m + 3) (by omega) (by omega)
      rw [hstep, h1', h2']
      push_cast
      ring

lemma cartanG_submatrix (n : ℕ) :
    (cartanG (n + 1)).submatrix Fin.succ Fin.succ = cartanG n := by
  ext i j
  dsimp [cartanG]
  have hi : i.succ.val = i.val + 1 := Fin.val_succ i
  have hj : j.succ.val = j.val + 1 := Fin.val_succ j
  split_ifs <;> omega

lemma cartanG_det_all : ∀ n : ℕ, 2 ≤ n → (cartanG n).det = 3 - (n : ℤ) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
    · decide
    · decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have h0 : (0 : Fin (m + 4)).val = 0 := Fin.val_zero _
      have h1 : (1 : Fin (m + 4)).val = 1 := Fin.val_one _
      have hstep := det_tridiag_step (cartanG (m + 4))
        (by
          refine ⟨?_, ?_, fun j hj => ?_⟩
          · dsimp [cartanG]; all_goals (first | rfl | (split_ifs <;> omega))
          · dsimp [cartanG]; all_goals (first | rfl | (split_ifs <;> omega))
          · dsimp [cartanG]; split_ifs <;> omega)
        (by
          refine ⟨?_, fun i hi => ?_⟩
          · dsimp [cartanG]; all_goals (first | rfl | (split_ifs <;> omega))
          · dsimp [cartanG]; split_ifs <;> omega)
      rw [cartanG_submatrix (m + 3), cartanG_submatrix (m + 2)] at hstep
      have h1' := ih (m + 3) (by omega) (by omega)
      have h2' := ih (m + 2) (by omega) (by omega)
      rw [hstep, h1', h2']
      push_cast
      ring

lemma cartanF_gcm {n : ℕ} : IsGeneralizedCartanMatrix (cartanF n) := by
  refine ⟨fun i => by dsimp [cartanF]; simp, fun i j hij => ?_, fun i j => ?_⟩
  · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    dsimp [cartanF]
    split_ifs <;> omega
  · dsimp [cartanF]
    split_ifs <;> first | decide | omega

lemma cartanF_indec {n : ℕ} : IsIndecomposable (cartanF n) := by
  apply isIndecomposable_of_chain
  intro k hk
  simp only [cartanF]
  split_ifs <;> omega

lemma cartanF_sym {n : ℕ} : IsSymmetrizer (cartanF n) (symF n) := by
  refine ⟨fun i => by dsimp [symF]; split_ifs <;> omega, fun i j => ?_⟩
  dsimp [symF, cartanF]
  split_ifs <;> omega

lemma cartanG_gcm {n : ℕ} : IsGeneralizedCartanMatrix (cartanG n) := by
  refine ⟨fun i => by dsimp [cartanG]; simp, fun i j hij => ?_, fun i j => ?_⟩
  · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    dsimp [cartanG]
    split_ifs <;> omega
  · dsimp [cartanG]
    split_ifs <;> first | decide | omega

lemma cartanG_indec {n : ℕ} : IsIndecomposable (cartanG n) := by
  apply isIndecomposable_of_chain
  intro k hk
  simp only [cartanG]
  split_ifs <;> omega

lemma cartanG_sym {n : ℕ} : IsSymmetrizer (cartanG n) (symG n) := by
  refine ⟨fun i => by dsimp [symG]; split_ifs <;> omega, fun i j => ?_⟩
  dsimp [symG, cartanG]
  split_ifs <;> omega

lemma cartanF_finite_4 : IsFiniteType (cartanF 4) (symF 4) := by
  refine ⟨cartanF_sym, fun x hx => ?_⟩
  have hid : 6 * cartanForm (symF 4) (cartanF 4) x =
      6 * (2 * x 0 - x 1) ^ 2 + 2 * (3 * x 1 - 2 * x 2) ^ 2 +
        (2 * x 2 - 3 * x 3) ^ 2 + 3 * (x 3) ^ 2 := by
    simp only [cartanForm, Fin.sum_univ_four, symF, cartanF]
    norm_num
    ring
  by_contra hle
  push Not at hle
  have h6 : 6 * cartanForm (symF 4) (cartanF 4) x ≤ 0 := by omega
  rw [hid] at h6
  have hx3 : x 3 = 0 := by
    nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (3 * x 1 - 2 * x 2),
      sq_nonneg (2 * x 2 - 3 * x 3)]
  have hx2 : x 2 = 0 := by
    nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (3 * x 1 - 2 * x 2)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (2 * x 0 - x 1)]
  have hx0 : x 0 = 0 := by nlinarith
  rcases hx with ⟨i, hi⟩
  fin_cases i <;> exact hi (by assumption)

lemma cartanF_affine_5 : IsAffineType (cartanF 5) (symF 5) := by
  refine ⟨cartanF_sym, fun x => ?_, ![1, 2, 3, 4, 2], ?_, ?_⟩
  · have hid : 6 * cartanForm (symF 5) (cartanF 5) x =
        6 * (2 * x 0 - x 1) ^ 2 + 2 * (3 * x 1 - 2 * x 2) ^ 2 +
          (4 * x 2 - 3 * x 3) ^ 2 + 3 * (x 3 - 2 * x 4) ^ 2 := by
      simp only [cartanForm, Fin.sum_univ_five, symF, cartanF]
      norm_num
      ring
    nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (3 * x 1 - 2 * x 2),
      sq_nonneg (4 * x 2 - 3 * x 3), sq_nonneg (x 3 - 2 * x 4)]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide

lemma tridiag_row_sum {n : ℕ} (f : Fin n → ℤ) (i : Fin n)
    (hsupp : ∀ j : Fin n, j.val ≠ i.val → j.val ≠ i.val + 1 → j.val + 1 ≠ i.val → f j = 0) :
    (i.val = 0 → ∀ h1 : 1 < n,
      ∑ j : Fin n, f j = f ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) h1⟩ + f ⟨1, h1⟩) ∧
    (0 < i.val → ∀ h1 : i.val + 1 < n,
      ∑ j : Fin n, f j = f ⟨i.val - 1, by omega⟩ + f i + f ⟨i.val + 1, h1⟩) ∧
    (0 < i.val → i.val + 1 = n →
      ∑ j : Fin n, f j = f ⟨i.val - 1, by omega⟩ + f i) := by
  refine ⟨fun hi0 h1 => ?_, fun hi0 h1 => ?_, fun hi0 h1 => ?_⟩
  · let s : Finset (Fin n) := {⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) h1⟩, ⟨1, h1⟩}
    have hs : ∑ j : Fin n, f j = ∑ j ∈ s, f j := by
      refine (Finset.sum_subset (Finset.subset_univ s) fun j _ hj => ?_).symm
      apply hsupp j <;> intro h <;> apply hj <;> simp [s, Fin.ext_iff, hi0] at * <;> omega
    rw [hs, Finset.sum_pair (by simp [Fin.ext_iff])]
  · let a : Fin n := ⟨i.val - 1, by omega⟩
    let c : Fin n := ⟨i.val + 1, h1⟩
    let s : Finset (Fin n) := {a, i, c}
    have hs : ∑ j : Fin n, f j = ∑ j ∈ s, f j := by
      refine (Finset.sum_subset (Finset.subset_univ s) fun j _ hj => ?_).symm
      apply hsupp j <;> intro h <;> apply hj <;> simp [s, a, c, Fin.ext_iff] at * <;> omega
    have hai : a ∉ ({i, c} : Finset (Fin n)) := by simp [a, c, Fin.ext_iff]; omega
    have hic : i ≠ c := by simp [c, Fin.ext_iff]
    rw [hs, Finset.sum_insert hai, Finset.sum_pair hic]
    ring
  · let a : Fin n := ⟨i.val - 1, by omega⟩
    let s : Finset (Fin n) := {a, i}
    have hs : ∑ j : Fin n, f j = ∑ j ∈ s, f j := by
      refine (Finset.sum_subset (Finset.subset_univ s) fun j _ hj => ?_).symm
      apply hsupp j <;> intro h <;> apply hj <;> simp [s, a, Fin.ext_iff] at * <;> omega
    have hai : a ≠ i := by simp [a, Fin.ext_iff]; omega
    rw [hs, Finset.sum_pair hai]

lemma cartanF_indef_ge_6 {n : ℕ} (hn : 6 ≤ n) : IsIndefiniteType (cartanF n) (symF n) := by
  refine ⟨cartanF_sym, ?_⟩
  let x : Fin n → ℤ := fun i => if i.val + 1 = n then 2 else (i.val : ℤ) + 1
  refine ⟨x, ?_⟩
  have hform : cartanForm (symF n) (cartanF n) x =
      ∑ i : Fin n, symF n i * x i * (∑ j : Fin n, cartanF n i j * x j) := by
    simp only [cartanForm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, cartanF n i j * x j) = if i.val + 1 = n then 5 - (n : ℤ) else 0 := by
    intro i
    have htri := tridiag_row_sum (fun j => cartanF n i j * x j) i (fun j h1 h2 h3 => by
      dsimp [cartanF]
      split_ifs <;> simp_all)
    by_cases hi0 : i.val = 0
    · rw [htri.1 hi0 (by omega)]
      simp only [cartanF, x]
      split_ifs <;> omega
    · have hi0' : 0 < i.val := Nat.pos_of_ne_zero hi0
      by_cases hilast : i.val + 1 = n
      · rw [htri.2.2 hi0' hilast]
        simp only [cartanF, x]
        split_ifs <;> omega
      · have hlt : i.val + 1 < n := by omega
        rw [htri.2.1 hi0' hlt]
        simp only [cartanF, x]
        split_ifs <;> omega
  rw [hform]
  have hcongr : (∑ i : Fin n, symF n i * x i * (∑ j : Fin n, cartanF n i j * x j)) =
      ∑ i : Fin n, if i.val + 1 = n then 1 * 2 * (5 - (n : ℤ)) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrow i]
    dsimp [symF, x]
    by_cases hil : i.val + 1 = n
    · have hnot : ¬ (i.val + 2 < n) := by omega
      simp only [if_neg hnot, if_pos hil]
      ring
    · simp only [if_neg hil, mul_zero]
  rw [hcongr]
  have hsingle : (∑ i : Fin n, if i.val + 1 = n then 1 * 2 * (5 - (n : ℤ)) else 0) =
      1 * 2 * (5 - (n : ℤ)) := by
    have h : (∑ i : Fin n, if i.val + 1 = n then 1 * 2 * (5 - (n : ℤ)) else 0) =
        if (⟨n - 1, by omega⟩ : Fin n).val + 1 = n then 1 * 2 * (5 - (n : ℤ)) else 0 := by
      refine Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n) (fun i _ hi => ?_)
        (fun h => absurd (Finset.mem_univ _) h)
      rw [if_neg]
      intro hval
      apply hi
      ext
      dsimp only
      omega
    rw [h, if_pos (by simp; omega)]
  rw [hsingle]
  omega

lemma cartanG_finite_2 : IsFiniteType (cartanG 2) (symG 2) := by
  refine ⟨cartanG_sym, fun x hx => ?_⟩
  have hid : 2 * cartanForm (symG 2) (cartanG 2) x =
      3 * (2 * x 0 - x 1) ^ 2 + (x 1) ^ 2 := by
    simp only [cartanForm, Fin.sum_univ_two, symG, cartanG]
    norm_num
    ring
  by_contra hle
  push Not at hle
  have h2 : 2 * cartanForm (symG 2) (cartanG 2) x ≤ 0 := by omega
  rw [hid] at h2
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (2 * x 0 - x 1)]
  have hx0 : x 0 = 0 := by nlinarith
  rcases hx with ⟨i, hi⟩
  fin_cases i <;> exact hi (by assumption)

lemma cartanG_affine_3 : IsAffineType (cartanG 3) (symG 3) := by
  refine ⟨cartanG_sym, fun x => ?_, ![1, 2, 3], ?_, ?_⟩
  · have hid : 2 * cartanForm (symG 3) (cartanG 3) x =
        3 * (2 * x 0 - x 1) ^ 2 + (3 * x 1 - 2 * x 2) ^ 2 := by
      simp only [cartanForm, Fin.sum_univ_three, symG, cartanG]
      norm_num
      ring
    nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (3 * x 1 - 2 * x 2)]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide

lemma cartanG_indef_ge_4 {n : ℕ} (hn : 4 ≤ n) : IsIndefiniteType (cartanG n) (symG n) := by
  refine ⟨cartanG_sym, ?_⟩
  let x : Fin n → ℤ := fun i => (i.val : ℤ) + 1
  refine ⟨x, ?_⟩
  have hform : cartanForm (symG n) (cartanG n) x =
      ∑ i : Fin n, symG n i * x i * (∑ j : Fin n, cartanG n i j * x j) := by
    simp only [cartanForm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, cartanG n i j * x j) = if i.val + 1 = n then 3 - (n : ℤ) else 0 := by
    intro i
    have htri := tridiag_row_sum (fun j => cartanG n i j * x j) i (fun j h1 h2 h3 => by
      dsimp [cartanG]
      split_ifs <;> simp_all)
    by_cases hi0 : i.val = 0
    · rw [htri.1 hi0 (by omega)]
      simp only [cartanG, x]
      split_ifs <;> omega
    · have hi0' : 0 < i.val := Nat.pos_of_ne_zero hi0
      by_cases hilast : i.val + 1 = n
      · rw [htri.2.2 hi0' hilast]
        simp only [cartanG, x]
        split_ifs <;> omega
      · have hlt : i.val + 1 < n := by omega
        rw [htri.2.1 hi0' hlt]
        simp only [cartanG, x]
        split_ifs <;> omega
  rw [hform]
  have hcongr : (∑ i : Fin n, symG n i * x i * (∑ j : Fin n, cartanG n i j * x j)) =
      ∑ i : Fin n, if i.val + 1 = n then 1 * (n : ℤ) * (3 - (n : ℤ)) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrow i]
    dsimp [symG, x]
    by_cases hil : i.val + 1 = n
    · have hnot : ¬ (i.val + 1 < n) := by omega
      have hi_eq : (i.val : ℤ) + 1 = n := by omega
      simp only [if_neg hnot, if_pos hil, hi_eq]
    · simp only [if_neg hil, mul_zero]
  rw [hcongr]
  have hsingle : (∑ i : Fin n, if i.val + 1 = n then 1 * (n : ℤ) * (3 - (n : ℤ)) else 0) =
      1 * (n : ℤ) * (3 - (n : ℤ)) := by
    have h : (∑ i : Fin n, if i.val + 1 = n then 1 * (n : ℤ) * (3 - (n : ℤ)) else 0) =
        if (⟨n - 1, by omega⟩ : Fin n).val + 1 = n then 1 * (n : ℤ) * (3 - (n : ℤ)) else 0 := by
      refine Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n) (fun i _ hi => ?_)
        (fun h => absurd (Finset.mem_univ _) h)
      rw [if_neg]
      intro hval
      apply hi
      ext
      dsimp only
      omega
    rw [h, if_pos (by simp; omega)]
  rw [hsingle]
  nlinarith

lemma not_finite_of_indef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (hf : IsFiniteType A d) (hi : IsIndefiniteType A d) : False := by
  rcases hi with ⟨_, x, hx⟩
  have hne : ∃ i, x i ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have h0 : cartanForm d A x = 0 := by
      simp [cartanForm, hzero]
    omega
  have hpos := hf.2 x hne
  omega

lemma not_affine_of_indef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (ha : IsAffineType A d) (hi : IsIndefiniteType A d) : False := by
  rcases hi with ⟨_, x, hx⟩
  have hnonneg := ha.2.1 x
  omega

lemma not_finite_of_affine {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (hf : IsFiniteType A d) (ha : IsAffineType A d) : False := by
  rcases ha with ⟨_, _, u, hu_pos, hu_null⟩
  have hform : cartanForm d A u = 0 := by
    have hsum : cartanForm d A u = ∑ i : Fin n, d i * u i * (∑ j : Fin n, A i j * u j) := by
      simp only [cartanForm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsum]
    simp [hu_null]
  have hpos := hf.2 u ⟨⟨0, hn⟩, ne_of_gt (hu_pos ⟨0, hn⟩)⟩
  omega

def liftVec {m n : ℕ} (s : Fin m → Fin n) (w : Fin m → ℤ) : Fin n → ℤ :=
  fun k => ∑ a : Fin m, if s a = k then w a else 0

lemma liftVec_apply {m n : ℕ} {s : Fin m → Fin n} (hs : Function.Injective s)
    (w : Fin m → ℤ) (a : Fin m) : liftVec s w (s a) = w a := by
  dsimp [liftVec]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    rw [if_neg (fun h => hba (hs h))]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

lemma cartanForm_liftVec {m n : ℕ} (d : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) ℤ)
    (s : Fin m → Fin n) (w : Fin m → ℤ) :
    cartanForm d A (liftVec s w) =
      ∑ a : Fin m, ∑ b : Fin m, d (s a) * A (s a) (s b) * w a * w b := by
  dsimp [cartanForm, liftVec]
  have h1 : (∑ i : Fin n, ∑ j : Fin n,
      d i * A i j * (∑ a : Fin m, if s a = i then w a else 0) *
        (∑ b : Fin m, if s b = j then w b else 0)) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin m, ∑ b : Fin m,
        (if s a = i ∧ s b = j then d i * A i j * w a * w b else 0) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    have hinner : (∑ b : Fin m, (d i * A i j * ∑ a : Fin m, if s a = i then w a else 0) *
        if s b = j then w b else 0) =
        ∑ b : Fin m, ∑ a : Fin m,
          (if s a = i ∧ s b = j then d i * A i j * w a * w b else 0) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : s a = i <;> by_cases hb : s b = j <;> simp [ha, hb]
    rw [hinner, Finset.sum_comm]
  rw [h1]
  have hswap1 : (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin m, ∑ b : Fin m,
      (if s a = i ∧ s b = j then d i * A i j * w a * w b else 0)) =
      ∑ a : Fin m, ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin m,
        (if s a = i ∧ s b = j then d i * A i j * w a * w b else 0) := by
    have hstep : (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin m, ∑ b : Fin m,
        (if s a = i ∧ s b = j then d i * A i j * w a * w b else 0)) =
        ∑ i : Fin n, ∑ a : Fin m, ∑ j : Fin n, ∑ b : Fin m,
          (if s a = i ∧ s b = j then d i * A i j * w a * w b else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_comm
    rw [hstep]
    exact Finset.sum_comm
  rw [hswap1]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hswap2 : (∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin m,
      (if s a = i ∧ s b = j then d i * A i j * w a * w b else 0)) =
      ∑ b : Fin m, ∑ i : Fin n, ∑ j : Fin n,
        (if s a = i ∧ s b = j then d i * A i j * w a * w b else 0) := by
    have hstep : (∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin m,
        (if s a = i ∧ s b = j then d i * A i j * w a * w b else 0)) =
        ∑ i : Fin n, ∑ b : Fin m, ∑ j : Fin n,
          (if s a = i ∧ s b = j then d i * A i j * w a * w b else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_comm
    rw [hstep]
    exact Finset.sum_comm
  rw [hswap2]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (s a)]
  · rw [Finset.sum_eq_single (s b)]
    · simp
    · intro j _ hjb
      rw [if_neg (fun h => hjb h.2.symm)]
    · intro hb
      exact absurd (Finset.mem_univ (s b)) hb
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg (fun h => hia h.1.symm)]
  · intro ha
    exact absurd (Finset.mem_univ (s a)) ha

lemma adj_prod_le_three {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (hgcm : IsGeneralizedCartanMatrix A) (hfin : IsFiniteType A d)
    {u v : Fin n} (huv : u ≠ v) :
    A u v * A v u ≤ 3 := by
  let s : Fin 2 → Fin n := ![u, v]
  have hs : Function.Injective s := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [s] at hab ⊢
    · exact absurd hab huv
    · exact absurd hab.symm huv
  let w : Fin 2 → ℤ := ![2 * d v, -(d u * A u v)]
  have hpos : 0 < cartanForm d A (liftVec s w) := by
    refine hfin.2 _ ⟨u, ?_⟩
    have h0 := liftVec_apply hs w 0
    simp only [s, w, Matrix.cons_val_zero] at h0
    rw [h0]
    have hdv := hfin.1.1 v
    omega
  rw [cartanForm_liftVec] at hpos
  simp only [Fin.sum_univ_two, s, w, Matrix.cons_val_zero, Matrix.cons_val_one] at hpos
  have huu : A u u = 2 := hgcm.1 u
  have hvv : A v v = 2 := hgcm.1 v
  have hdu : 0 < d u := hfin.1.1 u
  have hdv : 0 < d v := hfin.1.1 v
  have hid : (d u * A u u * (2 * d v) * (2 * d v) +
      d u * A u v * (2 * d v) * -(d u * A u v) +
      (d v * A v u * -(d u * A u v) * (2 * d v) +
      d v * A v v * -(d u * A u v) * -(d u * A u v))) =
      2 * d u * d v * d v * (4 - A u v * A v u) := by
    rw [huu, hvv]
    ring
  rw [hid] at hpos
  have hpos2 : 0 < 2 * d u * d v * d v := by positivity
  have h4 : 0 < 4 - A u v * A v u := by nlinarith
  omega

lemma sum_le_single_of_nonpos {m : ℕ} (f : Fin m → ℤ) (a : Fin m)
    (hle : ∀ b : Fin m, b ≠ a → f b ≤ 0) :
    ∑ b : Fin m, f b ≤ f a := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]
  have hrest : ∑ b ∈ Finset.univ.erase a, f b ≤ 0 := by
    refine Finset.sum_nonpos fun b hb => ?_
    exact hle b (Finset.ne_of_mem_erase hb)
  omega

lemma pq_cases {p q : ℤ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p * q ≤ 3) :
    (p = 1 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) ∨
      (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) := by
  have hp3 : p ≤ 3 := by nlinarith
  have hq3 : q ≤ 3 := by nlinarith
  interval_cases p <;> interval_cases q <;> simp at hpq ⊢

lemma sum_matrix_castSucc {k : ℕ} (f : Fin (k + 1) → Fin (k + 1) → ℤ) :
    (∑ u : Fin (k + 1), ∑ v : Fin (k + 1), f u v) =
      (∑ u : Fin k, ∑ v : Fin k, f u.castSucc v.castSucc) +
      (∑ u : Fin k, f u.castSucc (Fin.last k)) +
      (∑ v : Fin k, f (Fin.last k) v.castSucc) +
      f (Fin.last k) (Fin.last k) := by
  rw [Fin.sum_univ_castSucc]
  conv_lhs =>
    arg 1; arg 2; ext u
    rw [Fin.sum_univ_castSucc]
  conv_lhs =>
    arg 2
    rw [Fin.sum_univ_castSucc]
  rw [Finset.sum_add_distrib]
  ring

lemma prod4_nonpos {a b c d : ℤ} (ha : 0 ≤ a) (hb : b ≤ 0) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a * b * c * d ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha hb) hc) hd

def dF4 : Fin 4 → ℤ := ![2, 2, 1, 1]

def quadF4 (a : Fin 4) (p q : ℤ) (w : Fin 5 → ℤ) : ℤ :=
  q * (∑ u : Fin 4, ∑ v : Fin 4, dF4 u * cartanF 4 u v * w u.castSucc * w v.castSucc) +
    2 * dF4 a * p * (w 4) ^ 2 - 2 * dF4 a * p * q * w a.castSucc * w 4

def witnessF4 (a : Fin 4) (p q : ℤ) : Fin 5 → ℤ :=
  match a with
  | 0 =>
    if p = 1 ∧ q = 1 then ![2, 3, 4, 2, 1]
    else if p = 1 ∧ q = 2 then ![1, 1, 1, 0, 1]
    else if p = 2 ∧ q = 1 then ![2, 2, 2, 0, 1]
    else if p = 1 ∧ q = 3 then ![1, 1, 1, 0, 1]
    else ![2, 1, 0, 0, 1]
  | 1 =>
    if p = 1 ∧ q = 1 then ![1, 2, 2, 0, 1]
    else if p = 1 ∧ q = 2 then ![0, 1, 1, 0, 1]
    else if p = 2 ∧ q = 1 then ![0, 2, 2, 0, 1]
    else if p = 1 ∧ q = 3 then ![0, 1, 1, 0, 1]
    else ![0, 2, 1, 0, 1]
  | 2 =>
    if p = 1 ∧ q = 1 then ![0, 1, 2, 1, 1]
    else if p = 1 ∧ q = 2 then ![0, 1, 2, 0, 2]
    else if p = 2 ∧ q = 1 then ![0, 1, 2, 0, 1]
    else if p = 1 ∧ q = 3 then ![0, 0, 2, 1, 3]
    else ![0, 0, 2, 1, 1]
  | 3 =>
    if p = 1 ∧ q = 1 then ![1, 2, 3, 2, 1]
    else if p = 1 ∧ q = 2 then ![0, 1, 2, 2, 2]
    else if p = 2 ∧ q = 1 then ![0, 1, 2, 2, 1]
    else if p = 1 ∧ q = 3 then ![0, 0, 1, 2, 3]
    else ![0, 0, 1, 2, 1]

lemma witnessF4_ok (a : Fin 4) (p q : ℤ)
    (hpq : (p = 1 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) ∨
      (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1)) :
    (∀ k, 0 ≤ witnessF4 a p q k) ∧ 0 < witnessF4 a p q 4 ∧
      quadF4 a p q (witnessF4 a p q) ≤ 0 := by
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases a <;> decide

lemma no_F4_in_finite (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ)
    (e : Fin 4 → Fin n) (hn : 5 ≤ n) (hgcm : IsGeneralizedCartanMatrix A)
    (hindec : IsIndecomposable A) (he : Function.Injective e)
    (hsub : ∀ a b : Fin 4, A (e a) (e b) = cartanF 4 a b) :
    ¬ IsFiniteType A d := by
  intro hfin
  have hj_ex : ∃ j : Fin n, ∀ a : Fin 4, e a ≠ j := by
    by_contra hall
    push Not at hall
    have hsub_univ : Finset.univ ⊆ Finset.univ.image e := fun j _ => by
      rcases hall j with ⟨a, ha⟩
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩
    have hcard : n ≤ 4 := by
      calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
        _ = (Finset.univ : Finset (Fin n)).card := rfl
        _ ≤ (Finset.univ.image e).card := Finset.card_le_card hsub_univ
        _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
        _ = 4 := Fintype.card_fin 4
    omega
  rcases hj_ex with ⟨j0, hj0⟩
  let S : Fin n → Prop := fun i => ∃ a : Fin 4, e a = i
  have hconn := hindec S ⟨e 0, 0, rfl⟩ ⟨j0, fun ⟨a, ha⟩ => hj0 a ha⟩
  rcases hconn with ⟨i, j, ⟨a, rfl⟩, hjnot, hij_ne⟩
  have hne : ∀ b : Fin 4, e b ≠ j := fun b hb => hjnot ⟨b, hb⟩
  let p : ℤ := - A (e a) j
  let q : ℤ := - A j (e a)
  have hji_ne : A j (e a) ≠ 0 := fun h => hij_ne ((hgcm.2.2 (e a) j).2 h)
  have hp1 : 1 ≤ p := by
    have := hgcm.2.1 (e a) j (hne a)
    omega
  have hq1 : 1 ≤ q := by
    have := hgcm.2.1 j (e a) (hne a).symm
    omega
  have hpq3 : p * q ≤ 3 := by
    have h3 := adj_prod_le_three hgcm hfin (hne a)
    dsimp [p, q]
    nlinarith
  have hpq : (p = 1 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) ∨
      (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) :=
    pq_cases hp1 hq1 hpq3
  let c : ℤ := d (e 2)
  have hc : 0 < c := hfin.1.1 (e 2)
  have hd01 : d (e 0) = d (e 1) := by
    have hs := hfin.1.2 (e 0) (e 1)
    rw [hsub 0 1, hsub 1 0] at hs
    have h01 : cartanF 4 0 1 = -1 := by decide
    have h10 : cartanF 4 1 0 = -1 := by decide
    rw [h01, h10] at hs
    omega
  have hd12 : d (e 1) = 2 * c := by
    have hs := hfin.1.2 (e 1) (e 2)
    rw [hsub 1 2, hsub 2 1] at hs
    have h12 : cartanF 4 1 2 = -1 := by decide
    have h21 : cartanF 4 2 1 = -2 := by decide
    rw [h12, h21] at hs
    dsimp [c]
    omega
  have hd23 : d (e 2) = d (e 3) := by
    have hs := hfin.1.2 (e 2) (e 3)
    rw [hsub 2 3, hsub 3 2] at hs
    have h23 : cartanF 4 2 3 = -1 := by decide
    have h32 : cartanF 4 3 2 = -1 := by decide
    rw [h23, h32] at hs
    omega
  have hd_eq : ∀ b : Fin 4, d (e b) = c * dF4 b := by
    intro b
    fin_cases b <;> dsimp [dF4, c] <;> omega
  have hdj : q * d j = d (e a) * p := by
    have hs := hfin.1.2 j (e a)
    dsimp [p, q]
    linarith
  let s : Fin 5 → Fin n := ![e 0, e 1, e 2, e 3, j]
  have hs_inj : Function.Injective s := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp [s] at huv ⊢
    all_goals first
      | exact absurd (he huv) (by decide)
      | exact absurd huv (hne _)
      | exact absurd huv.symm (hne _)
  let w : Fin 5 → ℤ := witnessF4 a p q
  obtain ⟨hw_nonneg, hw4_pos, hquad⟩ := witnessF4_ok a p q hpq
  have hform_le : q * cartanForm d A (liftVec s w) ≤ c * quadF4 a p q w := by
    rw [cartanForm_liftVec]
    have hsplit : (∑ u : Fin 5, ∑ v : Fin 5, d (s u) * A (s u) (s v) * w u * w v) =
        (∑ u : Fin 4, ∑ v : Fin 4, d (e u) * A (e u) (e v) * w u.castSucc * w v.castSucc) +
        (∑ u : Fin 4, d (e u) * A (e u) j * w u.castSucc * w 4) +
        (∑ v : Fin 4, d j * A j (e v) * w 4 * w v.castSucc) +
        d j * A j j * w 4 * w 4 := by
      rw [sum_matrix_castSucc]
      have hs4 : s (Fin.last 4) = j := rfl
      have hsc : ∀ u : Fin 4, s u.castSucc = e u := fun u => by fin_cases u <;> rfl
      simp only [hs4, hsc]
      rfl
    rw [hsplit]
    have hcol_le : (∑ u : Fin 4, d (e u) * A (e u) j * w u.castSucc * w 4) ≤
        d (e a) * A (e a) j * w a.castSucc * w 4 :=
      sum_le_single_of_nonpos _ a fun u _ =>
        prod4_nonpos (le_of_lt (hfin.1.1 (e u))) (hgcm.2.1 (e u) j (hne u))
          (hw_nonneg u.castSucc) (hw_nonneg 4)
    have hrow_le : (∑ v : Fin 4, d j * A j (e v) * w 4 * w v.castSucc) ≤
        d j * A j (e a) * w 4 * w a.castSucc :=
      sum_le_single_of_nonpos _ a fun v _ =>
        prod4_nonpos (le_of_lt (hfin.1.1 j)) (hgcm.2.1 j (e v) (hne v).symm)
          (hw_nonneg 4) (hw_nonneg v.castSucc)
    have h44 : A j j = 2 := hgcm.1 j
    have hblock : (∑ u : Fin 4, ∑ v : Fin 4, d (e u) * A (e u) (e v) * w u.castSucc * w v.castSucc) =
        c * (∑ u : Fin 4, ∑ v : Fin 4, dF4 u * cartanF 4 u v * w u.castSucc * w v.castSucc) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hd_eq u, hsub u v]
      ring
    have hq_nonneg : 0 ≤ q := by omega
    have hle1 : q * ((∑ u : Fin 4, ∑ v : Fin 4, d (e u) * A (e u) (e v) * w u.castSucc * w v.castSucc) +
        (∑ u : Fin 4, d (e u) * A (e u) j * w u.castSucc * w 4) +
        (∑ v : Fin 4, d j * A j (e v) * w 4 * w v.castSucc) +
        d j * A j j * w 4 * w 4) ≤
        q * (c * (∑ u : Fin 4, ∑ v : Fin 4, dF4 u * cartanF 4 u v * w u.castSucc * w v.castSucc) +
        d (e a) * A (e a) j * w a.castSucc * w 4 +
        d j * A j (e a) * w 4 * w a.castSucc +
        d j * 2 * w 4 * w 4) := by
      rw [hblock, h44]
      nlinarith
    have hAeaj : A (e a) j = -p := by dsimp [p]; ring
    have hAjea : A j (e a) = -q := by dsimp [q]; ring
    have heq2 : q * (c * (∑ u : Fin 4, ∑ v : Fin 4, dF4 u * cartanF 4 u v * w u.castSucc * w v.castSucc) +
        d (e a) * A (e a) j * w a.castSucc * w 4 +
        d j * A j (e a) * w 4 * w a.castSucc +
        d j * 2 * w 4 * w 4) =
        c * quadF4 a p q w := by
      rw [hAeaj, hAjea]
      dsimp [quadF4]
      have hda := hd_eq a
      linear_combination (w 4 * 2 * w 4 - q * w 4 * w a.castSucc) * hdj +
        (2 * p * (w 4) ^ 2 - 2 * p * q * w a.castSucc * w 4) * hda
    linarith
  have hpos : 0 < cartanForm d A (liftVec s w) := by
    refine hfin.2 _ ⟨j, ?_⟩
    have h4 := liftVec_apply hs_inj w 4
    have hs4 : s 4 = j := rfl
    rw [hs4] at h4
    rw [h4]
    exact ne_of_gt hw4_pos
  have hcq : c * quadF4 a p q w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) hquad
  have hqc : 0 < q * cartanForm d A (liftVec s w) := mul_pos (by omega) hpos
  omega

def dG2 : Fin 2 → ℤ := ![3, 1]

def quadG2 (a : Fin 2) (p q : ℤ) (w : Fin 3 → ℤ) : ℤ :=
  q * (∑ u : Fin 2, ∑ v : Fin 2, dG2 u * cartanG 2 u v * w u.castSucc * w v.castSucc) +
    2 * dG2 a * p * (w 2) ^ 2 - 2 * dG2 a * p * q * w a.castSucc * w 2

def witnessG2 (a : Fin 2) (p q : ℤ) : Fin 3 → ℤ :=
  match a with
  | 0 =>
    if p = 1 ∧ q = 1 then ![2, 3, 1]
    else if p = 1 ∧ q = 2 then ![1, 1, 1]
    else if p = 2 ∧ q = 1 then ![2, 2, 1]
    else if p = 1 ∧ q = 3 then ![1, 1, 1]
    else ![2, 1, 1]
  | 1 => ![1, 2, 1]

lemma witnessG2_ok (a : Fin 2) (p q : ℤ)
    (hpq : (p = 1 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) ∨
      (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1)) :
    (∀ k, 0 ≤ witnessG2 a p q k) ∧ 0 < witnessG2 a p q 2 ∧
      quadG2 a p q (witnessG2 a p q) ≤ 0 := by
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases a <;> decide

lemma no_G2_in_finite (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ)
    (e : Fin 2 → Fin n) (hn : 3 ≤ n) (hgcm : IsGeneralizedCartanMatrix A)
    (hindec : IsIndecomposable A) (he : Function.Injective e)
    (hsub : ∀ a b : Fin 2, A (e a) (e b) = cartanG 2 a b) :
    ¬ IsFiniteType A d := by
  intro hfin
  have hj_ex : ∃ j : Fin n, ∀ a : Fin 2, e a ≠ j := by
    by_contra hall
    push Not at hall
    have hsub_univ : Finset.univ ⊆ Finset.univ.image e := fun j _ => by
      rcases hall j with ⟨a, ha⟩
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩
    have hcard : n ≤ 2 := by
      calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
        _ = (Finset.univ : Finset (Fin n)).card := rfl
        _ ≤ (Finset.univ.image e).card := Finset.card_le_card hsub_univ
        _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_image_le
        _ = 2 := Fintype.card_fin 2
    omega
  rcases hj_ex with ⟨j0, hj0⟩
  let S : Fin n → Prop := fun i => ∃ a : Fin 2, e a = i
  have hconn := hindec S ⟨e 0, 0, rfl⟩ ⟨j0, fun ⟨a, ha⟩ => hj0 a ha⟩
  rcases hconn with ⟨i, j, ⟨a, rfl⟩, hjnot, hij_ne⟩
  have hne : ∀ b : Fin 2, e b ≠ j := fun b hb => hjnot ⟨b, hb⟩
  let p : ℤ := - A (e a) j
  let q : ℤ := - A j (e a)
  have hji_ne : A j (e a) ≠ 0 := fun h => hij_ne ((hgcm.2.2 (e a) j).2 h)
  have hp1 : 1 ≤ p := by
    have := hgcm.2.1 (e a) j (hne a)
    omega
  have hq1 : 1 ≤ q := by
    have := hgcm.2.1 j (e a) (hne a).symm
    omega
  have hpq3 : p * q ≤ 3 := by
    have h3 := adj_prod_le_three hgcm hfin (hne a)
    dsimp [p, q]
    nlinarith
  have hpq : (p = 1 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) ∨
      (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) :=
    pq_cases hp1 hq1 hpq3
  let c : ℤ := d (e 1)
  have hc : 0 < c := hfin.1.1 (e 1)
  have hd01 : d (e 0) = 3 * c := by
    have hs := hfin.1.2 (e 0) (e 1)
    rw [hsub 0 1, hsub 1 0] at hs
    have h01 : cartanG 2 0 1 = -1 := by decide
    have h10 : cartanG 2 1 0 = -3 := by decide
    rw [h01, h10] at hs
    dsimp [c]
    omega
  have hd_eq : ∀ b : Fin 2, d (e b) = c * dG2 b := by
    intro b
    fin_cases b <;> dsimp [dG2, c] <;> omega
  have hdj : q * d j = d (e a) * p := by
    have hs := hfin.1.2 j (e a)
    dsimp [p, q]
    linarith
  let s : Fin 3 → Fin n := ![e 0, e 1, j]
  have hs_inj : Function.Injective s := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp [s] at huv ⊢
    all_goals first
      | exact absurd (he huv) (by decide)
      | exact absurd huv (hne _)
      | exact absurd huv.symm (hne _)
  let w : Fin 3 → ℤ := witnessG2 a p q
  obtain ⟨hw_nonneg, hw2_pos, hquad⟩ := witnessG2_ok a p q hpq
  have hform_le : q * cartanForm d A (liftVec s w) ≤ c * quadG2 a p q w := by
    rw [cartanForm_liftVec]
    have hsplit : (∑ u : Fin 3, ∑ v : Fin 3, d (s u) * A (s u) (s v) * w u * w v) =
        (∑ u : Fin 2, ∑ v : Fin 2, d (e u) * A (e u) (e v) * w u.castSucc * w v.castSucc) +
        (∑ u : Fin 2, d (e u) * A (e u) j * w u.castSucc * w 2) +
        (∑ v : Fin 2, d j * A j (e v) * w 2 * w v.castSucc) +
        d j * A j j * w 2 * w 2 := by
      rw [sum_matrix_castSucc]
      have hs2 : s (Fin.last 2) = j := rfl
      have hsc : ∀ u : Fin 2, s u.castSucc = e u := fun u => by fin_cases u <;> rfl
      simp only [hs2, hsc]
      rfl
    rw [hsplit]
    have hcol_le : (∑ u : Fin 2, d (e u) * A (e u) j * w u.castSucc * w 2) ≤
        d (e a) * A (e a) j * w a.castSucc * w 2 :=
      sum_le_single_of_nonpos _ a fun u _ =>
        prod4_nonpos (le_of_lt (hfin.1.1 (e u))) (hgcm.2.1 (e u) j (hne u))
          (hw_nonneg u.castSucc) (hw_nonneg 2)
    have hrow_le : (∑ v : Fin 2, d j * A j (e v) * w 2 * w v.castSucc) ≤
        d j * A j (e a) * w 2 * w a.castSucc :=
      sum_le_single_of_nonpos _ a fun v _ =>
        prod4_nonpos (le_of_lt (hfin.1.1 j)) (hgcm.2.1 j (e v) (hne v).symm)
          (hw_nonneg 2) (hw_nonneg v.castSucc)
    have h22 : A j j = 2 := hgcm.1 j
    have hblock : (∑ u : Fin 2, ∑ v : Fin 2, d (e u) * A (e u) (e v) * w u.castSucc * w v.castSucc) =
        c * (∑ u : Fin 2, ∑ v : Fin 2, dG2 u * cartanG 2 u v * w u.castSucc * w v.castSucc) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hd_eq u, hsub u v]
      ring
    have hq_nonneg : 0 ≤ q := by omega
    have hle1 : q * ((∑ u : Fin 2, ∑ v : Fin 2, d (e u) * A (e u) (e v) * w u.castSucc * w v.castSucc) +
        (∑ u : Fin 2, d (e u) * A (e u) j * w u.castSucc * w 2) +
        (∑ v : Fin 2, d j * A j (e v) * w 2 * w v.castSucc) +
        d j * A j j * w 2 * w 2) ≤
        q * (c * (∑ u : Fin 2, ∑ v : Fin 2, dG2 u * cartanG 2 u v * w u.castSucc * w v.castSucc) +
        d (e a) * A (e a) j * w a.castSucc * w 2 +
        d j * A j (e a) * w 2 * w a.castSucc +
        d j * 2 * w 2 * w 2) := by
      rw [hblock, h22]
      nlinarith
    have hAeaj : A (e a) j = -p := by dsimp [p]; ring
    have hAjea : A j (e a) = -q := by dsimp [q]; ring
    have heq2 : q * (c * (∑ u : Fin 2, ∑ v : Fin 2, dG2 u * cartanG 2 u v * w u.castSucc * w v.castSucc) +
        d (e a) * A (e a) j * w a.castSucc * w 2 +
        d j * A j (e a) * w 2 * w a.castSucc +
        d j * 2 * w 2 * w 2) =
        c * quadG2 a p q w := by
      rw [hAeaj, hAjea]
      dsimp [quadG2]
      have hda := hd_eq a
      linear_combination (w 2 * 2 * w 2 - q * w 2 * w a.castSucc) * hdj +
        (2 * p * (w 2) ^ 2 - 2 * p * q * w a.castSucc * w 2) * hda
    linarith
  have hpos : 0 < cartanForm d A (liftVec s w) := by
    refine hfin.2 _ ⟨j, ?_⟩
    have h2 := liftVec_apply hs_inj w 2
    have hs2 : s 2 = j := rfl
    rw [hs2] at h2
    rw [h2]
    exact ne_of_gt hw2_pos
  have hcq : c * quadG2 a p q w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) hquad
  have hqc : 0 < q * cartanForm d A (liftVec s w) := mul_pos (by omega) hpos
  omega

end OMA.P_mo_361507

theorem OMA.solution : type_of% @OMA.S_mo_361507.main := by
  refine ⟨fun n hn => ?_, fun n hn => ?_, ?_, ?_⟩
  · refine ⟨OMA.P_mo_361507.cartanF_gcm, OMA.P_mo_361507.cartanF_indec,
      OMA.P_mo_361507.cartanF_det_all n (by omega), ?_, ?_, ?_⟩
    · constructor
      · intro hf
        rcases (by omega : n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | hn6
        · rfl
        · exact absurd OMA.P_mo_361507.cartanF_affine_5
            (fun ha => OMA.P_mo_361507.not_finite_of_affine (by omega) hf ha)
        · exact absurd (OMA.P_mo_361507.cartanF_indef_ge_6 hn6)
            (fun hi => OMA.P_mo_361507.not_finite_of_indef hf hi)
      · rintro rfl
        exact OMA.P_mo_361507.cartanF_finite_4
    · constructor
      · intro ha
        rcases (by omega : n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | hn6
        · exact absurd ha (OMA.P_mo_361507.not_finite_of_affine (by omega)
            OMA.P_mo_361507.cartanF_finite_4)
        · rfl
        · exact absurd (OMA.P_mo_361507.cartanF_indef_ge_6 hn6)
            (OMA.P_mo_361507.not_affine_of_indef ha)
      · rintro rfl
        exact OMA.P_mo_361507.cartanF_affine_5
    · constructor
      · intro hi
        rcases (by omega : n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | hn6
        · exact absurd hi (OMA.P_mo_361507.not_finite_of_indef
            OMA.P_mo_361507.cartanF_finite_4)
        · exact absurd hi (OMA.P_mo_361507.not_affine_of_indef
            OMA.P_mo_361507.cartanF_affine_5)
        · exact hn6
      · exact OMA.P_mo_361507.cartanF_indef_ge_6
  · refine ⟨OMA.P_mo_361507.cartanG_gcm, OMA.P_mo_361507.cartanG_indec,
      OMA.P_mo_361507.cartanG_det_all n (by omega), ?_, ?_, ?_⟩
    · constructor
      · intro hf
        rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
        · rfl
        · exact absurd OMA.P_mo_361507.cartanG_affine_3
            (fun ha => OMA.P_mo_361507.not_finite_of_affine (by omega) hf ha)
        · exact absurd (OMA.P_mo_361507.cartanG_indef_ge_4 hn4)
            (fun hi => OMA.P_mo_361507.not_finite_of_indef hf hi)
      · rintro rfl
        exact OMA.P_mo_361507.cartanG_finite_2
    · constructor
      · intro ha
        rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
        · exact absurd ha (OMA.P_mo_361507.not_finite_of_affine (by omega)
            OMA.P_mo_361507.cartanG_finite_2)
        · rfl
        · exact absurd (OMA.P_mo_361507.cartanG_indef_ge_4 hn4)
            (OMA.P_mo_361507.not_affine_of_indef ha)
      · rintro rfl
        exact OMA.P_mo_361507.cartanG_affine_3
    · constructor
      · intro hi
        rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
        · exact absurd hi (OMA.P_mo_361507.not_finite_of_indef
            OMA.P_mo_361507.cartanG_finite_2)
        · exact absurd hi (OMA.P_mo_361507.not_affine_of_indef
            OMA.P_mo_361507.cartanG_affine_3)
        · exact hn4
      · exact OMA.P_mo_361507.cartanG_indef_ge_4
  · exact fun n A d e hn hgcm hindec he hsub =>
      OMA.P_mo_361507.no_F4_in_finite n A d e hn hgcm hindec he hsub
  · exact fun n A d e hn hgcm hindec he hsub =>
      OMA.P_mo_361507.no_G2_in_finite n A d e hn hgcm hindec he hsub
