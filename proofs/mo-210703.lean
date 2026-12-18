import OMAStatements.S_mo_210703
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Matrix.Basis

open Matrix Polynomial OMA.S_mo_210703

namespace OMA.P_mo_210703

variable {R : Type*} [CommRing R] {r : ℕ}

def shift (k : ℕ) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => if i.val + k = j.val then 1 else 0

lemma leftShift (k : ℕ) (A : Matrix (Fin r) (Fin r) R) (i j : Fin r) :
    (shift (R := R) (r := r) k * A : Matrix (Fin r) (Fin r) R) i j = if h : i.val + k < r then A ⟨i.val + k, h⟩ j else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases h : i.val + k < r
  · rw [dif_pos h, Finset.sum_eq_single (⟨i.val + k, h⟩ : Fin r)]
    · simp [shift]
    · intro b _ hb
      have hb' : i.val + k ≠ b.val := fun he => hb (Fin.ext he.symm)
      simp [shift, hb']
    · simp
  · rw [dif_neg h]
    exact Finset.sum_eq_zero fun b _ => by simp [shift, show i.val + k ≠ b.val by omega]

lemma rightShift (k : ℕ) (A : Matrix (Fin r) (Fin r) R) (i j : Fin r) :
    (A * shift (R := R) (r := r) k : Matrix (Fin r) (Fin r) R) i j = if h : k ≤ j.val then A i ⟨j.val - k, by omega⟩ else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases h : k ≤ j.val
  · rw [dif_pos h, Finset.sum_eq_single (⟨j.val - k, by omega⟩ : Fin r)]
    · simp [shift, show j.val - k + k = j.val by omega]
    · intro b _ hb
      have hb' : b.val ≠ j.val - k := fun he => hb (Fin.ext he)
      simp [shift, show b.val + k ≠ j.val by omega]
    · simp
  · rw [dif_neg h]
    exact Finset.sum_eq_zero fun b _ => by simp [shift, show b.val + k ≠ j.val by omega]

lemma shiftAdd (a b : ℕ) :
    (shift a * shift b : Matrix (Fin r) (Fin r) R) = shift (a + b) := by
  ext i j
  rw [leftShift]
  by_cases h : i.val + a < r
  · simp [h, shift, Nat.add_assoc]
  · simp [h, shift, show i.val + (a + b) ≠ j.val by omega]

lemma shiftPow (k : ℕ) : regNilp r R ^ k = shift k := by
  induction k with
  | zero => ext i j; simp [shift, Matrix.one_apply, Fin.ext_iff]
  | succ k ih => rw [pow_succ, ih, show regNilp r R = shift 1 from rfl, shiftAdd]

lemma toeplitzSum (c : Fin r → R) (i j : Fin r) :
    (∑ k : Fin r, c k • shift k.val) i j =
      if h : i.val ≤ j.val then c ⟨j.val - i.val, by omega⟩ else 0 := by
  classical
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  by_cases h : i.val ≤ j.val
  · rw [dif_pos h, Finset.sum_eq_single (⟨j.val - i.val, by omega⟩ : Fin r)]
    · simp [shift, show i.val + (j.val - i.val) = j.val by omega]
    · intro b _ hb
      have hb' : b.val ≠ j.val - i.val := fun he => hb (Fin.ext he)
      simp [shift, show i.val + b.val ≠ j.val by omega]
    · simp
  · rw [dif_neg h]
    exact Finset.sum_eq_zero fun b _ => by simp [shift, show i.val + b.val ≠ j.val by omega]

lemma toeplitzRep (A : Matrix (Fin r) (Fin r) R) (h : Commute A (regNilp r R)) :
    ∃ c : Fin r → R, A = ∑ k : Fin r, c k • shift k.val := by
  cases r with
  | zero => exact ⟨Fin.elim0, Subsingleton.elim _ _⟩
  | succ r =>
    refine ⟨A 0, ?_⟩
    ext i j
    have hi := congrArg (fun M : Matrix (Fin (r+1)) (Fin (r+1)) R => M 0 j)
      (h.pow_right i.val).eq
    change (A * regNilp (r+1) R ^ i.val) 0 j = (regNilp (r+1) R ^ i.val * A) 0 j at hi
    rw [shiftPow (R := R), leftShift i.val A 0 j, rightShift i.val A 0 j] at hi
    simpa [toeplitzSum, i.isLt] using hi.symm

lemma sumsCommute (c e : Fin r → R) :
    Commute (∑ k : Fin r, c k • (shift k.val : Matrix (Fin r) (Fin r) R))
      (∑ k : Fin r, e k • (shift k.val : Matrix (Fin r) (Fin r) R)) := by
  apply Commute.sum_left
  intro i _
  apply Commute.sum_right
  intro j _
  simp only [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, shiftAdd, smul_smul]
  rw [Nat.add_comm i.val j.val, mul_comm (c i)]

lemma coeffLeft (d : ℕ) (A : Matrix (Fin r) (Fin r) R)
    (M : Matrix (Fin r) (Fin r) R[X]) :
    leadingCoeffMatrix d (A.map C * M) = A * leadingCoeffMatrix d M := by
  ext i j
  simp [leadingCoeffMatrix, Matrix.mul_apply, finsetSum_coeff, coeff_C_mul]

lemma coeffRight (d : ℕ) (A : Matrix (Fin r) (Fin r) R)
    (M : Matrix (Fin r) (Fin r) R[X]) :
    leadingCoeffMatrix d (M * A.map C) = leadingCoeffMatrix d M * A := by
  ext i j
  simp [leadingCoeffMatrix, Matrix.mul_apply, finsetSum_coeff, coeff_mul_C]

lemma spectral (d : ℕ) (c : Fin r → R[X]) :
    (beauvilleSlice r d c).charpoly =
      X ^ r - ∑ j : Fin r, C (c j * (X ^ d) ^ (r - 1 - j.val)) * X ^ j.val := by
  classical
  induction r with
  | zero => simp [Matrix.charpoly, Matrix.det_fin_zero]
  | succ n ih =>
    cases n with
    | zero => simp [Matrix.charpoly, Matrix.det_unique, beauvilleSlice]
    | succ n =>
      let A := (beauvilleSlice (n+2) d c).charmatrix
      change A.det = _
      have entry (i j : Fin (n+2)) :
          A i j = (if i = j then X else 0) -
            C (if i.val + 1 = n+2 then c j else if i.val + 1 = j.val then X ^ d else 0) := by
        simp [A, Matrix.charmatrix_apply, Matrix.diagonal_apply, beauvilleSlice]
      have small : A.submatrix Fin.succ Fin.succ =
          (beauvilleSlice (n+1) d (c ∘ Fin.succ)).charmatrix := by
        ext i j
        simp only [submatrix_apply, entry, Matrix.charmatrix_apply, Matrix.diagonal_apply,
          beauvilleSlice, Matrix.of_apply, Function.comp_apply, Fin.val_succ, Fin.succ_inj]
        simp only [show (i.val + 1 + 1 = n+2) ↔ (i.val + 1 = n+1) by omega,
          show (i.val + 1 + 1 = j.val + 1) ↔ (i.val + 1 = j.val) by omega]
      have off : (A.submatrix Fin.castSucc Fin.succ).det = (-C (X ^ d : R[X])) ^ (n+1) := by
        rw [Matrix.det_of_isLowerTriangular]
        · simp [entry, show ∀ i : Fin (n+1), (i.castSucc : Fin (n+2)) ≠ i.succ by
            intro i h; have := congrArg Fin.val h; simp at this,
            show ∀ i : Fin (n+1), i.val ≠ n+1 by intro i; omega]
        · intro i j h
          have h' : i.val < j.val := h
          have hn : (i.castSucc : Fin (n+2)) ≠ j.succ := fun he => by
            have := congrArg Fin.val he
            simp at this
            omega
          simp [entry, hn, show i.val ≠ n+1 by omega, show i.val ≠ j.val by omega]
      have e0 : A 0 0 = X := by simp [entry]
      have elast : A (Fin.last (n+1)) 0 = -C (c 0) := by
        have h : Fin.last (n+1) ≠ (0 : Fin (n+2)) := by
          intro he
          have := congrArg Fin.val he
          simp at this
        simp [entry, h]
      have sign : (-1 : R[X][X]) ^ (n+1) * (-1) ^ (n+1) = 1 := by
        rcases neg_one_pow_eq_or (R[X][X]) (n+1) with h | h <;> rw [h] <;> norm_num
      have lastTerm : (-1 : R[X][X]) ^ (n+1) * (-C (c 0)) *
          (-C (X ^ d : R[X])) ^ (n+1) = -C (c 0 * (X ^ d) ^ (n+1)) := by
        rw [neg_pow (C (X ^ d : R[X])) (n+1), map_mul,
          map_pow (C : R[X] →+* R[X][X]) (X ^ d) (n+1)]
        calc
          _ = -(((-1 : R[X][X]) ^ (n+1) * (-1) ^ (n+1)) *
              (C (c 0) * C (X ^ d : R[X]) ^ (n+1))) := by ring
          _ = _ := by rw [sign, one_mul]
      have stepSum : X * (∑ j : Fin (n+1),
          C (c j.succ * (X ^ d) ^ (n+1-1-j.val)) * X ^ j.val) =
          ∑ j : Fin (n+1), C (c j.succ * (X ^ d) ^ (n+2-1-j.succ.val)) * X ^ j.succ.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h : n+2-1-j.succ.val = n+1-1-j.val := by simp only [Fin.val_succ]; omega
        rw [h, Fin.val_succ, pow_succ]
        ring
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_castSucc, Finset.sum_eq_single (0 : Fin (n+1))]
      · simp only [Fin.castSucc_zero, Fin.val_zero, pow_zero, one_mul, e0, Fin.succAbove_zero,
          Fin.succAbove_last, Fin.val_last, small, off, elast, lastTerm]
        change X * (beauvilleSlice (n+1) d (c ∘ Fin.succ)).charpoly +
          (-C (c 0 * (X ^ d) ^ (n+1))) = _
        rw [ih, mul_sub]
        simp only [Function.comp_apply]
        rw [stepSum]
        conv_rhs => rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, pow_zero, mul_one]
        rw [pow_succ' (X : R[X][X]) (n+1), ← sub_eq_add_neg, sub_sub]
        exact congrArg (fun p => X * X ^ (n+1) - p) (add_comm _ _)
      · intro b _ hb
        have hn : (b.castSucc : Fin (n+2)) ≠ 0 := by simpa using hb
        simp [entry, hn, show b.val ≠ n+1 by omega]
      · simp

end OMA.P_mo_210703

open OMA.P_mo_210703

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_210703.main := by
  refine ⟨?_, ?_, ⟨?_, fun _ _ _ d c => spectral d c, ?_⟩, ?_⟩
  · intro R _ r d g M
    let f := Matrix.GeneralLinearGroup.map (n := Fin r) (Polynomial.C : R →+* R[X])
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨c, hc⟩
      change (f g).val * M * ((f g)⁻¹).val = M
      have hf : (f g).val = C (c : R) • (1 : Matrix (Fin r) (Fin r) R[X]) := by
        change g.val.map C = _
        rw [hc, Matrix.map_smul' _ _ _ (map_mul _)]
        exact congrArg (fun A : Matrix (Fin r) (Fin r) R[X] => C (c : R) • A)
          ((C : R →+* R[X]).mapMatrix.map_one)
      calc
        (f g).val * M * ((f g)⁻¹).val = M * ((f g).val * ((f g)⁻¹).val) := by
          rw [← Matrix.mul_assoc, hf, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
        _ = M := by simp
    · intro h i j
      unfold conjPoly
      simp only [Matrix.mul_apply, Matrix.map_apply]
      refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
      refine (natDegree_mul_C_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun l _ => ?_)
      exact (natDegree_C_mul_le _ _).trans (h l k)
    · unfold conjPoly
      rw [coeffRight, coeffLeft]
    · change ((f g).val * M * ((f g)⁻¹).val).charpoly = M.charpoly
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
      simp
  · intro R _ r
    refine ⟨?_, ?_, ?_⟩
    · rw [shiftPow]
      ext i j
      simp [shift, show i.val + r ≠ j.val by omega]
    · intro A
      constructor
      · intro h
        obtain ⟨c, rfl⟩ := toeplitzRep A h
        exact ⟨c, toeplitzSum c⟩
      · rintro ⟨c, hc⟩
        have hA : A = ∑ k : Fin r, c k • shift k.val := by
          ext i j
          rw [hc, toeplitzSum]
        rw [hA]
        apply Commute.sum_left
        intro i _
        simp only [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul,
          show regNilp r R = shift 1 from rfl, shiftAdd, Nat.add_comm i.val 1]
    · intro A B hA hB
      obtain ⟨c, rfl⟩ := toeplitzRep A hA
      obtain ⟨e, rfl⟩ := toeplitzRep B hB
      exact sumsCommute c e
  · intro R _ r d c h
    constructor
    · intro i j
      simp only [beauvilleSlice, Matrix.of_apply]
      split
      · exact (h j).le
      · split
        · exact natDegree_X_pow_le d
        · simp
    · ext i j
      have hij : i.val + 1 = r → i.val + 1 ≠ j.val := fun he => by omega
      simp only [leadingCoeffMatrix, beauvilleSlice, regNilp, Matrix.of_apply]
      split
      · rename_i he
        simp [hij he, coeff_eq_zero_of_natDegree_lt (h j)]
      · split <;> simp
  · intro R _ _ r d c e h
    simp only [spectral] at h
    have hs := sub_right_injective h
    funext j
    have hj := congrArg (fun p : R[X][X] => p.coeff j.val) hs
    simp only [finsetSum_coeff, coeff_C_mul_X_pow] at hj
    have same (a : Fin r → R[X]) :
        (∑ k : Fin r, if j.val = k.val then a k else 0) = a j := by
      classical
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [show j.val ≠ b.val from fun he => hb (Fin.ext he.symm)]
      · simp
    simp only [same, ← pow_mul] at hj
    exact (isRegular_X_pow _).right.eq_iff.mp hj
  · intro R _ _ r h
    let i : Fin r := ⟨0, by omega⟩
    let j : Fin r := ⟨1, by omega⟩
    have hij : i ≠ j := fun he => Nat.zero_ne_one (congrArg Fin.val he)
    let E := Matrix.single i j (1 : R)
    let F := Matrix.single j i (1 : R)
    have ee : E * E = 0 := Matrix.single_mul_single_of_ne (1 : R) i j i hij.symm 1
    have ff : F * F = 0 := Matrix.single_mul_single_of_ne (1 : R) j i j hij 1
    let g : GL (Fin r) R := ⟨1+E, 1-E, by simp [add_mul, mul_sub, ee],
      by simp [sub_mul, mul_add, ee]⟩
    let k : GL (Fin r) R := ⟨1+F, 1-F, by simp [add_mul, mul_sub, ff],
      by simp [sub_mul, mul_add, ff]⟩
    refine ⟨0, zero_pow (by omega), g, k, by simp, by simp, ?_⟩
    intro he
    have hh := congrArg (fun u : GL (Fin r) R => u.val i i) he
    change ((1+E)*(1+F)) i i = ((1+F)*(1+E)) i i at hh
    simp [add_mul, mul_add, E, F, Matrix.single_mul_single_same, Matrix.single_apply,
      Matrix.add_apply, hij, hij.symm] at hh
