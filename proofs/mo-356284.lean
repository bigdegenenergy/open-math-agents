import OMAStatements.S_mo_356284

open OMA.S_mo_356284
open Polynomial Matrix

namespace OMA.P_mo_356284

theorem annihilate (K A : Type) [CommRing K] [CommRing A] [Algebra K A]
    (d : Nat) (e : Fin d → A) (c : Fin d → K) (v : A) (M : Matrix (Fin d) (Fin d) K)
    (hc : ∑ i, c i • e i = 1) (hv : ∀ j, v * e j = ∑ i, M i j • e i) :
    aeval v M.charpoly = 0 := by
  let N := Matrix.scalar (Fin d) v - M.map (algebraMap K A)
  have hscalar : Matrix.scalar (Fin d) v = v • (1 : Matrix (Fin d) (Fin d) A) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar, Matrix.diagonal_apply, Matrix.one_apply, hij]
  have hN : e ᵥ* N = 0 := by
    change e ᵥ* (Matrix.scalar (Fin d) v - M.map (algebraMap K A)) = 0
    rw [vecMul_sub, hscalar, vecMul_smul, vecMul_one, sub_eq_zero]
    funext j
    simpa only [Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, Matrix.map_apply,
      Algebra.smul_def, mul_comm] using hv j
  have hdet : N.det • e = 0 := by
    rw [← vecMul_one e, ← vecMul_smul, ← mul_adjugate, ← vecMul_vecMul, hN, zero_vecMul]
  have hmul (i : Fin d) : N.det * e i = 0 := congrFun hdet i
  rw [aeval_def, eval₂_eq_eval_map, ← charpoly_map, eval_charpoly]
  change N.det = 0
  calc
    N.det = N.det * ∑ i, c i • e i := by rw [hc, mul_one]
    _ = 0 := by simp [Finset.mul_sum, Algebra.smul_def, mul_left_comm N.det, hmul]

theorem bezout {R : Type} [CommRing R] (m n : Nat) (h : 0 < m + n)
    (P Q : Polynomial R) (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ n) :
    ∃ A B : Polynomial R, A * P + B * Q = C (sylvesterResultant m n P Q) := by
  let z : Fin (m + n) := ⟨0, h⟩
  let M := sylvesterMatrix m n P Q
  let F : Fin (m + n) → Polynomial R := fun r =>
    if r.val < n then X ^ r.val * P else X ^ (r.val - n) * Q
  let a : Fin (m + n) → Polynomial R := fun r => C (M.adjugate z r)
  have hrow (r j : Fin (m + n)) : (F r).coeff j.val = M r j := by
    by_cases hr : r.val < n <;> simp [F, M, sylvesterMatrix, hr, coeff_X_pow_mul']
  have hout (r : Fin (m + n)) (j : Nat) (hj : m + n ≤ j) : (F r).coeff j = 0 := by
    have hr := r.isLt
    dsimp only [F]
    split_ifs with ht
    · rw [coeff_X_pow_mul', if_pos (by omega)]
      apply coeff_eq_zero_of_natDegree_lt
      omega
    · rw [coeff_X_pow_mul', if_pos (by omega)]
      apply coeff_eq_zero_of_natDegree_lt
      omega
  have hsum : ∑ r, a r * F r = C M.det := by
    ext j
    simp only [finsetSum_coeff, a, coeff_C_mul]
    by_cases hj : j < m + n
    · let k : Fin (m + n) := ⟨j, hj⟩
      change (∑ r, M.adjugate z r * (F r).coeff k.val) = _
      simp_rw [hrow]
      rw [← Matrix.mul_apply, adjugate_mul]
      by_cases hk : j = 0
      · subst j
        have he : k = z := Fin.ext rfl
        simp [he]
      · have he : z ≠ k := fun e => hk (congrArg Fin.val e).symm
        simp [Matrix.one_apply, he, coeff_C, hk]
    · have hj0 : j ≠ 0 := by omega
      simp [hout _ _ (by omega : m + n ≤ j), coeff_C, hj0]
  let A : Polynomial R := ∑ r : Fin (m + n), if r.val < n then a r * X ^ r.val else 0
  let B : Polynomial R := ∑ r : Fin (m + n), if r.val < n then 0 else a r * X ^ (r.val - n)
  refine ⟨A, B, ?_⟩
  change A * P + B * Q = C M.det
  rw [← hsum]
  simp only [A, B, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : r.val < n <;> simp [F, hr, mul_assoc]

theorem clear_eval {D E : Type} [CommRing D] [CommRing E] (ι : D →+* E)
    (d : Nat) (a b : Fin (d + 1) → D) (binv : Fin (d + 1) → E)
    (hb : ∀ j, ι (b j) * binv j = 1) (v : E) :
    (clearDenomPoly d a b).eval₂ ι v =
      ι (∏ l, b l) * ∑ j, ι (a j) * binv j * v ^ j.val := by
  rw [clearDenomPoly, eval₂_finsetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hp := Finset.prod_erase_mul Finset.univ b (Finset.mem_univ j)
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul]
  rw [← hp, map_mul]
  calc
    ι (a j) * ι (∏ l ∈ Finset.univ.erase j, b l) * v ^ j.val =
        (ι (a j) * ι (∏ l ∈ Finset.univ.erase j, b l) * v ^ j.val) * 1 := by rw [mul_one]
    _ = _ := by rw [← hb j]; ring

theorem clear_nonzero {D : Type} [CommRing D] [IsDomain D] (d : Nat)
    (a b : Fin (d + 1) → D) (hb : ∀ l, b l ≠ 0) (ha : ∃ k, a k ≠ 0) :
    clearDenomPoly d a b ≠ 0 := by
  obtain ⟨k, hk⟩ := ha
  have hcoeff : (clearDenomPoly d a b).coeff k.val = a k * ∏ l ∈ Finset.univ.erase k, b l := by
    simp only [clearDenomPoly, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      exact if_neg (fun h => hj (Fin.ext h.symm))
    · simp
  intro hz
  rw [hz, coeff_zero] at hcoeff
  exact mul_ne_zero hk (Finset.prod_ne_zero_iff.mpr fun l _ => hb l) hcoeff.symm

theorem concrete (R : Type) [CommRing R] (v₁ v₂ w : R) :
    sylvesterResultant 2 2 (X ^ 2 + C v₁ * X + C v₂) (X ^ 2 - C (v₂ + w)) =
      4 * v₂ ^ 2 + (4 * w - v₁ ^ 2) * v₂ + (w ^ 2 - v₁ ^ 2 * w) := by
  rw [sylvesterResultant, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  repeat rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply]
  norm_num only [sylvesterMatrix, Fin.succAbove, Fin.lt_def, Fin.val_ofNat, Fin.val_one,
    Fin.val_zero, Fin.val_succ, Fin.val_castSucc, coeff_add, coeff_sub, coeff_X_pow,
    coeff_C_mul_X, coeff_C, ite_true, ite_false,
    show ((2 : Fin 3) : Nat) = 2 from rfl,
    show ((2 : Fin 4) : Nat) = 2 from rfl]
  ring

end OMA.P_mo_356284

open OMA.P_mo_356284

theorem OMA.solution : type_of% @OMA.S_mo_356284.main := by
  refine ⟨?_, ?_, ?_, (fun D _ _ => clear_nonzero (D := D)), concrete, ?_⟩
  · intro K A _ _ _ d e c v M hc hv
    exact ⟨charpoly_monic M, annihilate K A d e c v M hc hv⟩
  · intro R _ m n h P Q hP hQ
    have hb := bezout m n h P Q hP hQ
    refine ⟨hb, ?_⟩
    obtain ⟨A, B, hab⟩ := hb
    intro S _ φ y hyP hyQ
    have he := congrArg (fun p : Polynomial R => p.eval₂ φ y) hab
    simpa only [eval₂_add, eval₂_mul, eval₂_C, hyP, hyQ, mul_zero, add_zero] using he.symm
  · intro D E _ _ ι d a b binv hb
    refine ⟨clear_eval ι d a b binv hb, ?_⟩
    intro v hv
    rw [clear_eval ι d a b binv hb, hv, mul_zero]
  · intro R _ v₁ v₂ v₃ w h₁ h₂
    linear_combination (2 * v₂ + w - v₁ * v₃) * h₁ +
      (v₁ ^ 2 - (2 * v₂ + w - v₁ * v₃)) * h₂
