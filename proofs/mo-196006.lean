import OMAStatements.S_mo_196006
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex

open OMA.S_mo_196006

namespace OMA.P_mo_196006

open Matrix
variable {n : ℕ} {R : Type} [CommRing R]

def colVec (v : Fin n → R) : Matrix (Fin n) (Fin 1) R := fun i _ => v i

def block (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  reindexRingEquiv R finSumFinEquiv (fromBlocks A (colVec v) 0 1)

@[simp] lemma block_cc (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (i j : Fin n) :
    block A v i.castSucc j.castSucc = A i j := by
  simp [block, reindex_apply, submatrix_apply]

@[simp] lemma block_cl (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (i : Fin n) :
    block A v i.castSucc (Fin.last n) = v i := by
  simp [block, reindex_apply, submatrix_apply, colVec]

@[simp] lemma block_last (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (j : Fin (n + 1)) :
    block A v (Fin.last n) j = eLast n R j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [block, reindex_apply, submatrix_apply, eLast]
  · simp [block, reindex_apply, submatrix_apply, eLast, Fin.castSucc_ne_last]

@[simp] lemma block_one : block (1 : Matrix (Fin n) (Fin n) R) 0 = 1 := by
  have h : colVec (0 : Fin n → R) = 0 := rfl
  rw [block, h, fromBlocks_one, map_one]

lemma block_mul (A B : Matrix (Fin n) (Fin n) R) (v w : Fin n → R) :
    block A v * block B w = block (A * B) (A.mulVec w + v) := by
  have h : A * colVec w + colVec v = colVec (A.mulVec w + v) := by
    ext i j
    simp [colVec, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [block, block, block, ← map_mul, fromBlocks_multiply]
  simp [h]

lemma block_unit (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    IsUnit (block A v) ↔ IsUnit A := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det]
  change IsUnit (det (reindex finSumFinEquiv finSumFinEquiv (fromBlocks A (colVec v) 0 1))) ↔ _
  rw [det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]

lemma uni_block (v : Fin n → R) : unipotentEmbed v = block 1 v := by
  ext i j
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simp [unipotentEmbed]
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · simp [unipotentEmbed, a.isLt]
    · simp [unipotentEmbed, a.isLt, b.isLt, one_apply]

lemma levi_block (A : Matrix (Fin n) (Fin n) R) : leviEmbed A = block A 0 := by
  ext i j
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simp [leviEmbed]
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · simp [leviEmbed, a.isLt]
    · simp [leviEmbed, a.isLt, b.isLt]

lemma row_last (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    vecMul (eLast n R) A = A (Fin.last n) := by
  have h : eLast n R = Pi.single (Fin.last n) 1 := by
    ext j
    simp [eLast, Pi.single_apply]
  rw [h, single_one_vecMul, row_apply']

lemma mirabolic_iff (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    IsMirabolic A ↔ vecMul (eLast n R) A = eLast n R ∧ IsUnit A := by
  rw [row_last]
  exact and_congr_left fun _ => ⟨funext, congrFun⟩

lemma row_transport {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (x : ι → K) (i j : ι) (hx : x j ≠ 0) :
    ∃ U : (Matrix ι ι K)ˣ, vecMul (Pi.single i 1) U.val = x := by
  let s : Equiv.Perm ι := Equiv.swap i j
  let P := s.permMatrix K
  have hp : IsUnit P := by
    have hh := (Group.isUnit (s⁻¹ : Equiv.Perm ι)).map (Matrix.permMatrixHom (R := K))
    change IsUnit (Equiv.Perm.permMatrix K ((s⁻¹)⁻¹)) at hh
    simpa [P] using hh
  let M := (1 : Matrix ι ι K).updateRow j x
  have hw : (∑ k, x k • (1 : Matrix ι ι K) k) = x := by
    ext l
    simp [Finset.sum_apply, one_apply, mul_ite]
  have hm : IsUnit M := by
    rw [isUnit_iff_isUnit_det, show M.det = x j by
      rw [show M = (1 : Matrix ι ι K).updateRow j (∑ k, x k • (1 : Matrix ι ι K) k) by rw [hw],
        det_updateRow_sum, det_one, smul_eq_mul, mul_one]]
    exact isUnit_iff_ne_zero.mpr hx
  obtain ⟨U, hU⟩ := hp.mul hm
  refine ⟨U, ?_⟩
  have hs : vecMul (Pi.single i (1 : K)) P = Pi.single j 1 := by
    rw [show P = s.permMatrix K from rfl, vecMul_permMatrix]
    ext l
    have he : s.symm l = i ↔ l = j := by
      rw [Equiv.symm_apply_eq, Equiv.swap_apply_left]
    simp [Function.comp_apply, Pi.single_apply, he]
  rw [hU, ← vecMul_vecMul, hs, single_one_vecMul, row_apply']
  exact updateRow_self

end OMA.P_mo_196006

open OMA.P_mo_196006 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_196006.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n R _
    simp only [mirabolic_iff]
    refine ⟨⟨vecMul_one _, isUnit_one⟩, ?_, ?_⟩
    · rintro M N ⟨hM, uM⟩ ⟨hN, uN⟩
      exact ⟨by rw [← vecMul_vecMul, hM, hN], uM.mul uN⟩
    · rintro M N ⟨hM, _⟩ hMN hNM
      exact ⟨by nth_rewrite 1 [← hM]; rw [vecMul_vecMul, hMN, vecMul_one],
        ⟨⟨N, M, hNM, hMN⟩, rfl⟩⟩
  · intro n R _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [uni_block, levi_block, block_mul, block_one, mirabolic_iff, row_last,
        block_unit, one_mul, mul_one, one_mulVec, mulVec_zero, zero_add, add_zero]
    · intro v w
      exact congrArg (block 1) (add_comm v w)
    · exact fun v => ⟨funext (block_last 1 v), isUnit_one⟩
    · intro v w h
      exact funext fun i => by simpa using congrArg (fun M => M i.castSucc (Fin.last n)) h
    · intro A B
      trivial
    · exact fun A hA => ⟨funext (block_last A 0), hA⟩
    · intro A B h
      ext i j
      simpa using congrArg (fun M => M i.castSucc j.castSucc) h
    · intro A B v h
      rw [h]
    · intro M
      constructor
      · rintro ⟨hr, hu⟩
        let A : Matrix (Fin n) (Fin n) R := fun i j => M i.castSucc j.castSucc
        let v : Fin n → R := fun i => M i.castSucc (Fin.last n)
        have hM : M = block A v := by
          ext i j
          refine Fin.lastCases ?_ (fun a => ?_) i
          · rw [block_last]
            exact congrFun hr j
          · refine Fin.lastCases ?_ (fun b => ?_) j
            · exact (block_cl A v a).symm
            · exact (block_cc A v a b).symm
        rw [hM] at hu
        refine ⟨v, A, (block_unit A v).mp hu, hM, ?_⟩
        intro w B h
        rw [hM] at h
        exact ⟨funext fun i => by
          simpa using (congrArg (fun X => X i.castSucc (Fin.last n)) h).symm,
          Matrix.ext fun i j => by
            simpa using (congrArg (fun X => X i.castSucc j.castSucc) h).symm⟩
      · rintro ⟨v, A, hu, rfl, _⟩
        exact ⟨funext (block_last A v), (block_unit A v).mpr hu⟩
  · intro n K _
    constructor
    · rintro A ξ ⟨U, rfl⟩ hξ h
      apply hξ
      have hh := congrArg (fun x => Matrix.vecMul x U.inv) h
      simpa [vecMul_vecMul, U.val_inv, vecMul_one] using hh
    · intro ξ η hξ hη
      obtain ⟨i, hi⟩ : ∃ i, ξ i ≠ 0 := by simpa [funext_iff] using hξ
      obtain ⟨j, hj⟩ : ∃ j, η j ≠ 0 := by simpa [funext_iff] using hη
      obtain ⟨U, hU⟩ := row_transport ξ i i hi
      obtain ⟨V, hV⟩ := row_transport η i j hj
      refine ⟨U.inv * V.val, U⁻¹.isUnit.mul V.isUnit, ?_⟩
      rw [← hU, vecMul_vecMul, ← mul_assoc, U.val_inv, one_mul, hV]
  · intro n R _ A hA
    rw [mirabolic_iff]
    exact ⟨fun h => ⟨h, hA⟩, And.left⟩
