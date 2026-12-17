import OMAStatements.S_mo_101538
import Mathlib

open OMA.S_mo_101538
namespace OMA.P_mo_101538

lemma fsum : ∀ {n : Nat} (f : Fin n → Int), finSumInt f = ∑ i, f i
  | 0, _ => rfl
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, ← fsum]; rfl

lemma mm {n : Nat} (A B : Mat n Int) :
    Matrix.of (matMul A B) = Matrix.of A * Matrix.of B := by
  ext i j; simp [matMul, fsum, Matrix.mul_apply]

lemma blk {g : Nat} (M : Mat (g+g) Int) (X : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (h : ∀ x y, M (finSumFinEquiv x) (finSumFinEquiv y) = X x y) :
    Matrix.of M = X.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i j
  rw [Matrix.submatrix_apply, ← h]; simp

lemma rIM {g : Nat} (H : Mat g Int) :
    Matrix.of (realInvMat H) =
      (Matrix.fromBlocks 1 (Matrix.of H) 0 (-1)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  apply blk
  intro x y
  cases x <;> cases y <;> simp [realInvMat, Matrix.one_apply, Fin.ext_iff] <;> split_ifs <;> simp_all

lemma rJ (g : Nat) :
    Matrix.of (sympJ g) =
      (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  apply blk
  intro x y
  cases x <;> cases y <;> simp [sympJ, Matrix.one_apply, Fin.ext_iff] <;> split_ifs <;> simp_all

lemma rId (n : Nat) : Matrix.of (matId n) = 1 := by
  ext i j; simp [matId, Matrix.one_apply]

lemma subinj {g : Nat} (X Y : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    X.submatrix finSumFinEquiv.symm finSumFinEquiv.symm = Y.submatrix finSumFinEquiv.symm finSumFinEquiv.symm ↔ X = Y :=
  (Matrix.reindex finSumFinEquiv finSumFinEquiv).injective.eq_iff

lemma subneg {g : Nat} (X : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    -(X.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) = (-X).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl

lemma part1a (g : Nat) (H : Mat g Int) : matMul (realInvMat H) (realInvMat H) = matId (g + g) := by
  apply Matrix.of.injective
  rw [mm, rIM, Matrix.submatrix_mul_equiv, rId, ← Matrix.submatrix_one_equiv finSumFinEquiv.symm, subinj,
    Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

lemma part1b (g : Nat) (H : Mat g Int) :
    matMul (matMul (matTranspose (realInvMat H)) (sympJ g)) (realInvMat H) = matNeg (sympJ g) ↔ IsSymmetric H := by
  have ht : Matrix.of (matTranspose (realInvMat H)) = Matrix.transpose (Matrix.of (realInvMat H)) := rfl
  have hn : Matrix.of (matNeg (sympJ g)) = -(Matrix.of (sympJ g)) := rfl
  rw [← Matrix.of.injective.eq_iff, mm, mm, ht, hn, rIM, rJ, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    subneg, subinj, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_inj]
  simp
  constructor
  · intro h i j
    have := congrFun (congrFun h i) j
    simp at this
    omega
  · intro h
    ext i j
    simp [h i j]

lemma evenIff {g : Nat} (H : Mat g Int) :
    IsEvenMat H ↔ ∃ C : Mat g Int, Matrix.of H = (2:ℤ) • Matrix.of C := by
  constructor
  · intro h
    choose C hC using h
    exact ⟨C, by ext i j; simp [hC i j]⟩
  · rintro ⟨C, hC⟩ i j
    exact ⟨C i j, by have := congrFun (congrFun hC i) j; simpa using this⟩

lemma sA {g : Nat} (A B H : Mat g Int) : Matrix.of (sympAct A B H) =
    Matrix.of A * Matrix.of H * Matrix.transpose (Matrix.of A) + (2:ℤ) • Matrix.of B := by
  have e1 : Matrix.of (sympAct A B H) =
      Matrix.of (matMul (matMul A H) (matTranspose A)) + Matrix.of (matScale 2 B) := rfl
  rw [e1, mm, mm]
  have e2 : Matrix.of (matTranspose A) = Matrix.transpose (Matrix.of A) := rfl
  have e3 : Matrix.of (matScale 2 B) = (2:ℤ) • Matrix.of B := by
    ext i j; simp [matScale]
  rw [e2, e3]

lemma part3a (g : Nat) (A B H : Mat g Int) (hA : IsGLInt A) :
    IsEvenMat (sympAct A B H) ↔ IsEvenMat H := by
  obtain ⟨Ainv, h1, _⟩ := hA
  have hI : Matrix.of Ainv * Matrix.of A = 1 := by rw [← mm, h1, rId]
  rw [evenIff, evenIff]
  constructor
  · rintro ⟨C, hC⟩
    rw [sA] at hC
    have hAHA : Matrix.of A * Matrix.of H * Matrix.transpose (Matrix.of A) =
        (2:ℤ) • (Matrix.of C - Matrix.of B) := by
      rw [smul_sub, ← hC]; abel
    refine ⟨(Matrix.of Ainv * (Matrix.of C - Matrix.of B) * Matrix.transpose (Matrix.of Ainv) :
      Matrix (Fin g) (Fin g) ℤ), ?_⟩
    show Matrix.of H = (2:ℤ) • (Matrix.of Ainv * (Matrix.of C - Matrix.of B) * Matrix.transpose (Matrix.of Ainv))
    calc Matrix.of H = (Matrix.of Ainv * Matrix.of A) * Matrix.of H *
          Matrix.transpose (Matrix.of Ainv * Matrix.of A) := by rw [hI]; simp
      _ = Matrix.of Ainv * (Matrix.of A * Matrix.of H * Matrix.transpose (Matrix.of A)) *
          Matrix.transpose (Matrix.of Ainv) := by rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
      _ = Matrix.of Ainv * ((2:ℤ) • (Matrix.of C - Matrix.of B)) * Matrix.transpose (Matrix.of Ainv) := by
          rw [hAHA]
      _ = _ := by rw [Matrix.mul_smul, Matrix.smul_mul]
  · rintro ⟨C, hC⟩
    refine ⟨(Matrix.of A * Matrix.of C * Matrix.transpose (Matrix.of A) + Matrix.of B :
      Matrix (Fin g) (Fin g) ℤ), ?_⟩
    show Matrix.of (sympAct A B H) = (2:ℤ) • (Matrix.of A * Matrix.of C * Matrix.transpose (Matrix.of A) + Matrix.of B)
    rw [sA, hC, Matrix.mul_smul, Matrix.smul_mul, smul_add]

lemma part3b (g : Nat) (H : Mat g Int) :
    (∃ B : Mat g Int, IsSymmetric B ∧ sympAct (matId g) B H = matZero g) ↔
      (IsSymmetric H ∧ IsEvenMat H) := by
  have key : ∀ (B : Mat g Int) i j, sympAct (matId g) B H i j = H i j + 2 * B i j := by
    intro B i j
    have := congrFun (congrFun (sA (matId g) B H) i) j
    rw [rId] at this
    simpa using this
  constructor
  · rintro ⟨B, hB, hz⟩
    have hz' : ∀ i j, H i j + 2 * B i j = 0 := by
      intro i j; rw [← key]; exact congrFun (congrFun hz i) j
    refine ⟨fun i j => ?_, fun i j => ⟨-B i j, ?_⟩⟩
    · have := hz' i j; have := hz' j i; have := hB i j; omega
    · have := hz' i j; omega
  · rintro ⟨hs, he⟩
    choose C hC using he
    refine ⟨fun i j => -C i j, fun i j => ?_, ?_⟩
    · have := hC i j; have := hC j i; have := hs i j; dsimp only; omega
    · funext i j
      rw [key]
      have := hC i j
      show H i j + 2 * (-C i j) = 0
      omega

lemma even0 (g : Nat) : IsEvenMat (matZero g) := fun _ _ => ⟨0, rfl⟩

end OMA.P_mo_101538

open OMA.P_mo_101538

theorem OMA.solution : type_of% @OMA.S_mo_101538.main := by
  refine ⟨fun g H => ⟨part1a g H, part1b g H⟩, ?_, ⟨fun g A B H hA => part3a g A B H hA, part3b⟩, ?_, ?_⟩
  · intro g k _ h2
    have h2' : (2:k) ≠ 0 := by exact_mod_cast h2
    refine ⟨fun H Z => ?_, fun Z => ?_⟩
    · unfold IsRealPeriodFor
      refine forall_congr' fun i => forall_congr' fun j => ?_
      push_cast
      constructor <;> intro h <;> linear_combination h
    · unfold IsRealPeriodFor IsPurelyImaginary
      refine forall_congr' fun i => forall_congr' fun j => ?_
      simp only [matZero, Int.cast_zero, add_zero]
      constructor
      · intro h
        have : (2:k) * Z.re i j = 0 := by linear_combination h
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd h' h2'
        · exact h'
      · intro h; rw [h]; simp
  · refine ⟨fun _ _ => rfl, fun A B hA h => ?_⟩
    have he := (part3a 1 A B rhombicH1 hA).1 (h ▸ even0 1)
    obtain ⟨m, hm⟩ := he 0 0
    change (1:Int) = 2 * m at hm
    omega
  · refine ⟨by unfold IsSymmetric nonDividingH2; decide, fun A B hA h => ?_⟩
    have he := (part3a 2 A B nonDividingH2 hA).1 (h ▸ even0 2)
    obtain ⟨m, hm⟩ := he 0 1
    have h01 : nonDividingH2 0 1 = 1 := by decide
    rw [h01] at hm
    omega
