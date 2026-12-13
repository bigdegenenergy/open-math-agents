import OMAStatements.S_mo_286455

open OMA.S_mo_286455

namespace OMA.P_mo_286455

lemma inverse_product {G : Type*} [Monoid G] {a b a' b' : G}
    (ha : a * a' = 1) (hb : b * b' = 1) :
    (a * b) * (b' * a') = 1 := by
  calc
    (a * b) * (b' * a') = a * ((b * b') * a') := by simp only [mul_assoc]
    _ = 1 := by rw [hb, one_mul, ha]

end OMA.P_mo_286455

open OMA.P_mo_286455
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_286455.main := by
  constructor
  · intro R _ m n _ _ _ _ A B C D _
    exact Matrix.det_fromBlocks₁₁ A B C D
  · intro R _ m n _ _ _ _ A A' B C D S' hAA' hA'A hSS' hS'S
    let S := D - C * A' * B
    let L : Matrix (m ⊕ n) (m ⊕ n) R := Matrix.fromBlocks 1 0 (C * A') 1
    let L' : Matrix (m ⊕ n) (m ⊕ n) R := Matrix.fromBlocks 1 0 (-(C * A')) 1
    let E : Matrix (m ⊕ n) (m ⊕ n) R := Matrix.fromBlocks A 0 0 S
    let E' : Matrix (m ⊕ n) (m ⊕ n) R := Matrix.fromBlocks A' 0 0 S'
    let U : Matrix (m ⊕ n) (m ⊕ n) R := Matrix.fromBlocks 1 (A' * B) 0 1
    let U' : Matrix (m ⊕ n) (m ⊕ n) R := Matrix.fromBlocks 1 (-(A' * B)) 0 1
    have hFactor : Matrix.fromBlocks A B C D = L * E * U := by
      have hAB : A * (A' * B) = B := by
        rw [← Matrix.mul_assoc, hAA', Matrix.one_mul]
      have hCA : C * A' * A = C := by
        rw [Matrix.mul_assoc, hA'A, Matrix.mul_one]
      simp only [L, E, U, S, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add, Matrix.one_mul, Matrix.mul_one, hAB, hCA, ← Matrix.mul_assoc,
        add_sub_cancel]
    have hL : L * L' = 1 := by
      simp [L, L', Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
    have hL' : L' * L = 1 := by
      simp [L, L', Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
    have hE : E * E' = 1 := by
      simp [E, E', S, Matrix.fromBlocks_multiply, hAA', hSS', Matrix.fromBlocks_one]
    have hE' : E' * E = 1 := by
      simp [E, E', S, Matrix.fromBlocks_multiply, hA'A, hS'S, Matrix.fromBlocks_one]
    have hU : U * U' = 1 := by
      simp [U, U', Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
    have hU' : U' * U = 1 := by
      simp [U, U', Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
    refine ⟨U' * (E' * L'), ?_, ?_, ?_⟩
    · rw [hFactor]
      exact inverse_product (inverse_product hL hE) hU
    · rw [hFactor, mul_assoc L E U, ← mul_assoc U' E' L']
      exact inverse_product (inverse_product hU' hE') hL'
    · simp [U', E', L', Matrix.fromBlocks_multiply]
