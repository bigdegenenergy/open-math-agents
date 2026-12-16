import OMAStatements.S_mo_112368

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix OMA.S_mo_112368

namespace OMA.P_mo_112368

private abbrev ChoiMatrix (n : ℕ) :=
  Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ

/-- Reshape each column into an operator. -/
private def columnOperators {n : ℕ} (B : ChoiMatrix n) (k : Fin n × Fin n) : Mat n :=
  Matrix.of fun a p => B (a, p) k

private lemma kraus_single_apply {n : ℕ} (W : Fin n × Fin n → Mat n)
    (a b p q : Fin n) :
    kraus W (Matrix.single p q 1) a b = ∑ k, W k a p * star (W k b q) := by
  simp only [kraus, Matrix.sum_apply, Matrix.mul_assoc]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_apply, Finset.sum_eq_single p]
  · simp
  · intro u _ hu
    rw [Matrix.single_mul_apply_of_ne (1 : ℂ) p q u b hu ((W k)ᴴ), mul_zero]
  · simp

private lemma kraus_columns_apply {n : ℕ} (B : ChoiMatrix n) (a b p q : Fin n) :
    kraus (columnOperators B) (Matrix.single p q 1) a b =
      (B * Bᴴ) (a, p) (b, q) := by
  rw [kraus_single_apply, Matrix.mul_apply]
  rfl

private lemma completion_apply {n r d : ℕ} (X T : Fin r → Mat n) (Y K : Fin d → Mat n)
    (a b p q : Fin n) :
    completion X T Y K (a, p) (b, q) =
      ((∑ i, T i q p • X i) + ∑ j, K j p q • Y j) a b := by
  simp [completion, Matrix.sum_apply, mul_comm]

private lemma pairing_coeff {n r d : ℕ} {X T : Fin r → Mat n} {Y : Fin d → Mat n}
    (hXT : ∀ i i', pairing (X i) (T i') = if i = i' then 1 else 0)
    (hYT : ∀ j i, pairing (Y j) (T i) = 0)
    (c : Fin r → ℂ) (e : Fin d → ℂ) (i : Fin r) :
    pairing ((∑ k, c k • X k) + ∑ j, e j • Y j) (T i) = c i := by
  simp only [pairing, Matrix.add_mul, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  change (∑ k, c k * pairing (X k) (T i)) + ∑ j, e j * pairing (Y j) (T i) = c i
  simp [hXT, hYT, mul_ite]

end OMA.P_mo_112368

open OMA.P_mo_112368

theorem OMA.solution : type_of% @OMA.S_mo_112368.main := by
  classical
  intro n r d X T Y U hX hY hT hU hXT hYT hXU hYU hOne
  constructor
  · rintro ⟨K, hK⟩
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hK.nonneg
    change completion X T Y K = B * Bᴴ at hB
    refine ⟨columnOperators B, fun p q => ?_⟩
    have hBlock :
        kraus (columnOperators B) (Matrix.single p q 1) =
          (∑ i, T i q p • X i) + ∑ j, K j p q • Y j := by
      ext a b
      rw [kraus_columns_apply, ← hB, completion_apply]
    exact ⟨⟨_, _, hBlock⟩, fun i => by rw [hBlock, pairing_coeff hXT hYT]⟩
  · rintro ⟨W, hW⟩
    choose c e hce using fun p q => (hW p q).1
    have hc (p q : Fin n) (i : Fin r) : c p q i = T i q p := by
      have hi := (hW p q).2 i
      rw [hce p q, pairing_coeff hXT hYT] at hi
      exact hi
    let K (j : Fin d) : Mat n := Matrix.of fun p q => e p q j
    let B : ChoiMatrix n := Matrix.of fun u k => W k u.1 u.2
    have hBW : columnOperators B = W := by
      funext k a p
      rfl
    refine ⟨K, ?_⟩
    have hGram : completion X T Y K = B * Bᴴ := by
      ext ⟨a, p⟩ ⟨b, q⟩
      rw [completion_apply, ← kraus_columns_apply, hBW, hce p q]
      simp only [hc, K, Matrix.of_apply]
    rw [hGram]
    exact Matrix.posSemidef_self_mul_conjTranspose B
