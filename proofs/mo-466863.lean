import OMAStatements.S_mo_466863

open OMA.S_mo_466863

namespace OMA.P_mo_466863

noncomputable def entries (j : Fin 2) : Fin 2 → ℝ :=
  if j = 0 then ![1 / 4, -(1 / 4)] else ![3 / 4, -(3 / 4)]

noncomputable def residues (j : Fin 2) : Mat 2 :=
  Matrix.diagonal fun r => (entries j r : ℂ)

lemma residues_nonresonant (j : Fin 2) : Nonresonant (residues j) := by
  intro a ha b hb k hk
  rw [residues, spectrum_diagonal] at ha hb
  obtain ⟨r, rfl⟩ := ha
  obtain ⟨s, rfl⟩ := hb
  have h : entries j r - entries j s = (k : ℝ) := by
    simpa only [← Complex.ofReal_sub, Complex.ofReal_re, Complex.intCast_re] using
      congrArg Complex.re hk
  have twice : ((2 * k : ℤ) : ℝ) = 2 * (entries j r - entries j s) := by
    push_cast
    rw [h]
  fin_cases j <;> fin_cases r <;> fin_cases s <;>
    norm_num [entries] at twice <;> norm_cast at twice <;> omega

lemma determinant_of_sameOrbit {n : ℕ} {A B : Mat n} (h : SameOrbit A B) :
    B.det = A.det := by
  obtain ⟨g, rfl⟩ := h
  exact Matrix.det_units_conj g A

lemma no_additive_tuple (B : AdditiveTuples residues) : False := by
  have hsum := B.property.2
  rw [Fin.sum_univ_two] at hsum
  have hneg : B.val 1 = -B.val 0 := eq_neg_of_add_eq_zero_right hsum
  have hdet : (residues 1).det = (residues 0).det := by
    rw [← determinant_of_sameOrbit (B.property.1 1), hneg, Matrix.det_neg]
    simpa using determinant_of_sameOrbit (B.property.1 0)
  norm_num [residues, Matrix.det_diagonal, Fin.prod_univ_two, entries] at hdet

lemma exp_residues (j : Fin 2) : localExponential (residues j) =
    Matrix.diagonal (fun r =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (entries j r : ℂ))) := by
  rw [localExponential, residues, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  rw [Pi.exp_def]
  simp only [← Complex.exp_eq_exp_ℂ, Pi.smul_apply, smul_eq_mul]

lemma product_of_exponentials :
    localExponential (residues 0) * localExponential (residues 1) = 1 := by
  rw [exp_residues, exp_residues, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext r
  rw [← Complex.exp_add]
  let k : ℤ := if r = 0 then 1 else -1
  have h :
      2 * (Real.pi : ℂ) * Complex.I * (entries 0 r : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (entries 1 r : ℂ) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    fin_cases r <;> norm_num [entries, k] <;> ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

noncomputable def monodromies (j : Fin 2) : (Mat 2)ˣ :=
  (Matrix.isUnit_exp ((2 * (Real.pi : ℂ) * Complex.I) • residues j)).unit

lemma monodromies_val (j : Fin 2) :
    (monodromies j : Mat 2) = localExponential (residues j) :=
  IsUnit.unit_spec _

noncomputable def multiplicativePoint : MultiplicativeSpace residues := by
  refine Quot.mk _ ⟨monodromies, ?_, ?_⟩
  · intro j
    refine ⟨1, ?_⟩
    simp [conjugate, monodromies_val]
  · rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_cons, List.prod_nil, mul_one]
    rw [show Fin.succ (0 : Fin 1) = (1 : Fin 2) by rfl]
    apply Units.ext
    simpa only [Units.val_mul, Units.val_one, monodromies_val] using product_of_exponentials

end OMA.P_mo_466863

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466863.main) := by
  open OMA.P_mo_466863 in
  intro h
  obtain ⟨e⟩ := h 2 2 (by decide) (by decide) residues residues_nonresonant
  have q := e.symm multiplicativePoint
  exact Quot.inductionOn q no_additive_tuple
