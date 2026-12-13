import OMAStatements.S_mo_488719

-- Credit: @bigdegenenergy

namespace OMA.R_mo_488719_R1

open OMA.S_mo_488719

/-- A symmetric integral form of positive rank with even diagonal cannot be
congruent over the integers to the identity. No definiteness assumption is needed. -/
def H1 : Prop :=
  ∀ (r : ℕ) (C : Matrix (Fin r) (Fin r) ℤ),
    0 < r → C.IsSymm → (∀ i, Even (C i i)) →
    ¬ ∃ P : Matrix (Fin r) (Fin r) ℤ, P.transpose * C * P = 1

/-- The remaining realization problem: find a symmetric Cartan matrix of a
finite-dimensional algebra of finite global dimension with a nonempty basic
primitive family and even dimensions of all diagonal corners. -/
def H2 : Prop :=
  ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (A : Type) (_ : Ring A)
    (_ : Algebra k A) (_ : FiniteDimensional k A) (r : ℕ) (e : Fin r → A),
      HasFiniteGlobalDimension A ∧ IsBasicPrimitiveFamily e ∧
        (cartanMatrix k e).IsSymm ∧ 0 < r ∧ ∀ i, Even (cartanMatrix k e i i)

/-- Write the even form as `T + T.transpose`, taking half of the diagonal
and the strict upper triangle for `T`. Every congruence transform then has
this same shape, so its diagonal entries are twice integers. -/
lemma evenDiagonalObstruction : H1 := by
  intro r C hr hsym hdiag
  change ∀ i, ∃ d : ℤ, C i i = d + d at hdiag
  choose d hd using hdiag
  let T : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j =>
    if i = j then d i else if i < j then C i j else 0
  have hdecomp : C = T + T.transpose := by
    ext i j
    change C i j = T i j + T j i
    by_cases hij : i = j
    · subst j
      simpa [T] using hd i
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · simp [T, hij, Ne.symm hij, hlt, not_lt_of_gt hlt]
      · simpa [T, hij, Ne.symm hij, hgt, not_lt_of_gt hgt] using (hsym.apply j i)
  rintro ⟨P, hP⟩
  have htrans : (P.transpose * T * P).transpose = P.transpose * T.transpose * P := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc]
  rw [hdecomp, mul_add, add_mul, ← htrans] at hP
  let i : Fin r := ⟨0, hr⟩
  have hi := congrArg (fun M : Matrix (Fin r) (Fin r) ℤ => M i i) hP
  have hone : (P.transpose * T * P) i i + (P.transpose * T * P) i i = 1 :=
    hi.trans (Matrix.one_apply_eq i)
  exact Int.not_even_one ⟨(P.transpose * T * P) i i, hone.symm⟩

/-- Apply the parity obstruction to the realized Cartan matrix. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_488719.main := by
  intro h1 h2
  obtain ⟨k, hk, hclosed, A, hring, halg, hfin, r, e, hgd, hbasic, hsym, hr, hdiag⟩ := h2
  exact ⟨k, hk, hclosed, A, hring, halg, hfin, r, e, hgd, hbasic, hsym,
    h1 r (cartanMatrix k e) hr hsym hdiag⟩

end OMA.R_mo_488719_R1
