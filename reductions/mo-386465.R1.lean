import OMAStatements.S_mo_386465

/- Credit: @bigdegenenergy. -/

open MvPolynomial
open OMA.S_mo_386465 (beta jacobian)

namespace OMA.R_mo_386465_R1

/-- Two successive polynomial shears generate the entire coordinate ring. -/
def H1 : Prop :=
  ∀ (p q : MvPolynomial (Fin 2) ℂ) (f g : Polynomial ℂ),
    p = X 0 + Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) f →
    q = X 1 + Polynomial.aeval p g →
    Algebra.adjoin ℂ ({p, q} : Set (MvPolynomial (Fin 2) ℂ)) = ⊤

/-- The remaining Keller pairs, excluding the specified two-shear form. -/
def H2 : Prop :=
  ∀ (p q : MvPolynomial (Fin 2) ℂ),
    (∃ c : ℂ, c ≠ 0 ∧ jacobian p q = C c) →
    (¬ ∃ f g : Polynomial ℂ,
      p = X 0 + Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) f ∧
      q = X 1 + Polynomial.aeval p g) →
    let s1 := (2 : ℂ)⁻¹ • (p + beta p)
    let k1 := (2 : ℂ)⁻¹ • (p - beta p)
    let s2 := (2 : ℂ)⁻¹ • (q + beta q)
    let k2 := (2 : ℂ)⁻¹ • (q - beta q)
    Module.Flat (↥(Algebra.adjoin ℂ ({s1, k1, s2, k2} : Set (MvPolynomial (Fin 2) ℂ))))
      (MvPolynomial (Fin 2) ℂ)

private lemma aeval_mem_subalgebra (A : Subalgebra ℂ (MvPolynomial (Fin 2) ℂ))
    {z : MvPolynomial (Fin 2) ℂ} (hz : z ∈ A) (f : Polynomial ℂ) :
    Polynomial.aeval z f ∈ A := by
  rw [← Polynomial.aeval_subalgebra_coe f A ⟨z, hz⟩]
  exact (Polynomial.aeval (⟨z, hz⟩ : A) f).property

/-- Recover the two original variables by undoing the shears in reverse order. -/
theorem two_shear_case : H1 := by
  intro p q f g hp hq
  let A := Algebra.adjoin ℂ ({p, q} : Set (MvPolynomial (Fin 2) ℂ))
  have hpA : p ∈ A := Algebra.subset_adjoin (by simp)
  have hqA : q ∈ A := Algebra.subset_adjoin (by simp)
  have hy : X 1 ∈ A := by
    have he : q - Polynomial.aeval p g = X 1 := by rw [hq, add_sub_cancel_right]
    rw [← he]
    exact A.sub_mem hqA (aeval_mem_subalgebra A hpA g)
  have hx : X 0 ∈ A := by
    have he : p - Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) f = X 0 := by
      rw [hp, add_sub_cancel_right]
    rw [← he]
    exact A.sub_mem hpA (aeval_mem_subalgebra A hy f)
  apply top_unique
  rw [← MvPolynomial.adjoin_range_X]
  apply Algebra.adjoin_le
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hx
  · exact hy

private lemma sum_parts (u v : MvPolynomial (Fin 2) ℂ) :
    (2 : ℂ)⁻¹ • (u + v) + (2 : ℂ)⁻¹ • (u - v) = u := by
  rw [← smul_add]
  have h : (u + v) + (u - v) = u + u := by abel
  rw [h, ← two_smul ℂ u, smul_smul]
  norm_num

private lemma flat_of_eq_top (A : Subalgebra ℂ (MvPolynomial (Fin 2) ℂ)) (h : A = ⊤) :
    Module.Flat A (MvPolynomial (Fin 2) ℂ) := by
  have hb : Function.Bijective (Algebra.linearMap A (MvPolynomial (Fin 2) ℂ)) := by
    constructor
    · intro a b hab
      exact Subtype.ext hab
    · intro z
      have hz : z ∈ A := by simp [h]
      exact ⟨⟨z, hz⟩, rfl⟩
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective _ hb).symm

theorem main : H1 → H2 → type_of% @OMA.S_mo_386465.main := by
  intro h1 h2 p q hj
  classical
  by_cases hs : ∃ f g : Polynomial ℂ,
    p = X 0 + Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) f ∧
    q = X 1 + Polynomial.aeval p g
  · obtain ⟨f, g, hp, hq⟩ := hs
    dsimp only
    apply flat_of_eq_top
    let s1 := (2 : ℂ)⁻¹ • (p + beta p)
    let k1 := (2 : ℂ)⁻¹ • (p - beta p)
    let s2 := (2 : ℂ)⁻¹ • (q + beta q)
    let k2 := (2 : ℂ)⁻¹ • (q - beta q)
    let A := Algebra.adjoin ℂ ({s1, k1, s2, k2} : Set (MvPolynomial (Fin 2) ℂ))
    have hs1 : s1 ∈ A := Algebra.subset_adjoin (by simp)
    have hk1 : k1 ∈ A := Algebra.subset_adjoin (by simp)
    have hs2 : s2 ∈ A := Algebra.subset_adjoin (by simp)
    have hk2 : k2 ∈ A := Algebra.subset_adjoin (by simp)
    have hpA : p ∈ A := by
      have he : s1 + k1 = p := sum_parts p (beta p)
      rw [← he]
      exact A.add_mem hs1 hk1
    have hqA : q ∈ A := by
      have he : s2 + k2 = q := sum_parts q (beta q)
      rw [← he]
      exact A.add_mem hs2 hk2
    change A = ⊤
    apply top_unique
    rw [← h1 p q f g hp hq]
    apply Algebra.adjoin_le
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hpA
    · exact hqA
  · exact h2 p q hj hs

end OMA.R_mo_386465_R1
