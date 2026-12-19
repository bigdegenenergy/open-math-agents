import OMAStatements.S_mo_284348
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_284348

lemma matrix_formula (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hn : n ≤ 2) :
    (∀ t : ℂ, (1 - t • A).det =
      1 - A.trace * t + (if n = 2 then A.det else 0) * t^2) ∧
    (n = 0 → A.trace = 0) ∧ (n = 1 → A.det ≠ 0 → A.trace ≠ 0) := by
  interval_cases n
  · simp [Matrix.trace]
  · simp [Matrix.det_fin_one, Matrix.trace, Matrix.diag, Fin.sum_univ_one,
      Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
  · constructor
    · intro t
      simp [Matrix.det_fin_two, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
        Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    · constructor <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_284348.main := by
  intro V _ _ _ hV ι I N F hI hN
  classical
  let W := fixedKernel I N
  have hpres : ∀ x : W, F x ∈ W := by
    intro x
    obtain ⟨c, hc⟩ := hN
    refine ⟨?_, ?_⟩
    · rw [hc, x.property.1, map_zero, smul_zero]
    · intro i
      obtain ⟨j, hj⟩ := hI i
      rw [hj, x.property.2 j]
  let g : W →ₗ[ℂ] W := F.toLinearMap.restrict (by
    intro x hx
    exact hpres ⟨x, hx⟩)
  have hginj : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    apply F.injective
    exact congrArg Subtype.val h
  let T : W ≃ₗ[ℂ] W := g.linearEquivOfInjective hginj rfl
  refine ⟨T, ?_, ?_⟩
  · intro x
    rfl
  · intro n b
    have hdim : Module.finrank ℂ W = n := by
      simpa using Module.finrank_eq_card_basis b
    have hle : n ≤ 2 := by
      rw [← hdim, ← hV]
      exact Submodule.finrank_le W
    have htop : W = ⊤ ↔ N = 0 ∧ ∀ i, I i = LinearMap.id := by
      constructor
      · intro ht
        have hall (x : V) : x ∈ W := by rw [ht]; trivial
        constructor
        · ext x
          exact (hall x).1
        · intro i
          ext x
          exact (hall x).2 i
      · rintro ⟨rfl, hi⟩
        apply top_unique
        intro x hx
        constructor
        · simp
        · intro i
          rw [hi i]
          rfl
    have htwo : n = 2 ↔ N = 0 ∧ ∀ i, I i = LinearMap.id := by
      rw [← htop, Submodule.eq_top_iff_finrank_eq, hdim, hV]
    have hdet : (LinearMap.toMatrix b b T.toLinearMap).det ≠ 0 :=
      (T.isUnit_det b b).ne_zero
    obtain ⟨hf, hz, ho⟩ := matrix_formula n (LinearMap.toMatrix b b T.toLinearMap) hle
    exact ⟨hle, htwo, hdet, hf, hz, fun h => ho h hdet⟩
