import OMAStatements.S_mo_372161

namespace OMA.P_mo_372161

open OMA.S_mo_372161

private def constantCoeffs (n : ℕ) (a : ℂ) : Fin (n + 1) → ℂ :=
  fun i => if i = 0 then a else 0

private theorem eval_constant (n : ℕ) (x a : ℂ) :
    evalPoly (n + 1) x (constantCoeffs n a) = a := by
  change (∑ i : Fin (n + 1), constantCoeffs n a i * x ^ (i : ℕ)) = a
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp [constantCoeffs]
  · intro i _ hi
    simp [constantCoeffs, hi]
  · simp

private theorem affine_surjective {x : ℂ} (hx : x ≠ 0) :
    Function.Surjective (affineEval x) := by
  rintro ⟨a, b, c⟩
  refine ⟨(constantCoeffs 3 a, constantCoeffs 2 b, constantCoeffs 2 (c / x)), ?_⟩
  change (evalPoly 4 x (constantCoeffs 3 a), evalPoly 3 x (constantCoeffs 2 b),
    x * evalPoly 3 x (constantCoeffs 2 (c / x))) = (a, b, c)
  simp [eval_constant, mul_comm x, div_mul_cancel₀ _ hx]

private theorem diag_surjective (x : ℂ) : Function.Surjective (diagAt x) := by
  intro a
  refine ⟨(constantCoeffs 3 a, 0, 0), ?_⟩
  exact eval_constant 3 x a

private def determinant (v : Entries) : ℂ := -v.1 ^ 2 - v.2.1 * v.2.2

private theorem translation_zero (w : Entries)
    (h : ∀ z : Entries, determinant z = 0 → determinant (w + z) = 0) :
    w = 0 := by
  rcases w with ⟨a, b, c⟩
  have h₀ : -a ^ 2 - b * c = 0 := by
    simpa [determinant] using h 0 (by simp [determinant])
  have h₁ : -a ^ 2 - (b + 1) * c = 0 := by
    simpa [determinant] using h (0, 1, 0) (by norm_num [determinant])
  have h₂ : -a ^ 2 - b * (c + 1) = 0 := by
    simpa [determinant] using h (0, 0, 1) (by norm_num [determinant])
  have hc : c = 0 := by linear_combination h₀ - h₁
  have hb : b = 0 := by linear_combination h₀ - h₂
  have ha : a = 0 := by simpa [hb, hc] using h₀
  simp [ha, hb, hc]

private theorem translation_diagonal {f : Sections →ₗ[ℂ] ℂ} {u : Sections}
    (h : ∀ v : Sections, determinant (diagonal f v) = 0 →
      determinant (diagonal f (u + v)) = 0) : diagonal f u = 0 := by
  have h₀ := h 0 (by simp [determinant, diagonal])
  have hu : f u = 0 := by simpa [determinant, diagonal] using h₀
  simp [diagonal, hu]

private theorem translation_identity (x : Point) (u : Sections) :
    u ∈ vanishing x ↔
      ∀ v : Sections, hitchinValue x v = 0 → hitchinValue x (u + v) = 0 := by
  change evalFiber x u = 0 ↔
    ∀ v : Sections, determinant (evalFiber x v) = 0 →
      determinant (evalFiber x (u + v)) = 0
  constructor
  · intro hu v hv
    simpa only [map_add, hu, zero_add] using hv
  · cases x with
    | none =>
      simp only [evalFiber]
      exact translation_diagonal
    | some uv =>
      by_cases hx : uv.1.1 = 0
      · simp only [evalFiber, if_pos hx]
        exact translation_diagonal
      · simp only [evalFiber, if_neg hx]
        intro h
        apply translation_zero
        intro z hz
        obtain ⟨v, rfl⟩ := affine_surjective hx z
        rw [← map_add]
        exact h v hz

private theorem sections_rank : Module.finrank ℂ Sections = 10 := by
  simp [Sections, Module.finrank_prod, Module.finrank_pi]

private theorem kernel_rank {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : Sections →ₗ[ℂ] V) (hf : Function.Surjective f) :
    Module.finrank ℂ V + Module.finrank ℂ f.ker = 10 := by
  have h := f.ker.finrank_quotient_add_finrank
  rw [(f.quotKerEquivOfSurjective hf).finrank_eq, sections_rank] at h
  exact h

private theorem at_q : Module.finrank ℂ (vanishing q) = 9 := by
  have hker : vanishing q = (diagAt 0).ker := by
    ext u
    simp [vanishing, q, evalFiber, diagonal]
  have h := kernel_rank (diagAt 0) (diag_surjective 0)
  rw [hker]
  simp at h
  omega

private theorem at_s : Module.finrank ℂ (vanishing s) = 7 := by
  have hker : vanishing s = (affineEval 1).ker := by
    simp [vanishing, s, evalFiber]
  have h := kernel_rank (affineEval 1) (affine_surjective one_ne_zero)
  rw [hker]
  simp [Entries, Module.finrank_prod] at h
  omega

end OMA.P_mo_372161

theorem OMA.solution : type_of% @OMA.S_mo_372161.main := by
  exact ⟨OMA.P_mo_372161.translation_identity, OMA.P_mo_372161.at_q, OMA.P_mo_372161.at_s⟩
