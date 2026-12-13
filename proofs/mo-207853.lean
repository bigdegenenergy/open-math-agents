import OMAStatements.S_mo_207853

open OMA.S_mo_207853

theorem OMA.solution : type_of% @OMA.S_mo_207853.main := by
  intro H _ _ d δ hadj
  dsimp only
  have hreverse (x y : H) : inner ℂ (δ x) y = inner ℂ x (d y) := by
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (hadj y x).symm
  have hform (x : H) :
      (inner ℂ ((d.comp δ + δ.comp d) x) x).re = ‖δ x‖ ^ 2 + ‖d x‖ ^ 2 := by
    change (inner ℂ (d (δ x) + δ (d x)) x).re = _
    rw [inner_add_left, hadj (δ x) x, hreverse (d x) x, Complex.add_re]
    exact congrArg₂ (· + ·) (inner_self_eq_norm_sq (𝕜 := ℂ) (δ x))
      (inner_self_eq_norm_sq (𝕜 := ℂ) (d x))
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    change inner ℂ (d (δ x) + δ (d x)) y = inner ℂ x (d (δ y) + δ (d y))
    rw [inner_add_left, inner_add_right, hadj (δ x) y, hreverse (d x) y,
      hreverse x (δ y), hadj x (d y)]
  · intro x
    exact ⟨hform x, (hform x).symm ▸ add_nonneg (sq_nonneg _) (sq_nonneg _)⟩
  · intro x
    constructor
    · intro hx
      have h := hform x
      rw [hx, inner_zero_left, Complex.zero_re] at h
      have ⟨hδ, hd⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h.symm
      exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hd), norm_eq_zero.mp (sq_eq_zero_iff.mp hδ)⟩
    · rintro ⟨hd, hδ⟩
      change d (δ x) + δ (d x) = 0
      simp [hd, hδ]
