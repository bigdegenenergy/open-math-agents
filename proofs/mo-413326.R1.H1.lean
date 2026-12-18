import OMAReductions.R_mo_413326_R1

/-! Credit: @bigdegenenergy. -/

private theorem torus_coordinates (n : ℕ) :
    ∃ f : ContinuousMap (Fin n → Circle) (EuclideanSpace ℝ (Fin (2 * n))),
      Function.Injective f := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let coord (i : Fin n ⊕ Fin n) (x : Fin n → Circle) : ℝ :=
    Sum.elim (fun j => (x j : ℂ).re) (fun j => (x j : ℂ).im) i
  let g (x : Fin n → Circle) (j : Fin (2 * n)) : ℝ := coord (e.symm j) x
  have hg : Continuous g := by
    apply continuous_pi
    intro j
    change Continuous (coord (e.symm j))
    cases e.symm j with
    | inl i => exact Complex.continuous_re.comp (continuous_subtype_val.comp (continuous_apply i))
    | inr i => exact Complex.continuous_im.comp (continuous_subtype_val.comp (continuous_apply i))
  have hi : Function.Injective g := by
    intro x y h
    funext i
    apply Subtype.ext
    apply Complex.ext
    · simpa [g, coord] using congrFun h (e (Sum.inl i))
    · simpa [g, coord] using congrFun h (e (Sum.inr i))
  let u := (PiLp.homeomorph 2 (fun _ : Fin (2 * n) => ℝ)).symm
  exact ⟨⟨u ∘ g, u.continuous.comp hg⟩, u.injective.comp hi⟩

theorem OMA.solution : OMA.R_mo_413326_R1.H1 := by
  intro n X _ _ _ _ _ he
  obtain ⟨e⟩ := he
  obtain ⟨f, hf⟩ := torus_coordinates n
  exact ⟨⟨f ∘ e, f.continuous.comp e.continuous⟩, hf.comp e.injective⟩
