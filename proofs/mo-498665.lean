import OMAStatements.S_mo_498665

open OMA.S_mo_498665

theorem OMA.solution : type_of% @OMA.S_mo_498665.main := by
  intro k _ C _
  constructor
  · intro x y f g
    have h : barZeroIncl C y (C.comp f g) - barZeroIncl C x (C.comp g f) ∈
        barBoundary C := Submodule.subset_span ⟨x, y, f, g, rfl⟩
    have hzero : (barBoundary C).mkQ
        (barZeroIncl C y (C.comp f g) - barZeroIncl C x (C.comp g f)) = 0 := by
      apply LinearMap.mem_ker.mp
      rwa [Submodule.ker_mkQ]
    exact sub_eq_zero.mp (by simpa only [univTrace, LinearMap.comp_apply, map_sub] using hzero)
  · intro M _ _ τ hτ
    let F : BarZero C →ₗ[k] M := DirectSum.toModule k C.Obj M τ
    have hF (x : C.Obj) (a : C.Hom x x) : F (barZeroIncl C x a) = τ x a :=
      DirectSum.toModule_lof k (φ := τ) x a
    have hker : barBoundary C ≤ LinearMap.ker F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, y, f, g, rfl⟩
      exact LinearMap.mem_ker.mpr (by rw [map_sub, hF, hF, hτ x y f g, sub_self])
    let Φ := (barBoundary C).liftQ F hker
    have hΦ : ∀ x, Φ.comp (univTrace C x) = τ x := by
      intro x
      apply LinearMap.ext
      intro a
      exact hF x a
    refine ⟨Φ, hΦ, ?_⟩
    intro Ψ hΨ
    have heq : Ψ.comp (barBoundary C).mkQ = Φ.comp (barBoundary C).mkQ := by
      apply DirectSum.linearMap_ext
      intro x
      change Ψ.comp (univTrace C x) = Φ.comp (univTrace C x)
      rw [hΨ x, hΦ x]
    exact (barBoundary C).quot_hom_ext Ψ Φ (fun a => LinearMap.congr_fun heq a)
