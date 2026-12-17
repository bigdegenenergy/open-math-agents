import OMAStatements.S_mo_299263

open OMA.S_mo_299263

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_299263.main := by
  intro E _ _ _ A B hA hB
  have : CompleteSpace A := hA.isComplete.completeSpace_coe
  have : CompleteSpace B := hB.isComplete.completeSpace_coe
  have hAB : IsClosed ((A ⊓ B : Submodule ℂ E) : Set E) := hA.inter hB
  have : CompleteSpace (A ⊓ B : Submodule ℂ E) := hAB.isComplete.completeSpace_coe
  set P := Aᗮ.starProjection with hPdef
  have hPA : ∀ a ∈ A, P a = 0 := fun a ha => Submodule.starProjection_orthogonal_apply_eq_zero ha
  have hPsub : ∀ v, P v = v - A.starProjection v := by
    intro v
    rw [hPdef, Submodule.starProjection_orthogonal]
    rfl
  constructor
  · intro hS
    haveI : CompleteSpace (A ⊔ B : Submodule ℂ E) := hS.isComplete.completeSpace_coe
    let f : (A × B) →L[ℂ] (A ⊔ B : Submodule ℂ E) :=
      (A.subtypeL.coprod B.subtypeL).codRestrict (A ⊔ B) (by
        intro x
        exact Submodule.add_mem_sup x.1.2 x.2.2)
    have hsurj : Function.Surjective f := by
      rintro ⟨y, hy⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext rfl⟩
    obtain ⟨C, hC0, hC⟩ := f.exists_preimage_norm_le hsurj
    refine ⟨C, hC0, ?_⟩
    intro v hvB hvO
    have hyP : P v ∈ (A ⊔ B : Submodule ℂ E) := by
      rw [hPsub]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right hvB)
        (Submodule.mem_sup_left (Submodule.starProjection_apply_mem A v))
    obtain ⟨x, hfx, hxn⟩ := hC ⟨P v, hyP⟩
    have hsum : (x.1 : E) + x.2 = v - A.starProjection v := by
      rw [← hPsub]
      have h' : ((f x : E)) = P v := congrArg Subtype.val hfx
      exact h'
    set w : E := (x.2 : E) - v with hw
    have hwA : w ∈ A := by
      have : w = -(A.starProjection v) - x.1 := by
        rw [hw]
        calc (x.2 : E) - v = ((x.1 : E) + x.2) - x.1 - v := by abel
          _ = (v - A.starProjection v) - x.1 - v := by rw [hsum]
          _ = -(A.starProjection v) - x.1 := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.starProjection_apply_mem A v))
        x.1.2
    have hwB : w ∈ B := Submodule.sub_mem _ x.2.2 hvB
    have hinner : ⟪v, w⟫_ℂ = 0 := by
      have := (Submodule.mem_orthogonal _ _).mp hvO w ⟨hwA, hwB⟩
      exact inner_eq_zero_symm.mp this
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) v w hinner
    have hvw : v + w = x.2 := by rw [hw]; abel
    rw [hvw] at hpy
    have h1 : ‖v‖ ≤ ‖(x.2 : E)‖ := by
      have : ‖v‖ * ‖v‖ ≤ ‖(x.2 : E)‖ * ‖(x.2 : E)‖ := by
        rw [hpy]; nlinarith [mul_self_nonneg ‖w‖]
      nlinarith [norm_nonneg v, norm_nonneg (x.2 : E)]
    have h2 : ‖(x.2 : E)‖ ≤ ‖x‖ := by
      exact norm_snd_le x
    have h3 : ‖(⟨P v, hyP⟩ : (A ⊔ B : Submodule ℂ E))‖ = ‖P v‖ := rfl
    rw [h3] at hxn
    linarith
  · rintro ⟨c, hc, hbound⟩
    set B' : Submodule ℂ E := B ⊓ (A ⊓ B)ᗮ with hB'
    have hB'c : IsClosed (B' : Set E) := IsClosed.inter hB (Submodule.isClosed_orthogonal (A ⊓ B))
    have : CompleteSpace B' := hB'c.isComplete.completeSpace_coe
    let g : B' →L[ℂ] E := P.comp B'.subtypeL
    have hanti : AntilipschitzWith c.toNNReal g := by
      apply ContinuousLinearMap.antilipschitz_of_bound
      intro x
      rw [Real.coe_toNNReal _ hc.le]
      exact hbound x x.2.1 x.2.2
    have hrange : IsClosed (Set.range g) := hanti.isClosed_range g.uniformContinuous
    have heq : ((A ⊔ B : Submodule ℂ E) : Set E) = P ⁻¹' Set.range g := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_range]
      constructor
      · intro hx
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
        set p := (A ⊓ B).starProjection b with hp
        have hpm : p ∈ A ⊓ B := Submodule.starProjection_apply_mem _ b
        have hb'B : b - p ∈ B := Submodule.sub_mem _ hb hpm.2
        have hb'O : b - p ∈ (A ⊓ B)ᗮ := Submodule.sub_starProjection_mem_orthogonal b
        refine ⟨⟨b - p, hb'B, hb'O⟩, ?_⟩
        simp only [g, ContinuousLinearMap.coe_comp, Function.comp_apply,
          Submodule.subtypeL_apply, map_sub, map_add, hPA a ha, hPA p hpm.1, sub_zero, zero_add]
      · rintro ⟨b', hb'⟩
        have h0 : P (x - b') = 0 := by
          rw [map_sub]
          simp only [g, ContinuousLinearMap.coe_comp, Function.comp_apply,
            Submodule.subtypeL_apply] at hb'
          rw [hb', sub_self]
        rw [hPdef, Submodule.starProjection_apply_eq_zero_iff,
          Submodule.orthogonal_orthogonal] at h0
        have : x = (x - b') + b' := by abel
        rw [this]
        exact Submodule.add_mem_sup h0 b'.2.1
    rw [heq]
    exact hrange.preimage P.continuous
