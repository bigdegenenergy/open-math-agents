import OMAStatements.S_mo_416886
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Prod

open OMA.S_mo_416886

theorem OMA.solution : type_of% @OMA.S_mo_416886.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ K V _
    let f : AssocBundle G K V → (G ⧸ K) × V :=
      Quotient.lift (fun p : G × V => (QuotientGroup.mk p.1, p.1 • p.2)) (by
        intro p q h
        obtain ⟨k, hk, hv⟩ := h
        refine Prod.ext ?_ ?_
        · apply QuotientGroup.eq.mpr
          rw [← hk]
          simpa using k.property
        · rw [← hk, ← hv, mul_smul]
          simp [smul_smul])
    have hi : Function.Injective f := by
      intro a b
      refine Quotient.inductionOn₂ a b ?_
      rintro ⟨g, v⟩ ⟨g', v'⟩ h
      change (QuotientGroup.mk (s := K) g, g • v) = (QuotientGroup.mk g', g' • v') at h
      have hk := QuotientGroup.eq.mp (congrArg Prod.fst h)
      have hv : g • v = g' • v' := congrArg Prod.snd h
      let k : K := ⟨g⁻¹ * g', hk⟩
      have hg : g * (k : G) = g' := by
        change g * (g⁻¹ * g') = g'
        simp
      apply Quotient.sound
      refine ⟨k, hg, ?_⟩
      calc
        (k⁻¹ : G) • v = (g * (k : G))⁻¹ • (g • v) := by
          conv_rhs => rw [mul_inv_rev, mul_smul, inv_smul_smul]
        _ = v' := by rw [hg, hv]; simp [smul_smul]
    have hs : Function.Surjective f := by
      rintro ⟨q, w⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨Quotient.mk (assocSetoid G K V) (g, g⁻¹ • w), ?_⟩
      change (QuotientGroup.mk (s := K) g, g • (g⁻¹ • w)) = (QuotientGroup.mk g, w)
      simp [smul_smul]
    exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, fun _ _ => rfl⟩
  · intro A _ _ g X Z₁ Z₂
    have hs (Z : A) : HasDerivAt (fun t : ℝ => t • Z) Z 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const Z
    have h := HasDerivAt.mul
      (HasDerivAt.mul (HasDerivAt.const_add (1 : A) (hs Z₁)) (HasDerivAt.const_add X (hs Z₂)))
      (HasDerivAt.const_sub (1 : A) (hs Z₁))
    have h' : HasDerivAt
        (fun t : ℝ => (1 + t • Z₁) * (X + t • Z₂) * (1 - t • Z₁))
        (Z₁ * X - X * Z₁ + Z₂) 0 := by
      convert h using 1 <;>
        simp only [Pi.mul_apply, zero_smul, neg_zero, add_zero, sub_zero, one_mul, mul_one, mul_neg,
          sub_eq_add_neg] <;> abel
    simpa only [mul_assoc] using
      (HasDerivAt.mul_const (HasDerivAt.const_mul (g : A) h') ((g⁻¹ : Aˣ) : A))
  · intro L _ _ K Adg X
    let b : L →ₗ[ℝ] L :=
      { toFun := fun z => ⁅z, X⁆
        map_add' := fun _ _ => add_lie _ _ _
        map_smul' := fun _ _ => smul_lie _ _ _ }
    let dpi : (L × L) →ₗ[ℝ] (L ⧸ K) × L :=
      (K.mkQ.comp (LinearMap.fst ℝ L L)).prod
        (Adg.toLinearMap.comp (b.comp (LinearMap.fst ℝ L L) + LinearMap.snd ℝ L L))
    refine ⟨dpi, fun _ _ => rfl, ?_, ?_⟩
    · rintro ⟨q, w⟩
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective K q
      refine ⟨(z, Adg.symm w - ⁅z, X⁆), ?_⟩
      change (Submodule.Quotient.mk z, Adg (⁅z, X⁆ + (Adg.symm w - ⁅z, X⁆))) = (_, w)
      rw [add_comm ⁅z, X⁆, sub_add_cancel, LinearEquiv.apply_symm_apply]
    · intro z w
      change (Submodule.Quotient.mk (p := K) z, Adg (⁅z, X⁆ + w)) = (0, 0) ↔
        z ∈ K ∧ w = -⁅z, X⁆
      constructor
      · intro h
        have hz : Submodule.Quotient.mk (p := K) z = 0 := congrArg Prod.fst h
        have hw : Adg (⁅z, X⁆ + w) = 0 := congrArg Prod.snd h
        rw [← Adg.map_zero] at hw
        refine ⟨(Submodule.Quotient.mk_eq_zero K).mp hz, ?_⟩
        calc
          w = (⁅z, X⁆ + w) - ⁅z, X⁆ := by abel
          _ = -⁅z, X⁆ := by rw [Adg.injective hw, zero_sub]
      · rintro ⟨hz, rfl⟩
        rw [(Submodule.Quotient.mk_eq_zero K).mpr hz, add_neg_cancel, map_zero]
