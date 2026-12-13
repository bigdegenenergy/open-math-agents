import OMAStatements.S_mo_32213

open MeasureTheory OMA.S_mo_32213

namespace OMA.P_mo_32213

lemma coe_mulL2 {X : Type} [MeasurableSpace X] {μ : Measure X}
    (g : X → ℂ) (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x, ‖g x‖ ≤ M) (f : Lp ℂ 2 μ) :
    ⇑(mulL2 g hg M hM hb f) =ᵐ[μ] fun x => g x * f x :=
  MemLp.coeFn_toLp _

end OMA.P_mo_32213

open OMA.P_mo_32213

theorem OMA.solution : type_of% @OMA.S_mo_32213.main := by
  intro X _ μ H _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg M hM hb f
    change ‖H.starProjection (mulL2 g hg M hM hb f.1)‖ ≤ M * ‖f.1‖
    calc
      _ ≤ ‖mulL2 g hg M hM hb f.1‖ := H.norm_starProjection_apply_le _
      _ ≤ ‖(M : ℂ) • f.1‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [coe_mulL2 g hg M hM hb f.1, Lp.coeFn_smul (M : ℂ) f.1]
          with x hx hy
        rw [hx, hy]
        change ‖g x * f.1 x‖ ≤ ‖(M : ℂ) * f.1 x‖
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
      _ ≤ _ := by
        simpa only [Complex.norm_real, Real.norm_of_nonneg hM]
          using norm_smul_le (M : ℂ) f.1
  · intro f
    have h : mulL2 (fun _ => 1) measurable_const 1 zero_le_one (fun _ => by simp) f.1 = f.1 := by
      apply Lp.ext
      filter_upwards [coe_mulL2 (fun _ => 1) measurable_const 1 zero_le_one
        (fun _ => by simp) f.1] with x hx
      simpa only [one_mul] using hx
    apply Subtype.ext
    change H.starProjection _ = f.1
    rw [h, H.starProjection_mem_subspace_eq_self]
  · intro g₁ g₂ hg₁ hg₂ M₁ M₂ hM₁ hM₂ hb₁ hb₂ f
    let hb : ∀ x, ‖g₁ x + g₂ x‖ ≤ M₁ + M₂ :=
      fun x => (norm_add_le _ _).trans (add_le_add (hb₁ x) (hb₂ x))
    let u := mulL2 g₁ hg₁ M₁ hM₁ hb₁ f.1
    let v := mulL2 g₂ hg₂ M₂ hM₂ hb₂ f.1
    have h : mulL2 (fun x => g₁ x + g₂ x) (hg₁.add hg₂) (M₁ + M₂)
        (add_nonneg hM₁ hM₂) hb f.1 = u + v := by
      apply Lp.ext
      filter_upwards [coe_mulL2 (fun x => g₁ x + g₂ x) (hg₁.add hg₂) (M₁ + M₂)
        (add_nonneg hM₁ hM₂) hb f.1, coe_mulL2 g₁ hg₁ M₁ hM₁ hb₁ f.1,
        coe_mulL2 g₂ hg₂ M₂ hM₂ hb₂ f.1, Lp.coeFn_add u v] with x hx hu hv huv
      rw [hx, huv]
      change (g₁ x + g₂ x) * f.1 x = u x + v x
      rw [show u x = g₁ x * f.1 x from hu, show v x = g₂ x * f.1 x from hv, add_mul]
    apply Subtype.ext
    change H.starProjection _ = H.starProjection u + H.starProjection v
    rw [h, map_add]
  · intro g hg M hM hb f₁ f₂
    let gc := fun x => starRingEnd ℂ (g x)
    have hgc : Measurable gc := Complex.continuous_conj.measurable.comp hg
    have hbc : ∀ x, ‖gc x‖ ≤ M := fun x => by simpa [gc] using hb x
    let u := mulL2 g hg M hM hb f₁.1
    let v := mulL2 gc hgc M hM hbc f₂.1
    change inner ℂ (H.orthogonalProjectionOnto u) f₂ =
      inner ℂ f₁ (H.orthogonalProjectionOnto v)
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coe_mulL2 g hg M hM hb f₁.1, coe_mulL2 gc hgc M hM hbc f₂.1]
      with x hu hv
    change inner ℂ (u x) (f₂.1 x) = inner ℂ (f₁.1 x) (v x)
    rw [show u x = g x * f₁.1 x from hu, show v x = gc x * f₂.1 x from hv]
    simp only [RCLike.inner_apply, gc]
    change f₂.1 x * starRingEnd ℂ (g x * f₁.1 x) =
      starRingEnd ℂ (g x) * f₂.1 x * starRingEnd ℂ (f₁.1 x)
    rw [map_mul, mul_left_comm (f₂.1 x), ← mul_assoc]
