import OMAStatements.S_mo_203977

open OMA.S_mo_203977
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_203977.main := by
  intro Γ X E _ _ _ _ μ hμ
  have comp_congr {a b : X → X} (ha : MeasurePreserving a μ μ)
      (hb : MeasurePreserving b μ μ) (hab : a = b) (f : Lp E 2 μ) :
      Lp.compMeasurePreserving a ha f = Lp.compMeasurePreserving b hb f := by
    subst b
    rfl
  refine ⟨fun g => Lp.compMeasurePreserving (g⁻¹ • ·) (hμ g⁻¹), ?_, ?_, ?_, ?_, ?_⟩
  · intro g f
    exact Lp.coeFn_compMeasurePreserving f (hμ g⁻¹)
  · intro g f
    exact Lp.norm_compMeasurePreserving f (hμ g⁻¹)
  · intro g
    haveI : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
    exact Lp.isometry_compMeasurePreserving (hμ g⁻¹)
  · intro f
    have h_id : ((1 : Γ)⁻¹ • · : X → X) = id := by
      funext x
      simp
    exact (comp_congr (hμ (1 : Γ)⁻¹) (MeasurePreserving.id μ) h_id f).trans
      (Lp.compMeasurePreserving_id_apply f)
  · intro g h f
    have h_comp :
        ((g * h)⁻¹ • · : X → X) = (h⁻¹ • ·) ∘ (g⁻¹ • ·) := by
      funext x
      simp [mul_smul]
    exact (comp_congr (hμ (g * h)⁻¹) ((hμ h⁻¹).comp (hμ g⁻¹)) h_comp f).trans
      (Lp.compMeasurePreserving_comp_apply f (hμ h⁻¹) (hμ g⁻¹))
