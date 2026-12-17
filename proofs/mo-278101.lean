import OMAStatements.S_mo_278101

open scoped Manifold
open Set Topology
open OMA.S_mo_278101

namespace OMA.P_mo_278101

private lemma real_embedding {f : ℝ → ℝ} (h₁ : IsEmbedding f)
    (h₂ : ContDiff ℝ 1 f) (h₃ : ∀ x, deriv f x ≠ 0) :
    IsC1Embedding (E := ℝ) (F := ℝ) f := by
  refine ⟨h₁, h₂.contMDiff, fun x ↦ ?_⟩
  rw [mfderiv_eq_fderiv]
  change Function.Injective (fderiv ℝ f x)
  intro a b hab
  rw [fderiv_eq_deriv_mul, fderiv_eq_deriv_mul] at hab
  exact mul_left_cancel₀ (h₃ x) hab

private lemma exp_embedding : IsC1Embedding (E := ℝ) (F := ℝ) Real.exp :=
  real_embedding Real.isOpenEmbedding_exp.isEmbedding Real.contDiff_exp
    (fun x ↦ by rw [Real.deriv_exp]; exact Real.exp_ne_zero x)

private lemma neg_exp_embedding :
    IsC1Embedding (E := ℝ) (F := ℝ) (fun x : ℝ ↦ -Real.exp x) := by
  refine real_embedding
    ((Homeomorph.neg ℝ).isEmbedding.comp Real.isOpenEmbedding_exp.isEmbedding)
    Real.contDiff_exp.neg (fun x ↦ ?_)
  change deriv (-Real.exp) x ≠ 0
  rw [deriv.neg, Real.deriv_exp]
  exact neg_ne_zero.mpr (Real.exp_ne_zero x)

private lemma ray_homotopy :
    ∃ H : ℝ × unitInterval → ℝ,
      ContMDiff (cobordismModel ℝ) (𝓘(ℝ, ℝ)) 1 H ∧
      (∀ x, H (x, 0) = Real.exp x) ∧ (∀ x, H (x, 1) = -Real.exp x) := by
  let H : ℝ × ℝ → ℝ := fun p ↦ (1 - 2 * p.2) * Real.exp p.1
  have hH : ContDiff ℝ 1 H := by dsimp [H]; fun_prop
  have hfst : ContMDiff (cobordismModel ℝ) (𝓘(ℝ, ℝ)) 1
      (Prod.fst : ℝ × unitInterval → ℝ) := contMDiff_fst
  have hsnd : ContMDiff (cobordismModel ℝ) (𝓘(ℝ, ℝ)) 1
      (fun p : ℝ × unitInterval ↦ (p.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_snd
  refine ⟨fun p ↦ H (p.1, p.2), hH.contMDiff.comp (hfst.prodMk_space hsnd), ?_, ?_⟩
  · intro x
    change (1 - 2 * 0) * Real.exp x = Real.exp x
    ring
  · intro x
    change (1 - 2 * 1) * Real.exp x = -Real.exp x
    ring

private lemma no_real_cobordism {s : Set ℝ} (hs : s.Nonempty) :
    ¬ BoundsImmersed ℝ (F := ℝ) s := by
  rintro ⟨W, tW, hW, scW, cW, mW, g, _, hinj, hboundary⟩
  obtain ⟨y, hy⟩ := hs
  rw [← hboundary] at hy
  obtain ⟨w, _, _⟩ := hy
  let D : (ℝ × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    mfderiv (cobordismModel ℝ) (𝓘(ℝ, ℝ)) g w
  have hD : Function.Injective D.toLinearMap := hinj w
  have hdim := LinearMap.finrank_le_finrank_of_injective hD
  simp [Module.finrank_prod, Module.finrank_self] at hdim

end OMA.P_mo_278101

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278101.main) := by
  intro h
  open OMA.P_mo_278101 in
  exact no_real_cobordism ⟨Real.exp 0, Or.inl (mem_range_self 0)⟩
    (h (E := ℝ) (F := ℝ) Real.exp (fun x ↦ -Real.exp x)
      exp_embedding neg_exp_embedding ray_homotopy)
