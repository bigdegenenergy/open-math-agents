import OMAStatements.S_mo_372257

open OMA.S_mo_372257
open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace OMA.P_mo_372257

lemma complex_iff {V B : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [NormedAddCommGroup B]
    [NormedSpace ℂ B] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
    {f : V → B} {p : V} (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℂ f p ↔ ∀ X, fderiv ℝ f p (Complex.I • X) =
      Complex.I • fderiv ℝ f p X := by
  constructor
  · intro h X
    rw [h.fderiv_restrictScalars ℝ]
    exact (fderiv ℂ f p).map_smul Complex.I X
  · intro h
    apply (differentiableAt_iff_restrictScalars ℝ hf).2
    let L := fderiv ℝ f p
    change ∀ X, L (Complex.I • X) = Complex.I • L X at h
    have hrV (r : ℝ) (X : V) : (r : ℂ) • X = r • X :=
      (RCLike.real_smul_eq_coe_smul (K := ℂ) r X).symm
    have hrB (r : ℝ) (Y : B) : (r : ℂ) • Y = r • Y :=
      (RCLike.real_smul_eq_coe_smul (K := ℂ) r Y).symm
    let K : V →L[ℂ] B :=
      { toFun := L
        map_add' := L.map_add
        map_smul' := fun a X => by
          change L (a • X) = a • L X
          rw [← Complex.re_add_im a]
          simp only [add_smul, mul_smul, hrV, hrB, L.map_add, L.map_smul, h]
        cont := L.continuous }
    exact ⟨K, rfl⟩

lemma coords {𝕜 : Type*} [NontriviallyNormedField 𝕜] {M V B : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] [TopologicalSpace M] [ChartedSpace V M]
    (f : M → B) (x : M) :
    MDifferentiableAt 𝓘(𝕜, V) 𝓘(𝕜, B) f x ↔
      ContinuousAt f x ∧ DifferentiableAt 𝕜 (f ∘ (chartAt V x).symm) (chartAt V x x) := by
  rw [mdifferentiableAt_iff, ModelWithCorners.range_eq_univ, differentiableWithinAt_univ]
  rfl

lemma deriv_coords {𝕜 : Type*} [NontriviallyNormedField 𝕜] {M V B : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] [TopologicalSpace M] [ChartedSpace V M]
    (f : M → B) (x : M) (hf : MDifferentiableAt 𝓘(𝕜, V) 𝓘(𝕜, B) f x) :
    (mfderiv 𝓘(𝕜, V) 𝓘(𝕜, B) f x : V →L[𝕜] B) =
      fderiv 𝕜 (f ∘ (chartAt V x).symm) (chartAt V x x) := by
  classical
  change (if MDifferentiableAt 𝓘(𝕜, V) 𝓘(𝕜, B) f x then
    fderivWithin 𝕜 (f ∘ (chartAt V x).symm) (Set.range 𝓘(𝕜, V)) (chartAt V x x)
    else (0 : V →L[𝕜] B)) = _
  rw [if_pos hf, ModelWithCorners.range_eq_univ, fderivWithin_univ]

lemma cr {V B : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [NormedAddCommGroup B]
    [NormedSpace ℂ B] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
    {f g : V → B} {p : V} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℂ (fun z => f z + Complex.I • g z) p ↔
      ∀ X, fderiv ℝ g p X + Complex.I • fderiv ℝ g p (Complex.I • X) =
        Complex.I • (fderiv ℝ f p X + Complex.I • fderiv ℝ f p (Complex.I • X)) := by
  have hfg := hf.add (hg.const_smul Complex.I)
  change DifferentiableAt ℂ (f + Complex.I • g) p ↔ _
  rw [complex_iff hfg, fderiv_add hf (hg.const_smul Complex.I), fderiv_const_smul hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_add, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  constructor <;> intro h X <;> specialize h X
  · calc
      _ = (fderiv ℝ f p (Complex.I • X) + Complex.I • fderiv ℝ g p (Complex.I • X)) +
          fderiv ℝ g p X - fderiv ℝ f p (Complex.I • X) := by abel
      _ = _ := by rw [h]; abel
  · calc
      _ = (fderiv ℝ g p X + Complex.I • fderiv ℝ g p (Complex.I • X)) +
          fderiv ℝ f p (Complex.I • X) - fderiv ℝ g p X := by abel
      _ = _ := by rw [h]; abel

end OMA.P_mo_372257

open OMA.P_mo_372257

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_372257.main := by
  intro M V A B _ _ _ _ _ _ _ _ _ _ _ F E _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c hc hi hre s hs hs0
  have heq (t : ∀ x, F x) (x : M) :
      c x (s x, t x) = c x (s x, 0) + Complex.I • c x (t x, 0) := by
    rw [← hc]
    simp only [neg_zero, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hs' : MDifferentiable 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, B))
      (fun x => TotalSpace.mk' B x (c x (s x, 0))) :=
    (hi.comp hs).mdifferentiable (by simp)
  have key (t : ∀ x, F x) (ht : ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, A)) ∞
      (fun x => TotalSpace.mk' A x (t x))) :
      MDifferentiable 𝓘(ℂ, V) (𝓘(ℂ, V).prod 𝓘(ℂ, B))
        (fun x => TotalSpace.mk' B x (c x (s x, t x))) ↔
      ∀ x X, dolbeault (V := V) (B := B) (fun y => c y (t y, 0)) x X =
        Complex.I • dolbeault (V := V) (B := B) (fun y => c y (s y, 0)) x X := by
    have ht' : MDifferentiable 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, B))
        (fun x => TotalSpace.mk' B x (c x (t x, 0))) :=
      (hi.comp ht).mdifferentiable (by simp)
    change (∀ x, _) ↔ ∀ x, _
    apply forall_congr'
    intro x
    let e := trivializationAt B E x
    let f : M → B := fun y => (e (TotalSpace.mk' B y (c y (s y, 0)))).2
    let g : M → B := fun y => (e (TotalSpace.mk' B y (c y (t y, 0)))).2
    let w : M → B := fun y => (e (TotalSpace.mk' B y (c y (s y, t y)))).2
    have hf : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, B) f x :=
      (mdifferentiableAt_section 𝓘(ℝ, V) _).1 (hs' x)
    have hg : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, B) g x :=
      (mdifferentiableAt_section 𝓘(ℝ, V) _).1 (ht' x)
    have hloc : w =ᶠ[𝓝 x] (fun y => f y + Complex.I • g y) := by
      filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt B E x)] with y hy
      dsimp only [w, f, g]
      simp only [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hy, heq t y,
        map_add, map_smul]
    rw [mdifferentiableAt_section, hloc.mdifferentiableAt_iff]
    rw [coords]
    have hcont : ContinuousAt (fun y => f y + Complex.I • g y) x :=
      hf.continuousAt.add (hg.continuousAt.const_smul Complex.I)
    rw [and_iff_right hcont]
    change DifferentiableAt ℂ (fun z => (f ∘ (chartAt V x).symm) z +
      Complex.I • (g ∘ (chartAt V x).symm) z) (chartAt V x x) ↔ _
    rw [cr ((coords f x).1 hf).2 ((coords g x).1 hg).2]
    apply forall_congr' 
    intro X
    let Dg : V →L[ℝ] B := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, B) g x
    let Df : V →L[ℝ] B := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, B) f x
    have hDg : Dg = fderiv ℝ (g ∘ (chartAt V x).symm) (chartAt V x x) := deriv_coords g x hg
    have hDf : Df = fderiv ℝ (f ∘ (chartAt V x).symm) (chartAt V x x) := deriv_coords f x hf
    unfold dolbeault
    change _ ↔ e.symmL ℂ x ((2 : ℂ)⁻¹ •
      (Dg X + Complex.I •
        Dg (Complex.I • X))) =
      Complex.I • e.symmL ℂ x ((2 : ℂ)⁻¹ •
      (Df X + Complex.I •
        Df (Complex.I • X)))
    rw [hDg, hDf, ← (e.symmL ℂ x).map_smul]
    have hinj : Function.Injective (e.symmL ℂ x) :=
      Function.LeftInverse.injective (Trivialization.continuousLinearMapAt_symmL e (mem_baseSet_trivializationAt B E x))
    rw [hinj.eq_iff, smul_comm Complex.I ((2 : ℂ)⁻¹)]
    exact (smul_right_injective B (by norm_num : (2 : ℂ)⁻¹ ≠ 0)).eq_iff.symm
  constructor
  · rintro ⟨v,t,hv,ht,hvt⟩
    have h : v = fun x => c x (s x, t x) := funext hvt
    subst v
    exact ⟨t,ht,(key t ht).1 hv⟩
  · rintro ⟨t,ht,h⟩
    exact ⟨fun x => c x (s x, t x),t,(key t ht).2 h,ht,fun _ => rfl⟩
