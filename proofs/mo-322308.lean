import OMAStatements.S_mo_322308

open OMA.S_mo_322308
open ContinuousLinearMap Filter Set
open scoped Manifold ContDiff Topology

namespace OMA.P_mo_322308

noncomputable section

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {contra : Bool}

lemma action_one (F : SmoothEndAction V W contra) : action F (1 : End V) = 1 := by
  cases contra <;> simp [action, F.map_one]

lemma action_mul_units (F : SmoothEndAction V W contra) (a b : (End V)ˣ) :
    action F (↑(a * b)) = action F a * action F b := by
  cases contra
  · simpa [action] using F.map_mul (a : End V) (b : End V)
  · change F.map (Ring.inverse (↑(a * b) : End V)) =
      F.map (Ring.inverse (a : End V)) * F.map (Ring.inverse (b : End V))
    rw [Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev]
    exact F.map_mul (↑(b⁻¹) : End V) (↑(a⁻¹) : End V)

def unitAction (F : SmoothEndAction V W contra) : (End V)ˣ →* (End W)ˣ where
  toFun a :=
    { val := action F a
      inv := action F (↑(a⁻¹))
      val_inv := by rw [← action_mul_units, mul_inv_cancel, Units.val_one, action_one]
      inv_val := by rw [← action_mul_units, inv_mul_cancel, Units.val_one, action_one] }
  map_one' := Units.ext (action_one F)
  map_mul' a b := Units.ext (action_mul_units F a b)

lemma coe_unitAction (F : SmoothEndAction V W contra) (a : (End V)ˣ) :
    (unitAction F a : End W) = action F a := rfl

variable [FiniteDimensional ℝ V]

lemma action_smooth_at (F : SmoothEndAction V W contra) (a : (End V)ˣ) :
    ContDiffAt ℝ ∞ (action F) (a : End V) := by
  cases contra
  · exact F.smooth.contDiffAt
  · change ContDiffAt ℝ ∞ (F.map ∘ Ring.inverse) (a : End V)
    have hinv : ContDiffAt ℝ ∞ (Ring.inverse : End V → End V) (a : End V) :=
      contDiffAt_ringInverse ℝ a
    exact F.smooth.contDiffAt.comp (a : End V) hinv

lemma action_diff_at (F : SmoothEndAction V W contra) (a : (End V)ˣ) :
    DifferentiableAt ℝ (action F) (a : End V) :=
  (action_smooth_at F a).differentiableAt (by simp)

lemma action_diff_sign (F : SmoothEndAction V W contra) :
    fderiv ℝ (action F) 1 = if contra then -fderiv ℝ F.map 1 else fderiv ℝ F.map 1 := by
  cases contra
  · rfl
  · change fderiv ℝ (F.map ∘ Ring.inverse) 1 = -fderiv ℝ F.map 1
    have hf : DifferentiableAt ℝ F.map (Ring.inverse (1 : End V)) :=
      F.smooth.contDiffAt.differentiableAt (by simp)
    rw [fderiv_comp 1 hf (differentiableAt_inverse isUnit_one)]
    rw [show Ring.inverse (1 : End V) = 1 from Ring.inverse_one (End V)]
    rw [show fderiv ℝ (Ring.inverse : End V → End V) 1 =
      -mulLeftRight ℝ (End V) 1 1 by
        simpa only [inv_one, Units.val_one] using
          (fderiv_inverse (𝕜 := ℝ) (1 : (End V)ˣ))]
    apply ContinuousLinearMap.ext
    intro z
    simp

lemma action_diff_translate (F : SmoothEndAction V W contra) (a b : (End V)ˣ) (z : End V) :
    fderiv ℝ (action F) (↑(a * b)) ((a : End V) * z * (b : End V)) =
      action F a * fderiv ℝ (action F) 1 z * action F b := by
  let l := mulLeftRight ℝ (End V) (a : End V) (b : End V)
  let l' := mulLeftRight ℝ (End W) (action F a) (action F b)
  have hl : l 1 = (↑(a * b) : End V) := by simp [l]
  have he : action F ∘ l =ᶠ[𝓝 (1 : End V)] l' ∘ action F := by
    filter_upwards [(1 : (End V)ˣ).nhds] with y hy
    change IsUnit y at hy
    obtain ⟨u, rfl⟩ := hy
    change action F (↑((a * u) * b)) = _
    rw [action_mul_units, action_mul_units]
    rfl
  have h₁ := (action_diff_at F (a * b)).hasFDerivAt
  rw [← hl] at h₁
  have h₂ := (l'.hasFDerivAt (x := action F 1)).comp (1 : End V)
    (action_diff_at F 1).hasFDerivAt
  have hd := (h₁.comp (1 : End V) l.hasFDerivAt).unique (h₂.congr_of_eventuallyEq he)
  rw [hl] at hd
  exact congrArg (fun m : End V →L[ℝ] End W => m z) hd

lemma action_diff_right (F : SmoothEndAction V W contra) (a : (End V)ˣ) (z : End V) :
    fderiv ℝ (action F) (a : End V) (z * (a : End V)) =
      fderiv ℝ (action F) 1 z * action F a := by
  simpa [action_one] using action_diff_translate F 1 a z

lemma action_diff_left (F : SmoothEndAction V W contra) (a : (End V)ˣ) (z : End V) :
    fderiv ℝ (action F) (a : End V) ((a : End V) * z) =
      action F a * fderiv ℝ (action F) 1 z := by
  simpa [action_one] using action_diff_translate F a 1 z

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

lemma action_comp_diff (F : SmoothEndAction V W contra) {f : M → End V} {x : M}
    (a : (End V)ˣ) (ha : f x = a) (hf : MDifferentiableAt I 𝓘(ℝ, End V) f x) :
    dToEnd I (action F ∘ f) x = (fderiv ℝ (action F) (a : End V)).comp (dToEnd I f x) := by
  have hd : MDifferentiableAt 𝓘(ℝ, End V) 𝓘(ℝ, End W) (action F) (f x) := by
    rw [ha]
    exact (action_diff_at F a).mdifferentiableAt
  unfold dToEnd
  rw [mfderiv_comp x hd hf, mfderiv_eq_fderiv, ha]
  rfl

lemma induced_atlas (F : SmoothEndAction V W contra) {ι : Type*} {U : ι → Set M}
    {g : ι → ι → M → (End V)ˣ} (atlas : BundleAtlas I U g) :
    BundleAtlas I U (fun i j x => unitAction F (g i j x)) where
  openSet := atlas.openSet
  cover := atlas.cover
  smooth i j x hx := by
    change ContMDiffWithinAt I 𝓘(ℝ, End W) ∞
      (action F ∘ transition g i j) (U i ∩ U j) x
    exact (action_smooth_at F (g i j x)).contMDiffAt.comp_contMDiffWithinAt x
      (atlas.smooth i j x hx)
  ident i x hx := by rw [atlas.ident i x hx, map_one]
  cocycle i j k x hi hj hk := by rw [← map_mul, atlas.cocycle i j k x hi hj hk]

def induced_forms (F : SmoothEndAction V W contra) {ι : Type*} (form : Forms (M := M) I ι V) :
    Forms (M := M) I ι W :=
  fun i x => (fderiv ℝ (action F) 1).comp (form i x)

lemma induced_connection [IsManifold I ∞ M] (F : SmoothEndAction V W contra)
    {ι : Type*} {U : ι → Set M} {g : ι → ι → M → (End V)ˣ}
    {form : Forms (M := M) I ι V} (atlas : BundleAtlas I U g)
    (conn : ConnectionInAtlas I U g form) :
    ConnectionInAtlas I U (fun i j x => unitAction F (g i j x)) (induced_forms F form) where
  smooth i := (fderiv ℝ (action F) 1).contDiff.contMDiff.comp_contMDiffOn (conn.smooth i)
  gauge i j x hi hj v := by
    let a := g i j x
    let D := fderiv ℝ (action F) 1
    have hf := (atlas.smooth i j).contMDiffAt
      (((atlas.openSet i).inter (atlas.openSet j)).mem_nhds ⟨hi, hj⟩)
    have hd := action_comp_diff (f := transition g i j) (x := x) F a rfl
      (hf.mdifferentiableAt (by simp))
    change D (form i x v) * action F a + dToEnd I (action F ∘ transition g i j) x v =
      action F a * D (form j x v)
    rw [hd, ContinuousLinearMap.comp_apply, ← action_diff_right, ← action_diff_left, ← map_add]
    exact congrArg (fderiv ℝ (action F) (a : End V)) (conn.gauge i j x hi hj v)

lemma principal_agreement {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
    (F : SmoothEndAction V W contra) (ρ : G →* (End V)ˣ)
    (hρ : ContMDiff I 𝓘(ℝ, End V) ∞ (fun z => (ρ z : End V))) :
    ContMDiff I 𝓘(ℝ, End W) ∞ (fun z => (unitAction F (ρ z) : End W)) ∧
    dToEnd I (fun z => (unitAction F (ρ z) : End W)) 1 =
      (fderiv ℝ (action F) 1).comp (dToEnd I (fun z => (ρ z : End V)) 1) := by
  constructor
  · intro z
    change ContMDiffAt I 𝓘(ℝ, End W) ∞ (action F ∘ fun z => (ρ z : End V)) z
    exact (action_smooth_at F (ρ z)).contMDiffAt.comp z (hρ z)
  · exact action_comp_diff (f := fun z => (ρ z : End V)) (x := 1) F 1 (by simp)
      ((hρ 1).mdifferentiableAt (by simp))

end

end OMA.P_mo_322308

open OMA.P_mo_322308

theorem OMA.solution : type_of% @OMA.S_mo_322308.main := by
  intros
  rename_i V W _ _ _ _ E H M _ _ _ I _ _ _ _ _ ι K L G _ _ _ _ J _ _ _ _ contra F U g form atlas conn
  exact ⟨unitAction F, fderiv ℝ (action F) 1, induced_forms F form, coe_unitAction F, rfl,
    action_diff_sign F, induced_atlas F atlas, induced_connection F atlas conn,
    fun _ _ _ => rfl, fun ρ hρ => principal_agreement F ρ hρ⟩
