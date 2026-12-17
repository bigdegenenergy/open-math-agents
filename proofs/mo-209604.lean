import OMAStatements.S_mo_209604

open OMA.S_mo_209604
open scoped BigOperators ContDiff

namespace OMA.P_mo_209604

private theorem field_smooth {n r : ℕ} (f : smoothFields n r) :
    ContDiff ℝ ∞ f.val := f.property

private theorem dirac_smooth {n r : ℕ}
    (gamma : Fin (n + 1) → Spinor r →L[ℂ] Spinor r) (f : smoothFields n r) :
    ContDiff ℝ ∞ (diracValue gamma f.val) := by
  have hd := (contDiff_infty_iff_fderiv.mp (field_smooth f)).2
  unfold diracValue
  apply ContDiff.sum
  intro i _
  exact ((gamma i).restrictScalars ℝ).contDiff.comp (hd.clm_apply contDiff_const)

private noncomputable def dirac {n r : ℕ}
    (gamma : Fin (n + 1) → Spinor r →L[ℂ] Spinor r) :
    (smoothFields n r) →ₗ[ℂ] (smoothFields n r) where
  toFun f := ⟨diracValue gamma f.val, dirac_smooth gamma f⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    change diracValue gamma (fun y => f.val y + g.val y) x =
      diracValue gamma f.val x + diracValue gamma g.val x
    have hf := (contDiff_infty_iff_fderiv.mp (field_smooth f)).1 x
    have hg := (contDiff_infty_iff_fderiv.mp (field_smooth g)).1 x
    rw [diracValue, diracValue, diracValue, fderiv_fun_add hf hg]
    simp only [ContinuousLinearMap.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change diracValue gamma (fun y => c • f.val y) x =
      c • diracValue gamma f.val x
    have hf := (contDiff_infty_iff_fderiv.mp (field_smooth f)).1 x
    rw [diracValue, diracValue, fderiv_fun_const_smul hf c, Finset.smul_sum]
    simp only [smul_apply, ContinuousLinearMap.map_smul]

private def timeCoord (n : ℕ) : Spacetime n →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (0 : Fin (n + 1))

private theorem dirac_time {n r : ℕ}
    (gamma : Fin (n + 1) → Spinor r →L[ℂ] Spinor r)
    {a : Spacetime n → ℝ} {x : Spacetime n} {c : ℝ}
    (h : HasFDerivAt a (c • timeCoord n) x) (v : Spinor r) :
    diracValue gamma (fun y => a y • v) x = c • gamma 0 v := by
  rw [diracValue, (h.smul_const v).fderiv, Finset.sum_eq_single 0]
  · change gamma 0 ((c * axis (0 : Fin (n + 1)) 0) • v) = _
    simp [axis]
  · intro i _ hi
    change gamma i ((c * axis i 0) • v) = 0
    simp [axis, Ne.symm hi]
  · simp

private theorem dirac_sq_nonzero {n r : ℕ}
    (gamma : Fin (n + 1) → Spinor r →L[ℂ] Spinor r)
    (hClifford : CliffordRelations gamma) :
    ∃ f, dirac gamma (dirac gamma f) ≠ 0 := by
  let v : Spinor r := fun _ => 1
  let q : Spacetime n → ℝ := fun x => timeCoord n x * timeCoord n x
  have hq : ContDiff ℝ ∞ q := (timeCoord n).contDiff.mul (timeCoord n).contDiff
  let f : smoothFields n r := ⟨fun x => q x • v, hq.smul_const v⟩
  have hfirst : (dirac gamma f).val =
      fun x => ((2 : ℝ) * timeCoord n x) • gamma 0 v := by
    funext x
    change diracValue gamma (fun y => q y • v) x = _
    apply dirac_time
    have h : HasFDerivAt (timeCoord n) (timeCoord n) x := (timeCoord n).hasFDerivAt
    simpa only [q, Pi.mul_def, two_mul, add_smul] using h.mul h
  have hsecond (x : Spacetime n) : (dirac gamma (dirac gamma f)).val x = v := by
    change diracValue gamma (dirac gamma f).val x = v
    rw [hfirst]
    have h : HasFDerivAt (fun y => (2 : ℝ) * timeCoord n y)
        ((2 : ℝ) • timeCoord n) x := ((2 : ℝ) • timeCoord n).hasFDerivAt
    rw [dirac_time gamma h (gamma 0 v), two_smul]
    simpa [metric] using hClifford 0 0 v
  refine ⟨f, fun h => ?_⟩
  have hz := congrArg (fun g : smoothFields n r => g.val 0 0) h
  rw [show (dirac gamma (dirac gamma f)).val 0 0 = v 0 from
    congrFun (hsecond 0) 0] at hz
  change (1 : ℂ) = 0 at hz
  exact one_ne_zero hz

private theorem restrict_to_square_kernel {n r : ℕ}
    (D : (smoothFields n r) →ₗ[ℂ] (smoothFields n r)) :
    ∃ δ : LinearMap.ker (D.comp D) →ₗ[ℂ] LinearMap.ker (D.comp D),
        (∀ f, (δ f).val = D f.val) ∧ LinearMap.range δ ≤ LinearMap.ker δ := by
  let K := LinearMap.ker (D.comp D)
  have hzero (f : K) : D (D f.val) = 0 := f.property
  let δ : K →ₗ[ℂ] K := (D.comp K.subtype).codRestrict K (fun f => by
    change D (D (D f.val)) = 0
    rw [hzero f, map_zero])
  refine ⟨δ, fun _ => rfl, ?_⟩
  intro f hf
  obtain ⟨g, rfl⟩ := LinearMap.mem_range.mp hf
  change δ (δ g) = 0
  apply Subtype.ext
  exact hzero g

end OMA.P_mo_209604

theorem OMA.solution : type_of% @OMA.S_mo_209604.main := by
  intro n r gamma hClifford
  exact ⟨OMA.P_mo_209604.dirac gamma, fun _ _ => rfl,
    OMA.P_mo_209604.dirac_sq_nonzero gamma hClifford,
    OMA.P_mo_209604.restrict_to_square_kernel _⟩
