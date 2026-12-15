import OMAStatements.S_mo_483823
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Prod

open OMA.S_mo_483823
open Set Filter
open scoped Topology ContDiff

namespace OMA.P_mo_483823

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem sphere_norm {d : ℕ} (w : Sphere d) : ‖(w : V d)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using w.property

theorem radial_pos {d : ℕ} (g : Sphere d → ℝ) (w : Sphere d) {r : ℝ} (hr : 0 < r) :
    radialExt g (r • (w : V d)) = g w := by
  have hw : (w : V d) ≠ 0 := by
    intro h
    simpa [h] using sphere_norm w
  unfold radialExt
  rw [dif_neg (smul_ne_zero hr.ne' hw)]
  congr 1
  apply Subtype.ext
  change ‖r • (w : V d)‖⁻¹ • (r • (w : V d)) = (w : V d)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, sphere_norm, mul_one, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

theorem norm_smooth {d : ℕ} :
    ContDiffOn ℝ ∞ (norm : V d → ℝ) ({0}ᶜ : Set (V d)) :=
  fun _ hx => (contDiffAt_norm ℝ (show _ ≠ 0 from hx)).contDiffWithinAt

theorem jet_smooth {d : ℕ} (j : ℕ) (f : V d → ℝ)
    (hf : ContDiffOn ℝ ∞ f ({0}ᶜ : Set (V d))) :
    IsSmoothOnSphere (radialDerivOnSphere j f) := by
  let s : Set (ℝ × V d) := Ioi 0 ×ˢ ({0}ᶜ : Set (V d))
  have hs : IsOpen s := isOpen_Ioi.prod isClosed_singleton.isOpen_compl
  have aux (m : ℕ) : ∃ F : ℝ × V d → ℝ, ContDiffOn ℝ ∞ F s ∧
      ∀ r : ℝ, ∀ x : V d, 0 < r → x ≠ 0 →
        iteratedDeriv m (fun t : ℝ => f (t • x)) r = F (r, x) := by
    induction m with
    | zero =>
      refine ⟨fun p => f (p.1 • p.2), hf.comp (contDiffOn_fst.smul contDiffOn_snd) ?_, ?_⟩
      · intro p hp
        exact smul_ne_zero (ne_of_gt hp.1) hp.2
      · intro r x hr hx
        simp
    | succ m ih =>
      obtain ⟨F, hF, hEq⟩ := ih
      refine ⟨fun p => fderivWithin ℝ F s p (1, 0),
        (hF.fderivWithin hs.uniqueDiffOn (by simp)).clm_apply contDiffOn_const, ?_⟩
      intro r x hr hx
      have hp : (r, x) ∈ s := ⟨hr, hx⟩
      have hnear : iteratedDeriv m (fun t : ℝ => f (t • x)) =ᶠ[𝓝 r] fun t => F (t, x) := by
        filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
        exact hEq t x ht hx
      rw [iteratedDeriv_succ, hnear.deriv_eq]
      have hD := (hF.contDiffAt (hs.mem_nhds hp)).differentiableAt (by simp)
      change _ = fderivWithin ℝ F s (r, x) (1, 0)
      rw [fderivWithin_eq_fderiv (hs.uniqueDiffOn _ hp) hD]
      have hline : HasDerivAt (fun t : ℝ => (t, x)) (1, 0) r :=
        (hasDerivAt_id' (x := r)).prodMk (hasDerivAt_const r x)
      exact (hD.hasFDerivAt.comp_hasDerivAt r hline).deriv
  obtain ⟨F, hF, hEq⟩ := aux j
  have hnormalize : ContDiffOn ℝ ∞ (fun x : V d => ‖x‖⁻¹ • x) ({0}ᶜ : Set (V d)) :=
    (norm_smooth.inv fun _ hx => norm_ne_zero_iff.mpr hx).smul contDiffOn_id
  have hpair : ContDiffOn ℝ ∞ (fun x : V d => ((1 : ℝ), ‖x‖⁻¹ • x))
      ({0}ᶜ : Set (V d)) := contDiffOn_const.prodMk hnormalize
  refine (hF.comp hpair ?_).congr ?_
  · intro x hx
    change (0 < (1 : ℝ)) ∧ ‖x‖⁻¹ • x ≠ 0
    exact ⟨zero_lt_one, smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx)) hx⟩
  · intro x hx
    have hx0 : x ≠ 0 := hx
    rw [radialExt, dif_neg hx0]
    exact hEq 1 (‖x‖⁻¹ • x) zero_lt_one
      (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx0)) hx0)

theorem test_jet {d : ℕ} (g : Sphere d → ℝ) {k : ℕ} (hk : 0 < k) (j : ℕ) :
    radialDerivOnSphere j (fun x : V d =>
      (‖x‖ ^ 2 - 1) * ((‖x‖ - 1) ^ (k - 1) * radialExt g x / (‖x‖ + 1))) =
        if j = k then (k.factorial : ℝ) • g else 0 := by
  have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hshift : iteratedDeriv j (fun r : ℝ => (r - 1) ^ k) 1 =
      if j = k then (k.factorial : ℝ) else 0 := by
    calc
      _ = iteratedDeriv j (fun r : ℝ => r ^ k) 0 := by
        simpa only [sub_self] using
          congrFun (iteratedDeriv_comp_sub_const j (fun r : ℝ => r ^ k) 1) 1
      _ = _ := by rw [iteratedDeriv_fun_pow_zero]; split <;> simp
  funext w
  unfold radialDerivOnSphere
  have he : (fun r : ℝ => (‖r • (w : V d)‖ ^ 2 - 1) *
      ((‖r • (w : V d)‖ - 1) ^ (k - 1) * radialExt g (r • (w : V d)) /
        (‖r • (w : V d)‖ + 1))) =ᶠ[𝓝 1] (fun r : ℝ => (r - 1) ^ k * g w) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Ioi 0 by exact mem_Ioi.mpr zero_lt_one)] with r hr
    have hr' : 0 < r := hr
    have hpow : (r - 1) ^ k = (r - 1) ^ (k - 1) * (r - 1) := by
      conv_lhs => rw [← hk', pow_succ]
    rw [radial_pos g w hr', norm_smul, Real.norm_eq_abs, abs_of_pos hr', sphere_norm, mul_one, hpow]
    field_simp [show r + 1 ≠ 0 by positivity]
    <;> ring
  rw [he.iteratedDeriv_eq j, iteratedDeriv_mul_const_field, hshift]
  split <;> simp [Pi.smul_apply, smul_eq_mul]

end OMA.P_mo_483823

open OMA.P_mo_483823

theorem OMA.solution : type_of% @OMA.S_mo_483823.main := by
  intro d n U
  constructor
  · intro h k hk g hg
    let f : V d → ℝ := fun x => (‖x‖ - 1) ^ (k.val - 1) * radialExt g x / (‖x‖ + 1)
    have hf : ContDiffOn ℝ ∞ f ({0}ᶜ : Set (V d)) :=
      (((norm_smooth.sub contDiffOn_const).pow _).mul hg).div
        (norm_smooth.add contDiffOn_const) fun x _ => by positivity
    have hsum := h f hf
    change (∑ j : Fin (n + 1), U j (radialDerivOnSphere j.val
      (fun x => (‖x‖ ^ 2 - 1) * ((‖x‖ - 1) ^ (k.val - 1) * radialExt g x / (‖x‖ + 1))))) = 0 at hsum
    simp_rw [test_jet g hk] at hsum
    rw [Finset.sum_eq_single k] at hsum
    · simp only [if_true, map_smul, smul_eq_mul] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast Nat.factorial_ne_zero k.val)
    · intro j _ hj
      rw [if_neg (fun e => hj (Fin.ext e)), map_zero]
    · simp
  · intro h φ hφ
    let f : V d → ℝ := fun x => (‖x‖ ^ 2 - 1) * φ x
    have hf : ContDiffOn ℝ ∞ f ({0}ᶜ : Set (V d)) :=
      ((contDiff_norm_sq ℝ).contDiffOn.sub contDiffOn_const).mul hφ
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : 0 < k.val
    · exact h k hk _ (jet_smooth k.val f hf)
    · have hz : k.val = 0 := Nat.eq_zero_of_not_pos hk
      have he : radialDerivOnSphere k.val f = 0 := by
        funext w
        simp [hz, radialDerivOnSphere, f, sphere_norm]
      change U k (radialDerivOnSphere k.val f) = 0
      rw [he, map_zero]
