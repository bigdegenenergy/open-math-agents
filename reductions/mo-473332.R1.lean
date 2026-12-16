import OMAStatements.S_mo_473332

namespace OMA.R_mo_473332_R1

-- Credit: @bigdegenenergy
open OMA.S_mo_473332 (Torus SphereTwo AntipodalEquivariant torusAntipode)
open scoped RealInnerProductSpace

/-- If the first-coordinate equatorial map makes a nonobtuse angle with `f`
pointwise, it is itself an equivariant homotopy endpoint. No null-homotopy
assumption is needed in this case. -/
def H1 : Prop :=
  ∀ (n : ℕ) (f : C(Torus (n + 1), SphereTwo)),
    AntipodalEquivariant f →
    (∀ x, 0 ≤ ⟪(f x : EuclideanSpace ℝ (Fin 3)),
      WithLp.toLp 2 ![(x 0 : ℂ).re, (x 0 : ℂ).im, (0 : ℝ)]⟫) →
    ∃ g : C(Torus (n + 1), SphereTwo),
      (∀ x, (g x : EuclideanSpace ℝ (Fin 3)) =
        WithLp.toLp 2 ![(x 0 : ℂ).re, (x 0 : ℂ).im, (0 : ℝ)]) ∧
      ∃ H : f.Homotopy g, ∀ t : unitInterval,
        AntipodalEquivariant (fun x => H (t, x))

lemma eqtr_norm (z : Circle) :
    ‖(WithLp.toLp 2 ![(z : ℂ).re, (z : ℂ).im, (0 : ℝ)] :
      EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hs := Complex.sq_norm (z : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at hs
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, pow_two, ← hs]

set_option maxHeartbeats 800000 in
lemma hemisphere_case : H1 := by
  intro n f hf ha
  let e : Torus (n + 1) → EuclideanSpace ℝ (Fin 3) := fun x =>
    WithLp.toLp 2 ![(x 0 : ℂ).re, (x 0 : ℂ).im, (0 : ℝ)]
  have ec : Continuous e := by
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (by
      apply continuous_pi
      intro i
      have c : Continuous (fun x : Torus (n + 1) => (x 0 : ℂ)) :=
        continuous_subtype_val.comp (continuous_apply 0)
      fin_cases i
      · exact Complex.continuous_re.comp c
      · exact Complex.continuous_im.comp c
      · exact continuous_const)
  have en (x : Torus (n + 1)) : ‖e x‖ = 1 := eqtr_norm (x 0)
  have eo (x : Torus (n + 1)) : e (torusAntipode x) = -e x := by
    apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
    funext i
    fin_cases i <;> simp [e, torusAntipode, EuclideanSpace.equiv]
  let g : C(Torus (n + 1), SphereTwo) :=
    ⟨fun x => ⟨e x, mem_sphere_zero_iff_norm.mpr (en x)⟩, ec.subtype_mk _⟩
  let v : unitInterval × Torus (n + 1) → EuclideanSpace ℝ (Fin 3) := fun p =>
    (1 - (p.1 : ℝ)) • (f p.2 : EuclideanSpace ℝ (Fin 3)) + (p.1 : ℝ) • e p.2
  have vc : Continuous v := by
    have tc : Continuous (fun p : unitInterval × Torus (n + 1) => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub tc).smul
      (continuous_subtype_val.comp (f.continuous.comp continuous_snd))).add
      (tc.smul (ec.comp continuous_snd))
  have fn (x : Torus (n + 1)) : ‖(f x : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (f x).property
  have vn (p : unitInterval × Torus (n + 1)) : v p ≠ 0 := by
    rcases p with ⟨t, x⟩
    by_cases ht : (t : ℝ) = 1
    · simpa [v, ht] using (norm_pos_iff.mp (by rw [en]; exact zero_lt_one) : e x ≠ 0)
    · have hpos : 0 < 1 - (t : ℝ) := sub_pos.mpr (lt_of_le_of_ne (unitInterval.le_one t) ht)
      have hinner : 0 < ⟪(f x : EuclideanSpace ℝ (Fin 3)), v (t, x)⟫ := by
        change 0 < ⟪(f x : EuclideanSpace ℝ (Fin 3)),
          (1 - (t : ℝ)) • (f x : EuclideanSpace ℝ (Fin 3)) + (t : ℝ) • e x⟫
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, fn, one_pow, mul_one]
        exact add_pos_of_pos_of_nonneg hpos (mul_nonneg (unitInterval.nonneg t) (ha x))
      intro hz
      rw [hz, inner_zero_right] at hinner
      exact (lt_irrefl 0) hinner
  let w : unitInterval × Torus (n + 1) → EuclideanSpace ℝ (Fin 3) := fun p =>
    ‖v p‖⁻¹ • v p
  have wn (p) : ‖w p‖ = 1 := by
    change ‖‖v p‖⁻¹ • v p‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (vn p))]
  have wc : Continuous w := (vc.norm.inv₀ fun p => norm_ne_zero_iff.mpr (vn p)).smul vc
  let H : f.Homotopy g :=
    { toFun := fun p => ⟨w p, mem_sphere_zero_iff_norm.mpr (wn p)⟩
      continuous_toFun := wc.subtype_mk _
      map_zero_left := by
        intro x
        apply Subtype.ext
        change w (0, x) = _
        simp [w, v, fn]
      map_one_left := by
        intro x
        apply Subtype.ext
        change w (1, x) = e x
        simp [w, v, en] }
  refine ⟨g, fun _ => rfl, H, ?_⟩
  intro t x
  have hneg : (f (torusAntipode x) : EuclideanSpace ℝ (Fin 3)) =
      -(f x : EuclideanSpace ℝ (Fin 3)) := congrArg Subtype.val (hf x)
  have vo : v (t, torusAntipode x) = -v (t, x) := by
    simp only [v, hneg, eo, smul_neg, neg_add_rev]
    exact add_comm _ _
  apply Subtype.ext
  change ‖v (t, torusAntipode x)‖⁻¹ • v (t, torusAntipode x) = -w (t, x)
  simp [vo, w]

private lemma no_equivariant_zero (f : C(Torus 0, SphereTwo)) :
    ¬ AntipodalEquivariant f := by
  intro hf
  let x : Torus 0 := fun i => Fin.elim0 i
  have hx : torusAntipode x = x := funext (fun i => Fin.elim0 i)
  have h := hf x
  rw [hx] at h
  exact (ne_neg_of_mem_unit_sphere ℝ (f x)) h

private lemma equator_not_surjective {n : ℕ} (g : C(Torus (n + 1), SphereTwo))
    (hg : ∀ x, (g x : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![(x 0 : ℂ).re, (x 0 : ℂ).im, (0 : ℝ)]) :
    ¬ Function.Surjective g := by
  let north : SphereTwo := ⟨WithLp.toLp 2 ![0, 0, (1 : ℝ)], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp⟩
  intro hs
  obtain ⟨x, hx⟩ := hs north
  have hz := congrArg (fun y : SphereTwo => (y : EuclideanSpace ℝ (Fin 3)) 2) hx
  change (g x : EuclideanSpace ℝ (Fin 3)) 2 = (1 : ℝ) at hz
  rw [hg] at hz
  exact zero_ne_one hz

/-- The remaining case allows an obtuse angle at at least one point and asks
only for an equivariant homotopy to some non-surjective endpoint. -/
def H2 : Prop :=
  ∀ (n : ℕ) (f : C(Torus (n + 1), SphereTwo)),
    AntipodalEquivariant f → f.Nullhomotopic →
    (∃ x, ⟪(f x : EuclideanSpace ℝ (Fin 3)),
      WithLp.toLp 2 ![(x 0 : ℂ).re, (x 0 : ℂ).im, (0 : ℝ)]⟫ < 0) →
    ∃ g : C(Torus (n + 1), SphereTwo), (¬ Function.Surjective g) ∧
      ∃ H : f.Homotopy g, ∀ t : unitInterval,
        AntipodalEquivariant (fun x => H (t, x))

theorem main : H1 → H2 → type_of% @OMA.S_mo_473332.main := by
  intro h1 h2 n f hf hnull
  cases n with
  | zero => exact (no_equivariant_zero f hf).elim
  | succ n =>
    by_cases h : ∃ x, ⟪(f x : EuclideanSpace ℝ (Fin 3)),
      WithLp.toLp 2 ![(x 0 : ℂ).re, (x 0 : ℂ).im, (0 : ℝ)]⟫ < 0
    · exact h2 n f hf hnull h
    · obtain ⟨g, hg, H, he⟩ := h1 n f hf (fun x => le_of_not_gt (fun hx => h ⟨x, hx⟩))
      exact ⟨g, equator_not_surjective g hg, H, he⟩

end OMA.R_mo_473332_R1
