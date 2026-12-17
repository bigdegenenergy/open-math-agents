import OMAStatements.S_mo_397661

namespace OMA.P_mo_397661

open OMA.S_mo_397661
open Set Filter Topology
open scoped ContDiff

abbrev project : Model → KleinBundle := Quotient.mk kleinSetoid

theorem project_eq {x y : Model} :
    project x = project y ↔ ∃ m n : ℤ, y = move m n x :=
  @Quotient.eq _ kleinSetoid x y

theorem sign_cases (n : ℤ) : sign n = 1 ∨ sign n = -1 := by
  rw [sign, neg_one_zpow_eq_ite]
  split <;> simp

noncomputable def linearPart (n : ℤ) : Model →L[ℂ] Model :=
  (sign n • ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem linearPart_apply (n : ℤ) (x : Model) :
    linearPart n x = (sign n * x.1, x.2) := rfl

theorem move_eq (m n : ℤ) :
    move m n = fun x => linearPart n x + ((m : ℂ), (n : ℂ)) := rfl

theorem move_dist (m n : ℤ) (x y : Model) : dist (move m n x) (move m n y) = dist x y := by
  rcases sign_cases n with h | h <;>
    simp [Prod.dist_eq, move, h, dist_add_right]

theorem project_open : IsOpenQuotientMap project := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', ?_⟩
  intro u hu
  apply (show IsQuotientMap project from isQuotientMap_quotient_mk').isOpen_preimage.mp
  have h : project ⁻¹' (project '' u) = ⋃ m : ℤ, ⋃ n : ℤ, move m n ⁻¹' u := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨m, n, rfl⟩ := project_eq.mp hxy.symm
      exact ⟨m, n, hy⟩
    · rintro ⟨m, n, hmn⟩
      exact ⟨move m n x, hmn, (project_eq.mpr ⟨m, n, rfl⟩).symm⟩
  rw [h]
  exact isOpen_iUnion fun m => isOpen_iUnion fun n =>
    hu.preimage (show Continuous (move m n) by
      simp only [move_eq]
      fun_prop)

theorem eq_of_near {x y : Model} (h : project x = project y)
    (hd : dist y x < 1) : x = y := by
  obtain ⟨m, n, rfl⟩ := project_eq.mp h
  rw [Prod.dist_eq, max_lt_iff] at hd
  have small (k : ℤ) (hk : ‖(k : ℂ)‖ < 1) : k = 0 := by
    rw [Complex.norm_intCast, abs_lt] at hk
    have h₁ : (-1 : ℤ) < k := by exact_mod_cast hk.1
    have h₂ : k < (1 : ℤ) := by exact_mod_cast hk.2
    omega
  have hn : n = 0 := small n (by simpa [dist_eq_norm, move] using hd.2)
  subst n
  have hm : m = 0 := small m (by simpa [dist_eq_norm, move, sign] using hd.1)
  subst m
  simp [move, sign]

theorem relation_closed : IsClosed {p : Model × Model | project p.1 = project p.2} := by
  let A : Set ℂ := range (fun n : ℤ => (n : ℂ))
  have hA : IsClosed A := Complex.isClosed_range_intCast
  let evenMap (p : Model × Model) : Model := (p.2.1 - p.1.1, (p.2.2 - p.1.2) / 2)
  let oddMap (p : Model × Model) : Model := (p.2.1 + p.1.1, (p.2.2 - p.1.2 - 1) / 2)
  have he : Continuous evenMap := by dsimp [evenMap]; fun_prop
  have ho : Continuous oddMap := by dsimp [oddMap]; fun_prop
  have hr : {p : Model × Model | project p.1 = project p.2} =
      evenMap ⁻¹' (A ×ˢ A) ∪ oddMap ⁻¹' (A ×ˢ A) := by
    ext p
    rcases p with ⟨a, b⟩
    change (project a = project b) ↔
      ((b.1 - a.1 ∈ A ∧ (b.2 - a.2) / 2 ∈ A) ∨
       (b.1 + a.1 ∈ A ∧ (b.2 - a.2 - 1) / 2 ∈ A))
    constructor
    · intro hab
      obtain ⟨m, n, rfl⟩ := project_eq.mp hab
      obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
      · have hsign : sign (2 * k) = 1 := (even_two_mul k).neg_one_zpow
        left
        refine ⟨⟨m, ?_⟩, ⟨k, ?_⟩⟩ <;>
          simp only [move, hsign, Int.cast_mul, Int.cast_ofNat] <;> ring
      · have hsign : sign (2 * k + 1) = -1 :=
          (show Odd (2 * k + 1) from ⟨k, rfl⟩).neg_one_zpow
        right
        refine ⟨⟨m, ?_⟩, ⟨k, ?_⟩⟩ <;>
          simp only [move, hsign, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] <;> ring
    · rintro (⟨⟨m, hm⟩, ⟨k, hk⟩⟩ | ⟨⟨m, hm⟩, ⟨k, hk⟩⟩)
      · have hsign : sign (2 * k) = 1 := (even_two_mul k).neg_one_zpow
        apply project_eq.mpr
        refine ⟨m, 2 * k, Prod.ext ?_ ?_⟩
        · simp only [move, hsign, one_mul]
          linear_combination -hm
        · simp only [move, Int.cast_mul, Int.cast_ofNat]
          linear_combination -2 * hk
      · have hsign : sign (2 * k + 1) = -1 :=
          (show Odd (2 * k + 1) from ⟨k, rfl⟩).neg_one_zpow
        apply project_eq.mpr
        refine ⟨m, 2 * k + 1, Prod.ext ?_ ?_⟩
        · simp only [move, hsign]
          linear_combination -hm
        · simp only [move, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
          linear_combination -2 * hk
  rw [hr]
  exact ((hA.prod hA).preimage he).union ((hA.prod hA).preimage ho)

theorem injectiveOn_ball (x : Model) : InjOn project (Metric.ball x (1 / 3)) := by
  intro a ha b hb hab
  apply eq_of_near hab
  have h₁ := Metric.mem_ball.mp ha
  have h₂ := Metric.mem_ball.mp hb
  have h₃ := dist_triangle b x a
  rw [dist_comm x a] at h₃
  linarith

noncomputable def projectChart (x : Model) : OpenPartialHomeomorph Model KleinBundle :=
  OpenPartialHomeomorph.ofContinuousOpen ((injectiveOn_ball x).toPartialEquiv project _)
    project_open.continuous.continuousOn project_open.isOpenMap Metric.isOpen_ball

noncomputable def representative (i : KleinBundle) : Model :=
  (project_open.surjective i).choose

theorem project_representative (i : KleinBundle) : project (representative i) = i :=
  (project_open.surjective i).choose_spec

noncomputable def chart (i : KleinBundle) : OpenPartialHomeomorph KleinBundle Model :=
  (projectChart (representative i)).symm

theorem mem_chart (i : KleinBundle) : i ∈ (chart i).source := by
  change i ∈ project '' Metric.ball (representative i) (1 / 3)
  exact ⟨representative i, Metric.mem_ball_self (by norm_num), project_representative i⟩

theorem chart_symm (i : KleinBundle) (x : Model) : (chart i).symm x = project x := rfl

theorem project_chart {i y : KleinBundle} (hy : y ∈ (chart i).source) :
    project (chart i y) = y := by
  rw [← chart_symm i]
  exact (chart i).left_inv hy

theorem transition_local (i j : KleinBundle) (x : Model)
    (hx : x ∈ overlap (chart i) (chart j)) :
    ∃ m n : ℤ, (chart j ∘ (chart i).symm) =ᶠ[𝓝 x] move m n := by
  let f : Model → Model := chart j ∘ (chart i).symm
  let s : Set Model := overlap (chart i) (chart j)
  have hs : IsOpen s := (chart i).isOpen_inter_preimage_symm (chart j).open_source
  have hcont : ContinuousAt f x :=
    ((chart j).continuousOn.comp ((chart i).symm.continuousOn.mono
      (show s ⊆ (chart i).target from inter_subset_left))
      (show MapsTo (chart i).symm s (chart j).source from fun _ h => h.2)).continuousAt
        (hs.mem_nhds hx)
  have hEq (y : Model) (hy : y ∈ s) : project y = project (f y) := by
    change project y = project (chart j ((chart i).symm y))
    rw [project_chart hy.2, chart_symm]
  obtain ⟨m, n, hmn⟩ := project_eq.mp (hEq x hx)
  refine ⟨m, n, ?_⟩
  have hfNear : ∀ᶠ y in 𝓝 x, f y ∈ Metric.ball (f x) (1 / 3) :=
    hcont (Metric.ball_mem_nhds _ (by norm_num))
  have hxNear : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball x (1 / 3) :=
    Metric.ball_mem_nhds _ (by norm_num)
  filter_upwards [hs.mem_nhds hx, hfNear, hxNear] with y hy hyf hyx
  have hp : project (f y) = project (move m n y) :=
    (hEq y hy).symm.trans (project_eq.mpr ⟨m, n, rfl⟩)
  apply eq_of_near hp
  have ha := Metric.mem_ball.mp hyf
  have hb := Metric.mem_ball.mp hyx
  have hc := dist_triangle (move m n y) (move m n x) (f y)
  rw [move_dist, ← hmn, dist_comm (f x) (f y)] at hc
  linarith

def omegaValue (u v : Model) : ℝ :=
  u.1.re * v.1.im - u.1.im * v.1.re + (u.2.re * v.2.im - u.2.im * v.2.re)

theorem real_scale (c : ℝ) (u : Model) : c • u = ((c : ℂ) * u.1, (c : ℂ) * u.2) := rfl

theorem complex_scale (c : ℂ) (u : Model) : c • u = (c * u.1, c * u.2) := rfl

noncomputable def omegaForm : TwoForm :=
  LinearMap.mk₂ ℝ omegaValue
    (by
      intros
      simp only [omegaValue, Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im]
      ring)
    (by
      intros
      simp [omegaValue, real_scale, Complex.mul_re, Complex.mul_im]
      ring)
    (by
      intros
      simp only [omegaValue, Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im]
      ring)
    (by
      intros
      simp [omegaValue, real_scale, Complex.mul_re, Complex.mul_im]
      ring)

theorem omega_apply (u v : Model) : omegaForm u v = omegaValue u v := rfl

theorem omega_preserved (n : ℤ) (u v : Model) :
    omegaForm (linearPart n u) (linearPart n v) = omegaForm u v := by
  simp only [omega_apply, omegaValue, linearPart_apply]
  rcases sign_cases n with h | h <;> simp [h]

noncomputable def atlas : KahlerAtlas KleinBundle where
  charts := chart
  mem_chart := mem_chart
  holomorphic := by
    intro i j x hx
    obtain ⟨m, n, h⟩ := transition_local i j x hx
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.congr_of_eventuallyEq _ h
    simp only [move_eq]
    fun_prop
  form := fun _ _ => omegaForm
  smooth := by
    intro i
    simp only [omega_apply, omegaValue, ← Complex.reCLM_apply, ← Complex.imCLM_apply]
    fun_prop
  alternating := by
    intros
    simp only [omega_apply, omegaValue]
    ring
  hermitian := by
    intros
    simp only [omega_apply, omegaValue, complex_scale, Complex.I_mul_re, Complex.I_mul_im]
    ring
  positive := by
    intro i x hx u hu
    simp only [omega_apply, omegaValue, complex_scale, Complex.I_mul_re, Complex.I_mul_im]
    by_contra! h
    have zero_of_sq_le {r : ℝ} (hr : r ^ 2 ≤ 0) : r = 0 := by
      by_contra hn
      exact (not_lt_of_ge hr) (sq_pos_of_ne_zero hn)
    have h₁ : u.1.re = 0 := zero_of_sq_le (by
      nlinarith [sq_nonneg u.1.im, sq_nonneg u.2.re, sq_nonneg u.2.im])
    have h₂ : u.1.im = 0 := zero_of_sq_le (by
      nlinarith [sq_nonneg u.1.re, sq_nonneg u.2.re, sq_nonneg u.2.im])
    have h₃ : u.2.re = 0 := zero_of_sq_le (by
      nlinarith [sq_nonneg u.1.re, sq_nonneg u.1.im, sq_nonneg u.2.im])
    have h₄ : u.2.im = 0 := zero_of_sq_le (by
      nlinarith [sq_nonneg u.1.re, sq_nonneg u.1.im, sq_nonneg u.2.re])
    exact hu (Prod.ext (Complex.ext h₁ h₂) (Complex.ext h₃ h₄))
  closed := by
    intros
    simp [fderiv_const_apply]
  compatible := by
    intro i j x hx u v
    obtain ⟨m, n, h⟩ := transition_local i j x hx
    have hm : HasFDerivAt (move m n) (linearPart n) x := by
      simp only [move_eq]
      exact (linearPart n).hasFDerivAt.add_const _
    have hf := ((hm.restrictScalars ℝ).congr_of_eventuallyEq h).fderiv
    change omegaForm (fderiv ℝ _ x u) (fderiv ℝ _ x v) = omegaForm u v
    rw [hf]
    exact omega_preserved n u v

end OMA.P_mo_397661

theorem OMA.solution : type_of% @OMA.S_mo_397661.main := by
  open OMA.P_mo_397661 in
  exact Or.inr ⟨(t2Space_iff_of_isOpenQuotientMap project_open).mpr relation_closed,
    project_open.isQuotientMap.secondCountableTopology project_open.isOpenMap,
    project_open.surjective.connectedSpace project_open.continuous, ⟨atlas⟩⟩
