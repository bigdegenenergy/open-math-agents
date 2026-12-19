import OMAStatements.S_mo_413652
import Mathlib

/-! Credit: @bigdegenenergy -/

open OMA.S_mo_413652 Set Filter Topology ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_413652.main := by
  intro K hK hKd
  obtain ⟨g, hgs, hg, -⟩ := hK.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have hg' : ContDiff ℝ ∞ g := hg
  -- primitives
  have prim : ∀ h : ℝ → ℝ, Continuous h →
      ∃ F : ℝ → ℝ, ∀ x, HasDerivAt F (h x) x := fun h hh =>
    ⟨fun x => ∫ t in (0:ℝ)..x, h t, fun x => (hh.integral_hasStrictDerivAt 0 x).hasDerivAt⟩
  obtain ⟨f, hfd⟩ := prim g hg'.continuous
  have hderf : deriv f = g := funext fun x => (hfd x).deriv
  have hf : ContDiff ℝ ∞ f :=
    contDiff_infty_iff_deriv.2 ⟨fun x => (hfd x).differentiableAt, hderf ▸ hg'⟩
  obtain ⟨B, hBd⟩ := prim f hf.continuous
  obtain ⟨C, hCd⟩ := prim (fun t => 2 * t * f t)
    ((continuous_const.mul continuous_id).mul hf.continuous)
  have hB : ContDiff ℝ ∞ B :=
    contDiff_infty_iff_deriv.2 ⟨fun x => (hBd x).differentiableAt,
      (funext fun x => (hBd x).deriv : deriv B = f) ▸ hf⟩
  have hC : ContDiff ℝ ∞ C :=
    contDiff_infty_iff_deriv.2 ⟨fun x => (hCd x).differentiableAt,
      (funext fun x => (hCd x).deriv : deriv C = fun t => 2 * t * f t) ▸
        ((contDiff_const.mul contDiff_id).mul hf)⟩
  have hgK : ∀ s, g s = 0 ↔ s ∈ K := by
    intro s
    have := congrArg (s ∈ ·) hgs
    simp only [Function.mem_support, mem_compl_iff, eq_iff_iff] at this
    constructor
    · intro h; by_contra h'; exact (this.2 h') h
    · intro h; by_contra h'; exact (this.1 h') h
  -- surface derivative
  have hsurf : ∀ (a b : ℝ → ℝ) x u v, HasDerivAt a u x → HasDerivAt b v x →
      HasDerivAt (fun y => surface B C (a y) (b y)) (speed f (a x) (b x) u v) x := by
    intro a b x u v ha hb
    have hB' := (hBd (a x)).comp x ha
    have hC' := (hCd (a x)).comp x ha
    have := hb.prodMk (((ha.mul hb).sub hB').prodMk (((ha.pow 2).mul hb).sub hC'))
    convert this using 1
    · rfl
    · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [speed] <;> ring
  have hspeed : ∀ s t u v, f s < t → normal s (speed f s t u v) = 0 ∧
      (speed f s t u v = 0 ↔ u = 0 ∧ v = 0) := by
    intro s t u v hst
    refine ⟨by simp only [normal, speed]; ring, ?_⟩
    constructor
    · intro h
      simp only [speed, Prod.mk_eq_zero] at h
      obtain ⟨h1, h2, -⟩ := h
      subst h1
      have : u * (t - f s) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact ⟨h, rfl⟩
      · exact absurd h (by linarith)
    · rintro ⟨rfl, rfl⟩
      simp [speed]
  refine ⟨f, B, C, hf, hB, hC, fun s => ⟨(hBd s).deriv, (hCd s).deriv, ?_⟩, hsurf, hspeed,
    ?_, ?_⟩
  · rw [hderf]; exact hgK s
  · -- no other straight lines
    intro a b P V x hlt hev
    have hsp : ∀ᶠ y in 𝓝 x, speed f (a y) (b y) (deriv a y) (deriv b y) = V := by
      filter_upwards [hev.eventually_nhds] with y hy
      have h1 := hsurf a b y (deriv a y) (deriv b y) hy.self_of_nhds.1.hasDerivAt
        hy.self_of_nhds.2.1.hasDerivAt
      have h2 : HasDerivAt (fun y => P + y • V) V y := by
        simpa using ((hasDerivAt_id y).smul_const V).const_add P
      have h3 : HasDerivAt (fun y => surface B C (a y) (b y)) V y :=
        h2.congr_of_eventuallyEq (hy.mono fun z hz => hz.2.2)
      exact h1.unique h3
    have hx := hsp.self_of_nhds
    by_cases hV : V = 0
    · rw [hV] at hx
      exact ((hspeed _ _ _ _ hlt).2.1 hx).1
    have hcont : ContinuousAt a x := hev.self_of_nhds.1.continuousAt
    have hQ : ∀ᶠ y in 𝓝 x, V.2.2 - 2 * a y * V.2.1 + a y ^ 2 * V.1 = 0 := by
      filter_upwards [hsp] with y hy
      rw [← hy]; simp only [speed]; ring
    have hQx := hQ.self_of_nhds
    have hloc : ∀ᶠ y in 𝓝 x, a y = a x := by
      set c := 2 * V.1 * a x - 2 * V.2.1 with hc
      have hfac : ∀ᶠ y in 𝓝 x, (a y - a x) * (V.1 * (a y - a x) + c) = 0 := by
        filter_upwards [hQ] with y hy
        linear_combination hy - hQx
      by_cases hc0 : c = 0
      · by_cases hV1 : V.1 = 0
        · exfalso; apply hV
          have h2 : V.2.1 = 0 := by rw [hc, hV1] at hc0; linarith
          have h3 : V.2.2 = 0 := by rw [h2, hV1] at hQx; linarith
          exact Prod.ext hV1 (Prod.ext h2 h3)
        · filter_upwards [hfac] with y hy
          rw [hc0, add_zero] at hy
          have : V.1 * (a y - a x) ^ 2 = 0 := by linear_combination hy
          rcases mul_eq_zero.1 this with h | h
          · exact absurd h hV1
          · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
            linarith
      · have ht : Tendsto (fun y => V.1 * (a y - a x) + c) (𝓝 x) (𝓝 (V.1 * (a x - a x) + c)) :=
          ((continuousAt_const.mul (hcont.sub continuousAt_const)).add continuousAt_const)
        rw [sub_self, mul_zero, zero_add] at ht
        filter_upwards [hfac, ht.eventually_ne hc0] with y hy hy2
        rcases mul_eq_zero.1 hy with h | h
        · linarith
        · exact absurd h hy2
    exact ((hasDerivAt_const x (a x)).congr_of_eventuallyEq hloc).deriv
  · intro s
    have h5c : ∀ r d, envelope B C s r d → r =ᶠ[𝓝 s] f := by
      intro r d hr
      filter_upwards [hr] with x hx
      have h1 := hsurf id r x 1 (d x) (hasDerivAt_id x) hx.1
      have h2 := h1.unique hx.2
      have h3 := congrArg (fun p : Point => p.2.1) h2
      simp [speed, dir] at h3
      linarith
    refine ⟨?_, ?_, h5c, ?_⟩
    · rintro ⟨c, hc⟩
      simp only [dir, mul_one] at hc
      obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 hc
      have h1 := hε' (y := s) (by simp [hε])
      have h2 := hε' (y := s + ε / 2) (by
        rw [Real.dist_eq, show s + ε / 2 - s = ε / 2 by ring, abs_of_pos (by linarith)]
        linarith)
      linarith
    · rintro ⟨P, hP⟩
      have hBl : ∀ᶠ y in 𝓝 s, B y = y * P.1 - P.2.1 := by
        filter_upwards [hP] with y hy
        have := congrArg (fun p : Point => p.2.1) hy
        simp only [surface] at this
        linarith
      have hfl : ∀ᶠ y in 𝓝 s, f y = P.1 := by
        filter_upwards [hBl.eventually_nhds] with y hy
        have h1 : HasDerivAt (fun y => y * P.1 - P.2.1) (1 * P.1) y :=
          ((hasDerivAt_id y).mul_const P.1).sub_const P.2.1
        have := (hBd y).unique (h1.congr_of_eventuallyEq hy)
        linarith
      have hKl : ∀ᶠ y in 𝓝 s, y ∈ K := by
        filter_upwards [hfl.eventually_nhds] with y hy
        have := ((hasDerivAt_const y P.1).congr_of_eventuallyEq hy).deriv
        rw [hderf] at this
        exact (hgK y).1 this
      have hint : s ∈ interior K := mem_interior_iff_mem_nhds.2 hKl
      rw [interior_eq_empty_iff_dense_compl.2 hKd] at hint
      exact hint
    · constructor
      · rintro ⟨r, d, hr, hd⟩ hsK
        have hrf := h5c r d hr
        have hder : HasDerivAt f (d s) s := hr.self_of_nhds.1.congr_of_eventuallyEq hrf.symm
        have := hder.deriv
        rw [hderf, (hgK s).2 hsK] at this
        exact hd this.symm
      · intro hs
        refine ⟨f, g, Eventually.of_forall fun x => ⟨hfd x, ?_⟩, ?_⟩
        · have := hsurf id f x 1 (g x) (hasDerivAt_id x) (hfd x)
          convert this using 1
          · rfl
          · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [speed, dir] <;> ring
        · intro h0
          exact hs ((hgK s).1 h0)
