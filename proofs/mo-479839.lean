import OMAStatements.S_mo_479839

open OMA.S_mo_479839
open scoped Topology

namespace OMA.P_mo_479839

lemma isConnected_of_isConnected_image_val {α : Type*} [TopologicalSpace α] {p : α → Prop}
    {s : Set (Subtype p)} (h : IsConnected ((Subtype.val : Subtype p → α) '' s)) : IsConnected s :=
  ⟨h.nonempty.of_image,
    (Topology.IsInducing.subtypeVal.isPreconnected_image).mp h.isPreconnected⟩

lemma mem_frontier_square_of_snd (p : square) (hp2 : p.val.2 = 0 ∨ p.val.2 = 1) :
    p.val ∈ frontier square := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure p.2, ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hpos : 0 < ε / 2 := by linarith
  rcases hp2 with hp2_0 | hp2_1
  · refine ⟨(p.val.1, -ε / 2), fun h => by linarith [h.2.1], ?_⟩
    rw [dist_eq_norm, Prod.norm_def]
    have h1 : ‖(p.val - (p.val.1, -ε / 2)).1‖ = 0 := by simp
    have h2 : ‖(p.val - (p.val.1, -ε / 2)).2‖ = ε / 2 := by
      have h3 : (p.val - (p.val.1, -ε / 2)).2 = ε / 2 := by
        show p.val.2 - (-ε / 2) = ε / 2
        rw [hp2_0]; ring
      rw [h3, Real.norm_eq_abs, abs_of_pos hpos]
    rw [h1, h2]
    exact max_lt hε (by linarith)
  · refine ⟨(p.val.1, 1 + ε / 2), fun h => by linarith [h.2.2], ?_⟩
    rw [dist_eq_norm, Prod.norm_def]
    have h1 : ‖(p.val - (p.val.1, 1 + ε / 2)).1‖ = 0 := by simp
    have h2 : ‖(p.val - (p.val.1, 1 + ε / 2)).2‖ = ε / 2 := by
      have h3 : (p.val - (p.val.1, 1 + ε / 2)).2 = -(ε / 2) := by
        show p.val.2 - (1 + ε / 2) = -(ε / 2)
        rw [hp2_1]; ring
      rw [h3, Real.norm_eq_abs, abs_neg, abs_of_pos hpos]
    rw [h1, h2]
    exact max_lt hε (by linarith)

lemma mul_star_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

lemma isConnected_sphere_complex : IsConnected (Metric.sphere (0 : ℂ) 1) := by
  have hEq : Metric.sphere (0 : ℂ) 1 = Set.range (fun t : ℝ => Complex.exp (t * Complex.I)) := by
    ext z
    simp only [Metric.mem_sphere, dist_zero_right, Set.mem_range]
    constructor
    · intro hz
      refine ⟨Complex.arg z, ?_⟩
      have h := Complex.norm_mul_exp_arg_mul_I z
      rw [hz, Complex.ofReal_one, one_mul] at h
      exact h
    · rintro ⟨t, rfl⟩
      exact Complex.norm_exp_ofReal_mul_I t
  rw [hEq]
  have hcont : Continuous (fun t : ℝ => Complex.exp (t * Complex.I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  exact isConnected_range hcont

lemma isConnected_cylinder : IsConnected cylinder :=
  (isConnected_Icc (a := (0 : ℝ)) (b := 1) zero_le_one).prod isConnected_sphere_complex

lemma sphere_diff_singleton_isConnected (z₀ : ℂ) (hz₀ : z₀ ∈ Metric.sphere (0 : ℂ) 1) :
    IsConnected (Metric.sphere (0 : ℂ) 1 \ {z₀}) := by
  have hz₀_norm : ‖z₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz₀
  have hz₀_ne : z₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at hz₀_norm; norm_num at hz₀_norm
  let ψ : ℝ → ℂ := fun t => z₀ * Complex.exp (t * Complex.I)
  have hψ_cont : Continuous ψ :=
    continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hEq : Metric.sphere (0 : ℂ) 1 \ {z₀} = ψ '' Set.Ioo 0 (2 * Real.pi) := by
    ext z
    simp only [Set.mem_sdiff, Metric.mem_sphere, dist_zero_right, Set.mem_singleton_iff,
      Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨hz_norm, hz_ne⟩
      let w : ℂ := -z / z₀
      have hw_norm : ‖w‖ = 1 := by
        simp [w, norm_div, hz_norm, hz₀_norm]
      have hw_ne_neg1 : w ≠ -1 := by
        intro h
        apply hz_ne
        have h1 : -z = -z₀ := by
          have := (div_eq_iff hz₀_ne).mp h
          simpa using this
        exact neg_inj.mp h1
      have hw_arg_lt : Complex.arg w < Real.pi := by
        rcases lt_or_eq_of_le (Complex.arg_le_pi w) with hlt | heq
        · exact hlt
        · exfalso
          have h := Complex.norm_mul_exp_arg_mul_I w
          rw [hw_norm, Complex.ofReal_one, one_mul, heq, Complex.exp_pi_mul_I] at h
          exact hw_ne_neg1 h.symm
      have hw_arg_gt : -Real.pi < Complex.arg w := Complex.neg_pi_lt_arg w
      refine ⟨Complex.arg w + Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
      change z₀ * Complex.exp (((Complex.arg w + Real.pi : ℝ) : ℂ) * Complex.I) = z
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      have h := Complex.norm_mul_exp_arg_mul_I w
      rw [hw_norm, Complex.ofReal_one, one_mul] at h
      rw [h]
      simp [w]
      field_simp [hz₀_ne]
    · rintro ⟨t, ⟨ht0, ht2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · change ‖z₀ * Complex.exp (t * Complex.I)‖ = 1
        rw [norm_mul, hz₀_norm, one_mul, Complex.norm_exp_ofReal_mul_I]
      · intro h
        have h1 : Complex.exp (t * Complex.I) = 1 := by
          have := mul_left_cancel₀ hz₀_ne (by simpa [ψ] using h : z₀ * Complex.exp (t * Complex.I) = z₀ * 1)
          exact this
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨n, hn⟩
        have h2 : (t : ℂ) = n * (2 * Real.pi) := by
          have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
          apply mul_right_cancel₀ hI
          simpa [mul_assoc, mul_comm, mul_left_comm] using hn
        have h3 : t = (n : ℝ) * (2 * Real.pi) := by exact_mod_cast h2
        have hn0 : (0 : ℝ) < n := by nlinarith [Real.pi_pos]
        have hn1 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
        have hn0' : (0 : ℤ) < n := by exact_mod_cast hn0
        have hn1' : n < (1 : ℤ) := by exact_mod_cast hn1
        omega
  rw [hEq]
  exact (isConnected_Ioo (by positivity : (0 : ℝ) < 2 * Real.pi)).image ψ hψ_cont.continuousOn

lemma circle_diff_arc (γ : ℝ → ℂ) (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hinj : Set.InjOn γ (Set.Icc 0 1)) (hmaps : Set.MapsTo γ (Set.Icc 0 1) (Metric.sphere 0 1)) :
    IsConnected (Metric.sphere (0 : ℂ) 1 \ γ '' Set.Icc 0 1) ∧
      γ 0 ∈ closure (Metric.sphere (0 : ℂ) 1 \ γ '' Set.Icc 0 1) ∧
      γ 1 ∈ closure (Metric.sphere (0 : ℂ) 1 \ γ '' Set.Icc 0 1) := by
  have hNonempty : (Metric.sphere (0 : ℂ) 1 \ γ '' Set.Icc 0 1).Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hEmpty
    have hSurj : Set.SurjOn γ (Set.Icc 0 1) (Metric.sphere 0 1) := hEmpty
    let g : Set.Icc (0 : ℝ) 1 → Metric.sphere (0 : ℂ) 1 :=
      fun x => ⟨γ x.1, hmaps x.2⟩
    have hg_cont : Continuous g :=
      Continuous.subtype_mk (hcont.comp_continuous continuous_subtype_val (fun x => x.2)) _
    have hg_bij : Function.Bijective g := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        apply Subtype.ext
        exact hinj a.2 b.2 (congrArg Subtype.val hab)
      · intro y
        rcases hSurj y.2 with ⟨x, hx, hxy⟩
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    let e : Set.Icc (0 : ℝ) 1 ≃ₜ Metric.sphere (0 : ℂ) 1 :=
      hg_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij)
    let half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    have hConnSphere : IsConnected ({y : Metric.sphere (0 : ℂ) 1 | y ≠ e half}) := by
      have h1 := sphere_diff_singleton_isConnected (e half).1 (e half).2
      have hImg : (Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ) ''
          {y : Metric.sphere (0 : ℂ) 1 | y ≠ e half} =
          Metric.sphere (0 : ℂ) 1 \ {(e half).1} := by
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y.2, fun h => hy (Subtype.ext h)⟩
        · rintro ⟨hz, hne⟩
          exact ⟨⟨z, hz⟩, fun h => hne (congrArg Subtype.val h), rfl⟩
      have h3 : IsConnected ((Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ) ''
          {y : Metric.sphere (0 : ℂ) 1 | y ≠ e half}) := by
        rw [hImg]
        exact h1
      exact isConnected_of_isConnected_image_val h3
    have hConnIcc : IsConnected ({x : Set.Icc (0 : ℝ) 1 | x ≠ half}) := by
      have hImg : e.symm '' {y : Metric.sphere (0 : ℂ) 1 | y ≠ e half} =
          {x : Set.Icc (0 : ℝ) 1 | x ≠ half} := by
        ext x
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨y, hy, rfl⟩
          intro h
          apply hy
          rw [← h, e.apply_symm_apply]
        · intro hx
          refine ⟨e x, fun h => hx (e.injective h), e.symm_apply_apply x⟩
      rw [← hImg]
      exact hConnSphere.image e.symm e.symm.continuous.continuousOn
    have hPre := hConnIcc.isPreconnected
    let U : Set (Set.Icc (0 : ℝ) 1) := {x | x.1 < 1 / 2}
    let V : Set (Set.Icc (0 : ℝ) 1) := {x | 1 / 2 < x.1}
    have hU : IsOpen U := isOpen_lt continuous_subtype_val continuous_const
    have hV : IsOpen V := isOpen_lt continuous_const continuous_subtype_val
    have hCov : {x : Set.Icc (0 : ℝ) 1 | x ≠ half} ⊆ U ∪ V := by
      intro x hx
      have hne : x.1 ≠ 1 / 2 := fun h => hx (Subtype.ext h)
      exact lt_or_gt_of_ne hne
    have hNU : ({x : Set.Icc (0 : ℝ) 1 | x ≠ half} ∩ U).Nonempty :=
      ⟨⟨0, by norm_num⟩, fun h => by
        have h' : (0 : ℝ) = 1 / 2 := congrArg Subtype.val h
        norm_num at h', show (0 : ℝ) < 1 / 2 by norm_num⟩
    have hNV : ({x : Set.Icc (0 : ℝ) 1 | x ≠ half} ∩ V).Nonempty :=
      ⟨⟨1, by norm_num⟩, fun h => by
        have h' : (1 : ℝ) = 1 / 2 := congrArg Subtype.val h
        norm_num at h', show (1 : ℝ) / 2 < 1 by norm_num⟩
    rcases hPre U V hU hV hCov hNU hNV with ⟨x, _, hxU, hxV⟩
    exact lt_asymm (show x.1 < 1 / 2 from hxU) (show (1 : ℝ) / 2 < x.1 from hxV)
  rcases hNonempty with ⟨w₀, hw₀_mem, hw₀_not⟩
  have hw₀_norm : ‖w₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw₀_mem
  have hw₀_ne : w₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at hw₀_norm; norm_num at hw₀_norm
  let ψ : ℝ → ℂ := fun t => w₀ * Complex.exp (t * Complex.I)
  let φ : ℂ → ℝ := fun z => Complex.arg (-z / w₀) + Real.pi
  have hψ_cont : Continuous ψ :=
    continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hφ_props : ∀ z ∈ Metric.sphere (0 : ℂ) 1, z ≠ w₀ →
      (-z / w₀) ∈ Complex.slitPlane ∧ φ z ∈ Set.Ioo 0 (2 * Real.pi) ∧ ψ (φ z) = z := by
    intro z hz hzne
    have hz_norm : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    let w : ℂ := -z / w₀
    have hw_norm : ‖w‖ = 1 := by simp [w, norm_div, hz_norm, hw₀_norm]
    have hw_ne_neg1 : w ≠ -1 := by
      intro h
      apply hzne
      have h1 : -z = -w₀ := by
        have := (div_eq_iff hw₀_ne).mp h
        simpa using this
      exact neg_inj.mp h1
    have hw_slit : w ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_contra h
      push Not at h
      rcases h with ⟨hre, him⟩
      have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq w
        rw [hw_norm, one_pow, Complex.normSq_apply] at this
        nlinarith
      rw [him] at hsq
      have hre1 : w.re = -1 := by nlinarith
      apply hw_ne_neg1
      apply Complex.ext
      · simp [hre1]
      · simp [him]
    have harg_lt : Complex.arg w < Real.pi := by
      rcases lt_or_eq_of_le (Complex.arg_le_pi w) with hlt | heq
      · exact hlt
      · exfalso
        have h := Complex.norm_mul_exp_arg_mul_I w
        rw [hw_norm, Complex.ofReal_one, one_mul, heq, Complex.exp_pi_mul_I] at h
        exact hw_ne_neg1 h.symm
    have harg_gt : -Real.pi < Complex.arg w := Complex.neg_pi_lt_arg w
    refine ⟨hw_slit, ⟨by simp [φ, w]; linarith, by simp [φ, w]; linarith⟩, ?_⟩
    change w₀ * Complex.exp (((Complex.arg w + Real.pi : ℝ) : ℂ) * Complex.I) = z
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw_norm, Complex.ofReal_one, one_mul] at h
    rw [h]
    simp [w]
    field_simp [hw₀_ne]
  let γtilde : ℝ → ℝ := φ ∘ γ
  have hγtilde_cont : ContinuousOn γtilde (Set.Icc 0 1) := by
    intro y hy
    have hγy_ne : γ y ≠ w₀ := fun h => hw₀_not ⟨y, hy, h⟩
    have hslit := (hφ_props (γ y) (hmaps hy) hγy_ne).1
    have hφ_at : ContinuousAt φ (γ y) := by
      have h1 : ContinuousAt (fun z : ℂ => -z / w₀) (γ y) :=
        continuous_neg.continuousAt.div_const w₀
      have h2 : ContinuousAt Complex.arg (-γ y / w₀) := Complex.continuousAt_arg hslit
      exact (ContinuousAt.comp (f := fun z : ℂ => -z / w₀) (x := γ y) h2 h1).add
        continuousAt_const
    exact hφ_at.comp_continuousWithinAt (hcont y hy)
  have hγtilde_inj : Set.InjOn γtilde (Set.Icc 0 1) := by
    intro x hx y hy hxy
    have hx_ne : γ x ≠ w₀ := fun h => hw₀_not ⟨x, hx, h⟩
    have hy_ne : γ y ≠ w₀ := fun h => hw₀_not ⟨y, hy, h⟩
    have h1 := (hφ_props (γ x) (hmaps hx) hx_ne).2.2
    have h2 := (hφ_props (γ y) (hmaps hy) hy_ne).2.2
    apply hinj hx hy
    rw [← h1, ← h2]
    exact congrArg ψ hxy
  have hMono := hγtilde_cont.strictMonoOn_of_injOn_Icc' zero_le_one hγtilde_inj
  let a : ℝ := min (γtilde 0) (γtilde 1)
  let b : ℝ := max (γtilde 0) (γtilde 1)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ha_pos : 0 < a := by
    have h0 := (hφ_props (γ 0) (hmaps h0_mem) (fun h => hw₀_not ⟨0, h0_mem, h⟩)).2.1.1
    have h1 := (hφ_props (γ 1) (hmaps h1_mem) (fun h => hw₀_not ⟨1, h1_mem, h⟩)).2.1.1
    exact lt_min h0 h1
  have hb_lt : b < 2 * Real.pi := by
    have h0 := (hφ_props (γ 0) (hmaps h0_mem) (fun h => hw₀_not ⟨0, h0_mem, h⟩)).2.1.2
    have h1 := (hφ_props (γ 1) (hmaps h1_mem) (fun h => hw₀_not ⟨1, h1_mem, h⟩)).2.1.2
    exact max_lt h0 h1
  have hab_lt : a < b := by
    rcases hMono with hM | hA
    · have hlt : γtilde 0 < γtilde 1 := hM h0_mem h1_mem zero_lt_one
      simp [a, b, min_eq_left hlt.le, max_eq_right hlt.le, hlt]
    · have hlt : γtilde 1 < γtilde 0 := hA h0_mem h1_mem zero_lt_one
      simp [a, b, min_eq_right hlt.le, max_eq_left hlt.le, hlt]
  have hImg_tilde : γtilde '' Set.Icc 0 1 = Set.Icc a b := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      rcases hMono with hM | hA
      · have hle0 : γtilde 0 ≤ γtilde y := hM.monotoneOn h0_mem hy hy.1
        have hle1 : γtilde y ≤ γtilde 1 := hM.monotoneOn hy h1_mem hy.2
        exact ⟨le_trans (min_le_left _ _) hle0, le_trans hle1 (le_max_right _ _)⟩
      · have hle0 : γtilde y ≤ γtilde 0 := hA.antitoneOn h0_mem hy hy.1
        have hle1 : γtilde 1 ≤ γtilde y := hA.antitoneOn hy h1_mem hy.2
        exact ⟨le_trans (min_le_right _ _) hle1, le_trans hle0 (le_max_left _ _)⟩
    · rcases hMono with hM | hA
      · have hlt : γtilde 0 < γtilde 1 := hM h0_mem h1_mem zero_lt_one
        have ha : a = γtilde 0 := min_eq_left hlt.le
        have hb : b = γtilde 1 := max_eq_right hlt.le
        rw [ha, hb]
        exact intermediate_value_Icc zero_le_one hγtilde_cont
      · have hlt : γtilde 1 < γtilde 0 := hA h0_mem h1_mem zero_lt_one
        have ha : a = γtilde 1 := min_eq_right hlt.le
        have hb : b = γtilde 0 := max_eq_left hlt.le
        rw [ha, hb]
        exact intermediate_value_Icc' zero_le_one hγtilde_cont
  have hImg_γ : γ '' Set.Icc 0 1 = ψ '' Set.Icc a b := by
    rw [← hImg_tilde, Set.image_image]
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, (hφ_props (γ y) (hmaps hy) (fun h => hw₀_not ⟨y, hy, h⟩)).2.2⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, ((hφ_props (γ y) (hmaps hy) (fun h => hw₀_not ⟨y, hy, h⟩)).2.2).symm⟩
  have hDiffEq : Metric.sphere (0 : ℂ) 1 \ γ '' Set.Icc 0 1 = ψ '' Set.Ioo (b - 2 * Real.pi) a := by
    rw [hImg_γ]
    ext z
    simp only [Set.mem_sdiff, Set.mem_image, Set.mem_Icc, Set.mem_Ioo]
    constructor
    · rintro ⟨hz, hnot⟩
      by_cases hzw : z = w₀
      · refine ⟨0, ⟨by linarith, ha_pos⟩, ?_⟩
        simp [ψ, hzw]
      · have hφz := hφ_props z hz hzw
        have hnot_ab : ¬ (a ≤ φ z ∧ φ z ≤ b) := by
          intro h
          exact hnot ⟨φ z, h, hφz.2.2⟩
        rcases lt_or_ge (φ z) a with hlt | hge
        · exact ⟨φ z, ⟨by linarith [hφz.2.1.1], hlt⟩, hφz.2.2⟩
        · have hgt : b < φ z := by
            by_contra hle
            exact hnot_ab ⟨hge, le_of_not_gt hle⟩
          refine ⟨φ z - 2 * Real.pi, ⟨by linarith, by linarith [hφz.2.1.2]⟩, ?_⟩
          change w₀ * Complex.exp (((φ z - 2 * Real.pi : ℝ) : ℂ) * Complex.I) = z
          rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
          have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
            simpa [mul_assoc, mul_comm, mul_left_comm] using Complex.exp_two_pi_mul_I
          rw [h2pi, div_one]
          exact hφz.2.2
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simp only [Metric.mem_sphere, dist_zero_right, ψ, norm_mul, hw₀_norm, one_mul,
          Complex.norm_exp_ofReal_mul_I]
      · rintro ⟨s, ⟨hsa, hsb⟩, hEq⟩
        have h1 : Complex.exp (((t - s : ℝ) : ℂ) * Complex.I) = 1 := by
          have h2 : Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) :=
            mul_left_cancel₀ hw₀_ne hEq
          rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, h2,
            div_self (Complex.exp_ne_zero _)]
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨n, hn⟩
        have h2 : (t - s : ℂ) = n * (2 * Real.pi) := by
          apply mul_right_cancel₀ Complex.I_ne_zero
          simpa [mul_assoc, mul_comm, mul_left_comm] using hn
        have h3 : t - s = (n : ℝ) * (2 * Real.pi) := by exact_mod_cast h2
        have hlt0 : t - s < 0 := by linarith
        have hgt : -2 * Real.pi < t - s := by linarith
        have hn_lt : (n : ℝ) < 0 := by nlinarith [Real.pi_pos]
        have hn_gt : (-1 : ℝ) < n := by nlinarith [Real.pi_pos]
        have hn_lt' : n < (0 : ℤ) := by exact_mod_cast hn_lt
        have hn_gt' : (-1 : ℤ) < n := by exact_mod_cast hn_gt
        omega
  have hba_lt : b - 2 * Real.pi < a := by linarith
  have hConn : IsConnected (Metric.sphere (0 : ℂ) 1 \ γ '' Set.Icc 0 1) := by
    rw [hDiffEq]
    exact (isConnected_Ioo hba_lt).image ψ hψ_cont.continuousOn
  have hcl_Ioo : closure (Set.Ioo (b - 2 * Real.pi) a) = Set.Icc (b - 2 * Real.pi) a :=
    closure_Ioo hba_lt.ne
  have hψa_cl : ψ a ∈ closure (ψ '' Set.Ioo (b - 2 * Real.pi) a) := by
    have ha_cl : a ∈ closure (Set.Ioo (b - 2 * Real.pi) a) := by
      rw [hcl_Ioo]; exact ⟨hba_lt.le, le_rfl⟩
    exact image_closure_subset_closure_image hψ_cont ⟨a, ha_cl, rfl⟩
  have hψb_cl : ψ b ∈ closure (ψ '' Set.Ioo (b - 2 * Real.pi) a) := by
    have hb_cl : b - 2 * Real.pi ∈ closure (Set.Ioo (b - 2 * Real.pi) a) := by
      rw [hcl_Ioo]; exact ⟨le_rfl, hba_lt.le⟩
    have hψ_eq : ψ (b - 2 * Real.pi) = ψ b := by
      change w₀ * Complex.exp (((b - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        w₀ * Complex.exp ((b : ℂ) * Complex.I)
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using Complex.exp_two_pi_mul_I
      rw [h2pi, div_one]
    rw [← hψ_eq]
    exact image_closure_subset_closure_image hψ_cont ⟨b - 2 * Real.pi, hb_cl, rfl⟩
  have hγ0_eq : γ 0 = ψ (γtilde 0) :=
    ((hφ_props (γ 0) (hmaps h0_mem) (fun h => hw₀_not ⟨0, h0_mem, h⟩)).2.2).symm
  have hγ1_eq : γ 1 = ψ (γtilde 1) :=
    ((hφ_props (γ 1) (hmaps h1_mem) (fun h => hw₀_not ⟨1, h1_mem, h⟩)).2.2).symm
  rw [hDiffEq]
  refine ⟨by rw [← hDiffEq]; exact hConn, ?_, ?_⟩
  · rw [hγ0_eq]
    rcases le_total (γtilde 0) (γtilde 1) with hle | hle
    · have : γtilde 0 = a := (min_eq_left hle).symm
      rw [this]; exact hψa_cl
    · have : γtilde 0 = b := (max_eq_left hle).symm
      rw [this]; exact hψb_cl
  · rw [hγ1_eq]
    rcases le_total (γtilde 0) (γtilde 1) with hle | hle
    · have : γtilde 1 = b := (max_eq_right hle).symm
      rw [this]; exact hψb_cl
    · have : γtilde 1 = a := (min_eq_right hle).symm
      rw [this]; exact hψa_cl

lemma ray_fst (p : ℝ × ℝ) (t a b : ℝ) : (p + t • (a, b)).1 = p.1 + t * a := by simp

lemma ray_snd (p : ℝ × ℝ) (t a b : ℝ) : (p + t • (a, b)).2 = p.2 + t * b := by simp

lemma ray_mem_square {p : ℝ × ℝ} {t a b : ℝ} (h1 : 0 ≤ p.1 + t * a) (h2 : p.1 + t * a ≤ 1)
    (h3 : 0 ≤ p.2 + t * b) (h4 : p.2 + t * b ≤ 1) : p + t • (a, b) ∈ square :=
  ⟨⟨by rw [ray_fst]; exact h1, by rw [ray_fst]; exact h2⟩,
    ⟨by rw [ray_snd]; exact h3, by rw [ray_snd]; exact h4⟩⟩

lemma exists_ray_mem {U : Set (ℝ × ℝ)} (hU : IsOpen U) {p : ℝ × ℝ} (hpU : p ∈ U) (d : ℝ × ℝ) :
    ∃ ε > 0, ε ≤ 1 / 2 ∧ ∀ t ∈ Set.Icc (0 : ℝ) ε, p + t • d ∈ U := by
  have hcont : Continuous (fun t : ℝ => p + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (fun t : ℝ => p + t • d) 0 ∈ U := by simpa using hpU
  have hmem : (fun t : ℝ => p + t • d) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds h0)
  rcases Metric.mem_nhds_iff.mp hmem with ⟨δ, hδ, hδp⟩
  refine ⟨min (δ / 2) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _,
    fun t ht => hδp ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  linarith [ht.2, min_le_left (δ / 2) (1 / 2)]

lemma hasDerivAt_ray {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ p) (d : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => φ (p + t • d)) (fderiv ℝ φ p d) 0 := by
  have hpath : HasDerivAt (fun t : ℝ => p + t • d) d 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p
    simpa using h
  have hfd : HasFDerivAt φ (fderiv ℝ φ p) (p + (0 : ℝ) • d) := by
    simpa using hφ.hasFDerivAt
  exact hfd.comp_hasDerivAt (0 : ℝ) hpath

lemma fderiv_ray_eq_zero {φ : ℝ × ℝ → ℝ} {p d : ℝ × ℝ} {c ε : ℝ} (hφ : DifferentiableAt ℝ φ p)
    (hε : 0 < ε) (hc : ∀ t ∈ Set.Icc (0 : ℝ) ε, φ (p + t • d) = c) :
    fderiv ℝ φ p d = 0 := by
  have hcomp : HasDerivWithinAt (fun t : ℝ => φ (p + t • d)) (fderiv ℝ φ p d)
      (Set.Ici (0 : ℝ)) 0 := (hasDerivAt_ray hφ d).hasDerivWithinAt
  have hconst : HasDerivWithinAt (fun t : ℝ => φ (p + t • d)) 0 (Set.Ici (0 : ℝ)) 0 := by
    have h0 : HasDerivWithinAt (fun _ : ℝ => c) 0 (Set.Ici (0 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) c).hasDerivWithinAt
    refine h0.congr_of_eventuallyEq ?_ (hc 0 ⟨le_rfl, hε.le⟩)
    filter_upwards [Icc_mem_nhdsGE hε] with t ht
    exact hc t ht
  exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici (0 : ℝ)) hcomp hconst

lemma fderiv_ray_nonneg {φ : ℝ × ℝ → ℝ} {p d : ℝ × ℝ} {ε : ℝ} (hφ : DifferentiableAt ℝ φ p)
    (hε : 0 < ε) (hc : ∀ t ∈ Set.Icc (0 : ℝ) ε, φ p ≤ φ (p + t • d)) :
    0 ≤ fderiv ℝ φ p d := by
  have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_ray hφ d)).mono_left
    (nhdsWithin_mono (0 : ℝ)
      (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => LT.lt.ne' (show (0 : ℝ) < t from ht)))
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  have h1 := hc t ⟨ht.1.le, ht.2.le⟩
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr h1)

lemma fderiv_ray_nonpos {φ : ℝ × ℝ → ℝ} {p d : ℝ × ℝ} {ε : ℝ} (hφ : DifferentiableAt ℝ φ p)
    (hε : 0 < ε) (hc : ∀ t ∈ Set.Icc (0 : ℝ) ε, φ (p + t • d) ≤ φ p) :
    fderiv ℝ φ p d ≤ 0 := by
  have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_ray hφ d)).mono_left
    (nhdsWithin_mono (0 : ℝ)
      (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => LT.lt.ne' (show (0 : ℝ) < t from ht)))
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  have h1 := hc t ⟨ht.1.le, ht.2.le⟩
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  have h2 : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.1.le
  have h3 : 0 ≤ φ p - φ (p + t • d) := sub_nonneg.mpr h1
  nlinarith [mul_nonneg h2 h3]

lemma fderiv_eq_zero_of_const_on_square {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {c : ℝ} (hp : p ∈ square)
    (hφ : DifferentiableAt ℝ φ p) {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hpU : p ∈ U)
    (hc : ∀ q ∈ square, q ∈ U → φ q = c) : fderiv ℝ φ p = 0 := by
  have hconv : Convex ℝ square := (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  have hsub : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ⊆ square :=
    Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hint : (interior square).Nonempty :=
    ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), interior_maximal hsub (isOpen_Ioo.prod isOpen_Ioo)
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  have hud : UniqueDiffWithinAt ℝ square p := uniqueDiffOn_convex hconv hint p hp
  have h1 : HasFDerivWithinAt φ (fderiv ℝ φ p) square p := hφ.hasFDerivAt.hasFDerivWithinAt
  have h2 : HasFDerivWithinAt φ (0 : (ℝ × ℝ) →L[ℝ] ℝ) square p := by
    refine (hasFDerivWithinAt_const c p square).congr_of_eventuallyEq ?_ (hc p hp hpU)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hpU), self_mem_nhdsWithin]
      with q hqU hqQ
    exact hc q hqQ hqU
  exact hud.eq h1 h2

lemma re_mul_star_fderiv_eq_zero {f : square → cylinder}
    {p : square} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hpU : p.val ∈ U)
    {g : ℝ × ℝ → ℝ × ℂ} (hg_diff : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) g U)
    (hg_eq : ∀ q : square, q.val ∈ U → g q.val = (f q).val)
    (v : ℝ × ℝ) :
    ((fderiv ℝ (fun q => (g q).2) p.val v) * star (f p).val.2).re = 0 := by
  have hg₂ : DifferentiableAt ℝ (fun q => (g q).2) p.val :=
    ((hg_diff.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).snd
  have hN := hg₂.hasFDerivAt.norm_sq
  have hzero : fderiv ℝ (fun q => ‖(g q).2‖ ^ 2) p.val = 0 := by
    refine fderiv_eq_zero_of_const_on_square (c := 1) p.2 hN.differentiableAt hU hpU ?_
    intro q hqQ hqU
    have heq : g q = (f ⟨q, hqQ⟩).val := hg_eq ⟨q, hqQ⟩ hqU
    have hnorm : ‖(f ⟨q, hqQ⟩).val.2‖ = 1 := by
      simpa [cylinder, Metric.mem_sphere, dist_zero_right] using (f ⟨q, hqQ⟩).2.2
    have hn : ‖(g q).2‖ = 1 := by rw [heq]; exact hnorm
    show ‖(g q).2‖ ^ 2 = 1
    rw [hn, one_pow]
  have hgp : (g p.val).2 = (f p).val.2 := congrArg Prod.snd (hg_eq p hpU)
  have h3 := DFunLike.congr_fun (hN.fderiv.symm.trans hzero) v
  have h4 : @inner ℝ ℂ _ (g p.val).2 (fderiv ℝ (fun q => (g q).2) p.val v) = 0 := by
    simp at h3 ⊢
    linarith
  rw [hgp] at h4
  have h5 : ((fderiv ℝ (fun q => (g q).2) p.val v) * (starRingEnd ℂ) (f p).val.2).re = 0 :=
    (Complex.inner (f p).val.2 (fderiv ℝ (fun q => (g q).2) p.val v)).symm.trans h4
  exact h5

noncomputable def phiCLM (z₀ : ℂ) : (ℝ × ℂ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    (Complex.imCLM.comp
      ((ContinuousLinearMap.mul ℝ ℂ).flip (star z₀) |>.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))

noncomputable def psiMap (z₀ : ℂ) (u : ℝ × ℝ) : ℝ × ℂ :=
  (u.1, (Complex.ofReal (Real.sqrt (1 - u.2 ^ 2)) + Complex.ofReal u.2 * Complex.I) * z₀)

lemma psiMap_continuous (z₀ : ℂ) : Continuous (psiMap z₀) := by
  refine continuous_fst.prodMk ?_
  refine Continuous.mul ?_ continuous_const
  refine Continuous.add ?_ ?_
  · exact Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_snd.pow 2)))
  · exact (Complex.continuous_ofReal.comp continuous_snd).mul continuous_const

lemma psiMap_phiCLM {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) {c : ℝ × ℂ} (hc : ‖c.2‖ = 1)
    (hre : 0 < (c.2 * star z₀).re) :
    psiMap z₀ (phiCLM z₀ c) = c := by
  have hz₀_mul : star z₀ * z₀ = 1 := by
    rw [mul_comm]; exact mul_star_eq_one hz₀
  let w : ℂ := c.2 * star z₀
  have hw_norm : ‖w‖ = 1 := by simp [w, hc, hz₀]
  have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq w
    rw [hw_norm, one_pow, Complex.normSq_apply] at this
    nlinarith
  have hsqrt : Real.sqrt (1 - w.im ^ 2) = w.re := by
    have h1 : 1 - w.im ^ 2 = w.re ^ 2 := by linarith
    rw [h1, Real.sqrt_sq hre.le]
  apply Prod.ext
  · rfl
  · change (Complex.ofReal (Real.sqrt (1 - w.im ^ 2)) + Complex.ofReal w.im * Complex.I) * z₀ = c.2
    rw [hsqrt]
    have hw_eq : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := Complex.re_add_im w
    rw [hw_eq]
    show c.2 * star z₀ * z₀ = c.2
    rw [mul_assoc, hz₀_mul, mul_one]

lemma psiMap_mem_cylinder {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) {u : ℝ × ℝ}
    (hu1 : u.1 ∈ Set.Icc (0 : ℝ) 1) (hu2 : u.2 ∈ Set.Ioo (-1 : ℝ) 1) :
    psiMap z₀ u ∈ cylinder ∧ 0 < ((psiMap z₀ u).2 * star z₀).re ∧ phiCLM z₀ (psiMap z₀ u) = u := by
  have h1sub : 0 < 1 - u.2 ^ 2 := by nlinarith [hu2.1, hu2.2]
  have hz₀_mul : z₀ * star z₀ = 1 := mul_star_eq_one hz₀
  let w : ℂ := Complex.ofReal (Real.sqrt (1 - u.2 ^ 2)) + Complex.ofReal u.2 * Complex.I
  have hw_re : w.re = Real.sqrt (1 - u.2 ^ 2) := by simp [w]
  have hw_im : w.im = u.2 := by simp [w]
  have hw_normSq : Complex.normSq w = 1 := by
    rw [Complex.normSq_apply, hw_re, hw_im, ← sq, Real.sq_sqrt h1sub.le]
    ring
  have hw_norm : ‖w‖ = 1 := by
    have := Complex.normSq_eq_norm_sq w
    rw [hw_normSq] at this
    nlinarith [norm_nonneg w]
  have hcyl : psiMap z₀ u ∈ cylinder := by
    refine ⟨hu1, ?_⟩
    simp only [Metric.mem_sphere, dist_zero_right, psiMap]
    change ‖w * z₀‖ = 1
    rw [norm_mul, hw_norm, hz₀, mul_one]
  have hre : 0 < ((psiMap z₀ u).2 * star z₀).re := by
    change 0 < (w * z₀ * star z₀).re
    rw [mul_assoc, hz₀_mul, mul_one, hw_re]
    exact Real.sqrt_pos.mpr h1sub
  have hphi : phiCLM z₀ (psiMap z₀ u) = u := by
    apply Prod.ext
    · rfl
    · change (w * z₀ * star z₀).im = u.2
      rw [mul_assoc, hz₀_mul, mul_one, hw_im]
  exact ⟨hcyl, hre, hphi⟩

lemma exists_local_chart {f : square → cylinder} (hsmooth : smoothImmersion f) (p : square) :
    ∃ (U : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ × ℂ) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      IsOpen U ∧ p.val ∈ U ∧
      ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) g U ∧
      (∀ q : square, q.val ∈ U → g q.val = (f q).val) ∧
      (∀ q, e q = phiCLM (f p).val.2 (g q)) ∧
      p.val ∈ e.source ∧ e.source ⊆ U ∧
      Function.Injective (fderiv ℝ (fun q => phiCLM (f p).val.2 (g q)) p.val) := by
  rcases hsmooth p with ⟨U, hU, hpU, g, hg_diff, hg_eq, hg_inj⟩
  let z₀ : ℂ := (f p).val.2
  have hz₀_norm : ‖z₀‖ = 1 := by simpa [cylinder, Metric.mem_sphere, dist_zero_right] using (f p).2.2
  have hz₀_ne : z₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at hz₀_norm; norm_num at hz₀_norm
  let h : ℝ × ℝ → ℝ × ℝ := fun q => phiCLM z₀ (g q)
  have hh_diffOn : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) h U :=
    (phiCLM z₀).contDiff.comp_contDiffOn hg_diff
  have hh_diffAt : ContDiffAt ℝ (↑(⊤ : ENat) : WithTop ENat) h p.val :=
    hh_diffOn.contDiffAt (hU.mem_nhds hpU)
  have hg_diffAt : DifferentiableAt ℝ g p.val :=
    (hg_diff.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  have hh_fderiv : HasFDerivAt h ((phiCLM z₀).comp (fderiv ℝ g p.val)) p.val :=
    (phiCLM z₀).hasFDerivAt.comp p.val hg_diffAt.hasFDerivAt
  have hL_inj : Function.Injective ((phiCLM z₀).comp (fderiv ℝ g p.val)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv1 : (fderiv ℝ g p.val v).1 = 0 := congrArg Prod.fst hv
    have hv2_im : ((fderiv ℝ g p.val v).2 * star z₀).im = 0 := congrArg Prod.snd hv
    have hre := re_mul_star_fderiv_eq_zero hU hpU hg_diff hg_eq v
    have hsnd_eq : fderiv ℝ (fun q => (g q).2) p.val v = (fderiv ℝ g p.val v).2 := by
      have := congrArg (fun F => F v) (hg_diffAt.hasFDerivAt.snd.fderiv)
      simpa using this
    rw [hsnd_eq] at hre
    have hmul : (fderiv ℝ g p.val v).2 * star z₀ = 0 := Complex.ext hre hv2_im
    have hv2 : (fderiv ℝ g p.val v).2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_right (star_ne_zero.mpr hz₀_ne)
    have hgv : fderiv ℝ g p.val v = 0 := Prod.ext hv1 hv2
    exact hg_inj (by rw [hgv, map_zero])
  have hL_bij : Function.Bijective ((phiCLM z₀).comp (fderiv ℝ g p.val)).toLinearMap :=
    ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  let L_equiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearEquiv.ofBijective _ hL_bij).toContinuousLinearEquiv
  have hh_fderiv' : HasFDerivAt h (L_equiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p.val := hh_fderiv
  let e₀ := hh_diffAt.toOpenPartialHomeomorph h hh_fderiv' (by simp)
  let e := e₀.restrOpen U hU
  refine ⟨U, g, e, hU, hpU, hg_diff, hg_eq, fun _ => rfl, ?_, ?_, ?_⟩
  · exact ⟨hh_diffAt.mem_toOpenPartialHomeomorph_source hh_fderiv' (by simp), hpU⟩
  · exact Set.inter_subset_right
  · rw [hh_fderiv.fderiv]
    exact hL_inj

lemma phiCLM_fst (z₀ : ℂ) (c : ℝ × ℂ) : (phiCLM z₀ c).1 = c.1 := by
  simp [phiCLM]

lemma fst_fderiv_chart {g : ℝ × ℝ → ℝ × ℂ} {x : ℝ × ℝ} (z₀ : ℂ) (hg : DifferentiableAt ℝ g x)
    (v : ℝ × ℝ) :
    (fderiv ℝ (fun q => phiCLM z₀ (g q)) x v).1 = fderiv ℝ (fun q => (g q).1) x v := by
  have hh : DifferentiableAt ℝ (fun q => phiCLM z₀ (g q)) x :=
    (phiCLM z₀).differentiableAt.comp x hg
  have h0 := hh.hasFDerivAt.fst
  have h1 : HasFDerivAt (fun q => (g q).1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ (fun q => phiCLM z₀ (g q)) x)) x :=
    h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => (phiCLM_fst z₀ (g q)).symm)
  exact (DFunLike.congr_fun h1.fderiv v).symm

lemma not_injective_of_fst_zero (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (h1 : (e (1, 0)).1 = 0)
    (h2 : (e (0, 1)).1 = 0) (hinj : Function.Injective e) : False := by
  have hw : e ((e (0, 1)).2, -(e (1, 0)).2) = 0 := by
    have hdec : (((e (0, 1)).2, -(e (1, 0)).2) : ℝ × ℝ) =
        (e (0, 1)).2 • ((1 : ℝ), (0 : ℝ)) + (-(e (1, 0)).2) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hdec, map_add, map_smul, map_smul]
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero, h1, h2]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
      ring
  have hw0 : (((e (0, 1)).2, -(e (1, 0)).2) : ℝ × ℝ) = 0 := hinj (hw.trans (map_zero e).symm)
  have ha : (e (1, 0)).2 = 0 := by
    have h := congrArg Prod.snd hw0
    simpa using h
  have h10 : e (1, 0) = 0 := Prod.ext h1 ha
  have h := hinj (h10.trans (map_zero e).symm)
  exact absurd (congrArg Prod.fst h) (by simp)

lemma interior_square_mapsTo_cylinderInterior {f : square → cylinder}
    (hsmooth : smoothImmersion f) (p : square)
    (hp1 : p.val.1 ∈ Set.Ioo (0 : ℝ) 1) (hp2 : p.val.2 ∈ Set.Ioo (0 : ℝ) 1) :
    f p ∈ cylinderInterior := by
  rcases exists_local_chart hsmooth p with
    ⟨U, g, e, hU, hpU, hg_diff, hg_eq, he_eq, hp_src, hsrc_U, hL_inj⟩
  have hgd : DifferentiableAt ℝ g p.val :=
    (hg_diff.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  have hnb : U ∩ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ∈ 𝓝 p.val :=
    (hU.inter (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds ⟨hpU, hp1, hp2⟩
  have hval : ∀ q ∈ U ∩ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1),
      (g q).1 ∈ Set.Icc (0 : ℝ) 1 := by
    intro q hq
    have hqQ : q ∈ square := ⟨⟨hq.2.1.1.le, hq.2.1.2.le⟩, ⟨hq.2.2.1.le, hq.2.2.2.le⟩⟩
    have h1 : g q = (f ⟨q, hqQ⟩).val := hg_eq ⟨q, hqQ⟩ hq.1
    rw [h1]
    exact (f ⟨q, hqQ⟩).2.1
  have hgp : (g p.val).1 = (f p).val.1 := congrArg Prod.fst (hg_eq p hpU)
  have hIcc := (f p).2.1
  have hzero_contra : fderiv ℝ (fun q => (g q).1) p.val = 0 → False := by
    intro hz
    have hz' : ∀ v : ℝ × ℝ, fderiv ℝ (fun q => (g q).1) p.val v = 0 := fun v => by simp [hz]
    exact not_injective_of_fst_zero (fderiv ℝ (fun q => phiCLM (f p).val.2 (g q)) p.val)
      ((fst_fderiv_chart _ hgd _).trans (hz' _)) ((fst_fderiv_chart _ hgd _).trans (hz' _)) hL_inj
  rcases eq_or_lt_of_le hIcc.1 with h0 | hgt0
  · exfalso
    have hmin : ∀ᶠ q in 𝓝 p.val, (g p.val).1 ≤ (g q).1 := by
      filter_upwards [hnb] with q hq
      rw [hgp, ← h0]
      exact (hval q hq).1
    exact hzero_contra (IsLocalMin.fderiv_eq_zero (f := fun q => (g q).1) hmin)
  · rcases eq_or_lt_of_le hIcc.2 with h1 | hlt1
    · exfalso
      have hmax : ∀ᶠ q in 𝓝 p.val, (g q).1 ≤ (g p.val).1 := by
        filter_upwards [hnb] with q hq
        rw [hgp, h1]
        exact (hval q hq).2
      exact hzero_contra (IsLocalMax.fderiv_eq_zero (f := fun q => (g q).1) hmax)
    · exact ⟨hgt0, hlt1⟩

lemma deriv_fst_pos_at_left {f : square → cylinder}
    (hleft : Set.MapsTo f leftEdge lowerRim)
    {p : square} (hp1 : p.val.1 = 0)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hpU : p.val ∈ U)
    {g : ℝ × ℝ → ℝ × ℂ} (hg_diff : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) g U)
    (hg_eq : ∀ q : square, q.val ∈ U → g q.val = (f q).val)
    (hL_inj : Function.Injective (fderiv ℝ (fun q => phiCLM (f p).val.2 (g q)) p.val)) :
    0 < fderiv ℝ (fun q => (g q).1) p.val (1, 0) := by
  have hgd : DifferentiableAt ℝ g p.val :=
    (hg_diff.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  have hg₁ : DifferentiableAt ℝ (fun q => (g q).1) p.val := hgd.fst
  have h0_val : (g p.val).1 = 0 := (congrArg Prod.fst (hg_eq p hpU)).trans (hleft hp1)
  have hp20 : 0 ≤ p.val.2 := p.2.2.1
  have hp21 : p.val.2 ≤ 1 := p.2.2.2
  have key : ∀ s : ℝ, 0 ≤ p.val.2 + 1 / 2 * s → p.val.2 + 1 / 2 * s ≤ 1 → (s = 1 ∨ s = -1) →
      fderiv ℝ (fun q => (g q).1) p.val (0, s) = 0 := by
    intro s hs0 hs1 hs
    rcases exists_ray_mem hU hpU ((0 : ℝ), s) with ⟨ε, hε, hε2, hεU⟩
    refine fderiv_ray_eq_zero (c := 0) hg₁ hε fun t ht => ?_
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ ε := ht.2
    have hQ : p.val + t • ((0 : ℝ), s) ∈ square :=
      ray_mem_square (by linarith) (by linarith)
        (by rcases hs with rfl | rfl <;> linarith) (by rcases hs with rfl | rfl <;> linarith)
    have hUm := hεU t ht
    have hL : (⟨p.val + t • ((0 : ℝ), s), hQ⟩ : square) ∈ leftEdge := by
      show (p.val + t • ((0 : ℝ), s)).1 = 0
      rw [ray_fst]; linarith
    exact (congrArg Prod.fst (hg_eq ⟨_, hQ⟩ hUm)).trans (hleft hL)
  have h_e2 : fderiv ℝ (fun q => (g q).1) p.val (0, 1) = 0 := by
    by_cases h2 : p.val.2 ≤ 1 / 2
    · exact key 1 (by linarith) (by linarith) (Or.inl rfl)
    · have h2' : 1 / 2 < p.val.2 := lt_of_not_ge h2
      have h := key (-1) (by linarith) (by linarith) (Or.inr rfl)
      have hneg : ((0 : ℝ), (-1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hneg, map_neg] at h
      exact neg_eq_zero.mp h
  have h_e1 : 0 ≤ fderiv ℝ (fun q => (g q).1) p.val (1, 0) := by
    rcases exists_ray_mem hU hpU ((1 : ℝ), (0 : ℝ)) with ⟨ε, hε, hε2, hεU⟩
    refine fderiv_ray_nonneg hg₁ hε fun t ht => ?_
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ ε := ht.2
    have hQ : p.val + t • ((1 : ℝ), (0 : ℝ)) ∈ square :=
      ray_mem_square (by linarith) (by linarith) (by linarith) (by linarith)
    have hUm := hεU t ht
    have h1 : (g (p.val + t • ((1 : ℝ), (0 : ℝ)))).1 = (f ⟨_, hQ⟩).val.1 :=
      congrArg Prod.fst (hg_eq ⟨_, hQ⟩ hUm)
    show (g p.val).1 ≤ (g (p.val + t • ((1 : ℝ), (0 : ℝ)))).1
    rw [h0_val, h1]
    exact (f ⟨_, hQ⟩).2.1.1
  have h_ne : fderiv ℝ (fun q => (g q).1) p.val (1, 0) ≠ 0 := fun h =>
    not_injective_of_fst_zero (fderiv ℝ (fun q => phiCLM (f p).val.2 (g q)) p.val)
      ((fst_fderiv_chart _ hgd _).trans h) ((fst_fderiv_chart _ hgd _).trans h_e2) hL_inj
  exact lt_of_le_of_ne h_e1 (Ne.symm h_ne)

lemma deriv_fst_pos_at_right {f : square → cylinder}
    (hright : Set.MapsTo f rightEdge upperRim)
    {p : square} (hp1 : p.val.1 = 1)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hpU : p.val ∈ U)
    {g : ℝ × ℝ → ℝ × ℂ} (hg_diff : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) g U)
    (hg_eq : ∀ q : square, q.val ∈ U → g q.val = (f q).val)
    (hL_inj : Function.Injective (fderiv ℝ (fun q => phiCLM (f p).val.2 (g q)) p.val)) :
    0 < fderiv ℝ (fun q => (g q).1) p.val (1, 0) := by
  have hgd : DifferentiableAt ℝ g p.val :=
    (hg_diff.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  have hg₁ : DifferentiableAt ℝ (fun q => (g q).1) p.val := hgd.fst
  have h1_val : (g p.val).1 = 1 := (congrArg Prod.fst (hg_eq p hpU)).trans (hright hp1)
  have hp20 : 0 ≤ p.val.2 := p.2.2.1
  have hp21 : p.val.2 ≤ 1 := p.2.2.2
  have key : ∀ s : ℝ, 0 ≤ p.val.2 + 1 / 2 * s → p.val.2 + 1 / 2 * s ≤ 1 → (s = 1 ∨ s = -1) →
      fderiv ℝ (fun q => (g q).1) p.val (0, s) = 0 := by
    intro s hs0 hs1 hs
    rcases exists_ray_mem hU hpU ((0 : ℝ), s) with ⟨ε, hε, hε2, hεU⟩
    refine fderiv_ray_eq_zero (c := 1) hg₁ hε fun t ht => ?_
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ ε := ht.2
    have hQ : p.val + t • ((0 : ℝ), s) ∈ square :=
      ray_mem_square (by linarith) (by linarith)
        (by rcases hs with rfl | rfl <;> linarith) (by rcases hs with rfl | rfl <;> linarith)
    have hUm := hεU t ht
    have hR : (⟨p.val + t • ((0 : ℝ), s), hQ⟩ : square) ∈ rightEdge := by
      show (p.val + t • ((0 : ℝ), s)).1 = 1
      rw [ray_fst]; linarith
    exact (congrArg Prod.fst (hg_eq ⟨_, hQ⟩ hUm)).trans (hright hR)
  have h_e2 : fderiv ℝ (fun q => (g q).1) p.val (0, 1) = 0 := by
    by_cases h2 : p.val.2 ≤ 1 / 2
    · exact key 1 (by linarith) (by linarith) (Or.inl rfl)
    · have h2' : 1 / 2 < p.val.2 := lt_of_not_ge h2
      have h := key (-1) (by linarith) (by linarith) (Or.inr rfl)
      have hneg : ((0 : ℝ), (-1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hneg, map_neg] at h
      exact neg_eq_zero.mp h
  have h_e1 : 0 ≤ fderiv ℝ (fun q => (g q).1) p.val (1, 0) := by
    rcases exists_ray_mem hU hpU ((-1 : ℝ), (0 : ℝ)) with ⟨ε, hε, hε2, hεU⟩
    have hle : fderiv ℝ (fun q => (g q).1) p.val (-1, 0) ≤ 0 := by
      refine fderiv_ray_nonpos hg₁ hε fun t ht => ?_
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ ε := ht.2
      have hQ : p.val + t • ((-1 : ℝ), (0 : ℝ)) ∈ square :=
        ray_mem_square (by linarith) (by linarith) (by linarith) (by linarith)
      have hUm := hεU t ht
      have h1 : (g (p.val + t • ((-1 : ℝ), (0 : ℝ)))).1 = (f ⟨_, hQ⟩).val.1 :=
        congrArg Prod.fst (hg_eq ⟨_, hQ⟩ hUm)
      show (g (p.val + t • ((-1 : ℝ), (0 : ℝ)))).1 ≤ (g p.val).1
      rw [h1_val, h1]
      exact (f ⟨_, hQ⟩).2.1.2
    have hneg : ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    rw [hneg, map_neg] at hle
    exact neg_nonpos.mp hle
  have h_ne : fderiv ℝ (fun q => (g q).1) p.val (1, 0) ≠ 0 := fun h =>
    not_injective_of_fst_zero (fderiv ℝ (fun q => phiCLM (f p).val.2 (g q)) p.val)
      ((fst_fderiv_chart _ hgd _).trans h) ((fst_fderiv_chart _ hgd _).trans h_e2) hL_inj
  exact lt_of_le_of_ne h_e1 (Ne.symm h_ne)

lemma strictMono_x_of_pos_fderiv {g₁ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hg₁ : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) g₁ U)
    {a b y : ℝ} (hseg : ∀ x ∈ Set.Icc a b, (x, y) ∈ U)
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < fderiv ℝ g₁ (x, y) (1, 0)) :
    StrictMonoOn (fun x => g₁ (x, y)) (Set.Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
  · intro x hx
    exact ((hg₁.contDiffAt (hU.mem_nhds (hseg x hx))).continuousAt.comp
      (f := fun t : ℝ => (t, y)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hdiff : DifferentiableAt ℝ g₁ (x, y) :=
      (hg₁.contDiffAt (hU.mem_nhds (hseg x ⟨hx.1.le, hx.2.le⟩))).differentiableAt (by simp)
    have hpath : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    have hd : HasDerivAt (fun t : ℝ => g₁ (t, y)) (fderiv ℝ g₁ (x, y) (1, 0)) x :=
      hdiff.hasFDerivAt.comp_hasDerivAt x hpath
    rw [hd.deriv]
    exact hpos x hx

lemma mem_interior_range_of_mem_Ioo_snd {f : square → cylinder}
    (hsmooth : smoothImmersion f)
    (hleft : Set.MapsTo f leftEdge lowerRim)
    (hright : Set.MapsTo f rightEdge upperRim)
    (p : square) (hp2 : p.val.2 ∈ Set.Ioo (0 : ℝ) 1) :
    f p ∈ interior (Set.range f) := by
  rcases exists_local_chart hsmooth p with
    ⟨U, g, e, hU, hpU, hg_diff, hg_eq, he_eq, hp_src, hsrc_U, hL_inj⟩
  let z₀ : ℂ := (f p).val.2
  have hz₀_norm : ‖z₀‖ = 1 := by simpa [cylinder, Metric.mem_sphere, dist_zero_right] using (f p).2.2
  have hre_p : 0 < ((g p.val).2 * star z₀).re := by
    rw [hg_eq p hpU]
    change 0 < (z₀ * star z₀).re
    rw [mul_star_eq_one hz₀_norm]; simp
  have he_p : e p.val = ((f p).val.1, 0) := by
    rw [he_eq, hg_eq p hpU]
    apply Prod.ext
    · rfl
    · change (z₀ * star z₀).im = 0
      rw [mul_star_eq_one hz₀_norm]; simp
  have hg_cont : ContinuousOn g U := hg_diff.continuousOn
  have he_cont : ContinuousAt e p.val := e.continuousAt hp_src
  have hre_open : ∀ᶠ q in 𝓝 p.val, 0 < ((g q).2 * star z₀).re := by
    have hc : ContinuousAt (fun q => ((g q).2 * star z₀).re) p.val :=
      Complex.continuous_re.continuousAt.comp
        (((hg_cont.continuousAt (hU.mem_nhds hpU)).snd).mul continuousAt_const)
    exact hc.eventually (lt_mem_nhds hre_p)
  rcases eq_or_lt_of_le p.2.1.1 with hp1_0 | hp1_pos
  · -- Case p.val.1 = 0
    have hp1_eq : p.val.1 = 0 := hp1_0.symm
    have hpos_p : 0 < fderiv ℝ (fun q => (g q).1) p.val (1, 0) :=
      deriv_fst_pos_at_left hleft hp1_eq hU hpU hg_diff hg_eq hL_inj
    have hfd_cont : ContinuousAt (fun q => fderiv ℝ (fun r => (g r).1) q (1, 0)) p.val := by
      have hg1 : ContDiffAt ℝ (↑(⊤ : ENat) : WithTop ENat) (fun r => (g r).1) p.val :=
        (hg_diff.contDiffAt (hU.mem_nhds hpU)).fst
      exact ((hg1.continuousAt_fderiv (by simp)).clm_apply continuousAt_const)
    have hpos_ev : ∀ᶠ q in 𝓝 p.val, 0 < fderiv ℝ (fun r => (g r).1) q (1, 0) :=
      hfd_cont.eventually (lt_mem_nhds hpos_p)
    have hband_ev : ∀ᶠ q in 𝓝 p.val, (e q).1 < 1 ∧ (e q).2 ∈ Set.Ioo (-1 : ℝ) 1 := by
      have h1 : (e p.val).1 < 1 := by
        have h0 : (f p).val.1 = 0 := hleft hp1_eq
        rw [he_p, h0]; norm_num
      have h2 : (e p.val).2 ∈ Set.Ioo (-1 : ℝ) 1 := by rw [he_p]; norm_num
      exact (he_cont.fst.eventually (gt_mem_nhds h1)).and
        (he_cont.snd.eventually (isOpen_Ioo.mem_nhds h2))
    have hall := (Filter.Eventually.and (e.open_source.mem_nhds hp_src) hre_open).and (hpos_ev.and hband_ev)
    rcases Metric.eventually_nhds_iff.mp hall with ⟨r, hr, hr_prop⟩
    let ε : ℝ := min (r / 2) (min (1 / 2) (min p.val.2 (1 - p.val.2)))
    have hε : 0 < ε := by
      have : 0 < p.val.2 := hp2.1
      have : 0 < 1 - p.val.2 := sub_pos.mpr hp2.2
      positivity
    have hε_half : ε ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε_p2 : ε ≤ p.val.2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hε_1p2 : ε ≤ 1 - p.val.2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    let R : Set (ℝ × ℝ) := Set.Ioo (-ε) ε ×ˢ Set.Ioo (p.val.2 - ε) (p.val.2 + ε)
    have hR_open : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
    have hpR : p.val ∈ R := ⟨⟨by linarith [hp1_eq], by linarith [hp1_eq]⟩, ⟨by linarith, by linarith⟩⟩
    have hR_ball : ∀ q ∈ R, dist q p.val < r := by
      intro q hq
      rw [dist_eq_norm, Prod.norm_def]
      have h1 : |q.1 - p.val.1| < ε := by
        rw [hp1_eq, sub_zero, abs_lt]; exact hq.1
      have h2 : |q.2 - p.val.2| < ε := by
        rw [abs_lt]; constructor <;> linarith [hq.2.1, hq.2.2]
      have hεr : ε ≤ r / 2 := min_le_left _ _
      simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
      exact max_lt (by linarith) (by linarith)
    have hR_src : R ⊆ e.source := fun q hq => (hr_prop (hR_ball q hq)).1.1
    have hW_open : IsOpen {c : cylinder | 0 < (c.val.2 * star z₀).re ∧ phiCLM z₀ c.val ∈ e '' R} := by
      have h1 : IsOpen {c : cylinder | 0 < (c.val.2 * star z₀).re} :=
        isOpen_lt continuous_const
          (Complex.continuous_re.comp ((continuous_subtype_val.snd).mul continuous_const))
      have h2 : IsOpen (e '' R) := e.isOpen_image_iff_of_subset_source hR_src |>.mpr hR_open
      have h3 : IsOpen {c : cylinder | phiCLM z₀ c.val ∈ e '' R} :=
        h2.preimage ((phiCLM z₀).continuous.comp continuous_subtype_val)
      exact h1.inter h3
    rw [mem_interior_iff_mem_nhds]
    apply Filter.mem_of_superset (hW_open.mem_nhds
      ⟨by change 0 < (z₀ * star z₀).re; rw [mul_star_eq_one hz₀_norm]; simp,
       ⟨p.val, hpR, by rw [he_eq, hg_eq p hpU]⟩⟩)
    · intro c ⟨hcre, ⟨q, hqR, hqe⟩⟩
      have hq_props := hr_prop (hR_ball q hqR)
      have hq1_nonneg : 0 ≤ q.1 := by
        by_contra hlt
        push Not at hlt
        have hseg : ∀ x ∈ Set.Icc q.1 0, (x, q.2) ∈ U := fun x hx =>
          hsrc_U (hR_src ⟨⟨by linarith [hqR.1.1, hx.1], by linarith [hx.2]⟩, hqR.2⟩)
        have hpos_seg : ∀ x ∈ Set.Ioo q.1 0, 0 < fderiv ℝ (fun r => (g r).1) (x, q.2) (1, 0) :=
          fun x hx => (hr_prop (hR_ball (x, q.2)
            ⟨⟨by linarith [hqR.1.1, hx.1], by linarith [hx.2]⟩, hqR.2⟩)).2.1
        have hsm := strictMono_x_of_pos_fderiv hU hg_diff.fst hseg hpos_seg
        have hlt_g1 : (g q).1 < (g (0, q.2)).1 :=
          hsm ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
        have h0qQ : ((0 : ℝ), q.2) ∈ square :=
          ⟨⟨le_rfl, zero_le_one⟩,
           ⟨by linarith [hqR.2.1, hε_p2], by linarith [hqR.2.2, hε_1p2]⟩⟩
        have h0qU : ((0 : ℝ), q.2) ∈ U := hseg 0 ⟨hlt.le, le_rfl⟩
        have hg0 : (g (0, q.2)).1 = 0 :=
          (congrArg Prod.fst (hg_eq ⟨(0, q.2), h0qQ⟩ h0qU)).trans (hleft rfl)
        have hc1 : (g q).1 = c.val.1 := by
          have := congrArg Prod.fst hqe
          simpa [he_eq, phiCLM] using this
        linarith [c.2.1.1]
      have hqQ : q ∈ square :=
        ⟨⟨hq1_nonneg, by linarith [hqR.1.2, hε_half]⟩,
         ⟨by linarith [hqR.2.1, hε_p2], by linarith [hqR.2.2, hε_1p2]⟩⟩
      refine ⟨⟨q, hqQ⟩, Subtype.ext ?_⟩
      have hqU : q ∈ U := hsrc_U hq_props.1.1
      have hfq_norm : ‖(f ⟨q, hqQ⟩).val.2‖ = 1 := by
        simpa [cylinder, Metric.mem_sphere, dist_zero_right] using (f ⟨q, hqQ⟩).2.2
      have hc_norm : ‖c.val.2‖ = 1 := by
        simpa [cylinder, Metric.mem_sphere, dist_zero_right] using c.2.2
      have h1 := psiMap_phiCLM hz₀_norm hfq_norm (by rw [← hg_eq ⟨q, hqQ⟩ hqU]; exact hq_props.1.2)
      have h2 := psiMap_phiCLM hz₀_norm hc_norm hcre
      rw [← h1, ← h2]
      apply congrArg (psiMap z₀)
      rw [← hg_eq ⟨q, hqQ⟩ hqU, ← he_eq, hqe]
  · rcases eq_or_lt_of_le p.2.1.2 with hp1_1 | hp1_lt1
    · -- Case p.val.1 = 1
      have hp1_eq : p.val.1 = 1 := hp1_1
      have hpos_p : 0 < fderiv ℝ (fun q => (g q).1) p.val (1, 0) :=
        deriv_fst_pos_at_right hright hp1_eq hU hpU hg_diff hg_eq hL_inj
      have hfd_cont : ContinuousAt (fun q => fderiv ℝ (fun r => (g r).1) q (1, 0)) p.val := by
        have hg1 : ContDiffAt ℝ (↑(⊤ : ENat) : WithTop ENat) (fun r => (g r).1) p.val :=
          (hg_diff.contDiffAt (hU.mem_nhds hpU)).fst
        exact ((hg1.continuousAt_fderiv (by simp)).clm_apply continuousAt_const)
      have hpos_ev : ∀ᶠ q in 𝓝 p.val, 0 < fderiv ℝ (fun r => (g r).1) q (1, 0) :=
        hfd_cont.eventually (lt_mem_nhds hpos_p)
      have hband_ev : ∀ᶠ q in 𝓝 p.val, 0 < (e q).1 ∧ (e q).2 ∈ Set.Ioo (-1 : ℝ) 1 := by
        have h1 : 0 < (e p.val).1 := by
          have h1' : (f p).val.1 = 1 := hright hp1_eq
          rw [he_p, h1']; norm_num
        have h2 : (e p.val).2 ∈ Set.Ioo (-1 : ℝ) 1 := by rw [he_p]; norm_num
        exact (he_cont.fst.eventually (lt_mem_nhds h1)).and
          (he_cont.snd.eventually (isOpen_Ioo.mem_nhds h2))
      have hall := (Filter.Eventually.and (e.open_source.mem_nhds hp_src) hre_open).and (hpos_ev.and hband_ev)
      rcases Metric.eventually_nhds_iff.mp hall with ⟨r, hr, hr_prop⟩
      let ε : ℝ := min (r / 2) (min (1 / 2) (min p.val.2 (1 - p.val.2)))
      have hε : 0 < ε := by
        have : 0 < p.val.2 := hp2.1
        have : 0 < 1 - p.val.2 := sub_pos.mpr hp2.2
        positivity
      have hε_half : ε ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hε_p2 : ε ≤ p.val.2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have hε_1p2 : ε ≤ 1 - p.val.2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      let R : Set (ℝ × ℝ) := Set.Ioo (1 - ε) (1 + ε) ×ˢ Set.Ioo (p.val.2 - ε) (p.val.2 + ε)
      have hR_open : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
      have hpR : p.val ∈ R := ⟨⟨by linarith [hp1_eq], by linarith [hp1_eq]⟩, ⟨by linarith, by linarith⟩⟩
      have hR_ball : ∀ q ∈ R, dist q p.val < r := by
        intro q hq
        rw [dist_eq_norm, Prod.norm_def]
        have h1 : |q.1 - p.val.1| < ε := by
          rw [hp1_eq, abs_lt]; constructor <;> linarith [hq.1.1, hq.1.2]
        have h2 : |q.2 - p.val.2| < ε := by
          rw [abs_lt]; constructor <;> linarith [hq.2.1, hq.2.2]
        have hεr : ε ≤ r / 2 := min_le_left _ _
        simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
        exact max_lt (by linarith) (by linarith)
      have hR_src : R ⊆ e.source := fun q hq => (hr_prop (hR_ball q hq)).1.1
      have hW_open : IsOpen {c : cylinder | 0 < (c.val.2 * star z₀).re ∧ phiCLM z₀ c.val ∈ e '' R} := by
        have h1 : IsOpen {c : cylinder | 0 < (c.val.2 * star z₀).re} :=
          isOpen_lt continuous_const
            (Complex.continuous_re.comp ((continuous_subtype_val.snd).mul continuous_const))
        have h2 : IsOpen (e '' R) := e.isOpen_image_iff_of_subset_source hR_src |>.mpr hR_open
        have h3 : IsOpen {c : cylinder | phiCLM z₀ c.val ∈ e '' R} :=
          h2.preimage ((phiCLM z₀).continuous.comp continuous_subtype_val)
        exact h1.inter h3
      rw [mem_interior_iff_mem_nhds]
      apply Filter.mem_of_superset (hW_open.mem_nhds
        ⟨by change 0 < (z₀ * star z₀).re; rw [mul_star_eq_one hz₀_norm]; simp,
         ⟨p.val, hpR, by rw [he_eq, hg_eq p hpU]⟩⟩)
      · intro c ⟨hcre, ⟨q, hqR, hqe⟩⟩
        have hq_props := hr_prop (hR_ball q hqR)
        have hq1_le1 : q.1 ≤ 1 := by
          by_contra hgt
          push Not at hgt
          have hseg : ∀ x ∈ Set.Icc 1 q.1, (x, q.2) ∈ U := fun x hx =>
            hsrc_U (hR_src ⟨⟨by linarith [hx.1], by linarith [hqR.1.2, hx.2]⟩, hqR.2⟩)
          have hpos_seg : ∀ x ∈ Set.Ioo 1 q.1, 0 < fderiv ℝ (fun r => (g r).1) (x, q.2) (1, 0) :=
            fun x hx => (hr_prop (hR_ball (x, q.2)
              ⟨⟨by linarith [hx.1], by linarith [hqR.1.2, hx.2]⟩, hqR.2⟩)).2.1
          have hsm := strictMono_x_of_pos_fderiv hU hg_diff.fst hseg hpos_seg
          have hlt_g1 : (g (1, q.2)).1 < (g q).1 :=
            hsm ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
          have h1qQ : ((1 : ℝ), q.2) ∈ square :=
            ⟨⟨zero_le_one, le_rfl⟩,
             ⟨by linarith [hqR.2.1, hε_p2], by linarith [hqR.2.2, hε_1p2]⟩⟩
          have h1qU : ((1 : ℝ), q.2) ∈ U := hseg 1 ⟨le_rfl, hgt.le⟩
          have hg1 : (g (1, q.2)).1 = 1 :=
            (congrArg Prod.fst (hg_eq ⟨(1, q.2), h1qQ⟩ h1qU)).trans (hright rfl)
          have hc1 : (g q).1 = c.val.1 := by
            have := congrArg Prod.fst hqe
            simpa [he_eq, phiCLM] using this
          linarith [c.2.1.2]
        have hqQ : q ∈ square :=
          ⟨⟨by linarith [hqR.1.1, hε_half], hq1_le1⟩,
           ⟨by linarith [hqR.2.1, hε_p2], by linarith [hqR.2.2, hε_1p2]⟩⟩
        refine ⟨⟨q, hqQ⟩, Subtype.ext ?_⟩
        have hqU : q ∈ U := hsrc_U hq_props.1.1
        have hfq_norm : ‖(f ⟨q, hqQ⟩).val.2‖ = 1 := by
          simpa [cylinder, Metric.mem_sphere, dist_zero_right] using (f ⟨q, hqQ⟩).2.2
        have hc_norm : ‖c.val.2‖ = 1 := by
          simpa [cylinder, Metric.mem_sphere, dist_zero_right] using c.2.2
        have h1 := psiMap_phiCLM hz₀_norm hfq_norm (by rw [← hg_eq ⟨q, hqQ⟩ hqU]; exact hq_props.1.2)
        have h2 := psiMap_phiCLM hz₀_norm hc_norm hcre
        rw [← h1, ← h2]
        apply congrArg (psiMap z₀)
        rw [← hg_eq ⟨q, hqQ⟩ hqU, ← he_eq, hqe]
    · -- Case p.val ∈ (0, 1) × (0, 1)
      have hall := (Filter.Eventually.and (e.open_source.mem_nhds hp_src) hre_open).and
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨hp1_pos, hp1_lt1⟩, hp2⟩)
      rcases Metric.eventually_nhds_iff.mp hall with ⟨r, hr, hr_prop⟩
      let R : Set (ℝ × ℝ) := Metric.ball p.val r
      have hR_open : IsOpen R := Metric.isOpen_ball
      have hpR : p.val ∈ R := Metric.mem_ball_self hr
      have hR_src : R ⊆ e.source := fun q hq => (hr_prop hq).1.1
      have hW_open : IsOpen {c : cylinder | 0 < (c.val.2 * star z₀).re ∧ phiCLM z₀ c.val ∈ e '' R} := by
        have h1 : IsOpen {c : cylinder | 0 < (c.val.2 * star z₀).re} :=
          isOpen_lt continuous_const
            (Complex.continuous_re.comp ((continuous_subtype_val.snd).mul continuous_const))
        have h2 : IsOpen (e '' R) := e.isOpen_image_iff_of_subset_source hR_src |>.mpr hR_open
        have h3 : IsOpen {c : cylinder | phiCLM z₀ c.val ∈ e '' R} :=
          h2.preimage ((phiCLM z₀).continuous.comp continuous_subtype_val)
        exact h1.inter h3
      rw [mem_interior_iff_mem_nhds]
      apply Filter.mem_of_superset (hW_open.mem_nhds
        ⟨by change 0 < (z₀ * star z₀).re; rw [mul_star_eq_one hz₀_norm]; simp,
         ⟨p.val, hpR, by rw [he_eq, hg_eq p hpU]⟩⟩)
      · intro c ⟨hcre, ⟨q, hqR, hqe⟩⟩
        have hq_props := hr_prop hqR
        have hqQ : q ∈ square :=
          ⟨⟨hq_props.2.1.1.le, hq_props.2.1.2.le⟩, ⟨hq_props.2.2.1.le, hq_props.2.2.2.le⟩⟩
        refine ⟨⟨q, hqQ⟩, Subtype.ext ?_⟩
        have hqU : q ∈ U := hsrc_U hq_props.1.1
        have hfq_norm : ‖(f ⟨q, hqQ⟩).val.2‖ = 1 := by
          simpa [cylinder, Metric.mem_sphere, dist_zero_right] using (f ⟨q, hqQ⟩).2.2
        have hc_norm : ‖c.val.2‖ = 1 := by
          simpa [cylinder, Metric.mem_sphere, dist_zero_right] using c.2.2
        have h1 := psiMap_phiCLM hz₀_norm hfq_norm (by rw [← hg_eq ⟨q, hqQ⟩ hqU]; exact hq_props.1.2)
        have h2 := psiMap_phiCLM hz₀_norm hc_norm hcre
        rw [← h1, ← h2]
        apply congrArg (psiMap z₀)
        rw [← hg_eq ⟨q, hqQ⟩ hqU, ← he_eq, hqe]

lemma isConnected_horizontal_spine {a b c d x₀ : ℝ} (hax : a < x₀) (hxb : x₀ < b) (hcd : c < d)
    {P : ℝ × ℝ → Prop}
    (hspine : ∀ y ∈ Set.Ioo c d, P (x₀, y))
    (hhoriz : ∀ x y, x ∈ Set.Ioo a b → y ∈ Set.Ioo c d → P (x, y) →
      ∀ t ∈ Set.uIcc x x₀, P (t, y)) :
    IsConnected {q : ℝ × ℝ | q.1 ∈ Set.Ioo a b ∧ q.2 ∈ Set.Ioo c d ∧ P q} := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ Set.Ioo a b ∧ q.2 ∈ Set.Ioo c d ∧ P q}
  let spine : Set (ℝ × ℝ) := {x₀} ×ˢ Set.Ioo c d
  have hspine_sub : spine ⊆ S := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨⟨hax, hxb⟩, hy, hspine y hy⟩
  have hspine_conn : IsConnected spine :=
    isConnected_singleton.prod (isConnected_Ioo hcd)
  refine ⟨⟨(x₀, (c + d) / 2), hspine_sub ⟨rfl, by constructor <;> linarith⟩⟩, ?_⟩
  have hEq : S = ⋃₀ ((fun q : ℝ × ℝ => (Set.uIcc q.1 x₀ ×ˢ {q.2}) ∪ spine) '' S) := by
    rw [Set.sUnion_image]
    apply Set.Subset.antisymm
    · intro q hq
      exact Set.mem_biUnion hq (Or.inl ⟨Set.left_mem_uIcc, rfl⟩)
    · refine Set.iUnion₂_subset fun q hq => Set.union_subset ?_ hspine_sub
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      rw [Set.mem_singleton_iff] at hy
      subst hy
      have ht_mem : t ∈ Set.Ioo a b := by
        rw [Set.mem_uIcc] at ht
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨lt_of_lt_of_le hq.1.1 h1, lt_of_le_of_lt h2 hxb⟩
        · exact ⟨lt_of_lt_of_le hax h1, lt_of_le_of_lt h2 hq.1.2⟩
      exact ⟨ht_mem, hq.2.1, hhoriz q.1 q.2 hq.1 hq.2.1 hq.2.2 t ht⟩
  change IsPreconnected S
  rw [hEq]
  apply isPreconnected_sUnion (x₀, (c + d) / 2)
  · rintro _ ⟨q, _, rfl⟩
    exact Or.inr ⟨rfl, by constructor <;> linarith⟩
  · rintro _ ⟨q, hq, rfl⟩
    have hseg : IsPreconnected (Set.uIcc q.1 x₀ ×ˢ {q.2}) :=
      isPreconnected_uIcc.prod isPreconnected_singleton
    exact hseg.union (x₀, q.2) ⟨Set.right_mem_uIcc, rfl⟩ ⟨rfl, hq.2.1⟩ hspine_conn.isPreconnected

lemma exists_connected_compl_nhd {f : square → cylinder}
    (hemb : Topology.IsEmbedding f)
    (hsmooth : smoothImmersion f)
    (hleft : Set.MapsTo f leftEdge lowerRim)
    (hright : Set.MapsTo f rightEdge upperRim)
    (hbdy : Set.MapsTo f (squareBoundary \ (leftEdge ∪ rightEdge)) cylinderInterior)
    (p : square) (hp2 : p.val.2 = 0 ∨ p.val.2 = 1)
    (O_in : Set cylinder) (hO_in : IsOpen O_in) (hfp_in : f p ∈ O_in) :
    ∃ W : Set cylinder, IsOpen W ∧ f p ∈ W ∧ W ⊆ O_in ∧ IsConnected (W ∩ (Set.range f)ᶜ) := by
  rcases exists_local_chart hsmooth p with
    ⟨U, g, e, hU, hpU, hg_diff, hg_eq, he_eq, hp_src, hsrc_U, hL_inj⟩
  let z₀ : ℂ := (f p).val.2
  have hz₀_norm : ‖z₀‖ = 1 := by simpa [cylinder, Metric.mem_sphere, dist_zero_right] using (f p).2.2
  have hre_p : 0 < ((g p.val).2 * star z₀).re := by
    rw [hg_eq p hpU]
    change 0 < (z₀ * star z₀).re
    rw [mul_star_eq_one hz₀_norm]; simp
  have he_p : e p.val = ((f p).val.1, 0) := by
    rw [he_eq, hg_eq p hpU]
    apply Prod.ext
    · rfl
    · change (z₀ * star z₀).im = 0
      rw [mul_star_eq_one hz₀_norm]; simp
  -- Find an ambient open set O_amb such that (Subtype.val ⁻¹' O_amb) ∩ Set.range f = f '' {q : square | q.val ∈ e.source}
  have hsrc_sub_open : IsOpen {q : square | q.val ∈ e.source} :=
    e.open_source.preimage continuous_subtype_val
  rcases hemb.isInducing.isOpen_iff.mp hsrc_sub_open with ⟨O_cyl₀, hO_cyl₀_open, hO_cyl₀_eq⟩
  let O_cyl : Set cylinder := O_cyl₀ ∩ O_in
  have hO_cyl_open : IsOpen O_cyl := hO_cyl₀_open.inter hO_in
  rcases isOpen_induced_iff.mp hO_cyl_open with ⟨O_amb, hO_amb_open, hO_amb_eq⟩
  have hp_O_amb : (f p).val ∈ O_amb := by
    have hp_Ocyl : f p ∈ O_cyl := by
      refine ⟨?_, hfp_in⟩
      have : p ∈ f ⁻¹' O_cyl₀ := by rw [hO_cyl₀_eq]; exact hp_src
      exact this
    rw [← hO_amb_eq] at hp_Ocyl
    exact hp_Ocyl
  have hM_open : IsOpen (psiMap z₀ ⁻¹' O_amb) := hO_amb_open.preimage (psiMap_continuous z₀)
  have hp_M : e p.val ∈ psiMap z₀ ⁻¹' O_amb := by
    rw [Set.mem_preimage, he_eq, hg_eq p hpU]
    have h1 := psiMap_phiCLM hz₀_norm (by simpa [cylinder, Metric.mem_sphere, dist_zero_right] using (f p).2.2)
      (by rw [← hg_eq p hpU]; exact hre_p)
    rw [h1]
    exact hp_O_amb
  have hM_ev : ∀ᶠ q in 𝓝 p.val, e q ∈ psiMap z₀ ⁻¹' O_amb :=
    (e.continuousAt hp_src).eventually (hM_open.mem_nhds hp_M)
  have hre_ev : ∀ᶠ q in 𝓝 p.val, 0 < ((g q).2 * star z₀).re := by
    have hc : ContinuousAt (fun q => ((g q).2 * star z₀).re) p.val :=
      Complex.continuous_re.continuousAt.comp
        (((hg_diff.continuousOn.continuousAt (hU.mem_nhds hpU)).snd).mul continuousAt_const)
    exact hc.eventually (lt_mem_nhds hre_p)
  have he_cont : ContinuousAt e p.val := e.continuousAt hp_src
  have hW_conn : ∀ (R : Set (ℝ × ℝ)), IsOpen R → p.val ∈ R → R ⊆ e.source →
      (∀ q ∈ R, e q ∈ psiMap z₀ ⁻¹' O_amb) →
      (∀ q ∈ R, (e q).2 ∈ Set.Ioo (-1 : ℝ) 1) →
      (∀ q ∈ R, 0 < ((g q).2 * star z₀).re) →
      IsConnected {q ∈ R | (e q).1 ∈ Set.Icc (0 : ℝ) 1 ∧ q ∉ square} →
      ∃ W : Set cylinder, IsOpen W ∧ f p ∈ W ∧ W ⊆ O_in ∧ IsConnected (W ∩ (Set.range f)ᶜ) := by
    intro R hR_open hpR hR_src hR_M hR_Ioo hR_re hS_conn
    let W : Set cylinder := {c : cylinder | 0 < (c.val.2 * star z₀).re ∧ phiCLM z₀ c.val ∈ e '' R}
    have hW_open : IsOpen W := by
      have h1 : IsOpen {c : cylinder | 0 < (c.val.2 * star z₀).re} :=
        isOpen_lt continuous_const
          (Complex.continuous_re.comp ((continuous_subtype_val.snd).mul continuous_const))
      have h2 : IsOpen (e '' R) := (e.isOpen_image_iff_of_subset_source hR_src).mpr hR_open
      have h3 : IsOpen {c : cylinder | phiCLM z₀ c.val ∈ e '' R} :=
        h2.preimage ((phiCLM z₀).continuous.comp continuous_subtype_val)
      exact h1.inter h3
    have hfpW : f p ∈ W := by
      refine ⟨?_, ⟨p.val, hpR, by rw [he_eq, hg_eq p hpU]⟩⟩
      change 0 < (z₀ * star z₀).re
      rw [mul_star_eq_one hz₀_norm]; simp
    let S : Set (ℝ × ℝ) := {q ∈ R | (e q).1 ∈ Set.Icc (0 : ℝ) 1 ∧ q ∉ square}
    have hImg : Subtype.val '' (W ∩ (Set.range f)ᶜ) = (psiMap z₀ ∘ e) '' S := by
      ext x
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_range,
        Function.comp_apply]
      constructor
      · rintro ⟨c, ⟨⟨hcre, ⟨q, hqR, hqe⟩⟩, hc_not_range⟩, rfl⟩
        have hc_norm : ‖c.val.2‖ = 1 := by
          simpa [cylinder, Metric.mem_sphere, dist_zero_right] using c.2.2
        have hpsi : psiMap z₀ (e q) = c.val := by
          rw [hqe]
          exact psiMap_phiCLM hz₀_norm hc_norm hcre
        have hq1 : (e q).1 ∈ Set.Icc (0 : ℝ) 1 := by
          have : (e q).1 = c.val.1 := by
            have := congrArg Prod.fst hqe
            simpa [phiCLM] using this
          rw [this]
          exact c.2.1
        have hq_not_Q : q ∉ square := by
          intro hqQ
          apply hc_not_range
          refine ⟨⟨q, hqQ⟩, Subtype.ext ?_⟩
          have hqU : q ∈ U := hsrc_U (hR_src hqR)
          have hfq_norm : ‖(f ⟨q, hqQ⟩).val.2‖ = 1 := by
            simpa [cylinder, Metric.mem_sphere, dist_zero_right] using (f ⟨q, hqQ⟩).2.2
          have h1 := psiMap_phiCLM hz₀_norm hfq_norm (by rw [← hg_eq ⟨q, hqQ⟩ hqU]; exact hR_re q hqR)
          rw [← h1, ← hpsi]
          apply congrArg (psiMap z₀)
          rw [← hg_eq ⟨q, hqQ⟩ hqU, ← he_eq]
        exact ⟨q, ⟨hqR, hq1, hq_not_Q⟩, hpsi⟩
      · rintro ⟨q, ⟨hqR, hq1, hq_not_Q⟩, rfl⟩
        have hpsi_props := psiMap_mem_cylinder hz₀_norm hq1 (hR_Ioo q hqR)
        let c : cylinder := ⟨psiMap z₀ (e q), hpsi_props.1⟩
        refine ⟨c, ⟨⟨hpsi_props.2.1, ⟨q, hqR, hpsi_props.2.2.symm⟩⟩, ?_⟩, rfl⟩
        rintro ⟨q', hq'⟩
        have hc_O : c ∈ O_cyl := by
          rw [← hO_amb_eq]
          exact hR_M q hqR
        have hq'_src : q'.val ∈ e.source := by
          have : q' ∈ f ⁻¹' O_cyl₀ := by rw [Set.mem_preimage, hq']; exact hc_O.1
          rw [hO_cyl₀_eq] at this
          exact this
        have hq'_U : q'.val ∈ U := hsrc_U hq'_src
        have heq_e : e q'.val = e q := by
          rw [he_eq, hg_eq q' hq'_U, hq']
          exact hpsi_props.2.2
        have hqq' : q'.val = q := e.injOn hq'_src (hR_src hqR) heq_e
        exact hq_not_Q (hqq' ▸ q'.2)
    have hcont_on : ContinuousOn (psiMap z₀ ∘ e) S := by
      have hS_sub : S ⊆ e.source := fun q hq => hR_src hq.1
      exact (psiMap_continuous z₀).continuousOn.comp (e.continuousOn.mono hS_sub) (Set.mapsTo_univ _ _)
    have hEmb : Topology.IsEmbedding (Subtype.val : cylinder → ℝ × ℂ) :=
      Topology.IsEmbedding.subtypeVal
    have hW_sub : W ⊆ O_in := by
      intro c ⟨hcre, ⟨q, hqR, hqe⟩⟩
      have hc_norm : ‖c.val.2‖ = 1 := by
        simpa [cylinder, Metric.mem_sphere, dist_zero_right] using c.2.2
      have hpsi : psiMap z₀ (e q) = c.val := by
        rw [hqe]; exact psiMap_phiCLM hz₀_norm hc_norm hcre
      have hc_O : c ∈ O_cyl := by
        rw [← hO_amb_eq, Set.mem_preimage, ← hpsi]
        exact hR_M q hqR
      exact hc_O.2
    refine ⟨W, hW_open, hfpW, hW_sub, ?_⟩
    apply isConnected_of_isConnected_image_val
    rw [hImg]
    exact hS_conn.image (psiMap z₀ ∘ e) hcont_on
  rcases eq_or_lt_of_le p.2.1.1 with hp1_0 | hp1_pos
  · -- Corner with p.val.1 = 0
    have hp1_eq : p.val.1 = 0 := hp1_0.symm
    have hpos_p : 0 < fderiv ℝ (fun q => (g q).1) p.val (1, 0) :=
      deriv_fst_pos_at_left hleft hp1_eq hU hpU hg_diff hg_eq hL_inj
    have hfd_cont : ContinuousAt (fun q => fderiv ℝ (fun r => (g r).1) q (1, 0)) p.val := by
      have hg1 : ContDiffAt ℝ (↑(⊤ : ENat) : WithTop ENat) (fun r => (g r).1) p.val :=
        (hg_diff.contDiffAt (hU.mem_nhds hpU)).fst
      exact ((hg1.continuousAt_fderiv (by simp)).clm_apply continuousAt_const)
    have hpos_ev : ∀ᶠ q in 𝓝 p.val, 0 < fderiv ℝ (fun r => (g r).1) q (1, 0) :=
      hfd_cont.eventually (lt_mem_nhds hpos_p)
    have hband_ev : ∀ᶠ q in 𝓝 p.val, (e q).1 < 1 ∧ (e q).2 ∈ Set.Ioo (-1 : ℝ) 1 := by
      have h1 : (e p.val).1 < 1 := by
        have h0 : (f p).val.1 = 0 := hleft hp1_eq
        rw [he_p, h0]; norm_num
      have h2 : (e p.val).2 ∈ Set.Ioo (-1 : ℝ) 1 := by rw [he_p]; norm_num
      exact (he_cont.fst.eventually (gt_mem_nhds h1)).and
        (he_cont.snd.eventually (isOpen_Ioo.mem_nhds h2))
    have hall := ((Filter.Eventually.and (e.open_source.mem_nhds hp_src) hM_ev).and (hre_ev.and hpos_ev)).and hband_ev
    rcases Metric.eventually_nhds_iff.mp hall with ⟨r, hr, hr_prop⟩
    let ε : ℝ := min (r / 2) (1 / 2)
    have hε : 0 < ε := by positivity
    have hR0_ball : ∀ q : ℝ × ℝ, q.1 ∈ Set.Ioo (-ε) ε → q.2 ∈ Set.Ioo (p.val.2 - ε) (p.val.2 + ε) →
        dist q p.val < r := by
      intro q hq1 hq2
      rw [dist_eq_norm, Prod.norm_def]
      have h1 : |q.1 - p.val.1| < ε := by rw [hp1_eq, sub_zero, abs_lt]; exact hq1
      have h2 : |q.2 - p.val.2| < ε := by rw [abs_lt]; constructor <;> linarith [hq2.1, hq2.2]
      have hεr : ε ≤ r / 2 := min_le_left _ _
      simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
      exact max_lt (by linarith) (by linarith)
    have hmid_pos : 0 < (e (ε / 2, p.val.2)).1 := by
      have hseg : ∀ x ∈ Set.Icc (0 : ℝ) (ε / 2), (x, p.val.2) ∈ U := fun x hx =>
        hsrc_U (hr_prop (hR0_ball (x, p.val.2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
          ⟨by linarith, by linarith⟩)).1.1.1
      have hpos_seg : ∀ x ∈ Set.Ioo (0 : ℝ) (ε / 2), 0 < fderiv ℝ (fun r => (g r).1) (x, p.val.2) (1, 0) :=
        fun x hx => (hr_prop (hR0_ball (x, p.val.2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
          ⟨by linarith, by linarith⟩)).1.2.2
      have hsm := strictMono_x_of_pos_fderiv hU hg_diff.fst hseg hpos_seg
      have hlt : (g (0, p.val.2)).1 < (g (ε / 2, p.val.2)).1 :=
        hsm ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
      have h0 : (g (0, p.val.2)).1 = 0 := by
        have hp_eq : ((0 : ℝ), p.val.2) = p.val := Prod.ext hp1_eq.symm rfl
        rw [hp_eq]
        exact (congrArg Prod.fst (hg_eq p hpU)).trans (hleft hp1_eq)
      rw [he_eq]
      change 0 < (g (ε / 2, p.val.2)).1
      linarith
    have hmid_cont : ContinuousAt (fun y : ℝ => (e (ε / 2, y)).1) p.val.2 := by
      have hmem : (ε / 2, p.val.2) ∈ e.source :=
        (hr_prop (hR0_ball (ε / 2, p.val.2) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)).1.1.1
      exact ((e.continuousAt hmem).fst).comp
        (continuousAt_const.prodMk continuousAt_id)
    rcases Metric.eventually_nhds_iff.mp (hmid_cont.eventually (lt_mem_nhds hmid_pos)) with ⟨δ₀, hδ₀, hδ₀_prop⟩
    let δ : ℝ := min ε δ₀
    have hδ : 0 < δ := by positivity
    let R : Set (ℝ × ℝ) := Set.Ioo (-ε) ε ×ˢ Set.Ioo (p.val.2 - δ) (p.val.2 + δ)
    have hR_ball : ∀ q ∈ R, dist q p.val < r := fun q hq =>
      hR0_ball q hq.1 ⟨by linarith [hq.2.1, min_le_left ε δ₀], by linarith [hq.2.2, min_le_left ε δ₀]⟩
    apply hW_conn R (isOpen_Ioo.prod isOpen_Ioo)
      ⟨⟨by linarith [hp1_eq], by linarith [hp1_eq]⟩, ⟨by linarith, by linarith⟩⟩
      (fun q hq => (hr_prop (hR_ball q hq)).1.1.1)
      (fun q hq => (hr_prop (hR_ball q hq)).1.1.2)
      (fun q hq => (hr_prop (hR_ball q hq)).2.2)
      (fun q hq => (hr_prop (hR_ball q hq)).1.2.1)
    rcases hp2 with hp2_0 | hp2_1
    · -- Corner (0, 0)
      have hSEq : {q ∈ R | (e q).1 ∈ Set.Icc (0 : ℝ) 1 ∧ q ∉ square} =
          {q : ℝ × ℝ | q.1 ∈ Set.Ioo (-ε) ε ∧ q.2 ∈ Set.Ioo (-δ) 0 ∧ 0 ≤ (e q).1} := by
        ext q
        simp only [Set.mem_ofPred_eq, R, Set.mem_prod, hp2_0, zero_sub, zero_add]
        constructor
        · rintro ⟨⟨hq1, hq2⟩, ⟨he0, _⟩, hnotQ⟩
          refine ⟨hq1, ⟨hq2.1, ?_⟩, he0⟩
          by_contra hge
          push Not at hge
          have hq1_nonneg : 0 ≤ q.1 := by
            by_contra hlt
            push Not at hlt
            have hseg : ∀ x ∈ Set.Icc q.1 0, (x, q.2) ∈ U := fun x hx =>
              hsrc_U (hr_prop (hR_ball (x, q.2) ⟨⟨by linarith [hq1.1, hx.1], by linarith [hx.2]⟩,
                by rw [hp2_0]; simpa using hq2⟩)).1.1.1
            have hpos_seg : ∀ x ∈ Set.Ioo q.1 0, 0 < fderiv ℝ (fun r => (g r).1) (x, q.2) (1, 0) :=
              fun x hx => (hr_prop (hR_ball (x, q.2)
                ⟨⟨by linarith [hq1.1, hx.1], by linarith [hx.2]⟩,
                  by rw [hp2_0]; simpa using hq2⟩)).1.2.2
            have hsm := strictMono_x_of_pos_fderiv hU hg_diff.fst hseg hpos_seg
            have hlt_g1 : (g q).1 < (g (0, q.2)).1 := hsm ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
            have h0qQ : ((0 : ℝ), q.2) ∈ square :=
              ⟨⟨le_rfl, zero_le_one⟩, ⟨hge, by linarith [hq2.2, min_le_left ε δ₀, min_le_right (r / 2) (1 / 2)]⟩⟩
            have hg0 : (g (0, q.2)).1 = 0 :=
              (congrArg Prod.fst (hg_eq ⟨(0, q.2), h0qQ⟩ (hseg 0 ⟨hlt.le, le_rfl⟩))).trans (hleft rfl)
            rw [he_eq] at he0
            change 0 ≤ (g q).1 at he0
            linarith
          exact hnotQ ⟨⟨hq1_nonneg, by linarith [hq1.2, min_le_right (r / 2) (1 / 2)]⟩,
            ⟨hge, by linarith [hq2.2, min_le_left ε δ₀, min_le_right (r / 2) (1 / 2)]⟩⟩
        · rintro ⟨hq1, hq2, he0⟩
          have hqR : q ∈ R := ⟨hq1, by rw [hp2_0]; exact ⟨by linarith [hq2.1], by linarith [hq2.2]⟩⟩
          exact ⟨by simpa [R, hp2_0] using hqR, ⟨he0, (hr_prop (hR_ball q hqR)).2.1.le⟩, fun hQ => not_lt_of_ge hQ.2.1 hq2.2⟩
      rw [hSEq]
      apply isConnected_horizontal_spine (x₀ := ε / 2) (by linarith) (by linarith) (by linarith)
      · intro y hy
        have hdist : dist y p.val.2 < δ₀ := by
          rw [hp2_0, Real.dist_eq, sub_zero, abs_of_neg hy.2]
          linarith [hy.1, min_le_right ε δ₀]
        exact (hδ₀_prop hdist).le
      · intro x y hx hy hPx t ht
        have hmono : StrictMonoOn (fun u => (g (u, y)).1) (Set.Icc (min x (ε / 2)) (max x (ε / 2))) := by
          apply strictMono_x_of_pos_fderiv hU hg_diff.fst
          · intro u hu
            have hu1 : u ∈ Set.Ioo (-ε) ε :=
              ⟨lt_of_lt_of_le (lt_min hx.1 (by linarith)) hu.1,
               lt_of_le_of_lt hu.2 (max_lt hx.2 (by linarith))⟩
            exact hsrc_U (hr_prop (hR0_ball (u, y) hu1 (by rw [hp2_0]; exact ⟨by linarith [hy.1, min_le_left ε δ₀], by linarith [hy.2]⟩))).1.1.1
          · intro u hu
            have hu1 : u ∈ Set.Ioo (-ε) ε :=
              ⟨lt_of_lt_of_le (lt_min hx.1 (by linarith)) hu.1.le,
               lt_of_le_of_lt hu.2.le (max_lt hx.2 (by linarith))⟩
            exact (hr_prop (hR0_ball (u, y) hu1 (by rw [hp2_0]; exact ⟨by linarith [hy.1, min_le_left ε δ₀], by linarith [hy.2]⟩))).1.2.2
        rw [he_eq] at hPx ⊢
        change 0 ≤ (g (x, y)).1 at hPx
        change 0 ≤ (g (t, y)).1
        rw [Set.mem_uIcc] at ht
        rcases ht with ⟨hxt, hte⟩ | ⟨het, htx⟩
        · exact hPx.trans (hmono.monotoneOn ⟨min_le_left _ _, le_max_left _ _⟩
            ⟨le_trans (min_le_left _ _) hxt, le_trans hte (le_max_right _ _)⟩ hxt)
        · have hmid : 0 ≤ (g (ε / 2, y)).1 := by
            have hdist : dist y p.val.2 < δ₀ := by
              rw [hp2_0, Real.dist_eq, sub_zero, abs_of_neg hy.2]
              linarith [hy.1, min_le_right ε δ₀]
            have := (hδ₀_prop hdist).le
            rw [he_eq] at this
            exact this
          exact hmid.trans (hmono.monotoneOn ⟨min_le_right _ _, le_max_right _ _⟩
            ⟨le_trans (min_le_right _ _) het, le_trans htx (le_max_left _ _)⟩ het)
    · -- Corner (0, 1)
      have hSEq : {q ∈ R | (e q).1 ∈ Set.Icc (0 : ℝ) 1 ∧ q ∉ square} =
          {q : ℝ × ℝ | q.1 ∈ Set.Ioo (-ε) ε ∧ q.2 ∈ Set.Ioo 1 (1 + δ) ∧ 0 ≤ (e q).1} := by
        ext q
        simp only [Set.mem_ofPred_eq, R, Set.mem_prod, hp2_1]
        constructor
        · rintro ⟨⟨hq1, hq2⟩, ⟨he0, _⟩, hnotQ⟩
          refine ⟨hq1, ⟨?_, hq2.2⟩, he0⟩
          by_contra hle
          push Not at hle
          have hq1_nonneg : 0 ≤ q.1 := by
            by_contra hlt
            push Not at hlt
            have hseg : ∀ x ∈ Set.Icc q.1 0, (x, q.2) ∈ U := fun x hx =>
              hsrc_U (hr_prop (hR_ball (x, q.2) ⟨⟨by linarith [hq1.1, hx.1], by linarith [hx.2]⟩,
                by rw [hp2_1]; exact hq2⟩)).1.1.1
            have hpos_seg : ∀ x ∈ Set.Ioo q.1 0, 0 < fderiv ℝ (fun r => (g r).1) (x, q.2) (1, 0) :=
              fun x hx => (hr_prop (hR_ball (x, q.2)
                ⟨⟨by linarith [hq1.1, hx.1], by linarith [hx.2]⟩,
                  by rw [hp2_1]; exact hq2⟩)).1.2.2
            have hsm := strictMono_x_of_pos_fderiv hU hg_diff.fst hseg hpos_seg
            have hlt_g1 : (g q).1 < (g (0, q.2)).1 := hsm ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
            have h0qQ : ((0 : ℝ), q.2) ∈ square :=
              ⟨⟨le_rfl, zero_le_one⟩, ⟨by linarith [hq2.1, min_le_left ε δ₀, min_le_right (r / 2) (1 / 2)], hle⟩⟩
            have hg0 : (g (0, q.2)).1 = 0 :=
              (congrArg Prod.fst (hg_eq ⟨(0, q.2), h0qQ⟩ (hseg 0 ⟨hlt.le, le_rfl⟩))).trans (hleft rfl)
            rw [he_eq] at he0
            change 0 ≤ (g q).1 at he0
            linarith
          exact hnotQ ⟨⟨hq1_nonneg, by linarith [hq1.2, min_le_right (r / 2) (1 / 2)]⟩,
            ⟨by linarith [hq2.1, min_le_left ε δ₀, min_le_right (r / 2) (1 / 2)], hle⟩⟩
        · rintro ⟨hq1, hq2, he0⟩
          have hqR : q ∈ R := ⟨hq1, by rw [hp2_1]; exact ⟨by linarith [hq2.1], hq2.2⟩⟩
          exact ⟨by simpa [R, hp2_1] using hqR, ⟨he0, (hr_prop (hR_ball q hqR)).2.1.le⟩, fun hQ => not_lt_of_ge hQ.2.2 hq2.1⟩
      rw [hSEq]
      apply isConnected_horizontal_spine (x₀ := ε / 2) (by linarith) (by linarith) (by linarith)
      · intro y hy
        have hdist : dist y p.val.2 < δ₀ := by
          rw [hp2_1, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
          linarith [hy.2, min_le_right ε δ₀]
        exact (hδ₀_prop hdist).le
      · intro x y hx hy hPx t ht
        have hmono : StrictMonoOn (fun u => (g (u, y)).1) (Set.Icc (min x (ε / 2)) (max x (ε / 2))) := by
          apply strictMono_x_of_pos_fderiv hU hg_diff.fst
          · intro u hu
            have hu1 : u ∈ Set.Ioo (-ε) ε :=
              ⟨lt_of_lt_of_le (lt_min hx.1 (by linarith)) hu.1,
               lt_of_le_of_lt hu.2 (max_lt hx.2 (by linarith))⟩
            exact hsrc_U (hr_prop (hR0_ball (u, y) hu1 (by rw [hp2_1]; exact ⟨by linarith [hy.1], by linarith [hy.2, min_le_left ε δ₀]⟩))).1.1.1
          · intro u hu
            have hu1 : u ∈ Set.Ioo (-ε) ε :=
              ⟨lt_of_lt_of_le (lt_min hx.1 (by linarith)) hu.1.le,
               lt_of_le_of_lt hu.2.le (max_lt hx.2 (by linarith))⟩
            exact (hr_prop (hR0_ball (u, y) hu1 (by rw [hp2_1]; exact ⟨by linarith [hy.1], by linarith [hy.2, min_le_left ε δ₀]⟩))).1.2.2
        rw [he_eq] at hPx ⊢
        change 0 ≤ (g (x, y)).1 at hPx
        change 0 ≤ (g (t, y)).1
        rw [Set.mem_uIcc] at ht
        rcases ht with ⟨hxt, hte⟩ | ⟨het, htx⟩
        · exact hPx.trans (hmono.monotoneOn ⟨min_le_left _ _, le_max_left _ _⟩
            ⟨le_trans (min_le_left _ _) hxt, le_trans hte (le_max_right _ _)⟩ hxt)
        · have hmid : 0 ≤ (g (ε / 2, y)).1 := by
            have hdist : dist y p.val.2 < δ₀ := by
              rw [hp2_1, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
              linarith [hy.2, min_le_right ε δ₀]
            have := (hδ₀_prop hdist).le
            rw [he_eq] at this
            exact this
          exact hmid.trans (hmono.monotoneOn ⟨min_le_right _ _, le_max_right _ _⟩
            ⟨le_trans (min_le_right _ _) het, le_trans htx (le_max_left _ _)⟩ het)
  · rcases eq_or_lt_of_le p.2.1.2 with hp1_1 | hp1_lt1
    · -- Corner with p.val.1 = 1
      have hp1_eq : p.val.1 = 1 := hp1_1
      have hpos_p : 0 < fderiv ℝ (fun q => (g q).1) p.val (1, 0) :=
        deriv_fst_pos_at_right hright hp1_eq hU hpU hg_diff hg_eq hL_inj
      have hfd_cont : ContinuousAt (fun q => fderiv ℝ (fun r => (g r).1) q (1, 0)) p.val := by
        have hg1 : ContDiffAt ℝ (↑(⊤ : ENat) : WithTop ENat) (fun r => (g r).1) p.val :=
          (hg_diff.contDiffAt (hU.mem_nhds hpU)).fst
        exact ((hg1.continuousAt_fderiv (by simp)).clm_apply continuousAt_const)
      have hpos_ev : ∀ᶠ q in 𝓝 p.val, 0 < fderiv ℝ (fun r => (g r).1) q (1, 0) :=
        hfd_cont.eventually (lt_mem_nhds hpos_p)
      have hband_ev : ∀ᶠ q in 𝓝 p.val, 0 < (e q).1 ∧ (e q).2 ∈ Set.Ioo (-1 : ℝ) 1 := by
        have h1 : 0 < (e p.val).1 := by
          have h1' : (f p).val.1 = 1 := hright hp1_eq
          rw [he_p, h1']; norm_num
        have h2 : (e p.val).2 ∈ Set.Ioo (-1 : ℝ) 1 := by rw [he_p]; norm_num
        exact (he_cont.fst.eventually (lt_mem_nhds h1)).and
          (he_cont.snd.eventually (isOpen_Ioo.mem_nhds h2))
      have hall := ((Filter.Eventually.and (e.open_source.mem_nhds hp_src) hM_ev).and (hre_ev.and hpos_ev)).and hband_ev
      rcases Metric.eventually_nhds_iff.mp hall with ⟨r, hr, hr_prop⟩
      let ε : ℝ := min (r / 2) (1 / 2)
      have hε : 0 < ε := by positivity
      have hR0_ball : ∀ q : ℝ × ℝ, q.1 ∈ Set.Ioo (1 - ε) (1 + ε) → q.2 ∈ Set.Ioo (p.val.2 - ε) (p.val.2 + ε) →
          dist q p.val < r := by
        intro q hq1 hq2
        rw [dist_eq_norm, Prod.norm_def]
        have h1 : |q.1 - p.val.1| < ε := by rw [hp1_eq, abs_lt]; constructor <;> linarith [hq1.1, hq1.2]
        have h2 : |q.2 - p.val.2| < ε := by rw [abs_lt]; constructor <;> linarith [hq2.1, hq2.2]
        have hεr : ε ≤ r / 2 := min_le_left _ _
        simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
        exact max_lt (by linarith) (by linarith)
      have hmid_lt1 : (e (1 - ε / 2, p.val.2)).1 < 1 := by
        have hseg : ∀ x ∈ Set.Icc (1 - ε / 2) 1, (x, p.val.2) ∈ U := fun x hx =>
          hsrc_U (hr_prop (hR0_ball (x, p.val.2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
            ⟨by linarith, by linarith⟩)).1.1.1
        have hpos_seg : ∀ x ∈ Set.Ioo (1 - ε / 2) 1, 0 < fderiv ℝ (fun r => (g r).1) (x, p.val.2) (1, 0) :=
          fun x hx => (hr_prop (hR0_ball (x, p.val.2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
            ⟨by linarith, by linarith⟩)).1.2.2
        have hsm := strictMono_x_of_pos_fderiv hU hg_diff.fst hseg hpos_seg
        have hlt : (g (1 - ε / 2, p.val.2)).1 < (g (1, p.val.2)).1 :=
          hsm ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
        have h1 : (g (1, p.val.2)).1 = 1 := by
          have hp_eq : ((1 : ℝ), p.val.2) = p.val := Prod.ext hp1_eq.symm rfl
          rw [hp_eq]
          exact (congrArg Prod.fst (hg_eq p hpU)).trans (hright hp1_eq)
        rw [he_eq]
        change (g (1 - ε / 2, p.val.2)).1 < 1
        linarith
      have hmid_cont : ContinuousAt (fun y : ℝ => (e (1 - ε / 2, y)).1) p.val.2 := by
        have hmem : (1 - ε / 2, p.val.2) ∈ e.source :=
          (hr_prop (hR0_ball (1 - ε / 2, p.val.2) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)).1.1.1
        exact ((e.continuousAt hmem).fst).comp
          (continuousAt_const.prodMk continuousAt_id)
      rcases Metric.eventually_nhds_iff.mp (hmid_cont.eventually (gt_mem_nhds hmid_lt1)) with ⟨δ₀, hδ₀, hδ₀_prop⟩
      let δ : ℝ := min ε δ₀
      have hδ : 0 < δ := by positivity
      let R : Set (ℝ × ℝ) := Set.Ioo (1 - ε) (1 + ε) ×ˢ Set.Ioo (p.val.2 - δ) (p.val.2 + δ)
      have hR_ball : ∀ q ∈ R, dist q p.val < r := fun q hq =>
        hR0_ball q hq.1 ⟨by linarith [hq.2.1, min_le_left ε δ₀], by linarith [hq.2.2, min_le_left ε δ₀]⟩
      apply hW_conn R (isOpen_Ioo.prod isOpen_Ioo)
        ⟨⟨by linarith [hp1_eq], by linarith [hp1_eq]⟩, ⟨by linarith, by linarith⟩⟩
        (fun q hq => (hr_prop (hR_ball q hq)).1.1.1)
        (fun q hq => (hr_prop (hR_ball q hq)).1.1.2)
        (fun q hq => (hr_prop (hR_ball q hq)).2.2)
        (fun q hq => (hr_prop (hR_ball q hq)).1.2.1)
      rcases hp2 with hp2_0 | hp2_1
      · -- Corner (1, 0)
        have hSEq : {q ∈ R | (e q).1 ∈ Set.Icc (0 : ℝ) 1 ∧ q ∉ square} =
            {q : ℝ × ℝ | q.1 ∈ Set.Ioo (1 - ε) (1 + ε) ∧ q.2 ∈ Set.Ioo (-δ) 0 ∧ (e q).1 ≤ 1} := by
          ext q
          simp only [Set.mem_ofPred_eq, R, Set.mem_prod, hp2_0, zero_sub, zero_add]
          constructor
          · rintro ⟨⟨hq1, hq2⟩, ⟨_, he1⟩, hnotQ⟩
            refine ⟨hq1, ⟨hq2.1, ?_⟩, he1⟩
            by_contra hge
            push Not at hge
            have hq1_le1 : q.1 ≤ 1 := by
              by_contra hgt
              push Not at hgt
              have hseg : ∀ x ∈ Set.Icc 1 q.1, (x, q.2) ∈ U := fun x hx =>
                hsrc_U (hr_prop (hR_ball (x, q.2) ⟨⟨by linarith [hx.1], by linarith [hq1.2, hx.2]⟩,
                  by rw [hp2_0]; simpa using hq2⟩)).1.1.1
              have hpos_seg : ∀ x ∈ Set.Ioo 1 q.1, 0 < fderiv ℝ (fun r => (g r).1) (x, q.2) (1, 0) :=
                fun x hx => (hr_prop (hR_ball (x, q.2)
                  ⟨⟨by linarith [hx.1], by linarith [hq1.2, hx.2]⟩,
                    by rw [hp2_0]; simpa using hq2⟩)).1.2.2
              have hsm := strictMono_x_of_pos_fderiv hU hg_diff.fst hseg hpos_seg
              have hlt_g1 : (g (1, q.2)).1 < (g q).1 := hsm ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
              have h1qQ : ((1 : ℝ), q.2) ∈ square :=
                ⟨⟨zero_le_one, le_rfl⟩, ⟨hge, by linarith [hq2.2, min_le_left ε δ₀, min_le_right (r / 2) (1 / 2)]⟩⟩
              have hg1 : (g (1, q.2)).1 = 1 :=
                (congrArg Prod.fst (hg_eq ⟨(1, q.2), h1qQ⟩ (hseg 1 ⟨le_rfl, hgt.le⟩))).trans (hright rfl)
              rw [he_eq] at he1
              change (g q).1 ≤ 1 at he1
              linarith
            exact hnotQ ⟨⟨by linarith [hq1.1, min_le_right (r / 2) (1 / 2)], hq1_le1⟩,
              ⟨hge, by linarith [hq2.2, min_le_left ε δ₀, min_le_right (r / 2) (1 / 2)]⟩⟩
          · rintro ⟨hq1, hq2, he1⟩
            have hqR : q ∈ R := ⟨hq1, by rw [hp2_0]; exact ⟨by linarith [hq2.1], by linarith [hq2.2]⟩⟩
            exact ⟨by simpa [R, hp2_0] using hqR, ⟨(hr_prop (hR_ball q hqR)).2.1.le, he1⟩, fun hQ => not_lt_of_ge hQ.2.1 hq2.2⟩
        rw [hSEq]
        apply isConnected_horizontal_spine (x₀ := 1 - ε / 2) (by linarith) (by linarith) (by linarith)
        · intro y hy
          have hdist : dist y p.val.2 < δ₀ := by
            rw [hp2_0, Real.dist_eq, sub_zero, abs_of_neg hy.2]
            linarith [hy.1, min_le_right ε δ₀]
          exact (hδ₀_prop hdist).le
        · intro x y hx hy hPx t ht
          have hmono : StrictMonoOn (fun u => (g (u, y)).1) (Set.Icc (min x (1 - ε / 2)) (max x (1 - ε / 2))) := by
            apply strictMono_x_of_pos_fderiv hU hg_diff.fst
            · intro u hu
              have hu1 : u ∈ Set.Ioo (1 - ε) (1 + ε) :=
                ⟨lt_of_lt_of_le (lt_min hx.1 (by linarith)) hu.1,
                 lt_of_le_of_lt hu.2 (max_lt hx.2 (by linarith))⟩
              exact hsrc_U (hr_prop (hR0_ball (u, y) hu1 (by rw [hp2_0]; exact ⟨by linarith [hy.1, min_le_left ε δ₀], by linarith [hy.2]⟩))).1.1.1
            · intro u hu
              have hu1 : u ∈ Set.Ioo (1 - ε) (1 + ε) :=
                ⟨lt_of_lt_of_le (lt_min hx.1 (by linarith)) hu.1.le,
                 lt_of_le_of_lt hu.2.le (max_lt hx.2 (by linarith))⟩
              exact (hr_prop (hR0_ball (u, y) hu1 (by rw [hp2_0]; exact ⟨by linarith [hy.1, min_le_left ε δ₀], by linarith [hy.2]⟩))).1.2.2
          rw [he_eq] at hPx ⊢
          change (g (x, y)).1 ≤ 1 at hPx
          change (g (t, y)).1 ≤ 1
          rw [Set.mem_uIcc] at ht
          rcases ht with ⟨hxt, hte⟩ | ⟨het, htx⟩
          · have hmid : (g (1 - ε / 2, y)).1 ≤ 1 := by
              have hdist : dist y p.val.2 < δ₀ := by
                rw [hp2_0, Real.dist_eq, sub_zero, abs_of_neg hy.2]
                linarith [hy.1, min_le_right ε δ₀]
              have := (hδ₀_prop hdist).le
              rw [he_eq] at this
              exact this
            exact (hmono.monotoneOn ⟨le_trans (min_le_left _ _) hxt, le_trans hte (le_max_right _ _)⟩
              ⟨min_le_right _ _, le_max_right _ _⟩ hte).trans hmid
          · exact (hmono.monotoneOn ⟨le_trans (min_le_right _ _) het, le_trans htx (le_max_left _ _)⟩
              ⟨min_le_left _ _, le_max_left _ _⟩ htx).trans hPx
      · -- Corner (1, 1)
        have hSEq : {q ∈ R | (e q).1 ∈ Set.Icc (0 : ℝ) 1 ∧ q ∉ square} =
            {q : ℝ × ℝ | q.1 ∈ Set.Ioo (1 - ε) (1 + ε) ∧ q.2 ∈ Set.Ioo 1 (1 + δ) ∧ (e q).1 ≤ 1} := by
          ext q
          simp only [Set.mem_ofPred_eq, R, Set.mem_prod, hp2_1]
          constructor
          · rintro ⟨⟨hq1, hq2⟩, ⟨_, he1⟩, hnotQ⟩
            refine ⟨hq1, ⟨?_, hq2.2⟩, he1⟩
            by_contra hle
            push Not at hle
            have hq1_le1 : q.1 ≤ 1 := by
              by_contra hgt
              push Not at hgt
              have hseg : ∀ x ∈ Set.Icc 1 q.1, (x, q.2) ∈ U := fun x hx =>
                hsrc_U (hr_prop (hR_ball (x, q.2) ⟨⟨by linarith [hx.1], by linarith [hq1.2, hx.2]⟩,
                  by rw [hp2_1]; exact hq2⟩)).1.1.1
              have hpos_seg : ∀ x ∈ Set.Ioo 1 q.1, 0 < fderiv ℝ (fun r => (g r).1) (x, q.2) (1, 0) :=
                fun x hx => (hr_prop (hR_ball (x, q.2)
                  ⟨⟨by linarith [hx.1], by linarith [hq1.2, hx.2]⟩,
                    by rw [hp2_1]; exact hq2⟩)).1.2.2
              have hsm := strictMono_x_of_pos_fderiv hU hg_diff.fst hseg hpos_seg
              have hlt_g1 : (g (1, q.2)).1 < (g q).1 := hsm ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
              have h1qQ : ((1 : ℝ), q.2) ∈ square :=
                ⟨⟨zero_le_one, le_rfl⟩, ⟨by linarith [hq2.1, min_le_left ε δ₀, min_le_right (r / 2) (1 / 2)], hle⟩⟩
              have hg1 : (g (1, q.2)).1 = 1 :=
                (congrArg Prod.fst (hg_eq ⟨(1, q.2), h1qQ⟩ (hseg 1 ⟨le_rfl, hgt.le⟩))).trans (hright rfl)
              rw [he_eq] at he1
              change (g q).1 ≤ 1 at he1
              linarith
            exact hnotQ ⟨⟨by linarith [hq1.1, min_le_right (r / 2) (1 / 2)], hq1_le1⟩,
              ⟨by linarith [hq2.1, min_le_left ε δ₀, min_le_right (r / 2) (1 / 2)], hle⟩⟩
          · rintro ⟨hq1, hq2, he1⟩
            have hqR : q ∈ R := ⟨hq1, by rw [hp2_1]; exact ⟨by linarith [hq2.1], hq2.2⟩⟩
            exact ⟨by simpa [R, hp2_1] using hqR, ⟨(hr_prop (hR_ball q hqR)).2.1.le, he1⟩, fun hQ => not_lt_of_ge hQ.2.2 hq2.1⟩
        rw [hSEq]
        apply isConnected_horizontal_spine (x₀ := 1 - ε / 2) (by linarith) (by linarith) (by linarith)
        · intro y hy
          have hdist : dist y p.val.2 < δ₀ := by
            rw [hp2_1, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
            linarith [hy.2, min_le_right ε δ₀]
          exact (hδ₀_prop hdist).le
        · intro x y hx hy hPx t ht
          have hmono : StrictMonoOn (fun u => (g (u, y)).1) (Set.Icc (min x (1 - ε / 2)) (max x (1 - ε / 2))) := by
            apply strictMono_x_of_pos_fderiv hU hg_diff.fst
            · intro u hu
              have hu1 : u ∈ Set.Ioo (1 - ε) (1 + ε) :=
                ⟨lt_of_lt_of_le (lt_min hx.1 (by linarith)) hu.1,
                 lt_of_le_of_lt hu.2 (max_lt hx.2 (by linarith))⟩
              exact hsrc_U (hr_prop (hR0_ball (u, y) hu1 (by rw [hp2_1]; exact ⟨by linarith [hy.1], by linarith [hy.2, min_le_left ε δ₀]⟩))).1.1.1
            · intro u hu
              have hu1 : u ∈ Set.Ioo (1 - ε) (1 + ε) :=
                ⟨lt_of_lt_of_le (lt_min hx.1 (by linarith)) hu.1.le,
                 lt_of_le_of_lt hu.2.le (max_lt hx.2 (by linarith))⟩
              exact (hr_prop (hR0_ball (u, y) hu1 (by rw [hp2_1]; exact ⟨by linarith [hy.1], by linarith [hy.2, min_le_left ε δ₀]⟩))).1.2.2
          rw [he_eq] at hPx ⊢
          change (g (x, y)).1 ≤ 1 at hPx
          change (g (t, y)).1 ≤ 1
          rw [Set.mem_uIcc] at ht
          rcases ht with ⟨hxt, hte⟩ | ⟨het, htx⟩
          · have hmid : (g (1 - ε / 2, y)).1 ≤ 1 := by
              have hdist : dist y p.val.2 < δ₀ := by
                rw [hp2_1, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
                linarith [hy.2, min_le_right ε δ₀]
              have := (hδ₀_prop hdist).le
              rw [he_eq] at this
              exact this
            exact (hmono.monotoneOn ⟨le_trans (min_le_left _ _) hxt, le_trans hte (le_max_right _ _)⟩
              ⟨min_le_right _ _, le_max_right _ _⟩ hte).trans hmid
          · exact (hmono.monotoneOn ⟨le_trans (min_le_right _ _) het, le_trans htx (le_max_left _ _)⟩
              ⟨min_le_left _ _, le_max_left _ _⟩ htx).trans hPx
    · -- Interior of bottom or top edge: p.val.1 ∈ (0, 1)
      have hp_bdy : p ∈ squareBoundary \ (leftEdge ∪ rightEdge) := by
        refine ⟨mem_frontier_square_of_snd p hp2, ?_⟩
        rintro (hL | hR)
        · exact hp1_pos.ne' hL
        · exact hp1_lt1.ne hR
      have hfp_int : (f p).val.1 ∈ Set.Ioo (0 : ℝ) 1 := hbdy hp_bdy
      have hband_ev : ∀ᶠ q in 𝓝 p.val, (e q).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (e q).2 ∈ Set.Ioo (-1 : ℝ) 1 := by
        have h1 : (e p.val).1 ∈ Set.Ioo (0 : ℝ) 1 := by rw [he_p]; exact hfp_int
        have h2 : (e p.val).2 ∈ Set.Ioo (-1 : ℝ) 1 := by rw [he_p]; norm_num
        exact (he_cont.fst.eventually (isOpen_Ioo.mem_nhds h1)).and
          (he_cont.snd.eventually (isOpen_Ioo.mem_nhds h2))
      have hall := (Filter.Eventually.and (e.open_source.mem_nhds hp_src) hM_ev).and (hre_ev.and hband_ev)
      rcases Metric.eventually_nhds_iff.mp hall with ⟨r, hr, hr_prop⟩
      let ε : ℝ := min (r / 2) (min (1 / 2) (min p.val.1 (1 - p.val.1)))
      have hε : 0 < ε := by
        have : 0 < 1 - p.val.1 := sub_pos.mpr hp1_lt1
        positivity
      let R : Set (ℝ × ℝ) := Set.Ioo (p.val.1 - ε) (p.val.1 + ε) ×ˢ Set.Ioo (p.val.2 - ε) (p.val.2 + ε)
      have hR_ball : ∀ q ∈ R, dist q p.val < r := by
        intro q hq
        rw [dist_eq_norm, Prod.norm_def]
        have h1 : |q.1 - p.val.1| < ε := by rw [abs_lt]; constructor <;> linarith [hq.1.1, hq.1.2]
        have h2 : |q.2 - p.val.2| < ε := by rw [abs_lt]; constructor <;> linarith [hq.2.1, hq.2.2]
        have hεr : ε ≤ r / 2 := min_le_left _ _
        simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
        exact max_lt (by linarith) (by linarith)
      apply hW_conn R (isOpen_Ioo.prod isOpen_Ioo)
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        (fun q hq => (hr_prop (hR_ball q hq)).1.1)
        (fun q hq => (hr_prop (hR_ball q hq)).1.2)
        (fun q hq => (hr_prop (hR_ball q hq)).2.2.2)
        (fun q hq => (hr_prop (hR_ball q hq)).2.1)
      have hε1 : ε ≤ p.val.1 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have hε2 : ε ≤ 1 - p.val.1 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      have hεhalf : ε ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      rcases hp2 with hp2_0 | hp2_1
      · have hSEq : {q ∈ R | (e q).1 ∈ Set.Icc (0 : ℝ) 1 ∧ q ∉ square} =
            Set.Ioo (p.val.1 - ε) (p.val.1 + ε) ×ˢ Set.Ioo (-ε) 0 := by
          ext q
          simp only [Set.mem_ofPred_eq, R, Set.mem_prod, hp2_0, zero_sub, zero_add]
          constructor
          · rintro ⟨⟨hq1, hq2⟩, _, hnotQ⟩
            refine ⟨hq1, ⟨hq2.1, ?_⟩⟩
            by_contra hge
            push Not at hge
            exact hnotQ ⟨⟨by linarith [hq1.1], by linarith [hq1.2]⟩, ⟨hge, by linarith [hq2.2]⟩⟩
          · rintro ⟨hq1, hq2⟩
            have hqR : q ∈ R := ⟨hq1, by rw [hp2_0]; exact ⟨by linarith [hq2.1], by linarith [hq2.2]⟩⟩
            have hb := (hr_prop (hR_ball q hqR)).2.2.1
            exact ⟨by simpa [R, hp2_0] using hqR, ⟨hb.1.le, hb.2.le⟩, fun hQ => not_lt_of_ge hQ.2.1 hq2.2⟩
        rw [hSEq]
        exact (isConnected_Ioo (by linarith)).prod (isConnected_Ioo (by linarith))
      · have hSEq : {q ∈ R | (e q).1 ∈ Set.Icc (0 : ℝ) 1 ∧ q ∉ square} =
            Set.Ioo (p.val.1 - ε) (p.val.1 + ε) ×ˢ Set.Ioo 1 (1 + ε) := by
          ext q
          simp only [Set.mem_ofPred_eq, R, Set.mem_prod, hp2_1]
          constructor
          · rintro ⟨⟨hq1, hq2⟩, _, hnotQ⟩
            refine ⟨hq1, ⟨?_, hq2.2⟩⟩
            by_contra hle
            push Not at hle
            exact hnotQ ⟨⟨by linarith [hq1.1], by linarith [hq1.2]⟩, ⟨by linarith [hq2.1], hle⟩⟩
          · rintro ⟨hq1, hq2⟩
            have hqR : q ∈ R := ⟨hq1, by rw [hp2_1]; exact ⟨by linarith [hq2.1], hq2.2⟩⟩
            have hb := (hr_prop (hR_ball q hqR)).2.2.1
            exact ⟨by simpa [R, hp2_1] using hqR, ⟨hb.1.le, hb.2.le⟩, fun hQ => not_lt_of_ge hQ.2.2 hq2.1⟩
        rw [hSEq]
        exact (isConnected_Ioo (by linarith)).prod (isConnected_Ioo (by linarith))

lemma edge_disjoint_closure_of_endpoint {f : square → cylinder}
    (hemb : Topology.IsEmbedding f)
    (hsmooth : smoothImmersion f)
    (hleft : Set.MapsTo f leftEdge lowerRim)
    (hright : Set.MapsTo f rightEdge upperRim)
    (hbdy : Set.MapsTo f (squareBoundary \ (leftEdge ∪ rightEdge)) cylinderInterior)
    {U' V' : Set cylinder} (hU'_open : IsOpen U') (hV'_open : IsOpen V')
    (hdisj : Disjoint U' V') (hcov : (Set.range f)ᶜ = U' ∪ V')
    (y₀ : ℝ) (hy₀ : y₀ = 0 ∨ y₀ = 1)
    (h0_mem : f ⟨(0, y₀), ⟨⟨le_rfl, zero_le_one⟩, by rcases hy₀ with rfl | rfl <;> norm_num⟩⟩ ∈ closure U') :
    ∀ x : Set.Icc (0 : ℝ) 1,
      f ⟨(x.1, y₀), ⟨x.2, by rcases hy₀ with rfl | rfl <;> norm_num⟩⟩ ∉ closure V' := by
  have hy₀_mem : y₀ ∈ Set.Icc (0 : ℝ) 1 := by rcases hy₀ with rfl | rfl <;> norm_num
  let edge : Set.Icc (0 : ℝ) 1 → cylinder := fun x => f ⟨(x.1, y₀), ⟨x.2, hy₀_mem⟩⟩
  have hedge_cont : Continuous edge :=
    hemb.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _)
  let A : Set (Set.Icc (0 : ℝ) 1) := edge ⁻¹' (closure V')ᶜ
  let B : Set (Set.Icc (0 : ℝ) 1) := edge ⁻¹' (closure U')ᶜ
  have hA_open : IsOpen A := isClosed_closure.isOpen_compl.preimage hedge_cont
  have hB_open : IsOpen B := isClosed_closure.isOpen_compl.preimage hedge_cont
  have hpart : ∀ x : Set.Icc (0 : ℝ) 1, (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := by
    intro x
    let p : square := ⟨(x.1, y₀), ⟨x.2, hy₀_mem⟩⟩
    have hfp_cl : edge x ∈ closure (Set.range f)ᶜ := by
      rw [mem_closure_iff]
      intro O hO hfpO
      rcases exists_connected_compl_nhd hemb hsmooth hleft hright hbdy p hy₀ O hO hfpO with
        ⟨W', _, _, hW'_sub, hW'_conn⟩
      rcases hW'_conn.nonempty with ⟨c, hcW', hc_compl⟩
      exact ⟨c, hW'_sub hcW', hc_compl⟩
    have hfp_union : edge x ∈ closure U' ∨ edge x ∈ closure V' := by
      rw [hcov, closure_union] at hfp_cl
      exact hfp_cl
    rcases exists_connected_compl_nhd hemb hsmooth hleft hright hbdy p hy₀ Set.univ isOpen_univ trivial with
      ⟨W, hW_open, hfpW, _, hW_conn⟩
    have hsub : W ∩ (Set.range f)ᶜ ⊆ U' ∪ V' := by
      intro c hc; rw [← hcov]; exact hc.2
    have hcases : W ∩ (Set.range f)ᶜ ⊆ U' ∨ W ∩ (Set.range f)ᶜ ⊆ V' := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨hnotU, hnotV⟩
      rw [Set.not_subset] at hnotU hnotV
      rcases hnotU with ⟨c₁, hc₁, hc₁_notU⟩
      rcases hnotV with ⟨c₂, hc₂, hc₂_notV⟩
      have hc₁V : c₁ ∈ V' := (hsub hc₁).resolve_left hc₁_notU
      have hc₂U : c₂ ∈ U' := (hsub hc₂).resolve_right hc₂_notV
      rcases hW_conn.isPreconnected U' V' hU'_open hV'_open hsub ⟨c₂, hc₂, hc₂U⟩ ⟨c₁, hc₁, hc₁V⟩ with
        ⟨c, _, hcU, hcV⟩
      exact Set.disjoint_left.mp hdisj hcU hcV
    rcases hcases with hU_sub | hV_sub
    · left
      have hnotV : edge x ∉ closure V' := by
        intro hcl
        rcases mem_closure_iff.mp hcl W hW_open hfpW with ⟨c, hcW, hcV⟩
        have hc_compl : c ∈ (Set.range f)ᶜ := by rw [hcov]; exact Or.inr hcV
        exact Set.disjoint_left.mp hdisj (hU_sub ⟨hcW, hc_compl⟩) hcV
      exact ⟨hnotV, fun h => h (hfp_union.resolve_right hnotV)⟩
    · right
      have hnotU : edge x ∉ closure U' := by
        intro hcl
        rcases mem_closure_iff.mp hcl W hW_open hfpW with ⟨c, hcW, hcU⟩
        have hc_compl : c ∈ (Set.range f)ᶜ := by rw [hcov]; exact Or.inl hcU
        exact Set.disjoint_left.mp hdisj hcU (hV_sub ⟨hcW, hc_compl⟩)
      exact ⟨hnotU, fun h => h (hfp_union.resolve_left hnotU)⟩
  have h0_in_A : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1) ∈ A := by
    rcases hpart ⟨0, ⟨le_rfl, zero_le_one⟩⟩ with ⟨hA, _⟩ | ⟨hB, _⟩
    · exact hA
    · exact False.elim (hB h0_mem)
  have hConn_Icc : IsPreconnected (Set.univ : Set (Set.Icc (0 : ℝ) 1)) := by
    have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
      Subtype.connectedSpace (isConnected_Icc zero_le_one)
    exact isPreconnected_univ
  intro x
  by_contra hx_cl
  have hx_B : x ∈ B := by
    rcases hpart x with ⟨hA, _⟩ | ⟨hB, _⟩
    · exact False.elim (hA hx_cl)
    · exact hB
  have hcov_AB : (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ⊆ A ∪ B := fun y _ => by
    rcases hpart y with ⟨hA, _⟩ | ⟨hB, _⟩
    · exact Or.inl hA
    · exact Or.inr hB
  rcases hConn_Icc A B hA_open hB_open hcov_AB ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, trivial, h0_in_A⟩
    ⟨x, trivial, hx_B⟩ with ⟨y, _, hyA, hyB⟩
  rcases hpart y with ⟨_, hnotB⟩ | ⟨_, hnotA⟩
  · exact hnotB hyB
  · exact hnotA hyA

end OMA.P_mo_479839

theorem OMA.solution : type_of% @OMA.S_mo_479839.main := by
  intro f hemb hsmooth hleft hright hbdy
  -- Step 1: Analyze lowerRim ∩ (Set.range f)ᶜ via circle_diff_arc
  let γ : ℝ → ℂ := fun y =>
    if hy : y ∈ Set.Icc (0 : ℝ) 1 then
      (f ⟨(0, y), ⟨⟨le_rfl, zero_le_one⟩, hy⟩⟩).val.2
    else 1
  have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := by
    have hc : Continuous (fun y : Set.Icc (0 : ℝ) 1 =>
        (f ⟨(0, y.1), ⟨⟨le_rfl, zero_le_one⟩, y.2⟩⟩).val.2) :=
      (continuous_subtype_val.comp (hemb.continuous.comp
        (Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _))).snd
    rw [continuousOn_iff_continuous_domRestrict]
    convert hc using 1
    ext y
    exact dif_pos y.2
  have hγ_inj : Set.InjOn γ (Set.Icc 0 1) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    simp only [γ, dif_pos hy₁, dif_pos hy₂] at hEq
    have h1 : (f ⟨(0, y₁), ⟨⟨le_rfl, zero_le_one⟩, hy₁⟩⟩).val.1 = 0 := hleft rfl
    have h2 : (f ⟨(0, y₂), ⟨⟨le_rfl, zero_le_one⟩, hy₂⟩⟩).val.1 = 0 := hleft rfl
    have hf_eq : f ⟨(0, y₁), ⟨⟨le_rfl, zero_le_one⟩, hy₁⟩⟩ =
        f ⟨(0, y₂), ⟨⟨le_rfl, zero_le_one⟩, hy₂⟩⟩ :=
      Subtype.ext (Prod.ext (h1.trans h2.symm) hEq)
    have hp_eq := hemb.injective hf_eq
    exact congrArg (fun p : square => p.val.2) hp_eq
  have hγ_maps : Set.MapsTo γ (Set.Icc 0 1) (Metric.sphere 0 1) := by
    intro y hy
    simp only [γ, dif_pos hy]
    exact (f ⟨(0, y), ⟨⟨le_rfl, zero_le_one⟩, hy⟩⟩).2.2
  rcases OMA.P_mo_479839.circle_diff_arc γ hγ_cont hγ_inj hγ_maps with
    ⟨hS_conn, hγ0_cl, hγ1_cl⟩
  let S : Set ℂ := Metric.sphere (0 : ℂ) 1 \ γ '' Set.Icc 0 1
  -- Show range f ∩ lowerRim = f '' leftEdge
  have hrange_lower : ∀ p : square, (f p).val.1 = 0 → p.val.1 = 0 := by
    intro p hp0
    by_contra hne
    have hp1_pos : 0 < p.val.1 := lt_of_le_of_ne p.2.1.1 (Ne.symm hne)
    rcases eq_or_lt_of_le p.2.1.2 with hp1_1 | hp1_lt1
    · have h1 : (f p).val.1 = 1 := hright hp1_1
      linarith
    · rcases eq_or_lt_of_le p.2.2.1 with hp2_0 | hp2_pos
      · have hp_bdy : p ∈ squareBoundary \ (leftEdge ∪ rightEdge) := by
          refine ⟨OMA.P_mo_479839.mem_frontier_square_of_snd p (Or.inl hp2_0.symm), ?_⟩
          rintro (hL | hR)
          · exact hp1_pos.ne' hL
          · exact hp1_lt1.ne hR
        linarith [(hbdy hp_bdy).1]
      · rcases eq_or_lt_of_le p.2.2.2 with hp2_1 | hp2_lt1
        · have hp_bdy : p ∈ squareBoundary \ (leftEdge ∪ rightEdge) := by
            refine ⟨OMA.P_mo_479839.mem_frontier_square_of_snd p (Or.inr hp2_1), ?_⟩
            rintro (hL | hR)
            · exact hp1_pos.ne' hL
            · exact hp1_lt1.ne hR
          linarith [(hbdy hp_bdy).1]
        · have hint := OMA.P_mo_479839.interior_square_mapsTo_cylinderInterior hsmooth p
            ⟨hp1_pos, hp1_lt1⟩ ⟨hp2_pos, hp2_lt1⟩
          linarith [hint.1]
  -- Embed S into cylinder as L = lowerRim ∩ (Set.range f)ᶜ
  let L : Set cylinder := lowerRim ∩ (Set.range f)ᶜ
  have hL_img : Subtype.val '' L = ({(0 : ℝ)} ×ˢ S) := by
    ext ⟨t, z⟩
    simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, S, Set.mem_sdiff, Subtype.exists]
    constructor
    · rintro ⟨⟨t', z'⟩, hcyl, ⟨ht', hnot⟩, hEq⟩
      cases hEq
      refine ⟨ht', hcyl.2, ?_⟩
      rintro ⟨y, hy, hγy⟩
      apply hnot
      refine ⟨⟨(0, y), ⟨⟨le_rfl, zero_le_one⟩, hy⟩⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact (hleft rfl).trans ht'.symm
      · simp only [γ, dif_pos hy] at hγy
        exact hγy
    · rintro ⟨rfl, hzS, hnotγ⟩
      refine ⟨(0, z), ⟨⟨le_rfl, zero_le_one⟩, hzS⟩, ⟨rfl, ?_⟩, rfl⟩
      rintro ⟨p, hp⟩
      have hp1 : p.val.1 = 0 := hrange_lower p (congrArg (fun c : cylinder => c.val.1) hp)
      apply hnotγ
      refine ⟨p.val.2, p.2.2, ?_⟩
      simp only [γ, dif_pos p.2.2]
      have hp_eq : (⟨(0, p.val.2), ⟨⟨le_rfl, zero_le_one⟩, p.2.2⟩⟩ : square) = p :=
        Subtype.ext (Prod.ext hp1.symm rfl)
      rw [hp_eq]
      exact congrArg (fun c : cylinder => c.val.2) hp
  have hEmb_cyl : Topology.IsEmbedding (Subtype.val : cylinder → ℝ × ℂ) :=
    Topology.IsEmbedding.subtypeVal
  have hL_conn : IsConnected L := by
    apply OMA.P_mo_479839.isConnected_of_isConnected_image_val
    rw [hL_img]
    exact isConnected_singleton.prod hS_conn
  have hcompl_nonempty : (Set.range f)ᶜ.Nonempty := by
    rcases hL_conn.nonempty with ⟨c, _, hc⟩
    exact ⟨c, hc⟩
  have h00_cl : f ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩ ∈ closure L := by
    have h1 : (f ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩).val ∈
        closure (Subtype.val '' L) := by
      rw [hL_img, closure_prod_eq, closure_singleton]
      refine ⟨hleft rfl, ?_⟩
      simpa [S, γ, dif_pos (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)] using hγ0_cl
    rwa [hEmb_cyl.closure_eq_preimage_closure_image]
  have h01_cl : f ⟨(0, 1), ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩⟩ ∈ closure L := by
    have h1 : (f ⟨(0, 1), ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩⟩).val ∈
        closure (Subtype.val '' L) := by
      rw [hL_img, closure_prod_eq, closure_singleton]
      refine ⟨hleft rfl, ?_⟩
      simpa [S, γ, dif_pos (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)] using hγ1_cl
    rwa [hEmb_cyl.closure_eq_preimage_closure_image]
  -- Step 2: Prove IsPreconnected (Set.range f)ᶜ
  refine ⟨hcompl_nonempty, ?_⟩
  intro U V hU hV hcov hNU hNV
  by_contra hEmpty
  rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  have hsq_compact : IsCompact (Set.univ : Set square) :=
    isCompact_iff_isCompact_univ.mp (isCompact_Icc.prod isCompact_Icc)
  have hrange_closed : IsClosed (Set.range f) := by
    rw [← Set.image_univ]
    exact (hsq_compact.image hemb.continuous).isClosed
  have hcompl_open : IsOpen (Set.range f)ᶜ := hrange_closed.isOpen_compl
  let U' : Set cylinder := U ∩ (Set.range f)ᶜ
  let V' : Set cylinder := V ∩ (Set.range f)ᶜ
  have hU'_open : IsOpen U' := hU.inter hcompl_open
  have hV'_open : IsOpen V' := hV.inter hcompl_open
  have hdisj : Disjoint U' V' := by
    rw [Set.disjoint_left]
    intro c hcU hcV
    have : c ∈ (Set.range f)ᶜ ∩ (U ∩ V) := ⟨hcU.2, hcU.1, hcV.1⟩
    rw [hEmpty] at this
    exact this
  have hcov' : (Set.range f)ᶜ = U' ∪ V' := by
    ext c
    simp only [U', V', Set.mem_union, Set.mem_inter_iff]
    constructor
    · intro hc
      rcases hcov hc with hcU | hcV
      · exact Or.inl ⟨hcU, hc⟩
      · exact Or.inr ⟨hcV, hc⟩
    · rintro (⟨_, hc⟩ | ⟨_, hc⟩) <;> exact hc
  have hU'_ne : U'.Nonempty := by rcases hNU with ⟨c, hc1, hc2⟩; exact ⟨c, hc2, hc1⟩
  have hV'_ne : V'.Nonempty := by rcases hNV with ⟨c, hc1, hc2⟩; exact ⟨c, hc2, hc1⟩
  have hL_sub : L ⊆ U' ∪ V' := fun c hc => by rw [← hcov']; exact hc.2
  have hL_cases : L ⊆ U' ∨ L ⊆ V' := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hnotU, hnotV⟩
    rw [Set.not_subset] at hnotU hnotV
    rcases hnotU with ⟨c₁, hc₁, hc₁_notU⟩
    rcases hnotV with ⟨c₂, hc₂, hc₂_notV⟩
    have hc₁V : c₁ ∈ V' := (hL_sub hc₁).resolve_left hc₁_notU
    have hc₂U : c₂ ∈ U' := (hL_sub hc₂).resolve_right hc₂_notV
    rcases hL_conn.isPreconnected U' V' hU'_open hV'_open hL_sub ⟨c₂, hc₂, hc₂U⟩ ⟨c₁, hc₁, hc₁V⟩ with
      ⟨c, _, hcU, hcV⟩
    exact Set.disjoint_left.mp hdisj hcU hcV
  have hfinish : ∀ {A B : Set cylinder}, IsOpen A → IsOpen B → Disjoint A B →
      (Set.range f)ᶜ = A ∪ B → A.Nonempty → B.Nonempty → L ⊆ A → False := by
    intro A B hA_open hB_open hAB_disj hAB_cov hA_ne hB_ne hLA
    have h00_A : f ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩ ∈ closure A :=
      closure_mono hLA h00_cl
    have h01_A : f ⟨(0, 1), ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩⟩ ∈ closure A :=
      closure_mono hLA h01_cl
    have hbot := OMA.P_mo_479839.edge_disjoint_closure_of_endpoint hemb hsmooth hleft hright hbdy
      hA_open hB_open hAB_disj hAB_cov 0 (Or.inl rfl) h00_A
    have htop := OMA.P_mo_479839.edge_disjoint_closure_of_endpoint hemb hsmooth hleft hright hbdy
      hA_open hB_open hAB_disj hAB_cov 1 (Or.inr rfl) h01_A
    have hB_closed : IsClosed B := by
      rw [← closure_subset_iff_isClosed]
      intro c hc_cl
      by_cases hcr : c ∈ Set.range f
      · exfalso
        rcases hcr with ⟨p, rfl⟩
        rcases eq_or_lt_of_le p.2.2.1 with hp2_0 | hp2_pos
        · have hp_eq : p = ⟨(p.val.1, 0), ⟨p.2.1, ⟨le_rfl, zero_le_one⟩⟩⟩ :=
            Subtype.ext (Prod.ext rfl hp2_0.symm)
          rw [hp_eq] at hc_cl
          exact hbot ⟨p.val.1, p.2.1⟩ hc_cl
        · rcases eq_or_lt_of_le p.2.2.2 with hp2_1 | hp2_lt1
          · have hp_eq : p = ⟨(p.val.1, 1), ⟨p.2.1, ⟨zero_le_one, le_rfl⟩⟩⟩ :=
              Subtype.ext (Prod.ext rfl hp2_1)
            rw [hp_eq] at hc_cl
            exact htop ⟨p.val.1, p.2.1⟩ hc_cl
          · have hint := OMA.P_mo_479839.mem_interior_range_of_mem_Ioo_snd hsmooth hleft hright p
              ⟨hp2_pos, hp2_lt1⟩
            rcases mem_closure_iff.mp hc_cl (interior (Set.range f)) isOpen_interior hint with
              ⟨c', hc'_int, hc'_B⟩
            have hc'_compl : c' ∈ (Set.range f)ᶜ := by rw [hAB_cov]; exact Or.inr hc'_B
            exact hc'_compl (interior_subset hc'_int)
      · have hc_AB : c ∈ A ∪ B := by rw [← hAB_cov]; exact hcr
        rcases hc_AB with hcA | hcB
        · exfalso
          rcases mem_closure_iff.mp hc_cl A hA_open hcA with ⟨c', hc'A, hc'B⟩
          exact Set.disjoint_left.mp hAB_disj hc'A hc'B
        · exact hcB
    have : ConnectedSpace cylinder := Subtype.connectedSpace OMA.P_mo_479839.isConnected_cylinder
    have hB_clopen : IsClopen B := ⟨hB_closed, hB_open⟩
    rcases isClopen_iff.mp hB_clopen with hB_empty | hB_univ
    · exact hB_ne.ne_empty hB_empty
    · rcases hA_ne with ⟨c, hcA⟩
      have hcB : c ∈ B := by rw [hB_univ]; trivial
      exact Set.disjoint_left.mp hAB_disj hcA hcB
  rcases hL_cases with hLU | hLV
  · exact hfinish hU'_open hV'_open hdisj hcov' hU'_ne hV'_ne hLU
  · exact hfinish hV'_open hU'_open hdisj.symm (by rw [hcov', Set.union_comm]) hV'_ne hU'_ne hLV
