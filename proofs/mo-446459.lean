import OMAStatements.S_mo_446459

open OMA.S_mo_446459
open Complex
open scoped ComplexConjugate ContDiff

namespace OMA.P_mo_446459

-- The two inverse stereographic charts use the same parameter on the equator.
theorem chart_base_ne_zero (z : ℂ) : 1 + normSq z ≠ 0 := by
  linarith [normSq_nonneg z]

noncomputable def chart (e : ℝ) (he : e ^ 2 = 1) (z : ℂ) : Sphere :=
  ⟨(((2 / (1 + normSq z) : ℝ) : ℂ) * z, e * ((1 - normSq z) / (1 + normSq z))), by
    have hd := chart_base_ne_zero z
    simp only [map_mul, normSq_ofReal, mul_pow, he, one_mul]
    field_simp; ring⟩

theorem chart_continuous (e : ℝ) (he : e ^ 2 = 1) : Continuous (chart e he) := by
  apply Continuous.subtype_mk
  change Continuous (fun z : ℂ =>
    (((2 / (1 + normSq z) : ℝ) : ℂ) * z, e * ((1 - normSq z) / (1 + normSq z))))
  have hc := Complex.continuous_normSq
  have hd : Continuous (fun z : ℂ => 1 + normSq z) := continuous_const.add hc
  exact ((Complex.continuous_ofReal.comp
    (continuous_const.div hd chart_base_ne_zero)).mul continuous_id).prodMk
    (continuous_const.mul ((continuous_const.sub hc).div hd chart_base_ne_zero))

theorem chart_denom (e : ℝ) (he : e ^ 2 = 1) (z : ℂ) :
    1 + e * (chart e he z).val.2 ≠ 0 := by
  have hd := chart_base_ne_zero z
  have h : 1 + e * (chart e he z).val.2 = 2 / (1 + normSq z) := by
    change 1 + e * (e * ((1 - normSq z) / (1 + normSq z))) = _
    rw [← mul_assoc, ← pow_two, he, one_mul]
    field_simp; ring
  rw [h]
  exact div_ne_zero (by norm_num) hd

theorem chart_equator (e : ℝ) (he : e ^ 2 = 1) {z : ℂ} (hz : normSq z = 1) :
    chart e he z = (⟨(z, 0), by simpa using hz⟩ : Sphere) := by
  apply Subtype.ext
  change (((2 / (1 + normSq z) : ℝ) : ℂ) * z, e * ((1 - normSq z) / (1 + normSq z))) = _
  norm_num [hz]

noncomputable def coordinate (e : ℝ) (p : Sphere) (v : Ambient) : ℂ :=
  v.1.1 - (((e * v.1.2 / (1 + e * p.val.2) : ℝ) : ℂ) * p.val.1)

theorem coordinate_ne_zero (e : ℝ) (he : e ^ 2 = 1) (p : Sphere) (v : Ambient)
    (hd : 1 + e * p.val.2 ≠ 0) (ht : Tangent p v) (hn : v ≠ 0) :
    coordinate e p v ≠ 0 := by
  intro h
  let r : ℝ := e * v.1.2 / (1 + e * p.val.2)
  have hw : v.1.1 = (r : ℂ) * p.val.1 := sub_eq_zero.mp h
  have hr : r * (1 + e * p.val.2) = e * v.1.2 := div_mul_cancel₀ _ hd
  have hs : normSq p.val.1 + p.val.2 ^ 2 = 1 := p.property
  have hv : v.1.2 = e * r * (1 + e * p.val.2) := by
    rw [mul_assoc, hr, ← mul_assoc, ← pow_two, he, one_mul]
  have hdot : r * normSq p.val.1 + p.val.2 * v.1.2 = 0 := calc
    _ = dot p.val v.1 := by
      simp only [dot, hw, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul,
        sub_zero, normSq_apply]
      ring
    _ = 0 := ht.2
  have hr0 : r = 0 := by
    apply (mul_eq_zero.mp (show r * (1 + e * p.val.2) = 0 from ?_)).resolve_right hd
    rw [hv] at hdot
    linear_combination hdot - r * hs - r * p.val.2 ^ 2 * he
  apply hn
  have hw0 : v.1.1 = 0 := by simp [hw, hr0]
  have hv0 : v.1.2 = 0 := by simp [hv, hr0]
  exact Prod.ext (Prod.ext hw0 hv0) ht.1

theorem equator_transition (z : ℂ) (hz : normSq z = 1) (w : ℂ) (t : ℝ)
    (ht : z.re * w.re + z.im * w.im = 0) :
    w + (t : ℂ) * z = - z ^ 2 * conj (w - (t : ℂ) * z) := by
  have hn : z * conj z = 1 := by simp [Complex.mul_conj, hz]
  have hr : (w * conj z).re = 0 := by simpa [mul_re, conj_re, conj_im, mul_comm] using ht
  have ha : w * conj z + conj (w * conj z) = 0 := by
    rw [add_conj, hr]
    simp
  have hw : w + z ^ 2 * conj w = 0 := by
    have h := congrArg (fun a : ℂ => z * a) ha
    simp only [mul_zero, map_mul, conj_conj] at h
    calc
      w + z ^ 2 * conj w = z * (w * conj z + conj w * z) := by
        linear_combination -(w * hn)
      _ = 0 := h
  rw [map_sub, map_mul, conj_ofReal]
  linear_combination hw - ((t : ℂ) * z) * hn

theorem continuous_log {f : ℂ → ℂ} (hc : Continuous f) (hf : ∀ z, f z ≠ 0) :
    ∃ a : ℂ → ℂ, Continuous a ∧ ∀ z, exp (a z) = f z := by
  let F : C(ℂ, {w : ℂ // w ≠ 0}) := ⟨fun z => ⟨f z, hf z⟩, hc.subtype_mk _⟩
  obtain ⟨a, ⟨_, ha⟩, _⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts F 0 (log (f 0))
      (Subtype.ext (exp_log (hf 0)))
  exact ⟨a, a.continuous, fun z => congrArg Subtype.val (congrFun ha z)⟩

theorem no_field :
    ¬ ∃ V : Sphere → Ambient, Continuous V ∧ ∀ p, Tangent p (V p) ∧ V p ≠ 0 := by
  rintro ⟨V, hV, hv⟩
  let f (e : ℝ) (he : e ^ 2 = 1) (z : ℂ) :=
    coordinate e (chart e he z) (V (chart e he z))
  have hc (e : ℝ) (he : e ^ 2 = 1) : Continuous (f e he) := by
    have hp := chart_continuous e he
    have hv' := hV.comp hp
    have hq := continuous_subtype_val.comp hp
    have hd : Continuous (fun z : ℂ => 1 + e * (chart e he z).val.2) :=
      continuous_const.add (continuous_const.mul hq.snd)
    have hn : Continuous (fun z : ℂ => e * (V (chart e he z)).1.2) :=
      continuous_const.mul hv'.fst.snd
    have hc' := Complex.continuous_ofReal.comp (hn.div hd (chart_denom e he))
    exact hv'.fst.fst.sub (hc'.mul hq.fst)
  have hf (e : ℝ) (he : e ^ 2 = 1) (z : ℂ) : f e he z ≠ 0 :=
    coordinate_ne_zero e he _ _ (chart_denom e he z) (hv _).1 (hv _).2
  obtain ⟨a, hac, ha⟩ := continuous_log (hc 1 (by norm_num)) (hf 1 (by norm_num))
  obtain ⟨b, hbc, hb⟩ := continuous_log (hc (-1) (by norm_num)) (hf (-1) (by norm_num))
  have htrans (z : ℂ) (hz : normSq z = 1) : exp (b z) = -z ^ 2 * conj (exp (a z)) := by
    rw [ha, hb]
    dsimp only [f]
    rw [chart_equator 1 _ hz, chart_equator (-1) _ hz]
    let p : Sphere := ⟨(z, 0), by simpa using hz⟩
    have ht := (hv p).1.2
    change z.re * (V p).1.1.re + z.im * (V p).1.1.im + 0 * (V p).1.2 = 0 at ht
    change coordinate (-1) p (V p) = -z ^ 2 * conj (coordinate 1 p (V p))
    have hp : p.val = (z, 0) := rfl
    simpa [coordinate, hp, sub_eq_add_neg] using
      equator_transition z hz (V p).1.1 (V p).1.2 (by simpa using ht)
  -- The transition would give a periodic logarithm of a loop that winds twice.
  let z (t : ℝ) := exp ((t : ℂ) * I)
  let g (t : ℝ) := b (z t) - (2 * ((t : ℂ) * I) + (Real.pi : ℂ) * I + conj (a (z t)))
  have hzc : Continuous z := by dsimp [z]; fun_prop
  have hgc : Continuous g := by dsimp only [g]; fun_prop
  have hg (t : ℝ) : exp (g t) = 1 := by
    have hn : normSq (z t) = 1 := by
      simp [z, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
    have hp : exp (2 * ((t : ℂ) * I)) = z t ^ 2 := by
      rw [two_mul, exp_add, pow_two]
    dsimp only [g]
    rw [exp_sub, exp_add, exp_add_pi_mul_I, hp, exp_conj, ← htrans _ hn]
    exact div_self (exp_ne_zero _)
  have hconst : ∀ x y : ℝ, g x = g y :=
    fun x y => Complex.isCoveringMap_exp.const_of_comp hgc
      (fun t s => Subtype.ext ((hg t).trans (hg s).symm)) x y
  have hz0 : z 0 = 1 := by simp [z]
  have hz1 : z (2 * Real.pi) = 1 := by simp [z, exp_two_pi_mul_I]
  have h := hconst 0 (2 * Real.pi)
  dsimp only [g] at h
  rw [hz0, hz1] at h
  have him := congrArg Complex.im h
  simp [mul_im] at him

theorem dot_self (p : Sphere) : dot p.val p.val = 1 := by
  simpa [dot, normSq_apply, pow_two] using p.property

theorem dot_sub (p a b : ℂ × ℝ) : dot p (a - b) = dot p a - dot p b := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub, Complex.sub_re, Complex.sub_im]
  ring

theorem dot_smul (p a : ℂ × ℝ) (r : ℝ) : dot p (r • a) = r * dot p a := by
  simp [dot, Complex.real_smul, mul_re, mul_im]
  ring

theorem dot_symm (a b : ℂ × ℝ) : dot a b = dot b a := by
  unfold dot
  ring

def radial (p : Sphere) : Ambient := (p.val, 0)

def last : Ambient := (0, 1)

noncomputable def projection (p : Sphere) (v : Ambient) : Ambient :=
  ((v.1 - dot p.val v.1 • p.val), 0)

theorem projection_tangent (p : Sphere) (v : Ambient) : Tangent p (projection p v) := by
  exact ⟨rfl, by simp [projection, dot_sub, dot_smul, dot_self]⟩

theorem split_vector (p : Sphere) (v : Ambient) :
    projection p v + (dot p.val v.1 • radial p + v.2 • last) = v := by
  apply Prod.ext <;> simp [projection, radial, last]

theorem normal_frame (p : Sphere) (v : Ambient) :
    ∃! c : ℝ × ℝ, Tangent p (v - (c.1 • radial p + c.2 • last)) := by
  refine ⟨(dot p.val v.1, v.2), ?_, ?_⟩
  · have h : v - (dot p.val v.1 • radial p + v.2 • last) = projection p v := by
      exact (eq_sub_iff_add_eq.mpr (split_vector p v)).symm
    change Tangent p (v - (dot p.val v.1 • radial p + v.2 • last))
    rw [h]
    exact projection_tangent p v
  · intro c hc
    apply Prod.ext
    · have h := hc.2
      simp [radial, last, dot_sub, dot_smul, dot_self] at h
      linarith
    · have h := hc.1
      simp [radial, last] at h
      linarith

theorem tangent_nonzero (p : Sphere) : ∃ v : Ambient, Tangent p v ∧ v ≠ 0 := by
  by_cases hz : p.val.1 = 0
  · refine ⟨((1, 0), 0), ⟨rfl, by simp [dot, hz]⟩, ?_⟩
    simp
  · refine ⟨((I * p.val.1, 0), 0), ⟨rfl, ?_⟩, ?_⟩
    · simp [dot, mul_re, mul_im]
      ring
    · simp [hz, I_ne_zero]

noncomputable def fromOne :
    (Ambient [⋀^Fin 1]→L[ℝ] ℝ) ≃ₗᵢ[ℝ] (Ambient →L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Ambient) (F := ℝ) (0 : Fin 1)).symm

noncomputable def curried (σ : TwoForm) : Ambient →L[ℝ] Ambient →L[ℝ] ℝ :=
  fromOne.toContinuousLinearEquiv.toContinuousLinearMap.comp σ.curryLeft

theorem curried_apply (σ : TwoForm) (u v : Ambient) :
    curried σ u v = pairing σ u v := by
  have h := congrArg (fun a : Ambient [⋀^Fin 1]→L[ℝ] ℝ => a ![v])
    (fromOne.symm_apply_apply (σ.curryLeft u))
  exact h

theorem pair_skew (σ : TwoForm) (u v : Ambient) : pairing σ u v = -pairing σ v u := by
  have h : (![v, u] : Fin 2 → Ambient) ∘ Equiv.swap 0 1 = ![u, v] := by
    funext i
    fin_cases i <;> simp
  rw [pairing, pairing, ← h]
  exact σ.toAlternatingMap.map_swap ![v, u] Fin.zero_ne_one

theorem pair_self (σ : TwoForm) (v : Ambient) : pairing σ v v = 0 := by
  have h := pair_skew σ v v
  linarith

theorem pair_continuous (u v : Ambient) : Continuous (fun σ : TwoForm => pairing σ u v) := by
  exact continuous_eval_const (![u, v] : Fin 2 → Ambient)

noncomputable def firstCoord : Ambient →L[ℝ] ℝ :=
  reCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℂ × ℝ) ℝ))

noncomputable def secondCoord : Ambient →L[ℝ] ℝ :=
  imCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℂ × ℝ) ℝ))

noncomputable def thirdCoord : Ambient →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℂ ℝ).comp (ContinuousLinearMap.fst ℝ (ℂ × ℝ) ℝ)

noncomputable def fourthCoord : Ambient →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (ℂ × ℝ) ℝ

noncomputable def productPair (l m : Ambient →L[ℝ] ℝ) : Ambient →L[ℝ] Ambient →L[ℝ] ℝ :=
  (ContinuousLinearMap.smulRightL ℝ Ambient (Ambient →L[ℝ] ℝ)).flip m l

noncomputable def standardForm : TwoForm :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (fromOne.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (productPair firstCoord secondCoord + productPair thirdCoord fourthCoord))

theorem standardForm_apply (u v : Ambient) : pairing standardForm u v =
    u.1.1.re * v.1.1.im + u.1.2 * v.2 - (v.1.1.re * u.1.1.im + v.1.2 * u.2) := by
  have h : Fin.removeNth (1 : Fin 2) (![u, v] : Fin 2 → Ambient) 0 = u := rfl
  simp [pairing, standardForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_two, fromOne, productPair, firstCoord, secondCoord, thirdCoord, fourthCoord,
    sub_eq_add_neg, h]
  ring

theorem standardForm_nondegenerate : Nondegenerate standardForm := by
  intro u h
  have h1 := h ((I, 0), 0)
  have h2 := h ((1, 0), 0)
  have h3 := h last
  have h4 := h ((0, 1), 0)
  simp [standardForm_apply, last] at h1 h2 h3 h4
  exact Prod.ext (Prod.ext (Complex.ext (by simpa using h1) (by simpa using h2)) h3) h4

theorem ambient_symplectic :
    ∃ σ : Ambient → TwoForm,
      ContDiff ℝ ∞ σ ∧ (∀ x, extDeriv σ x = 0) ∧ ∀ x, Nondegenerate (σ x) := by
  refine ⟨fun _ => standardForm, contDiff_const, ?_, fun _ => standardForm_nondegenerate⟩
  intro x
  simp [extDeriv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]

noncomputable def representingVector (σ : TwoForm) : Ambient :=
  ((⟨pairing σ last ((1, 0), 0), pairing σ last ((I, 0), 0)⟩,
    pairing σ last ((0, 1), 0)), 0)

theorem representingVector_continuous : Continuous representingVector := by
  have hc : Continuous (fun σ : TwoForm =>
      (⟨pairing σ last ((1, 0), 0), pairing σ last ((I, 0), 0)⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((pair_continuous last ((1, 0), 0)).prodMk (pair_continuous last ((I, 0), 0)))
  exact (hc.prodMk (pair_continuous last ((0, 1), 0))).prodMk continuous_const

theorem represents (σ : TwoForm) (v : Ambient) :
    pairing σ last v = dot (representingVector σ).1 v.1 := by
  have hv : v = v.1.1.re • (((1, 0), 0) : Ambient) +
      v.1.1.im • (((I, 0), 0) : Ambient) + v.1.2 • (((0, 1), 0) : Ambient) +
      v.2 • last := by
    apply Prod.ext
    · apply Prod.ext
      · apply Complex.ext <;> simp [last]
      · simp [last]
    · simp [last]
  conv_lhs => rw [hv]
  simp only [← curried_apply, map_add, map_smul, smul_eq_mul]
  simp only [curried_apply, pair_self, mul_zero, add_zero, dot, representingVector]
  ring

theorem last_ne_zero : last ≠ 0 := by simp [last]

theorem projection_ne_zero (p : Sphere) (σ : TwoForm) (hn : Nondegenerate σ)
    (hi : ∀ u v, Tangent p u → Tangent p v → pairing σ u v = 0) :
    projection p (representingVector σ) ≠ 0 := by
  intro hp
  have hv : (representingVector σ).1 = dot p.val (representingVector σ).1 • p.val :=
    sub_eq_zero.mp (congrArg Prod.fst hp)
  have hlt (u : Ambient) (hu : Tangent p u) : pairing σ last u = 0 := by
    rw [represents, hv, dot_symm, dot_smul, dot_symm u.1 p.val, hu.2, mul_zero]
  -- If the projected vector vanishes, the fourth normal pairs only with the radial normal.
  have hlr : pairing σ last (radial p) ≠ 0 := by
    intro hz
    apply last_ne_zero
    apply hn last
    intro v
    have vs := split_vector p v
    rw [← vs]
    simp only [← curried_apply, map_add, map_smul, smul_eq_mul]
    simp [curried_apply, hlt _ (projection_tangent p v), hz, pair_self]
  obtain ⟨u, hu, hnu⟩ := tangent_nonzero p
  let r := pairing σ u (radial p) / pairing σ last (radial p)
  let w := u - r • last
  have hw (v : Ambient) : pairing σ w v = 0 := by
    have he : pairing σ w v = pairing σ u v - r * pairing σ last v := by
      simp [w, ← curried_apply, map_sub, map_smul]
    rw [he, ← split_vector p v]
    simp only [← curried_apply, map_add, map_smul, smul_eq_mul]
    simp only [curried_apply, hi u _ hu (projection_tangent p v),
      hlt _ (projection_tangent p v), pair_self, mul_zero, add_zero, zero_add]
    have hu_last : pairing σ u last = 0 := by rw [pair_skew, hlt u hu, neg_zero]
    rw [hu_last, mul_zero, add_zero]
    have hr : r * pairing σ last (radial p) = pairing σ u (radial p) :=
      div_mul_cancel₀ _ hlr
    linear_combination -(dot p.val v.1) * hr
  have hw0 := hn w hw
  have hr0 : r = 0 := by
    have h := congrArg Prod.snd hw0
    change u.2 - r * 1 = 0 at h
    rw [hu.1] at h
    linarith
  exact hnu (by simpa [w, hr0] using hw0)

theorem no_isotropic_form :
    ¬ ∃ σ : Sphere → TwoForm,
      Continuous σ ∧ (∀ p, Nondegenerate (σ p)) ∧
        ∀ p u v, Tangent p u → Tangent p v → pairing (σ p) u v = 0 := by
  rintro ⟨σ, hc, hn, hi⟩
  let W : Sphere → Ambient := fun p => representingVector (σ p)
  let V (p : Sphere) := projection p (W p)
  have hW : Continuous W := representingVector_continuous.comp hc
  have hp : Continuous (Subtype.val : Sphere → ℂ × ℝ) := continuous_subtype_val
  have hd : Continuous (fun p : Sphere => dot p.val (W p).1) :=
    ((Complex.continuous_re.comp hp.fst).mul (Complex.continuous_re.comp hW.fst.fst)).add
      ((Complex.continuous_im.comp hp.fst).mul (Complex.continuous_im.comp hW.fst.fst)) |>.add
      (hp.snd.mul hW.fst.snd)
  have hV : Continuous V := (hW.fst.sub (hd.smul hp)).prodMk continuous_const
  exact no_field ⟨V, hV, fun p => ⟨projection_tangent p _, projection_ne_zero p _ (hn p) (hi p)⟩⟩

end OMA.P_mo_446459

theorem OMA.solution : type_of% @OMA.S_mo_446459.main :=
  ⟨OMA.P_mo_446459.ambient_symplectic, OMA.P_mo_446459.normal_frame,
    OMA.P_mo_446459.no_field, OMA.P_mo_446459.no_isotropic_form⟩
