import OMAStatements.S_mo_178695

open OMA.S_mo_178695

namespace OMA.P_mo_178695

section CStarHelpers

variable {D : Type*} [NonUnitalCStarAlgebra D]

lemma exists_selfAdjoint_two_smul_sub_mul_self
    [PartialOrder D] [StarOrderedRing D]
    {u : D} (hu : 0 ≤ u) (hnorm : ‖u‖ ≤ 1) :
    ∃ b : D, IsSelfAdjoint b ∧ (2 : ℝ) • b - b * b = u := by
  let f : ℝ → ℝ := fun t => 1 - Real.sqrt (1 - t)
  have hf_cont : Continuous f :=
    continuous_const.sub (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))
  have hf0 : f 0 = 0 := by simp [f]
  refine ⟨cfcₙ f u, IsSelfAdjoint.cfcₙ, ?_⟩
  have h1 : (2 : ℝ) • cfcₙ f u = cfcₙ (fun t => (2 : ℝ) * f t) u := by
    rw [← cfcₙ_smul (R := ℝ) (2 : ℝ) f u]
    rfl
  have h2 : cfcₙ f u * cfcₙ f u = cfcₙ (fun t => f t * f t) u := by
    rw [← cfcₙ_mul (R := ℝ) f f u]
  have h3 : (2 : ℝ) • cfcₙ f u - cfcₙ f u * cfcₙ f u =
      cfcₙ (fun t => (2 : ℝ) * f t - f t * f t) u := by
    rw [h1, h2, ← cfcₙ_sub (R := ℝ) (fun t => (2 : ℝ) * f t) (fun t => f t * f t) u]
  rw [h3]
  have hcongr : Set.EqOn (fun t => (2 : ℝ) * f t - f t * f t) id (quasispectrum ℝ u) := by
    intro t ht
    have ht_le : t ≤ 1 := by
      have hspec : t ∈ spectrum ℝ (Unitization.inr (R := ℂ) u) := by
        rwa [← Unitization.quasispectrum_eq_spectrum_inr' ℝ ℂ u]
      have htn : ‖t‖ ≤ ‖(Unitization.inr (R := ℂ) u)‖ := spectrum.norm_le_norm_of_mem hspec
      rw [Unitization.norm_inr] at htn
      exact (le_abs_self t).trans (htn.trans hnorm)
    have hsq : Real.sqrt (1 - t) * Real.sqrt (1 - t) = 1 - t :=
      Real.mul_self_sqrt (sub_nonneg.mpr ht_le)
    simp only [f, id]
    nlinarith [hsq]
  rw [cfcₙ_congr hcongr, cfcₙ_id ℝ u (IsSelfAdjoint.of_nonneg hu)]

lemma eq_zero_of_mul_star_self_eq_zero {d : D} (h : d * star d = 0) : d = 0 := by
  have h1 : ‖d * star d‖ = 0 := by rw [h, norm_zero]
  rw [CStarRing.norm_self_mul_star] at h1
  exact norm_eq_zero.mp (mul_self_eq_zero.mp h1)

lemma eq_zero_of_star_mul_self_eq_zero {d : D} (h : star d * d = 0) : d = 0 := by
  have h1 : ‖star d * d‖ = 0 := by rw [h, norm_zero]
  rw [CStarRing.norm_star_mul_self] at h1
  exact norm_eq_zero.mp (mul_self_eq_zero.mp h1)

end CStarHelpers

section PairingHelpers

variable {D E : Type*} [NonUnitalCStarAlgebra D] [AddCommGroup E] [Module ℂ E]

lemma pairing_add_right {act : D → E → E} {p : E → E → D}
    (hp : IsLeftCStarPairing act p) (x y z : E) :
    p x (y + z) = p x y + p x z := by
  have h := congrArg star (hp.2.1 y z x)
  simpa [hp.1] using h

lemma pairing_smul_right {act : D → E → E} {p : E → E → D}
    (hp : IsLeftCStarPairing act p) (c : ℂ) (x y : E) :
    p x (c • y) = star c • p x y := by
  have h := congrArg star (hp.2.2.1 c y x)
  simpa [hp.1] using h

lemma pairing_zero_left {act : D → E → E} {p : E → E → D}
    (hp : IsLeftCStarPairing act p) (y : E) : p 0 y = 0 := by
  have h := hp.2.2.1 0 0 y
  simpa using h

lemma pairing_zero_right {act : D → E → E} {p : E → E → D}
    (hp : IsLeftCStarPairing act p) (x : E) : p x 0 = 0 := by
  have h := congrArg star (pairing_zero_left hp x)
  simpa [hp.1] using h

lemma pairing_neg_left {act : D → E → E} {p : E → E → D}
    (hp : IsLeftCStarPairing act p) (x y : E) : p (-x) y = -p x y := by
  have h := hp.2.2.1 (-1) x y
  simpa using h

lemma pairing_neg_right {act : D → E → E} {p : E → E → D}
    (hp : IsLeftCStarPairing act p) (x y : E) : p x (-y) = -p x y := by
  have h := pairing_smul_right hp (-1) x y
  simpa using h

lemma pairing_sub_left {act : D → E → E} {p : E → E → D}
    (hp : IsLeftCStarPairing act p) (x y z : E) : p (x - y) z = p x z - p y z := by
  rw [sub_eq_add_neg, hp.2.1, pairing_neg_left hp, ← sub_eq_add_neg]

lemma pairing_sub_right {act : D → E → E} {p : E → E → D}
    (hp : IsLeftCStarPairing act p) (x y z : E) : p x (y - z) = p x y - p x z := by
  rw [sub_eq_add_neg, pairing_add_right hp, pairing_neg_right hp, ← sub_eq_add_neg]

lemma pairing_real_smul_left {act : D → E → E} {p : E → E → D}
    (hp : IsLeftCStarPairing act p) (r : ℝ) (x y : E) :
    p (r • x) y = r • p x y := by
  have h1 : (r : ℝ) • x = (r : ℂ) • x := by rw [Complex.coe_smul]
  have h2 : (r : ℝ) • p x y = (r : ℂ) • p x y := by rw [Complex.coe_smul]
  rw [h1, h2, hp.2.2.1]

lemma pairing_real_smul_right {act : D → E → E} {p : E → E → D}
    (hp : IsLeftCStarPairing act p) (r : ℝ) (x y : E) :
    p x (r • y) = r • p x y := by
  have h1 : (r : ℝ) • y = (r : ℂ) • y := by rw [Complex.coe_smul]
  have h2 : (r : ℝ) • p x y = (r : ℂ) • p x y := by rw [Complex.coe_smul]
  rw [h1, h2, pairing_smul_right hp, Complex.star_def, Complex.conj_ofReal]

lemma pairing_act_right {act : D → E → E} {p : E → E → D}
    (hp : IsLeftCStarPairing act p) (d : D) (x y : E) :
    p x (act d y) = p x y * star d := by
  have h := congrArg star (hp.2.2.2.1 d y x)
  simpa [hp.1] using h

lemma pairing_self_nonneg [PartialOrder D] [StarOrderedRing D]
    {act : D → E → E} {p : E → E → D}
    (hp : IsLeftCStarPairing act p) (x : E) : 0 ≤ p x x := by
  obtain ⟨d, hd⟩ := hp.2.2.2.2.1 x
  rw [hd]
  exact star_mul_self_nonneg d

lemma pairing_self_isSelfAdjoint {act : D → E → E} {p : E → E → D}
    (hp : IsLeftCStarPairing act p) (x : E) : IsSelfAdjoint (p x x) :=
  hp.1 x x

lemma eq_of_pairing_left_eq {act : D → E → E} {p : E → E → D}
    (hp : IsLeftCStarPairing act p) {u v : E} (h : ∀ y, p u y = p v y) : u = v := by
  apply sub_eq_zero.mp
  apply hp.2.2.2.2.2
  rw [pairing_sub_left hp, h, sub_self]

lemma eq_of_pairing_right_eq {act : D → E → E} {p : E → E → D}
    (hp : IsLeftCStarPairing act p) {u v : E} (h : ∀ x, p x u = p x v) : u = v := by
  apply sub_eq_zero.mp
  apply hp.2.2.2.2.2
  rw [pairing_sub_right hp, h, sub_self]

lemma norm_pairing_act_le_of_adj {C : Type*} [NonUnitalCStarAlgebra C]
    {act_D : D → E → E} {p : E → E → D}
    (hp : IsLeftCStarPairing act_D p)
    (act_C : C →ₙₐ[ℂ] Module.End ℂ E)
    (hadj : ∀ c x y, p (act_C c x) y = p x (act_C (star c) y))
    (c : C) (x : E) :
    ‖p (act_C c x) (act_C c x)‖ ≤ ‖c‖ ^ 2 * ‖p x x‖ := by
  letI : PartialOrder D := CStarAlgebra.spectralOrder D
  letI : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D
  letI : PartialOrder C := CStarAlgebra.spectralOrder C
  letI : StarOrderedRing C := CStarAlgebra.spectralOrderedRing C
  by_cases hc : c = 0
  · simp [hc, pairing_zero_left hp]
  · have hc_pos : 0 < ‖c‖ ^ 2 := by positivity
    let u : C := (‖c‖ ^ 2)⁻¹ • (star c * c)
    have hu_nonneg : 0 ≤ u := smul_nonneg (by positivity) (star_mul_self_nonneg c)
    have hu_norm : ‖u‖ ≤ 1 := by
      simp only [u, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (‖c‖ ^ 2)⁻¹),
        CStarRing.norm_star_mul_self, ← sq]
      rw [inv_mul_cancel₀ hc_pos.ne']
    obtain ⟨b, hb_sa, hb_eq⟩ := exists_selfAdjoint_two_smul_sub_mul_self hu_nonneg hu_norm
    have hnonneg : 0 ≤ p (x - act_C b x) (x - act_C b x) := pairing_self_nonneg hp _
    have hexpand : p (x - act_C b x) (x - act_C b x) =
        p x x - (‖c‖ ^ 2)⁻¹ • p (act_C c x) (act_C c x) := by
      rw [pairing_sub_left hp, pairing_sub_right hp, pairing_sub_right hp]
      have h1 : p (act_C b x) x = p x (act_C b x) := by
        rw [hadj, hb_sa.star_eq]
      have h2 : p (act_C b x) (act_C b x) = p x (act_C (b * b) x) := by
        rw [hadj, hb_sa.star_eq, map_mul]; rfl
      have h3 : p x (act_C u x) = (‖c‖ ^ 2)⁻¹ • p (act_C c x) (act_C c x) := by
        simp only [u]
        have hsmul : act_C ((‖c‖ ^ 2)⁻¹ • (star c * c)) x =
            (‖c‖ ^ 2)⁻¹ • act_C (star c * c) x := by
          have : ((‖c‖ ^ 2)⁻¹ : ℝ) • (star c * c) = (((‖c‖ ^ 2)⁻¹ : ℝ) : ℂ) • (star c * c) := by
            rw [Complex.coe_smul]
          rw [this, map_smul, LinearMap.smul_apply, ← Complex.coe_smul]
        rw [hsmul, pairing_real_smul_right hp, map_mul, Module.End.mul_apply, ← hadj]
      have h4 : p x (act_C ((2 : ℝ) • b - b * b) x) =
          (2 : ℝ) • p x (act_C b x) - p x (act_C (b * b) x) := by
        have hsub : act_C ((2 : ℝ) • b - b * b) x =
            (2 : ℝ) • act_C b x - act_C (b * b) x := by
          have : (2 : ℝ) • b = ((2 : ℝ) : ℂ) • b := by rw [Complex.coe_smul]
          rw [map_sub, LinearMap.sub_apply, this, map_smul, LinearMap.smul_apply, ← Complex.coe_smul]
        rw [hsub, pairing_sub_right hp, pairing_real_smul_right hp]
      rw [← hb_eq] at h3
      rw [h1, h2, ← h3, h4, two_smul]
      abel
    rw [hexpand, sub_nonneg] at hnonneg
    have hle := CStarAlgebra.norm_le_norm_of_nonneg_of_le
      (smul_nonneg (by positivity) (pairing_self_nonneg hp (act_C c x))) hnonneg
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle
    calc ‖p (act_C c x) (act_C c x)‖
        = ‖c‖ ^ 2 * ((‖c‖ ^ 2)⁻¹ * ‖p (act_C c x) (act_C c x)‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
      _ ≤ ‖c‖ ^ 2 * ‖p x x‖ := by gcongr

lemma norm_pairing_op_act_le_of_adj {C : Type*} [NonUnitalCStarAlgebra C]
    {act_D : D → E → E} {p : E → E → D}
    (hp : IsLeftCStarPairing act_D p)
    (act_C : MulOpposite C →ₙₐ[ℂ] Module.End ℂ E)
    (hadj : ∀ c x y, p (act_C (MulOpposite.op c) x) y = p x (act_C (MulOpposite.op (star c)) y))
    (c : C) (x : E) :
    ‖p (act_C (MulOpposite.op c) x) (act_C (MulOpposite.op c) x)‖ ≤ ‖c‖ ^ 2 * ‖p x x‖ := by
  letI : PartialOrder D := CStarAlgebra.spectralOrder D
  letI : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D
  letI : PartialOrder C := CStarAlgebra.spectralOrder C
  letI : StarOrderedRing C := CStarAlgebra.spectralOrderedRing C
  by_cases hc : c = 0
  · simp [hc, pairing_zero_left hp]
  · have hc_pos : 0 < ‖c‖ ^ 2 := by positivity
    let u : C := (‖c‖ ^ 2)⁻¹ • (c * star c)
    have hu_nonneg : 0 ≤ u := smul_nonneg (by positivity) (mul_star_self_nonneg c)
    have hu_norm : ‖u‖ ≤ 1 := by
      simp only [u, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (‖c‖ ^ 2)⁻¹),
        CStarRing.norm_self_mul_star, ← sq]
      rw [inv_mul_cancel₀ hc_pos.ne']
    obtain ⟨b, hb_sa, hb_eq⟩ := exists_selfAdjoint_two_smul_sub_mul_self hu_nonneg hu_norm
    have hnonneg : 0 ≤ p (x - act_C (MulOpposite.op b) x) (x - act_C (MulOpposite.op b) x) :=
      pairing_self_nonneg hp _
    have hexpand : p (x - act_C (MulOpposite.op b) x) (x - act_C (MulOpposite.op b) x) =
        p x x - (‖c‖ ^ 2)⁻¹ • p (act_C (MulOpposite.op c) x) (act_C (MulOpposite.op c) x) := by
      rw [pairing_sub_left hp, pairing_sub_right hp, pairing_sub_right hp]
      have h1 : p (act_C (MulOpposite.op b) x) x = p x (act_C (MulOpposite.op b) x) := by
        rw [hadj, hb_sa.star_eq]
      have h2 : p (act_C (MulOpposite.op b) x) (act_C (MulOpposite.op b) x) =
          p x (act_C (MulOpposite.op (b * b)) x) := by
        rw [hadj, hb_sa.star_eq, MulOpposite.op_mul, map_mul]; rfl
      have h3 : p x (act_C (MulOpposite.op u) x) =
          (‖c‖ ^ 2)⁻¹ • p (act_C (MulOpposite.op c) x) (act_C (MulOpposite.op c) x) := by
        simp only [u]
        have hsmul : act_C (MulOpposite.op ((‖c‖ ^ 2)⁻¹ • (c * star c))) x =
            (‖c‖ ^ 2)⁻¹ • act_C (MulOpposite.op (c * star c)) x := by
          have : ((‖c‖ ^ 2)⁻¹ : ℝ) • (c * star c) = (((‖c‖ ^ 2)⁻¹ : ℝ) : ℂ) • (c * star c) := by
            rw [Complex.coe_smul]
          rw [this, MulOpposite.op_smul, map_smul, LinearMap.smul_apply, ← Complex.coe_smul]
        rw [hsmul, pairing_real_smul_right hp, MulOpposite.op_mul, map_mul, Module.End.mul_apply,
          ← hadj]
      have h4 : p x (act_C (MulOpposite.op ((2 : ℝ) • b - b * b)) x) =
          (2 : ℝ) • p x (act_C (MulOpposite.op b) x) - p x (act_C (MulOpposite.op (b * b)) x) := by
        have hsub : act_C (MulOpposite.op ((2 : ℝ) • b - b * b)) x =
            (2 : ℝ) • act_C (MulOpposite.op b) x - act_C (MulOpposite.op (b * b)) x := by
          have : (2 : ℝ) • b = ((2 : ℝ) : ℂ) • b := by rw [Complex.coe_smul]
          rw [MulOpposite.op_sub, map_sub, LinearMap.sub_apply, this, MulOpposite.op_smul,
            map_smul, LinearMap.smul_apply, ← Complex.coe_smul]
        rw [hsub, pairing_sub_right hp, pairing_real_smul_right hp]
      rw [← hb_eq] at h3
      rw [h1, h2, ← h3, h4, two_smul]
      abel
    rw [hexpand, sub_nonneg] at hnonneg
    have hle := CStarAlgebra.norm_le_norm_of_nonneg_of_le
      (smul_nonneg (by positivity) (pairing_self_nonneg hp (act_C (MulOpposite.op c) x))) hnonneg
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle
    calc ‖p (act_C (MulOpposite.op c) x) (act_C (MulOpposite.op c) x)‖
        = ‖c‖ ^ 2 * ((‖c‖ ^ 2)⁻¹ * ‖p (act_C (MulOpposite.op c) x) (act_C (MulOpposite.op c) x)‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
      _ ≤ ‖c‖ ^ 2 * ‖p x x‖ := by gcongr

end PairingHelpers

section RightPairingHelpers

variable {A E : Type*} [NonUnitalCStarAlgebra A] [AddCommGroup E] [Module ℂ E]

lemma R_star {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x))) (x y : E) :
    star (R x y) = R y x := by
  have h := hR.1 y x
  rw [← MulOpposite.op_star] at h
  exact MulOpposite.op_injective h

lemma R_add_right {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x))) (x y z : E) :
    R x (y + z) = R x y + R x z := by
  have h := hR.2.1 y z x
  rw [← MulOpposite.op_add] at h
  exact MulOpposite.op_injective h

lemma R_add_left {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x))) (x y z : E) :
    R (x + y) z = R x z + R y z := by
  have h := congrArg star (R_add_right hR z x y)
  simpa [R_star hR] using h

lemma R_smul_right {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x))) (c : ℂ) (x y : E) :
    R x (c • y) = c • R x y := by
  have h := hR.2.2.1 c y x
  rw [← MulOpposite.op_smul] at h
  exact MulOpposite.op_injective h

lemma R_smul_left {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x))) (c : ℂ) (x y : E) :
    R (c • x) y = star c • R x y := by
  have h := congrArg star (R_smul_right hR c y x)
  simpa [R_star hR] using h

lemma R_real_smul_right {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x))) (r : ℝ) (x y : E) :
    R x (r • y) = r • R x y := by
  have h1 : r • y = (r : ℂ) • y := by rw [Complex.coe_smul]
  have h2 : r • R x y = (r : ℂ) • R x y := by rw [Complex.coe_smul]
  rw [h1, h2, R_smul_right hR]

lemma R_real_smul_left {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x))) (r : ℝ) (x y : E) :
    R (r • x) y = r • R x y := by
  have h1 : r • x = (r : ℂ) • x := by rw [Complex.coe_smul]
  have h2 : r • R x y = (r : ℂ) • R x y := by rw [Complex.coe_smul]
  rw [h1, h2, R_smul_left hR, Complex.star_def, Complex.conj_ofReal]

lemma R_zero_right {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x))) (x : E) : R x 0 = 0 := by
  simpa using R_smul_right hR 0 x 0

lemma R_zero_left {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x))) (y : E) : R 0 y = 0 := by
  simpa using R_smul_left hR 0 0 y

lemma R_sub_right {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x))) (x y z : E) :
    R x (y - z) = R x y - R x z := by
  rw [sub_eq_add_neg, R_add_right hR]
  have : R x (-z) = -R x z := by simpa using R_smul_right hR (-1) x z
  rw [this, ← sub_eq_add_neg]

lemma R_sub_left {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x))) (x y z : E) :
    R (x - y) z = R x z - R y z := by
  rw [sub_eq_add_neg, R_add_left hR]
  have : R (-y) z = -R y z := by simpa using R_smul_left hR (-1) y z
  rw [this, ← sub_eq_add_neg]

lemma R_ra_right {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x))) (a : A) (x y : E) :
    R x (ra (MulOpposite.op a) y) = R x y * a := by
  have h := hR.2.2.2.1 (MulOpposite.op a) y x
  rw [← MulOpposite.op_mul] at h
  exact MulOpposite.op_injective h

lemma R_ra_left {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x))) (a : A) (x y : E) :
    R (ra (MulOpposite.op a) x) y = star a * R x y := by
  have h := congrArg star (R_ra_right hR a y x)
  simpa [R_star hR] using h

lemma R_self_nonneg [PartialOrder A] [StarOrderedRing A]
    {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x))) (x : E) :
    0 ≤ R x x := by
  obtain ⟨d, hd⟩ := hR.2.2.2.2.1 x
  dsimp only at hd
  have h1 : R x x = d.unop * star d.unop := by
    have : MulOpposite.op (R x x) = MulOpposite.op (d.unop * star d.unop) := by
      rw [hd, MulOpposite.op_mul, MulOpposite.op_star, MulOpposite.op_unop]
    exact MulOpposite.op_injective this
  rw [h1]
  exact mul_star_self_nonneg d.unop

lemma R_self_eq_zero_iff {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x))) (x : E) :
    R x x = 0 ↔ x = 0 := by
  refine ⟨fun h => hR.2.2.2.2.2 x (by simp [h]), fun h => by rw [h, R_zero_left hR]⟩

lemma eq_of_R_right_eq {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x)))
    {u v : E} (h : ∀ x, R x u = R x v) : u = v := by
  apply sub_eq_zero.mp
  apply (R_self_eq_zero_iff hR _).mp
  rw [R_sub_right hR, h, sub_self]

lemma norm_R_act_le_of_adj {B : Type*} [NonUnitalCStarAlgebra B]
    {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x)))
    (l : B →ₙₐ[ℂ] Module.End ℂ E)
    (hadj : ∀ b x y, R (l b x) y = R x (l (star b) y))
    (b : B) (x : E) :
    ‖R (l b x) (l b x)‖ ≤ ‖b‖ ^ 2 * ‖R x x‖ := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  letI : PartialOrder B := CStarAlgebra.spectralOrder B
  letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  by_cases hb : b = 0
  · simp [hb, R_zero_left hR]
  · have hb_pos : 0 < ‖b‖ ^ 2 := by positivity
    let u : B := (‖b‖ ^ 2)⁻¹ • (star b * b)
    have hu_nonneg : 0 ≤ u := smul_nonneg (by positivity) (star_mul_self_nonneg b)
    have hu_norm : ‖u‖ ≤ 1 := by
      simp only [u, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (‖b‖ ^ 2)⁻¹),
        CStarRing.norm_star_mul_self, ← sq]
      rw [inv_mul_cancel₀ hb_pos.ne']
    obtain ⟨c, hc_sa, hc_eq⟩ := exists_selfAdjoint_two_smul_sub_mul_self hu_nonneg hu_norm
    have hnonneg : 0 ≤ R (x - l c x) (x - l c x) := R_self_nonneg hR _
    have hexpand : R (x - l c x) (x - l c x) =
        R x x - (‖b‖ ^ 2)⁻¹ • R (l b x) (l b x) := by
      rw [R_sub_left hR, R_sub_right hR, R_sub_right hR]
      have h1 : R (l c x) x = R x (l c x) := by rw [hadj, hc_sa.star_eq]
      have h2 : R (l c x) (l c x) = R x (l (c * c) x) := by
        rw [hadj, hc_sa.star_eq, map_mul]; rfl
      have h3 : R x (l u x) = (‖b‖ ^ 2)⁻¹ • R (l b x) (l b x) := by
        simp only [u]
        have hsmul : l ((‖b‖ ^ 2)⁻¹ • (star b * b)) x = (‖b‖ ^ 2)⁻¹ • l (star b * b) x := by
          have : ((‖b‖ ^ 2)⁻¹ : ℝ) • (star b * b) = (((‖b‖ ^ 2)⁻¹ : ℝ) : ℂ) • (star b * b) := by
            rw [Complex.coe_smul]
          rw [this, map_smul, LinearMap.smul_apply, ← Complex.coe_smul]
        rw [hsmul, R_real_smul_right hR, map_mul, Module.End.mul_apply, ← hadj]
      have h4 : R x (l ((2 : ℝ) • c - c * c) x) =
          (2 : ℝ) • R x (l c x) - R x (l (c * c) x) := by
        have hsub : l ((2 : ℝ) • c - c * c) x = (2 : ℝ) • l c x - l (c * c) x := by
          have : (2 : ℝ) • c = ((2 : ℝ) : ℂ) • c := by rw [Complex.coe_smul]
          rw [map_sub, LinearMap.sub_apply, this, map_smul, LinearMap.smul_apply, ← Complex.coe_smul]
        rw [hsub, R_sub_right hR, R_real_smul_right hR]
      rw [← hc_eq] at h3
      rw [h1, h2, ← h3, h4, two_smul]
      abel
    rw [hexpand, sub_nonneg] at hnonneg
    have hle := CStarAlgebra.norm_le_norm_of_nonneg_of_le
      (smul_nonneg (by positivity) (R_self_nonneg hR (l b x))) hnonneg
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle
    calc ‖R (l b x) (l b x)‖
        = ‖b‖ ^ 2 * ((‖b‖ ^ 2)⁻¹ * ‖R (l b x) (l b x)‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hb_pos.ne', one_mul]
      _ ≤ ‖b‖ ^ 2 * ‖R x x‖ := by gcongr

end RightPairingHelpers

section Part1

variable {A B E : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [AddCommGroup E] [Module ℂ E]

lemma L_ra_adj
    (l : B →ₙₐ[ℂ] Module.End ℂ E) (r : MulOpposite A →ₙₐ[ℂ] Module.End ℂ E)
    (L : E → E → B) (R : E → E → A)
    (hL : IsLeftCStarPairing (fun b x => l b x) L)
    (hR : IsLeftCStarPairing (fun a x => r a x) (fun x y => MulOpposite.op (R y x)))
    (hEx : Exchange (fun b x => l b x) (fun a x => r a x) L R)
    (a : A) (x y : E) :
    L (r (MulOpposite.op a) x) y = L x (r (MulOpposite.op (star a)) y) := by
  have hEx' : ∀ x y z : E, l (L x y) z = r (MulOpposite.op (R y z)) x := hEx
  let b0 : B := L (r (MulOpposite.op a) x) y - L x (r (MulOpposite.op (star a)) y)
  have hl0 : ∀ z : E, l b0 z = 0 := by
    intro z
    simp only [b0, map_sub, LinearMap.sub_apply]
    rw [hEx' (r (MulOpposite.op a) x) y z, hEx' x (r (MulOpposite.op (star a)) y) z]
    rw [R_ra_left hR, star_star]
    have : r (MulOpposite.op (R y z)) (r (MulOpposite.op a) x) =
        r (MulOpposite.op (a * R y z)) x := by
      rw [MulOpposite.op_mul, map_mul]; rfl
    rw [this, sub_self]
  have hmul0 : ∀ z w : E, b0 * L z w = 0 := by
    intro z w
    have h1 : L (l b0 z) w = b0 * L z w := hL.2.2.2.1 b0 z w
    rw [hl0 z, pairing_zero_left hL] at h1
    exact h1.symm
  have hstar : b0 * star b0 = 0 := by
    have hs : star b0 = L y (r (MulOpposite.op a) x) - L (r (MulOpposite.op (star a)) y) x := by
      simp only [b0, star_sub, hL.1]
    rw [hs, mul_sub, hmul0, hmul0, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_mul_star_self_eq_zero hstar)

lemma R_lb_adj
    (l : B →ₙₐ[ℂ] Module.End ℂ E) (r : MulOpposite A →ₙₐ[ℂ] Module.End ℂ E)
    (L : E → E → B) (R : E → E → A)
    (hL : IsLeftCStarPairing (fun b x => l b x) L)
    (hR : IsLeftCStarPairing (fun a x => r a x) (fun x y => MulOpposite.op (R y x)))
    (hEx : Exchange (fun b x => l b x) (fun a x => r a x) L R)
    (b : B) (x y : E) :
    R (l b x) y = R x (l (star b) y) := by
  have hEx' : ∀ x y z : E, l (L x y) z = r (MulOpposite.op (R y z)) x := hEx
  let a0 : A := R (l b x) y - R x (l (star b) y)
  have hr0 : ∀ z : E, r (MulOpposite.op a0) z = 0 := by
    intro z
    simp only [a0, MulOpposite.op_sub, map_sub, LinearMap.sub_apply]
    rw [← hEx' z (l b x) y, ← hEx' z x (l (star b) y)]
    rw [pairing_act_right hL b z x, map_mul, Module.End.mul_apply, sub_self]
  have hmul0 : ∀ w z : E, R w z * a0 = 0 := by
    intro w z
    have := R_ra_right hR a0 w z
    rw [hr0 z, R_zero_right hR] at this
    exact this.symm
  have hstar : star a0 * a0 = 0 := by
    have hs : star a0 = R y (l b x) - R (l (star b) y) x := by
      simp only [a0, star_sub, R_star hR]
    rw [hs, sub_mul, hmul0, hmul0, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_star_mul_self_eq_zero hstar)

lemma part1
    (l : B →ₙₐ[ℂ] Module.End ℂ E) (r : MulOpposite A →ₙₐ[ℂ] Module.End ℂ E)
    (L : E → E → B) (R : E → E → A)
    (hL : IsLeftCStarPairing (fun b x => l b x) L)
    (hR : IsLeftCStarPairing (fun a x => r a x) (fun x y => MulOpposite.op (R y x)))
    (hEx : Exchange (fun b x => l b x) (fun a x => r a x) L R) :
    ActionsCommute (fun b x => l b x) (fun a x => r a x) ∧
      (∀ x : E, Real.sqrt ‖L x x‖ = Real.sqrt ‖R x x‖) := by
  have hEx' : ∀ x y z : E, l (L x y) z = r (MulOpposite.op (R y z)) x := hEx
  have hLadj := L_ra_adj l r L R hL hR hEx
  have hRadj := R_lb_adj l r L R hL hR hEx
  constructor
  · intro b x a
    apply eq_of_pairing_left_eq hL
    intro y
    rw [hL.2.2.2.1 b (r (MulOpposite.op a) x) y, hLadj a x y,
      hLadj a (l b x) y, hL.2.2.2.1 b x (r (MulOpposite.op (star a)) y)]
  · intro x
    congr 1
    apply le_antisymm
    · obtain ⟨d, hd⟩ := hR.2.2.2.2.1 x
      dsimp only at hd
      have hRxx : R x x = d.unop * star d.unop := by
        have : MulOpposite.op (R x x) = MulOpposite.op (d.unop * star d.unop) := by
          rw [hd, MulOpposite.op_mul, MulOpposite.op_star, MulOpposite.op_unop]
        exact MulOpposite.op_injective this
      have hsq : L x x * L x x = L (r (MulOpposite.op d.unop) x) (r (MulOpposite.op d.unop) x) := by
        calc L x x * L x x = L (l (L x x) x) x := (hL.2.2.2.1 (L x x) x x).symm
          _ = L (r (MulOpposite.op (R x x)) x) x := by rw [hEx' x x x]
          _ = L (r (MulOpposite.op (d.unop * star d.unop)) x) x := by rw [hRxx]
          _ = L (r (MulOpposite.op (star d.unop)) (r (MulOpposite.op d.unop) x)) x := by
            rw [MulOpposite.op_mul, map_mul]; rfl
          _ = L (r (MulOpposite.op d.unop) x) (r (MulOpposite.op d.unop) x) := by
            rw [hLadj (star d.unop), star_star]
      have hle : ‖L x x‖ ^ 2 ≤ ‖R x x‖ * ‖L x x‖ := by
        calc ‖L x x‖ ^ 2 = ‖star (L x x) * L x x‖ := by
              rw [CStarRing.norm_star_mul_self, sq]
          _ = ‖L x x * L x x‖ := by rw [hL.1]
          _ = ‖L (r (MulOpposite.op d.unop) x) (r (MulOpposite.op d.unop) x)‖ := by rw [hsq]
          _ ≤ ‖d.unop‖ ^ 2 * ‖L x x‖ := norm_pairing_op_act_le_of_adj hL r hLadj d.unop x
          _ = ‖d.unop * star d.unop‖ * ‖L x x‖ := by rw [CStarRing.norm_self_mul_star, sq]
          _ = ‖R x x‖ * ‖L x x‖ := by rw [← hRxx]
      by_cases h0 : ‖L x x‖ = 0
      · rw [h0]; exact norm_nonneg _
      · exact le_of_mul_le_mul_right (by simpa [sq] using hle)
          (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    · obtain ⟨b, hb⟩ := hL.2.2.2.2.1 x
      have hsq : R x x * R x x = R (l b x) (l b x) := by
        calc R x x * R x x = R x (r (MulOpposite.op (R x x)) x) := (R_ra_right hR (R x x) x x).symm
          _ = R x (l (L x x) x) := by rw [← hEx' x x x]
          _ = R x (l (star b * b) x) := by rw [hb]
          _ = R x (l (star b) (l b x)) := by rw [map_mul]; rfl
          _ = R (l b x) (l b x) := (hRadj b x (l b x)).symm
      have hle : ‖R x x‖ ^ 2 ≤ ‖L x x‖ * ‖R x x‖ := by
        calc ‖R x x‖ ^ 2 = ‖star (R x x) * R x x‖ := by
              rw [CStarRing.norm_star_mul_self, sq]
          _ = ‖R x x * R x x‖ := by rw [R_star hR]
          _ = ‖R (l b x) (l b x)‖ := by rw [hsq]
          _ ≤ ‖b‖ ^ 2 * ‖R x x‖ := norm_R_act_le_of_adj hR l hRadj b x
          _ = ‖star b * b‖ * ‖R x x‖ := by rw [CStarRing.norm_star_mul_self, sq]
          _ = ‖L x x‖ * ‖R x x‖ := by rw [← hb]
      by_cases h0 : ‖R x x‖ = 0
      · rw [h0]; exact norm_nonneg _
      · exact le_of_mul_le_mul_right (by simpa [sq] using hle)
          (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

end Part1

section Part2Helpers

variable {A E : Type*} [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma norm_sq_eq_norm_R {R : E → E → A}
    (hnorm : ∀ x : E, ‖x‖ = Real.sqrt ‖R x x‖) (x : E) :
    ‖x‖ ^ 2 = ‖R x x‖ := by
  rw [hnorm x, Real.sq_sqrt (norm_nonneg _)]

lemma norm_R_le {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x)))
    (hnorm : ∀ x : E, ‖x‖ = Real.sqrt ‖R x x‖) (x y : E) :
    ‖R x y‖ ≤ ‖x‖ * ‖y‖ := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  by_cases hx : x = 0
  · simp [hx, R_zero_left hR]
  · have hx_pos : 0 < ‖x‖ ^ 2 := by positivity
    let a : A := R x y
    have h0 : 0 ≤ R (ra (MulOpposite.op a) x - (‖x‖ ^ 2 : ℝ) • y)
        (ra (MulOpposite.op a) x - (‖x‖ ^ 2 : ℝ) • y) := R_self_nonneg hR _
    have hexpand : R (ra (MulOpposite.op a) x - (‖x‖ ^ 2 : ℝ) • y)
        (ra (MulOpposite.op a) x - (‖x‖ ^ 2 : ℝ) • y) =
        star a * R x x * a - (‖x‖ ^ 2 : ℝ) • (star a * R x y) -
          (‖x‖ ^ 2 : ℝ) • (R y x * a) + (‖x‖ ^ 2 : ℝ) • ((‖x‖ ^ 2 : ℝ) • R y y) := by
      rw [R_sub_left hR, R_sub_right hR, R_sub_right hR,
        R_ra_left hR, R_ra_right hR, R_ra_left hR, R_ra_right hR,
        R_real_smul_left hR, R_real_smul_right hR, R_real_smul_right hR,
        R_real_smul_left hR, mul_smul_comm, smul_mul_assoc, mul_assoc]
      abel
    have hconj : star a * R x x * a ≤ (‖x‖ ^ 2 : ℝ) • (star a * a) := by
      have h1 : star a * R x x * a ≤ ‖R x x‖ • (star a * a) :=
        CStarAlgebra.star_left_conjugate_le_norm_smul (R_star hR x x)
      rwa [← norm_sq_eq_norm_R hnorm x] at h1
    have hle1 : (0 : A) ≤ (‖x‖ ^ 2 : ℝ) • (star a * a) - (‖x‖ ^ 2 : ℝ) • (star a * R x y) -
        (‖x‖ ^ 2 : ℝ) • (R y x * a) + (‖x‖ ^ 2 : ℝ) • ((‖x‖ ^ 2 : ℝ) • R y y) := by
      rw [hexpand] at h0
      exact h0.trans (by gcongr)
    have hsimp : (‖x‖ ^ 2 : ℝ) • (star a * a) - (‖x‖ ^ 2 : ℝ) • (star a * R x y) -
        (‖x‖ ^ 2 : ℝ) • (R y x * a) + (‖x‖ ^ 2 : ℝ) • ((‖x‖ ^ 2 : ℝ) • R y y) =
        (‖x‖ ^ 2 : ℝ) • ((‖x‖ ^ 2 : ℝ) • R y y - star a * a) := by
      have ha_star : R y x = star a := (R_star hR x y).symm
      rw [ha_star]
      simp only [a, sub_self, zero_sub, smul_sub]
      abel
    rw [hsimp] at hle1
    have hle2 : 0 ≤ (‖x‖ ^ 2 : ℝ) • R y y - star a * a := by
      have := smul_nonneg (inv_nonneg.mpr hx_pos.le) hle1
      rwa [smul_smul, inv_mul_cancel₀ hx_pos.ne', one_smul] at this
    rw [sub_nonneg] at hle2
    have hnorm_le := CStarAlgebra.norm_le_norm_of_nonneg_of_le (star_mul_self_nonneg a) hle2
    rw [CStarRing.norm_star_mul_self, ← sq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hx_pos.le, ← norm_sq_eq_norm_R hnorm y, ← mul_pow] at hnorm_le
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hnorm_le

lemma norm_ra_le {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x)))
    (hnorm : ∀ x : E, ‖x‖ = Real.sqrt ‖R x x‖) (a : A) (x : E) :
    ‖ra (MulOpposite.op a) x‖ ≤ ‖a‖ * ‖x‖ := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have h1 : R (ra (MulOpposite.op a) x) (ra (MulOpposite.op a) x) ≤
      ‖R x x‖ • (star a * a) := by
    rw [R_ra_left hR, R_ra_right hR, ← mul_assoc]
    exact CStarAlgebra.star_left_conjugate_le_norm_smul (R_star hR x x)
  have h2 := CStarAlgebra.norm_le_norm_of_nonneg_of_le (R_self_nonneg hR _) h1
  rw [← norm_sq_eq_norm_R hnorm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    ← norm_sq_eq_norm_R hnorm, CStarRing.norm_star_mul_self, ← sq, mul_comm, ← mul_pow] at h2
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h2

lemma R_continuous {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x)))
    (hnorm : ∀ x : E, ‖x‖ = Real.sqrt ‖R x x‖) (x : E) :
    Continuous (fun y => R x y) := by
  let f : E →ₗ[ℂ] A :=
    { toFun := fun y => R x y
      map_add' := R_add_right hR x
      map_smul' := fun c y => by simp [R_smul_right hR] }
  exact (f.mkContinuous ‖x‖ (fun y => norm_R_le hR hnorm x y)).continuous

lemma R_continuous_left {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x)))
    (hnorm : ∀ x : E, ‖x‖ = Real.sqrt ‖R x x‖) (y : E) :
    Continuous (fun x => R x y) := by
  have h : (fun x => R x y) = fun x => star (R y x) := by
    ext x; exact (R_star hR y x).symm
  rw [h]
  exact continuous_star.comp (R_continuous hR hnorm y)

def rankOneOp (r : MulOpposite A →ₙₐ[ℂ] Module.End ℂ E) (R : E → E → A)
    (hR : IsLeftCStarPairing (fun a x => r a x) (fun x y => MulOpposite.op (R y x)))
    (hnorm : ∀ x : E, ‖x‖ = Real.sqrt ‖R x x‖) (x y : E) : E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun z => r (MulOpposite.op (R y z)) x
      map_add' := fun z1 z2 => by
        rw [R_add_right hR, MulOpposite.op_add, map_add, LinearMap.add_apply]
      map_smul' := fun c z => by
        rw [R_smul_right hR, MulOpposite.op_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
    (‖x‖ * ‖y‖)
    (fun z => by
      calc ‖r (MulOpposite.op (R y z)) x‖
          ≤ ‖R y z‖ * ‖x‖ := norm_ra_le hR hnorm (R y z) x
        _ ≤ (‖y‖ * ‖z‖) * ‖x‖ := by gcongr; exact norm_R_le hR hnorm y z
        _ = ‖x‖ * ‖y‖ * ‖z‖ := by ring)

lemma rankOneOp_apply (r : MulOpposite A →ₙₐ[ℂ] Module.End ℂ E) (R : E → E → A)
    (hR : IsLeftCStarPairing (fun a x => r a x) (fun x y => MulOpposite.op (R y x)))
    (hnorm : ∀ x : E, ‖x‖ = Real.sqrt ‖R x x‖) (x y z : E) :
    rankOneOp r R hR hnorm x y z = r (MulOpposite.op (R y z)) x := rfl

section Adjointable

variable [CompleteSpace E]

def adjointableSubalgebra (ra : MulOpposite A → E → E) (R : E → E → A)
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x))) :
    Subalgebra ℂ (E →L[ℂ] E) where
  carrier := {T : E →L[ℂ] E | ∃ S : E →L[ℂ] E, ∀ x y, R (T x) y = R x (S y)}
  mul_mem' := by
    rintro T1 T2 ⟨S1, hS1⟩ ⟨S2, hS2⟩
    refine ⟨S2 * S1, fun x y => ?_⟩
    simp only [ContinuousLinearMap.mul_apply, hS1, hS2]
  one_mem' := ⟨1, fun _ _ => rfl⟩
  add_mem' := by
    rintro T1 T2 ⟨S1, hS1⟩ ⟨S2, hS2⟩
    refine ⟨S1 + S2, fun x y => ?_⟩
    simp only [ContinuousLinearMap.add_apply, R_add_left hR, R_add_right hR, hS1, hS2]
  zero_mem' := ⟨0, fun x y => by simp [R_zero_left hR, R_zero_right hR]⟩
  algebraMap_mem' c := by
    refine ⟨star c • 1, fun x y => ?_⟩
    simp only [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, R_smul_left hR, R_smul_right hR]

noncomputable def adjOf {ra : MulOpposite A → E → E} {R : E → E → A}
    {hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x))}
    (T : adjointableSubalgebra ra R hR) : E →L[ℂ] E :=
  Classical.choose T.2

lemma isAdj_adjOf {ra : MulOpposite A → E → E} {R : E → E → A}
    {hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x))}
    (T : adjointableSubalgebra ra R hR) (x y : E) :
    R (T.1 x) y = R x (adjOf T y) :=
  Classical.choose_spec T.2 x y

lemma adj_unique {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x)))
    {T S1 S2 : E →L[ℂ] E}
    (h1 : ∀ x y, R (T x) y = R x (S1 y))
    (h2 : ∀ x y, R (T x) y = R x (S2 y)) : S1 = S2 := by
  ext y
  exact eq_of_R_right_eq hR (fun x => (h1 x y).symm.trans (h2 x y))

lemma adjOf_mem {ra : MulOpposite A → E → E} {R : E → E → A}
    {hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x))}
    (T : adjointableSubalgebra ra R hR) :
    adjOf T ∈ adjointableSubalgebra ra R hR := by
  refine ⟨T.1, fun x y => ?_⟩
  have h := congrArg star (isAdj_adjOf T y x)
  simpa [R_star hR] using h.symm

lemma norm_mul_adj_ge_sq {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x)))
    (hnorm : ∀ x : E, ‖x‖ = Real.sqrt ‖R x x‖)
    {T S : E →L[ℂ] E} (hTS : ∀ x y, R (T x) y = R x (S y)) :
    ‖T‖ ^ 2 ≤ ‖S * T‖ := by
  have hbound : ∀ x : E, ‖T x‖ ^ 2 ≤ ‖S * T‖ * ‖x‖ ^ 2 := by
    intro x
    calc ‖T x‖ ^ 2 = ‖R (T x) (T x)‖ := norm_sq_eq_norm_R hnorm (T x)
      _ = ‖R x ((S * T) x)‖ := by rw [hTS]; rfl
      _ ≤ ‖x‖ * ‖(S * T) x‖ := norm_R_le hR hnorm x _
      _ ≤ ‖x‖ * (‖S * T‖ * ‖x‖) := by gcongr; exact (S * T).le_opNorm x
      _ = ‖S * T‖ * ‖x‖ ^ 2 := by ring
  have hT_le : ‖T‖ ≤ Real.sqrt ‖S * T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg _) (fun x => ?_)
    have h := hbound x
    rw [← Real.sq_sqrt (norm_nonneg (S * T)), ← mul_pow] at h
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp h
  calc ‖T‖ ^ 2 ≤ (Real.sqrt ‖S * T‖) ^ 2 := by gcongr
    _ = ‖S * T‖ := Real.sq_sqrt (norm_nonneg _)

lemma norm_adj_eq {ra : MulOpposite A → E → E} {R : E → E → A}
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x)))
    (hnorm : ∀ x : E, ‖x‖ = Real.sqrt ‖R x x‖)
    {T S : E →L[ℂ] E} (hTS : ∀ x y, R (T x) y = R x (S y)) :
    ‖S‖ = ‖T‖ := by
  have hST : ∀ x y, R (S x) y = R x (T y) := fun x y => by
    have h := congrArg star (hTS y x)
    simpa [R_star hR] using h.symm
  have h1 : ‖T‖ ≤ ‖S‖ := by
    have hsq := (norm_mul_adj_ge_sq hR hnorm hTS).trans (ContinuousLinearMap.opNorm_comp_le S T)
    by_cases h0 : ‖T‖ = 0
    · rw [h0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right (by simpa [sq] using hsq)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  have h2 : ‖S‖ ≤ ‖T‖ := by
    have hsq := (norm_mul_adj_ge_sq hR hnorm hST).trans (ContinuousLinearMap.opNorm_comp_le T S)
    by_cases h0 : ‖S‖ = 0
    · rw [h0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right (by simpa [sq] using hsq)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  exact le_antisymm h2 h1

lemma isClosed_adjointableSubalgebra (ra : MulOpposite A → E → E) (R : E → E → A)
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x)))
    (hnorm : ∀ x : E, ‖x‖ = Real.sqrt ‖R x x‖) :
    IsClosed (adjointableSubalgebra ra R hR : Set (E →L[ℂ] E)) := by
  refine IsSeqClosed.isClosed ?_
  intro u T hu hlim
  have hS : ∀ n, ∃ S : E →L[ℂ] E, ∀ x y, R (u n x) y = R x (S y) := hu
  choose S hS_spec using hS
  have hCauchy_u : CauchySeq u := hlim.cauchySeq
  have hCauchy_S : CauchySeq S := by
    rw [Metric.cauchySeq_iff] at hCauchy_u ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hCauchy_u ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdiff : ∀ x y, R ((u m - u n) x) y = R x ((S m - S n) y) := fun x y => by
      simp only [ContinuousLinearMap.sub_apply, R_sub_left hR, R_sub_right hR, hS_spec]
    have hneq : ‖S m - S n‖ = ‖u m - u n‖ := norm_adj_eq hR hnorm hdiff
    rw [dist_eq_norm, hneq, ← dist_eq_norm]
    exact hN m hm n hn
  obtain ⟨S_lim, hS_lim⟩ := cauchySeq_tendsto_of_complete hCauchy_S
  refine ⟨S_lim, fun x y => ?_⟩
  have h1 : Filter.Tendsto (fun n => R (u n x) y) Filter.atTop (nhds (R (T x) y)) :=
    (R_continuous_left hR hnorm y).continuousAt.tendsto.comp
      ((ContinuousLinearMap.apply ℂ E x).continuous.continuousAt.tendsto.comp hlim)
  have h2 : Filter.Tendsto (fun n => R x (S n y)) Filter.atTop (nhds (R x (S_lim y))) :=
    (R_continuous hR hnorm x).continuousAt.tendsto.comp
      ((ContinuousLinearMap.apply ℂ E y).continuous.continuousAt.tendsto.comp hS_lim)
  have heq : (fun n => R (u n x) y) = (fun n => R x (S n y)) := by
    ext n; exact hS_spec n x y
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

noncomputable def adjointableCStarAlgebra (ra : MulOpposite A → E → E) (R : E → E → A)
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x)))
    (hnorm : ∀ x : E, ‖x‖ = Real.sqrt ‖R x x‖) :
    CStarAlgebra (adjointableSubalgebra ra R hR) := by
  letI : Star (adjointableSubalgebra ra R hR) :=
    ⟨fun T => ⟨adjOf T, adjOf_mem T⟩⟩
  letI : StarRing (adjointableSubalgebra ra R hR) :=
    { star := star
      star_involutive := fun T => Subtype.ext <| adj_unique hR (isAdj_adjOf ⟨adjOf T, adjOf_mem T⟩)
        (fun x y => by
          have h := congrArg star (isAdj_adjOf T y x)
          simpa [R_star hR] using h.symm)
      star_mul := fun T1 T2 => Subtype.ext <| adj_unique hR (isAdj_adjOf (T1 * T2))
        (fun x y => by
          change R (T1.1 (T2.1 x)) y = R x (adjOf T2 (adjOf T1 y))
          rw [isAdj_adjOf T1, isAdj_adjOf T2])
      star_add := fun T1 T2 => Subtype.ext <| adj_unique hR (isAdj_adjOf (T1 + T2))
        (fun x y => by
          change R (T1.1 x + T2.1 x) y = R x (adjOf T1 y + adjOf T2 y)
          rw [R_add_left hR, R_add_right hR, isAdj_adjOf T1, isAdj_adjOf T2]) }
  letI : StarModule ℂ (adjointableSubalgebra ra R hR) :=
    { star_smul := fun c T => Subtype.ext <| adj_unique hR (isAdj_adjOf (c • T))
        (fun x y => by
          change R (c • T.1 x) y = R x (star c • adjOf T y)
          rw [R_smul_left hR, R_smul_right hR, isAdj_adjOf T]) }
  letI : CompleteSpace (adjointableSubalgebra ra R hR) :=
    (isClosed_adjointableSubalgebra ra R hR hnorm).completeSpace_coe
  letI : CStarRing (adjointableSubalgebra ra R hR) :=
    { norm_mul_self_le := fun T => by
        change ‖T.1‖ * ‖T.1‖ ≤ ‖adjOf T * T.1‖
        have h := norm_mul_adj_ge_sq hR hnorm (isAdj_adjOf T)
        simpa [sq] using h }
  exact {}

end Adjointable

end Part2Helpers

section Part2

variable {A B E : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

noncomputable def correspCLM
    (l : B →ₙₐ[ℂ] Module.End ℂ E) (ra : MulOpposite A → E → E) (R : E → E → A)
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x)))
    (hnorm : ∀ x : E, ‖x‖ = Real.sqrt ‖R x x‖)
    (hAdj : ∀ b x y, R (l b x) y = R x (l (star b) y))
    (b : B) : E →L[ℂ] E :=
  LinearMap.mkContinuous (l b) ‖b‖ (fun x => by
    have h := norm_R_act_le_of_adj hR l hAdj b x
    rw [← norm_sq_eq_norm_R hnorm, ← norm_sq_eq_norm_R hnorm, ← mul_pow] at h
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h)

lemma correspCLM_apply
    (l : B →ₙₐ[ℂ] Module.End ℂ E) (ra : MulOpposite A → E → E) (R : E → E → A)
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x)))
    (hnorm : ∀ x : E, ‖x‖ = Real.sqrt ‖R x x‖)
    (hAdj : ∀ b x y, R (l b x) y = R x (l (star b) y))
    (b : B) (x : E) :
    correspCLM l ra R hR hnorm hAdj b x = l b x := rfl

lemma correspCLM_norm_le
    (l : B →ₙₐ[ℂ] Module.End ℂ E) (ra : MulOpposite A → E → E) (R : E → E → A)
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x)))
    (hnorm : ∀ x : E, ‖x‖ = Real.sqrt ‖R x x‖)
    (hAdj : ∀ b x y, R (l b x) y = R x (l (star b) y))
    (b : B) :
    ‖correspCLM l ra R hR hnorm hAdj b‖ ≤ ‖b‖ :=
  LinearMap.mkContinuous_norm_le (l b) (norm_nonneg b) _

lemma correspCLM_isometry
    (l : B →ₙₐ[ℂ] Module.End ℂ E) (ra : MulOpposite A → E → E) (R : E → E → A)
    (hR : IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x)))
    (hnorm : ∀ x : E, ‖x‖ = Real.sqrt ‖R x x‖)
    (hAdj : ∀ b x y, R (l b x) y = R x (l (star b) y))
    (hinj : Function.Injective (fun b : B => l b)) :
    Isometry (correspCLM l ra R hR hnorm hAdj) := by
  letI : CStarAlgebra (adjointableSubalgebra ra R hR) :=
    adjointableCStarAlgebra ra R hR hnorm
  let Φ : B →⋆ₙₐ[ℂ] adjointableSubalgebra ra R hR :=
    { toFun := fun b => ⟨correspCLM l ra R hR hnorm hAdj b,
        ⟨correspCLM l ra R hR hnorm hAdj (star b), fun x y => hAdj b x y⟩⟩
      map_smul' := fun c b => Subtype.ext (by ext x; simp [correspCLM_apply])
      map_zero' := Subtype.ext (by ext x; simp [correspCLM_apply])
      map_add' := fun b1 b2 => Subtype.ext (by ext x; simp [correspCLM_apply])
      map_mul' := fun b1 b2 => Subtype.ext (by ext x; simp [correspCLM_apply])
      map_star' := fun b => Subtype.ext <| adj_unique hR
        (fun x y => hAdj b x y)
        (isAdj_adjOf ⟨correspCLM l ra R hR hnorm hAdj b,
          ⟨correspCLM l ra R hR hnorm hAdj (star b), fun x y => hAdj b x y⟩⟩) }
  have hΦ_inj : Function.Injective Φ := by
    intro b1 b2 h
    apply hinj
    ext x
    have h1 := congrArg (fun T : adjointableSubalgebra ra R hR => T.1 x) h
    simpa [Φ, correspCLM_apply] using h1
  have hiso := NonUnitalStarAlgHom.isometry Φ hΦ_inj
  exact isometry_subtype_coe.comp hiso

set_option maxHeartbeats 800000 in
lemma part2
    (l : B →ₙₐ[ℂ] Module.End ℂ E) (r : MulOpposite A →ₙₐ[ℂ] Module.End ℂ E)
    (R : E → E → A)
    (hR : IsLeftCStarPairing (fun a x => r a x) (fun x y => MulOpposite.op (R y x)))
    (hnorm : ∀ x : E, ‖x‖ = Real.sqrt ‖R x x‖) :
    (∀ L, (IsLeftCStarPairing (fun b x => l b x) L ∧
        Exchange (fun b x => l b x) (fun a x => r a x) L R) →
      IsCorrespondenceAction (fun b x => l b x) (fun a x => r a x) R) ∧
    (IsCorrespondenceAction (fun b x => l b x) (fun a x => r a x) R →
      ((IsFull R ∧ ∃ L, (IsLeftCStarPairing (fun b x => l b x) L ∧
          Exchange (fun b x => l b x) (fun a x => r a x) L R) ∧ IsFull L) ↔
        (IsFull R ∧ Function.Injective (fun b : B => l b) ∧
          {T : E →L[ℂ] E | ∃ b : B, ∀ x : E, T x = l b x} =
            HilbertModuleCompacts (fun a x => r a x) R))) := by
  let lb : B → E → E := fun b x => l b x
  let ra : MulOpposite A → E → E := fun a x => r a x
  constructor
  · rintro L ⟨hL, hEx⟩
    have hComm := (part1 l r L R hL hR hEx).1
    have hAdj := R_lb_adj l r L R hL hR hEx
    refine ⟨hComm, fun b => ?_, hAdj⟩
    have hclm := (correspCLM l ra R hR hnorm hAdj b).continuous
    exact hclm
  · intro hCorr
    rcases hCorr with ⟨hComm, hCont, hAdj⟩
    let φ : B → E →L[ℂ] E := correspCLM l ra R hR hnorm hAdj
    have hφ_lin : ∀ (b1 b2 : B), φ (b1 + b2) = φ b1 + φ b2 := fun b1 b2 => by
      ext x; simp [φ, correspCLM_apply]
    have hφ_smul : ∀ (c : ℂ) (b : B), φ (c • b) = c • φ b := fun c b => by
      ext x; simp [φ, correspCLM_apply]
    let φL : B →L[ℂ] (E →L[ℂ] E) :=
      LinearMap.mkContinuous
        { toFun := φ
          map_add' := hφ_lin
          map_smul' := fun c b => by simpa using hφ_smul c b }
        1 (fun b => by simpa using correspCLM_norm_le l ra R hR hnorm hAdj b)
    have hrange_eq : {T : E →L[ℂ] E | ∃ b : B, ∀ x : E, T x = l b x} = Set.range φ := by
      ext T
      constructor
      · rintro ⟨b, hb⟩
        exact ⟨b, by ext x; exact (hb x).symm⟩
      · rintro ⟨b, rfl⟩
        exact ⟨b, fun x => rfl⟩
    constructor
    · rintro ⟨hFullR, L, ⟨hL, hEx⟩, hFullL⟩
      have hinj : Function.Injective (fun b : B => l b) := by
        intro b1 b2 hb
        have hb' : l b1 = l b2 := hb
        have hdiff : l (b1 - b2) = 0 := by rw [map_sub, hb', sub_self]
        let b0 := b1 - b2
        have hmul0 : ∀ x y : E, b0 * L x y = 0 := fun x y => by
          have h1 : L (l b0 x) y = b0 * L x y := hL.2.2.2.1 b0 x y
          rw [show l b0 x = 0 by simp [b0, hdiff], pairing_zero_left hL] at h1
          exact h1.symm
        have hspan : ∀ d ∈ Submodule.span ℂ {d : B | ∃ x y : E, L x y = d}, b0 * d = 0 := by
          intro d hd
          refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv => by rw [mul_add, hu, hv, add_zero])
            (fun c u _ hu => by rw [mul_smul_comm, hu, smul_zero]) hd
          rintro _ ⟨x, y, rfl⟩
          exact hmul0 x y
        have hclosed : IsClosed {d : B | b0 * d = 0} :=
          isClosed_eq (continuous_mul_left b0) continuous_const
        have hall : ∀ d : B, b0 * d = 0 := fun d => by
          have hsub : (↑(Submodule.span ℂ {d : B | ∃ x y : E, L x y = d}) : Set B) ⊆
              {d : B | b0 * d = 0} := hspan
          have hcl := closure_minimal hsub hclosed
          rw [hFullL.closure_eq] at hcl
          exact hcl (Set.mem_univ d)
        exact sub_eq_zero.mp (eq_zero_of_mul_star_self_eq_zero (hall (star b0)))
      refine ⟨hFullR, hinj, ?_⟩
      rw [hrange_eq]
      have hiso : Isometry φ := correspCLM_isometry l ra R hR hnorm hAdj hinj
      have hrange_closed : IsClosed (Set.range φ) := hiso.isClosedEmbedding.isClosed_range
      have hEx' : ∀ x y z : E, l (L x y) z = ra (MulOpposite.op (R y z)) x := hEx
      have hgen_sub : {T : E →L[ℂ] E | ∃ x y : E, ∀ z : E, T z = ra (MulOpposite.op (R y z)) x} =
          φ '' {d : B | ∃ x y : E, L x y = d} := by
        ext T
        constructor
        · rintro ⟨x, y, hT⟩
          refine ⟨L x y, ⟨x, y, rfl⟩, ?_⟩
          ext z
          rw [hT z, show φ (L x y) z = l (L x y) z from rfl]
          exact hEx' x y z
        · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩
          exact ⟨x, y, fun z => hEx' x y z⟩
      have hspan_eq : (↑(Submodule.span ℂ {T : E →L[ℂ] E |
          ∃ x y : E, ∀ z : E, T z = ra (MulOpposite.op (R y z)) x}) : Set (E →L[ℂ] E)) =
          φ '' (↑(Submodule.span ℂ {d : B | ∃ x y : E, L x y = d}) : Set B) := by
        rw [hgen_sub]
        have hmap := LinearMap.map_span φL.toLinearMap {d : B | ∃ x y : E, L x y = d}
        have hcoe := congrArg (fun s : Submodule ℂ (E →L[ℂ] E) => (s : Set (E →L[ℂ] E))) hmap.symm
        simpa [φL] using hcoe
      apply Set.Subset.antisymm
      · rintro _ ⟨b, rfl⟩
        have hb : b ∈ closure (↑(Submodule.span ℂ {d : B | ∃ x y : E, L x y = d}) : Set B) := by
          rw [hFullL.closure_eq]; exact Set.mem_univ b
        have hmem : φ b ∈ closure (φ '' (↑(Submodule.span ℂ {d : B | ∃ x y : E, L x y = d}) : Set B)) :=
          image_closure_subset_closure_image φL.continuous ⟨b, hb, rfl⟩
        change φ b ∈ closure (↑(Submodule.span ℂ {T : E →L[ℂ] E |
          ∃ x y : E, ∀ z : E, T z = ra (MulOpposite.op (R y z)) x}) : Set (E →L[ℂ] E))
        rwa [hspan_eq]
      · rw [HilbertModuleCompacts, hspan_eq]
        exact closure_minimal (Set.image_subset_range _ _) hrange_closed
    · rintro ⟨hFullR, hinj, hRangeEq⟩
      rw [hrange_eq] at hRangeEq
      have hiso : Isometry φ := correspCLM_isometry l ra R hR hnorm hAdj hinj
      have hmem_range : ∀ x y : E, ∃ b : B, φ b = rankOneOp r R hR hnorm x y := by
        intro x y
        have hmem : rankOneOp r R hR hnorm x y ∈ HilbertModuleCompacts ra R :=
          subset_closure (Submodule.subset_span ⟨x, y, fun z => rfl⟩)
        rw [← hRangeEq] at hmem
        exact hmem
      choose L hL_spec using hmem_range
      have hEx : Exchange lb ra L R := fun x y z => by
        have := congrArg (fun T : E →L[ℂ] E => T z) (hL_spec x y)
        simpa [lb, ra, φ, correspCLM_apply, rankOneOp_apply] using this
      have hEx' : ∀ x y z : E, l (L x y) z = r (MulOpposite.op (R y z)) x := hEx
      have hL_inj : ∀ {b1 b2 : B}, (∀ z : E, l b1 z = l b2 z) → b1 = b2 := fun h =>
        hinj (by ext z; exact h z)
      have hAdj' : ∀ b x y, R (l b x) y = R x (l (star b) y) := hAdj
      have hL_star : ∀ x y : E, star (L x y) = L y x := by
        intro x y
        apply hL_inj
        intro z
        apply eq_of_R_right_eq hR
        intro w
        rw [← hAdj' (L x y) w z, hEx' x y w, hEx' y x z, R_ra_left hR, R_ra_right hR, R_star hR]
      have hL_add : ∀ x y z : E, L (x + y) z = L x z + L y z := by
        intro x y z
        apply hL_inj
        intro w
        simp only [map_add, LinearMap.add_apply, hEx']
      have hL_smul : ∀ (c : ℂ) (x y : E), L (c • x) y = c • L x y := by
        intro c x y
        apply hL_inj
        intro w
        simp only [map_smul, LinearMap.smul_apply, hEx']
      have hL_act : ∀ (b : B) (x y : E), L (l b x) y = b * L x y := by
        intro b x y
        apply hL_inj
        intro w
        simp only [map_mul, Module.End.mul_apply, hEx']
        exact (hComm b x (R y w)).symm
      have hL_pos : ∀ x : E, ∃ d : B, L x x = star d * d := by
        intro x
        letI : PartialOrder A := CStarAlgebra.spectralOrder A
        letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
        letI : PartialOrder B := CStarAlgebra.spectralOrder B
        letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
        have hb_sa : IsSelfAdjoint (L x x) := hL_star x x
        let f_neg : ℝ → ℝ := fun t => max (-t) 0
        let f_32 : ℝ → ℝ := fun t => f_neg t * Real.sqrt (f_neg t)
        have hf_neg_cont : Continuous f_neg := (continuous_neg).max continuous_const
        have hf_32_cont : Continuous f_32 :=
          hf_neg_cont.mul (Real.continuous_sqrt.comp hf_neg_cont)
        have hf_neg0 : f_neg 0 = 0 := by simp [f_neg]
        have hf_32_0 : f_32 0 = 0 := by simp [f_32, f_neg]
        let bneg : B := cfcₙ f_neg (L x x)
        let c : B := cfcₙ f_32 (L x x)
        have hbneg_sa : IsSelfAdjoint bneg := IsSelfAdjoint.cfcₙ
        have hc_sa : IsSelfAdjoint c := IsSelfAdjoint.cfcₙ
        have hmul_eq : bneg * L x x * bneg = -(c * c) := by
          have h1a : bneg * L x x = cfcₙ (fun t => f_neg t * t) (L x x) := by
            conv_lhs => rhs; rw [← cfcₙ_id' ℝ (L x x) hb_sa]
            exact (cfcₙ_mul f_neg id (L x x) hf_neg_cont.continuousOn hf_neg0
              continuous_id.continuousOn rfl).symm
          have h1 : bneg * L x x * bneg =
              cfcₙ (fun t => f_neg t * t * f_neg t) (L x x) := by
            rw [h1a]
            exact (cfcₙ_mul (fun t => f_neg t * t) f_neg (L x x)
              (hf_neg_cont.mul continuous_id).continuousOn (by simp [hf_neg0])
              hf_neg_cont.continuousOn hf_neg0).symm
          have h2a : c * c = cfcₙ (fun t => f_32 t * f_32 t) (L x x) :=
            (cfcₙ_mul f_32 f_32 (L x x) hf_32_cont.continuousOn hf_32_0
              hf_32_cont.continuousOn hf_32_0).symm
          have h2 : -(c * c) = cfcₙ (fun t => -(f_32 t * f_32 t)) (L x x) := by
            rw [h2a, ← cfcₙ_neg (R := ℝ) (fun t => f_32 t * f_32 t) (L x x)]
          rw [h1, h2]
          apply cfcₙ_congr
          intro t _
          simp only [f_32, f_neg]
          by_cases ht : 0 ≤ t
          · have hmax : max (-t) 0 = 0 := max_eq_right (by linarith)
            simp [hmax]
          · push_neg at ht
            have hmax : max (-t) 0 = -t := max_eq_left (by linarith)
            rw [hmax]
            have hsq : Real.sqrt (-t) * Real.sqrt (-t) = -t := Real.mul_self_sqrt (by linarith)
            calc (-t) * t * (-t) = -((-t) * (-t) * (-t)) := by ring
              _ = -((-t) * (-t) * (Real.sqrt (-t) * Real.sqrt (-t))) := by rw [hsq]
              _ = -((-t) * Real.sqrt (-t) * ((-t) * Real.sqrt (-t))) := by ring
        have hL_y : L (l bneg x) (l bneg x) = -(c * c) := by
          have h1 : L (l bneg x) (l bneg x) = bneg * L x (l bneg x) := hL_act bneg x (l bneg x)
          have h2 : L x (l bneg x) = L x x * star bneg := by
            have := congrArg star (hL_act bneg x x)
            simpa [hL_star] using this
          rw [h1, h2, hbneg_sa.star_eq, ← mul_assoc, hmul_eq]
        have hc_zero : c = 0 := by
          apply hL_inj
          intro z
          simp only [map_zero, LinearMap.zero_apply]
          have hp1 : 0 ≤ R z (l (-(c * c)) z) := by
            have hex : l (L (l bneg x) (l bneg x)) z =
                r (MulOpposite.op (R (l bneg x) z)) (l bneg x) :=
              hEx (l bneg x) (l bneg x) z
            rw [← hL_y, hex, R_ra_right hR, ← R_star hR]
            exact star_mul_self_nonneg (R (l bneg x) z)
          have hp2 : 0 ≤ R z (l (c * c) z) := by
            have heq : R z (l (c * c) z) = R (l c z) (l c z) := by
              rw [hAdj c z (l c z), hc_sa.star_eq, map_mul, Module.End.mul_apply]
            rw [heq]
            exact R_self_nonneg hR (l c z)
          have hneg : R z (-l (c * c) z) = -R z (l (c * c) z) := by
            simpa using R_smul_right hR (-1) z (l (c * c) z)
          rw [map_neg, LinearMap.neg_apply, hneg] at hp1
          have hz0 : R z (l (c * c) z) = 0 := le_antisymm (neg_nonneg.mp hp1) hp2
          have hz1 : R (l c z) (l c z) = 0 := by
            calc R (l c z) (l c z) = R z (l (star c) (l c z)) := hAdj c z (l c z)
              _ = R z (l (c * c) z) := by rw [hc_sa.star_eq, map_mul, Module.End.mul_apply]
              _ = 0 := hz0
          exact (R_self_eq_zero_iff hR (l c z)).mp hz1
        have hL_nonneg : 0 ≤ L x x := by
          rw [StarOrderedRing.nonneg_iff_quasispectrum_nonneg (R := ℝ) (L x x) hb_sa]
          intro t ht
          have hcf0 : cfcₙ f_32 (L x x) = cfcₙ (0 : ℝ → ℝ) (L x x) := by
            rw [cfcₙ_zero]; exact hc_zero
          have hEqOn := (cfcₙ_eq_cfcₙ_iff_eqOn (R := ℝ) (a := L x x) (ha := hb_sa)
            (hf := hf_32_cont.continuousOn) (hg := continuous_const.continuousOn)
            (hf0 := hf_32_0) (hg0 := rfl)).mp hcf0
          have hft : f_32 t = 0 := hEqOn ht
          by_contra hneg
          push_neg at hneg
          have hmax : f_neg t = -t := max_eq_left (by linarith)
          have hpos : 0 < f_32 t := by
            simp only [f_32, hmax]
            exact mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
          linarith
        refine ⟨CFC.sqrt (L x x), ?_⟩
        rw [(CFC.sqrt_nonneg (L x x)).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self (L x x)]
      have hL_def : ∀ x : E, L x x = 0 → x = 0 := by
        intro x hx
        have h1 : r (MulOpposite.op (R x x)) x = 0 := by
          have hex : l (L x x) x = r (MulOpposite.op (R x x)) x := hEx x x x
          rw [← hex, hx, map_zero, LinearMap.zero_apply]
        have h2 : R x x * R x x = 0 := by
          rw [← R_ra_right hR (R x x) x x, h1, R_zero_right hR]
        have h3 : star (R x x) * R x x = 0 := by rwa [R_star hR]
        exact (R_self_eq_zero_iff hR x).mp (eq_zero_of_star_mul_self_eq_zero h3)
      have hL_pair : IsLeftCStarPairing lb L :=
        ⟨hL_star, hL_add, hL_smul, hL_act, hL_pos, hL_def⟩
      have hFullL : IsFull L := by
        intro b
        have hb_mem : φ b ∈ HilbertModuleCompacts ra R := by
          rw [← hRangeEq]; exact ⟨b, rfl⟩
        have hgen_sub : {T : E →L[ℂ] E | ∃ x y : E, ∀ z : E, T z = ra (MulOpposite.op (R y z)) x} =
            φ '' {d : B | ∃ x y : E, L x y = d} := by
          ext T
          constructor
          · rintro ⟨x, y, hT⟩
            refine ⟨L x y, ⟨x, y, rfl⟩, ?_⟩
            ext z
            rw [hT z, show φ (L x y) z = l (L x y) z from rfl]
            exact hEx x y z
          · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩
            exact ⟨x, y, fun z => hEx x y z⟩
        have hspan_eq : (↑(Submodule.span ℂ {T : E →L[ℂ] E |
            ∃ x y : E, ∀ z : E, T z = ra (MulOpposite.op (R y z)) x}) : Set (E →L[ℂ] E)) =
            φ '' (↑(Submodule.span ℂ {d : B | ∃ x y : E, L x y = d}) : Set B) := by
          rw [hgen_sub]
          have hmap := LinearMap.map_span φL.toLinearMap {d : B | ∃ x y : E, L x y = d}
          have hcoe := congrArg (fun s : Submodule ℂ (E →L[ℂ] E) => (s : Set (E →L[ℂ] E))) hmap.symm
          simpa [φL] using hcoe
        rw [HilbertModuleCompacts, hspan_eq] at hb_mem
        rw [Metric.mem_closure_iff] at hb_mem ⊢
        intro ε hε
        obtain ⟨_, ⟨d, hd, rfl⟩, hdist⟩ := hb_mem ε hε
        exact ⟨d, hd, by rwa [hiso.dist_eq] at hdist⟩
      exact ⟨hFullR, L, ⟨hL_pair, hEx⟩, hFullL⟩

end Part2

section Part3

lemma part3 :
    let E := EuclideanSpace ℂ (Fin 2)
    let R : E → E → ℂ := inner ℂ
    ∃ (l : ℂ →ₙₐ[ℂ] Module.End ℂ E)
      (r : MulOpposite ℂ →ₙₐ[ℂ] Module.End ℂ E),
      let lb : ℂ → E → E := fun b x => l b x
      let ra : MulOpposite ℂ → E → E := fun a x => r a x
      (∀ (c : ℂ) (x : E), lb c x = c • x ∧ ra (MulOpposite.op c) x = c • x) ∧
      IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x)) ∧
      (∀ x : E, ‖x‖ = Real.sqrt ‖R x x‖) ∧
      IsCorrespondenceAction lb ra R ∧
      ¬ (∃ L : E → E → ℂ, Exchange lb ra L R) := by
  let E := EuclideanSpace ℂ (Fin 2)
  let R : E → E → ℂ := inner ℂ
  let l : ℂ →ₙₐ[ℂ] Module.End ℂ E :=
    { toFun := fun c => c • LinearMap.id
      map_smul' := fun a b => LinearMap.ext fun x => by simp [smul_smul]
      map_zero' := LinearMap.ext fun x => by simp
      map_add' := fun a b => LinearMap.ext fun x => by simp [add_smul]
      map_mul' := fun a b => LinearMap.ext fun x => by
        simp [Module.End.mul_apply, smul_smul, mul_comm] }
  let r : MulOpposite ℂ →ₙₐ[ℂ] Module.End ℂ E :=
    { toFun := fun c => c.unop • LinearMap.id
      map_smul' := fun a b => LinearMap.ext fun x => by simp [smul_smul]
      map_zero' := LinearMap.ext fun x => by simp
      map_add' := fun a b => LinearMap.ext fun x => by simp [add_smul]
      map_mul' := fun a b => LinearMap.ext fun x => by
        simp [Module.End.mul_apply, smul_smul, mul_comm] }
  refine ⟨l, r, ?_, ?_, ?_, ?_, ?_⟩
  · intro c x
    exact ⟨by simp [l], by simp [r]⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      rw [← MulOpposite.op_star]
      exact congrArg MulOpposite.op (inner_conj_symm x y)
    · intro x y z
      rw [← MulOpposite.op_add]
      exact congrArg MulOpposite.op (inner_add_right z x y)
    · intro c x y
      rw [← MulOpposite.op_smul]
      exact congrArg MulOpposite.op (inner_smul_right y x c)
    · intro d x y
      simp only [r, NonUnitalAlgHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply]
      rw [inner_smul_right, ← MulOpposite.op_unop d]
      rw [← MulOpposite.op_mul, mul_comm]
      rfl
    · intro x
      refine ⟨MulOpposite.op (‖x‖ : ℂ), ?_⟩
      rw [← MulOpposite.op_star, ← MulOpposite.op_mul]
      apply congrArg MulOpposite.op
      rw [inner_self_eq_norm_sq_to_K, Complex.star_def, Complex.conj_ofReal, sq]
      rfl
    · intro x hx
      have h0 : inner ℂ x x = 0 := MulOpposite.op_injective (by simpa using hx)
      exact inner_self_eq_zero.mp h0
  · intro x
    simp only [R, inner_self_eq_norm_sq_to_K, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), Real.sqrt_sq (norm_nonneg x)]
    simp [Real.sqrt_sq (norm_nonneg x)]
  · refine ⟨?_, ?_, ?_⟩
    · intro b x a
      simp [l, r, smul_smul, mul_comm]
    · intro b
      simpa [l] using (continuous_const_smul b : Continuous fun x : E => b • x)
    · intro b x y
      simp only [l, R, NonUnitalAlgHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply,
        inner_smul_left, inner_smul_right, Complex.star_def]
  · rintro ⟨L, hEx⟩
    let e0 : E := WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ)
    let e1 : E := WithLp.toLp 2 (![0, 1] : Fin 2 → ℂ)
    have h := hEx e0 e1 e1
    simp only [l, r, R, NonUnitalAlgHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply,
      MulOpposite.unop_op] at h
    have h11 : inner ℂ e1 e1 = (1 : ℂ) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [e1]
    rw [h11, one_smul] at h
    have h0 := congrArg (fun v : E => v.ofLp 0) h
    change L e0 e1 * e1.ofLp 0 = e0.ofLp 0 at h0
    simp [e0, e1] at h0

end Part3

end OMA.P_mo_178695

theorem OMA.solution : type_of% @OMA.S_mo_178695.main :=
  ⟨fun _ _ _ _ _ _ _ l r L R hL hR hEx => OMA.P_mo_178695.part1 l r L R hL hR hEx,
   fun _ _ _ _ _ _ _ _ l r R hR hnorm => OMA.P_mo_178695.part2 l r R hR hnorm,
   OMA.P_mo_178695.part3⟩
