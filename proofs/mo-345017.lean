import OMAStatements.S_mo_345017

open OMA.S_mo_345017
open Function Set TopologicalSpace Metric MeasureTheory Filter
open scoped Distributions ContDiff Convolution NNReal Topology

namespace OMA.P_mo_345017

private lemma contDiff_evaluate {d : ℕ} (p : MvPolynomial (Fin d) ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (evaluate p) := by
  unfold evaluate
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq =>
    simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hX : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin d → ℝ => (x i : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)
    simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hX

private lemma contDiff_definingFunction {d : ℕ} (p : MvPolynomial (Fin d) ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (definingFunction p) := by
  unfold definingFunction
  have hev := contDiff_evaluate p
  have hre : ContDiff ℝ (⊤ : ℕ∞) (fun x => (evaluate p x).re) :=
    Complex.reCLM.contDiff.comp hev
  have him : ContDiff ℝ (⊤ : ℕ∞) (fun x => (evaluate p x).im) :=
    Complex.imCLM.contDiff.comp hev
  exact (hre.pow 2).add (him.pow 2)

private lemma definingFunction_eq_zero_iff {d : ℕ} (p : MvPolynomial (Fin d) ℂ) (x : Fin d → ℝ) :
    definingFunction p x = 0 ↔ evaluate p x = 0 := by
  unfold definingFunction
  constructor
  · intro h
    have hre : (evaluate p x).re = 0 := by nlinarith [sq_nonneg (evaluate p x).re, sq_nonneg (evaluate p x).im]
    have him : (evaluate p x).im = 0 := by nlinarith [sq_nonneg (evaluate p x).re, sq_nonneg (evaluate p x).im]
    exact Complex.ext hre him
  · intro h
    simp [h]

private lemma definingFunction_ne_zero_iff {d : ℕ} (p : MvPolynomial (Fin d) ℂ) (x : Fin d → ℝ) :
    definingFunction p x ≠ 0 ↔ evaluate p x ≠ 0 :=
  not_congr (definingFunction_eq_zero_iff p x)

-- Converse direction: RHS implies IsVanishingOn
private lemma isVanishingOn_of_rhs {d : ℕ} (p : MvPolynomial (Fin d) ℂ)
    (T : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℂ))
    (h : ∀ K : Compacts (Fin d → ℝ), ∃ N : ℕ, 0 < N ∧
      ∀ φ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ),
        tsupport φ ⊆ K → (∀ x, ψ x = definingFunction p x ^ N * φ x) → T ψ = 0) :
    Distribution.IsVanishingOn T {x | evaluate p x ≠ 0} := by
  intro ψ hψ
  let K : Compacts (Fin d → ℝ) := ⟨tsupport ψ, ψ.hasCompactSupport⟩
  obtain ⟨N, -, hN⟩ := h K
  let g : (Fin d → ℝ) → ℝ := fun x => ψ x / definingFunction p x ^ N
  have hsupp_sub : support g ⊆ support ψ := by
    intro x hx
    simp only [mem_support, ne_eq, g] at hx ⊢
    intro h0
    apply hx
    simp [h0]
  have htsupp_sub : tsupport g ⊆ tsupport ψ := closure_mono hsupp_sub
  have hg_compact : HasCompactSupport g :=
    ψ.hasCompactSupport.of_isClosed_subset isClosed_closure htsupp_sub
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : evaluate p x ≠ 0
    · have hf_ne : definingFunction p x ^ N ≠ 0 :=
        pow_ne_zero N ((definingFunction_ne_zero_iff p x).2 hx)
      exact (ψ.contDiff.contDiffAt).div ((contDiff_definingFunction p).pow N).contDiffAt hf_ne
    · have hx_not : x ∉ tsupport ψ := fun hmem => hx (hψ hmem)
      have hev : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [isOpen_compl_iff.2 isClosed_closure |>.mem_nhds hx_not] with y hy
        have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [g, hψy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) :=
    ⟨g, hg_smooth, hg_compact, subset_univ _⟩
  apply hN φ ψ htsupp_sub
  intro x
  by_cases hx : evaluate p x ≠ 0
  · have hf_ne : definingFunction p x ^ N ≠ 0 :=
      pow_ne_zero N ((definingFunction_ne_zero_iff p x).2 hx)
    simp [φ, g, mul_div_cancel₀ _ hf_ne]
  · have hx_not : x ∉ tsupport ψ := fun hmem => hx (hψ hmem)
    have hψx : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx_not
    simp [φ, g, hψx]

-- Seminorm bound for a distribution restricted to a compact set K
private lemma exists_order_bound {d : ℕ}
    (T : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℂ)) (K : Compacts (Fin d → ℝ)) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (g : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) (M : ℝ), 0 ≤ M →
        tsupport g ⊆ K →
        (∀ i ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ i g x‖ ≤ M) →
        ‖T g‖ ≤ C * M := by
  let incl := TestFunction.ofSupportedInCLM (n := ⊤) (Ω := (⊤ : Opens (Fin d → ℝ))) (F := ℝ)
    ℝ (subset_univ (K : Set (Fin d → ℝ)))
  let TK : 𝓓_{K}(Fin d → ℝ, ℝ) →L[ℝ] ℂ := T.comp incl
  let q : Seminorm ℝ 𝓓_{K}(Fin d → ℝ, ℝ) := (normSeminorm ℝ ℂ).comp TK.toLinearMap
  have hq_cont : Continuous q := continuous_norm.comp TK.continuous
  have hws := ContDiffMapSupportedIn.withSeminorms' ℝ (Fin d → ℝ) ℝ ⊤ K
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous hws q hq_cont
  let m : ℕ := s.sup id
  refine ⟨m, (C : ℝ), C.coe_nonneg, ?_⟩
  intro g M hM hsupp hderiv
  let gK : 𝓓_{K}(Fin d → ℝ, ℝ) :=
    ContDiffMapSupportedIn.of_support_subset g.contDiff (subset_closure.trans hsupp)
  have hg_eq : incl gK = g := by
    ext x
    rfl
  have hnorm : ‖T g‖ = q gK := by
    rw [← hg_eq]
    rfl
  rw [hnorm]
  have h1 : q gK ≤ (C : ℝ) * (s.sup (ContDiffMapSupportedIn.supSeminorm ℝ (Fin d → ℝ) ℝ ⊤ K)) gK :=
    hC gK
  have hsup_le : (s.sup (ContDiffMapSupportedIn.supSeminorm ℝ (Fin d → ℝ) ℝ ⊤ K)) gK ≤ M := by
    refine Seminorm.finset_sup_apply_le hM fun j hj => ?_
    change ((Finset.Iic j).sup (ContDiffMapSupportedIn.seminorm ℝ (Fin d → ℝ) ℝ ⊤ K)) gK ≤ M
    refine Seminorm.finset_sup_apply_le hM fun i hi => ?_
    have hij : i ≤ j := Finset.mem_Iic.1 hi
    have hjm : j ≤ m := Finset.le_sup (f := id) hj
    rw [ContDiffMapSupportedIn.seminorm_top_le_iff ℝ hM]
    exact hderiv i (hij.trans hjm)
  exact h1.trans (mul_le_mul_of_nonneg_left hsup_le C.coe_nonneg)

-- Bound on iterated derivatives of convolution f ⋆ g when ‖f‖ ≤ 1
private lemma norm_iteratedFDeriv_convolution_right_le {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : LocallyIntegrable f volume) (hfb : ∀ t, ‖f t‖ ≤ 1)
    (k : ℕ) :
    ∀ {F' F : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (L : ℝ →L[ℝ] F' →L[ℝ] F)
      {g : (Fin d → ℝ) → F'}, HasCompactSupport g → ContDiff ℝ (⊤ : ℕ∞) g →
      ∀ x : Fin d → ℝ,
        ‖iteratedFDeriv ℝ k (f ⋆[L, volume] g) x‖ ≤
          ‖L‖ * ∫ y, ‖iteratedFDeriv ℝ k g y‖ ∂volume := by
  induction k with
  | zero =>
    intro F' F _ _ _ _ _ _ L g hcg hg x
    rw [norm_iteratedFDeriv_zero]
    simp_rw [norm_iteratedFDeriv_zero]
    change ‖∫ t, L (f t) (g (x - t)) ∂volume‖ ≤ ‖L‖ * ∫ y, ‖g y‖ ∂volume
    have h1 : ‖∫ t, L (f t) (g (x - t)) ∂volume‖ ≤ ∫ t, ‖L (f t) (g (x - t))‖ ∂volume :=
      norm_integral_le_integral_norm _
    have hint1 : Integrable (fun t => ‖L (f t) (g (x - t))‖) volume :=
      (hcg.convolutionExists_right L hf hg.continuous x).norm
    have hint2 : Integrable (fun t => ‖L‖ * ‖g (x - t)‖) volume :=
      ((hg.continuous.integrable_of_hasCompactSupport hcg).norm.comp_sub_left x).const_mul ‖L‖
    have h2 : ∫ t, ‖L (f t) (g (x - t))‖ ∂volume ≤ ∫ t, ‖L‖ * ‖g (x - t)‖ ∂volume := by
      refine integral_mono hint1 hint2 fun t => ?_
      calc ‖L (f t) (g (x - t))‖
          ≤ ‖L (f t)‖ * ‖g (x - t)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖L‖ * ‖f t‖ * ‖g (x - t)‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖L‖ * 1 * ‖g (x - t)‖ := by gcongr; exact hfb t
        _ = ‖L‖ * ‖g (x - t)‖ := by ring
    have h3 : ∫ t, ‖L‖ * ‖g (x - t)‖ ∂volume = ‖L‖ * ∫ y, ‖g y‖ ∂volume := by
      rw [integral_const_mul, integral_sub_left_eq_self (fun y => ‖g y‖) volume x]
    exact h1.trans (h2.trans h3.le)
  | succ k ih =>
    intro F' F _ _ _ _ _ _ L g hcg hg x
    rw [← norm_iteratedFDeriv_fderiv]
    have hfderiv_eq : fderiv ℝ (f ⋆[L, volume] g) =
        f ⋆[L.precompR (Fin d → ℝ), volume] (fderiv ℝ g) := by
      ext y v
      have hfd := (hcg.hasFDerivAt_convolution_right L hf (hg.of_le (by simp)) y).fderiv
      rw [hfd]
    rw [hfderiv_eq]
    have hcg' : HasCompactSupport (fderiv ℝ g) := hcg.fderiv ℝ
    have hg' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    have hstep := ih (L.precompR (Fin d → ℝ)) hcg' hg' x
    have hnormL := ContinuousLinearMap.norm_precompR_le (Fin d → ℝ) L
    have hint_nonneg : 0 ≤ ∫ y, ‖iteratedFDeriv ℝ k (fderiv ℝ g) y‖ ∂volume :=
      integral_nonneg fun _ => norm_nonneg _
    have h4 := mul_le_mul_of_nonneg_right hnormL hint_nonneg
    simpa only [norm_iteratedFDeriv_fderiv] using hstep.trans h4

-- Existence of smooth cutoff family around a closed set Z
private lemma exists_cutoff_family {d : ℕ} (Z : Set (Fin d → ℝ)) (hZ_closed : IsClosed Z) :
    ∃ (χ : ℝ → (Fin d → ℝ) → ℝ),
      (∀ ε > 0, ContDiff ℝ (⊤ : ℕ∞) (χ ε)) ∧
      (∀ ε > 0, ∀ x, infDist x Z ≤ ε → χ ε x = 1) ∧
      (∀ ε > 0, ∀ x, 2 * ε ≤ infDist x Z → χ ε x = 0) ∧
      (∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ x,
        ‖iteratedFDeriv ℝ k (χ ε) x‖ ≤ C * ε⁻¹ ^ k) := by
  let b : ContDiffBump (0 : Fin d → ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let ρ₀ : (Fin d → ℝ) → ℝ := b.normed volume
  have hρ₀_cd : ContDiff ℝ (⊤ : ℕ∞) ρ₀ := b.contDiff_normed
  have hρ₀_cs : HasCompactSupport ρ₀ := b.hasCompactSupport_normed
  have hρ₀_int : ∫ y, ρ₀ y ∂volume = 1 := b.integral_normed
  have hρ₀_supp : ∀ y, (1 / 4 : ℝ) < ‖y‖ → ρ₀ y = 0 := by
    intro y hy
    have hnot : y ∉ tsupport ρ₀ := by
      rw [b.tsupport_normed_eq (μ := volume), mem_closedBall_zero_iff]
      exact not_le.2 hy
    exact image_eq_zero_of_notMem_tsupport hnot
  let ρ : ℝ → (Fin d → ℝ) → ℝ := fun ε y => (ε⁻¹ ^ d) * ρ₀ (ε⁻¹ • y)
  let A : ℝ → Set (Fin d → ℝ) := fun ε => {y | infDist y Z ≤ (3 / 2 : ℝ) * ε}
  let indA : ℝ → (Fin d → ℝ) → ℝ := fun ε => (A ε).indicator (fun _ => (1 : ℝ))
  let χ : ℝ → (Fin d → ℝ) → ℝ := fun ε =>
    indA ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ ε
  have hA_closed : ∀ ε, IsClosed (A ε) := fun ε =>
    isClosed_le (continuous_infDist_pt Z) continuous_const
  have hindA_loc : ∀ ε, LocallyIntegrable (indA ε) volume := by
    intro ε
    refine LocallyIntegrable.indicator ?_ (hA_closed ε).measurableSet
    exact continuous_const.locallyIntegrable
  have hindA_bound : ∀ ε t, ‖indA ε t‖ ≤ 1 := by
    intro ε t
    by_cases ht : t ∈ A ε
    · simp [indA, ht]
    · simp [indA, ht]
  have hρ_cd : ∀ ε > 0, ContDiff ℝ (⊤ : ℕ∞) (ρ ε) := by
    intro ε _
    exact contDiff_const.mul (hρ₀_cd.comp (contDiff_id.const_smul ε⁻¹))
  have hρ_cs : ∀ ε > 0, HasCompactSupport (ρ ε) := by
    intro ε hε
    have h1 : HasCompactSupport (fun y : Fin d → ℝ => ρ₀ (ε⁻¹ • y)) :=
      hρ₀_cs.comp_homeomorph (Homeomorph.smul (Units.mk0 ε⁻¹ (inv_ne_zero hε.ne')))
    exact h1.mul_left
  have hρ_supp : ∀ ε > 0, ∀ y, ε / 4 < ‖y‖ → ρ ε y = 0 := by
    intro ε hε y hy
    have hnorm : (1 / 4 : ℝ) < ‖ε⁻¹ • y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε)]
      rw [inv_mul_eq_div, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hε]
      linarith
    simp [ρ, hρ₀_supp _ hnorm]
  have hρ_int : ∀ ε > 0, ∫ y, ρ ε y ∂volume = 1 := by
    intro ε hε
    change ∫ y, (ε⁻¹ ^ d) * ρ₀ (ε⁻¹ • y) ∂volume = 1
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume ρ₀ hε.le]
    simp only [Module.finrank_fin_fun, smul_eq_mul, hρ₀_int, mul_one]
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero d hε.ne')]
  refine ⟨χ, ?_, ?_, ?_, ?_⟩
  · intro ε hε
    exact (hρ_cs ε hε).contDiff_convolution_right _ (hindA_loc ε) (hρ_cd ε hε)
  · intro ε hε x hx
    change ∫ t, indA ε t * ρ ε (x - t) ∂volume = 1
    have h_eq : ∀ t, indA ε t * ρ ε (x - t) = ρ ε (x - t) := by
      intro t
      by_cases hdist : ‖x - t‖ ≤ ε / 4
      · have htA : t ∈ A ε := by
          have htri : infDist t Z ≤ infDist x Z + dist t x := infDist_le_infDist_add_dist
          rw [dist_comm, dist_eq_norm] at htri
          change infDist t Z ≤ (3 / 2 : ℝ) * ε
          linarith
        simp [indA, htA]
      · push_neg at hdist
        simp [hρ_supp ε hε (x - t) hdist]
    simp_rw [h_eq]
    rw [integral_sub_left_eq_self (ρ ε) volume x, hρ_int ε hε]
  · intro ε hε x hx
    change ∫ t, indA ε t * ρ ε (x - t) ∂volume = 0
    have h_eq : ∀ t, indA ε t * ρ ε (x - t) = 0 := by
      intro t
      by_cases hdist : ‖x - t‖ ≤ ε / 4
      · have htA : t ∉ A ε := by
          have htri : infDist x Z ≤ infDist t Z + dist x t := infDist_le_infDist_add_dist
          rw [dist_eq_norm] at htri
          change ¬ (infDist t Z ≤ (3 / 2 : ℝ) * ε)
          linarith
        simp [indA, htA]
      · push_neg at hdist
        simp [hρ_supp ε hε (x - t) hdist]
    simp_rw [h_eq]
    simp
  · intro k
    let C : ℝ := ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ *
      ∫ u, ‖iteratedFDeriv ℝ k ρ₀ u‖ ∂volume
    refine ⟨C, mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _), ?_⟩
    intro ε hε x
    have hconv := norm_iteratedFDeriv_convolution_right_le (hindA_loc ε) (hindA_bound ε) k
      (ContinuousLinearMap.lsmul ℝ ℝ) (hρ_cs ε hε) (hρ_cd ε hε) x
    have hpt : ∀ y, ‖iteratedFDeriv ℝ k (ρ ε) y‖ ≤
        (ε⁻¹ ^ d) * (ε⁻¹ ^ k) * ‖iteratedFDeriv ℝ k ρ₀ (ε⁻¹ • y)‖ := by
      intro y
      let S : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := ε⁻¹ • ContinuousLinearMap.id ℝ (Fin d → ℝ)
      have hρ_eq : ρ ε = (ε⁻¹ ^ d) • (ρ₀ ∘ S) := by
        ext z
        simp [ρ, S]
      rw [hρ_eq, iteratedFDeriv_const_smul_apply (((hρ₀_cd.comp S.contDiff).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt)]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.2 hε.le) d)]
      rw [S.iteratedFDeriv_comp_right hρ₀_cd y (WithTop.coe_le_coe.2 le_top)]
      have hS_norm : ‖S‖ ≤ ε⁻¹ := by
        calc ‖S‖ = ‖ε⁻¹‖ * ‖ContinuousLinearMap.id ℝ (Fin d → ℝ)‖ := norm_smul _ _
          _ ≤ ‖ε⁻¹‖ * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
          _ = ε⁻¹ := by rw [mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε)]
      have hcomp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ k ρ₀ (S y)) (fun _ : Fin k => S)
      have hprod : ∏ _ : Fin k, ‖S‖ ≤ ε⁻¹ ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_pow_left₀ (norm_nonneg _) hS_norm k
      calc ε⁻¹ ^ d * ‖(iteratedFDeriv ℝ k ρ₀ (S y)).compContinuousLinearMap (fun _ => S)‖
          ≤ ε⁻¹ ^ d * (‖iteratedFDeriv ℝ k ρ₀ (S y)‖ * ∏ _ : Fin k, ‖S‖) := by gcongr
        _ ≤ ε⁻¹ ^ d * (‖iteratedFDeriv ℝ k ρ₀ (S y)‖ * ε⁻¹ ^ k) := by gcongr
        _ = ε⁻¹ ^ d * ε⁻¹ ^ k * ‖iteratedFDeriv ℝ k ρ₀ (ε⁻¹ • y)‖ := by simp [S]; ring
    have hint1 : Integrable (fun y => ‖iteratedFDeriv ℝ k (ρ ε) y‖) volume := by
      have hcd : Continuous (iteratedFDeriv ℝ k (ρ ε)) :=
        (hρ_cd ε hε).continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)
      have hcs : HasCompactSupport (iteratedFDeriv ℝ k (ρ ε)) := (hρ_cs ε hε).iteratedFDeriv k
      exact (hcd.integrable_of_hasCompactSupport hcs).norm
    have hint2 : Integrable (fun y => (ε⁻¹ ^ d) * (ε⁻¹ ^ k) * ‖iteratedFDeriv ℝ k ρ₀ (ε⁻¹ • y)‖) volume := by
      have hcd : Continuous (iteratedFDeriv ℝ k ρ₀) :=
        hρ₀_cd.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)
      have hcs : HasCompactSupport (iteratedFDeriv ℝ k ρ₀) := hρ₀_cs.iteratedFDeriv k
      have hint0 : Integrable (fun u => ‖iteratedFDeriv ℝ k ρ₀ u‖) volume :=
        (hcd.integrable_of_hasCompactSupport hcs).norm
      have hcomp : Integrable (fun y => ‖iteratedFDeriv ℝ k ρ₀ (ε⁻¹ • y)‖) volume :=
        hint0.comp_smul (inv_ne_zero hε.ne')
      exact hcomp.const_mul _
    have hint_le : ∫ y, ‖iteratedFDeriv ℝ k (ρ ε) y‖ ∂volume ≤
        ε⁻¹ ^ k * ∫ u, ‖iteratedFDeriv ℝ k ρ₀ u‖ ∂volume := by
      calc ∫ y, ‖iteratedFDeriv ℝ k (ρ ε) y‖ ∂volume
          ≤ ∫ y, (ε⁻¹ ^ d) * (ε⁻¹ ^ k) * ‖iteratedFDeriv ℝ k ρ₀ (ε⁻¹ • y)‖ ∂volume :=
            integral_mono hint1 hint2 hpt
        _ = (ε⁻¹ ^ d) * (ε⁻¹ ^ k) * ∫ y, ‖iteratedFDeriv ℝ k ρ₀ (ε⁻¹ • y)‖ ∂volume :=
            integral_const_mul _ _
        _ = (ε⁻¹ ^ d) * (ε⁻¹ ^ k) * (ε ^ d * ∫ u, ‖iteratedFDeriv ℝ k ρ₀ u‖ ∂volume) := by
            rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun u => ‖iteratedFDeriv ℝ k ρ₀ u‖) hε.le]
            simp [Module.finrank_fin_fun]
        _ = ε⁻¹ ^ k * ∫ u, ‖iteratedFDeriv ℝ k ρ₀ u‖ ∂volume := by
            have : ε⁻¹ ^ d * ε ^ d = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero d hε.ne')]
            calc ε⁻¹ ^ d * ε⁻¹ ^ k * (ε ^ d * ∫ u, ‖iteratedFDeriv ℝ k ρ₀ u‖ ∂volume)
                = (ε⁻¹ ^ d * ε ^ d) * (ε⁻¹ ^ k * ∫ u, ‖iteratedFDeriv ℝ k ρ₀ u‖ ∂volume) := by ring
              _ = ε⁻¹ ^ k * ∫ u, ‖iteratedFDeriv ℝ k ρ₀ u‖ ∂volume := by rw [this, one_mul]
    calc ‖iteratedFDeriv ℝ k (χ ε) x‖
        ≤ ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ * ∫ y, ‖iteratedFDeriv ℝ k (ρ ε) y‖ ∂volume := hconv
      _ ≤ ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ * (ε⁻¹ ^ k * ∫ u, ‖iteratedFDeriv ℝ k ρ₀ u‖ ∂volume) := by
          gcongr
      _ = C * ε⁻¹ ^ k := by dsimp [C]; ring

-- Derivative bound for f^n when |f x| ≤ δ ≤ 1
private lemma exists_pow_deriv_bound {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (K : Compacts (Fin d → ℝ)) :
    ∀ (n k : ℕ), ∃ B : ℝ, 0 ≤ B ∧
      ∀ (x : Fin d → ℝ), x ∈ K → ∀ (δ : ℝ), 0 ≤ δ → δ ≤ 1 → |f x| ≤ δ →
        ‖iteratedFDeriv ℝ k (fun y => f y ^ n) x‖ ≤ B * δ ^ (n - k) := by
  intro n
  induction n with
  | zero =>
    intro k
    refine ⟨1, zero_le_one, fun x _ δ _ _ _ => ?_⟩
    simp only [pow_zero, Nat.zero_sub, mul_one]
    rcases k with _ | k
    · simp [norm_iteratedFDeriv_zero]
    · simp [iteratedFDeriv_const_of_ne]
  | succ n ih =>
    intro k
    have hchoose : ∀ i ∈ Finset.range (k + 1), ∃ B_i : ℝ, 0 ≤ B_i ∧
        ∀ x ∈ K, ∀ δ, 0 ≤ δ → δ ≤ 1 → |f x| ≤ δ →
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
            ‖iteratedFDeriv ℝ (k - i) (fun y => f y ^ n) x‖ ≤ B_i * δ ^ (n + 1 - k) := by
      intro i hi
      obtain ⟨Bn, hBn_nn, hBn⟩ := ih (k - i)
      rcases i with _ | i
      · refine ⟨(k.choose 0 : ℝ) * Bn, mul_nonneg (Nat.cast_nonneg _) hBn_nn, ?_⟩
        intro x hx δ hδ0 hδ1 hfx
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.sub_zero]
        have h1 : ‖iteratedFDeriv ℝ k (fun y => f y ^ n) x‖ ≤ Bn * δ ^ (n - k) := by
          simpa only [Nat.sub_zero] using hBn x hx δ hδ0 hδ1 hfx
        have hexp : n + 1 - k ≤ 1 + (n - k) := by omega
        have hpow : δ ^ (1 + (n - k)) ≤ δ ^ (n + 1 - k) :=
          pow_le_pow_of_le_one hδ0 hδ1 hexp
        calc (k.choose 0 : ℝ) * |f x| * ‖iteratedFDeriv ℝ k (fun y => f y ^ n) x‖
            ≤ (k.choose 0 : ℝ) * δ * (Bn * δ ^ (n - k)) := by gcongr
          _ = (k.choose 0 : ℝ) * Bn * δ ^ (1 + (n - k)) := by rw [pow_add, pow_one]; ring
          _ ≤ (k.choose 0 : ℝ) * Bn * δ ^ (n + 1 - k) := by gcongr
      · have hik : i + 1 ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hcont : Continuous (fun x => ‖iteratedFDeriv ℝ (i + 1) f x‖) :=
          continuous_norm.comp (hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top))
        obtain ⟨M, hM⟩ := K.isCompact.exists_bound_of_continuousOn hcont.continuousOn
        let M' := max M 0
        refine ⟨(k.choose (i + 1) : ℝ) * M' * Bn,
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) hBn_nn, ?_⟩
        intro x hx δ hδ0 hδ1 hfx
        have hfx' : ‖iteratedFDeriv ℝ (i + 1) f x‖ ≤ M' := by
          have := hM x hx
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
          exact this.trans (le_max_left _ _)
        have h1 := hBn x hx δ hδ0 hδ1 hfx
        have hexp : n + 1 - k ≤ n - (k - (i + 1)) := by omega
        have hpow : δ ^ (n - (k - (i + 1))) ≤ δ ^ (n + 1 - k) :=
          pow_le_pow_of_le_one hδ0 hδ1 hexp
        calc (k.choose (i + 1) : ℝ) * ‖iteratedFDeriv ℝ (i + 1) f x‖ *
              ‖iteratedFDeriv ℝ (k - (i + 1)) (fun y => f y ^ n) x‖
            ≤ (k.choose (i + 1) : ℝ) * M' * (Bn * δ ^ (n - (k - (i + 1)))) := by gcongr
          _ = (k.choose (i + 1) : ℝ) * M' * Bn * δ ^ (n - (k - (i + 1))) := by ring
          _ ≤ (k.choose (i + 1) : ℝ) * M' * Bn * δ ^ (n + 1 - k) := by gcongr
    choose B_i hBi_nn hBi using hchoose
    refine ⟨∑ i ∈ (Finset.range (k + 1)).attach, B_i i.1 i.2,
      Finset.sum_nonneg fun i _ => hBi_nn i.1 i.2, ?_⟩
    intro x hx δ hδ0 hδ1 hfx
    have hpow_eq : (fun y => f y ^ (n + 1)) = (fun y => f y * f y ^ n) := by
      ext y; rw [pow_succ']
    rw [hpow_eq]
    have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞)) (n := k) hf (hf.pow n) x
      (WithTop.coe_le_coe.2 le_top)
    calc ‖iteratedFDeriv ℝ k (fun y => f y * f y ^ n) x‖
        ≤ ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
              ‖iteratedFDeriv ℝ (k - i) (fun y => f y ^ n) x‖ := hmul
      _ = ∑ i ∈ (Finset.range (k + 1)).attach,
            (k.choose i.1 : ℝ) * ‖iteratedFDeriv ℝ i.1 f x‖ *
              ‖iteratedFDeriv ℝ (k - i.1) (fun y => f y ^ n) x‖ := (Finset.sum_attach _ _).symm
      _ ≤ ∑ i ∈ (Finset.range (k + 1)).attach, B_i i.1 i.2 * δ ^ (n + 1 - k) :=
          Finset.sum_le_sum fun i _ => hBi i.1 i.2 x hx δ hδ0 hδ1 hfx
      _ = (∑ i ∈ (Finset.range (k + 1)).attach, B_i i.1 i.2) * δ ^ (n + 1 - k) :=
          (Finset.sum_mul _ _ _).symm

-- Forward direction: IsVanishingOn implies RHS
private lemma rhs_of_isVanishingOn {d : ℕ} (p : MvPolynomial (Fin d) ℂ)
    (T : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℂ))
    (hvan : Distribution.IsVanishingOn T {x | evaluate p x ≠ 0}) :
    ∀ K : Compacts (Fin d → ℝ), ∃ N : ℕ, 0 < N ∧
      ∀ φ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ),
        tsupport φ ⊆ K → (∀ x, ψ x = definingFunction p x ^ N * φ x) → T ψ = 0 := by
  intro K
  obtain ⟨m, C_T, hCT_nn, hT_bound⟩ := exists_order_bound T K
  refine ⟨m + 1, Nat.succ_pos m, ?_⟩
  intro φ ψ hφ_supp hψ_eq
  let f := definingFunction p
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_definingFunction p
  let Z : Set (Fin d → ℝ) := {x | evaluate p x = 0}
  have hZ_compl : Zᶜ = {x | evaluate p x ≠ 0} := by ext x; simp [Z]
  have hZ_closed : IsClosed Z :=
    isClosed_eq (contDiff_evaluate p).continuous continuous_const
  by_cases hZ_empty : Z = ∅
  · have hψ_sub : tsupport ψ ⊆ {x | evaluate p x ≠ 0} := by
      rw [← hZ_compl, hZ_empty, compl_empty]
      exact subset_univ _
    exact hvan ψ hψ_sub
  have hZ_ne : Z.Nonempty := nonempty_iff_ne_empty.2 hZ_empty
  -- Lipschitz constant for f on a closed ball containing the 1-neighborhood of K
  obtain ⟨R, hKR⟩ := K.isCompact.isBounded.subset_closedBall (0 : Fin d → ℝ)
  let R1 : ℝ := max R 0 + 1
  have hR1_pos : 0 < R1 := by positivity
  have hcb_compact : IsCompact (closedBall (0 : Fin d → ℝ) R1) := isCompact_closedBall _ _
  have hfd_cont : Continuous (fun x => ‖fderiv ℝ f x‖) :=
    continuous_norm.comp (hf.continuous_fderiv (by simp))
  obtain ⟨L₀, hL₀⟩ := hcb_compact.exists_bound_of_continuousOn hfd_cont.continuousOn
  let L : ℝ := max L₀ 0
  have hL_nn : 0 ≤ L := le_max_right _ _
  have hlip : ∀ x ∈ K, ∀ ε, 0 < ε → ε ≤ 1 / 2 → infDist x Z ≤ 2 * ε → |f x| ≤ 2 * L * ε := by
    intro x hx ε hε0 hε1 hdist
    obtain ⟨y, hyZ, hydist⟩ := hZ_closed.exists_infDist_eq_dist hZ_ne x
    have hx_ball : x ∈ closedBall (0 : Fin d → ℝ) R1 := by
      have hxR : x ∈ closedBall (0 : Fin d → ℝ) R := hKR hx
      rw [mem_closedBall] at hxR ⊢
      linarith [le_max_left R 0]
    have hy_ball : y ∈ closedBall (0 : Fin d → ℝ) R1 := by
      have hxR : x ∈ closedBall (0 : Fin d → ℝ) R := hKR hx
      rw [mem_closedBall] at hxR ⊢
      have hxy : dist y x ≤ 1 := by rw [dist_comm, ← hydist]; linarith
      calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle _ _ _
        _ ≤ 1 + R := by linarith
        _ ≤ R1 := by linarith [le_max_left R 0]
    have hfy : f y = 0 := (definingFunction_eq_zero_iff p y).2 hyZ
    have hmvt : ‖f x - f y‖ ≤ L * ‖x - y‖ := by
      refine (convex_closedBall (0 : Fin d → ℝ) R1).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hf.differentiable (by simp) z) (fun z hz => ?_) hy_ball hx_ball
      have := hL₀ z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)
    rw [hfy, sub_zero, Real.norm_eq_abs, ← dist_eq_norm, ← hydist] at hmvt
    calc |f x| ≤ L * infDist x Z := hmvt
      _ ≤ L * (2 * ε) := mul_le_mul_of_nonneg_left hdist hL_nn
      _ = 2 * L * ε := by ring
  -- Derivative bounds for ψ = f^(m+1) * φ on K
  have hψ_bound : ∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ x ∈ K, ∀ δ, 0 ≤ δ → δ ≤ 1 → |f x| ≤ δ →
        ‖iteratedFDeriv ℝ r ψ x‖ ≤ B * δ ^ (m + 1 - r) := by
    intro r
    have hterm : ∀ i ∈ Finset.range (r + 1), ∃ B_i : ℝ, 0 ≤ B_i ∧
        ∀ x ∈ K, ∀ δ, 0 ≤ δ → δ ≤ 1 → |f x| ≤ δ →
          (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => f y ^ (m + 1)) x‖ *
            ‖iteratedFDeriv ℝ (r - i) φ x‖ ≤ B_i * δ ^ (m + 1 - r) := by
      intro i hi
      have hir : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      obtain ⟨Bf, hBf_nn, hBf⟩ := exists_pow_deriv_bound hf K (m + 1) i
      have hcont : Continuous (fun x => ‖iteratedFDeriv ℝ (r - i) φ x‖) :=
        continuous_norm.comp (φ.contDiff.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top))
      obtain ⟨Mφ, hMφ⟩ := K.isCompact.exists_bound_of_continuousOn hcont.continuousOn
      let Mφ' := max Mφ 0
      refine ⟨(r.choose i : ℝ) * Bf * Mφ',
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hBf_nn) (le_max_right _ _), ?_⟩
      intro x hx δ hδ0 hδ1 hfx
      have h1 := hBf x hx δ hδ0 hδ1 hfx
      have h2 : ‖iteratedFDeriv ℝ (r - i) φ x‖ ≤ Mφ' := by
        have := hMφ x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
        exact this.trans (le_max_left _ _)
      have hexp : m + 1 - r ≤ m + 1 - i := by omega
      have hpow : δ ^ (m + 1 - i) ≤ δ ^ (m + 1 - r) := pow_le_pow_of_le_one hδ0 hδ1 hexp
      calc (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => f y ^ (m + 1)) x‖ *
            ‖iteratedFDeriv ℝ (r - i) φ x‖
          ≤ (r.choose i : ℝ) * (Bf * δ ^ (m + 1 - i)) * Mφ' := by gcongr
        _ = (r.choose i : ℝ) * Bf * Mφ' * δ ^ (m + 1 - i) := by ring
        _ ≤ (r.choose i : ℝ) * Bf * Mφ' * δ ^ (m + 1 - r) := by gcongr
    choose B_i hBi_nn hBi using hterm
    refine ⟨∑ i ∈ (Finset.range (r + 1)).attach, B_i i.1 i.2,
      Finset.sum_nonneg fun i _ => hBi_nn i.1 i.2, ?_⟩
    intro x hx δ hδ0 hδ1 hfx
    have hψ_fun : (ψ : (Fin d → ℝ) → ℝ) = fun y => f y ^ (m + 1) * φ y := funext hψ_eq
    rw [hψ_fun]
    have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞)) (n := r) (hf.pow (m + 1)) φ.contDiff x
      (WithTop.coe_le_coe.2 le_top)
    calc ‖iteratedFDeriv ℝ r (fun y => f y ^ (m + 1) * φ y) x‖
        ≤ ∑ i ∈ Finset.range (r + 1),
            (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => f y ^ (m + 1)) x‖ *
              ‖iteratedFDeriv ℝ (r - i) φ x‖ := hmul
      _ = ∑ i ∈ (Finset.range (r + 1)).attach,
            (r.choose i.1 : ℝ) * ‖iteratedFDeriv ℝ i.1 (fun y => f y ^ (m + 1)) x‖ *
              ‖iteratedFDeriv ℝ (r - i.1) φ x‖ := (Finset.sum_attach _ _).symm
      _ ≤ ∑ i ∈ (Finset.range (r + 1)).attach, B_i i.1 i.2 * δ ^ (m + 1 - r) :=
          Finset.sum_le_sum fun i _ => hBi i.1 i.2 x hx δ hδ0 hδ1 hfx
      _ = (∑ i ∈ (Finset.range (r + 1)).attach, B_i i.1 i.2) * δ ^ (m + 1 - r) :=
          (Finset.sum_mul _ _ _).symm
  -- Smooth cutoff family
  obtain ⟨χ, hχ_cd, hχ_one, hχ_zero, hχ_deriv⟩ := exists_cutoff_family Z hZ_closed
  choose C_χ hCχ_nn hCχ using hχ_deriv
  choose B_ψ hBψ_nn hBψ using hψ_bound
  let c : ℝ := max (2 * L) 1
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h2L_le_c : 2 * L ≤ c := le_max_left _ _
  -- Uniform constant D for all k ≤ m
  let D_k : ℕ → ℝ := fun k =>
    ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * C_χ j * B_ψ (k - j) * c ^ (m + 1 - (k - j))
  let D : ℝ := (Finset.Iic m).sup' ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩ D_k
  have hD_nn : 0 ≤ D := by
    have h0 : 0 ≤ D_k 0 :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCχ_nn j)) (hBψ_nn _))
          (pow_nonneg hc_pos.le _)
    exact h0.trans (Finset.le_sup' D_k (Finset.mem_Iic.2 (Nat.zero_le m)))
  have hψ_supp : tsupport ψ ⊆ K := by
    have hsub : support ψ ⊆ support φ := by
      intro x hx
      simp only [mem_support, ne_eq] at hx ⊢
      intro h0
      apply hx
      rw [hψ_eq x, h0, mul_zero]
    exact (closure_mono hsub).trans hφ_supp
  -- Show ‖T ψ‖ ≤ C_T * D * ε for all small ε > 0
  have hmain_eps : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → c * ε ≤ 1 → ‖T ψ‖ ≤ C_T * (D * ε) := by
    intro ε hε0 hε1 hcε
    let g_fun : (Fin d → ℝ) → ℝ := fun x => χ ε x * ψ x
    have hg_supp_sub : support g_fun ⊆ support ψ := by
      intro x hx
      simp only [mem_support, ne_eq, g_fun] at hx ⊢
      intro h0
      apply hx
      simp [h0]
    have hg_tsupp_sub : tsupport g_fun ⊆ K :=
      (closure_mono hg_supp_sub).trans hψ_supp
    have hg_cs : HasCompactSupport g_fun :=
      ψ.hasCompactSupport.of_isClosed_subset isClosed_closure (closure_mono hg_supp_sub)
    let g : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) :=
      ⟨g_fun, (hχ_cd ε hε0).mul ψ.contDiff, hg_cs, subset_univ _⟩
    -- Show T (ψ - g) = 0 since tsupport (ψ - g) ⊆ Zᶜ
    have hdiff_zero : T (ψ - g) = 0 := by
      apply hvan
      intro x hx
      rw [← hZ_compl]
      intro hxZ
      have hnot : x ∉ tsupport (ψ - g : (Fin d → ℝ) → ℝ) := by
        have hopen : IsOpen {y | infDist y Z < ε} :=
          isOpen_lt (continuous_infDist_pt Z) continuous_const
        have hx_mem : x ∈ {y | infDist y Z < ε} := by
          simp [infDist_zero_of_mem hxZ, hε0]
        rw [notMem_tsupport_iff_eventuallyEq]
        filter_upwards [hopen.mem_nhds hx_mem] with y hy
        have hχy : χ ε y = 1 := hχ_one ε hε0 y (le_of_lt hy)
        change ψ y - χ ε y * ψ y = 0
        rw [hχy, one_mul, sub_self]
      exact hnot hx
    have hTeq : T ψ = T g := by
      have : T ψ - T g = 0 := by rw [← map_sub]; exact hdiff_zero
      exact sub_eq_zero.1 this
    rw [hTeq]
    apply hT_bound g (D * ε) (mul_nonneg hD_nn hε0.le) hg_tsupp_sub
    intro k hk x hxK
    by_cases hfar : 2 * ε < infDist x Z
    · have hopen : IsOpen {y | 2 * ε < infDist y Z} :=
        isOpen_lt continuous_const (continuous_infDist_pt Z)
      have hev : (g : (Fin d → ℝ) → ℝ) =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [hopen.mem_nhds hfar] with y hy
        change χ ε y * ψ y = 0
        rw [hχ_zero ε hε0 y (le_of_lt hy), zero_mul]
      rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev k).eq_of_nhds]
      have h0 : ‖iteratedFDeriv ℝ k (fun _ : Fin d → ℝ => (0 : ℝ)) x‖ = 0 := by
        rcases k with _ | k
        · simp [norm_iteratedFDeriv_zero]
        · simp [iteratedFDeriv_const_of_ne]
      rw [h0]
      exact mul_nonneg hD_nn hε0.le
    · push_neg at hfar
      have hfx : |f x| ≤ c * ε :=
        (hlip x hxK ε hε0 hε1 hfar).trans (mul_le_mul_of_nonneg_right h2L_le_c hε0.le)
      have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞)) (n := k) (hχ_cd ε hε0) ψ.contDiff x
        (WithTop.coe_le_coe.2 le_top)
      have hε_le1 : ε ≤ 1 := by linarith
      have hsum_le : ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j (χ ε) x‖ *
              ‖iteratedFDeriv ℝ (k - j) ψ x‖ ≤ D_k k * ε := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have h1 := hCχ j ε hε0 x
        have h2 := hBψ (k - j) x hxK (c * ε) (mul_nonneg hc_pos.le hε0.le) hcε hfx
        have hexp_eq : m + 1 - (k - j) = (m + 1 - k) + j := by omega
        have hexp_ge : 1 ≤ m + 1 - k := by omega
        have hε_pow : ε ^ (m + 1 - k) ≤ ε := by
          calc ε ^ (m + 1 - k) ≤ ε ^ 1 := pow_le_pow_of_le_one hε0.le hε_le1 hexp_ge
            _ = ε := pow_one ε
        have hpow_simp : ε⁻¹ ^ j * (c * ε) ^ (m + 1 - (k - j)) =
            c ^ (m + 1 - (k - j)) * ε ^ (m + 1 - k) := by
          rw [mul_pow, hexp_eq, pow_add ε (m + 1 - k) j]
          have hinv : ε⁻¹ ^ j * ε ^ j = 1 := by
            rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero j hε0.ne')]
          calc ε⁻¹ ^ j * (c ^ (m + 1 - k + j) * (ε ^ (m + 1 - k) * ε ^ j))
              = (ε⁻¹ ^ j * ε ^ j) * (c ^ (m + 1 - k + j) * ε ^ (m + 1 - k)) := by ring
            _ = c ^ (m + 1 - k + j) * ε ^ (m + 1 - k) := by rw [hinv, one_mul]
        calc (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j (χ ε) x‖ * ‖iteratedFDeriv ℝ (k - j) ψ x‖
            ≤ (k.choose j : ℝ) * (C_χ j * ε⁻¹ ^ j) *
                (B_ψ (k - j) * (c * ε) ^ (m + 1 - (k - j))) := by
              gcongr
              exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hCχ_nn j) (pow_nonneg (inv_nonneg.2 hε0.le) j))
          _ = (k.choose j : ℝ) * C_χ j * B_ψ (k - j) *
                (ε⁻¹ ^ j * (c * ε) ^ (m + 1 - (k - j))) := by ring
          _ = (k.choose j : ℝ) * C_χ j * B_ψ (k - j) *
                (c ^ (m + 1 - (k - j)) * ε ^ (m + 1 - k)) := by rw [hpow_simp]
          _ ≤ (k.choose j : ℝ) * C_χ j * B_ψ (k - j) *
                (c ^ (m + 1 - (k - j)) * ε) := by
              gcongr
              exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCχ_nn j)) (hBψ_nn (k - j))
          _ = (k.choose j : ℝ) * C_χ j * B_ψ (k - j) * c ^ (m + 1 - (k - j)) * ε := by ring
      have hDk_le : D_k k ≤ D := Finset.le_sup' D_k (Finset.mem_Iic.2 hk)
      exact hmul.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hDk_le hε0.le))
  -- Conclude T ψ = 0 by letting ε → 0
  have hnorm_zero : ‖T ψ‖ ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    let M : ℝ := C_T * D + 1
    have hM_pos : 0 < M := by positivity
    let ε : ℝ := min (1 / 2) (min (1 / c) (‖T ψ‖ / (2 * M)))
    have hε0 : 0 < ε := by
      refine lt_min (by norm_num) (lt_min (div_pos one_pos hc_pos) (div_pos hpos (by positivity)))
    have hε1 : ε ≤ 1 / 2 := min_le_left _ _
    have hcε : c * ε ≤ 1 := by
      have : ε ≤ 1 / c := (min_le_right _ _).trans (min_le_left _ _)
      calc c * ε ≤ c * (1 / c) := mul_le_mul_of_nonneg_left this hc_pos.le
        _ = 1 := mul_one_div_cancel hc_pos.ne'
    have hε_small : ε ≤ ‖T ψ‖ / (2 * M) := (min_le_right _ _).trans (min_le_right _ _)
    have hbound := hmain_eps ε hε0 hε1 hcε
    have h1 : C_T * (D * ε) = C_T * D * ε := by ring
    have h2 : C_T * D * ε ≤ M * ε := by
      have : C_T * D ≤ M := by linarith
      exact mul_le_mul_of_nonneg_right this hε0.le
    have h3 : M * ε ≤ ‖T ψ‖ / 2 := by
      calc M * ε ≤ M * (‖T ψ‖ / (2 * M)) := mul_le_mul_of_nonneg_left hε_small hM_pos.le
        _ = ‖T ψ‖ / 2 := by field_simp
    linarith
  exact norm_le_zero_iff.1 hnorm_zero

end OMA.P_mo_345017

theorem OMA.solution : type_of% @OMA.S_mo_345017.main := by
  intro d p T
  exact ⟨OMA.P_mo_345017.rhs_of_isVanishingOn p T, OMA.P_mo_345017.isVanishingOn_of_rhs p T⟩
