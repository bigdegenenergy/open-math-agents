import OMAStatements.S_mo_358386

open OMA.S_mo_358386
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing

namespace OMA.P_mo_358386

noncomputable section

private lemma conjIntEquiv_symm (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    (conjIntEquiv K).symm = conjIntEquiv K := by
  ext z
  dsimp only [conjIntEquiv]
  rw [NumberField.RingOfIntegers.mapRingEquiv_symm_apply,
    NumberField.RingOfIntegers.mapRingEquiv_apply]
  change (IsCMField.complexConj K).symm (z : K) = IsCMField.complexConj K (z : K)
  rw [AlgEquiv.symm_apply_eq]
  exact (IsCMField.complexConj_apply_apply K (z : K)).symm

private lemma map_conjHeightOne_asIdeal (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Ideal.map (conjIntEquiv K).toRingHom (conjHeightOne K v).asIdeal = v.asIdeal := by
  change Ideal.map (conjIntEquiv K).toRingHom
    (v.asIdeal.comap (conjIntEquiv K).symm.toRingHom) = v.asIdeal
  rw [conjIntEquiv_symm]
  exact Ideal.map_comap_eq_self_of_equiv (conjIntEquiv K) v.asIdeal

private lemma absNorm_conjHeightOne (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Ideal.absNorm (conjHeightOne K v).asIdeal = Ideal.absNorm v.asIdeal := by
  simp only [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr
    (Ideal.quotientEquiv (conjHeightOne K v).asIdeal v.asIdeal (conjIntEquiv K)
      (map_conjHeightOne_asIdeal K v).symm).toEquiv

private lemma valuation_conjHeightOne (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    (conjHeightOne K v).valuation K x = v.valuation K (conjRingEquiv K x) := by
  have hint : ∀ r : 𝓞 K,
      (conjHeightOne K v).intValuation r = v.intValuation (conjIntEquiv K r) := by
    intro r
    by_cases hr : r = 0
    · subst hr; simp
    · have hσr : conjIntEquiv K r ≠ 0 := by simp [hr]
      rw [(conjHeightOne K v).intValuation_eq_exp_neg_multiplicity hr,
        v.intValuation_eq_exp_neg_multiplicity hσr]
      have hdvd : ∀ n : ℕ,
          (conjHeightOne K v).asIdeal ^ n ∣ Ideal.span {r} ↔
            v.asIdeal ^ n ∣ Ideal.span {conjIntEquiv K r} := by
        intro n
        rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
          Ideal.span_singleton_le_iff_mem]
        have hmap : Ideal.map (conjIntEquiv K).toRingHom ((conjHeightOne K v).asIdeal ^ n) =
            v.asIdeal ^ n := by
          rw [Ideal.map_pow, map_conjHeightOne_asIdeal]
        constructor
        · intro h
          rw [← hmap]
          exact Ideal.mem_map_of_mem _ h
        · intro h
          rw [← hmap] at h
          rcases (Ideal.mem_map_iff_of_surjective _ (conjIntEquiv K).surjective).mp h with
            ⟨y, hy, hyr⟩
          have : y = r := (conjIntEquiv K).injective hyr
          exact this ▸ hy
      have hfm₁ : FiniteMultiplicity (conjHeightOne K v).asIdeal (Ideal.span {r}) :=
        FiniteMultiplicity.of_prime_left (conjHeightOne K v).prime
          (Submodule.span_singleton_eq_bot.mp.mt hr)
      have hfm₂ : FiniteMultiplicity v.asIdeal (Ideal.span {conjIntEquiv K r}) :=
        FiniteMultiplicity.of_prime_left v.prime (Submodule.span_singleton_eq_bot.mp.mt hσr)
      rw [WithZero.exp_inj, neg_inj, Int.natCast_inj]
      exact le_antisymm
        (hfm₂.le_multiplicity_of_pow_dvd <| (hdvd _).mp (pow_multiplicity_dvd _ _))
        (hfm₁.le_multiplicity_of_pow_dvd <| (hdvd _).mpr (pow_multiplicity_dvd _ _))
  rcases IsFractionRing.div_surjective (𝓞 K) x with ⟨a, b, hb, rfl⟩
  rw [map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, hint a, hint b]
  change v.intValuation (conjIntEquiv K a) / v.intValuation (conjIntEquiv K b) =
    v.valuation K (algebraMap (𝓞 K) K (conjIntEquiv K a) / algebraMap (𝓞 K) K (conjIntEquiv K b))
  rw [map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap]

private lemma continuous_withValConj (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (v : HeightOneSpectrum (𝓞 K)) : Continuous (withValConj K v) := by
  let v' := conjHeightOne K v
  refine continuous_of_continuousAt_zero (withValConj K v) ?_
  rw [ContinuousAt, map_zero,
    (Valued.hasBasis_nhds_zero _ _).tendsto_iff (Valued.hasBasis_nhds_zero _ _)]
  intro γ _
  obtain ⟨r, s, hr₀, hs₀, hr⟩ :=
    Valuation.restrict_exists_div_eq (Valued.v (R := WithVal (v.valuation K))) γ
  let r' : WithVal (v'.valuation K) := WithVal.toVal (v'.valuation K) (conjRingEquiv K r.ofVal)
  let s' : WithVal (v'.valuation K) := WithVal.toVal (v'.valuation K) (conjRingEquiv K s.ofVal)
  have hval_eq : ∀ y : WithVal (v'.valuation K), Valued.v (withValConj K v y) = Valued.v y :=
    fun y => (valuation_conjHeightOne K v y.ofVal).symm
  have hr'_eq : Valued.v r' = Valued.v r := by
    change v'.valuation K (conjRingEquiv K r.ofVal) = v.valuation K r.ofVal
    rw [valuation_conjHeightOne]
    exact congrArg (v.valuation K) (IsCMField.complexConj_apply_apply K r.ofVal)
  have hs'_eq : Valued.v s' = Valued.v s := by
    change v'.valuation K (conjRingEquiv K s.ofVal) = v.valuation K s.ofVal
    rw [valuation_conjHeightOne]
    exact congrArg (v.valuation K) (IsCMField.complexConj_apply_apply K s.ofVal)
  have hr'₀ : Valued.v.restrict r' ≠ 0 := by
    refine (Valuation.restrict_pos_iff Valued.v r').mpr ?_ |>.ne'
    rw [hr'_eq]
    exact hr₀
  have hs'₀ : Valued.v.restrict s' ≠ 0 := by
    refine (Valuation.restrict_pos_iff Valued.v s').mpr ?_ |>.ne'
    rw [hs'_eq]
    exact hs₀
  refine ⟨Units.mk0 (Valued.v.restrict r' / Valued.v.restrict s') (div_ne_zero hr'₀ hs'₀),
    trivial, ?_⟩
  intro x hx
  simp only [Set.mem_ofPred_eq, Units.val_mk0] at hx ⊢
  rw [Valuation.restrict_lt_iff_lt_embedding] at hx ⊢
  rw [map_div₀, Valuation.embedding_restrict, Valuation.embedding_restrict] at hx
  rw [← hr, map_div₀, Valuation.embedding_restrict, Valuation.embedding_restrict]
  rwa [hval_eq, ← hr'_eq, ← hs'_eq]

private lemma norm_adicConj (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : (conjHeightOne K v).adicCompletion K) :
    ‖adicConj K v x‖ = ‖x‖ := by
  let v' := conjHeightOne K v
  have hcont_adic : Continuous (adicConj K v) :=
    (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K v).comp <|
      UniformSpace.Completion.continuous_map.comp
        (HeightOneSpectrum.adicCompletion.continuous_toCompletion K v')
  have hdense : DenseRange ((HeightOneSpectrum.adicCompletion.ofCompletion (K := K) (v := v')) ∘
      ((↑) : WithVal (v'.valuation K) → (v'.valuation K).Completion)) :=
    (HeightOneSpectrum.adicCompletion.ofCompletion_surjective K v').denseRange.comp
      UniformSpace.Completion.denseRange_coe
      (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K v')
  have heq : (fun y : v'.adicCompletion K => ‖adicConj K v y‖) = (fun y => ‖y‖) := by
    refine hdense.equalizer (continuous_norm.comp hcont_adic) continuous_norm ?_
    funext a
    simp only [Function.comp_apply]
    have hadic : adicConj K v ((a.ofVal : K) : v'.adicCompletion K) =
        ((conjRingEquiv K a.ofVal : K) : v.adicCompletion K) := by
      apply HeightOneSpectrum.adicCompletion.ext
      change UniformSpace.Completion.map (withValConj K v) (a : (v'.valuation K).Completion) =
        (WithVal.toVal (v.valuation K) (conjRingEquiv K a.ofVal) : (v.valuation K).Completion)
      rw [UniformSpace.Completion.map_coe
        (uniformContinuous_addMonoidHom_of_continuous (continuous_withValConj K v))]
      rfl
    change ‖adicConj K v ((a.ofVal : K) : v'.adicCompletion K)‖ =
      ‖((a.ofVal : K) : v'.adicCompletion K)‖
    rw [hadic, NumberField.FinitePlace.norm_def, NumberField.FinitePlace.norm_def,
      HeightOneSpectrum.adicCompletion.valued_coe, HeightOneSpectrum.adicCompletion.valued_coe,
      valuation_conjHeightOne]
    congr 1
    have habs : (Ideal.absNorm v.asIdeal : NNReal) = (Ideal.absNorm v'.asIdeal : NNReal) := by
      exact_mod_cast (absNorm_conjHeightOne K v).symm
    cases hvx : v.valuation K (conjRingEquiv K a.ofVal) with
    | zero => simp
    | coe m =>
      simp only [WithZeroMulInt.toNNReal_neg_apply _ (WithZero.coe_ne_zero)]
      simp [habs]
  exact congrFun heq x

private lemma norm_infPlaceConj (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (w : InfinitePlace K) (x : w.Completion) :
    ‖infPlaceConj K w x‖ = ‖x‖ := by
  let f : WithAbs w.1 →+* WithAbs w.1 :=
    WithAbs.map w.1 w.1 (conjRingEquiv K).toRingHom
  have hiso : Isometry f := AddMonoidHomClass.isometry_of_norm f fun z => by
    simp only [f, WithAbs.norm_eq_apply_ofAbs, WithAbs.map_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, conjRingEquiv, RingEquiv.coe_mk]
    exact IsCMField.infinitePlace_complexConj K w z.ofAbs
  have hcont : Continuous (infPlaceConj K w) :=
    (InfinitePlace.Completion.continuous_ofCompletion w).comp <|
      UniformSpace.Completion.continuous_map.comp
        (InfinitePlace.Completion.continuous_toCompletion w)
  have hdense : DenseRange ((InfinitePlace.Completion.equiv w).symm ∘
      ((↑) : WithAbs w.1 → UniformSpace.Completion (WithAbs w.1))) :=
    (InfinitePlace.Completion.equiv w).symm.surjective.denseRange.comp
      UniformSpace.Completion.denseRange_coe
      (InfinitePlace.Completion.continuous_ofCompletion w)
  have heq : (fun y : w.Completion => ‖infPlaceConj K w y‖) = (fun y => ‖y‖) := by
    refine hdense.equalizer (continuous_norm.comp hcont) continuous_norm ?_
    funext a
    simp only [Function.comp_apply, infPlaceConj, RingHom.coe_comp, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, Equiv.apply_symm_apply]
    change ‖InfinitePlace.Completion.ofCompletion
      (UniformSpace.Completion.map f (a : UniformSpace.Completion (WithAbs w.1)))‖ =
      ‖InfinitePlace.Completion.ofCompletion (a : UniformSpace.Completion (WithAbs w.1))‖
    rw [UniformSpace.Completion.map_coe hiso.uniformContinuous,
      InfinitePlace.Completion.norm_ofCompletion, InfinitePlace.Completion.norm_ofCompletion,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    simp only [f, WithAbs.norm_eq_apply_ofAbs, WithAbs.map_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, conjRingEquiv, RingEquiv.coe_mk]
    exact IsCMField.infinitePlace_complexConj K w a.ofAbs
  exact congrFun heq x

private lemma ideleNorm_ideleConj (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (x : 𝔸[K]ˣ) : ideleNorm K (ideleConj K x) = ideleNorm K x := by
  dsimp only [ideleNorm, MonoidHom.coe_mk, OneHom.coe_mk]
  congr 1
  · simp only [InfiniteAdeleRing.norm_def]
    refine Finset.prod_congr rfl fun w _ => ?_
    change ‖infPlaceConj K w (adeleFst K x.1 w)‖ ^ w.mult = ‖adeleFst K x.1 w‖ ^ w.mult
    rw [norm_infPlaceConj]
  · calc
      (∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(adeleSnd K (ideleConj K x).1 v : v.adicCompletion K)‖)
          = ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖adicConj K v (adeleSnd K x.1 (conjHeightOne K v))‖ :=
            finprod_congr fun v => rfl
      _ = ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖adeleSnd K x.1 (conjHeightOne K v)‖ :=
            finprod_congr fun v => norm_adicConj K v _
      _ = ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖adeleSnd K x.1 v‖ :=
            finprod_comp_equiv
              (f := fun v : HeightOneSpectrum (𝓞 K) => ‖(adeleSnd K x.1 v : v.adicCompletion K)‖)
              (conjHeightOne K)

private lemma ideleNorm_nonneg (K : Type*) [Field K] [NumberField K] (x : 𝔸[K]ˣ) :
    0 ≤ ideleNorm K x := by
  dsimp only [ideleNorm, MonoidHom.coe_mk, OneHom.coe_mk]
  refine mul_nonneg ?_ (finprod_nonneg fun _ => norm_nonneg _)
  rw [InfiniteAdeleRing.norm_def]
  exact Finset.prod_nonneg fun w _ => pow_nonneg (norm_nonneg _) _

private lemma ideleNorm_pos (K : Type*) [Field K] [NumberField K] (x : 𝔸[K]ˣ) :
    0 < ideleNorm K x := by
  have hne : ideleNorm K x ≠ 0 := by
    intro h0
    have h1 : ideleNorm K (x * x⁻¹) = 1 := by simp
    rw [map_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  exact lt_of_le_of_ne (ideleNorm_nonneg K x) hne.symm

private lemma ideleNorm_principalIdele (K : Type*) [Field K] [NumberField K] (a : Kˣ) :
    ideleNorm K (principalIdele K a) = 1 := by
  dsimp only [ideleNorm, MonoidHom.coe_mk, OneHom.coe_mk]
  have hinf : ‖adeleFst K (principalIdele K a).1‖ = ∏ w : InfinitePlace K, w a.1 ^ w.mult := by
    rw [InfiniteAdeleRing.norm_def]
    refine Finset.prod_congr rfl fun w _ => ?_
    change ‖(a.1 : w.Completion)‖ ^ w.mult = w a.1 ^ w.mult
    rw [InfinitePlace.Completion.norm_coe]
    simp
  have hfin : (∏ᶠ v : HeightOneSpectrum (𝓞 K),
      ‖(adeleSnd K (principalIdele K a).1 v : v.adicCompletion K)‖) =
      ∏ᶠ w : FinitePlace K, w a.1 := by
    rw [← finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm]
    refine finprod_congr fun v => ?_
    change ‖(FinitePlace.embedding v a.1 : v.adicCompletion K)‖ =
      (FinitePlace.equivHeightOneSpectrum.symm v) a.1
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply]
  rw [hinf, hfin]
  exact NumberField.prod_abs_eq_one a.ne_zero

private lemma continuous_ideleNorm (K : Type*) [Field K] [NumberField K] :
    Continuous (ideleNorm K) := by
  have hinf : Continuous (fun x : 𝔸[K]ˣ => ‖adeleFst K x.1‖) := by
    have hfst : Continuous (fun x : 𝔸[K]ˣ => adeleFst K x.1) :=
      continuous_fst.comp Units.continuous_val
    simp_rw [InfiniteAdeleRing.norm_def]
    exact continuous_finset_prod Finset.univ fun w _ =>
      ((continuous_norm.comp ((continuous_apply w).comp hfst)).pow w.mult)
  let g : 𝔸[K]ˣ → ℝ := fun x =>
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(adeleSnd K x.1 v : v.adicCompletion K)‖
  have hg_mul : ∀ x y : 𝔸[K]ˣ, g (x * y) = g x * g y := by
    intro x y
    have hfin_supp : ∀ z : 𝔸[K]ˣ,
        (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) =>
          ‖(adeleSnd K z.1 v : v.adicCompletion K)‖).Finite := by
      intro z
      let zu : 𝔸ᶠ[K]ˣ := Units.map (adeleSnd K) z
      have hfin := FiniteAdeleRing.unitsEquiv_finite_valued_eq_one zu
      rw [Filter.eventually_cofinite] at hfin
      refine hfin.subset ?_
      intro v hv
      simp only [Function.mem_mulSupport, Set.mem_ofPred_eq] at hv ⊢
      intro h1
      change Valued.v (zu.1 v) = 1 at h1
      apply hv
      rw [NumberField.FinitePlace.norm_def]
      change (WithZeroMulInt.toNNReal _ (Valued.v (zu.1 v)) : ℝ) = 1
      rw [h1, map_one, NNReal.coe_one]
    dsimp only [g]
    rw [← finprod_mul_distrib (hfin_supp x) (hfin_supp y)]
    refine finprod_congr fun v => ?_
    change ‖(adeleSnd K x.1 * adeleSnd K y.1) v‖ = ‖adeleSnd K x.1 v‖ * ‖adeleSnd K y.1 v‖
    exact norm_mul _ _
  have hg_cont : Continuous g := by
    let O : Set 𝔸ᶠ[K] := {z | ∀ v : HeightOneSpectrum (𝓞 K), z v ∈ v.adicCompletionIntegers K}
    have hO : IsOpen O :=
      RestrictedProduct.isOpen_forall_mem fun v => Valued.isOpen_valuationSubring _
    have hcont_snd : Continuous (adeleSnd K) := continuous_snd
    let U : Set 𝔸[K]ˣ :=
      (fun u : 𝔸[K]ˣ => adeleSnd K u.1) ⁻¹' O ∩ (fun u : 𝔸[K]ˣ => adeleSnd K u⁻¹.1) ⁻¹' O
    have hU_open : IsOpen U :=
      (hO.preimage (hcont_snd.comp (Units.continuous_val (M := 𝔸[K])))).inter
        (hO.preimage (hcont_snd.comp (Units.continuous_coe_inv (M := 𝔸[K]))))
    have h1U : (1 : 𝔸[K]ˣ) ∈ U := by
      refine ⟨fun v => ?_, fun v => ?_⟩
      · exact OneMemClass.one_mem _
      · exact OneMemClass.one_mem _
    have hg_one : ∀ u ∈ U, g u = 1 := by
      intro u hu
      refine finprod_eq_one_of_forall_eq_one fun v => ?_
      have hle1 : Valued.v (adeleSnd K u.1 v) ≤ 1 := hu.1 v
      have hle2 : Valued.v (adeleSnd K u⁻¹.1 v) ≤ 1 := hu.2 v
      have hprod : Valued.v (adeleSnd K u.1 v) * Valued.v (adeleSnd K u⁻¹.1 v) = 1 := by
        rw [← map_mul]
        have hmul : adeleSnd K u.1 v * adeleSnd K u⁻¹.1 v = 1 := by
          have h1 : adeleSnd K (u.1 * u⁻¹.1) = 1 := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
          rw [map_mul] at h1
          exact congrArg (fun a : 𝔸ᶠ[K] => a v) h1
        rw [hmul, map_one]
      have heq1 : Valued.v (adeleSnd K u.1 v) = 1 := by
        refine le_antisymm hle1 ?_
        by_contra hlt
        push_neg at hlt
        have hne0 : Valued.v (adeleSnd K u⁻¹.1 v) ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hprod
          exact zero_ne_one hprod
        have hlt1 : Valued.v (adeleSnd K u.1 v) * Valued.v (adeleSnd K u⁻¹.1 v) <
            1 * Valued.v (adeleSnd K u⁻¹.1 v) :=
          mul_lt_mul_of_pos_right hlt (WithZero.pos_iff_ne_zero.mpr hne0)
        have hle1' : 1 * Valued.v (adeleSnd K u⁻¹.1 v) ≤ 1 := by simpa using hle2
        exact (lt_of_lt_of_le hlt1 hle1').ne hprod
      rw [NumberField.FinitePlace.norm_def, heq1, map_one, NNReal.coe_one]
    rw [continuous_iff_continuousAt]
    intro x₀
    let V : Set 𝔸[K]ˣ := (fun x : 𝔸[K]ˣ => x₀⁻¹ * x) ⁻¹' U
    have hV_open : IsOpen V := hU_open.preimage (continuous_const.mul continuous_id)
    have hx₀V : x₀ ∈ V := by
      change x₀⁻¹ * x₀ ∈ U
      simpa using h1U
    have hV_nhds : V ∈ nhds x₀ := hV_open.mem_nhds hx₀V
    refine (continuousAt_const (y := g x₀)).congr ?_
    filter_upwards [hV_nhds] with x hx
    have hgx : g x = g x₀ := by
      have : x = x₀ * (x₀⁻¹ * x) := by group
      rw [this, hg_mul, hg_one _ hx, mul_one]
    exact hgx.symm
  exact hinf.mul hg_cont

private def sqrtIdeleNorm (K : Type*) [Field K] [NumberField K] : 𝔸[K]ˣ →* ℂˣ where
  toFun x := Units.mk0 ((Real.sqrt (ideleNorm K x) : ℝ) : ℂ) (by
    exact_mod_cast (Real.sqrt_pos.mpr (ideleNorm_pos K x)).ne')
  map_one' := by
    apply Units.ext
    simp
  map_mul' x y := by
    apply Units.ext
    simp only [Units.val_mul, Units.val_mk0, map_mul,
      Real.sqrt_mul (ideleNorm_nonneg K x), Complex.ofReal_mul]

private lemma continuous_sqrtIdeleNorm (K : Type*) [Field K] [NumberField K] :
    Continuous (sqrtIdeleNorm K) := by
  rw [Units.continuous_iff]
  have hval : Continuous (fun x : 𝔸[K]ˣ => ((sqrtIdeleNorm K x : ℂˣ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_ideleNorm K))
  refine ⟨hval, ?_⟩
  have hinv : (fun x : 𝔸[K]ˣ => (((sqrtIdeleNorm K x)⁻¹ : ℂˣ) : ℂ)) =
      (fun x : 𝔸[K]ˣ => ((sqrtIdeleNorm K x⁻¹ : ℂˣ) : ℂ)) := by
    funext x
    rw [← map_inv]
  rw [hinv]
  exact hval.comp continuous_inv

private lemma sqrtIdeleNorm_isGloballySelfDual (K : Type*) [Field K] [NumberField K]
    [IsCMField K] : IsGloballySelfDual K (sqrtIdeleNorm K) := by
  intro x
  simp only [sqrtIdeleNorm, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, Units.val_mk0,
    map_mul, ideleNorm_ideleConj]
  norm_cast
  exact Real.mul_self_sqrt (ideleNorm_nonneg K x)

open scoped Classical in
private lemma ideleNorm_localIdele (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ) :
    ideleNorm K (localIdele K v u) = ‖(u : v.adicCompletion K)‖ := by
  dsimp only [ideleNorm, MonoidHom.coe_mk, OneHom.coe_mk]
  have hinf : ‖adeleFst K (localIdele K v u).1‖ = 1 := by
    have h1 : adeleFst K (localIdele K v u).1 = 1 := rfl
    rw [h1, InfiniteAdeleRing.norm_def]
    refine Finset.prod_eq_one fun w _ => ?_
    change ‖(1 : w.Completion)‖ ^ w.mult = 1
    simp
  have hfin : (∏ᶠ w : HeightOneSpectrum (𝓞 K),
      ‖(adeleSnd K (localIdele K v u).1 w : w.adicCompletion K)‖) =
      ‖(u : v.adicCompletion K)‖ := by
    rw [finprod_eq_single _ v]
    · change ‖if h : v = v then h ▸ u.1 else 1‖ = ‖u.1‖
      simp
    · intro w hw
      change ‖if h : w = v then h ▸ u.1 else 1‖ = 1
      simp [hw]
  rw [hinf, hfin, one_mul]

private lemma localUnitsMap_ratLocalUnit_val {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (pIdeal p)] :
    ((localUnitsMap p v (ratLocalUnit p) : (v.adicCompletion K)ˣ) : v.adicCompletion K) =
      ((p : ℕ) : v.adicCompletion K) := by
  simp [localUnitsMap, ratLocalUnit]

private lemma norm_natCast_adicCompletion {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 K)) [hv : v.asIdeal.LiesOver (pIdeal p)] :
    ‖((p : ℕ) : v.adicCompletion K)‖ =
      (p : ℝ) ^ (-((v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ : ℕ) : ℤ)) := by
  have hp_ne : (p : 𝓞 K) ≠ 0 := by
    have : NeZero p := ⟨hp.out.ne_zero⟩
    exact NeZero.natCast_ne p (𝓞 K)
  have hcoe : ((p : ℕ) : v.adicCompletion K) =
      NumberField.FinitePlace.embedding v (algebraMap (𝓞 K) K (p : 𝓞 K)) := by
    simp [map_natCast]
  rw [hcoe, NumberField.FinitePlace.norm_embedding_int,
    v.intValuation_eq_exp_neg_multiplicity hp_ne]
  have hmap : (pIdeal p).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
    rw [pIdeal, Ideal.map_span, Set.image_singleton]
    simp
  have hmap_ne : (pIdeal p).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    rw [hmap]
    exact Submodule.span_singleton_eq_bot.mp.mt hp_ne
  have he : v.asIdeal.ramificationIdx ℤ = multiplicity v.asIdeal (Ideal.span {(p : 𝓞 K)}) := by
    rw [← hmap]
    exact Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (pIdeal p) v.asIdeal hmap_ne
  rw [← he]
  have hexp : WithZero.exp (-(v.asIdeal.ramificationIdx ℤ : ℤ)) ≠ 0 := by simp
  rw [WithZeroMulInt.toNNReal_neg_apply _ hexp]
  have hunz : Multiplicative.toAdd (WithZero.unzero hexp) = -(v.asIdeal.ramificationIdx ℤ : ℤ) := by
    have h1 : WithZero.unzero hexp = Multiplicative.ofAdd (-(v.asIdeal.ramificationIdx ℤ : ℤ)) :=
      WithZero.unzero_coe hexp
    rw [h1]
    rfl
  rw [hunz]
  simp only [NNReal.coe_zpow, NNReal.coe_natCast]
  haveI : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hv
  rw [← Ideal.pow_inertiaDeg p v.asIdeal]
  push_cast
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  push_cast
  ring

private lemma conjHeightOne_liesOver (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (p : ℕ) (v : HeightOneSpectrum (𝓞 K)) [hv : v.asIdeal.LiesOver (pIdeal p)] :
    (conjHeightOne K v).asIdeal.LiesOver (pIdeal p) := by
  rw [Ideal.liesOver_iff, hv.over]
  ext z
  change algebraMap ℤ (𝓞 K) z ∈ v.asIdeal ↔
    z ∈ (v.asIdeal.comap (conjIntEquiv K).symm.toRingHom).comap (algebraMap ℤ (𝓞 K))
  simp only [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show algebraMap ℤ (𝓞 K) z = (z : 𝓞 K) from rfl, map_intCast]

open scoped Classical in
private lemma conjHeightOne_eq_self_of_ef_eq_two (K : Type*) [Field K] [NumberField K]
    [IsCMField K] (hdeg : Module.finrank ℚ K = 2)
    (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 K)) [hv : v.asIdeal.LiesOver (pIdeal p)]
    (hef : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2) :
    conjHeightOne K v = v := by
  by_contra hne
  haveI : (pIdeal p).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hlo' : (conjHeightOne K v).asIdeal.LiesOver (pIdeal p) := conjHeightOne_liesOver K p v
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (p := pIdeal p) (S := 𝓞 K)
  rw [NumberField.RingOfIntegers.rank, hdeg] at hsum
  let q₁ : (pIdeal p).primesOver (𝓞 K) := ⟨v.asIdeal, v.isPrime, hv⟩
  let q₂ : (pIdeal p).primesOver (𝓞 K) :=
    ⟨(conjHeightOne K v).asIdeal, (conjHeightOne K v).isPrime, hlo'⟩
  have hqne : q₁ ≠ q₂ := by
    intro h
    apply hne
    exact HeightOneSpectrum.ext (congrArg Subtype.val h).symm
  have hle : q₁.1.ramificationIdx ℤ * q₁.1.inertiaDeg ℤ +
      q₂.1.ramificationIdx ℤ * q₂.1.inertiaDeg ℤ ≤
      ∑ q : (pIdeal p).primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
    have hsub : ({q₁, q₂} : Finset ((pIdeal p).primesOver (𝓞 K))) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hsum_le := Finset.sum_le_sum_of_subset (f := fun q : (pIdeal p).primesOver (𝓞 K) =>
      q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) hsub
    rwa [Finset.sum_pair hqne] at hsum_le
  rw [hsum] at hle
  have hpos₂ : 0 < q₂.1.ramificationIdx ℤ * q₂.1.inertiaDeg ℤ :=
    Nat.mul_pos (Ideal.ramificationIdx_pos q₂.1 ℤ) (Ideal.inertiaDeg_pos q₂.1 ℤ)
  change v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ +
    q₂.1.ramificationIdx ℤ * q₂.1.inertiaDeg ℤ ≤ 2 at hle
  omega

open scoped Classical in
private lemma ideleConj_localIdele_natCast (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (pIdeal p)]
    (hfix : conjHeightOne K v = v) :
    ideleConj K (localIdele K v (localUnitsMap p v (ratLocalUnit p))) =
      localIdele K v (localUnitsMap p v (ratLocalUnit p)) := by
  let u := localUnitsMap p v (ratLocalUnit p)
  apply Units.ext
  apply Prod.ext
  · change infAdeleConj K 1 = 1
    exact map_one _
  · apply Subtype.ext
    funext w
    change adicConj K w (if h : conjHeightOne K w = v then h ▸ u.1 else 1) =
      if h : w = v then h ▸ u.1 else 1
    by_cases hw : w = v
    · rcases hw.symm with rfl
      rw [dif_pos hfix, dif_pos rfl]
      have hu : u.1 = ((p : ℕ) : v.adicCompletion K) := localUnitsMap_ratLocalUnit_val p v
      have hnat : ∀ (v' : HeightOneSpectrum (𝓞 K)) (h : v' = v),
          (h ▸ ((p : ℕ) : v.adicCompletion K) : v'.adicCompletion K) =
            ((p : ℕ) : v'.adicCompletion K) := by
        intro v' h
        rcases h with rfl
        rfl
      rw [hu, hnat _ hfix, map_natCast]
    · have hw' : conjHeightOne K w ≠ v := by
        intro h
        apply hw
        exact (conjHeightOne K).injective (h.trans hfix.symm)
      rw [dif_neg hw', dif_neg hw, map_one]

private lemma part2 :
    ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
      Module.finrank ℚ K = 2 →
      ∀ (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (pIdeal p)],
        v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2 →
        ∀ (χ : 𝔸[K]ˣ →* ℂˣ), IsGloballySelfDual K χ →
          ((localComp K χ v (localUnitsMap p v (ratLocalUnit p)) : ℂˣ) : ℂ) ^ 2 =
            (p : ℂ) ^ (-2 : ℤ) ∧
          ¬ RestrictsToQuadraticChar p v (localComp K χ v) := by
  intro K _ _ _ hdeg p hp v hv hef χ hsd
  let u := localUnitsMap p v (ratLocalUnit p)
  let x := localIdele K v u
  have hfix : conjHeightOne K v = v := conjHeightOne_eq_self_of_ef_eq_two K hdeg p v hef
  have hconj : ideleConj K x = x := ideleConj_localIdele_natCast K p v hfix
  have hsq : ((localComp K χ v u : ℂˣ) : ℂ) ^ 2 = (p : ℂ) ^ (-2 : ℤ) := by
    have h1 := hsd x
    rw [hconj, map_mul, Units.val_mul, ← sq] at h1
    change ((χ x : ℂˣ) : ℂ) ^ 2 = (p : ℂ) ^ (-2 : ℤ)
    rw [h1, ideleNorm_localIdele, localUnitsMap_ratLocalUnit_val, norm_natCast_adicCompletion, hef]
    push_cast
    rfl
  refine ⟨hsq, ?_⟩
  rintro ⟨η, hη, hcomp⟩
  have hηsq : ((η (ratLocalUnit p) : ℂˣ) : ℂ) ^ 2 = 1 := by
    rcases hη (ratLocalUnit p) with h | h <;> rw [h] <;> norm_num
  have hval : ((localComp K χ v u : ℂˣ) : ℂ) = (η (ratLocalUnit p) : ℂ) := by
    rw [hcomp (ratLocalUnit p)]
  rw [hval, hηsq] at hsq
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp2 : (p : ℂ) ^ (2 : ℕ) = 1 := by
    have hinv : ((p : ℂ) ^ (2 : ℕ))⁻¹ = 1 := by
      simpa [zpow_neg, zpow_ofNat] using hsq.symm
    exact inv_eq_one.mp hinv
  have hp2_nat : p ^ 2 = 1 := by exact_mod_cast hp2
  have hp2_gt : 1 < p ^ 2 := one_lt_pow₀ hp.out.one_lt (by norm_num)
  omega

private lemma part1 :
    letI : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
      @CyclotomicField.isCyclotomicExtension 4 _ ℚ _ ⟨by norm_num⟩
    letI : IsCMField (CyclotomicField 4 ℚ) :=
      IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ)
        ⟨4, Set.mem_singleton 4, by norm_num⟩
    ∃ (v : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ))) (_ : v.asIdeal.LiesOver (pIdeal 2))
      (χ : 𝔸[CyclotomicField 4 ℚ]ˣ →* ℂˣ),
      Continuous χ ∧
      (∀ a : (CyclotomicField 4 ℚ)ˣ, χ (principalIdele (CyclotomicField 4 ℚ) a) = 1) ∧
      IsGloballySelfDual (CyclotomicField 4 ℚ) χ ∧
      ((localComp (CyclotomicField 4 ℚ) χ v (localUnitsMap 2 v (ratLocalUnit 2)) : ℂˣ) : ℂ) =
        (1 / 2 : ℂ) ∧
      ¬ RestrictsToQuadraticChar 2 v (localComp (CyclotomicField 4 ℚ) χ v) := by
  letI : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    @CyclotomicField.isCyclotomicExtension 4 _ ℚ _ ⟨by norm_num⟩
  letI : IsCMField (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ)
      ⟨4, Set.mem_singleton 4, by norm_num⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI hcyc : IsCyclotomicExtension {2 ^ (1 + 1)} ℚ (CyclotomicField 4 ℚ) := by
    simpa using (inferInstance : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ))
  have hζ := hcyc.zeta_spec
  let v : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)) :=
    { asIdeal := Ideal.span {hζ.toInteger - 1}
      isPrime := IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one 2 1 hζ
      ne_bot := IsCyclotomicExtension.Rat.span_zeta_sub_one_ne_bot 2 1 hζ }
  letI hv : v.asIdeal.LiesOver (pIdeal 2) :=
    IsCyclotomicExtension.Rat.liesOver_span_zeta_sub_one 2 1 hζ
  let χ : 𝔸[CyclotomicField 4 ℚ]ˣ →* ℂˣ := sqrtIdeleNorm (CyclotomicField 4 ℚ)
  have hval2 :
      ((localComp (CyclotomicField 4 ℚ) χ v (localUnitsMap 2 v (ratLocalUnit 2)) : ℂˣ) : ℂ) =
        (1 / 2 : ℂ) := by
    change ((Real.sqrt (ideleNorm (CyclotomicField 4 ℚ)
      (localIdele (CyclotomicField 4 ℚ) v (localUnitsMap 2 v (ratLocalUnit 2)))) : ℝ) : ℂ) =
      (1 / 2 : ℂ)
    rw [ideleNorm_localIdele, localUnitsMap_ratLocalUnit_val, norm_natCast_adicCompletion]
    have he : v.asIdeal.ramificationIdx ℤ = 2 := by
      change (Ideal.span {hζ.toInteger - 1}).ramificationIdx ℤ = 2
      simpa using IsCyclotomicExtension.Rat.ramificationIdx_span_zeta_sub_one 2 1 hζ
    have hf : v.asIdeal.inertiaDeg ℤ = 1 :=
      IsCyclotomicExtension.Rat.inertiaDeg_span_zeta_sub_one 2 1 hζ
    rw [he, hf]
    have hreal : Real.sqrt (((2 : ℕ) : ℝ) ^ (-((2 * 1 : ℕ) : ℤ))) = 1 / 2 := by
      have h14 : ((2 : ℕ) : ℝ) ^ (-((2 * 1 : ℕ) : ℤ)) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
      rw [h14, Real.sqrt_mul_self (by norm_num)]
    rw [hreal]
    norm_num
  refine ⟨v, hv, χ, continuous_sqrtIdeleNorm _, ?_, sqrtIdeleNorm_isGloballySelfDual _, hval2, ?_⟩
  · intro a
    apply Units.ext
    change ((Real.sqrt (ideleNorm (CyclotomicField 4 ℚ)
      (principalIdele (CyclotomicField 4 ℚ) a)) : ℝ) : ℂ) = 1
    rw [ideleNorm_principalIdele, Real.sqrt_one, Complex.ofReal_one]
  · rintro ⟨η, hη, hcomp⟩
    have hval : ((η (ratLocalUnit 2) : ℂˣ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← hcomp (ratLocalUnit 2), hval2]
    rcases hη (ratLocalUnit 2) with h | h
    · rw [h] at hval; norm_num at hval
    · rw [h] at hval; norm_num at hval

end

end OMA.P_mo_358386

theorem OMA.solution : type_of% @OMA.S_mo_358386.main :=
  ⟨OMA.P_mo_358386.part1, OMA.P_mo_358386.part2⟩
