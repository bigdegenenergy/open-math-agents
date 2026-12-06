import OMAStatements.S_mo_428132

open OMA.S_mo_428132
open CategoryTheory Limits
open scoped TensorProduct

namespace OMA.P_mo_428132

abbrev p2 : Ideal ℤ := Ideal.span {(2 : ℤ)}

instance : p2.IsPrime := by
  rw [Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)]
  exact Int.prime_two

abbrev R₀ : Type := Localization.AtPrime p2

abbrev m₀ : Ideal R₀ := IsLocalRing.maximalIdeal R₀

abbrev t₀ : R₀ := algebraMap ℤ R₀ 2

abbrev S₀ : Type := AdicCompletion m₀ R₀

lemma p2_ne_bot : p2 ≠ ⊥ := by
  intro h
  have h2 : (2 : ℤ) ∈ p2 := Ideal.subset_span rfl
  rw [h, Ideal.mem_bot] at h2
  norm_num at h2

instance : IsDiscreteValuationRing R₀ :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ p2_ne_bot R₀

lemma algebraMap_int_R₀_injective : Function.Injective (algebraMap ℤ R₀) :=
  IsLocalization.injective R₀ p2.primeCompl_le_nonZeroDivisors

lemma charZero_of_intHom_injective {A : Type*} [Ring A] (f : ℤ →+* A)
    (hf : Function.Injective f) : CharZero A :=
  ⟨fun a b h => Int.ofNat.inj (hf (by simpa using h))⟩

instance : CharZero R₀ :=
  charZero_of_intHom_injective (algebraMap ℤ R₀) algebraMap_int_R₀_injective

lemma t₀_ne_zero : t₀ ≠ 0 := by
  intro h
  have : (2 : ℤ) = 0 := algebraMap_int_R₀_injective (by simpa using h)
  norm_num at this

lemma m₀_eq_span_t₀ : m₀ = Ideal.span {t₀} := by
  have h1 : m₀ = p2.map (algebraMap ℤ R₀) := (Localization.AtPrime.map_eq_maximalIdeal).symm
  rw [h1, Ideal.map_span, Set.image_singleton]

lemma maximalIdeal_S₀_eq_span :
    IsLocalRing.maximalIdeal S₀ = Ideal.span {algebraMap R₀ S₀ t₀} := by
  calc IsLocalRing.maximalIdeal S₀
      = m₀.map (algebraMap R₀ S₀) := AdicCompletion.maximalIdeal_eq_map
    _ = (Ideal.span {t₀}).map (algebraMap R₀ S₀) :=
        congrArg (Ideal.map (algebraMap R₀ S₀)) m₀_eq_span_t₀
    _ = Ideal.span {algebraMap R₀ S₀ t₀} := by rw [Ideal.map_span, Set.image_singleton]

lemma algebraMap_R₀_S₀_injective : Function.Injective (algebraMap R₀ S₀) := by
  have : IsHausdorff m₀ R₀ := IsHausdorff.of_isDomain m₀ (IsLocalRing.maximalIdeal.isMaximal R₀).ne_top
  intro x y hxy
  have hsub : algebraMap R₀ S₀ (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have h0 : x - y = 0 := by
    apply IsHausdorff.haus' (I := m₀)
    intro n
    have hev : AdicCompletion.evalₐ m₀ n (algebraMap R₀ S₀ (x - y)) = 0 := by
      rw [hsub, map_zero]
    rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of] at hev
    rw [Ideal.Quotient.eq_zero_iff_mem] at hev
    simpa [Ideal.smul_top_eq_map, SModEq.zero] using hev
  exact sub_eq_zero.mp h0

lemma pi_ne_zero : algebraMap R₀ S₀ t₀ ≠ 0 := by
  intro h
  exact t₀_ne_zero (algebraMap_R₀_S₀_injective (by simpa using h))

lemma pi_mul_injective : Function.Injective (fun x : S₀ => algebraMap R₀ S₀ t₀ * x) := by
  have hinj : Function.Injective (LinearMap.mulLeft R₀ t₀) := by
    intro a b hab
    exact mul_left_cancel₀ t₀_ne_zero hab
  have hflat : Function.Injective (LinearMap.lTensor S₀ (LinearMap.mulLeft R₀ t₀)) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hinj
  intro x y hxy
  have h1 : LinearMap.lTensor S₀ (LinearMap.mulLeft R₀ t₀) (x ⊗ₜ[R₀] (1 : R₀)) =
      LinearMap.lTensor S₀ (LinearMap.mulLeft R₀ t₀) (y ⊗ₜ[R₀] (1 : R₀)) := by
    simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, mul_one]
    have hmul : ∀ z : S₀, z ⊗ₜ[R₀] t₀ = (algebraMap R₀ S₀ t₀ * z) ⊗ₜ[R₀] (1 : R₀) := by
      intro z
      rw [← Algebra.smul_def, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    dsimp only at hxy
    rw [hmul x, hmul y, hxy]
  have h2 := hflat h1
  have h3 := congrArg (TensorProduct.rid R₀ S₀) h2
  simpa using h3

lemma pi_pow_ne_zero (n : ℕ) : (algebraMap R₀ S₀ t₀) ^ n ≠ 0 := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro h
    have : (1 : R₀) = 0 := algebraMap_R₀_S₀_injective (by simpa using h)
    exact one_ne_zero this
  | succ n ih =>
    rw [pow_succ']
    intro h
    exact ih (pi_mul_injective (by simpa using h))

lemma exists_unit_mul_pi_pow {x : S₀} (hx : x ≠ 0) :
    ∃ (u : S₀) (n : ℕ), IsUnit u ∧ x = u * (algebraMap R₀ S₀ t₀) ^ n := by
  classical
  have hnotall : ∃ k : ℕ, x ∉ (IsLocalRing.maximalIdeal S₀) ^ k := by
    by_contra hall
    push_neg at hall
    apply hx
    apply IsHausdorff.haus' (I := IsLocalRing.maximalIdeal S₀)
    intro k
    simpa [Ideal.smul_top_eq_map, SModEq.zero] using hall k
  let k := Nat.find hnotall
  have hk_not : x ∉ (IsLocalRing.maximalIdeal S₀) ^ k := Nat.find_spec hnotall
  have hk_pos : 0 < k := by
    by_contra hk0
    have : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [this, pow_zero, Ideal.one_eq_top] at hk_not
    exact hk_not Submodule.mem_top
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  rw [hn] at hk_not
  have hn_mem : x ∈ (IsLocalRing.maximalIdeal S₀) ^ n := by
    by_contra h
    exact Nat.find_min hnotall (show n < k from by omega) h
  rw [maximalIdeal_S₀_eq_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hn_mem hk_not
  obtain ⟨u, rfl⟩ := hn_mem
  refine ⟨u, n, ?_, mul_comm _ _⟩
  rw [← IsLocalRing.notMem_maximalIdeal]
  intro hu
  rw [maximalIdeal_S₀_eq_span, Ideal.mem_span_singleton] at hu
  obtain ⟨v, rfl⟩ := hu
  apply hk_not
  refine ⟨v, ?_⟩
  rw [pow_succ']
  ring

instance : Nontrivial S₀ := algebraMap_R₀_S₀_injective.nontrivial

instance : NoZeroDivisors S₀ where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    by_contra h
    push_neg at h
    obtain ⟨u, n, hu, rfl⟩ := exists_unit_mul_pi_pow h.1
    obtain ⟨v, m, hv, rfl⟩ := exists_unit_mul_pi_pow h.2
    have hmul : (u * v) * (algebraMap R₀ S₀ t₀) ^ (n + m) = 0 := by
      calc (u * v) * (algebraMap R₀ S₀ t₀) ^ (n + m)
          = (u * (algebraMap R₀ S₀ t₀) ^ n) * (v * (algebraMap R₀ S₀ t₀) ^ m) := by
            rw [pow_add]; ring
        _ = 0 := hxy
    have huv : IsUnit (u * v) := hu.mul hv
    have hpow : (algebraMap R₀ S₀ t₀) ^ (n + m) = 0 := by
      rcases huv with ⟨w, hw⟩
      have h1 : (↑(w⁻¹) : S₀) * ((u * v) * (algebraMap R₀ S₀ t₀) ^ (n + m)) = 0 := by
        rw [hmul, mul_zero]
      rw [← mul_assoc, ← hw, Units.inv_mul, one_mul] at h1
      exact h1
    exact pi_pow_ne_zero (n + m) hpow

instance : IsDomain S₀ := NoZeroDivisors.to_isDomain S₀

lemma not_countable_S₀ : ¬ Countable S₀ := by
  classical
  let seq : (ℕ → Bool) → ℕ → R₀ := fun f n =>
    ∑ k ∈ Finset.range n, if f k then t₀ ^ k else 0
  have hcauchy : ∀ f : ℕ → Bool, AdicCompletion.IsAdicCauchy m₀ R₀ (seq f) := by
    intro f m n hmn
    rw [SModEq.sub_mem, Ideal.smul_top_eq_map]
    simp only [Algebra.algebraMap_self, Ideal.map_id, Submodule.restrictScalars_mem]
    have hdiff : seq f m - seq f n = -(∑ k ∈ Finset.Ico m n, if f k then t₀ ^ k else 0) := by
      simp only [seq]
      rw [← Finset.sum_range_add_sum_Ico _ hmn]
      ring
    rw [hdiff]
    apply neg_mem
    apply Ideal.sum_mem
    intro k hk
    split_ifs
    · rw [m₀_eq_span_t₀, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact pow_dvd_pow t₀ (Finset.mem_Ico.mp hk).1
    · exact Ideal.zero_mem _
  let c : (ℕ → Bool) → AdicCompletion.AdicCauchySequence m₀ R₀ := fun f => ⟨seq f, hcauchy f⟩
  let φ : (ℕ → Bool) → S₀ := fun f => AdicCompletion.mkₐ m₀ (c f)
  have hφ_inj : Function.Injective φ := by
    intro f g hfg
    by_contra hne
    have hex : ∃ k, f k ≠ g k := Function.ne_iff.mp hne
    let k := Nat.find hex
    have hk_ne : f k ≠ g k := Nat.find_spec hex
    have hk_lt : ∀ i < k, f i = g i := by
      intro i hi
      by_contra h
      exact Nat.find_min hex hi h
    have hev : AdicCompletion.evalₐ m₀ (k + 1) (φ f) = AdicCompletion.evalₐ m₀ (k + 1) (φ g) :=
      congrArg (AdicCompletion.evalₐ m₀ (k + 1)) hfg
    dsimp only [φ] at hev
    rw [AdicCompletion.evalₐ_mkₐ, AdicCompletion.evalₐ_mkₐ] at hev
    rw [Ideal.Quotient.eq] at hev
    change seq f (k + 1) - seq g (k + 1) ∈ m₀ ^ (k + 1) at hev
    have hsum_eq : ∑ i ∈ Finset.range k, (if f i then t₀ ^ i else 0) =
        ∑ i ∈ Finset.range k, (if g i then t₀ ^ i else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hk_lt i (Finset.mem_range.mp hi)]
    have hsub : seq f (k + 1) - seq g (k + 1) =
        (if f k then t₀ ^ k else 0) - (if g k then t₀ ^ k else 0) := by
      simp only [seq, Finset.sum_range_succ, hsum_eq]
      ring
    rw [hsub, m₀_eq_span_t₀, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hev
    have hdvd : t₀ ^ (k + 1) ∣ t₀ ^ k := by
      cases hfk : f k <;> cases hgk : g k
      · exact absurd (hfk.trans hgk.symm) hk_ne
      · simp only [hfk, hgk, Bool.false_eq_true, ↓reduceIte, zero_sub] at hev
        exact dvd_neg.mp hev
      · simp only [hfk, hgk, Bool.false_eq_true, ↓reduceIte, sub_zero] at hev
        exact hev
      · exact absurd (hfk.trans hgk.symm) hk_ne
    obtain ⟨c, hc⟩ := hdvd
    have h1 : t₀ * c = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero k t₀_ne_zero)
      calc t₀ ^ k * (t₀ * c) = t₀ ^ (k + 1) * c := by rw [pow_succ]; ring
        _ = t₀ ^ k := hc.symm
        _ = t₀ ^ k * 1 := (mul_one _).symm
    have ht_unit : IsUnit t₀ := isUnit_iff_exists_inv.mpr ⟨c, h1⟩
    have ht_mem : t₀ ∈ m₀ := by
      rw [m₀_eq_span_t₀]
      exact Ideal.subset_span rfl
    exact IsLocalRing.notMem_maximalIdeal.mpr ht_unit ht_mem
  intro hcount
  have : Countable (ℕ → Bool) := hφ_inj.countable
  have h1 : Cardinal.mk (ℕ → Bool) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have h2 : Cardinal.aleph0 < Cardinal.mk (ℕ → Bool) := by
    rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat]
    simpa using Cardinal.cantor Cardinal.aleph0
  exact not_lt_of_ge h1 h2

lemma isRegularRing_pi_fields {I : Type*} [Finite I] (Ai : I → Type*) [∀ i, Field (Ai i)] :
    IsRegularRing (∀ i, Ai i) := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have : IsNoetherianRing (∀ i, Ai i) := inferInstance
  rw [isRegularRing_iff]
  intro q hq
  have hfield : IsField (Localization.AtPrime q) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq]
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨⟨a, ⟨s, hs⟩⟩, hxs⟩ := IsLocalization.mk'_surjective q.primeCompl x
    dsimp only at hxs
    subst hxs
    have ha : a ∈ q := by
      rwa [IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime q) q] at hx
    let e : ∀ i, Ai i := fun i => if a i = 0 then 1 else 0
    have hea : e * a = 0 := by
      ext i
      dsimp [e]
      split_ifs with h <;> simp [h]
    have hae_unit : IsUnit (a + e) := by
      rw [Pi.isUnit_iff]
      intro i
      dsimp [e]
      split_ifs with h
      · simp [h]
      · exact isUnit_iff_ne_zero.mpr (by simpa using h)
    have he_not_mem : e ∉ q := by
      intro heq
      have hmem : a + e ∈ q := q.add_mem ha heq
      exact hq.ne_top (Ideal.eq_top_of_isUnit_mem q hmem hae_unit)
    rw [IsLocalization.mk'_eq_zero_iff]
    exact ⟨⟨e, he_not_mem⟩, hea⟩
  let : Field (Localization.AtPrime q) := hfield.toField
  infer_instance

set_option maxHeartbeats 800000 in
lemma regularAlgebra_bot (K : Type) [Field K]
    [Algebra (⊥ : Ideal R₀).ResidueField K] [Module.Finite (⊥ : Ideal R₀).ResidueField K] :
    IsRegularRing (K ⊗[(⊥ : Ideal R₀).ResidueField] (⊥ : Ideal R₀).Fiber S₀) := by
  let F₁ := (⊥ : Ideal R₀).ResidueField
  let F₂ := (⊥ : Ideal R₀).Fiber S₀
  have hF₁_inj : Function.Injective (algebraMap R₀ F₁) := by
    intro x y hxy
    have h0 : algebraMap R₀ F₁ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    rw [Ideal.algebraMap_residueField_eq_zero, Ideal.mem_bot] at h0
    exact sub_eq_zero.mp h0
  have : CharZero F₁ :=
    charZero_of_intHom_injective ((algebraMap R₀ F₁).comp (algebraMap ℤ R₀))
      (hF₁_inj.comp algebraMap_int_R₀_injective)
  have hF₂_field : IsField F₂ := by
    let : Algebra S₀ F₂ := Algebra.TensorProduct.rightAlgebra
    let e₁ := Ideal.Fiber.algEquivQuotient (⊥ : Ideal R₀) (S := S₀)
    let Rp := Localization (⊥ : Ideal R₀).primeCompl
    let Sp := Localization (Algebra.algebraMapSubmonoid S₀ (⊥ : Ideal R₀).primeCompl)
    let pSp : Ideal Sp := (IsLocalRing.maximalIdeal Rp).map (algebraMap Rp Sp)
    have hpRp : IsLocalRing.maximalIdeal Rp = ⊥ := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot]
    have hpSp : pSp = ⊥ := by
      simp only [pSp, hpRp, Ideal.map_bot]
    let e₂ : Sp ⧸ pSp ≃+* Sp :=
      (Ideal.quotEquivOfEq hpSp).trans (RingEquiv.quotientBot Sp)
    let e : F₂ ≃+* Sp := e₁.toRingEquiv.trans e₂
    have h0_not_mem : (0 : S₀) ∉ Algebra.algebraMapSubmonoid S₀ (⊥ : Ideal R₀).primeCompl := by
      rintro ⟨r, hr, hr0⟩
      have : r = 0 := algebraMap_R₀_S₀_injective (hr0.trans (map_zero _).symm)
      exact hr (by rw [this]; exact Ideal.zero_mem _)
    have : Nontrivial Sp := ⟨⟨0, 1, fun h => by
      have h1 : algebraMap S₀ Sp 0 = algebraMap S₀ Sp 1 := by
        rw [map_zero, map_one, h]
      rw [IsLocalization.eq_iff_exists (Algebra.algebraMapSubmonoid S₀ (⊥ : Ideal R₀).primeCompl)] at h1
      obtain ⟨⟨c, hc⟩, hc0⟩ := h1
      simp only [mul_zero, mul_one] at hc0
      exact h0_not_mem (hc0.symm ▸ hc)⟩⟩
    have hSp_inv : ∀ {z : Sp}, z ≠ 0 → ∃ b : Sp, z * b = 1 := by
      intro z hz
      obtain ⟨⟨x, ⟨y, hy⟩⟩, hxy⟩ :=
        IsLocalization.mk'_surjective (Algebra.algebraMapSubmonoid S₀ (⊥ : Ideal R₀).primeCompl) z
      dsimp only at hxy
      subst hxy
      have hx : x ≠ 0 := by
        intro hx0
        apply hz
        rw [hx0, IsLocalization.mk'_zero]
      obtain ⟨u, n, hu, rfl⟩ := exists_unit_mul_pi_pow hx
      have htn_mem : (algebraMap R₀ S₀ t₀) ^ n ∈
          Algebra.algebraMapSubmonoid S₀ (⊥ : Ideal R₀).primeCompl := by
        refine ⟨t₀ ^ n, ?_, map_pow _ _ _⟩
        change t₀ ^ n ∉ (⊥ : Ideal R₀)
        rw [Ideal.mem_bot]
        exact pow_ne_zero n t₀_ne_zero
      have hunit_u : IsUnit (algebraMap S₀ Sp u) := hu.map _
      have hunit_tn : IsUnit (algebraMap S₀ Sp ((algebraMap R₀ S₀ t₀) ^ n)) :=
        IsLocalization.map_units Sp ⟨_, htn_mem⟩
      have hunit_y : IsUnit (algebraMap S₀ Sp y) :=
        IsLocalization.map_units Sp ⟨y, hy⟩
      have hunit_x : IsUnit (algebraMap S₀ Sp (u * (algebraMap R₀ S₀ t₀) ^ n)) := by
        rw [map_mul]
        exact hunit_u.mul hunit_tn
      rcases hunit_y with ⟨wy, hwy⟩
      have hmk : IsLocalization.mk' Sp (u * (algebraMap R₀ S₀ t₀) ^ n) ⟨y, hy⟩ =
          algebraMap S₀ Sp (u * (algebraMap R₀ S₀ t₀) ^ n) * (↑(wy⁻¹) : Sp) := by
        rw [IsLocalization.mk'_eq_iff_eq_mul, mul_assoc, ← hwy]
        simp
      rw [hmk]
      exact (hunit_x.mul wy⁻¹.isUnit).exists_right_inv
    refine
      { exists_pair_ne := ⟨e.symm 0, e.symm 1, fun h => zero_ne_one (e.symm.injective h)⟩
        mul_comm := mul_comm
        mul_inv_cancel := fun {a} ha => ?_ }
    have hea : e a ≠ 0 := by
      intro h
      exact ha (e.injective (by simpa using h))
    obtain ⟨b, hb⟩ := hSp_inv hea
    refine ⟨e.symm b, e.injective ?_⟩
    rw [map_mul, map_one, e.apply_symm_apply, hb]
  let : Field F₂ := hF₂_field.toField
  have : Algebra.IsAlgebraic F₁ K := Algebra.IsIntegral.isAlgebraic
  have : Algebra.IsSeparable F₁ K := inferInstance
  have : Algebra.Etale F₁ K := by
    rw [Algebra.Etale.iff_exists_algEquiv_prod]
    let e_unit : K ≃ₐ[F₁] (PUnit → K) :=
      { toFun := fun x _ => x
        invFun := fun f => f PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    exact ⟨PUnit, inferInstance, fun _ => K, fun _ => inferInstance, fun _ => inferInstance,
      e_unit, fun _ => ⟨inferInstance, inferInstance⟩⟩
  have : Algebra.Etale F₂ (F₂ ⊗[F₁] K) := inferInstance
  obtain ⟨I, hIfin, Ai, hAifield, _, e, _⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod (K := F₂) (A := F₂ ⊗[F₁] K)).mp inferInstance
  let : Finite I := hIfin
  let : ∀ i, Field (Ai i) := hAifield
  have : IsRegularRing (∀ i, Ai i) := isRegularRing_pi_fields Ai
  let e_all : K ⊗[F₁] F₂ ≃+* ∀ i, Ai i :=
    (Algebra.TensorProduct.comm F₁ K F₂).toRingEquiv.trans e.toRingEquiv
  exact IsRegularRing.of_ringEquiv e_all.symm

lemma regularAlgebra_max (K : Type) [Field K]
    [Algebra m₀.ResidueField K] [Module.Finite m₀.ResidueField K] :
    IsRegularRing (K ⊗[m₀.ResidueField] m₀.Fiber S₀) := by
  have hbij : Function.Bijective (Algebra.ofId m₀.ResidueField (m₀.Fiber S₀)) := by
    have : Nontrivial (m₀.Fiber S₀) := by
      let eR : R₀ ≃ₐ[R₀] Localization.AtPrime m₀ :=
        IsLocalization.atUnits R₀ m₀.primeCompl (fun _ hx => IsLocalRing.notMem_maximalIdeal.mp hx)
      let f_res : m₀.ResidueField →+* IsLocalRing.ResidueField S₀ :=
        (IsLocalRing.ResidueField.map (algebraMap R₀ S₀)).comp
          (IsLocalRing.ResidueField.mapEquiv eR.toRingEquiv.symm).toRingHom
      let f_alg : m₀.ResidueField →ₐ[R₀] IsLocalRing.ResidueField S₀ :=
        { f_res with
          commutes' := fun r => by
            change IsLocalRing.ResidueField.map (algebraMap R₀ S₀)
              (IsLocalRing.ResidueField.mapEquiv eR.toRingEquiv.symm
                (algebraMap R₀ m₀.ResidueField r)) =
              algebraMap R₀ (IsLocalRing.ResidueField S₀) r
            rw [IsScalarTower.algebraMap_apply R₀ (Localization.AtPrime m₀) m₀.ResidueField]
            have h1 : IsLocalRing.ResidueField.mapEquiv eR.toRingEquiv.symm
                (algebraMap (Localization.AtPrime m₀) m₀.ResidueField (algebraMap R₀ _ r)) =
                IsLocalRing.residue R₀ r := by
              change IsLocalRing.ResidueField.mapEquiv eR.toRingEquiv.symm
                (IsLocalRing.residue _ (eR r)) = IsLocalRing.residue R₀ r
              rw [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
              simp
            rw [h1, IsLocalRing.ResidueField.map_residue]
            rfl }
      let g : m₀.Fiber S₀ →ₐ[R₀] IsLocalRing.ResidueField S₀ :=
        Algebra.TensorProduct.lift f_alg
          (IsScalarTower.toAlgHom R₀ S₀ (IsLocalRing.ResidueField S₀)) (fun _ _ => mul_comm _ _)
      exact g.toRingHom.domain_nontrivial
    refine ⟨RingHom.injective _, fun z => ?_⟩
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul x s =>
      obtain ⟨r_res, hr_res⟩ :=
        (AdicCompletion.residueField_map_bijective R₀).2 (IsLocalRing.residue S₀ s)
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r_res
      rw [IsLocalRing.ResidueField.map_residue] at hr_res
      have hsub_mem : s - algebraMap R₀ S₀ r ∈ IsLocalRing.maximalIdeal S₀ := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hr_res, sub_self]
      rw [maximalIdeal_S₀_eq_span, Ideal.mem_span_singleton] at hsub_mem
      obtain ⟨s', hs'⟩ := hsub_mem
      have hs : s = algebraMap R₀ S₀ r + algebraMap R₀ S₀ t₀ * s' := by
        rw [← hs']; ring
      refine ⟨x * algebraMap R₀ m₀.ResidueField r, ?_⟩
      rw [hs, Algebra.ofId_apply, Algebra.TensorProduct.algebraMap_apply,
        TensorProduct.tmul_add]
      have hzero : x ⊗ₜ[R₀] (algebraMap R₀ S₀ t₀ * s') = 0 := by
        rw [← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        have ht0_zero : t₀ • x = 0 := by
          rw [Algebra.smul_def]
          have : algebraMap R₀ m₀.ResidueField t₀ = 0 := by
            rw [Ideal.algebraMap_residueField_eq_zero, m₀_eq_span_t₀]
            exact Ideal.subset_span rfl
          rw [this, zero_mul]
        rw [ht0_zero, TensorProduct.zero_tmul]
      rw [hzero, add_zero]
      have hr_eq : x ⊗ₜ[R₀] algebraMap R₀ S₀ r =
          (x * algebraMap R₀ m₀.ResidueField r) ⊗ₜ[R₀] (1 : S₀) := by
        rw [← mul_one (algebraMap R₀ S₀ r), ← Algebra.smul_def, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
      exact hr_eq.symm
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨a₁, rfl⟩ := ih₁
      obtain ⟨a₂, rfl⟩ := ih₂
      exact ⟨a₁ + a₂, map_add _ _ _⟩
  let e_fib : m₀.Fiber S₀ ≃ₐ[m₀.ResidueField] m₀.ResidueField :=
    (AlgEquiv.ofBijective (Algebra.ofId m₀.ResidueField (m₀.Fiber S₀)) hbij).symm
  let e_all : K ⊗[m₀.ResidueField] m₀.Fiber S₀ ≃+* K :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[m₀.ResidueField] K) e_fib).toRingEquiv.trans
      (Algebra.TensorProduct.rid m₀.ResidueField K K).toRingEquiv
  exact IsRegularRing.of_ringEquiv e_all.symm

lemma regularAlgebra_R₀_S₀ : RegularAlgebra R₀ S₀ := by
  refine ⟨inferInstance, fun p hp K _ _ _ => ?_⟩
  by_cases hpbot : p = ⊥
  · subst hpbot
    exact regularAlgebra_bot K
  · have hp_max : p.IsMaximal := hp.isMaximal hpbot
    have hp_eq : p = m₀ := IsLocalRing.eq_maximalIdeal hp_max
    subst hp_eq
    exact regularAlgebra_max K

noncomputable def under_forget_isColimit_of_filtered {C : Type*} [Category C] {X : C}
    {J : Type*} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ Under X} {c : Cocone F} (hc : IsColimit c) :
    IsColimit ((Under.forget X).mapCocone c) := by
  let j₀ : J := IsFiltered.nonempty.some
  let liftCocone : Cocone (F ⋙ Under.forget X) → Cocone F := fun s =>
    let ι : ∀ j, (F.obj j).right ⟶ s.pt := fun j => s.ι.app j
    have hι : ∀ {j₁ j₂} (g : j₁ ⟶ j₂), (F.map g).right ≫ ι j₂ = ι j₁ := fun g => s.w g
    let f₀ : X ⟶ s.pt := (F.obj j₀).hom ≫ ι j₀
    have hf : ∀ j : J, (F.obj j).hom ≫ ι j = f₀ := by
      intro j
      let k := IsFiltered.max j₀ j
      let u : j₀ ⟶ k := IsFiltered.leftToMax j₀ j
      let v : j ⟶ k := IsFiltered.rightToMax j₀ j
      have hv : (F.obj j).hom ≫ (F.map v).right = (F.obj k).hom := Under.w (F.map v)
      have hu : (F.obj j₀).hom ≫ (F.map u).right = (F.obj k).hom := Under.w (F.map u)
      calc (F.obj j).hom ≫ ι j
          = (F.obj j).hom ≫ ((F.map v).right ≫ ι k) := by rw [← hι v]
        _ = ((F.obj j).hom ≫ (F.map v).right) ≫ ι k := by rw [Category.assoc]
        _ = (F.obj k).hom ≫ ι k := by rw [hv]
        _ = ((F.obj j₀).hom ≫ (F.map u).right) ≫ ι k := by rw [hu]
        _ = (F.obj j₀).hom ≫ ((F.map u).right ≫ ι k) := by rw [Category.assoc]
        _ = f₀ := by rw [hι u]
    { pt := Under.mk f₀
      ι :=
        { app := fun j => Under.homMk (ι j) (hf j)
          naturality := fun j₁ j₂ g => by
            ext
            dsimp
            rw [Category.comp_id]
            exact hι g } }
  refine
    { desc := fun s => (hc.desc (liftCocone s)).right
      fac := fun s j => congrArg CommaMorphism.right (hc.fac (liftCocone s) j)
      uniq := fun s m hm => by
        let ι : ∀ j, (F.obj j).right ⟶ s.pt := fun j => s.ι.app j
        let ιc : ∀ j, (F.obj j).right ⟶ c.pt.right := fun j => (c.ι.app j).right
        let m₀ : c.pt.right ⟶ s.pt := m
        have hm₀ : ∀ j, ιc j ≫ m₀ = ι j := hm
        have hw : (F.obj j₀).hom ≫ ιc j₀ = c.pt.hom := Under.w (c.ι.app j₀)
        have hm_w : c.pt.hom ≫ m₀ = (liftCocone s).pt.hom := by
          change c.pt.hom ≫ m₀ = (F.obj j₀).hom ≫ ι j₀
          rw [← hw, Category.assoc, hm₀ j₀]
        let m' : c.pt ⟶ (liftCocone s).pt := Under.homMk m₀ hm_w
        have hm' : ∀ j, c.ι.app j ≫ m' = (liftCocone s).ι.app j := by
          intro j
          ext
          exact hm₀ j
        exact congrArg CommaMorphism.right (hc.uniq (liftCocone s) m' hm') }

lemma not_isFilteredEtaleColimit_R₀_S₀ : ¬ IsFilteredEtaleColimit R₀ S₀ := by
  rintro ⟨J, hJcat, hJfilt, F, c, hc_pt, ⟨hc⟩, hEtale⟩
  let : SmallCategory J := hJcat
  let : IsFiltered J := hJfilt
  have hc_ring : IsColimit ((Under.forget (CommRingCat.of R₀)).mapCocone c) :=
    under_forget_isColimit_of_filtered hc
  have hc_type : IsColimit ((forget CommRingCat).mapCocone
      ((Under.forget (CommRingCat.of R₀)).mapCocone c)) :=
    isColimitOfPreserves (forget CommRingCat) hc_ring
  let L₀ := FractionRing S₀
  have hS₀L₀_inj : Function.Injective (algebraMap S₀ L₀) := IsFractionRing.injective S₀ L₀
  have hZL₀_inj : Function.Injective ((algebraMap S₀ L₀).comp ((algebraMap R₀ S₀).comp (algebraMap ℤ R₀))) :=
    hS₀L₀_inj.comp (algebraMap_R₀_S₀_injective.comp algebraMap_int_R₀_injective)
  have : CharZero L₀ := charZero_of_intHom_injective _ hZL₀_inj
  let fR₀Q : R₀ →+* ℚ :=
    IsLocalization.lift (M := p2.primeCompl) (g := Int.castRingHom ℚ)
      (fun ⟨n, hn⟩ => by
        have hn0 : n ≠ 0 := by
          intro h
          exact hn (by simp [h])
        exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hn0))
  have heq_hom : (algebraMap ℚ L₀).comp fR₀Q = (algebraMap S₀ L₀).comp (algebraMap R₀ S₀) := by
    apply IsLocalization.ringHom_ext p2.primeCompl
    ext n
    simp [fR₀Q]
  let : Algebra R₀ ℚ := fR₀Q.toAlgebra
  let : Algebra R₀ L₀ :=
    { algebraMap := (algebraMap S₀ L₀).comp (algebraMap R₀ S₀)
      smul := (· • ·)
      commutes' := fun _ _ => mul_comm _ _
      smul_def' := fun r x => by
        rw [RingHom.comp_apply, ← Algebra.smul_def (R := S₀),
          ← IsScalarTower.algebraMap_smul S₀ r x] }
  have : IsScalarTower R₀ ℚ L₀ := ⟨fun r q x => by
    change (fR₀Q r * q) • x = r • (q • x)
    rw [Algebra.smul_def (R := ℚ), Algebra.smul_def (R := ℚ), map_mul, mul_assoc]
    have hr : algebraMap ℚ L₀ (fR₀Q r) = algebraMap S₀ L₀ (algebraMap R₀ S₀ r) :=
      RingHom.congr_fun heq_hom r
    rw [hr, ← Algebra.smul_def (R := S₀)]
    exact IsScalarTower.algebraMap_smul S₀ r ((algebraMap ℚ L₀) q * x)⟩
  have hS_alg : ∀ s : S₀, IsAlgebraic ℚ (algebraMap S₀ L₀ s) := by
    intro s
    have hs_pt : c.pt.right = CommRingCat.of S₀ := congrArg Comma.right hc_pt
    let e_pt : (c.pt.right : Type) ≃+* S₀ :=
      (eqToIso hs_pt).commRingCatIsoToRingEquiv
    let s' : c.pt.right := e_pt.symm s
    obtain ⟨j, a, ha⟩ := Types.jointly_surjective_of_isColimit hc_type s'
    let A := (F.obj j).right
    let a' : A := a
    have ha' : (c.ι.app j).right.hom a' = s' := ha
    let : Algebra R₀ A := (F.obj j).hom.hom.toAlgebra
    have : Algebra.Etale R₀ A := RingHom.Etale.toAlgebra (hEtale j)
    let f_ring : A →+* S₀ := e_pt.toRingHom.comp (c.ι.app j).right.hom
    have hf_comm : ∀ r : R₀, f_ring (algebraMap R₀ A r) = algebraMap R₀ S₀ r := by
      intro r
      have hw : (F.obj j).hom ≫ (c.ι.app j).right = c.pt.hom := Under.w (c.ι.app j)
      have h1 : (c.ι.app j).right.hom ((F.obj j).hom.hom r) = c.pt.hom.hom r := by
        exact congrArg (fun φ : CommRingCat.of R₀ ⟶ c.pt.right => φ.hom r) hw
      change e_pt ((c.ι.app j).right.hom ((F.obj j).hom.hom r)) = algebraMap R₀ S₀ r
      rw [h1]
      have haux : ∀ (X : Under (CommRingCat.of R₀))
          (hX : X = CommRingCat.mkUnder (CommRingCat.of R₀) S₀),
          ((eqToIso (congrArg Comma.right hX)).commRingCatIsoToRingEquiv) (X.hom.hom r) =
            algebraMap R₀ S₀ r := by
        rintro _ rfl
        rfl
      exact haux c.pt hc_pt
    let f_alg : A →ₐ[R₀] S₀ := { f_ring with commutes' := hf_comm }
    have hfa : f_alg a' = s := by
      change e_pt ((c.ι.app j).right.hom a') = s
      rw [ha']
      exact e_pt.apply_symm_apply s
    let fL_alg : A →ₐ[R₀] L₀ :=
      { (algebraMap S₀ L₀).comp f_alg.toRingHom with
        commutes' := fun r => by
          change algebraMap S₀ L₀ (f_alg (algebraMap R₀ A r)) =
            algebraMap S₀ L₀ (algebraMap R₀ S₀ r)
          rw [f_alg.commutes] }
    have : Algebra.Etale ℚ (ℚ ⊗[R₀] A) := inferInstance
    have : Module.Finite ℚ (ℚ ⊗[R₀] A) :=
      Algebra.FormallyUnramified.finite_of_free ℚ (ℚ ⊗[R₀] A)
    let g_alg : ℚ ⊗[R₀] A →ₐ[ℚ] L₀ :=
      Algebra.TensorProduct.lift (Algebra.ofId ℚ L₀) fL_alg (fun _ _ => mul_comm _ _)
    have hint : IsIntegral ℚ ((1 : ℚ) ⊗ₜ[R₀] a') :=
      Algebra.IsIntegral.isIntegral (R := ℚ) ((1 : ℚ) ⊗ₜ[R₀] a')
    have hint_img : IsIntegral ℚ (g_alg ((1 : ℚ) ⊗ₜ[R₀] a')) := hint.map g_alg
    have hval : g_alg ((1 : ℚ) ⊗ₜ[R₀] a') = algebraMap S₀ L₀ s := by
      simp [g_alg, fL_alg, hfa]
    rw [hval] at hint_img
    exact hint_img.isAlgebraic
  have : Countable (Polynomial ℚ) := by
    let enc : Polynomial ℚ → List ℚ := fun p => List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i)
    refine Function.Injective.countable (f := enc) (fun p q hpq => ?_)
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      have := congrArg List.length hpq
      simpa [enc] using this
    ext n
    by_cases hn : n < p.natDegree + 1
    · have hnq : n < q.natDegree + 1 := hlen ▸ hn
      have hget := congrArg (fun l : List ℚ => l[n]?) hpq
      simp only [enc, List.getElem?_ofFn, hn, hnq, ↓reduceDIte] at hget
      exact Option.some.inj hget
    · have hnp : p.natDegree < n := by omega
      have hnq : q.natDegree < n := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hnp, Polynomial.coeff_eq_zero_of_natDegree_lt hnq]
  have hset_count : Set.Countable {x : L₀ | IsAlgebraic ℚ x} := by
    have hsub : {x : L₀ | IsAlgebraic ℚ x} ⊆
        ⋃ (p : {p : Polynomial ℚ // p ≠ 0}), {x : L₀ | Polynomial.aeval x p.1 = 0} := by
      intro x hx
      obtain ⟨p, hp0, hpx⟩ := hx
      exact Set.mem_iUnion.mpr ⟨⟨p, hp0⟩, hpx⟩
    refine Set.Countable.mono hsub (Set.countable_iUnion fun p => ?_)
    have hmap_ne : p.1.map (algebraMap ℚ L₀) ≠ 0 := by
      rw [Polynomial.map_ne_zero_iff (algebraMap ℚ L₀).injective]
      exact p.2
    have hfin : Set.Finite {x : L₀ | (p.1.map (algebraMap ℚ L₀)).IsRoot x} :=
      Polynomial.finite_setOfPred_isRoot hmap_ne
    refine hfin.countable.mono fun x hx => ?_
    change (p.1.map (algebraMap ℚ L₀)).IsRoot x
    rw [Polynomial.IsRoot, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
    exact hx
  have : Countable {x : L₀ | IsAlgebraic ℚ x} := hset_count.to_subtype
  let emb : S₀ → {x : L₀ | IsAlgebraic ℚ x} := fun s => ⟨algebraMap S₀ L₀ s, hS_alg s⟩
  have hemb_inj : Function.Injective emb := by
    intro s₁ s₂ h
    exact hS₀L₀_inj (congrArg Subtype.val h)
  exact not_countable_S₀ hemb_inj.countable

end OMA.P_mo_428132

theorem OMA.solution : type_of% @OMA.S_mo_428132.main := by
  exact ⟨OMA.P_mo_428132.R₀, inferInstance, inferInstance, inferInstance,
    OMA.P_mo_428132.S₀, inferInstance, inferInstance,
    ⟨AlgEquiv.refl⟩, OMA.P_mo_428132.regularAlgebra_R₀_S₀,
    OMA.P_mo_428132.not_isFilteredEtaleColimit_R₀_S₀⟩
