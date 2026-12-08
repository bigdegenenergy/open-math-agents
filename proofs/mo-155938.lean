import OMAStatements.S_mo_155938

open OMA.S_mo_155938

namespace OMA.P_mo_155938

open NumberField IsDedekindDomain
open scoped Topology Pointwise

section OrderFacts

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

lemma order_isIntegral (j : E) (hj : j ^ 2 = -1) :
    ∀ x ∈ order F E j, IsIntegral ℤ x := by
  intro x hx
  have hle : order F E j ≤ (integralClosure ℤ E).toSubring := by
    apply Subring.closure_le.mpr
    rintro y (⟨a, rfl⟩ | rfl)
    · exact (a.2).map (IsScalarTower.toAlgHom ℤ F E)
    · refine ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), ?_⟩
      simp [hj]
  exact hle hx

lemma exists_nat_mul_mem_ringOfIntegers (y : F) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : 𝓞 F, algebraMap (𝓞 F) F a = (n : F) * y := by
  obtain ⟨⟨a, ha⟩, h1⟩ :=
    (Algebra.IsIntegral.isIntegral (R := ℚ) y).exists_multiple_integral_of_isLocalization
      (nonZeroDivisors ℤ) _
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  have h1' : IsIntegral ℤ ((a : F) * y) := by
    simpa [Algebra.smul_def] using h1
  refine ⟨a.natAbs, Int.natAbs_pos.mpr ha0, ⟨(a.natAbs : F) * y, ?_⟩, rfl⟩
  rcases Int.natAbs_eq a with h | h
  · have hcast : (a.natAbs : F) = (a : F) := by rw [← Int.cast_natCast, ← h]
    rw [hcast, mem_integralClosure_iff]
    exact h1'
  · have hcast : (a.natAbs : F) = -(a : F) := by
      have h2 : (a.natAbs : ℤ) = -a := by omega
      rw [← Int.cast_natCast, h2, Int.cast_neg]
    rw [hcast, neg_mul, mem_integralClosure_iff]
    exact h1'.neg

lemma exists_nat_mul_mem_order (j : E) (hadj : Algebra.adjoin F {j} = ⊤) (x : E) :
    ∃ n : ℕ, 0 < n ∧ (n : E) * x ∈ order F E j := by
  have hx : x ∈ Algebra.adjoin F ({j} : Set E) := by rw [hadj]; trivial
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · rintro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst hy
    refine ⟨1, Nat.one_pos, ?_⟩
    rw [Nat.cast_one, one_mul]
    exact Subring.subset_closure (Or.inr rfl)
  · intro r
    obtain ⟨n, hn, a, ha⟩ := exists_nat_mul_mem_ringOfIntegers (F := F) r
    refine ⟨n, hn, ?_⟩
    have hmem : (algebraMap F E) (algebraMap (𝓞 F) F a) ∈ order F E j :=
      Subring.subset_closure (Or.inl ⟨a, rfl⟩)
    rw [ha, map_mul, map_natCast] at hmem
    exact hmem
  · rintro y z _ _ ⟨n₁, hn₁, h₁⟩ ⟨n₂, hn₂, h₂⟩
    refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_⟩
    push_cast
    rw [mul_add]
    refine (order F E j).add_mem ?_ ?_
    · have : (n₁ : E) * (n₂ : E) * y = (n₂ : E) * ((n₁ : E) * y) := by ring
      rw [this]
      exact (order F E j).mul_mem (natCast_mem (order F E j) n₂) h₁
    · have : (n₁ : E) * (n₂ : E) * z = (n₁ : E) * ((n₂ : E) * z) := by ring
      rw [this]
      exact (order F E j).mul_mem (natCast_mem (order F E j) n₁) h₂
  · rintro y z _ _ ⟨n₁, hn₁, h₁⟩ ⟨n₂, hn₂, h₂⟩
    refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_⟩
    push_cast
    have : (n₁ : E) * (n₂ : E) * (y * z) = ((n₁ : E) * y) * ((n₂ : E) * z) := by ring
    rw [this]
    exact (order F E j).mul_mem h₁ h₂

lemma exists_conductor (j : E) (hadj : Algebra.adjoin F {j} = ⊤) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ x : 𝓞 E, (m : E) * (x : E) ∈ order F E j := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := 𝓞 E)
  choose n hn_pos hn_mem using fun g : 𝓞 E => exists_nat_mul_mem_order j hadj (g : E)
  let m : ℕ := 2 * ∏ g ∈ S, n g
  have hm_pos : 0 < ∏ g ∈ S, n g := Finset.prod_pos fun g _ => hn_pos g
  refine ⟨m, by omega, fun x => ?_⟩
  have hx : x ∈ Submodule.span ℤ (S : Set (𝓞 E)) := by rw [hS]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro g hg
    have hdvd : n g ∣ m := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem n hg) 2
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Nat.cast_mul, mul_comm (n g : E), mul_assoc]
    exact (order F E j).mul_mem (natCast_mem (order F E j) k) (hn_mem g)
  · simp
  · intro a b _ _ ha hb
    simpa [mul_add] using (order F E j).add_mem ha hb
  · intro c a _ ha
    have : (m : E) * ((c • a : 𝓞 E) : E) = (c : E) * ((m : E) * (a : E)) := by
      simp [Algebra.smul_def]; ring
    rw [this]
    exact (order F E j).mul_mem (intCast_mem (order F E j) c) ha

end OrderFacts

section IntegralAdeles

variable (E : Type) [Field E] [NumberField E]

/-- The subring `∏_v 𝒪_v` of integral finite adeles of `E`. -/
noncomputable def intAdeles : Subring (FiniteAdeleRing (𝓞 E) E) where
  carrier := { a | ∀ v : HeightOneSpectrum (𝓞 E), a v ∈ v.adicCompletionIntegers E }
  mul_mem' ha hb v := mul_mem (ha v) (hb v)
  one_mem' v := one_mem _
  add_mem' ha hb v := add_mem (ha v) (hb v)
  zero_mem' v := zero_mem _
  neg_mem' ha v := neg_mem (ha v)

lemma isOpen_intAdeles : IsOpen (intAdeles E : Set (FiniteAdeleRing (𝓞 E) E)) := by
  exact RestrictedProduct.isOpen_forall_mem (fun v => Valued.isOpen_valuationSubring _)

lemma isClosed_intAdeles : IsClosed (intAdeles E : Set (FiniteAdeleRing (𝓞 E) E)) :=
  (intAdeles E).toAddSubgroup.isClosed_of_isOpen (isOpen_intAdeles E)

lemma algebraMap_mem_intAdeles_of_isIntegral {x : E} (hx : IsIntegral ℤ x) :
    algebraMap E (FiniteAdeleRing (𝓞 E) E) x ∈ intAdeles E := by
  intro v
  have : (⟨x, hx⟩ : 𝓞 E) ∈ (⊤ : Set (𝓞 E)) := trivial
  exact HeightOneSpectrum.coe_mem_adicCompletionIntegers v ⟨x, hx⟩

lemma mem_intAdeles_algebraMap_iff (x : E) :
    algebraMap E (FiniteAdeleRing (𝓞 E) E) x ∈ intAdeles E ↔
      x ∈ (algebraMap (𝓞 E) E).range := by
  constructor
  · intro hx
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 E) (K := E) x
    intro v
    have hv := hx v
    rw [FiniteAdeleRing.algebraMap_apply, HeightOneSpectrum.mem_adicCompletionIntegers,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hv
    exact hv
  · rintro ⟨a, rfl⟩
    exact algebraMap_mem_intAdeles_of_isIntegral E a.2

lemma exists_prime_val_lt_one_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    ∃ v : HeightOneSpectrum (𝓞 E),
      Valued.v (algebraMap E (v.adicCompletion E) (m : E)) < 1 := by
  have hm0 : (m : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnotunit : ¬ IsUnit (m : 𝓞 E) := by
    rintro ⟨u, hu⟩
    have hmul : (m : E) * ((u⁻¹ : (𝓞 E)ˣ) : E) = 1 := by
      have : (m : 𝓞 E) * (u⁻¹ : (𝓞 E)ˣ) = 1 := by rw [← hu]; simp
      simpa [map_mul, map_natCast, map_one] using congrArg (algebraMap (𝓞 E) E) this
    have hint : IsIntegral ℤ ((m : ℚ)⁻¹) := by
      have h1 : IsIntegral ℤ (((u⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : E) := ((u⁻¹ : (𝓞 E)ˣ) : 𝓞 E).2
      have heq : (((u⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : E) = algebraMap ℚ E (m : ℚ)⁻¹ := by
        have hmE : (m : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        apply mul_left_cancel₀ hmE
        rw [hmul, map_inv₀, map_natCast, mul_inv_cancel₀ hmE]
      rw [heq] at h1
      exact (isIntegral_algebraMap_iff (algebraMap ℚ E).injective).mp h1
    have hmem := IsIntegrallyClosed.isIntegral_iff.mp hint
    obtain ⟨z, hz⟩ := hmem
    have hmz : (m : ℤ) * z = 1 := by
      have hz' : (z : ℚ) = (m : ℚ)⁻¹ := by simpa using hz
      have : (m : ℚ) * (z : ℚ) = 1 := by
        rw [hz', mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
      exact_mod_cast this
    have hdvd : (m : ℤ) ∣ 1 := ⟨z, hmz.symm⟩
    have : m = 1 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa using this
    omega
  have hne_top : Ideal.span {(m : 𝓞 E)} ≠ ⊤ := by
    rwa [ne_eq, Ideal.span_singleton_eq_top]
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne_top
  have hP0 : P ≠ ⊥ := by
    intro hbot
    rw [hbot] at hle
    exact hm0 (Ideal.mem_bot.mp (hle (Ideal.subset_span rfl)))
  let v : HeightOneSpectrum (𝓞 E) := ⟨P, hPmax.isPrime, hP0⟩
  refine ⟨v, ?_⟩
  rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  have hmem : (m : 𝓞 E) ∈ v.asIdeal := hle (Ideal.subset_span rfl)
  change v.valuation E (algebraMap (𝓞 E) E (m : 𝓞 E)) < 1
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  exact (HeightOneSpectrum.intValuation_lt_one_iff_mem v (m : 𝓞 E)).mpr hmem

/-- `𝓞 E` is dense in `v.adicCompletionIntegers E`. -/
lemma exists_ringOfIntegers_approx_at_place (v : HeightOneSpectrum (𝓞 E))
    (a : v.adicCompletion E) (ha : a ∈ v.adicCompletionIntegers E) (n : ℕ) :
    ∃ r : 𝓞 E, Valued.v (algebraMap (𝓞 E) (v.adicCompletion E) r - a) ≤
      WithZero.exp (-(n : ℤ)) := by
  have hopen : IsOpen { y : v.adicCompletion E |
      Valued.v (y - a) < WithZero.exp (-(n : ℤ)) } := by
    obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer E
    have hπn : Valued.v (algebraMap E (v.adicCompletion E) (π ^ n)) =
        WithZero.exp (-(n : ℤ)) := by
      rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation', map_pow, hπ, ← WithZero.exp_nsmul]
      simp
    have heq : { y : v.adicCompletion E | Valued.v (y - a) < WithZero.exp (-(n : ℤ)) } =
        (fun y : v.adicCompletion E => y - a) ⁻¹'
          { x : v.adicCompletion E |
            Valued.v.restrict x <
              Valued.v.restrict (algebraMap E (v.adicCompletion E) (π ^ n)) } := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Valuation.restrict_lt_iff_lt_embedding,
        Valuation.embedding_restrict, hπn]
    rw [heq]
    exact (Valued.isOpen_ball (v.adicCompletion E) _).preimage (continuous_sub_right a)
  have hne : ({ y : v.adicCompletion E |
      Valued.v (y - a) < WithZero.exp (-(n : ℤ)) }).Nonempty :=
    ⟨a, by simp⟩
  obtain ⟨k, hk⟩ :=
    (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 E) (K := E) (v := v)).exists_mem_open hopen hne
  have hk_le : Valued.v (algebraMap E (v.adicCompletion E) k - a) ≤ WithZero.exp (-(n : ℤ)) :=
    le_of_lt hk
  have hk_int : v.valuation E k ≤ 1 := by
    have h1 : Valued.v (algebraMap E (v.adicCompletion E) k) ≤ 1 := by
      have hsub : algebraMap E (v.adicCompletion E) k =
          (algebraMap E (v.adicCompletion E) k - a) + a := by ring
      rw [hsub]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · exact le_trans hk_le (by rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega))
      · exact ha
    rwa [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at h1
  -- Write k = num / den with den ∉ v.asIdeal using localization at v.asIdeal
  obtain ⟨⟨num, den, hden⟩, hkd⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 E)) k
  have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden
  -- Instead, clear v-part of den using a uniformizer or just use valuation_le_one_iff
  -- Actually: since v.valuation E k ≤ 1, v.intValuation num ≤ v.intValuation den.
  -- Better: use Ideal factorization or write num/den with den ∉ v.asIdeal via π.
  -- Let's use IsLocalization.AtPrime!
  let L_v := Localization.AtPrime v.asIdeal
  have hk_loc : ∃ x : 𝓞 E, ∃ s : 𝓞 E, s ∉ v.asIdeal ∧
      algebraMap (𝓞 E) E s * k = algebraMap (𝓞 E) E x := by
    -- Factor out powers of v from Ideal.span {den} and Ideal.span {num}
    -- Or use HeightOneSpectrum.valuation_le_one_iff? Let's do it directly with uniformizer!
    by_cases hnum0 : num = 0
    · refine ⟨0, 1, v.isPrime.one_notMem, ?_⟩
      have hk0 : k = 0 := by
        have : k * algebraMap (𝓞 E) E den = 0 := by simpa [hnum0] using hkd
        exact (mul_eq_zero.mp this).resolve_right (by simpa using hden0)
      simp [hk0]
    · -- Let d be the v-adic multiplicity of den. Pick t ∈ E with v-val = exp(d) and t ∈ 𝒪_v?
      -- Even simpler: pick π with v.intValuation π = exp(-1)? No, π might divide other primes, that's fine!
      -- Wait: if v.intValuation den = exp(-d), we want s ∈ 𝓞 E with s ∉ v.asIdeal and s * k ∈ 𝓞 E? No!
      -- Wait: s * k doesn't need to be in 𝓞 E, it only needs to be in 𝓞 E! Wait: if k has poles at OTHER primes,
      -- then s * k ∈ 𝓞 E only if s kills the OTHER primes too!
      -- YES! We CAN choose s ∈ 𝓞 E \ v.asIdeal such that s * k ∈ 𝓞 E!
      -- Let's check: I := { s : 𝓞 E | s * k ∈ 𝓞 E } is a nonzero ideal of 𝓞 E.
      -- If I ⊆ v.asIdeal, then for EVERY s ∈ I, v.asIdeal ∣ s... wait:
      -- Better: in the Dedekind domain 𝓞 E, den * k = num.
      -- Consider the ideal J = { s : 𝓞 E | algebraMap (𝓞 E) E s * k ∈ (algebraMap (𝓞 E) E).range }.
      -- Since den ∈ J, J ≠ ⊥.
      -- If J ⊆ v.asIdeal, then... wait: we know v.valuation E k ≤ 1!
      -- Let's show J ⊄ v.asIdeal!
      -- Take any prime ideal factorization: (num) / (den) = ...
      -- Actually, even simpler! By Strong Approximation? No, we are PROVING Strong Approximation!
      -- How do we show ∃ s ∈ 𝓞 E \ v.asIdeal, s * k ∈ 𝓞 E from v.valuation E k ≤ 1?
      -- In a Dedekind domain, for any a, b ∈ 𝓞 E with b ≠ 0 and v(a) ≤ v(b):
      -- Look at Ideal.span {a} : Ideal.span {b} = { s ∈ 𝓞 E | s * a ∈ Ideal.span {b} } = { s | s * (a/b) ∈ 𝓞 E }!
      -- Let J := (Ideal.span {den}).colon (Ideal.span {num})? Wait: s * num ∈ (den) ↔ s * (num / den) ∈ 𝓞 E!
      -- Let's check: J = { s : 𝓞 E | s * num ∈ Ideal.span {den} } = (Ideal.span {den}).colon (Ideal.span {num})!
      -- Wait: J * Ideal.span {num} ≤ Ideal.span {den}, and in a Dedekind domain,
      -- J = Ideal.span {den} / gcd(Ideal.span {den}, Ideal.span {num})!
      -- Specifically, in a Dedekind domain, Ideal.span {den} ≤ (Ideal.span {den} ⊔ Ideal.span {num}) * J?
      -- Even simpler: Ideal.span {den} = (Ideal.span {den} ⊔ Ideal.span {num}) * J!
      -- Let's check v-adic multiplicity!
      -- Since v(num) ≤ v(den), emultiplicity v (Ideal.span {den}) ≤ emultiplicity v (Ideal.span {num}).
      -- Wait: in Ideal.span {den} = G * J where G = Ideal.span {den} ⊔ Ideal.span {num}:
      -- v-multiplicity of G is min(v(den), v(num)) = v(den)!
      -- Therefore v-multiplicity of J is v(den) - v(den) = 0, so v ∤ J, so J ⊄ v.asIdeal!!
      let G : Ideal (𝓞 E) := Ideal.span {den} ⊔ Ideal.span {num}
      have hG0 : G ≠ ⊥ := by
        intro h
        have : den ∈ (⊥ : Ideal (𝓞 E)) := h ▸ Ideal.mem_sup_left (Ideal.subset_span rfl)
        exact hden0 (Ideal.mem_bot.mp this)
      have hGdvd : G ∣ Ideal.span {den} := Ideal.dvd_iff_le.mpr le_sup_left
      obtain ⟨J, hJ⟩ := hGdvd
      have hJ0 : J ≠ ⊥ := by
        intro h
        rw [h, Submodule.mul_bot] at hJ
        exact hden0 (Ideal.span_singleton_eq_bot.mp hJ)
      have hJv : ¬ (J ≤ v.asIdeal) := by
        intro hle
        have hvdvdJ : v.asIdeal ∣ J := Ideal.dvd_iff_le.mpr hle
        have hmul_le : v.intValuation num ≤ v.intValuation den := by
          have h1 := congrArg (v.valuation E) hkd
          simp only [map_mul, HeightOneSpectrum.valuation_of_algebraMap] at h1
          have h2 : v.valuation E k * v.intValuation den ≤ 1 * v.intValuation den :=
            mul_le_mul_of_nonneg_right hk_int (zero_le')
          rwa [one_mul, h1] at h2
        have hcnt_le : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {den})).factors ≤
            (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {num})).factors := by
          rw [v.intValuation_if_neg hnum0, v.intValuation_if_neg hden0, WithZero.exp_le_exp,
            neg_le_neg_iff, Int.ofNat_le] at hmul_le
          exact hmul_le
        -- Count of v in G = min(count in den, count in num) = count in den!
        -- Actually even simpler: G ∣ Ideal.span {den} and G ∣ Ideal.span {num},
        -- so count_v(den) = count_v(G) + count_v(J).
        -- Wait: we only need v^c ∣ G where c = count_v(den)!
        -- Because v^c ∣ (den) and v^c ∣ (num) (since c ≤ count_v(num)), so (den) ⊔ (num) ≤ v^c, so v^c ∣ G!
        -- And v ∣ J, so v^(c+1) ∣ G * J = (den), contradiction!!
        set c := (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {den})).factors
        have hvc_den : v.asIdeal ^ c ∣ Ideal.span {den} := by
          rw [← v.intValuation_le_pow_iff_dvd, v.intValuation_if_neg hden0]
        have hvc_num : v.asIdeal ^ c ∣ Ideal.span {num} := by
          rw [← v.intValuation_le_pow_iff_dvd, v.intValuation_if_neg hnum0, WithZero.exp_le_exp,
            neg_le_neg_iff, Int.ofNat_le]
          exact hcnt_le
        have hvc_G : v.asIdeal ^ c ∣ G := by
          rw [Ideal.dvd_iff_le] at hvc_den hvc_num ⊢
          exact sup_le hvc_den hvc_num
        have hvc1 : v.asIdeal ^ (c + 1) ∣ Ideal.span {den} := by
          rw [pow_succ, hJ]
          exact mul_dvd_mul hvc_G hvdvdJ
        rw [← v.intValuation_le_pow_iff_dvd, v.intValuation_if_neg hden0, WithZero.exp_le_exp,
          neg_le_neg_iff, Int.ofNat_le] at hvc1
        omega
      obtain ⟨s, hsJ, hsv⟩ := SetLike.not_le_iff_exists.mp hJv
      have hsnum : s * num ∈ Ideal.span {den} := by
        have : Ideal.span {s} * Ideal.span {num} ≤ Ideal.span {den} := by
          rw [hJ, mul_comm G J]
          exact mul_le_mul' (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hsJ)) le_sup_right
        exact this (Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span rfl))
      obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hsnum
      refine ⟨x, s, hsv, ?_⟩
      have h1 : algebraMap (𝓞 E) E s * (k * algebraMap (𝓞 E) E den) =
          algebraMap (𝓞 E) E x * algebraMap (𝓞 E) E den := by
        rw [hkd, ← map_mul, ← map_mul, hx, mul_comm]
      have hdenE : algebraMap (𝓞 E) E den ≠ 0 := by simpa using hden0
      exact mul_right_cancel₀ hdenE (by rw [mul_assoc]; exact h1)
  obtain ⟨x, s, hsv, hsk⟩ := hk_loc
  -- Since s ∉ v.asIdeal and v.asIdeal is maximal, Ideal.span {s} ⊔ v.asIdeal ^ n = ⊤
  have hcop : IsCoprime (Ideal.span {s}) (v.asIdeal ^ n) := by
    apply IsCoprime.pow_right
    rw [Ideal.isCoprime_iff_sup_eq]
    have hmax := v.isMaximal
    by_contra hne
    have heq := hmax.eq_of_le hne le_sup_right
    exact hsv (heq ▸ Ideal.mem_sup_left (Ideal.subset_span rfl))
  rw [Ideal.isCoprime_iff_add] at hcop
  have h1mem : (1 : 𝓞 E) ∈ Ideal.span {s} ⊔ v.asIdeal ^ n := by
    rw [← Ideal.add_eq_sup, hcop, Ideal.one_eq_top]; trivial
  obtain ⟨a1, ha1, b1, hb1, hab1⟩ := Submodule.mem_sup.mp h1mem
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha1
  refine ⟨x * c, ?_⟩
  have hsub : algebraMap (𝓞 E) (v.adicCompletion E) (x * c) - a =
      (algebraMap (𝓞 E) (v.adicCompletion E) (x * c) - algebraMap E (v.adicCompletion E) k) +
      (algebraMap E (v.adicCompletion E) k - a) := by ring
  rw [hsub]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ hk_le)
  -- Show Valued.v (x * c - k) ≤ exp(-n)
  have hdiff : algebraMap (𝓞 E) E (x * c) - k =
      - (algebraMap (𝓞 E) E b1 * k) := by
    have hsE : algebraMap (𝓞 E) E s ≠ 0 := by
      intro h0
      have : s = 0 := (FaithfulSMul.algebraMap_injective (𝓞 E) E) (by simpa using h0)
      exact hsv (this ▸ v.asIdeal.zero_mem)
    apply mul_left_cancel₀ hsE
    have hsc : s * c + b1 = 1 := hab1
    calc algebraMap (𝓞 E) E s * (algebraMap (𝓞 E) E (x * c) - k)
        = algebraMap (𝓞 E) E s * algebraMap (𝓞 E) E x * algebraMap (𝓞 E) E c -
          algebraMap (𝓞 E) E s * k := by rw [map_mul]; ring
      _ = algebraMap (𝓞 E) E s * algebraMap (𝓞 E) E x * algebraMap (𝓞 E) E c -
          algebraMap (𝓞 E) E x := by rw [hsk]
      _ = algebraMap (𝓞 E) E x * (algebraMap (𝓞 E) E (s * c) - 1) := by rw [map_mul]; ring
      _ = algebraMap (𝓞 E) E x * (- algebraMap (𝓞 E) E b1) := by
          congr 1
          have : algebraMap (𝓞 E) E (s * c) + algebraMap (𝓞 E) E b1 = 1 := by
            rw [← map_add, hsc, map_one]
          linear_combination this
      _ = algebraMap (𝓞 E) E s * -(algebraMap (𝓞 E) E b1 * k) := by
          rw [← hsk]; ring
  have hdiff' : algebraMap (𝓞 E) (v.adicCompletion E) (x * c) - algebraMap E (v.adicCompletion E) k =
      algebraMap E (v.adicCompletion E) (algebraMap (𝓞 E) E (x * c) - k) := by
    rw [map_sub]; rfl
  rw [hdiff', hdiff, map_neg, map_mul, Valuation.map_neg, map_mul]
  have hb1_val : Valued.v (algebraMap E (v.adicCompletion E) (algebraMap (𝓞 E) E b1)) ≤
      WithZero.exp (-(n : ℤ)) := by
    rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_le_pow_iff_mem]
    exact hb1
  have hk_val : Valued.v (algebraMap E (v.adicCompletion E) k) ≤ 1 := by
    rwa [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  simpa using mul_le_mul' hb1_val hk_val

/-- Simultaneous approximation of integral finite adeles by `𝓞 E`. -/
lemma exists_ringOfIntegers_approx_finset (S : Finset (HeightOneSpectrum (𝓞 E)))
    (a : FiniteAdeleRing (𝓞 E) E) (ha : a ∈ intAdeles E) (n : ℕ) :
    ∃ r : 𝓞 E, ∀ v ∈ S,
      Valued.v (algebraMap (𝓞 E) (v.adicCompletion E) r - a v) ≤ WithZero.exp (-(n : ℤ)) := by
  classical
  choose r_v hr_v using fun v : S =>
    exists_ringOfIntegers_approx_at_place E v.1 (a v.1) (ha v.1) n
  have hpair : Pairwise (fun (u v : S) => IsCoprime (u.1.asIdeal ^ n) (v.1.asIdeal ^ n)) := by
    intro u v huv
    apply IsCoprime.pow
    rw [Ideal.isCoprime_iff_sup_eq]
    have hne : u.1.asIdeal ≠ v.1.asIdeal := fun h => huv (Subtype.ext (HeightOneSpectrum.ext h))
    exact u.1.isMaximal.coprime_of_ne v.1.isMaximal hne
  obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective hpair (fun v : S => Ideal.Quotient.mk _ (r_v v))
  refine ⟨r, fun v hv => ?_⟩
  let v' : S := ⟨v, hv⟩
  have hmod : r - r_v v' ∈ v.asIdeal ^ n := Ideal.Quotient.eq.mp (hr v')
  have hsub : algebraMap (𝓞 E) (v.adicCompletion E) r - a v =
      algebraMap (𝓞 E) (v.adicCompletion E) (r - r_v v') +
      (algebraMap (𝓞 E) (v.adicCompletion E) (r_v v') - a v) := by
    rw [map_sub]; ring
  rw [hsub]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hr_v v'))
  change Valued.v ((algebraMap (𝓞 E) E (r - r_v v') : v.adicCompletion E)) ≤ _
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
    HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_le_pow_iff_mem]
  exact hmod

lemma exists_ball_subset_nhds (v : HeightOneSpectrum (𝓞 E))
    (a : v.adicCompletionIntegers E) (t : Set (v.adicCompletionIntegers E))
    (ht : t ∈ 𝓝 a) :
    ∃ n : ℕ, { y : v.adicCompletionIntegers E |
      Valued.v ((y : v.adicCompletion E) - (a : v.adicCompletion E)) ≤
        WithZero.exp (-(n : ℤ)) } ⊆ t := by
  rw [nhds_induced] at ht
  obtain ⟨W, hW, hWsub⟩ := ht
  rw [Valued.mem_nhds] at hW
  obtain ⟨γ, hγ⟩ := hW
  let γ' : WithZero (Multiplicative ℤ) := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
  have hγ'0 : γ' ≠ 0 :=
    (γ.isUnit.map MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom).ne_zero
  obtain ⟨z, hz⟩ := WithZero.ne_zero_iff_exists.mp hγ'0
  let n : ℕ := (max 0 (-Multiplicative.toAdd z) + 1).toNat
  refine ⟨n, fun y hy => hWsub (hγ ?_)⟩
  change Valued.v.restrict ((y : v.adicCompletion E) - (a : v.adicCompletion E)) < γ.1
  rw [Valuation.restrict_lt_iff_lt_embedding]
  refine lt_of_le_of_lt hy ?_
  change WithZero.exp (-(n : ℤ)) < γ'
  rw [← hz]
  change WithZero.exp (-(n : ℤ)) < WithZero.exp (Multiplicative.toAdd z)
  rw [WithZero.exp_lt_exp]
  omega

lemma exists_uniform_nat_finset {α : Type*} [DecidableEq α] (S : Finset α)
    (P : α → ℕ → Prop) (hmono : ∀ x n m, n ≤ m → P x n → P x m)
    (h : ∀ x ∈ S, ∃ n, P x n) : ∃ N, ∀ x ∈ S, P x N := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x₀ S' _ ih =>
    obtain ⟨N₁, hN₁⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    obtain ⟨N₂, hN₂⟩ := h x₀ (Finset.mem_insert_self x₀ S')
    refine ⟨max N₁ N₂, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hmono _ _ _ (le_max_right N₁ N₂) hN₂
    · exact hmono _ _ _ (le_max_left N₁ N₂) (hN₁ x hx')

/-- `𝓞 E` is dense in `intAdeles E`. -/
lemma intAdeles_subset_closure_ringOfIntegers :
    (intAdeles E : Set (FiniteAdeleRing (𝓞 E) E)) ⊆
      closure (Set.range (algebraMap (𝓞 E) (FiniteAdeleRing (𝓞 E) E))) := by
  classical
  intro a ha
  rw [mem_closure_iff]
  intro U hU haU
  let f := RestrictedProduct.structureMap
    (fun v : HeightOneSpectrum (𝓞 E) => v.adicCompletion E)
    (fun v : HeightOneSpectrum (𝓞 E) => (v.adicCompletionIntegers E : Set (v.adicCompletion E)))
    Filter.cofinite
  have hf_cont : Continuous f := RestrictedProduct.isEmbedding_structureMap.continuous
  let a' : Π v : HeightOneSpectrum (𝓞 E), v.adicCompletionIntegers E := fun v => ⟨a v, ha v⟩
  have hfa' : f a' = a := by ext v; rfl
  have hpre : f ⁻¹' U ∈ 𝓝 a' := hf_cont.continuousAt.preimage_mem_nhds (hfa' ▸ hU.mem_nhds haU)
  rw [nhds_pi, Filter.mem_pi'] at hpre
  obtain ⟨S, t, ht, ht_sub⟩ := hpre
  obtain ⟨N, hN⟩ := exists_uniform_nat_finset S
    (fun v n => { y : v.adicCompletionIntegers E |
      Valued.v ((y : v.adicCompletion E) - a v) ≤ WithZero.exp (-(n : ℤ)) } ⊆ t v)
    (fun v n₁ n₂ hle h y hy =>
      h (le_trans hy (WithZero.exp_le_exp.mpr (neg_le_neg (Int.ofNat_le.mpr hle)))))
    (fun v _ => exists_ball_subset_nhds E v (a' v) (t v) (ht v))
  obtain ⟨r, hr⟩ := exists_ringOfIntegers_approx_finset E S a ha N
  refine ⟨algebraMap (𝓞 E) (FiniteAdeleRing (𝓞 E) E) r, ?_, ⟨r, rfl⟩⟩
  let r' : Π v : HeightOneSpectrum (𝓞 E), v.adicCompletionIntegers E :=
    fun v => ⟨algebraMap (𝓞 E) (v.adicCompletion E) r,
      HeightOneSpectrum.coe_mem_adicCompletionIntegers v r⟩
  have hfr' : f r' = algebraMap (𝓞 E) (FiniteAdeleRing (𝓞 E) E) r := by ext v; rfl
  rw [← hfr']
  exact ht_sub fun v hv => hN v (Finset.mem_coe.mp hv) (hr v (Finset.mem_coe.mp hv))

/-- Every finite adele can be cleared into `intAdeles E` by a nonzero element of `𝓞 E`. -/
lemma exists_mul_mem_intAdeles (a : FiniteAdeleRing (𝓞 E) E) :
    ∃ d : 𝓞 E, d ≠ 0 ∧ algebraMap (𝓞 E) (FiniteAdeleRing (𝓞 E) E) d * a ∈ intAdeles E := by
  classical
  have hfin : { v : HeightOneSpectrum (𝓞 E) | a v ∉ v.adicCompletionIntegers E }.Finite := a.2
  let S := hfin.toFinset
  choose b hb_mem hb_int using fun v : S =>
    HeightOneSpectrum.adicCompletion.mul_nonZeroDivisor_mem_adicCompletionIntegers v.1 (a v.1)
  let d : 𝓞 E := ∏ v ∈ S.attach, b v
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => nonZeroDivisors.ne_zero (hb_mem v)
  refine ⟨d, hd0, fun v => ?_⟩
  by_cases hv : v ∈ S
  · let v' : S := ⟨v, hv⟩
    have hdvd : b v' ∣ d := Finset.dvd_prod_of_mem b (Finset.mem_attach S v')
    obtain ⟨c, hc⟩ := hdvd
    change algebraMap (𝓞 E) (v.adicCompletion E) d * a v ∈ v.adicCompletionIntegers E
    rw [hc, map_mul, mul_comm (algebraMap _ _ (b v')), mul_assoc]
    refine mul_mem (HeightOneSpectrum.coe_mem_adicCompletionIntegers v c) ?_
    rw [mul_comm]
    exact hb_int v'
  · have hav : a v ∈ v.adicCompletionIntegers E := by
      by_contra h
      exact hv (hfin.mem_toFinset.mpr h)
    exact mul_mem (HeightOneSpectrum.coe_mem_adicCompletionIntegers v d) hav

/-- Strong approximation: `E` is dense in `FiniteAdeleRing (𝓞 E) E`. -/
lemma denseRange_algebraMap_finiteAdeleRing :
    DenseRange (algebraMap E (FiniteAdeleRing (𝓞 E) E)) := by
  intro a
  obtain ⟨d, hd0, hda⟩ := exists_mul_mem_intAdeles E a
  have hdE : algebraMap (𝓞 E) E d ≠ 0 := by simpa using hd0
  let d_inv : E := (algebraMap (𝓞 E) E d)⁻¹
  have hmul_cont : Continuous (fun x : FiniteAdeleRing (𝓞 E) E =>
      algebraMap E (FiniteAdeleRing (𝓞 E) E) d_inv * x) := continuous_mul_left _
  have hmem : algebraMap (𝓞 E) (FiniteAdeleRing (𝓞 E) E) d * a ∈
      closure (Set.range (algebraMap (𝓞 E) (FiniteAdeleRing (𝓞 E) E))) :=
    intAdeles_subset_closure_ringOfIntegers E hda
  have hmap : algebraMap E (FiniteAdeleRing (𝓞 E) E) d_inv *
      (algebraMap (𝓞 E) (FiniteAdeleRing (𝓞 E) E) d * a) ∈
      closure ((fun x => algebraMap E (FiniteAdeleRing (𝓞 E) E) d_inv * x) ''
        Set.range (algebraMap (𝓞 E) (FiniteAdeleRing (𝓞 E) E))) :=
    image_closure_subset_closure_image hmul_cont ⟨_, hmem, rfl⟩
  have heq : algebraMap E (FiniteAdeleRing (𝓞 E) E) d_inv *
      (algebraMap (𝓞 E) (FiniteAdeleRing (𝓞 E) E) d * a) = a := by
    rw [← mul_assoc]
    change algebraMap E (FiniteAdeleRing (𝓞 E) E) d_inv *
      algebraMap E (FiniteAdeleRing (𝓞 E) E) (algebraMap (𝓞 E) E d) * a = a
    rw [← map_mul, inv_mul_cancel₀ hdE, map_one, one_mul]
  rw [heq] at hmap
  refine closure_mono ?_ hmap
  rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
  exact ⟨d_inv * algebraMap (𝓞 E) E r, by rw [map_mul]; rfl⟩

end IntegralAdeles

section LocalOrdersStructure

variable {E : Type} [Field E] [NumberField E]
variable {L : Subring E} {m : ℕ}

/-- The open subgroup `m • 𝒪̂` of `FiniteAdeleRing (𝓞 E) E`. -/
noncomputable def mIntAdeles (E : Type) [Field E] [NumberField E] (m : ℕ) :
    Set (FiniteAdeleRing (𝓞 E) E) :=
  { a | ∀ v : HeightOneSpectrum (𝓞 E),
      Valued.v (a v) ≤ Valued.v (algebraMap E (v.adicCompletion E) (m : E)) }

lemma mIntAdeles_eq_image (hm : 0 < m) :
    mIntAdeles E m =
      (fun a : FiniteAdeleRing (𝓞 E) E => algebraMap E (FiniteAdeleRing (𝓞 E) E) (m : E) * a) ''
        (intAdeles E : Set (FiniteAdeleRing (𝓞 E) E)) := by
  have hmE : (m : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext a
  constructor
  · intro ha
    refine ⟨algebraMap E (FiniteAdeleRing (𝓞 E) E) (m : E)⁻¹ * a, fun v => ?_, ?_⟩
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      change Valued.v (algebraMap E (v.adicCompletion E) (m : E)⁻¹ * a v) ≤ 1
      rw [map_mul, map_inv₀, map_inv₀, inv_mul_le_iff₀]
      · simpa using ha v
      · rw [zero_lt_iff, Valuation.ne_zero_iff]
        exact (map_ne_zero_iff _ (algebraMap E (v.adicCompletion E)).injective).mpr hmE
    · dsimp only
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hmE, map_one, one_mul]
  · rintro ⟨b, hb, rfl⟩ v
    change Valued.v (algebraMap E (v.adicCompletion E) (m : E) * b v) ≤
      Valued.v (algebraMap E (v.adicCompletion E) (m : E))
    rw [map_mul]
    exact mul_le_of_le_one_right (zero_le') (hb v)

lemma isOpenMap_mulLeft_unit (u : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    IsOpenMap (fun x : FiniteAdeleRing (𝓞 E) E => (u : FiniteAdeleRing (𝓞 E) E) * x) := by
  let h : FiniteAdeleRing (𝓞 E) E ≃ₜ FiniteAdeleRing (𝓞 E) E :=
    { toFun := fun x => (u : FiniteAdeleRing (𝓞 E) E) * x
      invFun := fun x => (↑u⁻¹ : FiniteAdeleRing (𝓞 E) E) * x
      left_inv := fun x => by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun x => by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]
      continuous_toFun := continuous_mul_left _
      continuous_invFun := continuous_mul_left _ }
  exact h.isOpenMap

lemma isOpen_mIntAdeles (hm : 0 < m) : IsOpen (mIntAdeles E m) := by
  rw [mIntAdeles_eq_image hm]
  have hmE : (m : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let u : (FiniteAdeleRing (𝓞 E) E)ˣ :=
    Units.map (algebraMap E (FiniteAdeleRing (𝓞 E) E)).toMonoidHom (Units.mk0 (m : E) hmE)
  exact isOpenMap_mulLeft_unit u _ (isOpen_intAdeles E)

lemma mIntAdeles_add_mem {a b : FiniteAdeleRing (𝓞 E) E}
    (ha : a ∈ mIntAdeles E m) (hb : b ∈ mIntAdeles E m) :
    a + b ∈ mIntAdeles E m := fun v => by
  change Valued.v (a v + b v) ≤ _
  exact le_trans (Valuation.map_add _ _ _) (max_le (ha v) (hb v))

lemma mIntAdeles_neg_mem {a : FiniteAdeleRing (𝓞 E) E}
    (ha : a ∈ mIntAdeles E m) :
    -a ∈ mIntAdeles E m := fun v => by
  change Valued.v (-(a v)) ≤ _
  simpa [Valuation.map_neg] using ha v

lemma mIntAdeles_zero_mem : (0 : FiniteAdeleRing (𝓞 E) E) ∈ mIntAdeles E m := fun v => by
  change Valued.v (0 : v.adicCompletion E) ≤ _
  simp

lemma mIntAdeles_subset_localOrders (hm : 0 < m)
    (hmL : ∀ x : 𝓞 E, (m : E) * (x : E) ∈ L) :
    mIntAdeles E m ⊆ (localOrders E L : Set (FiniteAdeleRing (𝓞 E) E)) := by
  rw [mIntAdeles_eq_image hm]
  rintro _ ⟨b, hb, rfl⟩
  have hb_cl : b ∈ closure (Set.range (algebraMap (𝓞 E) (FiniteAdeleRing (𝓞 E) E))) :=
    intAdeles_subset_closure_ringOfIntegers E hb
  have hmul_cont : Continuous (fun x : FiniteAdeleRing (𝓞 E) E =>
      algebraMap E (FiniteAdeleRing (𝓞 E) E) (m : E) * x) := continuous_mul_left _
  have hmap := image_closure_subset_closure_image hmul_cont ⟨b, hb_cl, rfl⟩
  refine closure_mono ?_ hmap
  rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
  refine ⟨(m : E) * (r : E), hmL r, ?_⟩
  rw [map_mul]; rfl

lemma localOrders_le_intAdeles (hL_int : ∀ x ∈ L, IsIntegral ℤ x) :
    localOrders E L ≤ intAdeles E := by
  show (localOrders E L : Set (FiniteAdeleRing (𝓞 E) E)) ⊆ (intAdeles E : Set _)
  refine closure_minimal ?_ (isClosed_intAdeles E)
  rintro _ ⟨x, hx, rfl⟩
  exact algebraMap_mem_intAdeles_of_isIntegral E (hL_int x hx)

lemma isOpen_localOrders (hm : 0 < m) (hmL : ∀ x : 𝓞 E, (m : E) * (x : E) ∈ L) :
    IsOpen (localOrders E L : Set (FiniteAdeleRing (𝓞 E) E)) := by
  have hsub : mIntAdeles E m ⊆ (localOrders E L : Set (FiniteAdeleRing (𝓞 E) E)) :=
    mIntAdeles_subset_localOrders hm hmL
  have h0 : (0 : FiniteAdeleRing (𝓞 E) E) ∈ mIntAdeles E m := mIntAdeles_zero_mem
  have hnhds : (localOrders E L : Set (FiniteAdeleRing (𝓞 E) E)) ∈ 𝓝 (0 : FiniteAdeleRing (𝓞 E) E) :=
    Filter.mem_of_superset ((isOpen_mIntAdeles hm).mem_nhds h0) hsub
  exact AddSubgroup.isOpen_of_mem_nhds (localOrders E L).toAddSubgroup hnhds

lemma isClosed_localOrders :
    IsClosed (localOrders E L : Set (FiniteAdeleRing (𝓞 E) E)) :=
  Subring.isClosed_topologicalClosure _

lemma mem_localOrders_iff (hm : 0 < m) (hmL : ∀ x : 𝓞 E, (m : E) * (x : E) ∈ L)
    (a : FiniteAdeleRing (𝓞 E) E) :
    a ∈ localOrders E L ↔
      ∃ l ∈ L, a - algebraMap E (FiniteAdeleRing (𝓞 E) E) l ∈ mIntAdeles E m := by
  constructor
  · intro ha
    have hopen : IsOpen ((fun x => a - x) ⁻¹' mIntAdeles E m) :=
      (isOpen_mIntAdeles hm).preimage (continuous_sub_left a)
    have hmem : a ∈ (fun x => a - x) ⁻¹' mIntAdeles E m := by
      simp [mIntAdeles_zero_mem]
    have ha' : a ∈ closure (L.map (algebraMap E (FiniteAdeleRing (𝓞 E) E)) :
        Set (FiniteAdeleRing (𝓞 E) E)) := ha
    rw [mem_closure_iff] at ha'
    obtain ⟨_, h1, ⟨l, hl, rfl⟩⟩ := ha' _ hopen hmem
    exact ⟨l, hl, h1⟩
  · rintro ⟨l, hl, hsub⟩
    have hl_mem : algebraMap E (FiniteAdeleRing (𝓞 E) E) l ∈ localOrders E L :=
      subset_closure ⟨l, hl, rfl⟩
    have hsub_mem : a - algebraMap E (FiniteAdeleRing (𝓞 E) E) l ∈ localOrders E L :=
      mIntAdeles_subset_localOrders hm hmL hsub
    have heq : a = (a - algebraMap E (FiniteAdeleRing (𝓞 E) E) l) +
        algebraMap E (FiniteAdeleRing (𝓞 E) E) l := by ring
    rw [heq]
    exact (localOrders E L).add_mem hsub_mem hl_mem

lemma mem_localOrders_algebraMap_iff (hm : 0 < m)
    (hmL : ∀ x : 𝓞 E, (m : E) * (x : E) ∈ L) (x : E) :
    algebraMap E (FiniteAdeleRing (𝓞 E) E) x ∈ localOrders E L ↔ x ∈ L := by
  constructor
  · intro hx
    rw [mem_localOrders_iff hm hmL] at hx
    obtain ⟨l, hl, hsub⟩ := hx
    rw [mIntAdeles_eq_image hm] at hsub
    obtain ⟨b, hb, hbeq⟩ := hsub
    have hmE : (m : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : algebraMap E (FiniteAdeleRing (𝓞 E) E) ((m : E)⁻¹ * (x - l)) = b := by
      have h2 : algebraMap E (FiniteAdeleRing (𝓞 E) E) (m : E) *
          algebraMap E (FiniteAdeleRing (𝓞 E) E) ((m : E)⁻¹ * (x - l)) =
          algebraMap E (FiniteAdeleRing (𝓞 E) E) (m : E) * b := by
        rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ hmE, one_mul, map_sub]
        exact hbeq.symm
      have hu : IsUnit (algebraMap E (FiniteAdeleRing (𝓞 E) E) (m : E)) :=
        (isUnit_iff_ne_zero.mpr hmE).map _
      exact hu.mul_left_cancel h2
    have hint : (m : E)⁻¹ * (x - l) ∈ (algebraMap (𝓞 E) E).range := by
      rw [← mem_intAdeles_algebraMap_iff, h1]
      exact hb
    obtain ⟨r, hr⟩ := hint
    have hxl : x - l = (m : E) * (r : E) := by
      have : (m : E) * ((m : E)⁻¹ * (x - l)) = (m : E) * (r : E) := by
        rw [← hr]
      rwa [← mul_assoc, mul_inv_cancel₀ hmE, one_mul] at this
    have : x = (m : E) * (r : E) + l := by linear_combination hxl
    rw [this]
    exact L.add_mem (hmL r) hl
  · intro hx
    exact subset_closure ⟨x, hx, rfl⟩

end LocalOrdersStructure

section IdeleToSubmodule

variable {E : Type} [Field E] [NumberField E]
variable (L : Subring E)

/-- The fractional `L`-ideal `I(α) = { x ∈ E | α⁻¹ * x ∈ L̂ }` associated to a finite idele `α`. -/
noncomputable def ideleIdeal (α : (FiniteAdeleRing (𝓞 E) E)ˣ) : Submodule L E where
  carrier := { x : E | ((α⁻¹ : (FiniteAdeleRing (𝓞 E) E)ˣ) : FiniteAdeleRing (𝓞 E) E) *
      algebraMap E (FiniteAdeleRing (𝓞 E) E) x ∈ localOrders E L }
  add_mem' {x y} hx hy := by
    change _ * algebraMap E _ (x + y) ∈ localOrders E L
    rw [map_add, mul_add]
    exact (localOrders E L).add_mem hx hy
  zero_mem' := by
    change _ * algebraMap E _ 0 ∈ localOrders E L
    simp [(localOrders E L).zero_mem]
  smul_mem' c {x} hx := by
    change _ * algebraMap E _ ((c : E) * x) ∈ localOrders E L
    rw [map_mul, mul_left_comm]
    exact (localOrders E L).mul_mem (subset_closure ⟨c.1, c.2, rfl⟩) hx

lemma ideleIdeal_one {m : ℕ} (hm : 0 < m) (hmL : ∀ x : 𝓞 E, (m : E) * (x : E) ∈ L) :
    ideleIdeal L 1 = (1 : Submodule L E) := by
  ext x
  change (1 : FiniteAdeleRing (𝓞 E) E) * algebraMap E (FiniteAdeleRing (𝓞 E) E) x ∈
    localOrders E L ↔ x ∈ (1 : Submodule L E)
  rw [one_mul, mem_localOrders_algebraMap_iff hm hmL, Submodule.mem_one]
  exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩

lemma ideleIdeal_mul_le (α β : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    ideleIdeal L α * ideleIdeal L β ≤ ideleIdeal L (α * β) := by
  rw [Submodule.mul_le]
  intro x hx y hy
  change (((α * β)⁻¹ : (FiniteAdeleRing (𝓞 E) E)ˣ) : FiniteAdeleRing (𝓞 E) E) *
    algebraMap E (FiniteAdeleRing (𝓞 E) E) (x * y) ∈ localOrders E L
  rw [mul_inv_rev, Units.val_mul, map_mul]
  have heq : (↑β⁻¹ : FiniteAdeleRing (𝓞 E) E) * ↑α⁻¹ *
      (algebraMap E (FiniteAdeleRing (𝓞 E) E) x * algebraMap E (FiniteAdeleRing (𝓞 E) E) y) =
      (↑α⁻¹ * algebraMap E (FiniteAdeleRing (𝓞 E) E) x) *
      (↑β⁻¹ * algebraMap E (FiniteAdeleRing (𝓞 E) E) y) := by ring
  rw [heq]
  exact (localOrders E L).mul_mem hx hy

lemma one_mem_ideleIdeal_mul_inv {m : ℕ} (hm : 2 ≤ m)
    (hL_int : ∀ x ∈ L, IsIntegral ℤ x) (hmL : ∀ x : 𝓞 E, (m : E) * (x : E) ∈ L)
    (α : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    (1 : E) ∈ ideleIdeal L α * ideleIdeal L α⁻¹ := by
  have hm0 : 0 < m := by omega
  -- Step 1: Pick x₁ ∈ I(α) and y₁ ∈ I(α⁻¹) with α⁻¹ x₁ ∈ 1 + mIntAdeles and α y₁ ∈ 1 + mIntAdeles
  let U₁ : Set (FiniteAdeleRing (𝓞 E) E) := { a | a - 1 ∈ mIntAdeles E m }
  have hU₁_open : IsOpen U₁ := (isOpen_mIntAdeles hm0).preimage (continuous_sub_right 1)
  have hU₁_ne : U₁.Nonempty := ⟨1, by simp [U₁, mIntAdeles_zero_mem]⟩
  have hU₁_sub : U₁ ⊆ (localOrders E L : Set (FiniteAdeleRing (𝓞 E) E)) := by
    intro a ha
    rw [SetLike.mem_coe, mem_localOrders_iff hm0 hmL]
    exact ⟨1, L.one_mem, by simpa [U₁] using ha⟩
  obtain ⟨x₁, u₁, hu₁, hx₁eq⟩ := (denseRange_algebraMap_finiteAdeleRing E).exists_mem_open
    (isOpenMap_mulLeft_unit α _ hU₁_open) (hU₁_ne.image _)
  have hx₁_val : (↑α⁻¹ : FiniteAdeleRing (𝓞 E) E) * algebraMap E (FiniteAdeleRing (𝓞 E) E) x₁ = u₁ := by
    rw [← hx₁eq]; simp
  have hx₁_mem : x₁ ∈ ideleIdeal L α := by
    change (↑α⁻¹ : FiniteAdeleRing (𝓞 E) E) * algebraMap E _ x₁ ∈ localOrders E L
    rw [hx₁_val]; exact hU₁_sub hu₁
  obtain ⟨y₁, v₁, hv₁, hy₁eq⟩ := (denseRange_algebraMap_finiteAdeleRing E).exists_mem_open
    (isOpenMap_mulLeft_unit α⁻¹ _ hU₁_open) (hU₁_ne.image _)
  have hy₁_val : (↑α : FiniteAdeleRing (𝓞 E) E) * algebraMap E (FiniteAdeleRing (𝓞 E) E) y₁ = v₁ := by
    rw [← hy₁eq]; simp
  have hy₁_mem : y₁ ∈ ideleIdeal L α⁻¹ := by
    change (↑(α⁻¹)⁻¹ : FiniteAdeleRing (𝓞 E) E) * algebraMap E _ y₁ ∈ localOrders E L
    rw [inv_inv, hy₁_val]; exact hU₁_sub hv₁
  -- z₁ = x₁ * y₁ ∈ ideleIdeal L α * ideleIdeal L α⁻¹
  let z₁ : E := x₁ * y₁
  have hz₁_J : z₁ ∈ ideleIdeal L α * ideleIdeal L α⁻¹ := Submodule.mul_mem_mul hx₁_mem hy₁_mem
  have hz₁_ad : algebraMap E (FiniteAdeleRing (𝓞 E) E) z₁ = u₁ * v₁ := by
    change algebraMap E _ (x₁ * y₁) = u₁ * v₁
    rw [map_mul, ← hx₁_val, ← hy₁_val]
    have hmul : (↑α⁻¹ : FiniteAdeleRing (𝓞 E) E) * algebraMap E _ x₁ *
        ((↑α : FiniteAdeleRing (𝓞 E) E) * algebraMap E _ y₁) =
        ((↑α⁻¹ : FiniteAdeleRing (𝓞 E) E) * ↑α) *
        (algebraMap E _ x₁ * algebraMap E _ y₁) := by ring
    rw [hmul, Units.inv_mul, one_mul]
  have hz₁_sub : algebraMap E (FiniteAdeleRing (𝓞 E) E) (z₁ - 1) ∈ mIntAdeles E m := by
    rw [map_sub, map_one, hz₁_ad]
    have heq : u₁ * v₁ - 1 = (u₁ - 1) * v₁ + (v₁ - 1) := by ring
    rw [heq]
    refine mIntAdeles_add_mem (fun v => ?_) hv₁
    change Valued.v ((u₁ v - 1) * v₁ v) ≤ _
    rw [map_mul]
    have hv₁_int : v₁ ∈ intAdeles E := localOrders_le_intAdeles hL_int (hU₁_sub hv₁)
    exact le_trans (mul_le_of_le_one_right (zero_le') (hv₁_int v)) (hu₁ v)
  -- Since z₁ - 1 ∈ mIntAdeles E m, z₁ - 1 = m * c for some c : 𝓞 E
  have hz₁_c : ∃ c : 𝓞 E, z₁ - 1 = (m : E) * (c : E) := by
    rw [mIntAdeles_eq_image hm0] at hz₁_sub
    obtain ⟨b, hb, hbeq⟩ := hz₁_sub
    have hmE : (m : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : algebraMap E (FiniteAdeleRing (𝓞 E) E) ((m : E)⁻¹ * (z₁ - 1)) = b := by
      have hu : IsUnit (algebraMap E (FiniteAdeleRing (𝓞 E) E) (m : E)) :=
        (isUnit_iff_ne_zero.mpr hmE).map _
      apply hu.mul_left_cancel
      rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ hmE, one_mul]
      exact hbeq.symm
    obtain ⟨c, hc⟩ := (mem_intAdeles_algebraMap_iff E _).mp (h1.symm ▸ hb)
    refine ⟨c, ?_⟩
    have : (m : E) * ((m : E)⁻¹ * (z₁ - 1)) = (m : E) * (c : E) := by rw [← hc]
    rwa [← mul_assoc, mul_inv_cancel₀ hmE, one_mul] at this
  obtain ⟨c, hc⟩ := hz₁_c
  -- z₁ ∈ 𝓞 E
  let z₁_O : 𝓞 E := 1 + (m : 𝓞 E) * c
  have hz₁_O_coe : (z₁_O : E) = z₁ := by
    change (1 : E) + (m : E) * (c : E) = z₁
    linear_combination -hc
  have hz₁_ne0 : z₁_O ≠ 0 := by
    intro h0
    obtain ⟨v₀, hv₀⟩ := exists_prime_val_lt_one_of_two_le E hm
    have hv1 : Valued.v (algebraMap E (v₀.adicCompletion E) (z₁ - 1)) < 1 :=
      lt_of_le_of_lt (hz₁_sub v₀) hv₀
    have hz1_0 : z₁ = 0 := by rw [← hz₁_O_coe, h0]; rfl
    rw [hz1_0, zero_sub, map_neg, map_one, Valuation.map_neg, map_one] at hv1
    exact lt_irrefl 1 hv1
  -- Step 2: Let S₁ = { v | v.intValuation z₁_O < 1 } (finite, disjoint from { v | v ∣ m })
  have hS₁_fin : { v : HeightOneSpectrum (𝓞 E) | v.intValuation z₁_O < 1 }.Finite := by
    have : { v : HeightOneSpectrum (𝓞 E) | v.intValuation z₁_O < 1 } =
        { v : HeightOneSpectrum (𝓞 E) | v.asIdeal ∣ Ideal.span {z₁_O} } := by
      ext v
      exact HeightOneSpectrum.intValuation_lt_one_iff_dvd v z₁_O
    rw [this]
    exact Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr hz₁_ne0)
  have hdisj : ∀ v : HeightOneSpectrum (𝓞 E), v.intValuation z₁_O < 1 →
      Valued.v (algebraMap E (v.adicCompletion E) (m : E)) = 1 := by
    intro v hv
    have hle1 : Valued.v (algebraMap E (v.adicCompletion E) (m : E)) ≤ 1 :=
      algebraMap_mem_intAdeles_of_isIntegral E (isIntegral_natCast m) v
    refine le_antisymm hle1 ?_
    by_contra hlt
    push_neg at hlt
    have hv_sub : Valued.v (algebraMap E (v.adicCompletion E) (z₁ - 1)) < 1 :=
      lt_of_le_of_lt (hz₁_sub v) hlt
    have hv_z1 : Valued.v (algebraMap E (v.adicCompletion E) z₁) < 1 := by
      rw [← hz₁_O_coe, HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
        HeightOneSpectrum.valuation_of_algebraMap]
      exact hv
    have h1 : (1 : v.adicCompletion E) = algebraMap E (v.adicCompletion E) z₁ -
        algebraMap E (v.adicCompletion E) (z₁ - 1) := by rw [map_sub, map_one]; ring
    have hlt1 : Valued.v (1 : v.adicCompletion E) < 1 := by
      rw [h1]
      exact Valuation.map_sub_lt _ hv_z1 hv_sub
    simp at hlt1
  -- Step 3: Define open set V ⊆ mIntAdeles E m where a v - 1 has val < 1 for v ∈ S₁
  let V : Set (FiniteAdeleRing (𝓞 E) E) :=
    mIntAdeles E m ∩ ⋂ v ∈ hS₁_fin.toFinset,
      { a : FiniteAdeleRing (𝓞 E) E | Valued.v (a v - 1) < 1 }
  have hV_open : IsOpen V := by
    refine (isOpen_mIntAdeles hm0).inter ?_
    refine isOpen_biInter_finset fun v _ => ?_
    have hball : IsOpen { y : v.adicCompletion E | Valued.v (y - 1) < 1 } := by
      have heq : { y : v.adicCompletion E | Valued.v (y - 1) < 1 } =
          (fun y : v.adicCompletion E => y - 1) ⁻¹'
            { x : v.adicCompletion E | Valued.v.restrict x < 1 } := by
        ext y
        simp only [Set.mem_setOf_eq, Set.mem_preimage, Valuation.restrict_lt_iff_lt_embedding, map_one]
      rw [heq]
      exact (Valued.isOpen_ball (v.adicCompletion E) 1).preimage (continuous_sub_right 1)
    exact hball.preimage (RestrictedProduct.continuous_eval v)
  have hV_ne : V.Nonempty := by
    classical
    refine ⟨⟨fun v => if v ∈ hS₁_fin.toFinset then 1 else 0, ?_⟩, ?_, ?_⟩
    · refine Filter.Eventually.of_forall fun v => ?_
      dsimp only
      split_ifs
      · exact (v.adicCompletionIntegers E).one_mem
      · exact (v.adicCompletionIntegers E).zero_mem
    · intro v
      change Valued.v (if v ∈ hS₁_fin.toFinset then (1 : v.adicCompletion E) else 0) ≤ _
      split_ifs with hv
      · rw [map_one, hdisj v (hS₁_fin.mem_toFinset.mp hv)]
      · simp
    · refine Set.mem_iInter₂.mpr fun v hv => ?_
      change Valued.v ((if v ∈ hS₁_fin.toFinset then (1 : v.adicCompletion E) else 0) - 1) < 1
      simp [hv]
  -- Pick x₂ ∈ I(α) and y₂ ∈ I(α⁻¹) via V
  obtain ⟨x₂, u₂, hu₂, hx₂eq⟩ := (denseRange_algebraMap_finiteAdeleRing E).exists_mem_open
    (isOpenMap_mulLeft_unit α _ hV_open) (hV_ne.image _)
  have hx₂_val : (↑α⁻¹ : FiniteAdeleRing (𝓞 E) E) * algebraMap E (FiniteAdeleRing (𝓞 E) E) x₂ = u₂ := by
    rw [← hx₂eq]; simp
  have hx₂_mem : x₂ ∈ ideleIdeal L α := by
    change (↑α⁻¹ : FiniteAdeleRing (𝓞 E) E) * algebraMap E _ x₂ ∈ localOrders E L
    rw [hx₂_val]; exact mIntAdeles_subset_localOrders hm0 hmL hu₂.1
  obtain ⟨y₂, v₂, hv₂, hy₂eq⟩ := (denseRange_algebraMap_finiteAdeleRing E).exists_mem_open
    (isOpenMap_mulLeft_unit α⁻¹ _ hV_open) (hV_ne.image _)
  have hy₂_val : (↑α : FiniteAdeleRing (𝓞 E) E) * algebraMap E (FiniteAdeleRing (𝓞 E) E) y₂ = v₂ := by
    rw [← hy₂eq]; simp
  have hy₂_mem : y₂ ∈ ideleIdeal L α⁻¹ := by
    change (↑(α⁻¹)⁻¹ : FiniteAdeleRing (𝓞 E) E) * algebraMap E _ y₂ ∈ localOrders E L
    rw [inv_inv, hy₂_val]; exact mIntAdeles_subset_localOrders hm0 hmL hv₂.1
  let z₂ : E := x₂ * y₂
  have hz₂_J : z₂ ∈ ideleIdeal L α * ideleIdeal L α⁻¹ := Submodule.mul_mem_mul hx₂_mem hy₂_mem
  have hz₂_ad : algebraMap E (FiniteAdeleRing (𝓞 E) E) z₂ = u₂ * v₂ := by
    change algebraMap E _ (x₂ * y₂) = u₂ * v₂
    rw [map_mul, ← hx₂_val, ← hy₂_val]
    have hmul : (↑α⁻¹ : FiniteAdeleRing (𝓞 E) E) * algebraMap E _ x₂ *
        ((↑α : FiniteAdeleRing (𝓞 E) E) * algebraMap E _ y₂) =
        ((↑α⁻¹ : FiniteAdeleRing (𝓞 E) E) * ↑α) *
        (algebraMap E _ x₂ * algebraMap E _ y₂) := by ring
    rw [hmul, Units.inv_mul, one_mul]
  have hz₂_int : z₂ ∈ (algebraMap (𝓞 E) E).range := by
    rw [← mem_intAdeles_algebraMap_iff, hz₂_ad]
    exact (intAdeles E).mul_mem
      (localOrders_le_intAdeles hL_int (mIntAdeles_subset_localOrders hm0 hmL hu₂.1))
      (localOrders_le_intAdeles hL_int (mIntAdeles_subset_localOrders hm0 hmL hv₂.1))
  obtain ⟨z₂_O, hz₂_O_coe⟩ := hz₂_int
  -- Step 4: Ideal.span {z₁_O, z₂_O} = ⊤ in 𝓞 E
  have hcop : Ideal.span ({z₁_O, z₂_O} : Set (𝓞 E)) = ⊤ := by
    by_contra hne
    obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne
    have hP0 : P ≠ ⊥ := by
      intro hbot
      rw [hbot] at hle
      exact hz₁_ne0 (Ideal.mem_bot.mp (hle (Ideal.subset_span (Or.inl rfl))))
    let v : HeightOneSpectrum (𝓞 E) := ⟨P, hPmax.isPrime, hP0⟩
    have hv_z1 : v.intValuation z₁_O < 1 :=
      (HeightOneSpectrum.intValuation_lt_one_iff_mem v z₁_O).mpr
        (hle (Ideal.subset_span (Or.inl rfl)))
    have hv_z2 : v.intValuation z₂_O < 1 :=
      (HeightOneSpectrum.intValuation_lt_one_iff_mem v z₂_O).mpr
        (hle (Ideal.subset_span (Or.inr rfl)))
    have hvS : v ∈ hS₁_fin.toFinset := hS₁_fin.mem_toFinset.mpr hv_z1
    have hu2_v : Valued.v (u₂ v) = 1 := by
      have h1 : Valued.v (u₂ v - 1) < 1 := by
        have := hu₂.2; simp only [Set.mem_iInter, Set.mem_setOf_eq] at this; exact this v hvS
      have : u₂ v = (u₂ v - 1) + 1 := by ring
      rw [this, Valuation.map_add_eq_of_lt_right _ (by simpa using h1), map_one]
    have hv2_v : Valued.v (v₂ v) = 1 := by
      have h1 : Valued.v (v₂ v - 1) < 1 := by
        have := hv₂.2; simp only [Set.mem_iInter, Set.mem_setOf_eq] at this; exact this v hvS
      have : v₂ v = (v₂ v - 1) + 1 := by ring
      rw [this, Valuation.map_add_eq_of_lt_right _ (by simpa using h1), map_one]
    have hz2_val : Valued.v (algebraMap E (v.adicCompletion E) z₂) = 1 := by
      change Valued.v ((algebraMap E (FiniteAdeleRing (𝓞 E) E) z₂) v) = 1
      rw [hz₂_ad]
      change Valued.v (u₂ v * v₂ v) = 1
      rw [map_mul, hu2_v, hv2_v, mul_one]
    rw [← hz₂_O_coe, HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      HeightOneSpectrum.valuation_of_algebraMap] at hz2_val
    exact (ne_of_lt hv_z2) hz2_val
  -- Step 5: a * z₁_O + b * z₂_O = 1 in 𝓞 E, multiply by m * c!
  have h1mem : (1 : 𝓞 E) ∈ Ideal.span ({z₁_O, z₂_O} : Set (𝓞 E)) := by rw [hcop]; trivial
  rw [Ideal.mem_span_pair] at h1mem
  obtain ⟨a, b, hab⟩ := h1mem
  have hmc_J : (m : E) * (c : E) ∈ ideleIdeal L α * ideleIdeal L α⁻¹ := by
    have hcoeff1 : (m : E) * ((c * a : 𝓞 E) : E) ∈ L := hmL (c * a)
    have hcoeff2 : (m : E) * ((c * b : 𝓞 E) : E) ∈ L := hmL (c * b)
    have hcomb : (m : E) * (c : E) =
        (⟨(m : E) * ((c * a : 𝓞 E) : E), hcoeff1⟩ : L) • z₁ +
        (⟨(m : E) * ((c * b : 𝓞 E) : E), hcoeff2⟩ : L) • z₂ := by
      have habE : (a : E) * z₁ + (b : E) * z₂ = 1 := by
        have := congrArg (algebraMap (𝓞 E) E) hab
        simpa [hz₁_O_coe, hz₂_O_coe] using this
      change (m : E) * (c : E) =
        (m : E) * ((c : E) * (a : E)) * z₁ + (m : E) * ((c : E) * (b : E)) * z₂
      linear_combination -(m : E) * (c : E) * habE
    rw [hcomb]
    exact (ideleIdeal L α * ideleIdeal L α⁻¹).add_mem
      ((ideleIdeal L α * ideleIdeal L α⁻¹).smul_mem _ hz₁_J)
      ((ideleIdeal L α * ideleIdeal L α⁻¹).smul_mem _ hz₂_J)
  have h1eq : (1 : E) = z₁ - (m : E) * (c : E) := by linear_combination -hc
  rw [h1eq]
  exact (ideleIdeal L α * ideleIdeal L α⁻¹).sub_mem hz₁_J hmc_J

lemma ideleIdeal_mul_inv {m : ℕ} (hm : 2 ≤ m)
    (hL_int : ∀ x ∈ L, IsIntegral ℤ x) (hmL : ∀ x : 𝓞 E, (m : E) * (x : E) ∈ L)
    (α : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    ideleIdeal L α * ideleIdeal L α⁻¹ = 1 := by
  refine le_antisymm ?_ ?_
  · calc ideleIdeal L α * ideleIdeal L α⁻¹
        ≤ ideleIdeal L (α * α⁻¹) := ideleIdeal_mul_le L α α⁻¹
      _ = ideleIdeal L 1 := by rw [mul_inv_cancel]
      _ = 1 := ideleIdeal_one L (by omega) hmL
  · rw [Submodule.one_le]
    exact one_mem_ideleIdeal_mul_inv L hm hL_int hmL α

lemma ideleIdeal_mul {m : ℕ} (hm : 2 ≤ m)
    (hL_int : ∀ x ∈ L, IsIntegral ℤ x) (hmL : ∀ x : 𝓞 E, (m : E) * (x : E) ∈ L)
    (α β : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    ideleIdeal L (α * β) = ideleIdeal L α * ideleIdeal L β := by
  refine le_antisymm ?_ (ideleIdeal_mul_le L α β)
  calc ideleIdeal L (α * β)
      = ideleIdeal L (α * β) * 1 := (mul_one _).symm
    _ = ideleIdeal L (α * β) * (ideleIdeal L β⁻¹ * ideleIdeal L β) := by
        rw [mul_comm (ideleIdeal L β⁻¹), ideleIdeal_mul_inv L hm hL_int hmL β]
    _ = (ideleIdeal L (α * β) * ideleIdeal L β⁻¹) * ideleIdeal L β := (mul_assoc _ _ _).symm
    _ ≤ ideleIdeal L (α * β * β⁻¹) * ideleIdeal L β :=
        mul_le_mul' (ideleIdeal_mul_le L (α * β) β⁻¹) le_rfl
    _ = ideleIdeal L α * ideleIdeal L β := by rw [mul_inv_cancel_right]

/-- The group homomorphism `𝔸ᶠ[E]ˣ →* (Submodule L E)ˣ`. -/
noncomputable def ideleToSubmodule {m : ℕ} (hm : 2 ≤ m)
    (hL_int : ∀ x ∈ L, IsIntegral ℤ x) (hmL : ∀ x : 𝓞 E, (m : E) * (x : E) ∈ L) :
    (FiniteAdeleRing (𝓞 E) E)ˣ →* (Submodule L E)ˣ where
  toFun α :=
    { val := ideleIdeal L α
      inv := ideleIdeal L α⁻¹
      val_inv := ideleIdeal_mul_inv L hm hL_int hmL α
      inv_val := by rw [mul_comm]; exact ideleIdeal_mul_inv L hm hL_int hmL α }
  map_one' := Units.ext (ideleIdeal_one L (by omega) hmL)
  map_mul' α β := Units.ext (ideleIdeal_mul L hm hL_int hmL α β)

lemma ideleToSubmodule_unitEmbedding {m : ℕ} (hm : 2 ≤ m)
    (hL_int : ∀ x ∈ L, IsIntegral ℤ x) (hmL : ∀ x : 𝓞 E, (m : E) * (x : E) ∈ L)
    (x : Eˣ) :
    ideleToSubmodule L hm hL_int hmL
        (Units.map (algebraMap E (FiniteAdeleRing (𝓞 E) E)).toMonoidHom x) =
      Units.map (Submodule.spanSingleton L).toMonoidHom x := by
  ext y
  change (algebraMap E (FiniteAdeleRing (𝓞 E) E) (x⁻¹ : Eˣ)) *
      algebraMap E (FiniteAdeleRing (𝓞 E) E) y ∈ localOrders E L ↔
      y ∈ Submodule.spanSingleton L (x : E)
  rw [← map_mul, mem_localOrders_algebraMap_iff (by omega) hmL]
  change (x⁻¹ : Eˣ) * y ∈ L ↔ y ∈ Submodule.span L {(x : E)}
  rw [Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨⟨(x⁻¹ : Eˣ) * y, h⟩, ?_⟩
    change ((x⁻¹ : Eˣ) * y) * (x : E) = y
    rw [mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
  · rintro ⟨l, rfl⟩
    change (x⁻¹ : Eˣ) * ((l : E) * (x : E)) ∈ L
    have : ((x⁻¹ : Eˣ) : E) * ((l : E) * (x : E)) = (l : E) := by
      rw [mul_left_comm, Units.inv_mul, mul_one]
    rw [this]
    exact l.2

lemma ker_ideleToSubmodule {m : ℕ} (hm : 2 ≤ m)
    (hL_int : ∀ x ∈ L, IsIntegral ℤ x) (hmL : ∀ x : 𝓞 E, (m : E) * (x : E) ∈ L) :
    (ideleToSubmodule L hm hL_int hmL).ker =
      (Units.map (localOrders E L).subtype.toMonoidHom).range := by
  ext α
  simp only [MonoidHom.mem_ker, MonoidHom.mem_range, Units.ext_iff]
  constructor
  · intro hα
    -- I(α) = 1 means E ∩ α • L̂ = L
    have hI : ideleIdeal L α = 1 := hα
    -- Since α • L̂ is open and E is dense, α ∈ closure (α • L̂ ∩ E) = closure L = L̂
    have hmem_Lhat : ∀ β : (FiniteAdeleRing (𝓞 E) E)ˣ, ideleIdeal L β = 1 →
        (β : FiniteAdeleRing (𝓞 E) E) ∈ localOrders E L := by
      intro β hβ
      have hopen : IsOpen ((fun x => (β : FiniteAdeleRing (𝓞 E) E) * x) ''
          (localOrders E L : Set (FiniteAdeleRing (𝓞 E) E))) :=
        isOpenMap_mulLeft_unit β _ (isOpen_localOrders (by omega) hmL)
      have hsub : (Set.range (algebraMap E (FiniteAdeleRing (𝓞 E) E))) ∩
          ((fun x => (β : FiniteAdeleRing (𝓞 E) E) * x) ''
            (localOrders E L : Set (FiniteAdeleRing (𝓞 E) E))) ⊆
          (localOrders E L : Set (FiniteAdeleRing (𝓞 E) E)) := by
        rintro _ ⟨⟨x, rfl⟩, ⟨y, hy, hxy⟩⟩
        have hx : x ∈ ideleIdeal L β := by
          change (↑β⁻¹ : FiniteAdeleRing (𝓞 E) E) * algebraMap E _ x ∈ localOrders E L
          rw [← hxy]; simpa using hy
        rw [hβ, Submodule.mem_one] at hx
        obtain ⟨l, rfl⟩ := hx
        exact subset_closure ⟨l.1, l.2, rfl⟩
      have hcl : (β : FiniteAdeleRing (𝓞 E) E) ∈
          closure ((Set.range (algebraMap E (FiniteAdeleRing (𝓞 E) E))) ∩
            ((fun x => (β : FiniteAdeleRing (𝓞 E) E) * x) ''
              (localOrders E L : Set (FiniteAdeleRing (𝓞 E) E)))) := by
        rw [mem_closure_iff]
        intro U hU hβU
        have hβ_in : (β : FiniteAdeleRing (𝓞 E) E) ∈
            (fun x => (β : FiniteAdeleRing (𝓞 E) E) * x) ''
              (localOrders E L : Set (FiniteAdeleRing (𝓞 E) E)) :=
          ⟨1, (localOrders E L).one_mem, mul_one _⟩
        obtain ⟨z, hzU, hz2⟩ := (denseRange_algebraMap_finiteAdeleRing E).exists_mem_open
          (hU.inter hopen) ⟨β, hβU, hβ_in⟩
        exact ⟨algebraMap E (FiniteAdeleRing (𝓞 E) E) z, hzU, ⟨z, rfl⟩, hz2⟩
      exact (isClosed_localOrders.closure_subset_iff.mpr hsub) hcl
    have hα_mem : (α : FiniteAdeleRing (𝓞 E) E) ∈ localOrders E L := hmem_Lhat α hI
    have hαinv_mem : (↑α⁻¹ : FiniteAdeleRing (𝓞 E) E) ∈ localOrders E L := by
      apply hmem_Lhat α⁻¹
      have := congrArg (fun u : (Submodule L E)ˣ => (u⁻¹ : (Submodule L E)ˣ).val)
        (Units.ext hI : ideleToSubmodule L hm hL_int hmL α = 1)
      simpa [ideleToSubmodule] using this
    refine ⟨{ val := ⟨α, hα_mem⟩
              inv := ⟨↑α⁻¹, hαinv_mem⟩
              val_inv := Subtype.ext α.mul_inv
              inv_val := Subtype.ext α.inv_mul }, rfl⟩
  · rintro ⟨u, hu⟩
    change ideleIdeal L α = (1 : Submodule L E)
    ext x
    change (↑α⁻¹ : FiniteAdeleRing (𝓞 E) E) * algebraMap E _ x ∈ localOrders E L ↔
      x ∈ (1 : Submodule L E)
    have hu_val : (α : FiniteAdeleRing (𝓞 E) E) = (u.1 : FiniteAdeleRing (𝓞 E) E) := hu.symm
    have hu_inv : (↑α⁻¹ : FiniteAdeleRing (𝓞 E) E) = ((u⁻¹).1 : FiniteAdeleRing (𝓞 E) E) := by
      have : α = Units.map (localOrders E L).subtype.toMonoidHom u := Units.ext hu.symm
      rw [this, ← map_inv]; rfl
    rw [Submodule.mem_one]
    constructor
    · intro h
      have hmul := (localOrders E L).mul_mem u.1.2 h
      rw [← hu_val, ← mul_assoc, Units.mul_inv, one_mul] at hmul
      exact (mem_localOrders_algebraMap_iff (by omega) hmL x).mp hmul |> fun hx => ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨l, rfl⟩
      rw [hu_inv]
      exact (localOrders E L).mul_mem (u⁻¹).1.2 (subset_closure ⟨l.1, l.2, rfl⟩)

/-- Surjectivity of `ideleToSubmodule`. -/
lemma surjective_ideleToSubmodule {m : ℕ} (hm : 2 ≤ m)
    (hL_int : ∀ x ∈ L, IsIntegral ℤ x) (hmL : ∀ x : 𝓞 E, (m : E) * (x : E) ∈ L) :
    Function.Surjective (ideleToSubmodule L hm hL_int hmL) := by
  classical
  have hm0 : 0 < m := by omega
  intro M
  let N : Submodule L E := (M⁻¹ : (Submodule L E)ˣ)
  have hMN : (M : Submodule L E) * N = 1 := M.mul_inv
  have h1MN : (1 : E) ∈ (M : Submodule L E) * N := by rw [hMN]; exact Submodule.one_le.mp le_rfl
  -- Write 1 = ∑ i, x i * y i with x i ∈ M, y i ∈ N
  have hsum : ∃ (k : ℕ) (x y : Fin k → E),
      (∀ i, x i ∈ (M : Submodule L E)) ∧ (∀ i, y i ∈ N) ∧ ∑ i, x i * y i = 1 := by
    refine Submodule.mul_induction_on h1MN ?_ ?_
    · intro a ha b hb
      exact ⟨1, fun _ => a, fun _ => b, fun _ => ha, fun _ => hb, by simp⟩
    · rintro _ _ ⟨k₁, x₁, y₁, hx₁, hy₁, h₁⟩ ⟨k₂, x₂, y₂, hx₂, hy₂, h₂⟩
      refine ⟨k₁ + k₂, Fin.append x₁ x₂, Fin.append y₁ y₂, ?_, ?_, ?_⟩
      · intro i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [hx₁, hx₂]
      · intro i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [hy₁, hy₂]
      · rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right]
        rw [h₁, h₂]
  obtain ⟨k, x, y, hxM, hyN, hxy1⟩ := hsum
  -- Step 1: Construct x_S ∈ M, y_S ∈ N such that x_S * y_S - 1 ∈ m • 𝒪
  let I : Ideal L :=
    { carrier := { l : L | ∃ a : 𝓞 E, (l : E) = (m : E) * (a : E) }
      add_mem' := by
        rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, by simp [ha, hb, mul_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro r l ⟨a, ha⟩
        refine ⟨⟨r.1, hL_int r.1 r.2⟩ * a, ?_⟩
        change (r : E) * (l : E) = (m : E) * ((r : E) * (a : E))
        rw [ha]; ring }
  -- Show L ⧸ I is finite by injecting into 𝓞 E ⧸ Ideal.span {(m : 𝓞 E)}
  let fLO : L →+* 𝓞 E :=
    { toFun := fun l => ⟨l.1, hL_int l.1 l.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let gQuot : L ⧸ I →+* 𝓞 E ⧸ Ideal.span {(m : 𝓞 E)} :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk (Ideal.span {(m : 𝓞 E)})).comp fLO) (by
      rintro l ⟨a, ha⟩
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨a, ?_⟩
      ext
      exact ha)
  have hgQuot_inj : Function.Injective gQuot := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨l, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mk (Ideal.span {(m : 𝓞 E)}) (fLO l) = 0 at hq
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq
    obtain ⟨a, ha⟩ := hq
    exact ⟨a, congrArg (algebraMap (𝓞 E) E) ha⟩
  have hfin_O : Finite (𝓞 E ⧸ Ideal.span {(m : 𝓞 E)}) :=
    Ring.HasFiniteQuotients.finiteQuotient
      (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (by omega)))
  haveI : Finite (L ⧸ I) := Finite.of_injective gQuot hgQuot_inj
  haveI : Fintype (L ⧸ I) := Fintype.ofFinite (L ⧸ I)
  haveI : Fintype (Ideal (L ⧸ I)) := Fintype.ofFinite (Ideal (L ⧸ I))
  -- All maximal ideals of R = L ⧸ I
  let S_max : Finset (Ideal (L ⧸ I)) := Finset.univ.filter Ideal.IsMaximal
  -- Product of x i and y j lies in L
  have hxyL : ∀ i j, x i * y j ∈ L := fun i j => by
    have : x i * y j ∈ (1 : Submodule L E) := hMN ▸ Submodule.mul_mem_mul (hxM i) (hyN j)
    rw [Submodule.mem_one] at this
    obtain ⟨l, hl⟩ := this
    exact hl ▸ l.2
  -- For each maximal ideal 𝔪 ∈ S_max, pick i_𝔪 with mk I (x i_𝔪 * y i_𝔪) ∉ 𝔪
  have hex_i : ∀ 𝔪 : S_max, ∃ i : Fin k,
      Ideal.Quotient.mk I ⟨x i * y i, hxyL i i⟩ ∉ 𝔪.1 := by
    intro 𝔪
    have hmax : 𝔪.1.IsMaximal := (Finset.mem_filter.mp 𝔪.2).2
    by_contra hall
    push_neg at hall
    have hsum_mem : ∑ i : Fin k, Ideal.Quotient.mk I ⟨x i * y i, hxyL i i⟩ ∈ 𝔪.1 :=
      𝔪.1.sum_mem fun i _ => hall i
    have hsum_eq : ∑ i : Fin k, Ideal.Quotient.mk I ⟨x i * y i, hxyL i i⟩ = 1 := by
      rw [← map_sum]
      have : (∑ i : Fin k, (⟨x i * y i, hxyL i i⟩ : L)) = 1 := Subtype.ext (by
        push_cast; exact hxy1)
      rw [this, map_one]
    rw [hsum_eq] at hsum_mem
    exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem _ hsum_mem isUnit_one)
  choose idx hidx using hex_i
  -- CRT in L ⧸ I for S_max
  have hpair : Pairwise (fun (𝔪₁ 𝔪₂ : S_max) => IsCoprime 𝔪₁.1 𝔪₂.1) := by
    intro 𝔪₁ 𝔪₂ hne
    rw [Ideal.isCoprime_iff_sup_eq]
    have h1 : 𝔪₁.1.IsMaximal := (Finset.mem_filter.mp 𝔪₁.2).2
    have h2 : 𝔪₂.1.IsMaximal := (Finset.mem_filter.mp 𝔪₂.2).2
    exact h1.coprime_of_ne h2 (fun h => hne (Subtype.ext h))
  have hex_c : ∀ 𝔪 : S_max, ∃ c : L,
      Ideal.Quotient.mk I c - 1 ∈ 𝔪.1 ∧ ∀ 𝔪' : S_max, 𝔪' ≠ 𝔪 → Ideal.Quotient.mk I c ∈ 𝔪'.1 := by
    intro 𝔪
    let target : Π 𝔪' : S_max, (L ⧸ I) ⧸ 𝔪'.1 :=
      fun 𝔪' => if 𝔪' = 𝔪 then 1 else 0
    obtain ⟨q, hq⟩ := Ideal.pi_quotient_surjective hpair target
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨c, ?_, fun 𝔪' hne => ?_⟩
    · have h1 := hq 𝔪
      simp only [target, ↓reduceIte] at h1
      exact Ideal.Quotient.eq.mp (by simpa using h1)
    · have h1 := hq 𝔪'
      simp only [target, hne, ↓reduceIte] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  choose c hc_one hc_zero using hex_c
  let x_S : E := ∑ 𝔪 : S_max, (c 𝔪 : E) * x (idx 𝔪)
  let y_S0 : E := ∑ 𝔪 : S_max, (c 𝔪 : E) * y (idx 𝔪)
  have hxS_M : x_S ∈ (M : Submodule L E) :=
    (M : Submodule L E).sum_mem fun 𝔪 _ => (M : Submodule L E).smul_mem (c 𝔪) (hxM (idx 𝔪))
  have hyS0_N : y_S0 ∈ N :=
    N.sum_mem fun 𝔪 _ => N.smul_mem (c 𝔪) (hyN (idx 𝔪))
  have hu0_L : x_S * y_S0 ∈ L := by
    have : x_S * y_S0 ∈ (1 : Submodule L E) := hMN ▸ Submodule.mul_mem_mul hxS_M hyS0_N
    rw [Submodule.mem_one] at this
    obtain ⟨l, hl⟩ := this
    exact hl ▸ l.2
  let u0 : L := ⟨x_S * y_S0, hu0_L⟩
  -- Show Ideal.Quotient.mk I u0 is a unit in L ⧸ I
  have hu0_unit : IsUnit (Ideal.Quotient.mk I u0) := by
    by_contra hnu
    obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal (Ideal.span {Ideal.Quotient.mk I u0})
      (Ideal.span_singleton_eq_top.not.mpr hnu)
    have hmem : Ideal.Quotient.mk I u0 ∈ 𝔪 := hle (Ideal.subset_span rfl)
    let 𝔪' : S_max := ⟨𝔪, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax⟩⟩
    have hu0_eq : u0 = ∑ 𝔪₁ : S_max, ∑ 𝔪₂ : S_max,
        c 𝔪₁ * c 𝔪₂ * ⟨x (idx 𝔪₁) * y (idx 𝔪₂), hxyL _ _⟩ := by
      ext
      simp only [u0, x_S, y_S0, AddSubmonoidClass.coe_finset_sum, Subring.coe_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun 𝔪₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun 𝔪₂ _ => ?_
      ring
    rw [hu0_eq, map_sum] at hmem
    have hother : ∀ 𝔪₁ : S_max, 𝔪₁ ≠ 𝔪' →
        Ideal.Quotient.mk I (∑ 𝔪₂ : S_max, c 𝔪₁ * c 𝔪₂ * ⟨x (idx 𝔪₁) * y (idx 𝔪₂), hxyL _ _⟩) ∈ 𝔪 := by
      intro 𝔪₁ hne
      rw [map_sum]
      refine 𝔪.sum_mem fun 𝔪₂ _ => ?_
      rw [map_mul, map_mul]
      exact 𝔪.mul_mem_right _ (𝔪.mul_mem_right _ (hc_zero 𝔪₁ 𝔪' hne.symm))
    have hdiag_sum : Ideal.Quotient.mk I (∑ 𝔪₂ : S_max,
        c 𝔪' * c 𝔪₂ * ⟨x (idx 𝔪') * y (idx 𝔪₂), hxyL _ _⟩) ∈ 𝔪 := by
      have h1 := 𝔪.sub_mem hmem (𝔪.sum_mem (t := Finset.univ)
        (f := fun 𝔪₁ : S_max => if 𝔪₁ = 𝔪' then 0 else Ideal.Quotient.mk I
          (∑ 𝔪₂ : S_max, c 𝔪₁ * c 𝔪₂ * ⟨x (idx 𝔪₁) * y (idx 𝔪₂), hxyL _ _⟩))
        fun 𝔪₁ _ => by split_ifs with h; exact 𝔪.zero_mem; exact hother 𝔪₁ h)
      have heq : (∑ 𝔪₁ : S_max, Ideal.Quotient.mk I
          (∑ 𝔪₂ : S_max, c 𝔪₁ * c 𝔪₂ * ⟨x (idx 𝔪₁) * y (idx 𝔪₂), hxyL _ _⟩)) -
          (∑ 𝔪₁ : S_max, if 𝔪₁ = 𝔪' then 0 else Ideal.Quotient.mk I
            (∑ 𝔪₂ : S_max, c 𝔪₁ * c 𝔪₂ * ⟨x (idx 𝔪₁) * y (idx 𝔪₂), hxyL _ _⟩)) =
          Ideal.Quotient.mk I (∑ 𝔪₂ : S_max, c 𝔪' * c 𝔪₂ * ⟨x (idx 𝔪') * y (idx 𝔪₂), hxyL _ _⟩) := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single 𝔪']
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rwa [heq] at h1
    rw [map_sum] at hdiag_sum
    have hdiag : Ideal.Quotient.mk I (c 𝔪' * c 𝔪' * ⟨x (idx 𝔪') * y (idx 𝔪'), hxyL _ _⟩) ∈ 𝔪 := by
      have hother2 : ∀ 𝔪₂ : S_max, 𝔪₂ ≠ 𝔪' →
          Ideal.Quotient.mk I (c 𝔪' * c 𝔪₂ * ⟨x (idx 𝔪') * y (idx 𝔪₂), hxyL _ _⟩) ∈ 𝔪 := by
        intro 𝔪₂ hne
        rw [map_mul, map_mul]
        exact 𝔪.mul_mem_right _ (𝔪.mul_mem_left _ (hc_zero 𝔪₂ 𝔪' hne.symm))
      have h1 := 𝔪.sub_mem hdiag_sum (𝔪.sum_mem (t := Finset.univ)
        (f := fun 𝔪₂ : S_max => if 𝔪₂ = 𝔪' then 0 else Ideal.Quotient.mk I
          (c 𝔪' * c 𝔪₂ * ⟨x (idx 𝔪') * y (idx 𝔪₂), hxyL _ _⟩))
        fun 𝔪₂ _ => by split_ifs with h; exact 𝔪.zero_mem; exact hother2 𝔪₂ h)
      have heq : (∑ 𝔪₂ : S_max, Ideal.Quotient.mk I
          (c 𝔪' * c 𝔪₂ * ⟨x (idx 𝔪') * y (idx 𝔪₂), hxyL _ _⟩)) -
          (∑ 𝔪₂ : S_max, if 𝔪₂ = 𝔪' then 0 else Ideal.Quotient.mk I
            (c 𝔪' * c 𝔪₂ * ⟨x (idx 𝔪') * y (idx 𝔪₂), hxyL _ _⟩)) =
          Ideal.Quotient.mk I (c 𝔪' * c 𝔪' * ⟨x (idx 𝔪') * y (idx 𝔪'), hxyL _ _⟩) := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single 𝔪']
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rwa [heq] at h1
    rw [map_mul, map_mul] at hdiag
    have hc_not : Ideal.Quotient.mk I (c 𝔪') ∉ 𝔪 := by
      intro hc_in
      have h1_in : (1 : L ⧸ I) ∈ 𝔪 := by
        have := 𝔪.sub_mem hc_in (hc_one 𝔪')
        simpa using this
      exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_in isUnit_one)
    rcases hmax.isPrime.mem_or_mem hdiag with hcc | hxy_in
    · rcases hmax.isPrime.mem_or_mem hcc with hc_in | hc_in <;> exact hc_not hc_in
    · exact hidx 𝔪' hxy_in
  obtain ⟨w_q, hw_q⟩ := hu0_unit.exists_left_inv
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w_q
  let y_S : E := (w : E) * y_S0
  have hyS_N : y_S ∈ N := N.smul_mem w hyS0_N
  let u_S : E := x_S * y_S
  have huS_sub : ∃ a_S : 𝓞 E, u_S - 1 = (m : E) * (a_S : E) := by
    have hmemI : w * u0 - 1 ∈ I := Ideal.Quotient.eq.mp (by simpa [map_mul] using hw_q)
    obtain ⟨a_S, ha_S⟩ := hmemI
    refine ⟨a_S, ?_⟩
    have : ((w * u0 - 1 : L) : E) = u_S - 1 := by
      change (w : E) * (x_S * y_S0) - 1 = x_S * ((w : E) * y_S0) - 1; ring
    rw [← this]
    exact ha_S
  -- Step 2: For each v : HeightOneSpectrum (𝓞 E), pick α v
  -- At v ∉ S_m (where Valued.v m = 1), pick i_v with Valued.v (x i_v * y i_v) = 1
  have hex_iv : ∀ v : HeightOneSpectrum (𝓞 E),
      ∃ i : Fin k, Valued.v (algebraMap E (v.adicCompletion E) (x i * y i)) = 1 := by
    intro v
    have hle1 : ∀ i, Valued.v (algebraMap E (v.adicCompletion E) (x i * y i)) ≤ 1 := fun i =>
      algebraMap_mem_intAdeles_of_isIntegral E (hL_int _ (hxyL i i)) v
    by_contra hall
    push_neg at hall
    have hlt1 : ∀ i, Valued.v (algebraMap E (v.adicCompletion E) (x i * y i)) < 1 := fun i =>
      lt_of_le_of_ne (hle1 i) (hall i)
    have hsum_lt : Valued.v (∑ i : Fin k, algebraMap E (v.adicCompletion E) (x i * y i)) < 1 :=
      Valuation.map_sum_lt _ (by simp) fun i _ => hlt1 i
    rw [← map_sum, hxy1, map_one, map_one] at hsum_lt
    exact lt_irrefl 1 hsum_lt
  choose iv hiv using hex_iv
  -- Define α : FiniteAdeleRing (𝓞 E) E
  let S_m : Set (HeightOneSpectrum (𝓞 E)) :=
    { v | Valued.v (algebraMap E (v.adicCompletion E) (m : E)) < 1 }
  have hSm_fin : S_m.Finite := by
    have : S_m = { v : HeightOneSpectrum (𝓞 E) | v.asIdeal ∣ Ideal.span {(m : 𝓞 E)} } := by
      ext v
      change Valued.v (algebraMap E (v.adicCompletion E) (algebraMap (𝓞 E) E (m : 𝓞 E))) < 1 ↔ _
      rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
        HeightOneSpectrum.valuation_of_algebraMap]
      exact HeightOneSpectrum.intValuation_lt_one_iff_dvd v (m : 𝓞 E)
    rw [this]
    exact Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (by omega)))
  have hα_ev : ∀ᶠ v : HeightOneSpectrum (𝓞 E) in Filter.cofinite,
      Valued.v (if v ∈ S_m then algebraMap E (v.adicCompletion E) x_S
        else algebraMap E (v.adicCompletion E) (x (iv v))) = 1 := by
    have hx_ev : ∀ i : Fin k, ∀ᶠ v : HeightOneSpectrum (𝓞 E) in Filter.cofinite,
        Valued.v (algebraMap E (v.adicCompletion E) (x i)) ≤ 1 := fun i => by
      filter_upwards [(algebraMap E (FiniteAdeleRing (𝓞 E) E) (x i)).2] with v hv
      exact hv
    have hy_ev : ∀ i : Fin k, ∀ᶠ v : HeightOneSpectrum (𝓞 E) in Filter.cofinite,
        Valued.v (algebraMap E (v.adicCompletion E) (y i)) ≤ 1 := fun i => by
      filter_upwards [(algebraMap E (FiniteAdeleRing (𝓞 E) E) (y i)).2] with v hv
      exact hv
    have hall_x : ∀ᶠ v : HeightOneSpectrum (𝓞 E) in Filter.cofinite,
        ∀ i : Fin k, Valued.v (algebraMap E (v.adicCompletion E) (x i)) ≤ 1 :=
      Filter.eventually_all.mpr hx_ev
    have hall_y : ∀ᶠ v : HeightOneSpectrum (𝓞 E) in Filter.cofinite,
        ∀ i : Fin k, Valued.v (algebraMap E (v.adicCompletion E) (y i)) ≤ 1 :=
      Filter.eventually_all.mpr hy_ev
    have hnotSm : ∀ᶠ v : HeightOneSpectrum (𝓞 E) in Filter.cofinite, v ∉ S_m :=
      Filter.mem_cofinite.mpr (by convert hSm_fin using 1; ext v; simp)
    filter_upwards [hall_x, hall_y, hnotSm] with v hvx hvy hvSm
    simp only [hvSm, ↓reduceIte]
    have hmul : Valued.v (algebraMap E (v.adicCompletion E) (x (iv v))) *
        Valued.v (algebraMap E (v.adicCompletion E) (y (iv v))) = 1 := by
      rw [← map_mul, ← map_mul]; exact hiv v
    refine le_antisymm (hvx (iv v)) ?_
    by_contra hlt
    push_neg at hlt
    exact (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_right (zero_le') (hvy (iv v))) hlt)) hmul
  let α_raw : FiniteAdeleRing (𝓞 E) E :=
    ⟨fun v => if v ∈ S_m then algebraMap E (v.adicCompletion E) x_S
      else algebraMap E (v.adicCompletion E) (x (iv v)), by
      filter_upwards [hα_ev] with v hv
      rw [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers, hv]⟩
  have hα_ne0 : ∀ v : HeightOneSpectrum (𝓞 E), α_raw v ≠ 0 := by
    intro v
    change (if v ∈ S_m then algebraMap E (v.adicCompletion E) x_S
      else algebraMap E (v.adicCompletion E) (x (iv v))) ≠ 0
    split_ifs with hv
    · intro h0
      obtain ⟨a_S, ha_S⟩ := huS_sub
      have hu_val : Valued.v (algebraMap E (v.adicCompletion E) u_S) = 1 := by
        have hsub_lt : Valued.v (algebraMap E (v.adicCompletion E) (u_S - 1)) < 1 := by
          rw [ha_S, map_mul, map_mul]
          have ha_le : Valued.v (algebraMap E (v.adicCompletion E) (a_S : E)) ≤ 1 :=
            algebraMap_mem_intAdeles_of_isIntegral E a_S.2 v
          exact lt_of_le_of_lt (mul_le_of_le_one_right (zero_le') ha_le) hv
        have heq : algebraMap E (v.adicCompletion E) u_S =
            algebraMap E (v.adicCompletion E) (u_S - 1) + 1 := by rw [map_sub, map_one]; ring
        rw [heq, Valuation.map_add_eq_of_lt_right _ (by simpa using hsub_lt), map_one]
      have hu_zero : algebraMap E (v.adicCompletion E) u_S = 0 := by
        change algebraMap E (v.adicCompletion E) (x_S * y_S) = 0
        rw [map_mul, h0, zero_mul]
      rw [hu_zero, map_zero] at hu_val
      exact zero_ne_one hu_val
    · intro h0
      have := hiv v
      rw [map_mul, h0, zero_mul, map_zero] at this
      exact zero_ne_one this
  have hα_unit : IsUnit α_raw := (FiniteAdeleRing.isUnit_iff).mpr ⟨hα_ne0, hα_ev⟩
  let α : (FiniteAdeleRing (𝓞 E) E)ˣ := hα_unit.unit
  have hα_coe : (α : FiniteAdeleRing (𝓞 E) E) = α_raw := hα_unit.unit_spec
  -- Step 3: Show M ≤ ideleIdeal L α and N ≤ ideleIdeal L α⁻¹
  have hM_le : (M : Submodule L E) ≤ ideleIdeal L α := by
    intro z hz
    change (↑α⁻¹ : FiniteAdeleRing (𝓞 E) E) * algebraMap E (FiniteAdeleRing (𝓞 E) E) z ∈
      localOrders E L
    rw [mem_localOrders_iff hm0 hmL]
    have hl_mem : y_S * z ∈ L := by
      have : y_S * z ∈ (1 : Submodule L E) := by
        rw [← hMN, mul_comm]; exact Submodule.mul_mem_mul hyS_N hz
      rw [Submodule.mem_one] at this
      obtain ⟨l, hl⟩ := this
      exact hl ▸ l.2
    refine ⟨y_S * z, hl_mem, fun v => ?_⟩
    have hα_inv_v : (↑α⁻¹ : FiniteAdeleRing (𝓞 E) E) v = (α_raw v)⁻¹ := by
      have h1 : (↑α⁻¹ : FiniteAdeleRing (𝓞 E) E) v * α_raw v = 1 := by
        rw [← hα_coe]
        exact congrArg (fun f : FiniteAdeleRing (𝓞 E) E => f v) α.inv_mul
      exact eq_inv_of_mul_eq_one_left h1
    change Valued.v ((↑α⁻¹ : FiniteAdeleRing (𝓞 E) E) v * algebraMap E (v.adicCompletion E) z -
      algebraMap E (v.adicCompletion E) (y_S * z)) ≤
      Valued.v (algebraMap E (v.adicCompletion E) (m : E))
    rw [hα_inv_v]
    by_cases hv : v ∈ S_m
    · have hαv : α_raw v = algebraMap E (v.adicCompletion E) x_S := if_pos hv
      rw [hαv]
      obtain ⟨a_S, ha_S⟩ := huS_sub
      have hu_val : Valued.v (algebraMap E (v.adicCompletion E) u_S) = 1 := by
        have hsub_lt : Valued.v (algebraMap E (v.adicCompletion E) (u_S - 1)) < 1 := by
          rw [ha_S, map_mul, map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_right (zero_le')
            (algebraMap_mem_intAdeles_of_isIntegral E a_S.2 v)) hv
        have heq : algebraMap E (v.adicCompletion E) u_S =
            algebraMap E (v.adicCompletion E) (u_S - 1) + 1 := by rw [map_sub, map_one]; ring
        rw [heq, Valuation.map_add_eq_of_lt_right _ (by simpa using hsub_lt), map_one]
      have hxS_ne0 : algebraMap E (v.adicCompletion E) x_S ≠ 0 := by rw [← hαv]; exact hα_ne0 v
      have huS_ne0 : algebraMap E (v.adicCompletion E) u_S ≠ 0 := by
        intro h0; rw [h0, map_zero] at hu_val; exact zero_ne_one hu_val
      have hdiff : (algebraMap E (v.adicCompletion E) x_S)⁻¹ * algebraMap E (v.adicCompletion E) z -
          algebraMap E (v.adicCompletion E) (y_S * z) =
          -(algebraMap E (v.adicCompletion E) u_S)⁻¹ *
            algebraMap E (v.adicCompletion E) (u_S - 1) *
            algebraMap E (v.adicCompletion E) (y_S * z) := by
        have hux : algebraMap E (v.adicCompletion E) u_S =
            algebraMap E (v.adicCompletion E) x_S * algebraMap E (v.adicCompletion E) y_S :=
          map_mul _ x_S y_S
        rw [map_sub, map_one, map_mul]
        field_simp [hxS_ne0, huS_ne0]
        rw [hux]; ring
      rw [hdiff, map_mul, map_mul, Valuation.map_neg, map_inv₀, hu_val, inv_one, one_mul,
        ha_S, map_mul, map_mul]
      have ha_le : Valued.v (algebraMap E (v.adicCompletion E) (a_S : E)) ≤ 1 :=
        algebraMap_mem_intAdeles_of_isIntegral E a_S.2 v
      have hl_le : Valued.v (algebraMap E (v.adicCompletion E) (y_S * z)) ≤ 1 :=
        algebraMap_mem_intAdeles_of_isIntegral E (hL_int _ hl_mem) v
      calc Valued.v (algebraMap E (v.adicCompletion E) (m : E)) *
            Valued.v (algebraMap E (v.adicCompletion E) (a_S : E)) *
            Valued.v (algebraMap E (v.adicCompletion E) (y_S * z))
          ≤ Valued.v (algebraMap E (v.adicCompletion E) (m : E)) * 1 * 1 := by
            gcongr
        _ = Valued.v (algebraMap E (v.adicCompletion E) (m : E)) := by rw [mul_one, mul_one]
    · have hm_val : Valued.v (algebraMap E (v.adicCompletion E) (m : E)) = 1 := by
        refine le_antisymm ?_ (not_lt.mp hv)
        exact algebraMap_mem_intAdeles_of_isIntegral E (isIntegral_natCast m) v
      rw [hm_val]
      have hαv : α_raw v = algebraMap E (v.adicCompletion E) (x (iv v)) := if_neg hv
      rw [hαv]
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
      · rw [map_mul, map_inv₀]
        have hmul : Valued.v (algebraMap E (v.adicCompletion E) (x (iv v))) *
            Valued.v (algebraMap E (v.adicCompletion E) (y (iv v))) = 1 := by
          rw [← map_mul, ← map_mul]; exact hiv v
        have hinv : (Valued.v (algebraMap E (v.adicCompletion E) (x (iv v))))⁻¹ =
            Valued.v (algebraMap E (v.adicCompletion E) (y (iv v))) :=
          inv_eq_of_mul_eq_one_right hmul
        rw [hinv, ← map_mul, ← map_mul]
        have hyz_L : y (iv v) * z ∈ L := by
          have : y (iv v) * z ∈ (1 : Submodule L E) := by
            rw [← hMN, mul_comm]; exact Submodule.mul_mem_mul (hyN (iv v)) hz
          rw [Submodule.mem_one] at this
          obtain ⟨l, hl⟩ := this
          exact hl ▸ l.2
        exact algebraMap_mem_intAdeles_of_isIntegral E (hL_int _ hyz_L) v
      · exact algebraMap_mem_intAdeles_of_isIntegral E (hL_int _ hl_mem) v
  have hN_le : N ≤ ideleIdeal L α⁻¹ := by
    intro w hw
    change (↑(α⁻¹)⁻¹ : FiniteAdeleRing (𝓞 E) E) * algebraMap E (FiniteAdeleRing (𝓞 E) E) w ∈
      localOrders E L
    rw [inv_inv, hα_coe, mem_localOrders_iff hm0 hmL]
    have hl_mem : x_S * w ∈ L := by
      have : x_S * w ∈ (1 : Submodule L E) := hMN ▸ Submodule.mul_mem_mul hxS_M hw
      rw [Submodule.mem_one] at this
      obtain ⟨l, hl⟩ := this
      exact hl ▸ l.2
    refine ⟨x_S * w, hl_mem, fun v => ?_⟩
    change Valued.v (α_raw v * algebraMap E (v.adicCompletion E) w -
      algebraMap E (v.adicCompletion E) (x_S * w)) ≤
      Valued.v (algebraMap E (v.adicCompletion E) (m : E))
    by_cases hv : v ∈ S_m
    · have hαv : α_raw v = algebraMap E (v.adicCompletion E) x_S := if_pos hv
      rw [hαv, ← map_mul, sub_self, map_zero]
      exact zero_le'
    · have hm_val : Valued.v (algebraMap E (v.adicCompletion E) (m : E)) = 1 := by
        refine le_antisymm ?_ (not_lt.mp hv)
        exact algebraMap_mem_intAdeles_of_isIntegral E (isIntegral_natCast m) v
      rw [hm_val]
      have hαv : α_raw v = algebraMap E (v.adicCompletion E) (x (iv v)) := if_neg hv
      rw [hαv, ← map_mul]
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
      · have hxw_L : x (iv v) * w ∈ L := by
          have : x (iv v) * w ∈ (1 : Submodule L E) := hMN ▸ Submodule.mul_mem_mul (hxM (iv v)) hw
          rw [Submodule.mem_one] at this
          obtain ⟨l, hl⟩ := this
          exact hl ▸ l.2
        exact algebraMap_mem_intAdeles_of_isIntegral E (hL_int _ hxw_L) v
      · exact algebraMap_mem_intAdeles_of_isIntegral E (hL_int _ hl_mem) v
  -- Step 4: Conclude ideleIdeal L α = M
  refine ⟨α, Units.ext (le_antisymm ?_ hM_le)⟩
  calc ideleIdeal L α
      = ideleIdeal L α * 1 := (mul_one _).symm
    _ = ideleIdeal L α * (N * (M : Submodule L E)) := by rw [mul_comm N, hMN]
    _ = (ideleIdeal L α * N) * (M : Submodule L E) := (mul_assoc _ _ _).symm
    _ ≤ (ideleIdeal L α * ideleIdeal L α⁻¹) * (M : Submodule L E) :=
        mul_le_mul' (mul_le_mul' le_rfl hN_le) le_rfl
    _ = 1 * (M : Submodule L E) := by rw [ideleIdeal_mul_inv L hm hL_int hmL α]
    _ = (M : Submodule L E) := one_mul _

end IdeleToSubmodule

section MainEquiv

variable {E : Type} [Field E] [NumberField E]

/-- Assemble the group isomorphism `𝕀_E / (E^× ∏ L_𝔭^×) ≃* Pic L`. -/
noncomputable def adeleQuotEquivPic (L : Subring E) {m : ℕ} (hm : 2 ≤ m)
    (hL_int : ∀ x ∈ L, IsIntegral ℤ x) (hmL : ∀ x : 𝓞 E, (m : E) * (x : E) ∈ L) :
    (AdeleRing (𝓞 E) E)ˣ ⧸ ringClassSubgroup E L ≃* CommRing.Pic L := by
  let sndU : (AdeleRing (𝓞 E) E)ˣ →* (FiniteAdeleRing (𝓞 E) E)ˣ :=
    Units.map (RingHom.snd (InfiniteAdeleRing E) (FiniteAdeleRing (𝓞 E) E)).toMonoidHom
  let φ : (FiniteAdeleRing (𝓞 E) E)ˣ →* (Submodule L E)ˣ :=
    ideleToSubmodule L hm hL_int hmL
  let P : Subgroup (Submodule L E)ˣ := (Units.map (Submodule.spanSingleton L).toMonoidHom).range
  let ψ : (AdeleRing (𝓞 E) E)ˣ →* (Submodule L E)ˣ ⧸ P :=
    (QuotientGroup.mk' P).comp (φ.comp sndU)
  have hψ_surj : Function.Surjective ψ :=
    (QuotientGroup.mk'_surjective P).comp <|
      (surjective_ideleToSubmodule L hm hL_int hmL).comp <| by
        intro u
        refine ⟨(MulEquiv.prodUnits (M := InfiniteAdeleRing E) (N := FiniteAdeleRing (𝓞 E) E)).symm (1, u), ?_⟩
        ext; rfl
  have hψ_ker : ψ.ker = ringClassSubgroup E L := by
    ext α
    simp only [ψ, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, P, MonoidHom.mem_range]
    rw [ringClassSubgroup, Subgroup.mem_sup]
    constructor
    · rintro ⟨x, hx⟩
      let x_adele : (AdeleRing (𝓞 E) E)ˣ :=
        Units.map (algebraMap E (AdeleRing (𝓞 E) E)).toMonoidHom x
      have hx_snd : sndU x_adele =
          Units.map (algebraMap E (FiniteAdeleRing (𝓞 E) E)).toMonoidHom x := by
        ext v; rfl
      refine ⟨x_adele, ⟨x, rfl⟩, x_adele⁻¹ * α, ?_, by simp⟩
      change sndU (x_adele⁻¹ * α) ∈ (Units.map (localOrders E L).subtype.toMonoidHom).range
      rw [← ker_ideleToSubmodule L hm hL_int hmL, MonoidHom.mem_ker, map_mul, map_mul, map_inv,
        map_inv, hx_snd, ideleToSubmodule_unitEmbedding L hm hL_int hmL x, hx]
      exact inv_mul_cancel _
    · rintro ⟨_, ⟨x, rfl⟩, b, hb, rfl⟩
      have hx_snd : sndU (Units.map (algebraMap E (AdeleRing (𝓞 E) E)).toMonoidHom x) =
          Units.map (algebraMap E (FiniteAdeleRing (𝓞 E) E)).toMonoidHom x := by
        ext v; rfl
      have hb_ker : φ (sndU b) = 1 := by
        rw [← MonoidHom.mem_ker, ker_ideleToSubmodule L hm hL_int hmL]
        exact hb
      rw [map_mul, map_mul, hx_snd, hb_ker, mul_one,
        ideleToSubmodule_unitEmbedding L hm hL_int hmL x]
      exact ⟨x, rfl⟩
  let e1 : (AdeleRing (𝓞 E) E)ˣ ⧸ ringClassSubgroup E L ≃* (Submodule L E)ˣ ⧸ P :=
    (QuotientGroup.congr _ _ (.refl _) ((Subgroup.map_id _).trans hψ_ker.symm)).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
  let e2 : (Submodule L E)ˣ ⧸ P ≃* CommRing.Pic L :=
    (Submodule.unitsQuotEquivRelPic L E).trans
      ((MulEquiv.subgroupCongr (CommRing.relPic_eq_top L E)).trans Subgroup.topEquiv)
  exact e1.trans e2

end MainEquiv

end OMA.P_mo_155938

theorem OMA.solution : type_of% @OMA.S_mo_155938.main := by
  intro d _ F E _ _ _ _ _ s j _ _ hj hadj
  obtain ⟨m, hm, hmL⟩ := OMA.P_mo_155938.exists_conductor (F := F) (E := E) j hadj
  exact ⟨OMA.P_mo_155938.adeleQuotEquivPic (order F E j) hm
    (OMA.P_mo_155938.order_isIntegral j hj) hmL⟩
