import OMAStatements.S_mo_390160

open OMA.S_mo_390160
open Filter
open scoped BigOperators Topology

namespace OMA.P_mo_390160

section BasicVal

variable (p : ℕ) [hp : Fact (Nat.Prime p)] (k : Type*) [Field k]
  [CharP k p] [PerfectRing k p]

lemma p_pos : (0 : ℝ) < (p : ℝ) := by
  exact_mod_cast hp.out.pos

lemma one_lt_p : (1 : ℝ) < (p : ℝ) := by
  exact_mod_cast hp.out.one_lt

lemma p_ne_zero_real : (p : ℝ) ≠ 0 := (p_pos p).ne'

lemma maximalIdeal_asIdeal_eq_span_p :
    (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).asIdeal =
      Ideal.span ({(p : WittVector p k)} : Set (WittVector p k)) := by
  change IsLocalRing.maximalIdeal (WittVector p k) = _
  have hpi : Irreducible (p : WittVector p k) := WittVector.irreducible p
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hpi

lemma coeffValuation_p :
    coeffValuation p k (p : Coeff p k) = WithZero.exp (-1 : ℤ) := by
  have hp_map : (p : Coeff p k) = algebraMap (WittVector p k) (Coeff p k) (p : WittVector p k) := by
    simp
  rw [hp_map, coeffValuation, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have hmem : (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).asIdeal =
      Ideal.span ({(p : WittVector p k)} : Set (WittVector p k)) :=
    maximalIdeal_asIdeal_eq_span_p p k
  rw [IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ (WittVector.p_nonzero p k) hmem]

lemma coeffValuation_of_witt_eq_pow_p_mul (w : WittVector p k) (m : ℕ)
    (u : (WittVector p k)ˣ) (hw : w = (p : WittVector p k) ^ m * u) :
    coeffValuation p k (algebraMap (WittVector p k) (Coeff p k) w) =
      WithZero.exp (-(m : ℤ)) := by
  rw [hw, map_mul, map_pow, map_natCast, map_mul, map_pow, coeffValuation_p]
  have hu : coeffValuation p k (algebraMap (WittVector p k) (Coeff p k) (u : WittVector p k)) = 1 := by
    rw [coeffValuation]
    exact Valuation.Integers.one_of_isUnit' u.isUnit
      (IsDedekindDomain.HeightOneSpectrum.valuation_le_one _)
  rw [hu, mul_one]
  rw [← WithZero.exp_nsmul]
  simp

lemma coeffValuation_frobenius (a : Coeff p k) :
    coeffValuation p k (WittVector.FractionRing.frobeniusRingHom p k a) =
      coeffValuation p k a := by
  obtain ⟨num, den, hden, rfl⟩ := IsFractionRing.div_surjective (WittVector p k) a
  have hmap : ∀ w : WittVector p k,
      WittVector.FractionRing.frobeniusRingHom p k (algebraMap (WittVector p k) (Coeff p k) w) =
        algebraMap (WittVector p k) (Coeff p k) (WittVector.frobeniusEquiv p k w) := by
    intro w
    change IsFractionRing.ringEquivOfRingEquiv (WittVector.frobeniusEquiv p k)
      (algebraMap (WittVector p k) (Coeff p k) w) = _
    simp [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  have hval_w : ∀ w : WittVector p k,
      coeffValuation p k (algebraMap (WittVector p k) (Coeff p k) (WittVector.frobeniusEquiv p k w)) =
        coeffValuation p k (algebraMap (WittVector p k) (Coeff p k) w) := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · obtain ⟨m, u, hwu⟩ := WittVector.exists_eq_pow_p_mul' w hw
      have hfw : WittVector.frobeniusEquiv p k w =
          (p : WittVector p k) ^ m * (Units.map (WittVector.frobeniusEquiv p k).toMonoidHom u) := by
        rw [hwu, map_mul, map_pow, map_natCast]
        rfl
      rw [coeffValuation_of_witt_eq_pow_p_mul p k _ m _ hfw,
          coeffValuation_of_witt_eq_pow_p_mul p k _ m _ hwu]
  rw [map_div₀, map_div₀, map_div₀, hmap, hmap, hval_w, hval_w]

lemma coeffAbs_def (a : Coeff p k) :
    coeffAbs p k a =
      if coeffValuation p k a = 0 then 0
      else (p : ℝ) ^ (WithZero.log (coeffValuation p k a)) := by
  classical
  rfl

lemma coeffAbs_zero : coeffAbs p k 0 = 0 := by
  simp [coeffAbs_def]

lemma coeffAbs_one : coeffAbs p k 1 = 1 := by
  simp [coeffAbs_def]

lemma coeffAbs_nonneg (a : Coeff p k) : 0 ≤ coeffAbs p k a := by
  rw [coeffAbs_def]
  split_ifs
  · exact le_rfl
  · exact zpow_nonneg (p_pos p).le _

lemma coeffAbs_eq_zero_iff (a : Coeff p k) : coeffAbs p k a = 0 ↔ a = 0 := by
  rw [coeffAbs_def]
  split_ifs with h
  · exact ⟨fun _ => (Valuation.zero_iff _).mp h, fun _ => rfl⟩
  · constructor
    · intro h0
      exact absurd h0 (zpow_pos (p_pos p) _).ne'
    · intro ha
      exact absurd (by simp [ha]) h

lemma coeffAbs_pos_iff (a : Coeff p k) : 0 < coeffAbs p k a ↔ a ≠ 0 := by
  constructor
  · intro h ha
    rw [ha, coeffAbs_zero] at h
    exact lt_irrefl _ h
  · intro ha
    exact lt_of_le_of_ne (coeffAbs_nonneg p k a) (Ne.symm (mt (coeffAbs_eq_zero_iff p k a).mp ha))

lemma coeffAbs_mul (a b : Coeff p k) :
    coeffAbs p k (a * b) = coeffAbs p k a * coeffAbs p k b := by
  by_cases ha : a = 0
  · simp [ha, coeffAbs_zero]
  by_cases hb : b = 0
  · simp [hb, coeffAbs_zero]
  have hva : coeffValuation p k a ≠ 0 := by simp [ha]
  have hvb : coeffValuation p k b ≠ 0 := by simp [hb]
  have hvab : coeffValuation p k (a * b) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hva hvb
  rw [coeffAbs_def, coeffAbs_def, coeffAbs_def, if_neg hvab, if_neg hva, if_neg hvb,
    map_mul, WithZero.log_mul hva hvb, zpow_add₀ (p_ne_zero_real p)]

lemma coeffAbs_pow (a : Coeff p k) (n : ℕ) :
    coeffAbs p k (a ^ n) = coeffAbs p k a ^ n := by
  induction n with
  | zero => simp [coeffAbs_one]
  | succ n ih => rw [pow_succ, pow_succ, coeffAbs_mul, ih]

lemma coeffAbs_inv (a : Coeff p k) :
    coeffAbs p k a⁻¹ = (coeffAbs p k a)⁻¹ := by
  by_cases ha : a = 0
  · simp [ha, coeffAbs_zero]
  have h1 : coeffAbs p k (a * a⁻¹) = 1 := by rw [mul_inv_cancel₀ ha, coeffAbs_one]
  rw [coeffAbs_mul] at h1
  have hne : coeffAbs p k a ≠ 0 := (coeffAbs_pos_iff p k a).mpr ha |>.ne'
  exact eq_inv_of_mul_eq_one_right h1

lemma coeffAbs_div (a b : Coeff p k) :
    coeffAbs p k (a / b) = coeffAbs p k a / coeffAbs p k b := by
  rw [div_eq_mul_inv, coeffAbs_mul, coeffAbs_inv, ← div_eq_mul_inv]

lemma coeffAbs_neg (a : Coeff p k) : coeffAbs p k (-a) = coeffAbs p k a := by
  rw [coeffAbs_def, coeffAbs_def, Valuation.map_neg]

lemma coeffAbs_le_coeffAbs_iff (a b : Coeff p k) :
    coeffAbs p k a ≤ coeffAbs p k b ↔ coeffValuation p k a ≤ coeffValuation p k b := by
  by_cases ha : a = 0
  · subst ha
    simp [coeffAbs_zero, coeffAbs_nonneg]
  by_cases hb : b = 0
  · subst hb
    have hpos : 0 < coeffAbs p k a := (coeffAbs_pos_iff p k a).mpr ha
    have hvne : coeffValuation p k a ≠ 0 := by simp [ha]
    constructor
    · intro h
      rw [coeffAbs_zero] at h
      linarith
    · intro h
      rw [map_zero] at h
      exact absurd (le_antisymm h bot_le) hvne
  have hva : coeffValuation p k a ≠ 0 := by simp [ha]
  have hvb : coeffValuation p k b ≠ 0 := by simp [hb]
  rw [coeffAbs_def, coeffAbs_def]
  simp only [hva, hvb, ↓reduceIte]
  rw [zpow_le_zpow_iff_right₀ (one_lt_p p)]
  rw [← WithZero.exp_le_exp, WithZero.exp_log hva, WithZero.exp_log hvb]

lemma coeffAbs_add_le_max (a b : Coeff p k) :
    coeffAbs p k (a + b) ≤ max (coeffAbs p k a) (coeffAbs p k b) := by
  have h := Valuation.map_add (coeffValuation p k) a b
  rcases le_total (coeffValuation p k a) (coeffValuation p k b) with hab | hba
  · rw [max_eq_right hab] at h
    exact le_trans ((coeffAbs_le_coeffAbs_iff p k _ _).mpr h) (le_max_right _ _)
  · rw [max_eq_left hba] at h
    exact le_trans ((coeffAbs_le_coeffAbs_iff p k _ _).mpr h) (le_max_left _ _)

lemma coeffAbs_sub_le_max (a b : Coeff p k) :
    coeffAbs p k (a - b) ≤ max (coeffAbs p k a) (coeffAbs p k b) := by
  rw [sub_eq_add_neg, ← coeffAbs_neg p k b]
  exact coeffAbs_add_le_max p k a (-b)

lemma coeffAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → Coeff p k) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i ∈ s, coeffAbs p k (f i) ≤ C) :
    coeffAbs p k (∑ i ∈ s, f i) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [coeffAbs_zero] using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (coeffAbs_add_le_max p k _ _).trans (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma coeffAbs_frobenius (a : Coeff p k) :
    coeffAbs p k (WittVector.FractionRing.frobeniusRingHom p k a) = coeffAbs p k a := by
  simp only [coeffAbs_def, coeffValuation_frobenius]

lemma coeffAbs_iterate_frobenius (n : ℕ) (a : Coeff p k) :
    coeffAbs p k ((WittVector.FractionRing.frobeniusRingHom p k)^[n] a) = coeffAbs p k a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', coeffAbs_frobenius, ih]

lemma coeffAbs_p : coeffAbs p k (p : Coeff p k) = (p : ℝ)⁻¹ := by
  rw [coeffAbs_def, coeffValuation_p]
  have hne : (WithZero.exp (-1 : ℤ)) ≠ 0 := WithZero.exp_ne_zero
  simp [hne]

lemma coeffAbs_p_zpow (n : ℤ) : coeffAbs p k ((p : Coeff p k) ^ n) = (p : ℝ) ^ (-n) := by
  have hpne : (p : Coeff p k) ≠ 0 := by
    have : (p : WittVector p k) ≠ 0 := WittVector.p_nonzero p k
    intro h
    apply this
    exact (IsFractionRing.injective (WittVector p k) (Coeff p k)) (by simpa using h)
  cases n with
  | ofNat m =>
    simp [coeffAbs_pow, coeffAbs_p, zpow_neg, zpow_natCast]
  | negSucc m =>
    simp only [zpow_negSucc, coeffAbs_inv, coeffAbs_pow, coeffAbs_p, inv_pow, inv_inv]
    rw [Int.neg_negSucc, zpow_natCast]

lemma coeffAbs_le_zpow_iff (a : Coeff p k) (n : ℤ) :
    coeffAbs p k a ≤ (p : ℝ) ^ n ↔ coeffValuation p k a ≤ WithZero.exp n := by
  have h1 : coeffAbs p k ((p : Coeff p k) ^ (-n)) = (p : ℝ) ^ n := by
    rw [coeffAbs_p_zpow, neg_neg]
  have h2 : coeffValuation p k ((p : Coeff p k) ^ (-n)) = WithZero.exp n := by
    rw [map_zpow₀, coeffValuation_p, ← WithZero.exp_zsmul]
    simp
  rw [← h1, ← h2]
  exact coeffAbs_le_coeffAbs_iff p k a _

lemma coeffAbs_lt_zpow_iff (a : Coeff p k) (n : ℤ) :
    coeffAbs p k a < (p : ℝ) ^ n ↔ coeffValuation p k a < WithZero.exp n := by
  have h1 : coeffAbs p k ((p : Coeff p k) ^ (-n)) = (p : ℝ) ^ n := by
    rw [coeffAbs_p_zpow, neg_neg]
  have h2 : coeffValuation p k ((p : Coeff p k) ^ (-n)) = WithZero.exp n := by
    rw [map_zpow₀, coeffValuation_p, ← WithZero.exp_zsmul]
    simp
  rw [← h1, ← h2]
  constructor
  · intro h
    exact lt_of_le_of_ne ((coeffAbs_le_coeffAbs_iff p k _ _).mp h.le) (fun heq => by
      have : coeffAbs p k a = coeffAbs p k ((p : Coeff p k) ^ (-n)) := by
        simp [coeffAbs_def, heq]
      linarith)
  · intro h
    exact lt_of_le_of_ne ((coeffAbs_le_coeffAbs_iff p k _ _).mpr h.le) (fun heq => by
      have hle : coeffValuation p k ((p : Coeff p k) ^ (-n)) ≤ coeffValuation p k a :=
        (coeffAbs_le_coeffAbs_iff p k _ _).mp heq.ge
      exact not_lt_of_ge hle h)

lemma coeffAbs_algebraMap_le_one (w : WittVector p k) :
    coeffAbs p k (algebraMap (WittVector p k) (Coeff p k) w) ≤ 1 := by
  have h : coeffValuation p k (algebraMap (WittVector p k) (Coeff p k) w) ≤ WithZero.exp (0 : ℤ) := by
    rw [WithZero.exp_zero, coeffValuation]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ w
  simpa using (coeffAbs_le_zpow_iff p k _ 0).mpr h

lemma coeffAbs_algebraMap_le_p_inv_of_mem_span_p {w : WittVector p k}
    (hw : w ∈ Ideal.span ({(p : WittVector p k)} : Set (WittVector p k))) :
    coeffAbs p k (algebraMap (WittVector p k) (Coeff p k) w) ≤ (p : ℝ)⁻¹ := by
  rw [Ideal.mem_span_singleton] at hw
  obtain ⟨u, rfl⟩ := hw
  rw [map_mul, map_natCast, coeffAbs_mul, coeffAbs_p]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (p_pos p).le) (coeffAbs_algebraMap_le_one p k u)

lemma coeffAbs_algebraMap_eq_p_inv_of_mem_span_p_not_sq {w : WittVector p k}
    (hw : w ∈ Ideal.span ({(p : WittVector p k)} : Set (WittVector p k)))
    (hw2 : w ∉ Ideal.span ({(p : WittVector p k)} : Set (WittVector p k)) ^ 2) :
    coeffAbs p k (algebraMap (WittVector p k) (Coeff p k) w) = (p : ℝ)⁻¹ := by
  have hwne : w ≠ 0 := by
    intro h0
    rw [h0] at hw2
    exact hw2 (Ideal.zero_mem _)
  obtain ⟨m, u, hwu⟩ := WittVector.exists_eq_pow_p_mul' w hwne
  have hm_ge : 1 ≤ m := by
    by_contra hm0
    have hm : m = 0 := by omega
    rw [hm, pow_zero, one_mul] at hwu
    rw [hwu] at hw
    rw [← maximalIdeal_asIdeal_eq_span_p p k] at hw
    exact (IsLocalRing.notMem_maximalIdeal.mpr u.isUnit) hw
  have hm_le : m ≤ 1 := by
    by_contra hm2
    have h2 : 2 ≤ m := by omega
    apply hw2
    rw [hwu, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    refine ⟨(p : WittVector p k) ^ (m - 2) * u, ?_⟩
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h2]
  have hm1 : m = 1 := le_antisymm hm_le hm_ge
  have hval := coeffValuation_of_witt_eq_pow_p_mul p k w m u hwu
  rw [hm1] at hval
  rw [coeffAbs_def, hval]
  have hne : (WithZero.exp (-1 : ℤ)) ≠ 0 := WithZero.exp_ne_zero
  simp [hne]

lemma charZero_wittVector : CharZero (WittVector p k) := by
  refine ⟨fun a b hab => ?_⟩
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hdiff : ((b - a : ℕ) : WittVector p k) = 0 := by
    rw [Nat.cast_sub hlt.le, hab, sub_self]
  have hpos : 0 < b - a := Nat.sub_pos_of_lt hlt
  set n := b - a
  obtain ⟨m, r, hr, hnr⟩ : ∃ m r, ¬ p ∣ r ∧ n = p ^ m * r := by
    refine ⟨n.factorization p, n / p ^ (n.factorization p), ?_, ?_⟩
    · exact Nat.not_dvd_ordCompl hp.out hpos.ne'
    · exact (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
  rw [hnr, Nat.cast_mul, Nat.cast_pow] at hdiff
  have hr0 : (r : WittVector p k) = 0 := by
    clear hnr
    induction m with
    | zero => simpa using hdiff
    | succ m ih =>
      apply ih
      apply WittVector.eq_zero_of_p_mul_eq_zero
      rw [mul_comm, ← mul_assoc, ← pow_succ']
      exact hdiff
  have hrc : ((r : WittVector p k).coeff 0) = 0 := by rw [hr0]; simp
  have hrc' : ((r : WittVector p k).coeff 0) = (r : k) :=
    map_natCast (WittVector.constantCoeff (p := p) (R := k)) r
  rw [hrc'] at hrc
  have hdvd : p ∣ r := (CharP.cast_eq_zero_iff k p r).mp hrc
  exact hr hdvd

lemma charZero_coeff : CharZero (Coeff p k) := by
  have hW : CharZero (WittVector p k) := charZero_wittVector p k
  refine ⟨fun a b hab => ?_⟩
  have h1 : algebraMap (WittVector p k) (Coeff p k) (a : WittVector p k) =
      algebraMap (WittVector p k) (Coeff p k) (b : WittVector p k) := by
    simpa using hab
  exact @Nat.cast_injective (WittVector p k) _ hW _ _
    (IsFractionRing.injective (WittVector p k) (Coeff p k) h1)

lemma natCast_inv_le_coeffAbs (n : ℕ) (hn : n ≠ 0) :
    ((n : ℝ)⁻¹) ≤ coeffAbs p k (n : Coeff p k) := by
  set m := n.factorization p
  set r := n / p ^ m
  have hr_ndvd : ¬ p ∣ r := Nat.not_dvd_ordCompl hp.out hn
  have hnr : n = p ^ m * r := (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
  have hr_unit : IsUnit (r : WittVector p k) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    have hrc : ((r : WittVector p k).coeff 0) = (r : k) :=
      map_natCast (WittVector.constantCoeff (p := p) (R := k)) r
    rw [hrc]
    intro h0
    exact hr_ndvd ((CharP.cast_eq_zero_iff k p r).mp h0)
  have hr_abs : coeffAbs p k (r : Coeff p k) = 1 := by
    have hr_map : (r : Coeff p k) = algebraMap (WittVector p k) (Coeff p k) (r : WittVector p k) := by
      simp
    rw [hr_map]
    have hv : coeffValuation p k (algebraMap (WittVector p k) (Coeff p k) (r : WittVector p k)) = 1 := by
      rw [coeffValuation]
      exact Valuation.Integers.one_of_isUnit' hr_unit
        (IsDedekindDomain.HeightOneSpectrum.valuation_le_one _)
    rw [coeffAbs_def, hv]
    simp
  have hn_abs : coeffAbs p k (n : Coeff p k) = ((p : ℝ) ^ m)⁻¹ := by
    rw [hnr, Nat.cast_mul, Nat.cast_pow, coeffAbs_mul, coeffAbs_pow, coeffAbs_p, hr_abs, mul_one,
      inv_pow]
  rw [hn_abs]
  have hpm_le : (p : ℝ) ^ m ≤ (n : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.ordProj_dvd n p)
  have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (p_pos p) m
  exact inv_anti₀ hpm_pos hpm_le

end BasicVal

section Completeness

variable (p : ℕ) [hp : Fact (Nat.Prime p)] (k : Type*) [Field k]
  [CharP k p] [PerfectRing k p]

lemma hasSum_iff_coeffAbs {ι : Type*} (f : ι → Coeff p k) (s : Coeff p k) :
    HasSum (fun i => WithVal.toVal (coeffValuation p k) (f i))
      (WithVal.toVal (coeffValuation p k) s) ↔
    ∀ ε : ℝ, 0 < ε → ∃ F₀ : Finset ι, ∀ F : Finset ι, F₀ ⊆ F →
      coeffAbs p k (∑ i ∈ F, f i - s) < ε := by
  let v := coeffValuation p k
  change Tendsto (fun F : Finset ι => ∑ i ∈ F, WithVal.toVal v (f i)) atTop
    (𝓝 (WithVal.toVal v s)) ↔ _
  rw [Filter.Tendsto]
  let v' : Valuation (WithVal v) (WithZero (Multiplicative ℤ)) := Valued.v
  have hbasis : (𝓝 (WithVal.toVal v s)).HasBasis (fun _ : (WithZero (Multiplicative ℤ))ˣ => True)
      (fun γ => {y : WithVal v | v' (y - WithVal.toVal v s) < γ}) := by
    refine ⟨fun t => ?_⟩
    rw [Valued.mem_nhds]
    constructor
    · rintro ⟨γ, hγ⟩
      have hne : (MonoidWithZeroHom.ValueGroup₀.embedding (f := .ofClass v') γ.1 :
          WithZero (Multiplicative ℤ)) ≠ 0 := by
        intro h0
        exact γ.ne_zero ((MonoidWithZeroHom.ValueGroup₀.embedding_strictMono (f := .ofClass v')).injective
          (h0.trans (map_zero _).symm))
      refine ⟨Units.mk0 _ hne, trivial, fun y hy => hγ ?_⟩
      change v'.restrict (y - WithVal.toVal v s) < γ.1
      rw [Valuation.restrict_lt_iff_lt_embedding]
      exact hy
    · rintro ⟨γ, _, hγ⟩
      set m : ℤ := WithZero.logEquiv γ
      have hγ_eq : (γ : WithZero (Multiplicative ℤ)) = WithZero.exp m := by
        rw [show m = WithZero.log γ.1 from WithZero.logEquiv_apply γ, WithZero.exp_log γ.ne_zero]
      let x₀ : WithVal v := WithVal.toVal v ((p : Coeff p k) ^ (-m))
      have hx₀_val : v' x₀ = WithZero.exp m := by
        change v ((p : Coeff p k) ^ (-m)) = WithZero.exp m
        rw [map_zpow₀, coeffValuation_p, ← WithZero.exp_zsmul]
        simp
      have hx₀_ne : v'.restrict x₀ ≠ 0 := by
        intro h0
        have h1 : v' x₀ = 0 := by
          rw [← Valuation.embedding_restrict, h0, map_zero]
        rw [hx₀_val] at h1
        exact WithZero.exp_ne_zero h1
      refine ⟨Units.mk0 (v'.restrict x₀) hx₀_ne, fun y hy => hγ ?_⟩
      change v' (y - WithVal.toVal v s) < γ
      rw [hγ_eq, ← hx₀_val]
      simpa [Valuation.embedding_restrict] using (Valuation.restrict_lt_iff_lt_embedding (v := v')).mp hy
  rw [hbasis.ge_iff]
  simp only [Filter.mem_map, Filter.mem_atTop_sets, Set.mem_preimage, Set.mem_setOf_eq,
    true_implies]
  have hsum_eq : ∀ F : Finset ι,
      v' (∑ i ∈ F, WithVal.toVal v (f i) - WithVal.toVal v s) =
        v (∑ i ∈ F, f i - s) := by
    intro F
    have h1 : (∑ i ∈ F, WithVal.toVal v (f i) - WithVal.toVal v s) =
        WithVal.toVal v (∑ i ∈ F, f i - s) := by
      have : ∑ i ∈ F, WithVal.toVal v (f i) = WithVal.toVal v (∑ i ∈ F, f i) := by
        change ∑ i ∈ F, (WithVal.equiv v).symm (f i) = (WithVal.equiv v).symm (∑ i ∈ F, f i)
        rw [map_sum]
      rw [this]
      rfl
    rw [h1]
    rfl
  simp_rw [hsum_eq]
  constructor
  · intro h ε hε
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (p : ℝ) ^ m < ε := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (one_lt_p p))
      refine ⟨-(n : ℤ), ?_⟩
      simpa [zpow_neg, zpow_natCast, inv_pow] using hn
    obtain ⟨F₀, hF₀⟩ := h (WithZero.expEquiv m)
    refine ⟨F₀, fun F hF => ?_⟩
    have hlt := hF₀ F hF
    rw [WithZero.coe_expEquiv_apply] at hlt
    exact ((coeffAbs_lt_zpow_iff p k _ m).mpr hlt).trans hm
  · intro h γ
    set m : ℤ := WithZero.logEquiv γ
    have hγ : (γ : WithZero (Multiplicative ℤ)) = WithZero.exp m := by
      rw [show m = WithZero.log γ.1 from WithZero.logEquiv_apply γ, WithZero.exp_log γ.ne_zero]
    obtain ⟨F₀, hF₀⟩ := h ((p : ℝ) ^ m) (zpow_pos (p_pos p) m)
    refine ⟨F₀, fun F hF => ?_⟩
    rw [hγ]
    exact (coeffAbs_lt_zpow_iff p k _ m).mp (hF₀ F hF)

lemma hasSum_unique {ι : Type*} {f : ι → Coeff p k} {s₁ s₂ : Coeff p k}
    (h₁ : HasSum (fun i => WithVal.toVal (coeffValuation p k) (f i))
      (WithVal.toVal (coeffValuation p k) s₁))
    (h₂ : HasSum (fun i => WithVal.toVal (coeffValuation p k) (f i))
      (WithVal.toVal (coeffValuation p k) s₂)) : s₁ = s₂ := by
  rw [hasSum_iff_coeffAbs] at h₁ h₂
  by_contra hne
  have hpos : 0 < coeffAbs p k (s₁ - s₂) := (coeffAbs_pos_iff p k _).mpr (sub_ne_zero.mpr hne)
  obtain ⟨F₁, hF₁⟩ := h₁ _ hpos
  obtain ⟨F₂, hF₂⟩ := h₂ _ hpos
  classical
  have h1 := hF₁ (F₁ ∪ F₂) Finset.subset_union_left
  have h2 := hF₂ (F₁ ∪ F₂) Finset.subset_union_right
  have hsub : s₁ - s₂ = (∑ i ∈ F₁ ∪ F₂, f i - s₂) - (∑ i ∈ F₁ ∪ F₂, f i - s₁) := by ring
  rw [hsub] at hpos
  have hle := coeffAbs_sub_le_max p k (∑ i ∈ F₁ ∪ F₂, f i - s₂) (∑ i ∈ F₁ ∪ F₂, f i - s₁)
  have hlt : max (coeffAbs p k (∑ i ∈ F₁ ∪ F₂, f i - s₂))
      (coeffAbs p k (∑ i ∈ F₁ ∪ F₂, f i - s₁)) < coeffAbs p k (s₁ - s₂) := max_lt h2 h1
  rw [hsub] at hlt
  exact not_lt_of_ge hle hlt

lemma coeffAbs_le_of_hasSum {ι : Type*} {f : ι → Coeff p k} {s : Coeff p k} {C : ℝ}
    (hC : 0 ≤ C) (hs : HasSum (fun i => WithVal.toVal (coeffValuation p k) (f i))
      (WithVal.toVal (coeffValuation p k) s))
    (hf : ∀ i, coeffAbs p k (f i) ≤ C) : coeffAbs p k s ≤ C := by
  rw [hasSum_iff_coeffAbs] at hs
  by_contra hgt
  push Not at hgt
  obtain ⟨F₀, hF₀⟩ := hs (coeffAbs p k s) (lt_of_le_of_lt hC hgt)
  have hF := hF₀ F₀ (Finset.Subset.refl F₀)
  have hsum_le : coeffAbs p k (∑ i ∈ F₀, f i) ≤ C := coeffAbs_sum_le p k F₀ f hC (fun i _ => hf i)
  have hrew : s = (∑ i ∈ F₀, f i) - (∑ i ∈ F₀, f i - s) := by ring
  have hle := coeffAbs_sub_le_max p k (∑ i ∈ F₀, f i) (∑ i ∈ F₀, f i - s)
  rw [← hrew] at hle
  have hlt : max (coeffAbs p k (∑ i ∈ F₀, f i)) (coeffAbs p k (∑ i ∈ F₀, f i - s)) < coeffAbs p k s :=
    max_lt (lt_of_le_of_lt hsum_le hgt) hF
  exact not_lt_of_ge hle hlt

lemma exists_hasSum_of_tendsto_zero (f : ℕ → Coeff p k)
    (hf : Tendsto (fun n => coeffAbs p k (f n)) atTop (𝓝 0)) :
    ∃ s : Coeff p k,
      HasSum (fun n => WithVal.toVal (coeffValuation p k) (f n))
        (WithVal.toVal (coeffValuation p k) s) := by
  -- First find M such that |f n| ≤ p^M for all n
  have hbdd : ∃ C : ℝ, ∀ n, coeffAbs p k (f n) ≤ C := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hf) 1 zero_lt_one
    let S := (Finset.range (N + 1)).image (fun n : ℕ => coeffAbs p k (f n))
    have hS : S.Nonempty := by
      dsimp only [S]
      exact (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N)).image _
    refine ⟨max 1 (S.max' hS), fun n => ?_⟩
    by_cases hlt : n < N + 1
    · exact le_trans (Finset.le_max' S _ (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hlt, rfl⟩))
        (le_max_right _ _)
    · have h1 := hN n (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (coeffAbs_nonneg p k _)] at h1
      exact le_trans h1.le (le_max_left _ _)
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨M, hM⟩ : ∃ M : ℕ, C ≤ (p : ℝ) ^ M := by
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt C (one_lt_p p)
    exact ⟨M, hM.le⟩
  have hle_pM : ∀ n, coeffAbs p k ((p : Coeff p k) ^ M * f n) ≤ 1 := by
    intro n
    rw [coeffAbs_mul, coeffAbs_pow, coeffAbs_p, inv_pow]
    have hpM_pos : (0 : ℝ) < (p : ℝ) ^ M := pow_pos (p_pos p) M
    rw [inv_mul_le_iff₀ hpM_pos, mul_one]
    exact (hC n).trans hM
  -- Lift p^M * f n to WittVector p k
  have hlift : ∀ n, ∃ b : WittVector p k,
      algebraMap (WittVector p k) (Coeff p k) b = (p : Coeff p k) ^ M * f n := by
    intro n
    have hv : coeffValuation p k ((p : Coeff p k) ^ M * f n) ≤ 1 := by
      simpa using (coeffAbs_le_zpow_iff p k _ 0).mp (hle_pM n)
    exact IsDiscreteValuationRing.exists_lift_of_le_one hv
  choose b hb using hlift
  -- For each m, find N m such that for all n ≥ N m, b n ∈ (p^m)
  have hsmall : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      b n ∈ Ideal.span ({(p : WittVector p k) ^ m} : Set (WittVector p k)) := by
    intro m
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hf) ((p : ℝ) ^ ((M : ℤ) - (m : ℤ)))
      (zpow_pos (p_pos p) _)
    refine ⟨N, fun n hn => ?_⟩
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (coeffAbs_nonneg p k _)] at hlt
    have habs_bn : coeffAbs p k (algebraMap (WittVector p k) (Coeff p k) (b n)) ≤
        (p : ℝ) ^ (-(m : ℤ)) := by
      rw [hb n, coeffAbs_mul, coeffAbs_pow, coeffAbs_p, inv_pow]
      have h1 : ((p : ℝ) ^ M)⁻¹ * coeffAbs p k (f n) ≤
          ((p : ℝ) ^ M)⁻¹ * (p : ℝ) ^ ((M : ℤ) - (m : ℤ)) :=
        mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr (pow_pos (p_pos p) M).le)
      refine h1.trans_eq ?_
      rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ (p_ne_zero_real p)]
      congr 1; omega
    -- Now b n = 0 or b n = p^k * u with k ≥ m
    by_cases hbn0 : b n = 0
    · rw [hbn0]; exact Ideal.zero_mem _
    · obtain ⟨r, u, hru⟩ := WittVector.exists_eq_pow_p_mul' (b n) hbn0
      have hv := coeffValuation_of_witt_eq_pow_p_mul p k (b n) r u hru
      have hv_le : coeffValuation p k (algebraMap (WittVector p k) (Coeff p k) (b n)) ≤
          WithZero.exp (-(m : ℤ)) := (coeffAbs_le_zpow_iff p k _ _).mp habs_bn
      rw [hv, WithZero.exp_le_exp] at hv_le
      have hmr : m ≤ r := by omega
      rw [hru, Ideal.mem_span_singleton]
      refine ⟨(p : WittVector p k) ^ (r - m) * u, ?_⟩
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hmr]
  choose N₀ hN₀ using hsmall
  -- Make N strictly/weakly monotone: N m = ∑ j ∈ range (m + 1), N₀ j
  let N : ℕ → ℕ := fun m => ∑ j ∈ Finset.range (m + 1), N₀ j
  have hN_ge : ∀ m, N₀ m ≤ N m := fun m =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hN_mono : Monotone N := fun a b hab =>
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hab 1))
  -- Partial sums in WittVector p k
  let S : ℕ → WittVector p k := fun m => ∑ n ∈ Finset.range (N m), b n
  -- Diagonal Witt vector limit
  let w : WittVector p k := WittVector.mk p (fun m => (S (m + 1)).coeff m)
  have hS_compat : ∀ m₁ m₂, m₁ ≤ m₂ →
      S m₂ - S m₁ ∈ Ideal.span ({(p : WittVector p k) ^ m₁} : Set (WittVector p k)) := by
    intro m₁ m₂ hle
    have hsub : S m₂ - S m₁ = ∑ n ∈ Finset.Ico (N m₁) (N m₂), b n := by
      dsimp only [S]
      rw [← Finset.sum_Ico_eq_sub _ (hN_mono hle)]
    rw [hsub]
    refine Ideal.sum_mem _ (fun n hn => ?_)
    exact hN₀ m₁ n (le_trans (hN_ge m₁) (Finset.mem_Ico.mp hn).1)
  have hw_approx : ∀ m : ℕ,
      S m - w ∈ Ideal.span ({(p : WittVector p k) ^ m} : Set (WittVector p k)) := by
    intro m
    rw [WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]
    rw [← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero]
    intro i hi
    simp only [w, WittVector.coeff_mk]
    have hdiff := hS_compat (i + 1) m hi
    rw [WittVector.mem_span_p_pow_iff_le_coeff_eq_zero] at hdiff
    rw [← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at hdiff
    exact hdiff i (Nat.lt_succ_self i)
  -- Define s = w / p^M
  let s : Coeff p k := algebraMap (WittVector p k) (Coeff p k) w / (p : Coeff p k) ^ M
  refine ⟨s, ?_⟩
  rw [hasSum_iff_coeffAbs]
  intro ε hε
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (p : ℝ) ^ ((M : ℤ) - (m : ℤ)) < ε := by
    obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (one_lt_p p))
    refine ⟨M + d, ?_⟩
    have : ((M : ℤ) - ((M + d : ℕ) : ℤ)) = -(d : ℤ) := by omega
    rw [this, zpow_neg, zpow_natCast, ← inv_pow]
    exact hd
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hf) ε hε
  refine ⟨Finset.range (max (N m) K), fun F hF => ?_⟩
  have hNm_sub : Finset.range (N m) ⊆ F :=
    (Finset.range_mono (le_max_left (N m) K)).trans hF
  have hsplit : ∑ n ∈ F, f n - s =
      (∑ n ∈ Finset.range (N m), f n - s) + ∑ n ∈ F \ Finset.range (N m), f n := by
    rw [← Finset.sum_sdiff hNm_sub]
    ring
  rw [hsplit]
  refine (coeffAbs_add_le_max p k _ _).trans_lt (max_lt ?_ ?_)
  · -- First term: |∑_{n < N m} f n - s| < ε
    have hpm_ne : (p : Coeff p k) ^ M ≠ 0 := by
      have hpne : (p : WittVector p k) ≠ 0 := WittVector.p_nonzero p k
      intro h0
      apply pow_ne_zero M hpne
      exact (IsFractionRing.injective (WittVector p k) (Coeff p k)) (by simpa using h0)
    have hdiff_eq : ∑ n ∈ Finset.range (N m), f n - s =
        algebraMap (WittVector p k) (Coeff p k) (S m - w) / (p : Coeff p k) ^ M := by
      rw [map_sub, sub_div]
      congr 1
      rw [eq_div_iff hpm_ne, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [hb n, mul_comm]
    rw [hdiff_eq, coeffAbs_div, coeffAbs_pow, coeffAbs_p, inv_pow, div_inv_eq_mul]
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hw_approx m)
    rw [hu, map_mul, map_pow, map_natCast, coeffAbs_mul, coeffAbs_pow, coeffAbs_p, inv_pow]
    have h1 : ((p : ℝ) ^ m)⁻¹ * coeffAbs p k (algebraMap (WittVector p k) (Coeff p k) u) *
        (p : ℝ) ^ M ≤ ((p : ℝ) ^ m)⁻¹ * 1 * (p : ℝ) ^ M := by
      gcongr
      exact coeffAbs_algebraMap_le_one p k u
    refine lt_of_le_of_lt h1 ?_
    rw [mul_one, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (p_ne_zero_real p)]
    have : -(m : ℤ) + (M : ℤ) = (M : ℤ) - (m : ℤ) := by omega
    rw [this]
    exact hm
  · -- Second term: |∑_{n ∈ F \ range (N m)} f n| < ε
    -- Wait: F \ range (N m) might contain elements < K? No, use max (N m) K!
    -- Actually split at max (N m) K? Better: since F ⊇ range (max (N m) K),
    -- any n ∈ F \ range (N m) either has n ≥ K (so |f n| < ε) or N m ≤ n < K.
    -- For n ≥ N m ≥ N₀ m, we ALREADY have b n ∈ (p^m), so |f n| ≤ p^{M - m} < ε!
    refine lt_of_le_of_lt (coeffAbs_sum_le p k (F \ Finset.range (N m)) f
      (zpow_pos (p_pos p) _).le ?_) hm
    intro n hn
    have hge : N m ≤ n := by
      have := (Finset.mem_sdiff.mp hn).2
      rw [Finset.mem_range] at this
      exact not_lt.mp this
    have hmem : b n ∈ Ideal.span ({(p : WittVector p k) ^ m} : Set (WittVector p k)) :=
      hN₀ m n (le_trans (hN_ge m) hge)
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
    have hfn : coeffAbs p k (f n) =
        coeffAbs p k (algebraMap (WittVector p k) (Coeff p k) (b n)) * (p : ℝ) ^ M := by
      rw [hb n, coeffAbs_mul, coeffAbs_pow, coeffAbs_p, inv_pow]
      have hpM_ne : (p : ℝ) ^ M ≠ 0 := (pow_pos (p_pos p) M).ne'
      field_simp
    rw [hfn, hu, map_mul, map_pow, map_natCast, coeffAbs_mul, coeffAbs_pow, coeffAbs_p, inv_pow]
    have h1 : ((p : ℝ) ^ m)⁻¹ * coeffAbs p k (algebraMap (WittVector p k) (Coeff p k) u) *
        (p : ℝ) ^ M ≤ ((p : ℝ) ^ m)⁻¹ * 1 * (p : ℝ) ^ M := by
      gcongr
      exact coeffAbs_algebraMap_le_one p k u
    refine h1.trans_eq ?_
    rw [mul_one, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (p_ne_zero_real p)]
    congr 1; omega

lemma hasSum_neg {ι : Type*} {f : ι → Coeff p k} {s : Coeff p k}
    (hs : HasSum (fun i => WithVal.toVal (coeffValuation p k) (f i))
      (WithVal.toVal (coeffValuation p k) s)) :
    HasSum (fun i => WithVal.toVal (coeffValuation p k) (-f i))
      (WithVal.toVal (coeffValuation p k) (-s)) := by
  rw [hasSum_iff_coeffAbs] at hs ⊢
  intro ε hε
  obtain ⟨F₀, hF₀⟩ := hs ε hε
  refine ⟨F₀, fun F hF => ?_⟩
  have : ∑ i ∈ F, (-f i) - (-s) = -(∑ i ∈ F, f i - s) := by
    rw [Finset.sum_neg_distrib]; ring
  rw [this, coeffAbs_neg]
  exact hF₀ F hF

lemma hasSum_add {ι : Type*} {f g : ι → Coeff p k} {s t : Coeff p k}
    (hs : HasSum (fun i => WithVal.toVal (coeffValuation p k) (f i))
      (WithVal.toVal (coeffValuation p k) s))
    (ht : HasSum (fun i => WithVal.toVal (coeffValuation p k) (g i))
      (WithVal.toVal (coeffValuation p k) t)) :
    HasSum (fun i => WithVal.toVal (coeffValuation p k) (f i + g i))
      (WithVal.toVal (coeffValuation p k) (s + t)) := by
  rw [hasSum_iff_coeffAbs] at hs ht ⊢
  intro ε hε
  obtain ⟨F₁, hF₁⟩ := hs ε hε
  obtain ⟨F₂, hF₂⟩ := ht ε hε
  classical
  refine ⟨F₁ ∪ F₂, fun F hF => ?_⟩
  have h1 := hF₁ F (Finset.subset_union_left.trans hF)
  have h2 := hF₂ F (Finset.subset_union_right.trans hF)
  have : ∑ i ∈ F, (f i + g i) - (s + t) = (∑ i ∈ F, f i - s) + (∑ i ∈ F, g i - t) := by
    rw [Finset.sum_add_distrib]; ring
  rw [this]
  exact (coeffAbs_add_le_max p k _ _).trans_lt (max_lt h1 h2)

lemma hasSum_sub {ι : Type*} {f g : ι → Coeff p k} {s t : Coeff p k}
    (hs : HasSum (fun i => WithVal.toVal (coeffValuation p k) (f i))
      (WithVal.toVal (coeffValuation p k) s))
    (ht : HasSum (fun i => WithVal.toVal (coeffValuation p k) (g i))
      (WithVal.toVal (coeffValuation p k) t)) :
    HasSum (fun i => WithVal.toVal (coeffValuation p k) (f i - g i))
      (WithVal.toVal (coeffValuation p k) (s - t)) := by
  simpa only [sub_eq_add_neg] using hasSum_add p k hs (hasSum_neg p k ht)

lemma hasSum_mul_left {ι : Type*} (c : Coeff p k) {f : ι → Coeff p k} {s : Coeff p k}
    (hs : HasSum (fun i => WithVal.toVal (coeffValuation p k) (f i))
      (WithVal.toVal (coeffValuation p k) s)) :
    HasSum (fun i => WithVal.toVal (coeffValuation p k) (c * f i))
      (WithVal.toVal (coeffValuation p k) (c * s)) := by
  rw [hasSum_iff_coeffAbs] at hs ⊢
  intro ε hε
  by_cases hc : c = 0
  · refine ⟨∅, fun F _ => ?_⟩
    simpa [hc, coeffAbs_zero] using hε
  have hc_pos : 0 < coeffAbs p k c := (coeffAbs_pos_iff p k c).mpr hc
  obtain ⟨F₀, hF₀⟩ := hs (ε / coeffAbs p k c) (div_pos hε hc_pos)
  refine ⟨F₀, fun F hF => ?_⟩
  have : ∑ i ∈ F, c * f i - c * s = c * (∑ i ∈ F, f i - s) := by
    rw [← Finset.mul_sum, mul_sub]
  rw [this, coeffAbs_mul]
  exact (mul_lt_mul_of_pos_left (hF₀ F hF) hc_pos).trans_eq (mul_div_cancel₀ ε hc_pos.ne')

lemma hasSum_frobenius {ι : Type*} {f : ι → Coeff p k} {s : Coeff p k}
    (hs : HasSum (fun i => WithVal.toVal (coeffValuation p k) (f i))
      (WithVal.toVal (coeffValuation p k) s)) :
    HasSum (fun i => WithVal.toVal (coeffValuation p k)
      (WittVector.FractionRing.frobeniusRingHom p k (f i)))
      (WithVal.toVal (coeffValuation p k)
      (WittVector.FractionRing.frobeniusRingHom p k s)) := by
  rw [hasSum_iff_coeffAbs] at hs ⊢
  intro ε hε
  obtain ⟨F₀, hF₀⟩ := hs ε hε
  refine ⟨F₀, fun F hF => ?_⟩
  have : ∑ i ∈ F, WittVector.FractionRing.frobeniusRingHom p k (f i) -
      WittVector.FractionRing.frobeniusRingHom p k s =
      WittVector.FractionRing.frobeniusRingHom p k (∑ i ∈ F, f i - s) := by
    rw [map_sub, map_sum]
  rw [this, coeffAbs_frobenius]
  exact hF₀ F hF

lemma hasSum_finset_sum {ι α : Type*} (t : Finset α) (f : α → ι → Coeff p k)
    (s : α → Coeff p k)
    (hs : ∀ a ∈ t, HasSum (fun i => WithVal.toVal (coeffValuation p k) (f a i))
      (WithVal.toVal (coeffValuation p k) (s a))) :
    HasSum (fun i => WithVal.toVal (coeffValuation p k) (∑ a ∈ t, f a i))
      (WithVal.toVal (coeffValuation p k) (∑ a ∈ t, s a)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [hasSum_iff_coeffAbs]
    intro ε hε
    exact ⟨∅, fun _ _ => by simpa [coeffAbs_zero] using hε⟩
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact hasSum_add p k (hs a (Finset.mem_insert_self a t))
      (ih (fun b hb => hs b (Finset.mem_insert_of_mem hb)))

lemma hasSum_shift (a : ℕ) {f : ℕ → Coeff p k} {s : Coeff p k}
    (hs : HasSum (fun n => WithVal.toVal (coeffValuation p k) (f n))
      (WithVal.toVal (coeffValuation p k) s)) :
    HasSum (fun n => WithVal.toVal (coeffValuation p k) (if a ≤ n then f (n - a) else 0))
      (WithVal.toVal (coeffValuation p k) s) := by
  rw [hasSum_iff_coeffAbs] at hs ⊢
  intro ε hε
  obtain ⟨F₀, hF₀⟩ := hs ε hε
  refine ⟨F₀.image (· + a), fun F hF => ?_⟩
  let G : Finset ℕ := (F.filter (a ≤ ·)).image (· - a)
  have hFG : F₀ ⊆ G := by
    intro n hn
    rw [Finset.mem_image]
    refine ⟨n + a, Finset.mem_filter.mpr ⟨hF (Finset.mem_image_of_mem _ hn), Nat.le_add_left a n⟩,
      Nat.add_sub_cancel n a⟩
  have hsum : ∑ n ∈ F, (if a ≤ n then f (n - a) else 0) = ∑ m ∈ G, f m := by
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_image
    intro x hx y hy hxy
    dsimp only at hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    omega
  rw [hsum]
  exact hF₀ G hFG

lemma hasSum_telescope (u : ℕ → Coeff p k)
    (hu : Tendsto (fun n => coeffAbs p k (u n)) atTop (𝓝 0)) :
    HasSum (fun n => WithVal.toVal (coeffValuation p k) (u (n + 1) - u n))
      (WithVal.toVal (coeffValuation p k) (-u 0)) := by
  rw [hasSum_iff_coeffAbs]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hu) ε hε
  refine ⟨Finset.range N, fun F hF => ?_⟩
  have hsplit : ∑ n ∈ F, (u (n + 1) - u n) - (-u 0) =
      u N + ∑ n ∈ F \ Finset.range N, (u (n + 1) - u n) := by
    rw [← Finset.sum_sdiff hF, Finset.sum_range_sub u N]
    ring
  rw [hsplit]
  refine (coeffAbs_add_le_max p k _ _).trans_lt (max_lt ?_ ?_)
  · have h := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (coeffAbs_nonneg p k _)] at h
  · have hlt : ∀ n ∈ F \ Finset.range N, coeffAbs p k (u (n + 1) - u n) < ε := by
      intro n hn
      have hge : N ≤ n := not_lt.mp (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hn).2)
      have h1 := hN (n + 1) (by omega)
      have h2 := hN n hge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (coeffAbs_nonneg p k _)] at h1 h2
      exact (coeffAbs_sub_le_max p k _ _).trans_lt (max_lt h1 h2)
    by_cases hempty : (F \ Finset.range N).Nonempty
    · obtain ⟨M, hM_mem, hM_max⟩ :=
        Finset.exists_max_image (F \ Finset.range N) (fun n => coeffAbs p k (u (n + 1) - u n)) hempty
      exact lt_of_le_of_lt
        (coeffAbs_sum_le p k _ _ (coeffAbs_nonneg p k _) (fun n hn => hM_max n hn))
        (hlt M hM_mem)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty, coeffAbs_zero]
      exact hε

lemma hasSum_cauchy_diag (F : ℕ → ℕ → Coeff p k) (G : ℕ → Coeff p k) (S : Coeff p k)
    (hG : ∀ j, HasSum (fun n => WithVal.toVal (coeffValuation p k) (F j n))
      (WithVal.toVal (coeffValuation p k) (G j)))
    (hF_small : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ j n, M ≤ j + n → coeffAbs p k (F j n) < ε)
    (hdiag : HasSum (fun d => WithVal.toVal (coeffValuation p k)
      (∑ j ∈ Finset.range (d + 1), F j (d - j)))
      (WithVal.toVal (coeffValuation p k) S)) :
    HasSum (fun j => WithVal.toVal (coeffValuation p k) (G j))
      (WithVal.toVal (coeffValuation p k) S) := by
  rw [hasSum_iff_coeffAbs] at hdiag ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hF_small ε hε
  obtain ⟨D₀, hD₀⟩ := hdiag ε hε
  let M := max M₁ (D₀.sup id + 1)
  refine ⟨Finset.range M, fun J hJ => ?_⟩
  -- For each j ∈ J, pick K_j ≥ M such that |∑_{n < K_j} F j n - G j| < ε
  have happrox : ∀ j ∈ J, ∃ K : ℕ, M ≤ K ∧
      coeffAbs p k (∑ n ∈ Finset.range K, F j n - G j) < ε := by
    intro j _
    obtain ⟨F₀, hF₀⟩ := (hasSum_iff_coeffAbs p k _ _).mp (hG j) ε hε
    let K := max M (F₀.sup id + 1)
    refine ⟨K, le_max_left _ _, hF₀ (Finset.range K) ?_⟩
    intro n hn
    rw [Finset.mem_range]
    exact lt_of_le_of_lt (Finset.le_sup (f := id) hn) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  choose K hKM hKapprox using happrox
  let Kmax := max M (J.attach.sup (fun j => K j.1 j.2))
  -- Wait: use Kmax for all j ∈ J? Better: each j ∈ J can use K j.
  -- Split ∑_{j ∈ J} G j - S = (∑_{j ∈ J} (G j - ∑_{n < K j} F j n))
  --   + (∑_{j ∈ J} ∑_{n < K j} F j n - ∑_{d < M} ∑_{j ≤ d} F j (d - j))
  --   + (∑_{d < M} ∑_{j ≤ d} F j (d - j) - S)
  have h1 : coeffAbs p k (∑ j ∈ J.attach, (G j.1 - ∑ n ∈ Finset.range (K j.1 j.2), F j.1 n)) < ε := by
    by_cases hempty : J.attach.Nonempty
    · obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image J.attach
        (fun j => coeffAbs p k (G j.1 - ∑ n ∈ Finset.range (K j.1 j.2), F j.1 n)) hempty
      refine lt_of_le_of_lt
        (coeffAbs_sum_le p k _ _ (coeffAbs_nonneg p k _) (fun j hj => hmax j hj)) ?_
      rw [← coeffAbs_neg, neg_sub]
      exact hKapprox j₀.1 j₀.2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty, coeffAbs_zero]
      exact hε
  have h3 : coeffAbs p k (∑ d ∈ Finset.range M, ∑ j ∈ Finset.range (d + 1), F j (d - j) - S) < ε := by
    apply hD₀
    intro d hd
    rw [Finset.mem_range]
    exact lt_of_le_of_lt (Finset.le_sup (f := id) hd) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  -- Now compare the two finite double sums:
  -- A = {(j, n) | j ∈ J, n < K j}, B = {(j, n) | j + n < M}
  -- Note B ⊆ A because if j + n < M then j < M (so j ∈ J) and n < M ≤ K j!
  let A : Finset (ℕ × ℕ) := J.attach.biUnion (fun j => (Finset.range (K j.1 j.2)).map
    ⟨fun n => (j.1, n), fun _ _ h => (Prod.mk.inj h).2⟩)
  let B : Finset (ℕ × ℕ) := (Finset.range M).biUnion (fun d => (Finset.range (d + 1)).map
    ⟨fun j => (j, d - j), fun _ _ h => (Prod.mk.inj h).1⟩)
  have hBA : B ⊆ A := by
    intro ⟨j, n⟩ hjn
    simp only [B, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk,
      Prod.mk.injEq] at hjn
    obtain ⟨d, hdM, j', hj'd, rfl, rfl⟩ := hjn
    have hjM : j < M := by omega
    have hjJ : j ∈ J := hJ (Finset.mem_range.mpr hjM)
    simp only [A, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_map,
      Finset.mem_range, Function.Embedding.coeFn_mk]
    refine ⟨⟨j, hjJ⟩, d - j, by dsimp only; have := hKM j hjJ; omega, rfl⟩
  have hsumA : ∑ j ∈ J.attach, ∑ n ∈ Finset.range (K j.1 j.2), F j.1 n =
      ∑ x ∈ A, F x.1 x.2 := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_map]
      rfl
    · intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hzx hzy
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hzx hzy
      obtain ⟨_, _, rfl⟩ := hzx
      obtain ⟨_, _, h2⟩ := hzy
      exact hxy (Subtype.ext (Prod.mk.inj h2).1.symm)
  have hsumB : ∑ d ∈ Finset.range M, ∑ j ∈ Finset.range (d + 1), F j (d - j) =
      ∑ x ∈ B, F x.1 x.2 := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.sum_map]
      rfl
    · intro d₁ _ d₂ _ hd
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk] at hz1 hz2
      obtain ⟨j₁, hj₁, rfl⟩ := hz1
      obtain ⟨j₂, hj₂, h2⟩ := hz2
      have h1 := (Prod.mk.inj h2).1
      have h2' := (Prod.mk.inj h2).2
      omega
  have h2 : coeffAbs p k (∑ x ∈ A \ B, F x.1 x.2) < ε := by
    have hlt : ∀ x ∈ A \ B, coeffAbs p k (F x.1 x.2) < ε := by
      intro ⟨j, n⟩ hx
      have hnotB : (j, n) ∉ B := (Finset.mem_sdiff.mp hx).2
      have hgeM : M ≤ j + n := by
        by_contra hltM
        push Not at hltM
        apply hnotB
        simp only [B, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        exact ⟨j + n, hltM, j, by omega, Prod.ext rfl (Nat.add_sub_cancel_left j n)⟩
      exact hM₁ j n (le_trans (le_max_left _ _) hgeM)
    by_cases hempty : (A \ B).Nonempty
    · obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image (A \ B) (fun x => coeffAbs p k (F x.1 x.2)) hempty
      exact lt_of_le_of_lt
        (coeffAbs_sum_le p k _ _ (coeffAbs_nonneg p k _) (fun x hx => hmax x hx))
        (hlt x₀ hx₀)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty, coeffAbs_zero]
      exact hε
  have htotal : ∑ j ∈ J, G j - S =
      (∑ j ∈ J.attach, (G j.1 - ∑ n ∈ Finset.range (K j.1 j.2), F j.1 n)) +
      ((∑ x ∈ A \ B, F x.1 x.2) +
       (∑ d ∈ Finset.range M, ∑ j ∈ Finset.range (d + 1), F j (d - j) - S)) := by
    have hJG : ∑ j ∈ J, G j = ∑ j ∈ J.attach, G j.1 := by
      rw [Finset.sum_attach]
    rw [hJG, Finset.sum_sub_distrib, hsumA, hsumB, ← Finset.sum_sdiff hBA]
    ring
  rw [htotal]
  exact (coeffAbs_add_le_max p k _ _).trans_lt (max_lt h1
    ((coeffAbs_add_le_max p k _ _).trans_lt (max_lt h2 h3)))

end Completeness

section EisensteinAndLambda

variable (p : ℕ) [hp : Fact (Nat.Prime p)] (k : Type*) [Field k]
  [CharP k p] [PerfectRing k p]

noncomputable def phiPoly (P : Polynomial (Coeff p k)) : Polynomial (Coeff p k) :=
  (P.map (WittVector.FractionRing.frobeniusRingHom p k)).comp (Polynomial.X ^ p)

lemma phiPoly_one : phiPoly p k 1 = 1 := by
  simp [phiPoly]

lemma phiPoly_mul (A B : Polynomial (Coeff p k)) :
    phiPoly p k (A * B) = phiPoly p k A * phiPoly p k B := by
  simp [phiPoly, Polynomial.mul_comp]

lemma phiPoly_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Coeff p k)) :
    phiPoly p k (∏ i ∈ s, f i) = ∏ i ∈ s, phiPoly p k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phiPoly_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, phiPoly_mul, ih]

lemma phiPoly_coeff (P : Polynomial (Coeff p k)) (m : ℕ) :
    (phiPoly p k P).coeff m =
      if p ∣ m then WittVector.FractionRing.frobeniusRingHom p k (P.coeff (m / p)) else 0 := by
  rw [phiPoly]
  have hcomp : ∀ Q : Polynomial (Coeff p k),
      (Q.comp (Polynomial.X ^ p)).coeff m = if p ∣ m then Q.coeff (m / p) else 0 := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add f g ihf ihg =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, ihf, ihg, Polynomial.coeff_add]
      split_ifs <;> simp
    | monomial n a =>
      rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_monomial]
      by_cases hdiv : p ∣ m
      · rw [if_pos hdiv]
        obtain ⟨q, rfl⟩ := hdiv
        rw [Nat.mul_div_cancel_left q hp.out.pos]
        by_cases hnq : n = q
        · subst hnq; rw [if_pos rfl, if_pos rfl, mul_one]
        · have hne : p * q ≠ p * n := fun h => hnq (Nat.eq_of_mul_eq_mul_left hp.out.pos h).symm
          rw [if_neg hne, if_neg hnq, mul_zero]
      · rw [if_neg hdiv]
        have hne : m ≠ p * n := fun h => hdiv ⟨n, h⟩
        rw [if_neg hne, mul_zero]
  rw [hcomp (P.map (WittVector.FractionRing.frobeniusRingHom p k))]
  split_ifs with h
  · rw [Polynomial.coeff_map]
  · rfl

lemma iterate_phiPoly_coeff (j : ℕ) (P : Polynomial (Coeff p k)) (m : ℕ) :
    ((phiPoly p k)^[j] P).coeff m =
      if p ^ j ∣ m then
        (WittVector.FractionRing.frobeniusRingHom p k)^[j] (P.coeff (m / p ^ j))
      else 0 := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', phiPoly_coeff]
    split_ifs with h1 h2 h3
    · rw [ih (m / p)]
      have hdiv : p ^ j ∣ m / p := by
        obtain ⟨c, rfl⟩ := h2
        rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.out.pos]
        exact dvd_mul_right _ _
      simp only [hdiv, ↓reduceIte, Nat.div_div_eq_div_mul, ← pow_succ',
        Function.iterate_succ_apply']
    · rw [ih (m / p)]
      have hndiv : ¬ p ^ j ∣ m / p := by
        intro h
        apply h2
        obtain ⟨c, hc⟩ := h
        obtain ⟨d, rfl⟩ := h1
        rw [Nat.mul_div_cancel_left _ hp.out.pos] at hc
        rw [hc, pow_succ', ← mul_assoc]
        exact dvd_mul_right _ _
      simp [hndiv]
    · exfalso
      exact h1 (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero j)) h3)
    · rfl

lemma iterate_phiPoly_coeff_zero (j : ℕ) (P : Polynomial (Coeff p k)) (hP0 : P.coeff 0 = 1) :
    ((phiPoly p k)^[j] P).coeff 0 = 1 := by
  rw [iterate_phiPoly_coeff]
  simp only [dvd_zero, ↓reduceIte, Nat.zero_div, hP0]
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, map_one]

lemma iterate_phiPoly_natDegree (j : ℕ) (P : Polynomial (Coeff p k)) :
    ((phiPoly p k)^[j] P).natDegree = P.natDegree * p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', phiPoly, Polynomial.natDegree_comp,
      Polynomial.natDegree_X_pow, Polynomial.natDegree_map_eq_of_injective
        (WittVector.FractionRing.frobeniusRingHom p k).injective, ih, pow_succ, mul_assoc]

lemma normalizedE_props (E : Polynomial (WittVector p k)) (hMonic : E.Monic)
    (hdeg : 0 < E.natDegree)
    (hEis : E.IsEisensteinAt (Ideal.span ({(p : WittVector p k)} : Set (WittVector p k)))) :
    let Q := normalizedE p k E
    Q.coeff 0 = 1 ∧
    Q.natDegree = E.natDegree ∧
    (∀ m < E.natDegree, coeffAbs p k (Q.coeff m) ≤ 1) ∧
    coeffAbs p k (Q.coeff E.natDegree) = (p : ℝ) := by
  dsimp only
  set P := E.map (algebraMap (WittVector p k) (Coeff p k))
  have hE0_mem : E.coeff 0 ∈ Ideal.span ({(p : WittVector p k)} : Set (WittVector p k)) :=
    hEis.mem hdeg
  have hE0_not_sq : E.coeff 0 ∉ Ideal.span ({(p : WittVector p k)} : Set (WittVector p k)) ^ 2 :=
    hEis.notMem
  have hP0_abs : coeffAbs p k (P.coeff 0) = (p : ℝ)⁻¹ := by
    rw [Polynomial.coeff_map]
    exact coeffAbs_algebraMap_eq_p_inv_of_mem_span_p_not_sq p k hE0_mem hE0_not_sq
  have hP0_ne : P.coeff 0 ≠ 0 := by
    rw [← coeffAbs_pos_iff p k, hP0_abs]
    exact inv_pos.mpr (p_pos p)
  have hQ_coeff : ∀ m, (normalizedE p k E).coeff m = (P.coeff 0)⁻¹ * P.coeff m := by
    intro m
    simp [normalizedE, P]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hQ_coeff 0, inv_mul_cancel₀ hP0_ne]
  · rw [normalizedE]
    have hinj := IsFractionRing.injective (WittVector p k) (Coeff p k)
    have hP_deg : P.natDegree = E.natDegree := Polynomial.natDegree_map_eq_of_injective hinj E
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hP0_ne), hP_deg]
  · intro m hm
    rw [hQ_coeff m, coeffAbs_mul, coeffAbs_inv, hP0_abs, inv_inv, Polynomial.coeff_map]
    have hm_mem : E.coeff m ∈ Ideal.span ({(p : WittVector p k)} : Set (WittVector p k)) :=
      hEis.coeff_mem hm.ne
    have hle := coeffAbs_algebraMap_le_p_inv_of_mem_span_p p k hm_mem
    have h1 := mul_le_mul_of_nonneg_left hle (p_pos p).le
    rwa [mul_inv_cancel₀ (p_ne_zero_real p)] at h1
  · rw [hQ_coeff E.natDegree, coeffAbs_mul, coeffAbs_inv, hP0_abs, inv_inv, Polynomial.coeff_map]
    have hlead : E.coeff E.natDegree = 1 := hMonic.coeff_natDegree
    rw [hlead, map_one, coeffAbs_one, mul_one]

/-- Polynomial Gauss-norm bound at radius `ρ`. -/
def PolyBound (A : Polynomial (Coeff p k)) (ρ C : ℝ) : Prop :=
  ∀ m : ℕ, coeffAbs p k (A.coeff m) * ρ ^ m ≤ C

lemma polyBound_one {ρ : ℝ} (hρ : 0 ≤ ρ) : PolyBound p k 1 ρ 1 := by
  intro m
  rcases m with _ | m
  · simp [coeffAbs_one]
  · rw [Polynomial.coeff_one, if_neg (Nat.succ_ne_zero m), coeffAbs_zero, zero_mul]
    exact zero_le_one

lemma polyBound_mul {A B : Polynomial (Coeff p k)} {ρ C₁ C₂ : ℝ} (hρ : 0 ≤ ρ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hA : PolyBound p k A ρ C₁) (hB : PolyBound p k B ρ C₂) :
    PolyBound p k (A * B) ρ (C₁ * C₂) := by
  intro m
  rw [Polynomial.coeff_mul]
  by_cases hρ0 : ρ = 0
  · subst hρ0
    rcases m with _ | m
    · have h0 : Finset.HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} := by
        ext ⟨a, b⟩; simp
      rw [h0, Finset.sum_singleton, pow_zero, mul_one, coeffAbs_mul]
      exact mul_le_mul (by simpa using hA 0) (by simpa using hB 0)
        (coeffAbs_nonneg p k _) hC₁
    · simp [mul_nonneg hC₁ hC₂]
  have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
  have hsum : coeffAbs p k (∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, A.coeff x.1 * B.coeff x.2) ≤
      (C₁ * C₂) / ρ ^ m := by
    refine coeffAbs_sum_le p k _ _ (div_nonneg (mul_nonneg hC₁ hC₂) (pow_nonneg hρ m)) ?_
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeffAbs_mul, le_div_iff₀ (pow_pos hρ_pos m), ← hx, pow_add]
    have h1 : coeffAbs p k (A.coeff x.1) * coeffAbs p k (B.coeff x.2) * (ρ ^ x.1 * ρ ^ x.2) =
        (coeffAbs p k (A.coeff x.1) * ρ ^ x.1) * (coeffAbs p k (B.coeff x.2) * ρ ^ x.2) := by
      ring
    rw [h1]
    exact mul_le_mul (hA x.1) (hB x.2) (mul_nonneg (coeffAbs_nonneg p k _) (pow_nonneg hρ _)) hC₁
  exact (mul_le_mul_of_nonneg_right hsum (pow_nonneg hρ m)).trans_eq
    (div_mul_cancel₀ _ (pow_pos hρ_pos m).ne')

lemma polyBound_prod {ι : Type*} (s : Finset ι) (F : ι → Polynomial (Coeff p k))
    (C : ι → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hC : ∀ i ∈ s, 0 ≤ C i) (hF : ∀ i ∈ s, PolyBound p k (F i) ρ (C i)) :
    PolyBound p k (∏ i ∈ s, F i) ρ (∏ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyBound_one p k hρ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact polyBound_mul p k hρ (hC a (Finset.mem_insert_self a s))
      (Finset.prod_nonneg (fun i hi => hC i (Finset.mem_insert_of_mem hi)))
      (hF a (Finset.mem_insert_self a s))
      (ih (fun i hi => hC i (Finset.mem_insert_of_mem hi))
          (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

lemma polyBound_iterate_phiPoly_Q (E : Polynomial (WittVector p k)) (hMonic : E.Monic)
    (hdeg : 0 < E.natDegree)
    (hEis : E.IsEisensteinAt (Ideal.span ({(p : WittVector p k)} : Set (WittVector p k))))
    (j : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    PolyBound p k ((phiPoly p k)^[j] (normalizedE p k E)) ρ
      (max 1 ((p : ℝ) * ρ ^ (E.natDegree * p ^ j))) := by
  obtain ⟨hQ0, hQdeg, hQlt, hQtop⟩ := normalizedE_props p k E hMonic hdeg hEis
  intro m
  rw [iterate_phiPoly_coeff]
  split_ifs with hdiv
  · rw [coeffAbs_iterate_frobenius]
    set q := m / p ^ j
    have hm : m = q * p ^ j := (Nat.div_mul_cancel hdiv).symm
    rcases lt_trichotomy q E.natDegree with hlt | heq | hgt
    · have h1 : coeffAbs p k ((normalizedE p k E).coeff q) * ρ ^ m ≤ 1 * 1 :=
        mul_le_mul (hQlt q hlt) (pow_le_one₀ hρ0 hρ1) (pow_nonneg hρ0 m) zero_le_one
      rw [mul_one] at h1
      exact h1.trans (le_max_left _ _)
    · rw [heq, hQtop, hm, heq]
      exact le_max_right _ _
    · have h0 : (normalizedE p k E).coeff q = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQdeg]; exact hgt)
      rw [h0, coeffAbs_zero, zero_mul]
      exact le_trans zero_le_one (le_max_left _ _)
  · rw [coeffAbs_zero, zero_mul]
    exact le_trans zero_le_one (le_max_left _ _)

noncomputable def prodPhiQ (Q : Polynomial (Coeff p k)) (n : ℕ) : Polynomial (Coeff p k) :=
  ∏ j ∈ Finset.range n, (phiPoly p k)^[j] Q

lemma prodPhiQ_zero (Q : Polynomial (Coeff p k)) : prodPhiQ p k Q 0 = 1 := by
  simp [prodPhiQ]

lemma prodPhiQ_succ (Q : Polynomial (Coeff p k)) (n : ℕ) :
    prodPhiQ p k Q (n + 1) = Q * phiPoly p k (prodPhiQ p k Q n) := by
  rw [prodPhiQ, Finset.prod_range_succ', Function.iterate_zero_apply, mul_comm]
  congr 1
  rw [prodPhiQ, phiPoly_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Function.iterate_succ_apply']

lemma polyBound_prodPhiQ_uniform (E : Polynomial (WittVector p k)) (hMonic : E.Monic)
    (hdeg : 0 < E.natDegree)
    (hEis : E.IsEisensteinAt (Ideal.span ({(p : WittVector p k)} : Set (WittVector p k))))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, PolyBound p k (prodPhiQ p k (normalizedE p k E) n) ρ C := by
  -- Find J such that for all j ≥ J, p * ρ^(e * p^j) ≤ 1
  have htend : Tendsto (fun j : ℕ => (p : ℝ) * ρ ^ (E.natDegree * p ^ j)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => ρ ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
    have h2 : Tendsto (fun j : ℕ => (p : ℝ) * ρ ^ j) atTop (𝓝 0) := by
      simpa using h1.const_mul (p : ℝ)
    refine squeeze_zero (fun j => mul_nonneg (p_pos p).le (pow_nonneg hρ0.le _)) (fun j => ?_) h2
    refine mul_le_mul_of_nonneg_left ?_ (p_pos p).le
    apply pow_le_pow_of_le_one hρ0.le hρ1.le
    have hpj : j ≤ p ^ j := Nat.le_of_lt (Nat.lt_pow_self hp.out.one_lt)
    exact le_trans hpj (Nat.le_mul_of_pos_left _ hdeg)
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
  let C : ℝ := ∏ j ∈ Finset.range J, max 1 ((p : ℝ) * ρ ^ (E.natDegree * p ^ j))
  refine ⟨C, Finset.prod_pos (fun j _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _)), fun n => ?_⟩
  have hb := polyBound_prod p k (Finset.range n) (fun j => (phiPoly p k)^[j] (normalizedE p k E))
    (fun j => max 1 ((p : ℝ) * ρ ^ (E.natDegree * p ^ j))) hρ0.le
    (fun j _ => le_trans zero_le_one (le_max_left _ _))
    (fun j _ => polyBound_iterate_phiPoly_Q p k E hMonic hdeg hEis j hρ0.le hρ1.le)
  intro m
  refine (hb m).trans ?_
  by_cases hnJ : n ≤ J
  · have hsplit : C = (∏ j ∈ Finset.range n, max 1 ((p : ℝ) * ρ ^ (E.natDegree * p ^ j))) *
        ∏ j ∈ Finset.Ico n J, max 1 ((p : ℝ) * ρ ^ (E.natDegree * p ^ j)) := by
      dsimp only [C]
      rw [← Finset.prod_range_mul_prod_Ico _ hnJ]
    rw [hsplit]
    exact le_mul_of_one_le_right
      (Finset.prod_nonneg (fun j _ => le_trans zero_le_one (le_max_left _ _)))
      (Finset.one_le_prod (fun j _ => le_max_left _ _))
  · push Not at hnJ
    have hsplit : ∏ j ∈ Finset.range n, max 1 ((p : ℝ) * ρ ^ (E.natDegree * p ^ j)) =
        C * ∏ j ∈ Finset.Ico J n, max 1 ((p : ℝ) * ρ ^ (E.natDegree * p ^ j)) := by
      dsimp only [C]
      rw [← Finset.prod_range_mul_prod_Ico _ hnJ.le]
    rw [hsplit]
    have hone : ∏ j ∈ Finset.Ico J n, max 1 ((p : ℝ) * ρ ^ (E.natDegree * p ^ j)) = 1 := by
      refine Finset.prod_eq_one (fun j hj => ?_)
      have hge := (Finset.mem_Ico.mp hj).1
      have hlt := hJ j hge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (p_pos p).le (pow_nonneg hρ0.le _))] at hlt
      exact max_eq_left hlt.le
    rw [hone, mul_one]

end EisensteinAndLambda

section PolyCoeffAux

variable (p : ℕ) [hp : Fact (Nat.Prime p)] (k : Type*) [Field k]

lemma coeff_mul_one_add_high (A B : Polynomial (Coeff p k)) (n : ℕ)
    (hB0 : B.coeff 0 = 1) (hBhigh : ∀ m, 0 < m → m ≤ n → B.coeff m = 0) :
    (A * B).coeff n = A.coeff n := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (n, 0)]
  · simp [hB0]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hx2 : 0 < x.2 := by
      by_contra h0
      have hx20 : x.2 = 0 := by omega
      have hx1n : x.1 = n := by omega
      exact hne (Prod.ext hx1n hx20)
    rw [hBhigh x.2 hx2 (by omega), mul_zero]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero n)) h

end PolyCoeffAux

section EisensteinAndLambda2

variable (p : ℕ) [hp : Fact (Nat.Prime p)] (k : Type*) [Field k]
  [CharP k p] [PerfectRing k p]

lemma prodPhiQ_coeff_eq_lambdaCoeff (Q : Polynomial (Coeff p k)) (hQ0 : Q.coeff 0 = 1)
    {m n : ℕ} (hnm : n < m) :
    (prodPhiQ p k Q m).coeff n = lambdaCoeff p k Q n := by
  induction m, hnm using Nat.le_induction with
  | base =>
    rfl
  | succ m hnm ih =>
    rw [prodPhiQ, Finset.prod_range_succ, ← prodPhiQ]
    rw [coeff_mul_one_add_high p k _ _ n (iterate_phiPoly_coeff_zero p k m Q hQ0)]
    · exact ih
    · intro d hd0 hdn
      rw [iterate_phiPoly_coeff]
      have hndiv : ¬ p ^ m ∣ d := by
        intro hdiv
        have hle := Nat.le_of_dvd hd0 hdiv
        have hpm : m < p ^ m := Nat.lt_pow_self hp.out.one_lt
        omega
      simp [hndiv]

noncomputable def lambdaTail (Q : Polynomial (Coeff p k)) (N n : ℕ) : Coeff p k :=
  (∏ j ∈ Finset.Ico N (N + n + 1), (phiPoly p k)^[j] Q).coeff n

lemma lambdaTail_zero (Q : Polynomial (Coeff p k)) (hQ0 : Q.coeff 0 = 1) (N : ℕ) :
    lambdaTail p k Q N 0 = 1 := by
  rw [lambdaTail]
  have h0 : Finset.Ico N (N + 0 + 1) = {N} := by
    ext x; simp
  rw [h0, Finset.prod_singleton]
  exact iterate_phiPoly_coeff_zero p k N Q hQ0

lemma lambdaCoeff_eq_conv_prodPhiQ_lambdaTail (Q : Polynomial (Coeff p k))
    (hQ0 : Q.coeff 0 = 1) (N n : ℕ) :
    lambdaCoeff p k Q n =
      ∑ a ∈ Finset.range (n + 1), (prodPhiQ p k Q N).coeff a * lambdaTail p k Q N (n - a) := by
  have h1 : lambdaCoeff p k Q n = (prodPhiQ p k Q (N + n + 1)).coeff n :=
    (prodPhiQ_coeff_eq_lambdaCoeff p k Q hQ0 (by omega)).symm
  rw [h1, prodPhiQ, ← Finset.prod_range_mul_prod_Ico _ (by omega : N ≤ N + n + 1),
    ← prodPhiQ, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  congr 1
  -- Show (∏ j ∈ Ico N (N + n + 1), ...).coeff (n - a) = lambdaTail Q N (n - a)
  set b := n - a
  have hba : N + b + 1 ≤ N + n + 1 := by omega
  have hsplit : ∏ j ∈ Finset.Ico N (N + n + 1), (phiPoly p k)^[j] Q =
      (∏ j ∈ Finset.Ico N (N + b + 1), (phiPoly p k)^[j] Q) *
      (∏ j ∈ Finset.Ico (N + b + 1) (N + n + 1), (phiPoly p k)^[j] Q) := by
    rw [Finset.prod_Ico_consecutive _ (by omega) hba]
  rw [hsplit]
  -- Each factor in Ico (N + b + 1) (N + n + 1) has coeff 0 = 1 and coeff d = 0 for 0 < d ≤ b
  generalize hk : N + n + 1 = M at hba ⊢
  clear hk h1
  induction M, hba using Nat.le_induction with
  | base =>
    simp [lambdaTail]
  | succ M hba ih =>
    rw [Finset.prod_Ico_succ_top hba, ← mul_assoc]
    rw [coeff_mul_one_add_high p k _ _ b (iterate_phiPoly_coeff_zero p k M Q hQ0)]
    · exact ih
    · intro d hd0 hdb
      rw [iterate_phiPoly_coeff]
      have hndiv : ¬ p ^ M ∣ d := by
        intro hdiv
        have hle := Nat.le_of_dvd hd0 hdiv
        have hpM : M < p ^ M := Nat.lt_pow_self hp.out.one_lt
        omega
      simp [hndiv]

lemma lambdaCoeff_bound (E : Polynomial (WittVector p k)) (hMonic : E.Monic)
    (hdeg : 0 < E.natDegree)
    (hEis : E.IsEisensteinAt (Ideal.span ({(p : WittVector p k)} : Set (WittVector p k))))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, coeffAbs p k (lambdaCoeff p k (normalizedE p k E) n) * ρ ^ n ≤ C := by
  obtain ⟨C, hC, hbound⟩ := polyBound_prodPhiQ_uniform p k E hMonic hdeg hEis hρ0 hρ1
  exact ⟨C, hC, fun n => hbound (n + 1) n⟩

lemma lambdaTail_bound_one (E : Polynomial (WittVector p k)) (hMonic : E.Monic)
    (hdeg : 0 < E.natDegree)
    (hEis : E.IsEisensteinAt (Ideal.span ({(p : WittVector p k)} : Set (WittVector p k))))
    (N : ℕ) {r'' : ℝ} (hr''_pos : 0 < r'')
    (hr'' : 1 / ((E.natDegree : ℝ) * (p : ℝ) ^ N) < r'') :
    ∀ n : ℕ,
      coeffAbs p k (lambdaTail p k (normalizedE p k E) N n) *
        (Real.rpow (p : ℝ) (-r'')) ^ n ≤ 1 := by
  set ρ'' := Real.rpow (p : ℝ) (-r'')
  have hρ0 : 0 < ρ'' := Real.rpow_pos_of_pos (p_pos p) _
  have hρ1 : ρ'' ≤ 1 := by
    have : Real.rpow (p : ℝ) (-r'') ≤ Real.rpow (p : ℝ) 0 :=
      Real.rpow_le_rpow_of_exponent_le (one_lt_p p).le (by linarith)
    exact this.trans_eq (Real.rpow_zero _)
  have hfactor : ∀ j, N ≤ j →
      PolyBound p k ((phiPoly p k)^[j] (normalizedE p k E)) ρ'' 1 := by
    intro j hj
    have hb := polyBound_iterate_phiPoly_Q p k E hMonic hdeg hEis j hρ0.le hρ1
    have hle1 : (p : ℝ) * ρ'' ^ (E.natDegree * p ^ j) ≤ 1 := by
      have hexp : (p : ℝ) * ρ'' ^ (E.natDegree * p ^ j) =
          Real.rpow (p : ℝ) (1 - r'' * ((E.natDegree : ℝ) * (p : ℝ) ^ j)) := by
        change (p : ℝ) * (((p : ℝ) ^ (-r'')) ^ (E.natDegree * p ^ j)) =
          (p : ℝ) ^ (1 - r'' * ((E.natDegree : ℝ) * (p : ℝ) ^ j))
        rw [← Real.rpow_natCast, ← Real.rpow_mul (p_pos p).le]
        conv_lhs => arg 1; rw [← Real.rpow_one (p : ℝ)]
        rw [← Real.rpow_add (p_pos p)]
        congr 1
        push_cast
        ring
      rw [hexp]
      have hneg : 1 - r'' * ((E.natDegree : ℝ) * (p : ℝ) ^ j) ≤ 0 := by
        have hpos_epN : (0 : ℝ) < (E.natDegree : ℝ) * (p : ℝ) ^ N :=
          mul_pos (Nat.cast_pos.mpr hdeg) (pow_pos (p_pos p) N)
        have h1 : 1 < r'' * ((E.natDegree : ℝ) * (p : ℝ) ^ N) := by
          rwa [div_lt_iff₀ hpos_epN] at hr''
        have h2 : (E.natDegree : ℝ) * (p : ℝ) ^ N ≤ (E.natDegree : ℝ) * (p : ℝ) ^ j := by
          gcongr
          exact (one_lt_p p).le
        have h3 : 1 < r'' * ((E.natDegree : ℝ) * (p : ℝ) ^ j) :=
          lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left h2 hr''_pos.le)
        linarith
      exact (Real.rpow_le_rpow_of_exponent_le (one_lt_p p).le hneg).trans_eq (Real.rpow_zero _)
    intro m
    exact (hb m).trans (max_le le_rfl hle1)
  intro n
  have hb := polyBound_prod p k (Finset.Ico N (N + n + 1))
    (fun j => (phiPoly p k)^[j] (normalizedE p k E)) (fun _ => 1) hρ0.le
    (fun _ _ => zero_le_one)
    (fun j hj => hfactor j (Finset.mem_Ico.mp hj).1)
  simpa [lambdaTail] using hb n

/-- Formal power series inverse of `lambdaTail p k Q N`. -/
noncomputable def muTail (Q : Polynomial (Coeff p k)) (N : ℕ) (n : ℕ) : Coeff p k :=
  WellFounded.fix Nat.lt_wfRel.wf (fun m rec =>
    match m with
    | 0 => 1
    | m' + 1 =>
      -(∑ j ∈ (Finset.range (m' + 1)).attach,
        lambdaTail p k Q N (m' + 1 - j.1) * rec j.1 (Finset.mem_range.mp j.2))) n

lemma muTail_zero (Q : Polynomial (Coeff p k)) (N : ℕ) :
    muTail p k Q N 0 = 1 := by
  rw [muTail, WellFounded.fix_eq]

lemma muTail_succ (Q : Polynomial (Coeff p k)) (N n : ℕ) :
    muTail p k Q N (n + 1) =
      -(∑ j ∈ Finset.range (n + 1),
        lambdaTail p k Q N (n + 1 - j) * muTail p k Q N j) := by
  conv_lhs => rw [muTail, WellFounded.fix_eq]
  dsimp only
  congr 1
  exact Finset.sum_attach (Finset.range (n + 1))
    (fun j => lambdaTail p k Q N (n + 1 - j) * muTail p k Q N j)

lemma muTail_conv_lambdaTail (Q : Polynomial (Coeff p k)) (hQ0 : Q.coeff 0 = 1) (N d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), lambdaTail p k Q N j * muTail p k Q N (d - j) =
      if d = 0 then 1 else 0 := by
  rcases d with _ | d
  · simp [lambdaTail_zero p k Q hQ0 N, muTail_zero]
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, lambdaTail_zero p k Q hQ0 N, one_mul]
    rw [muTail_succ]
    have hsum_eq : ∑ j ∈ Finset.range (d + 1),
        lambdaTail p k Q N (j + 1) * muTail p k Q N (d + 1 - (j + 1)) =
        ∑ m ∈ Finset.range (d + 1),
        lambdaTail p k Q N (d + 1 - m) * muTail p k Q N m := by
      rw [← Finset.sum_range_reflect (fun m => lambdaTail p k Q N (d + 1 - m) * muTail p k Q N m) (d + 1)]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' : j < d + 1 := Finset.mem_range.mp hj
      have h1 : d + 1 - (d + 1 - 1 - j) = j + 1 := by omega
      have h2 : d + 1 - (j + 1) = d + 1 - 1 - j := by omega
      rw [h1, h2]
    rw [hsum_eq, add_neg_cancel]

lemma muTail_bound_one (Q : Polynomial (Coeff p k)) (N : ℕ) {ρ'' : ℝ} (hρ0 : 0 < ρ'')
    (hlam : ∀ n : ℕ, coeffAbs p k (lambdaTail p k Q N n) * ρ'' ^ n ≤ 1) :
    ∀ n : ℕ, coeffAbs p k (muTail p k Q N n) * ρ'' ^ n ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simp [muTail_zero, coeffAbs_one]
    · rw [muTail_succ, coeffAbs_neg]
      have hsum : coeffAbs p k (∑ j ∈ Finset.range (n + 1),
          lambdaTail p k Q N (n + 1 - j) * muTail p k Q N j) ≤ (ρ'' ^ (n + 1))⁻¹ := by
        refine coeffAbs_sum_le p k _ _ (inv_nonneg.mpr (pow_pos hρ0 _).le) ?_
        intro j hj
        have hj' : j < n + 1 := Finset.mem_range.mp hj
        have hmul_le : coeffAbs p k (lambdaTail p k Q N (n + 1 - j) * muTail p k Q N j) *
            ρ'' ^ (n + 1) ≤ 1 := by
          rw [coeffAbs_mul]
          have hpow : ρ'' ^ (n + 1) = ρ'' ^ (n + 1 - j) * ρ'' ^ j := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hpow]
          have hrearr : coeffAbs p k (lambdaTail p k Q N (n + 1 - j)) *
              coeffAbs p k (muTail p k Q N j) * (ρ'' ^ (n + 1 - j) * ρ'' ^ j) =
              (coeffAbs p k (lambdaTail p k Q N (n + 1 - j)) * ρ'' ^ (n + 1 - j)) *
              (coeffAbs p k (muTail p k Q N j) * ρ'' ^ j) := by
            ring
          rw [hrearr]
          exact mul_le_one₀ (hlam (n + 1 - j))
            (mul_nonneg (coeffAbs_nonneg p k _) (pow_nonneg hρ0.le _))
            (ih j hj')
        exact (le_div_iff₀ (pow_pos hρ0 _)).mpr hmul_le |>.trans_eq (one_div _)
      exact (mul_le_mul_of_nonneg_right hsum (pow_nonneg hρ0.le _)).trans_eq
        (inv_mul_cancel₀ (pow_pos hρ0 _).ne')

end EisensteinAndLambda2

section NegativePartAux

variable (p : ℕ) [hp : Fact (Nat.Prime p)] (k : Type*) [Field k] [CharP k p]

/-- Recursive inverse in negative powers of `u` of a polynomial `A` of degree `d > 0` with `A.coeff d ≠ 0`. -/
noncomputable def invPolyNegAux (A : Polynomial (Coeff p k)) (d : ℕ) (n : ℕ) : Coeff p k :=
  WellFounded.fix Nat.lt_wfRel.wf (fun m rec =>
    match m with
    | 0 => (A.coeff d)⁻¹
    | m' + 1 =>
      -(A.coeff d)⁻¹ *
        ∑ s ∈ (Finset.Icc 1 (min d (m' + 1))).attach,
          A.coeff (d - s.1) * rec (m' + 1 - s.1) (by
            have hs := Finset.mem_Icc.mp s.2
            exact Nat.sub_lt (Nat.succ_pos m') hs.1)) n

lemma invPolyNegAux_zero (A : Polynomial (Coeff p k)) (d : ℕ) :
    invPolyNegAux p k A d 0 = (A.coeff d)⁻¹ := by
  rw [invPolyNegAux, WellFounded.fix_eq]

lemma invPolyNegAux_succ (A : Polynomial (Coeff p k)) (d n : ℕ) :
    invPolyNegAux p k A d (n + 1) =
      -(A.coeff d)⁻¹ *
        ∑ s ∈ Finset.Icc 1 (min d (n + 1)),
          A.coeff (d - s) * invPolyNegAux p k A d (n + 1 - s) := by
  conv_lhs => rw [invPolyNegAux, WellFounded.fix_eq]
  dsimp only
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 (min d (n + 1)))
    (fun s => A.coeff (d - s) * invPolyNegAux p k A d (n + 1 - s))

noncomputable def invPolyNeg (A : Polynomial (Coeff p k)) (d : ℕ) (i : ℤ) : Coeff p k :=
  if i ≤ -(d : ℤ) then invPolyNegAux p k A d ((-i - (d : ℤ)).toNat) else 0

lemma invPolyNeg_eq_zero_of_gt (A : Polynomial (Coeff p k)) (d : ℕ) {i : ℤ} (hi : -(d : ℤ) < i) :
    invPolyNeg p k A d i = 0 := by
  rw [invPolyNeg, if_neg (not_le.mpr hi)]

lemma invPolyNeg_conv_eq_delta (A : Polynomial (Coeff p k)) {d : ℕ}
    (_hd : 0 < d) (hAd : A.coeff d ≠ 0) (m : ℤ) :
    ∑ a ∈ Finset.range (d + 1), A.coeff a * invPolyNeg p k A d (m - (a : ℤ)) =
      if m = 0 then 1 else 0 := by
  by_cases hm_pos : 0 < m
  · rw [if_neg hm_pos.ne']
    refine Finset.sum_eq_zero (fun a ha => ?_)
    have ha_le : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [invPolyNeg_eq_zero_of_gt p k A d (by omega), mul_zero]
  by_cases hm0 : m = 0
  · subst hm0
    rw [if_pos rfl, Finset.sum_eq_single d]
    · simp only [zero_sub, invPolyNeg, le_refl, ↓reduceIte, neg_neg, sub_self, Int.toNat_zero,
        invPolyNegAux_zero]
      exact mul_inv_cancel₀ hAd
    · intro a ha hne
      have ha_lt : a < d := by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        omega
      rw [invPolyNeg_eq_zero_of_gt p k A d (by omega), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h
  · rw [if_neg hm0]
    have hm_neg : m < 0 := by omega
    set n : ℕ := (-m).toNat
    have hn_pos : 0 < n := by omega
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have hm_eq : m = -((n' + 1 : ℕ) : ℤ) := by omega
    rw [Finset.sum_range_succ]
    have htop : invPolyNeg p k A d (m - (d : ℤ)) = invPolyNegAux p k A d (n' + 1) := by
      rw [invPolyNeg, if_pos (by omega)]
      congr 1
      omega
    rw [htop, invPolyNegAux_succ]
    have hcancel : A.coeff d * (-(A.coeff d)⁻¹ *
        ∑ s ∈ Finset.Icc 1 (min d (n' + 1)), A.coeff (d - s) * invPolyNegAux p k A d (n' + 1 - s)) =
        -(∑ s ∈ Finset.Icc 1 (min d (n' + 1)), A.coeff (d - s) * invPolyNegAux p k A d (n' + 1 - s)) := by
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hAd, neg_one_mul]
    rw [hcancel]
    -- Show ∑ a ∈ range d, A.coeff a * invPolyNeg A d (m - a) = ∑ s ∈ Icc 1 (min d (n'+1)), ...
    have hsum_eq : ∑ a ∈ Finset.range d, A.coeff a * invPolyNeg p k A d (m - (a : ℤ)) =
        ∑ s ∈ Finset.Icc 1 (min d (n' + 1)),
          A.coeff (d - s) * invPolyNegAux p k A d (n' + 1 - s) := by
      -- Reindex a = d - s, with s ∈ Icc 1 d
      have h1 : ∑ a ∈ Finset.range d, A.coeff a * invPolyNeg p k A d (m - (a : ℤ)) =
          ∑ s ∈ Finset.Icc 1 d, A.coeff (d - s) * invPolyNeg p k A d (m - ((d - s : ℕ) : ℤ)) := by
        refine Finset.sum_bij (fun a _ => d - a) ?_ ?_ ?_ ?_
        · intro a ha
          have ha' := Finset.mem_range.mp ha
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a₁ ha₁ a₂ ha₂ h
          have ha₁' := Finset.mem_range.mp ha₁
          have ha₂' := Finset.mem_range.mp ha₂
          omega
        · intro s hs
          have hs' := Finset.mem_Icc.mp hs
          exact ⟨d - s, Finset.mem_range.mpr (by omega), by omega⟩
        · intro a ha
          have ha' := Finset.mem_range.mp ha
          have : d - (d - a) = a := by omega
          rw [this]
      rw [h1]
      have hsub : ∑ s ∈ Finset.Icc 1 (min d (n' + 1)),
          A.coeff (d - s) * invPolyNeg p k A d (m - ((d - s : ℕ) : ℤ)) =
          ∑ s ∈ Finset.Icc 1 d,
          A.coeff (d - s) * invPolyNeg p k A d (m - ((d - s : ℕ) : ℤ)) := by
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left d (n' + 1))) ?_
        intro s hs hnot
        have hs' := Finset.mem_Icc.mp hs
        have hs_gt : n' + 1 < s := by
          simp only [Finset.mem_Icc, not_and, not_le] at hnot
          have := hnot hs'.1
          omega
        rw [invPolyNeg_eq_zero_of_gt p k A d (by omega), mul_zero]
      rw [← hsub]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have hs' := Finset.mem_Icc.mp hs
      have hle : m - ((d - s : ℕ) : ℤ) ≤ -(d : ℤ) := by omega
      rw [invPolyNeg, if_pos hle]
      congr 2
      omega
    rw [hsum_eq, add_neg_cancel]

end NegativePartAux

section NegativePart

variable (p : ℕ) [hp : Fact (Nat.Prime p)] (k : Type*) [Field k]
  [CharP k p] [PerfectRing k p]

lemma invPolyNeg_bound (E : Polynomial (WittVector p k)) (hMonic : E.Monic)
    (hdeg : 0 < E.natDegree)
    (hEis : E.IsEisensteinAt (Ideal.span ({(p : WittVector p k)} : Set (WittVector p k))))
    (j : ℕ) {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (hr₀ : r₀ < 1 / ((E.natDegree : ℝ) * (p : ℝ) ^ j)) :
    let A := (phiPoly p k)^[j] (normalizedE p k E)
    let d := E.natDegree * p ^ j
    let ρ₀ := Real.rpow (p : ℝ) (-r₀)
    ∀ i : ℤ, coeffAbs p k (invPolyNeg p k A d i) * ρ₀ ^ i ≤
      (p : ℝ)⁻¹ * ρ₀ ^ (-(d : ℤ)) := by
  dsimp only
  set A := (phiPoly p k)^[j] (normalizedE p k E)
  set d := E.natDegree * p ^ j
  set ρ₀ := Real.rpow (p : ℝ) (-r₀)
  have hρ0 : 0 < ρ₀ := Real.rpow_pos_of_pos (p_pos p) _
  have hρ1 : ρ₀ ≤ 1 := by
    have : Real.rpow (p : ℝ) (-r₀) ≤ Real.rpow (p : ℝ) 0 :=
      Real.rpow_le_rpow_of_exponent_le (one_lt_p p).le (by linarith)
    exact this.trans_eq (Real.rpow_zero _)
  obtain ⟨hQ0, hQdeg, hQlt, hQtop⟩ := normalizedE_props p k E hMonic hdeg hEis
  have hAd_abs : coeffAbs p k (A.coeff d) = (p : ℝ) := by
    dsimp only [A, d]
    rw [iterate_phiPoly_coeff]
    have hdiv : p ^ j ∣ E.natDegree * p ^ j := dvd_mul_left _ _
    simp only [hdiv, ↓reduceIte, Nat.mul_div_cancel _ (pow_pos hp.out.pos j),
      coeffAbs_iterate_frobenius, hQtop]
  have hAlt : ∀ m < d, coeffAbs p k (A.coeff m) ≤ 1 := by
    intro m hm
    dsimp only [A]
    rw [iterate_phiPoly_coeff]
    split_ifs with hdiv
    · rw [coeffAbs_iterate_frobenius]
      apply hQlt
      have : m / p ^ j * p ^ j = m := Nat.div_mul_cancel hdiv
      have : m / p ^ j < E.natDegree := by
        by_contra hge
        push Not at hge
        have : E.natDegree * p ^ j ≤ m / p ^ j * p ^ j := Nat.mul_le_mul_right _ hge
        omega
      exact this
    · rw [coeffAbs_zero]; exact zero_le_one
  -- Key contraction: p⁻¹ * ρ₀^(-d) ≤ 1
  have hcontr : (p : ℝ)⁻¹ * ρ₀ ^ (-(d : ℤ)) ≤ 1 := by
    have hexp : (p : ℝ)⁻¹ * ρ₀ ^ (-(d : ℤ)) =
        Real.rpow (p : ℝ) (r₀ * (d : ℝ) - 1) := by
      change (p : ℝ)⁻¹ * (((p : ℝ) ^ (-r₀)) ^ (-(d : ℤ))) = (p : ℝ) ^ (r₀ * (d : ℝ) - 1)
      rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (p_pos p).le,
        ← Real.rpow_neg (p_pos p).le]
      have hpinv : (p : ℝ)⁻¹ = (p : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one]
      rw [hpinv, ← Real.rpow_add (p_pos p)]
      congr 1; ring
    rw [hexp]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      dsimp only [d]; exact_mod_cast mul_pos hdeg (pow_pos hp.out.pos j)
    have hlt1 : r₀ * (d : ℝ) < 1 := by
      have : (d : ℝ) = (E.natDegree : ℝ) * (p : ℝ) ^ j := by dsimp only [d]; push_cast; rfl
      rw [this]
      exact (lt_div_iff₀ (by rw [← this]; exact hd_pos)).mp hr₀
    exact (Real.rpow_le_rpow_of_exponent_le (one_lt_p p).le (by linarith)).trans_eq (Real.rpow_zero _)
  -- Strong induction on n for invPolyNegAux
  have haux : ∀ n : ℕ,
      coeffAbs p k (invPolyNegAux p k A d n) * ρ₀ ^ (-((d + n : ℕ) : ℤ)) ≤
        (p : ℝ)⁻¹ * ρ₀ ^ (-(d : ℤ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | n
      · rw [add_zero, invPolyNegAux_zero, coeffAbs_inv, hAd_abs]
      · rw [invPolyNegAux_succ, coeffAbs_mul, coeffAbs_neg, coeffAbs_inv, hAd_abs]
        set B := (p : ℝ)⁻¹ * ρ₀ ^ (-(d : ℤ))
        have hB_nonneg : 0 ≤ B := mul_nonneg (inv_nonneg.mpr (p_pos p).le) (zpow_nonneg hρ0.le _)
        have hsum : coeffAbs p k (∑ s ∈ Finset.Icc 1 (min d (n + 1)),
            A.coeff (d - s) * invPolyNegAux p k A d (n + 1 - s)) ≤
            B / ((p : ℝ)⁻¹ * ρ₀ ^ (-((d + (n + 1) : ℕ) : ℤ))) := by
          refine coeffAbs_sum_le p k _ _ (div_nonneg hB_nonneg
            (mul_nonneg (inv_nonneg.mpr (p_pos p).le) (zpow_nonneg hρ0.le _))) ?_
          intro s hs
          have hs' := Finset.mem_Icc.mp hs
          have hs1 : 1 ≤ s := hs'.1
          have hsd : s ≤ d := le_trans hs'.2 (min_le_left _ _)
          have hsn : s ≤ n + 1 := le_trans hs'.2 (min_le_right _ _)
          rw [le_div_iff₀ (mul_pos (inv_pos.mpr (p_pos p)) (zpow_pos hρ0 _)), coeffAbs_mul]
          have hpow : ρ₀ ^ (-((d + (n + 1) : ℕ) : ℤ)) =
              ρ₀ ^ (-(s : ℤ)) * ρ₀ ^ (-((d + (n + 1 - s) : ℕ) : ℤ)) := by
            rw [← zpow_add₀ hρ0.ne']
            congr 1; omega
          rw [hpow]
          have hrearr : coeffAbs p k (A.coeff (d - s)) *
              coeffAbs p k (invPolyNegAux p k A d (n + 1 - s)) *
              ((p : ℝ)⁻¹ * (ρ₀ ^ (-(s : ℤ)) * ρ₀ ^ (-((d + (n + 1 - s) : ℕ) : ℤ)))) =
              (coeffAbs p k (A.coeff (d - s)) * ((p : ℝ)⁻¹ * ρ₀ ^ (-(s : ℤ)))) *
              (coeffAbs p k (invPolyNegAux p k A d (n + 1 - s)) *
                ρ₀ ^ (-((d + (n + 1 - s) : ℕ) : ℤ))) := by
            ring
          rw [hrearr]
          have hA_le : coeffAbs p k (A.coeff (d - s)) ≤ 1 := hAlt (d - s) (by omega)
          have hρs_le : ρ₀ ^ (-(s : ℤ)) ≤ ρ₀ ^ (-(d : ℤ)) := by
            rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
            exact inv_anti₀ (pow_pos hρ0 d) (pow_le_pow_of_le_one hρ0.le hρ1 hsd)
          have h1 : coeffAbs p k (A.coeff (d - s)) * ((p : ℝ)⁻¹ * ρ₀ ^ (-(s : ℤ))) ≤ 1 := by
            calc coeffAbs p k (A.coeff (d - s)) * ((p : ℝ)⁻¹ * ρ₀ ^ (-(s : ℤ)))
                ≤ 1 * ((p : ℝ)⁻¹ * ρ₀ ^ (-(d : ℤ))) := by
                  gcongr
              _ = (p : ℝ)⁻¹ * ρ₀ ^ (-(d : ℤ)) := one_mul _
              _ ≤ 1 := hcontr
          have h2 := ih (n + 1 - s) (by omega)
          exact (mul_le_mul h1 h2
            (mul_nonneg (coeffAbs_nonneg p k _) (zpow_nonneg hρ0.le _)) zero_le_one).trans_eq
            (one_mul _)
        have hpos_den : 0 < (p : ℝ)⁻¹ * ρ₀ ^ (-((d + (n + 1) : ℕ) : ℤ)) :=
          mul_pos (inv_pos.mpr (p_pos p)) (zpow_pos hρ0 _)
        have hmul := mul_le_mul_of_nonneg_right hsum hpos_den.le
        rw [div_mul_cancel₀ _ hpos_den.ne'] at hmul
        linarith
  intro i
  rw [invPolyNeg]
  split_ifs with hi
  · have heq : (-((d + (-i - (d : ℤ)).toNat : ℕ) : ℤ)) = i := by omega
    have h := haux (-i - (d : ℤ)).toNat
    rwa [heq] at h
  · rw [coeffAbs_zero, zero_mul]
    exact mul_nonneg (inv_nonneg.mpr (p_pos p).le) (zpow_nonneg hρ0.le _)

end NegativePart

section NegativeConvAux

variable (p : ℕ) [hp : Fact (Nat.Prime p)] (k : Type*) [Field k]

/-- Convolution of two functions supported on negative integers. -/
noncomputable def negConv (B h : ℤ → Coeff p k) (i : ℤ) : Coeff p k :=
  if i < 0 then
    ∑ a ∈ Finset.Ico 1 (-i).toNat, B (-(a : ℤ)) * h (i + (a : ℤ))
  else 0

lemma negConv_eq_zero_of_nonneg (B h : ℤ → Coeff p k) {i : ℤ} (hi : 0 ≤ i) :
    negConv p k B h i = 0 := by
  rw [negConv, if_neg (not_lt.mpr hi)]

lemma negConv_poly_assoc (A : Polynomial (Coeff p k)) (d : ℕ) (hd : 0 < d)
    (_hAd : A.coeff d ≠ 0) (B h : ℤ → Coeff p k)
    (hB_supp : ∀ i, -(d : ℤ) < i → B i = 0)
    (hh_supp : ∀ i, 0 ≤ i → h i = 0)
    (hAB : ∀ m : ℤ, ∑ a ∈ Finset.range (d + 1), A.coeff a * B (m - (a : ℤ)) =
      if m = 0 then 1 else 0)
    (m : ℤ) :
    ∑ a ∈ Finset.range (d + 1), A.coeff a * negConv p k B h (m - (a : ℤ)) = h m := by
  -- First, for any j : ℤ, negConv B h j = ∑ b ∈ Finset.Ico 1 (max 1 (-m + d + 1).toNat), B (-b) * h (j + b)
  -- when j ≥ m - d
  by_cases hm_nonneg : 0 ≤ m
  · rw [hh_supp m hm_nonneg]
    refine Finset.sum_eq_zero (fun a ha => ?_)
    have ha_le : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    -- Show negConv B h (m - a) = 0
    by_cases hma : m - (a : ℤ) < 0
    · rw [negConv, if_pos hma]
      have h0 : ∑ b ∈ Finset.Ico 1 (-(m - (a : ℤ))).toNat,
          B (-(b : ℤ)) * h (m - (a : ℤ) + (b : ℤ)) = 0 := by
        refine Finset.sum_eq_zero (fun b hb => ?_)
        have hb' := Finset.mem_Ico.mp hb
        -- b < -(m - a) = a - m ≤ d - 0 = d, so -d < -b, so B (-b) = 0!
        rw [hB_supp (-(b : ℤ)) (by omega), zero_mul]
      rw [h0, mul_zero]
    · rw [negConv, if_neg hma, mul_zero]
  · push Not at hm_nonneg
    set M : ℕ := (-m).toNat
    have hM_pos : 0 < M := by omega
    have hm_eq : m = -(M : ℤ) := by omega
    -- Rewrite negConv B h (m - a) as ∑ c ∈ Finset.Ico 1 (M + 1), B (m - a + c) * h (-c)
    have hneg_rew : ∀ a ∈ Finset.range (d + 1),
        negConv p k B h (m - (a : ℤ)) =
          ∑ c ∈ Finset.Ico 1 (M + 1), B (m - (a : ℤ) + (c : ℤ)) * h (-(c : ℤ)) := by
      intro a ha
      have hma_neg : m - (a : ℤ) < 0 := by omega
      rw [negConv, if_pos hma_neg]
      -- Reindex b ∈ Ico 1 (M + a) via c = M + a - b ∈ Ico 1 (M + a)
      have hlen : (-(m - (a : ℤ))).toNat = M + a := by omega
      rw [hlen]
      have hbij : ∑ b ∈ Finset.Ico 1 (M + a), B (-(b : ℤ)) * h (m - (a : ℤ) + (b : ℤ)) =
          ∑ c ∈ Finset.Ico 1 (M + a), B (m - (a : ℤ) + (c : ℤ)) * h (-(c : ℤ)) := by
        refine Finset.sum_bij (fun b _ => M + a - b) ?_ ?_ ?_ ?_
        · intro b hb
          have hb' := Finset.mem_Ico.mp hb
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro b₁ hb₁ b₂ hb₂ h
          have hb₁' := Finset.mem_Ico.mp hb₁
          have hb₂' := Finset.mem_Ico.mp hb₂
          omega
        · intro c hc
          have hc' := Finset.mem_Ico.mp hc
          exact ⟨M + a - c, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro b hb
          have hb' := Finset.mem_Ico.mp hb
          have h1 : -(b : ℤ) = m - (a : ℤ) + ((M + a - b : ℕ) : ℤ) := by omega
          have h2 : m - (a : ℤ) + (b : ℤ) = -((M + a - b : ℕ) : ℤ) := by omega
          rw [h1, h2]
      rw [hbij]
      -- Compare Ico 1 (M + a) and Ico 1 (M + 1):
      -- If c ≥ M + 1, then m - a + c ≥ -M - a + M + 1 = 1 - a ≥ 1 - d > -d, so B = 0!
      -- Wait: what if a = 0? Then M + a = M < M + 1, so c = M gives m - 0 + M = 0 > -d, so B = 0!
      by_cases ha0 : a = 0
      · subst ha0
        rw [add_zero]
        refine Finset.sum_subset (Finset.Ico_subset_Ico_right (Nat.le_succ M)) ?_
        intro c hc hnot
        have hc' := Finset.mem_Ico.mp hc
        have hcM : c = M := by
          simp only [Finset.mem_Ico, not_and, not_lt] at hnot
          have := hnot hc'.1
          omega
        rw [hcM]
        have : m - ((0 : ℕ) : ℤ) + (M : ℤ) = 0 := by omega
        rw [this, hB_supp 0 (by omega), zero_mul]
      · symm
        refine Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega : M + 1 ≤ M + a)) ?_
        intro c hc hnot
        have hc' := Finset.mem_Ico.mp hc
        have ha_le : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hc_ge : M + 1 ≤ c := by
          simp only [Finset.mem_Ico, not_and, not_lt] at hnot
          exact hnot hc'.1
        rw [hB_supp (m - (a : ℤ) + (c : ℤ)) (by omega), zero_mul]
    calc ∑ a ∈ Finset.range (d + 1), A.coeff a * negConv p k B h (m - (a : ℤ))
        = ∑ a ∈ Finset.range (d + 1),
            A.coeff a * ∑ c ∈ Finset.Ico 1 (M + 1), B (m - (a : ℤ) + (c : ℤ)) * h (-(c : ℤ)) := by
          refine Finset.sum_congr rfl (fun a ha => by rw [hneg_rew a ha])
      _ = ∑ a ∈ Finset.range (d + 1),
            ∑ c ∈ Finset.Ico 1 (M + 1), (A.coeff a * B ((m + (c : ℤ)) - (a : ℤ))) * h (-(c : ℤ)) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          have : m - (a : ℤ) + (c : ℤ) = (m + (c : ℤ)) - (a : ℤ) := by ring
          rw [this, mul_assoc]
      _ = ∑ c ∈ Finset.Ico 1 (M + 1),
            (∑ a ∈ Finset.range (d + 1), A.coeff a * B ((m + (c : ℤ)) - (a : ℤ))) * h (-(c : ℤ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun c _ => (Finset.sum_mul _ _ _).symm)
      _ = ∑ c ∈ Finset.Ico 1 (M + 1), (if m + (c : ℤ) = 0 then 1 else 0) * h (-(c : ℤ)) := by
          refine Finset.sum_congr rfl (fun c _ => by rw [hAB (m + (c : ℤ))])
      _ = h m := by
          rw [Finset.sum_eq_single M]
          · have h1 : m + (M : ℤ) = 0 := by omega
            have h2 : -(M : ℤ) = m := by omega
            rw [if_pos h1, one_mul, h2]
          · intro c hc hne
            have : m + (c : ℤ) ≠ 0 := by omega
            rw [if_neg this, zero_mul]
          · intro hnot
            exact absurd (Finset.mem_Ico.mpr ⟨hM_pos, Nat.lt_succ_self M⟩) hnot

end NegativeConvAux

section NegativeConvTend

variable (p : ℕ) [hp : Fact (Nat.Prime p)] (k : Type*) [Field k]
  [CharP k p] [PerfectRing k p]

lemma negConv_tendsto_zero {B h : ℤ → Coeff p k} {ρ₀ ρ' C_B : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ' : 0 < ρ') (hlt : ρ₀ < ρ') (hCB : 0 ≤ C_B)
    (hB_bound : ∀ i : ℤ, coeffAbs p k (B i) * ρ₀ ^ i ≤ C_B)
    (hh_tend : Tendsto (fun m : ℕ => coeffAbs p k (h (-(m : ℤ))) * ρ' ^ (-(m : ℤ))) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => coeffAbs p k (negConv p k B h (-(m : ℤ))) * ρ' ^ (-(m : ℤ))) atTop (𝓝 0) := by
  -- Bound |h(-n)| ρ'^(-n) ≤ M_h
  have hh_bdd : ∃ M_h : ℝ, 0 ≤ M_h ∧ ∀ n : ℕ, coeffAbs p k (h (-(n : ℤ))) * ρ' ^ (-(n : ℤ)) ≤ M_h := by
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hh_tend) 1 zero_lt_one
    let S := (Finset.range (K + 1)).image (fun n : ℕ => coeffAbs p k (h (-(n : ℤ))) * ρ' ^ (-(n : ℤ)))
    have hS : S.Nonempty := by
      dsimp only [S]
      exact (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K)).image _
    refine ⟨max 1 (S.max' hS), le_trans zero_le_one (le_max_left _ _), fun n => ?_⟩
    by_cases hn : n < K + 1
    · exact le_trans (Finset.le_max' S _ (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
        (le_max_right _ _)
    · have h1 := hK n (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (coeffAbs_nonneg p k _) (zpow_nonneg hρ'.le _))] at h1
      exact le_trans h1.le (le_max_left _ _)
  obtain ⟨M_h, hMh_nonneg, hMh⟩ := hh_bdd
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick K₁ so that for n ≥ K₁, |h(-n)| ρ'^(-n) < ε / (C_B + 1)
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hh_tend) (ε / (C_B + 1)) (div_pos hε (by linarith))
  -- Pick K₂ so that for a ≥ K₂, (ρ₀ / ρ')^a < ε / ((C_B + 1) * (M_h + 1))
  have hratio_lt : ρ₀ / ρ' < 1 := (div_lt_one hρ').mpr hlt
  have hratio_nonneg : 0 ≤ ρ₀ / ρ' := div_nonneg hρ₀.le hρ'.le
  obtain ⟨K₂, hK₂⟩ := exists_pow_lt_of_lt_one
    (div_pos hε (mul_pos (by linarith : (0 : ℝ) < C_B + 1) (by linarith : (0 : ℝ) < M_h + 1)))
    hratio_lt
  refine ⟨K₁ + K₂ + 1, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (coeffAbs_nonneg p k _) (zpow_nonneg hρ'.le _))]
  have hm_pos : 0 < m := by omega
  have hneg : (-(m : ℤ)) < 0 := by omega
  rw [negConv, if_pos hneg]
  have htoNat : (-(-(m : ℤ))).toNat = m := by omega
  rw [htoNat]
  -- Bound each term a ∈ Ico 1 m
  have hterm : ∀ a ∈ Finset.Ico 1 m,
      coeffAbs p k (B (-(a : ℤ)) * h (-(m : ℤ) + (a : ℤ))) * ρ' ^ (-(m : ℤ)) ≤
        C_B * (ρ₀ / ρ') ^ a * (coeffAbs p k (h (-((m - a : ℕ) : ℤ))) * ρ' ^ (-((m - a : ℕ) : ℤ))) := by
    intro a ha
    have ha' := Finset.mem_Ico.mp ha
    have hidx : -(m : ℤ) + (a : ℤ) = -((m - a : ℕ) : ℤ) := by omega
    rw [hidx, coeffAbs_mul]
    have hpow : ρ' ^ (-(m : ℤ)) =
        ρ₀ ^ (-(a : ℤ)) * (ρ₀ / ρ') ^ a * ρ' ^ (-((m - a : ℕ) : ℤ)) := by
      rw [div_pow, zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast]
      have : ρ' ^ m = ρ' ^ a * ρ' ^ (m - a) := by rw [← pow_add, Nat.add_sub_of_le ha'.2.le]
      rw [this]
      field_simp [hρ₀.ne', hρ'.ne']
    rw [hpow]
    have hrearr : coeffAbs p k (B (-(a : ℤ))) * coeffAbs p k (h (-((m - a : ℕ) : ℤ))) *
        (ρ₀ ^ (-(a : ℤ)) * (ρ₀ / ρ') ^ a * ρ' ^ (-((m - a : ℕ) : ℤ))) =
        (coeffAbs p k (B (-(a : ℤ))) * ρ₀ ^ (-(a : ℤ))) * (ρ₀ / ρ') ^ a *
        (coeffAbs p k (h (-((m - a : ℕ) : ℤ))) * ρ' ^ (-((m - a : ℕ) : ℤ))) := by
      ring
    rw [hrearr]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hB_bound (-(a : ℤ))) (pow_nonneg hratio_nonneg a))
      (mul_nonneg (coeffAbs_nonneg p k _) (zpow_nonneg hρ'.le _))
  -- Show each term < ε
  have hterm_lt : ∀ a ∈ Finset.Ico 1 m,
      coeffAbs p k (B (-(a : ℤ)) * h (-(m : ℤ) + (a : ℤ))) * ρ' ^ (-(m : ℤ)) < ε := by
    intro a ha
    have ha' := Finset.mem_Ico.mp ha
    refine lt_of_le_of_lt (hterm a ha) ?_
    by_cases haK₂ : a < K₂
    · have hmaK₁ : K₁ ≤ m - a := by omega
      have hh_lt := hK₁ (m - a) hmaK₁
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (coeffAbs_nonneg p k _) (zpow_nonneg hρ'.le _))] at hh_lt
      have hpow_le : (ρ₀ / ρ') ^ a ≤ 1 := pow_le_one₀ hratio_nonneg hratio_lt.le
      have hnonneg : 0 ≤ coeffAbs p k (h (-((m - a : ℕ) : ℤ))) * ρ' ^ (-((m - a : ℕ) : ℤ)) :=
        mul_nonneg (coeffAbs_nonneg p k _) (zpow_nonneg hρ'.le _)
      calc C_B * (ρ₀ / ρ') ^ a * (coeffAbs p k (h (-((m - a : ℕ) : ℤ))) * ρ' ^ (-((m - a : ℕ) : ℤ)))
          ≤ C_B * 1 * (coeffAbs p k (h (-((m - a : ℕ) : ℤ))) * ρ' ^ (-((m - a : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hCB) hnonneg
        _ = C_B * (coeffAbs p k (h (-((m - a : ℕ) : ℤ))) * ρ' ^ (-((m - a : ℕ) : ℤ))) := by
            rw [mul_one]
        _ ≤ (C_B + 1) * (coeffAbs p k (h (-((m - a : ℕ) : ℤ))) * ρ' ^ (-((m - a : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_right (by linarith) hnonneg
        _ < (C_B + 1) * (ε / (C_B + 1)) :=
            mul_lt_mul_of_pos_left hh_lt (by linarith)
        _ = ε := mul_div_cancel₀ ε (by linarith)
    · push Not at haK₂
      have hpow_lt : (ρ₀ / ρ') ^ a < ε / ((C_B + 1) * (M_h + 1)) :=
        lt_of_le_of_lt (pow_le_pow_of_le_one hratio_nonneg hratio_lt.le haK₂) hK₂
      calc C_B * (ρ₀ / ρ') ^ a * (coeffAbs p k (h (-((m - a : ℕ) : ℤ))) * ρ' ^ (-((m - a : ℕ) : ℤ)))
          ≤ C_B * (ρ₀ / ρ') ^ a * M_h := by gcongr; exact hMh (m - a)
        _ ≤ (C_B + 1) * (ρ₀ / ρ') ^ a * (M_h + 1) := by
            gcongr <;> linarith
        _ = ((C_B + 1) * (M_h + 1)) * (ρ₀ / ρ') ^ a := by ring
        _ < ((C_B + 1) * (M_h + 1)) * (ε / ((C_B + 1) * (M_h + 1))) := by
            gcongr
        _ = ε := mul_div_cancel₀ ε (mul_pos (by linarith) (by linarith)).ne'
  -- Apply ultrametric sum bound
  by_cases hempty : (Finset.Ico 1 m).Nonempty
  · obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image (Finset.Ico 1 m)
      (fun a => coeffAbs p k (B (-(a : ℤ)) * h (-(m : ℤ) + (a : ℤ)))) hempty
    have hsum_le : coeffAbs p k (∑ a ∈ Finset.Ico 1 m, B (-(a : ℤ)) * h (-(m : ℤ) + (a : ℤ))) ≤
        coeffAbs p k (B (-(a₀ : ℤ)) * h (-(m : ℤ) + (a₀ : ℤ))) :=
      coeffAbs_sum_le p k _ _ (coeffAbs_nonneg p k _) (fun a ha => hmax a ha)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsum_le (zpow_nonneg hρ'.le _))
      (hterm_lt a₀ ha₀)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty, coeffAbs_zero, zero_mul]
    exact hε

end NegativeConvTend

section PositivePart

variable (p : ℕ) [hp : Fact (Nat.Prime p)] (k : Type*) [Field k]
  [CharP k p] [PerfectRing k p]

noncomputable def phiPow (n : ℕ) (a : ℤ → Coeff p k) (i : ℤ) : Coeff p k := by
  classical
  exact if ((p : ℤ) ^ n) ∣ i then
    (WittVector.FractionRing.frobeniusRingHom p k)^[n] (a (i / ((p : ℤ) ^ n)))
  else 0

lemma phiPow_zero (a : ℤ → Coeff p k) (i : ℤ) : phiPow p k 0 a i = a i := by
  simp [phiPow]

lemma iterate_frobenius_zero (n : ℕ) :
    (WittVector.FractionRing.frobeniusRingHom p k)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

lemma int_ediv_lt_zero {x y : ℤ} (hy : 0 < y) (hx : x < 0) : x / y < 0 := by
  by_contra hge
  push Not at hge
  have h1 : 0 ≤ y * (x / y) := mul_nonneg hy.le hge
  have h2 : 0 ≤ x % y := Int.emod_nonneg x hy.ne'
  have h3 : x % y + y * (x / y) = x := Int.emod_add_mul_ediv x y
  omega

lemma phiCoeff_phiPow (n : ℕ) (a : ℤ → Coeff p k) (i : ℤ) :
    phiCoeff p k (phiPow p k n a) i = phiPow p k (n + 1) a i := by
  classical
  simp only [phiCoeff, phiPow]
  by_cases h1 : (p : ℤ) ∣ i
  · rw [if_pos h1]
    by_cases h2 : ((p : ℤ) ^ n) ∣ (i / (p : ℤ))
    · have h3 : ((p : ℤ) ^ (n + 1)) ∣ i := by
        obtain ⟨c, rfl⟩ := h1
        obtain ⟨d, hd⟩ := h2
        have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
        rw [Int.mul_ediv_cancel_left _ hpz] at hd
        rw [hd, pow_succ', ← mul_assoc]
        exact dvd_mul_right _ _
      rw [if_pos h2, if_pos h3, Function.iterate_succ_apply']
      congr 2
      obtain ⟨d, rfl⟩ := h3
      have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      have hpnz : (p : ℤ) ^ n ≠ 0 := pow_ne_zero n hpz
      have hpn1z : (p : ℤ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hpz
      rw [Int.mul_ediv_cancel_left _ hpn1z, pow_succ', mul_assoc,
        Int.mul_ediv_cancel_left _ hpz, Int.mul_ediv_cancel_left _ hpnz]
    · have h3 : ¬ ((p : ℤ) ^ (n + 1)) ∣ i := by
        intro h3
        apply h2
        obtain ⟨c, rfl⟩ := h3
        have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
        rw [pow_succ', mul_assoc, Int.mul_ediv_cancel_left _ hpz]
        exact dvd_mul_right _ _
      rw [if_neg h2, if_neg h3, map_zero]
  · have h3 : ¬ ((p : ℤ) ^ (n + 1)) ∣ i :=
      fun h3 => h1 (dvd_trans (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero n)) h3)
    rw [if_neg h1, if_neg h3]

lemma poly_mul_phiPow_apply (P : Polynomial (Coeff p k)) (n : ℕ) (h : ℤ → Coeff p k) (i : ℤ) :
    phiCoeff p k (fun m => ∑ a ∈ Finset.range (P.natDegree + 1), P.coeff a * phiPow p k n h (m - (a : ℤ))) i =
      ∑ b ∈ Finset.range ((phiPoly p k P).natDegree + 1),
        (phiPoly p k P).coeff b * phiPow p k (n + 1) h (i - (b : ℤ)) := by
  classical
  have hdeg_eq : (phiPoly p k P).natDegree = P.natDegree * p := by
    have := iterate_phiPoly_natDegree p k 1 P
    simpa using this
  -- Rewrite RHS: only b divisible by p contribute, i.e. b = a * p for a ∈ range (P.natDegree + 1)
  have hrhs : ∑ b ∈ Finset.range ((phiPoly p k P).natDegree + 1),
      (phiPoly p k P).coeff b * phiPow p k (n + 1) h (i - (b : ℤ)) =
      ∑ a ∈ Finset.range (P.natDegree + 1),
        WittVector.FractionRing.frobeniusRingHom p k (P.coeff a) *
          phiPow p k (n + 1) h (i - ((a * p : ℕ) : ℤ)) := by
    rw [hdeg_eq]
    have hfilt : ∑ b ∈ Finset.range (P.natDegree * p + 1),
        (phiPoly p k P).coeff b * phiPow p k (n + 1) h (i - (b : ℤ)) =
        ∑ b ∈ (Finset.range (P.natDegree * p + 1)).filter (p ∣ ·),
        (phiPoly p k P).coeff b * phiPow p k (n + 1) h (i - (b : ℤ)) := by
      symm
      refine Finset.sum_filter_of_ne (fun b _ hne => ?_)
      by_contra hndiv
      rw [phiPoly_coeff, if_neg hndiv, zero_mul] at hne
      exact hne rfl
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun a _ => a * p) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range]
      have ha' : a ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hmul : a * p ≤ P.natDegree * p := Nat.mul_le_mul_right p ha'
      exact ⟨by omega, dvd_mul_left p a⟩
    · intro a₁ _ a₂ _ heq
      exact Nat.eq_of_mul_eq_mul_right hp.out.pos heq
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_range] at hb
      obtain ⟨c, rfl⟩ := hb.2
      refine ⟨c, Finset.mem_range.mpr ?_, mul_comm c p⟩
      have hle : p * c ≤ P.natDegree * p := by omega
      rw [mul_comm] at hle
      have : c ≤ P.natDegree := Nat.le_of_mul_le_mul_right hle hp.out.pos
      omega
    · intro a _
      rw [phiPoly_coeff, if_pos (dvd_mul_left p a), Nat.mul_div_cancel a hp.out.pos]
  rw [hrhs]
  by_cases hdiv : (p : ℤ) ∣ i
  · rw [phiCoeff, if_pos hdiv, map_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [map_mul]
    congr 1
    -- Show σ (phiPow n h (i / p - a)) = phiPow (n + 1) h (i - a * p)
    have hsub_eq : i / (p : ℤ) - (a : ℤ) = (i - ((a * p : ℕ) : ℤ)) / (p : ℤ) := by
      obtain ⟨q, rfl⟩ := hdiv
      have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      have h1 : (p : ℤ) * q - ((a * p : ℕ) : ℤ) = (p : ℤ) * (q - (a : ℤ)) := by
        push_cast; ring
      rw [h1, Int.mul_ediv_cancel_left _ hpz, Int.mul_ediv_cancel_left _ hpz]
    rw [hsub_eq, ← phiCoeff_phiPow p k n h (i - ((a * p : ℕ) : ℤ)), phiCoeff]
    have hdiv2 : (p : ℤ) ∣ i - ((a * p : ℕ) : ℤ) := by
      obtain ⟨q, rfl⟩ := hdiv
      refine ⟨q - (a : ℤ), ?_⟩
      push_cast; ring
    rw [if_pos hdiv2]
  · rw [phiCoeff, if_neg hdiv]
    symm
    refine Finset.sum_eq_zero (fun a _ => ?_)
    have hndiv : ¬ ((p : ℤ) ^ (n + 1)) ∣ (i - ((a * p : ℕ) : ℤ)) := by
      intro hd
      apply hdiv
      have hd1 : (p : ℤ) ∣ (i - ((a * p : ℕ) : ℤ)) :=
        dvd_trans (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero n)) hd
      have hd2 : (p : ℤ) ∣ ((a * p : ℕ) : ℤ) := by
        refine ⟨(a : ℤ), ?_⟩; push_cast; ring
      simpa using dvd_add hd1 hd2
    rw [phiPow, if_neg hndiv, mul_zero]

end PositivePart

section PolyConvAux

variable (p : ℕ) [hp : Fact (Nat.Prime p)] (k : Type*) [Field k]

lemma poly_conv_mul (A B : Polynomial (Coeff p k)) (u : ℤ → Coeff p k) (i : ℤ) :
    ∑ a ∈ Finset.range (A.natDegree + 1), A.coeff a *
      (∑ b ∈ Finset.range (B.natDegree + 1), B.coeff b * u (i - (a : ℤ) - (b : ℤ))) =
    ∑ c ∈ Finset.range ((A * B).natDegree + 1), (A * B).coeff c * u (i - (c : ℤ)) := by
  -- Expand LHS as double sum over (a, b) ∈ range (deg A + 1) × range (deg B + 1)
  have hlhs : ∑ a ∈ Finset.range (A.natDegree + 1), A.coeff a *
      (∑ b ∈ Finset.range (B.natDegree + 1), B.coeff b * u (i - (a : ℤ) - (b : ℤ))) =
      ∑ x ∈ Finset.range (A.natDegree + 1) ×ˢ Finset.range (B.natDegree + 1),
        (A.coeff x.1 * B.coeff x.2) * u (i - ((x.1 + x.2 : ℕ) : ℤ)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have : i - (a : ℤ) - (b : ℤ) = i - ((a + b : ℕ) : ℤ) := by push_cast; ring
    rw [this, mul_assoc]
  rw [hlhs]
  -- Group by c = x.1 + x.2 ∈ range (deg A + deg B + 1)
  let N := A.natDegree + B.natDegree + 1
  have hgroup : ∑ x ∈ Finset.range (A.natDegree + 1) ×ˢ Finset.range (B.natDegree + 1),
      (A.coeff x.1 * B.coeff x.2) * u (i - ((x.1 + x.2 : ℕ) : ℤ)) =
      ∑ c ∈ Finset.range N, (A * B).coeff c * u (i - (c : ℤ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 + x.2)
      (t := Finset.range N) (fun x hx => by
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
        rw [Finset.mem_range]; omega)]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Polynomial.coeff_mul, Finset.sum_mul]
    have hcongr : ∑ x ∈ (Finset.range (A.natDegree + 1) ×ˢ Finset.range (B.natDegree + 1)).filter
        (fun x : ℕ × ℕ => x.1 + x.2 = c), (A.coeff x.1 * B.coeff x.2) * u (i - ((x.1 + x.2 : ℕ) : ℤ)) =
        ∑ x ∈ (Finset.range (A.natDegree + 1) ×ˢ Finset.range (B.natDegree + 1)).filter
        (fun x : ℕ × ℕ => x.1 + x.2 = c), A.coeff x.1 * B.coeff x.2 * u (i - (c : ℤ)) := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr]
    refine Finset.sum_subset ?_ (fun x hx hnot => ?_)
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr hx.2
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hnot
      push Not at hnot
      by_cases ha : x.1 < A.natDegree + 1
      · have hb : B.natDegree < x.2 := by
          by_contra hlt
          push Not at hlt
          exact absurd hx (hnot ⟨ha, by omega⟩)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hb, mul_zero, zero_mul]
      · have ha' : A.natDegree < x.1 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt ha', zero_mul, zero_mul]
  rw [hgroup]
  have hdeg_le : (A * B).natDegree + 1 ≤ N := by
    have := Polynomial.natDegree_mul_le (p := A) (q := B)
    omega
  symm
  refine Finset.sum_subset (Finset.range_mono hdeg_le) (fun c hc hnot => ?_)
  rw [Finset.mem_range] at hnot
  have hgt : (A * B).natDegree < c := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]

end PolyConvAux

section PositivePart2

variable (p : ℕ) [hp : Fact (Nat.Prime p)] (k : Type*) [Field k]
  [CharP k p] [PerfectRing k p]

/-- The `n`-th term `p^n * P_n * φ^n(h)` for solving `(c φ - 1)(x) = h` when `h ∈ R^+`. -/
noncomputable def posTerm (Q : Polynomial (Coeff p k)) (h : ℤ → Coeff p k)
    (n : ℕ) (i : ℤ) : Coeff p k :=
  (p : Coeff p k) ^ n *
    ∑ a ∈ Finset.range ((prodPhiQ p k Q n).natDegree + 1),
      (prodPhiQ p k Q n).coeff a * phiPow p k n h (i - (a : ℤ))

lemma posTerm_zero (Q : Polynomial (Coeff p k)) (h : ℤ → Coeff p k) (i : ℤ) :
    posTerm p k Q h 0 i = h i := by
  simp [posTerm, prodPhiQ_zero, phiPow_zero]

lemma posTerm_eq_zero_of_neg (Q : Polynomial (Coeff p k)) (h : ℤ → Coeff p k)
    (hh_neg : ∀ i < 0, h i = 0) (n : ℕ) {i : ℤ} (hi : i < 0) :
    posTerm p k Q h n i = 0 := by
  rw [posTerm]
  have h0 : ∑ a ∈ Finset.range ((prodPhiQ p k Q n).natDegree + 1),
      (prodPhiQ p k Q n).coeff a * phiPow p k n h (i - (a : ℤ)) = 0 := by
    refine Finset.sum_eq_zero (fun a _ => ?_)
    have hsub_neg : i - (a : ℤ) < 0 := by omega
    have hphi0 : phiPow p k n h (i - (a : ℤ)) = 0 := by
      rw [phiPow]
      split_ifs with hdiv
      · have hp_pos : (0 : ℤ) < (p : ℤ) ^ n := pow_pos (by exact_mod_cast hp.out.pos) n
        have hquot_neg : (i - (a : ℤ)) / ((p : ℤ) ^ n) < 0 := int_ediv_lt_zero hp_pos hsub_neg
        rw [hh_neg _ hquot_neg, iterate_frobenius_zero]
      · rfl
    rw [hphi0, mul_zero]
  rw [h0, mul_zero]

lemma cPhi_posTerm (Q : Polynomial (Coeff p k)) (h : ℤ → Coeff p k) (n : ℕ) (i : ℤ) :
    (p : Coeff p k) *
      (∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * phiCoeff p k (posTerm p k Q h n) (i - (j : ℤ))) =
      posTerm p k Q h (n + 1) i := by
  have hphi_scale : ∀ m : ℤ,
      phiCoeff p k (posTerm p k Q h n) m =
        (p : Coeff p k) ^ n *
          phiCoeff p k (fun r => ∑ a ∈ Finset.range ((prodPhiQ p k Q n).natDegree + 1),
            (prodPhiQ p k Q n).coeff a * phiPow p k n h (r - (a : ℤ))) m := by
    intro m
    simp only [posTerm, phiCoeff]
    split_ifs with hdiv
    · rw [map_mul, map_pow, map_natCast]
    · rw [mul_zero]
  simp_rw [hphi_scale, poly_mul_phiPow_apply]
  have hpull : (p : Coeff p k) *
      (∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * ((p : Coeff p k) ^ n *
        ∑ b ∈ Finset.range ((phiPoly p k (prodPhiQ p k Q n)).natDegree + 1),
          (phiPoly p k (prodPhiQ p k Q n)).coeff b * phiPow p k (n + 1) h (i - (j : ℤ) - (b : ℤ)))) =
      (p : Coeff p k) ^ (n + 1) *
      (∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j *
        ∑ b ∈ Finset.range ((phiPoly p k (prodPhiQ p k Q n)).natDegree + 1),
          (phiPoly p k (prodPhiQ p k Q n)).coeff b * phiPow p k (n + 1) h (i - (j : ℤ) - (b : ℤ))) := by
    rw [pow_succ', mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [hpull, poly_conv_mul, ← prodPhiQ_succ, posTerm]

lemma posTerm_bound (E : Polynomial (WittVector p k)) (hMonic : E.Monic)
    (hdeg : 0 < E.natDegree)
    (hEis : E.IsEisensteinAt (Ideal.span ({(p : WittVector p k)} : Set (WittVector p k))))
    (h : ℤ → Coeff p k) (hh_neg : ∀ i < 0, h i = 0)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {M : ℝ} (hM : 0 ≤ M) (hh_bdd : ∀ m : ℕ, coeffAbs p k (h m) * ρ ^ m ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ,
      coeffAbs p k (posTerm p k (normalizedE p k E) h n m) * ρ ^ m ≤
        ((p : ℝ) ^ n)⁻¹ * C * M := by
  obtain ⟨C, hC, hPn⟩ := polyBound_prodPhiQ_uniform p k E hMonic hdeg hEis hρ0 hρ1
  refine ⟨C, hC, fun n m => ?_⟩
  rw [posTerm, coeffAbs_mul, coeffAbs_pow, coeffAbs_p, inv_pow]
  have hsum : coeffAbs p k (∑ a ∈ Finset.range ((prodPhiQ p k (normalizedE p k E) n).natDegree + 1),
      (prodPhiQ p k (normalizedE p k E) n).coeff a * phiPow p k n h ((m : ℤ) - (a : ℤ))) ≤
      (C * M) / ρ ^ m := by
    refine coeffAbs_sum_le p k _ _ (div_nonneg (mul_nonneg hC.le hM) (pow_nonneg hρ0.le m)) ?_
    intro a _
    by_cases hle : a ≤ m
    · rw [coeffAbs_mul, le_div_iff₀ (pow_pos hρ0 m)]
      have hsub : (m : ℤ) - (a : ℤ) = ((m - a : ℕ) : ℤ) := by omega
      rw [hsub]
      -- Bound |phiPow n h (m - a)| * ρ^(m - a) ≤ M
      have hphi_le : coeffAbs p k (phiPow p k n h ((m - a : ℕ) : ℤ)) * ρ ^ (m - a) ≤ M := by
        rw [phiPow]
        split_ifs with hdiv
        · rw [coeffAbs_iterate_frobenius]
          have hdiv_nat : p ^ n ∣ m - a := by exact_mod_cast hdiv
          set q := (m - a) / p ^ n
          have hq_eq : ((m - a : ℕ) : ℤ) / ((p : ℤ) ^ n) = (q : ℤ) := by
            dsimp only [q]; exact_mod_cast rfl
          rw [hq_eq]
          have hq_le : q ≤ m - a := Nat.div_le_self (m - a) (p ^ n)
          have hpow_le : ρ ^ (m - a) ≤ ρ ^ q := pow_le_pow_of_le_one hρ0.le hρ1.le hq_le
          exact (mul_le_mul_of_nonneg_left hpow_le (coeffAbs_nonneg p k _)).trans (hh_bdd q)
        · rw [coeffAbs_zero, zero_mul]; exact hM
      have hpow : ρ ^ m = ρ ^ a * ρ ^ (m - a) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hpow]
      have hrearr : coeffAbs p k ((prodPhiQ p k (normalizedE p k E) n).coeff a) *
          coeffAbs p k (phiPow p k n h ((m - a : ℕ) : ℤ)) * (ρ ^ a * ρ ^ (m - a)) =
          (coeffAbs p k ((prodPhiQ p k (normalizedE p k E) n).coeff a) * ρ ^ a) *
          (coeffAbs p k (phiPow p k n h ((m - a : ℕ) : ℤ)) * ρ ^ (m - a)) := by
        ring
      rw [hrearr]
      exact mul_le_mul (hPn n a) hphi_le
        (mul_nonneg (coeffAbs_nonneg p k _) (pow_nonneg hρ0.le _)) hC.le
    · push Not at hle
      have hsub_neg : (m : ℤ) - (a : ℤ) < 0 := by omega
      have hphi0 : phiPow p k n h ((m : ℤ) - (a : ℤ)) = 0 := by
        rw [phiPow]
        split_ifs with hdiv
        · have hp_pos : (0 : ℤ) < (p : ℤ) ^ n := pow_pos (by exact_mod_cast hp.out.pos) n
          have hquot_neg : ((m : ℤ) - (a : ℤ)) / ((p : ℤ) ^ n) < 0 := int_ediv_lt_zero hp_pos hsub_neg
          rw [hh_neg _ hquot_neg, iterate_frobenius_zero]
        · rfl
      rw [hphi0, mul_zero, coeffAbs_zero]
      exact div_nonneg (mul_nonneg hC.le hM) (pow_nonneg hρ0.le m)
  have h1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (pow_pos (p_pos p) n).le)
  have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hρ0.le m)
  refine h2.trans_eq ?_
  have hρm_ne : ρ ^ m ≠ 0 := (pow_pos hρ0 m).ne'
  field_simp

end PositivePart2

section MainProof

variable (p : ℕ) [hp : Fact (Nat.Prime p)] (k : Type*) [Field k]
  [CharP k p] [PerfectRing k p]

lemma tendsto_atTop_nat_iff (u : ℤ → ℝ) :
    Tendsto u atTop (𝓝 0) ↔ Tendsto (fun m : ℕ => u (m : ℤ)) atTop (𝓝 0) := by
  constructor
  · intro h
    exact h.comp tendsto_natCast_atTop_atTop
  · intro h
    rw [Metric.tendsto_atTop] at h ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨(N : ℤ), fun i hi => ?_⟩
    have hi_nonneg : 0 ≤ i := le_trans (Nat.cast_nonneg N) hi
    have heq : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi_nonneg
    rw [← heq]
    exact hN i.toNat (by omega)

lemma tendsto_atBot_neg_nat_iff (u : ℤ → ℝ) :
    Tendsto u atBot (𝓝 0) ↔ Tendsto (fun m : ℕ => u (-(m : ℤ))) atTop (𝓝 0) := by
  constructor
  · intro h
    have hneg : Tendsto (fun m : ℕ => -(m : ℤ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    exact h.comp hneg
  · intro h
    rw [Metric.tendsto_atTop] at h
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_atBot]
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨-(N : ℤ), fun i hi => ?_⟩
    have hi_nonpos : i ≤ 0 := le_trans hi (neg_nonpos.mpr (Nat.cast_nonneg N))
    have heq : -((-i).toNat : ℤ) = i := by omega
    rw [← heq]
    exact hN (-i).toNat (by omega)

set_option maxHeartbeats 1600000 in
theorem main_proof :
    ∀ E : Polynomial (WittVector p k),
      E.Monic →
      0 < E.natDegree →
      E.IsEisensteinAt (Ideal.span ({(p : WittVector p k)} : Set (WittVector p k))) →
      ∀ f : Robba p k, ∃ x y : Robba p k, ∀ i : ℤ,
        let Q := normalizedE p k E
        let v := coeffValuation p k
        HasSum
          (fun j : ℕ =>
            let m : ℤ := i - (j : ℤ)
            WithVal.toVal v (-(lambdaCoeff p k Q j * (m : Coeff p k) * y.val m)))
          (WithVal.toVal v (f.val i - cPhiSubCoeff p k Q x.val i)) := by
  intro E hMonic hdeg hEis f
  set Q := normalizedE p k E
  set v := coeffValuation p k
  obtain ⟨hQ0, hQdeg, hQlt, hQtop⟩ := normalizedE_props p k E hMonic hdeg hEis
  obtain ⟨r, hr_pos, hf_conv⟩ := f.property
  -- Step 1: Choose N minimal with 1 / (e * p^N) < r, and radii r'' < r' < r₀ < r
  have hexN : ∃ n : ℕ, 1 / ((E.natDegree : ℝ) * (p : ℝ) ^ n) < r := by
    have htend : Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (p_pos p).le)
        (inv_lt_one_of_one_lt₀ (one_lt_p p))
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp htend) (r * (E.natDegree : ℝ))
      (mul_pos hr_pos (Nat.cast_pos.mpr hdeg))
    refine ⟨n, ?_⟩
    have h1 := hn n le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (p_pos p).le) n),
      inv_pow] at h1
    rw [div_lt_iff₀ (mul_pos (Nat.cast_pos.mpr hdeg) (pow_pos (p_pos p) n))]
    have h2 : 1 < r * (E.natDegree : ℝ) * (p : ℝ) ^ n := by
      have := mul_lt_mul_of_pos_right h1 (pow_pos (p_pos p) n)
      rwa [inv_mul_cancel₀ (pow_pos (p_pos p) n).ne'] at this
    linarith
  classical
  let N : ℕ := Nat.find hexN
  have hN_spec : 1 / ((E.natDegree : ℝ) * (p : ℝ) ^ N) < r := Nat.find_spec hexN
  have hN_min : ∀ j < N, r ≤ 1 / ((E.natDegree : ℝ) * (p : ℝ) ^ j) := fun j hj =>
    not_lt.mp (Nat.find_min hexN hj)
  set a_rad : ℝ := 1 / ((E.natDegree : ℝ) * (p : ℝ) ^ N)
  have ha_pos : 0 < a_rad := div_pos zero_lt_one (mul_pos (Nat.cast_pos.mpr hdeg) (pow_pos (p_pos p) N))
  set r'' : ℝ := (3 * a_rad + r) / 4
  set r' : ℝ := (2 * a_rad + 2 * r) / 4
  set r₀ : ℝ := (a_rad + 3 * r) / 4
  have hr''_pos : 0 < r'' := by dsimp only [r'']; linarith
  have ha_lt_r'' : a_rad < r'' := by dsimp only [r'']; linarith
  have hr''_lt_r' : r'' < r' := by dsimp only [r'', r']; linarith
  have hr'_lt_r₀ : r' < r₀ := by dsimp only [r', r₀]; linarith
  have hr₀_lt_r : r₀ < r := by dsimp only [r₀]; linarith
  have hr'_pos : 0 < r' := by linarith
  have hr₀_pos : 0 < r₀ := by linarith
  set ρ'' : ℝ := Real.rpow (p : ℝ) (-r'')
  set ρ' : ℝ := Real.rpow (p : ℝ) (-r')
  set ρ₀ : ℝ := Real.rpow (p : ℝ) (-r₀)
  set ρ_r : ℝ := Real.rpow (p : ℝ) (-r)
  have hρ''_pos : 0 < ρ'' := Real.rpow_pos_of_pos (p_pos p) _
  have hρ'_pos : 0 < ρ' := Real.rpow_pos_of_pos (p_pos p) _
  have hρ₀_pos : 0 < ρ₀ := Real.rpow_pos_of_pos (p_pos p) _
  have hρr_lt_ρ₀ : ρ_r < ρ₀ := Real.rpow_lt_rpow_of_exponent_lt (one_lt_p p) (by linarith)
  have hρ₀_lt_ρ' : ρ₀ < ρ' := Real.rpow_lt_rpow_of_exponent_lt (one_lt_p p) (by linarith)
  have hρ'_lt_ρ'' : ρ' < ρ'' := Real.rpow_lt_rpow_of_exponent_lt (one_lt_p p) (by linarith)
  have hρ''_lt_1 : ρ'' < 1 := by
    have : Real.rpow (p : ℝ) (-r'') < Real.rpow (p : ℝ) 0 :=
      Real.rpow_lt_rpow_of_exponent_lt (one_lt_p p) (by linarith)
    exact this.trans_eq (Real.rpow_zero _)
  have hρ'_lt_1 : ρ' < 1 := hρ'_lt_ρ''.trans hρ''_lt_1
  have hρ'_mem : ρ' ∈ Set.Ico (Real.rpow (p : ℝ) (-r)) 1 :=
    ⟨(hρr_lt_ρ₀.trans hρ₀_lt_ρ').le, hρ'_lt_1⟩
  have hf_bot_ρ' : Tendsto (fun m : ℕ => coeffAbs p k (f.val (-(m : ℤ))) * ρ' ^ (-(m : ℤ))) atTop (𝓝 0) :=
    (tendsto_atBot_neg_nat_iff _).mp (hf_conv ρ' hρ'_mem).2
  -- Bounds on lambdaTail and muTail at ρ''
  have hlamTail_bdd : ∀ n : ℕ, coeffAbs p k (lambdaTail p k Q N n) * ρ'' ^ n ≤ 1 :=
    lambdaTail_bound_one p k E hMonic hdeg hEis N hr''_pos ha_lt_r''
  have hmuTail_bdd : ∀ n : ℕ, coeffAbs p k (muTail p k Q N n) * ρ'' ^ n ≤ 1 :=
    muTail_bound_one p k Q N hρ''_pos hlamTail_bdd
  -- Step 2: Construct g₁ = (μ_N * f^-)^-
  have hg₁_exists : ∀ m : ℕ, ∃ s : Coeff p k,
      HasSum (fun j : ℕ => WithVal.toVal v (muTail p k Q N j * f.val (-((m + 1 : ℕ) : ℤ) - (j : ℤ))))
        (WithVal.toVal v s) := by
    intro m
    apply exists_hasSum_of_tendsto_zero
    have hratio_lt : ρ' / ρ'' < 1 := (div_lt_one hρ''_pos).mpr hρ'_lt_ρ''
    have h1 : Tendsto (fun j : ℕ =>
        coeffAbs p k (f.val (-((m + 1 + j : ℕ) : ℤ))) * ρ' ^ (-((m + 1 + j : ℕ) : ℤ))) atTop (𝓝 0) :=
      (hf_bot_ρ'.comp (tendsto_add_atTop_nat (m + 1))).congr
        (fun j => by simp only [Function.comp_apply, Nat.add_comm j (m + 1)])
    have h2 : Tendsto (fun j : ℕ =>
        (ρ' ^ (m + 1)) * (coeffAbs p k (f.val (-((m + 1 + j : ℕ) : ℤ))) * ρ' ^ (-((m + 1 + j : ℕ) : ℤ))))
        atTop (𝓝 0) := by
      simpa using h1.const_mul (ρ' ^ (m + 1))
    refine squeeze_zero (fun j => coeffAbs_nonneg p k _) (fun j => ?_) h2
    have hidx : -((m + 1 : ℕ) : ℤ) - (j : ℤ) = -((m + 1 + j : ℕ) : ℤ) := by omega
    rw [hidx, coeffAbs_mul]
    have hmu_le : coeffAbs p k (muTail p k Q N j) ≤ (ρ'' ^ j)⁻¹ := by
      have := hmuTail_bdd j
      rwa [← le_div_iff₀ (pow_pos hρ''_pos j), one_div] at this
    have hpow_le : (ρ'' ^ j)⁻¹ ≤ (ρ' ^ j)⁻¹ :=
      inv_anti₀ (pow_pos hρ'_pos j) (pow_le_pow_left₀ hρ'_pos.le hρ'_lt_ρ''.le j)
    have h3 : coeffAbs p k (muTail p k Q N j) * coeffAbs p k (f.val (-((m + 1 + j : ℕ) : ℤ))) ≤
        (ρ' ^ j)⁻¹ * coeffAbs p k (f.val (-((m + 1 + j : ℕ) : ℤ))) :=
      mul_le_mul_of_nonneg_right (hmu_le.trans hpow_le) (coeffAbs_nonneg p k _)
    refine h3.trans_eq ?_
    rw [zpow_neg, zpow_natCast, pow_add]
    field_simp [hρ'_pos.ne']
    ring
  choose g₁Aux hg₁Aux using hg₁_exists
  let g₁ : ℤ → Coeff p k := fun i => if i < 0 then g₁Aux ((-i).toNat - 1) else 0
  have hg₁_neg : ∀ m : ℕ, g₁ (-((m + 1 : ℕ) : ℤ)) = g₁Aux m := by
    intro m
    dsimp only [g₁]
    rw [if_pos (by omega)]
    have hidx : (-(-((m + 1 : ℕ) : ℤ))).toNat - 1 = m := by omega
    rw [hidx]
  have hg₁_nonneg : ∀ i : ℤ, 0 ≤ i → g₁ i = 0 := by
    intro i hi
    dsimp only [g₁]
    rw [if_neg (not_lt.mpr hi)]
  -- Show |g₁(-m)| ρ'^(-m) → 0 as m → ∞
  have hg₁_tend : Tendsto (fun m : ℕ => coeffAbs p k (g₁ (-(m : ℤ))) * ρ' ^ (-(m : ℤ))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hf_bot_ρ') (ε / 2) (half_pos hε)
    refine ⟨K + 1, fun m hm => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (coeffAbs_nonneg p k _) (zpow_nonneg hρ'_pos.le _))]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [hg₁_neg]
    have hbound : coeffAbs p k (g₁Aux m') ≤ (ε / 2) * ρ' ^ (m' + 1) := by
      refine coeffAbs_le_of_hasSum p k (mul_nonneg (half_pos hε).le (pow_nonneg hρ'_pos.le _))
        (hg₁Aux m') (fun j => ?_)
      have hidx : -((m' + 1 : ℕ) : ℤ) - (j : ℤ) = -((m' + 1 + j : ℕ) : ℤ) := by omega
      rw [hidx, coeffAbs_mul]
      have hmu_le : coeffAbs p k (muTail p k Q N j) ≤ (ρ' ^ j)⁻¹ := by
        have := hmuTail_bdd j
        have h1 : coeffAbs p k (muTail p k Q N j) ≤ (ρ'' ^ j)⁻¹ := by
          rwa [← le_div_iff₀ (pow_pos hρ''_pos j), one_div] at this
        exact h1.trans (inv_anti₀ (pow_pos hρ'_pos j) (pow_le_pow_left₀ hρ'_pos.le hρ'_lt_ρ''.le j))
      have hf_lt := hK (m' + 1 + j) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (coeffAbs_nonneg p k _) (zpow_nonneg hρ'_pos.le _))] at hf_lt
      have hf_le : coeffAbs p k (f.val (-((m' + 1 + j : ℕ) : ℤ))) ≤ (ε / 2) * ρ' ^ (m' + 1 + j) := by
        have := (mul_le_mul_of_nonneg_right hf_lt.le (pow_nonneg hρ'_pos.le (m' + 1 + j)))
        rwa [mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hρ'_pos _).ne', mul_one] at this
      calc coeffAbs p k (muTail p k Q N j) * coeffAbs p k (f.val (-((m' + 1 + j : ℕ) : ℤ)))
          ≤ (ρ' ^ j)⁻¹ * ((ε / 2) * ρ' ^ (m' + 1 + j)) :=
            mul_le_mul hmu_le hf_le (coeffAbs_nonneg p k _) (inv_nonneg.mpr (pow_pos hρ'_pos j).le)
        _ = (ε / 2) * ρ' ^ (m' + 1) := by
            rw [pow_add]
            field_simp [hρ'_pos.ne']
    have hmul := mul_le_mul_of_nonneg_right hbound (zpow_nonneg hρ'_pos.le (-((m' + 1 : ℕ) : ℤ)))
    rw [mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_pos hρ'_pos _).ne', mul_one] at hmul
    rw [zpow_neg, zpow_natCast]
    linarith
  -- Show (λ_N * g₁)(i) = f(i) for all i < 0
  have hlamTail_g₁ : ∀ i : ℤ, i < 0 →
      HasSum (fun j : ℕ => WithVal.toVal v (lambdaTail p k Q N j * g₁ (i - (j : ℤ))))
        (WithVal.toVal v (f.val i)) := by
    intro i hi
    set m : ℕ := (-i).toNat - 1
    have hi_eq : i = -((m + 1 : ℕ) : ℤ) := by omega
    rw [hi_eq]
    let F : ℕ → ℕ → Coeff p k := fun j n =>
      lambdaTail p k Q N j * (muTail p k Q N n * f.val (-((m + 1 + j + n : ℕ) : ℤ)))
    have hG : ∀ j : ℕ,
        HasSum (fun n : ℕ => WithVal.toVal v (F j n))
          (WithVal.toVal v (lambdaTail p k Q N j * g₁ (-((m + 1 : ℕ) : ℤ) - (j : ℤ)))) := by
      intro j
      have hidx : -((m + 1 : ℕ) : ℤ) - (j : ℤ) = -((m + j + 1 : ℕ) : ℤ) := by omega
      rw [hidx, hg₁_neg]
      have h1 := hasSum_mul_left p k (lambdaTail p k Q N j) (hg₁Aux (m + j))
      have hrew : (fun n : ℕ => WithVal.toVal v (F j n)) =
          (fun n : ℕ => WithVal.toVal v (lambdaTail p k Q N j *
            (muTail p k Q N n * f.val (-((m + j + 1 : ℕ) : ℤ) - (n : ℤ))))) := by
        ext n
        dsimp only [F]
        have hidx2 : -((m + 1 + j + n : ℕ) : ℤ) = -((m + j + 1 : ℕ) : ℤ) - (n : ℤ) := by omega
        rw [hidx2]
      rw [hrew]
      exact h1
    have hF_small : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ j n, M ≤ j + n → coeffAbs p k (F j n) < ε := by
      intro ε hε
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hf_bot_ρ') (ε / (ρ' ^ (m + 1)))
        (div_pos hε (pow_pos hρ'_pos _))
      refine ⟨M, fun j n hjn => ?_⟩
      dsimp only [F]
      rw [coeffAbs_mul, coeffAbs_mul]
      have hlam_le : coeffAbs p k (lambdaTail p k Q N j) ≤ (ρ' ^ j)⁻¹ :=
        ((le_div_iff₀ (pow_pos hρ''_pos j)).mpr (hlamTail_bdd j) |>.trans_eq (one_div _)).trans
          (inv_anti₀ (pow_pos hρ'_pos j) (pow_le_pow_left₀ hρ'_pos.le hρ'_lt_ρ''.le j))
      have hmu_le : coeffAbs p k (muTail p k Q N n) ≤ (ρ' ^ n)⁻¹ :=
        ((le_div_iff₀ (pow_pos hρ''_pos n)).mpr (hmuTail_bdd n) |>.trans_eq (one_div _)).trans
          (inv_anti₀ (pow_pos hρ'_pos n) (pow_le_pow_left₀ hρ'_pos.le hρ'_lt_ρ''.le n))
      have hf_lt := hM (m + 1 + j + n) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (coeffAbs_nonneg p k _) (zpow_nonneg hρ'_pos.le _))] at hf_lt
      have hf_lt' : coeffAbs p k (f.val (-((m + 1 + j + n : ℕ) : ℤ))) <
          (ε / ρ' ^ (m + 1)) * ρ' ^ (m + 1 + j + n) := by
        have := mul_lt_mul_of_pos_right hf_lt (pow_pos hρ'_pos (m + 1 + j + n))
        rwa [mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hρ'_pos _).ne', mul_one] at this
      have hprod_le : coeffAbs p k (lambdaTail p k Q N j) *
          (coeffAbs p k (muTail p k Q N n) * coeffAbs p k (f.val (-((m + 1 + j + n : ℕ) : ℤ)))) ≤
          (ρ' ^ j)⁻¹ * ((ρ' ^ n)⁻¹ * coeffAbs p k (f.val (-((m + 1 + j + n : ℕ) : ℤ)))) :=
        mul_le_mul hlam_le (mul_le_mul_of_nonneg_right hmu_le (coeffAbs_nonneg p k _))
          (mul_nonneg (coeffAbs_nonneg p k _) (coeffAbs_nonneg p k _))
          (inv_nonneg.mpr (pow_pos hρ'_pos j).le)
      have hprod_lt : (ρ' ^ j)⁻¹ * ((ρ' ^ n)⁻¹ * coeffAbs p k (f.val (-((m + 1 + j + n : ℕ) : ℤ)))) <
          (ρ' ^ j)⁻¹ * ((ρ' ^ n)⁻¹ * ((ε / ρ' ^ (m + 1)) * ρ' ^ (m + 1 + j + n))) :=
        mul_lt_mul_of_pos_left
          (mul_lt_mul_of_pos_left hf_lt' (inv_pos.mpr (pow_pos hρ'_pos n)))
          (inv_pos.mpr (pow_pos hρ'_pos j))
      refine (lt_of_le_of_lt hprod_le hprod_lt).trans_eq ?_
      rw [pow_add, pow_add]
      field_simp [hρ'_pos.ne']
      ring
    have hdiag : HasSum (fun d : ℕ => WithVal.toVal v (∑ j ∈ Finset.range (d + 1), F j (d - j)))
        (WithVal.toVal v (f.val (-((m + 1 : ℕ) : ℤ)))) := by
      have hdiag_eq : ∀ d : ℕ, ∑ j ∈ Finset.range (d + 1), F j (d - j) =
          if d = 0 then f.val (-((m + 1 : ℕ) : ℤ)) else 0 := by
        intro d
        have h1 : ∑ j ∈ Finset.range (d + 1), F j (d - j) =
            (∑ j ∈ Finset.range (d + 1), lambdaTail p k Q N j * muTail p k Q N (d - j)) *
              f.val (-((m + 1 + d : ℕ) : ℤ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          dsimp only [F]
          have : m + 1 + j + (d - j) = m + 1 + d := by omega
          rw [this, mul_assoc]
        rw [h1, muTail_conv_lambdaTail p k Q hQ0 N d]
        split_ifs with hd
        · subst hd; simp
        · simp
      simp_rw [hdiag_eq]
      rw [hasSum_iff_coeffAbs]
      intro ε hε
      refine ⟨{0}, fun F hF => ?_⟩
      have hsum : ∑ d ∈ F, (if d = 0 then f.val (-((m + 1 : ℕ) : ℤ)) else 0) =
          f.val (-((m + 1 : ℕ) : ℤ)) := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro d _ hd0; simp [hd0]
        · intro hnot; exact absurd (hF (Finset.mem_singleton_self 0)) hnot
      rw [hsum, sub_self, coeffAbs_zero]
      exact hε
    exact hasSum_cauchy_diag p k F _ _ hG hF_small hdiag
  -- Step 3: Multiply g₁ by 1 / φ^j(Q) for j = 0, ..., N - 1 to get g
  have hg_exists : ∀ n : ℕ, n ≤ N → ∃ g : ℤ → Coeff p k,
      (∀ i : ℤ, 0 ≤ i → g i = 0) ∧
      Tendsto (fun m : ℕ => coeffAbs p k (g (-(m : ℤ))) * ρ' ^ (-(m : ℤ))) atTop (𝓝 0) ∧
      (∀ m : ℤ, ∑ a ∈ Finset.range ((prodPhiQ p k Q n).natDegree + 1),
        (prodPhiQ p k Q n).coeff a * g (m - (a : ℤ)) = g₁ m) := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨g₁, hg₁_nonneg, hg₁_tend, fun m => ?_⟩
      simp [prodPhiQ_zero]
    | succ n ih =>
      obtain ⟨g_prev, hg_prev_supp, hg_prev_tend, hg_prev_conv⟩ := ih (Nat.le_of_succ_le hn)
      let A := (phiPoly p k)^[n] Q
      let d := E.natDegree * p ^ n
      have hd_pos : 0 < d := mul_pos hdeg (pow_pos hp.out.pos n)
      have hA_deg : A.natDegree = d := by
        dsimp only [A, d]
        rw [iterate_phiPoly_natDegree, hQdeg]
      have hAd_ne : A.coeff d ≠ 0 := by
        have hAd_abs : coeffAbs p k (A.coeff d) = (p : ℝ) := by
          dsimp only [A, d]
          rw [iterate_phiPoly_coeff, if_pos (dvd_mul_left _ _),
            Nat.mul_div_cancel _ (pow_pos hp.out.pos n), coeffAbs_iterate_frobenius, hQtop]
        rw [← coeffAbs_pos_iff p k, hAd_abs]
        exact p_pos p
      let B := invPolyNeg p k A d
      have hr₀_lt : r₀ < 1 / ((E.natDegree : ℝ) * (p : ℝ) ^ n) :=
        lt_of_lt_of_le hr₀_lt_r (hN_min n (Nat.lt_of_succ_le hn))
      have hB_bdd := invPolyNeg_bound p k E hMonic hdeg hEis n hr₀_pos hr₀_lt
      let g_new := negConv p k B g_prev
      refine ⟨g_new, fun i hi => negConv_eq_zero_of_nonneg p k B g_prev hi, ?_, ?_⟩
      · exact negConv_tendsto_zero p k hρ₀_pos hρ'_pos hρ₀_lt_ρ'
          (mul_nonneg (inv_nonneg.mpr (p_pos p).le) (zpow_nonneg hρ₀_pos.le _))
          hB_bdd hg_prev_tend
      · intro m
        have hprod : prodPhiQ p k Q (n + 1) = prodPhiQ p k Q n * A := by
          rw [prodPhiQ, Finset.prod_range_succ, ← prodPhiQ]
        rw [hprod, ← poly_conv_mul]
        have hinner : ∀ a : ℤ,
            ∑ b ∈ Finset.range (A.natDegree + 1), A.coeff b * g_new (a - (b : ℤ)) = g_prev a := by
          intro a
          rw [hA_deg]
          exact negConv_poly_assoc p k A d hd_pos hAd_ne B g_prev
            (fun i hi => invPolyNeg_eq_zero_of_gt p k A d hi)
            hg_prev_supp
            (fun r => invPolyNeg_conv_eq_delta p k A hd_pos hAd_ne r) a
        have hrew : ∑ a ∈ Finset.range ((prodPhiQ p k Q n).natDegree + 1),
            (prodPhiQ p k Q n).coeff a *
              (∑ b ∈ Finset.range (A.natDegree + 1), A.coeff b * g_new (m - (a : ℤ) - (b : ℤ))) =
            ∑ a ∈ Finset.range ((prodPhiQ p k Q n).natDegree + 1),
              (prodPhiQ p k Q n).coeff a * g_prev (m - (a : ℤ)) := by
          refine Finset.sum_congr rfl (fun a _ => by rw [hinner (m - (a : ℤ))])
        rw [hrew, hg_prev_conv m]
  obtain ⟨g, hg_supp, hg_tend, hg_conv⟩ := hg_exists N le_rfl
  -- Bound |g(-m)| * ρ'^(-m) ≤ M_g
  have hg_bdd : ∃ M_g : ℝ, 0 ≤ M_g ∧ ∀ m : ℕ, coeffAbs p k (g (-(m : ℤ))) * ρ' ^ (-(m : ℤ)) ≤ M_g := by
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hg_tend) 1 zero_lt_one
    let S := (Finset.range (K + 1)).image (fun m : ℕ => coeffAbs p k (g (-(m : ℤ))) * ρ' ^ (-(m : ℤ)))
    have hS : S.Nonempty := by
      dsimp only [S]
      exact (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K)).image _
    refine ⟨max 1 (S.max' hS), le_trans zero_le_one (le_max_left _ _), fun m => ?_⟩
    by_cases hm : m < K + 1
    · exact le_trans (Finset.le_max' S _ (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩))
        (le_max_right _ _)
    · have h1 := hK m (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (coeffAbs_nonneg p k _) (zpow_nonneg hρ'_pos.le _))] at h1
      exact le_trans h1.le (le_max_left _ _)
  obtain ⟨M_g, hMg_nonneg, hMg⟩ := hg_bdd
  -- Step 4: Define lg = λ * g, show lg(i) = f(i) for i < 0, and lg(i) ∈ R^+ for i ≥ 0
  have hlg_exists : ∀ i : ℤ, ∃ s : Coeff p k,
      HasSum (fun j : ℕ => WithVal.toVal v (lambdaCoeff p k Q j * g (i - (j : ℤ))))
        (WithVal.toVal v s) := by
    intro i
    apply exists_hasSum_of_tendsto_zero
    obtain ⟨C_lam, hC_lam, hlam_bdd⟩ := lambdaCoeff_bound p k E hMonic hdeg hEis hρ''_pos hρ''_lt_1
    have hratio_lt : ρ' / ρ'' < 1 := (div_lt_one hρ''_pos).mpr hρ'_lt_ρ''
    have htend : Tendsto (fun j : ℕ => C_lam * M_g * ρ' ^ (-i) * (ρ' / ρ'') ^ j) atTop (𝓝 0) := by
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ'_pos.le hρ''_pos.le) hratio_lt
      simpa using h1.const_mul (C_lam * M_g * ρ' ^ (-i))
    refine squeeze_zero (fun j => coeffAbs_nonneg p k _) (fun j => ?_) htend
    by_cases hij : i - (j : ℤ) < 0
    · rw [coeffAbs_mul]
      set m : ℕ := (-(i - (j : ℤ))).toNat
      have hm_eq : -(m : ℤ) = i - (j : ℤ) := by omega
      have h1 : coeffAbs p k (lambdaCoeff p k Q j) ≤ C_lam / ρ'' ^ j :=
        (le_div_iff₀ (pow_pos hρ''_pos j)).mpr (hlam_bdd j)
      have h2 : coeffAbs p k (g (i - (j : ℤ))) ≤ M_g * ρ' ^ ((j : ℤ) - i) := by
        have hm_eq' : (m : ℤ) = (j : ℤ) - i := by omega
        rw [← hm_eq, ← hm_eq']
        have := mul_le_mul_of_nonneg_right (hMg m) (zpow_nonneg hρ'_pos.le (m : ℤ))
        rwa [mul_assoc, ← zpow_add₀ hρ'_pos.ne', neg_add_cancel, zpow_zero, mul_one] at this
      calc coeffAbs p k (lambdaCoeff p k Q j) * coeffAbs p k (g (i - (j : ℤ)))
          ≤ (C_lam / ρ'' ^ j) * (M_g * ρ' ^ ((j : ℤ) - i)) :=
            mul_le_mul h1 h2 (coeffAbs_nonneg p k _) (div_nonneg hC_lam.le (pow_nonneg hρ''_pos.le j))
        _ = C_lam * M_g * ρ' ^ (-i) * (ρ' / ρ'') ^ j := by
            rw [sub_eq_add_neg, zpow_add₀ hρ'_pos.ne', zpow_natCast, div_pow]
            field_simp [hρ'_pos.ne', hρ''_pos.ne']
    · rw [hg_supp _ (not_lt.mp hij), mul_zero, coeffAbs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hC_lam.le hMg_nonneg) (zpow_nonneg hρ'_pos.le (-i)))
        (pow_nonneg (div_nonneg hρ'_pos.le hρ''_pos.le) j)
  choose lg hlg using hlg_exists
  -- Show lg(i) = f(i) for i < 0 using λ = P_N * λ_N and P_N * g = g₁
  have hlg_eq_f : ∀ i : ℤ, i < 0 → lg i = f.val i := by
    intro i hi
    -- First show for each a ∈ range (deg P_N + 1), HasSum (fun b => λ_N b * g (i - a - b)) ...
    have hshift_exists : ∀ a : ℕ, ∃ s : Coeff p k,
        HasSum (fun b : ℕ => WithVal.toVal v (lambdaTail p k Q N b * g (i - (a : ℤ) - (b : ℤ))))
          (WithVal.toVal v s) := by
      intro a
      apply exists_hasSum_of_tendsto_zero
      have hratio_lt : ρ' / ρ'' < 1 := (div_lt_one hρ''_pos).mpr hρ'_lt_ρ''
      have htend : Tendsto (fun b : ℕ => M_g * ρ' ^ (-(i - (a : ℤ))) * (ρ' / ρ'') ^ b) atTop (𝓝 0) := by
        have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ'_pos.le hρ''_pos.le) hratio_lt
        simpa using h1.const_mul (M_g * ρ' ^ (-(i - (a : ℤ))))
      refine squeeze_zero (fun b => coeffAbs_nonneg p k _) (fun b => ?_) htend
      have hneg : i - (a : ℤ) - (b : ℤ) < 0 := by omega
      set m : ℕ := (-(i - (a : ℤ) - (b : ℤ))).toNat
      have hm_eq : -(m : ℤ) = i - (a : ℤ) - (b : ℤ) := by omega
      rw [coeffAbs_mul]
      have h1 : coeffAbs p k (lambdaTail p k Q N b) ≤ 1 / ρ'' ^ b :=
        (le_div_iff₀ (pow_pos hρ''_pos b)).mpr (hlamTail_bdd b)
      have h2 : coeffAbs p k (g (i - (a : ℤ) - (b : ℤ))) ≤ M_g * ρ' ^ ((b : ℤ) - (i - (a : ℤ))) := by
        have hm_eq' : (m : ℤ) = (b : ℤ) - (i - (a : ℤ)) := by omega
        rw [← hm_eq, ← hm_eq']
        have := mul_le_mul_of_nonneg_right (hMg m) (zpow_nonneg hρ'_pos.le (m : ℤ))
        rwa [mul_assoc, ← zpow_add₀ hρ'_pos.ne', neg_add_cancel, zpow_zero, mul_one] at this
      calc coeffAbs p k (lambdaTail p k Q N b) * coeffAbs p k (g (i - (a : ℤ) - (b : ℤ)))
          ≤ (1 / ρ'' ^ b) * (M_g * ρ' ^ ((b : ℤ) - (i - (a : ℤ)))) :=
            mul_le_mul h1 h2 (coeffAbs_nonneg p k _) (div_nonneg zero_le_one (pow_nonneg hρ''_pos.le b))
        _ = M_g * ρ' ^ (-(i - (a : ℤ))) * (ρ' / ρ'') ^ b := by
            rw [sub_eq_add_neg, zpow_add₀ hρ'_pos.ne', zpow_natCast, div_pow]
            field_simp [hρ'_pos.ne', hρ''_pos.ne']
    choose sTail hsTail using hshift_exists
    -- Combine via finset sum over a ∈ range (deg P_N + 1)
    let D := (prodPhiQ p k Q N).natDegree
    have hsum1 : HasSum (fun n : ℕ => WithVal.toVal v (lambdaCoeff p k Q n * g (i - (n : ℤ))))
        (WithVal.toVal v (∑ a ∈ Finset.range (D + 1), (prodPhiQ p k Q N).coeff a * sTail a)) := by
      have hterm : ∀ n : ℕ, lambdaCoeff p k Q n * g (i - (n : ℤ)) =
          ∑ a ∈ Finset.range (D + 1),
            if a ≤ n then (prodPhiQ p k Q N).coeff a *
              (lambdaTail p k Q N (n - a) * g (i - (a : ℤ) - ((n - a : ℕ) : ℤ))) else 0 := by
        intro n
        rw [lambdaCoeff_eq_conv_prodPhiQ_lambdaTail p k Q hQ0 N n, Finset.sum_mul]
        -- Compare range (n + 1) and range (D + 1)
        have h1 : ∑ a ∈ Finset.range (n + 1),
            (prodPhiQ p k Q N).coeff a * lambdaTail p k Q N (n - a) * g (i - (n : ℤ)) =
            ∑ a ∈ Finset.range (min (n + 1) (D + 1)),
            (prodPhiQ p k Q N).coeff a * lambdaTail p k Q N (n - a) * g (i - (n : ℤ)) := by
          symm
          refine Finset.sum_subset (Finset.range_mono (min_le_left _ _)) (fun a ha hnot => ?_)
          have ha_gt : D < a := by
            rw [Finset.mem_range] at ha hnot
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt ha_gt, zero_mul, zero_mul]
        rw [h1]
        symm
        have h2 : ∑ a ∈ Finset.range (D + 1),
            (if a ≤ n then (prodPhiQ p k Q N).coeff a *
              (lambdaTail p k Q N (n - a) * g (i - (a : ℤ) - ((n - a : ℕ) : ℤ))) else 0) =
            ∑ a ∈ Finset.range (min (n + 1) (D + 1)),
            (if a ≤ n then (prodPhiQ p k Q N).coeff a *
              (lambdaTail p k Q N (n - a) * g (i - (a : ℤ) - ((n - a : ℕ) : ℤ))) else 0) := by
          symm
          refine Finset.sum_subset (Finset.range_mono (min_le_right _ _)) (fun a ha hnot => ?_)
          have ha_gt : ¬ a ≤ n := by
            rw [Finset.mem_range] at ha hnot
            omega
          rw [if_neg ha_gt]
        rw [h2]
        refine Finset.sum_congr rfl (fun a ha => ?_)
        have ha_le : a ≤ n := by
          rw [Finset.mem_range] at ha; omega
        rw [if_pos ha_le]
        have hidx : i - (a : ℤ) - ((n - a : ℕ) : ℤ) = i - (n : ℤ) := by omega
        rw [hidx, mul_assoc]
      simp_rw [hterm]
      refine hasSum_finset_sum p k (Finset.range (D + 1)) _ _ (fun a _ => ?_)
      have hmul := hasSum_mul_left p k ((prodPhiQ p k Q N).coeff a) (hsTail a)
      have hsh := hasSum_shift p k a hmul
      have hfun : (fun n : ℕ => WithVal.toVal v (if a ≤ n then (prodPhiQ p k Q N).coeff a *
            (lambdaTail p k Q N (n - a) * g (i - (a : ℤ) - ((n - a : ℕ) : ℤ))) else 0)) =
          (fun n : ℕ => WithVal.toVal (coeffValuation p k) (if a ≤ n then (prodPhiQ p k Q N).coeff a *
            (lambdaTail p k Q N (n - a) * g (i - (a : ℤ) - ((n - a : ℕ) : ℤ))) else 0)) := by
        ext n
        split_ifs <;> rfl
      rw [hfun]
      exact hsh
    have hsum2 : HasSum (fun b : ℕ => WithVal.toVal v (lambdaTail p k Q N b * g₁ (i - (b : ℤ))))
        (WithVal.toVal v (∑ a ∈ Finset.range (D + 1), (prodPhiQ p k Q N).coeff a * sTail a)) := by
      have hterm : ∀ b : ℕ, lambdaTail p k Q N b * g₁ (i - (b : ℤ)) =
          ∑ a ∈ Finset.range (D + 1), (prodPhiQ p k Q N).coeff a *
            (lambdaTail p k Q N b * g (i - (a : ℤ) - (b : ℤ))) := by
        intro b
        rw [← hg_conv (i - (b : ℤ)), Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have : i - (b : ℤ) - (a : ℤ) = i - (a : ℤ) - (b : ℤ) := by ring
        rw [this]; ring
      simp_rw [hterm]
      refine hasSum_finset_sum p k (Finset.range (D + 1)) _ _ (fun a _ => ?_)
      exact hasSum_mul_left p k ((prodPhiQ p k Q N).coeff a) (hsTail a)
    have heq1 := hasSum_unique p k (hlg i) hsum1
    have heq2 := hasSum_unique p k hsum2 (hlamTail_g₁ i hi)
    exact heq1.trans heq2
  -- Define h = f - lg, prove h(i) = 0 for i < 0, and h ∈ R^+
  let h : ℤ → Coeff p k := fun i => f.val i - lg i
  have hh_neg : ∀ i < 0, h i = 0 := by
    intro i hi
    dsimp only [h]
    rw [hlg_eq_f i hi, sub_self]
  have hh_bdd_all : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, coeffAbs p k (h m) * ρ ^ m ≤ M := by
    intro ρ hρ0 hρ1
    -- Pick ρ₁ = max ρ ρ' ∈ [p^{-r}, 1)
    let ρ₁ := max ρ ρ'
    have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le hρ0 (le_max_left _ _)
    have hρ₁_lt1 : ρ₁ < 1 := max_lt hρ1 hρ'_lt_1
    have hρ₁_mem : ρ₁ ∈ Set.Ico (Real.rpow (p : ℝ) (-r)) 1 :=
      ⟨le_trans hρ'_mem.1 (le_max_right _ _), hρ₁_lt1⟩
    -- Bound |f m| * ρ₁^m ≤ M_f
    have hf_top : Tendsto (fun m : ℕ => coeffAbs p k (f.val m) * ρ₁ ^ m) atTop (𝓝 0) := by
      have := (tendsto_atTop_nat_iff _).mp (hf_conv ρ₁ hρ₁_mem).1
      simpa using this
    have hf_bdd : ∃ M_f : ℝ, 0 ≤ M_f ∧ ∀ m : ℕ, coeffAbs p k (f.val m) * ρ₁ ^ m ≤ M_f := by
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hf_top) 1 zero_lt_one
      let S := (Finset.range (K + 1)).image (fun m : ℕ => coeffAbs p k (f.val m) * ρ₁ ^ m)
      have hS : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ K))⟩
      refine ⟨max 1 (S.max' hS), le_trans zero_le_one (le_max_left _ _), fun m => ?_⟩
      by_cases hm : m < K + 1
      · exact le_trans (Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hm)))
          (le_max_right _ _)
      · have h1 := hK m (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (coeffAbs_nonneg p k _) (pow_nonneg hρ₁_pos.le _))] at h1
        exact le_trans h1.le (le_max_left _ _)
    obtain ⟨M_f, hMf_nonneg, hMf⟩ := hf_bdd
    -- Bound |lg m| * ρ₁^m ≤ C_lam * M_g
    obtain ⟨C_lam, hC_lam, hlam_bdd⟩ := lambdaCoeff_bound p k E hMonic hdeg hEis hρ₁_pos hρ₁_lt1
    have hlg_bdd : ∀ m : ℕ, coeffAbs p k (lg m) * ρ₁ ^ m ≤ C_lam * M_g := by
      intro m
      have hle : coeffAbs p k (lg m) ≤ (C_lam * M_g) / ρ₁ ^ m := by
        refine coeffAbs_le_of_hasSum p k (div_nonneg (mul_nonneg hC_lam.le hMg_nonneg) (pow_nonneg hρ₁_pos.le m))
          (hlg m) (fun j => ?_)
        by_cases hmj : (m : ℤ) - (j : ℤ) < 0
        · set t : ℕ := (-((m : ℤ) - (j : ℤ))).toNat
          have ht_eq : -(t : ℤ) = (m : ℤ) - (j : ℤ) := by omega
          rw [coeffAbs_mul, le_div_iff₀ (pow_pos hρ₁_pos m)]
          have hpow : ρ₁ ^ m = ρ₁ ^ j * ρ₁ ^ ((m : ℤ) - (j : ℤ)) := by
            rw [zpow_sub₀ hρ₁_pos.ne', zpow_natCast, zpow_natCast]
            field_simp [hρ₁_pos.ne']
          rw [hpow]
          have hrearr : coeffAbs p k (lambdaCoeff p k Q j) * coeffAbs p k (g ((m : ℤ) - (j : ℤ))) *
              (ρ₁ ^ j * ρ₁ ^ ((m : ℤ) - (j : ℤ))) =
              (coeffAbs p k (lambdaCoeff p k Q j) * ρ₁ ^ j) *
              (coeffAbs p k (g ((m : ℤ) - (j : ℤ))) * ρ₁ ^ ((m : ℤ) - (j : ℤ))) := by
            ring
          rw [hrearr]
          have hg_le : coeffAbs p k (g ((m : ℤ) - (j : ℤ))) * ρ₁ ^ ((m : ℤ) - (j : ℤ)) ≤ M_g := by
            rw [← ht_eq]
            have hρ_le : ρ₁ ^ (-(t : ℤ)) ≤ ρ' ^ (-(t : ℤ)) := by
              rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
              exact inv_anti₀ (pow_pos hρ'_pos t) (pow_le_pow_left₀ hρ'_pos.le (le_max_right ρ ρ') t)
            exact (mul_le_mul_of_nonneg_left hρ_le (coeffAbs_nonneg p k _)).trans (hMg t)
          exact mul_le_mul (hlam_bdd j) hg_le
            (mul_nonneg (coeffAbs_nonneg p k _) (zpow_nonneg hρ₁_pos.le _)) hC_lam.le
        · rw [hg_supp _ (not_lt.mp hmj), mul_zero, coeffAbs_zero]
          exact div_nonneg (mul_nonneg hC_lam.le hMg_nonneg) (pow_nonneg hρ₁_pos.le m)
      exact (mul_le_mul_of_nonneg_right hle (pow_nonneg hρ₁_pos.le m)).trans_eq
        (div_mul_cancel₀ _ (pow_pos hρ₁_pos m).ne')
    refine ⟨max M_f (C_lam * M_g), le_trans hMf_nonneg (le_max_left _ _), fun m => ?_⟩
    have hρ_le : ρ ^ m ≤ ρ₁ ^ m := pow_le_pow_left₀ hρ0.le (le_max_left ρ ρ') m
    have hsub : coeffAbs p k (h m) ≤ max (coeffAbs p k (f.val m)) (coeffAbs p k (lg m)) :=
      coeffAbs_sub_le_max p k _ _
    calc coeffAbs p k (h m) * ρ ^ m
        ≤ coeffAbs p k (h m) * ρ₁ ^ m := mul_le_mul_of_nonneg_left hρ_le (coeffAbs_nonneg p k _)
      _ ≤ max (coeffAbs p k (f.val m)) (coeffAbs p k (lg m)) * ρ₁ ^ m :=
          mul_le_mul_of_nonneg_right hsub (pow_nonneg hρ₁_pos.le m)
      _ = max (coeffAbs p k (f.val m) * ρ₁ ^ m) (coeffAbs p k (lg m) * ρ₁ ^ m) :=
          max_mul_of_nonneg _ _ (pow_nonneg hρ₁_pos.le m)
      _ ≤ max M_f (C_lam * M_g) := max_le_max (hMf m) (hlg_bdd m)
  -- Step 5: Solve (c φ - 1)(x) = h with x ∈ R^+
  have hx_exists : ∀ i : ℤ, ∃ s : Coeff p k,
      HasSum (fun n : ℕ => WithVal.toVal v (-(posTerm p k Q h n i))) (WithVal.toVal v s) := by
    intro i
    apply exists_hasSum_of_tendsto_zero
    by_cases hi : i < 0
    · have h0 : ∀ n, coeffAbs p k (-(posTerm p k Q h n i)) = 0 := fun n => by
        rw [posTerm_eq_zero_of_neg p k Q h hh_neg n hi, neg_zero, coeffAbs_zero]
      simp_rw [h0]
      exact tendsto_const_nhds
    · set m : ℕ := i.toNat
      have hm_eq : (m : ℤ) = i := Int.toNat_of_nonneg (not_lt.mp hi)
      rw [← hm_eq]
      obtain ⟨M, hM, hh_bdd⟩ := hh_bdd_all (1 / 2) (by norm_num) (by norm_num)
      obtain ⟨C, hC, hterm_bdd⟩ := posTerm_bound p k E hMonic hdeg hEis h hh_neg
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hM hh_bdd
      have htend : Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ n * (C * M / (1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
        have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (p_pos p).le)
          (inv_lt_one_of_one_lt₀ (one_lt_p p))
        simpa using h1.mul_const (C * M / (1 / 2 : ℝ) ^ m)
      refine squeeze_zero (fun n => coeffAbs_nonneg p k _) (fun n => ?_) htend
      rw [coeffAbs_neg]
      have h1 := hterm_bdd n m
      have h2 := (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m)).mpr h1
      refine h2.trans_eq ?_
      rw [inv_pow]; ring
  choose x_val hx_sum using hx_exists
  -- Prove x_val ∈ Robba p k
  have hx_neg : ∀ i < 0, x_val i = 0 := by
    intro i hi
    have h0 : HasSum (fun n : ℕ => WithVal.toVal v (-(posTerm p k Q h n i))) (WithVal.toVal v 0) := by
      rw [hasSum_iff_coeffAbs]
      intro ε hε
      refine ⟨∅, fun F _ => ?_⟩
      have hs : ∑ n ∈ F, -(posTerm p k Q h n i) = 0 := Finset.sum_eq_zero (fun n _ => by
        rw [posTerm_eq_zero_of_neg p k Q h hh_neg n hi, neg_zero])
      rw [hs, sub_zero, coeffAbs_zero]
      exact hε
    exact hasSum_unique p k (hx_sum i) h0
  have hx_robba : ∃ r_x : ℝ, 0 < r_x ∧
      ∀ ρ : ℝ, ρ ∈ Set.Ico (Real.rpow (p : ℝ) (-r_x)) 1 →
        Tendsto (fun i : ℤ => coeffAbs p k (x_val i) * ρ ^ i) atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun i : ℤ => coeffAbs p k (x_val i) * ρ ^ i) atBot (𝓝 (0 : ℝ)) := by
    refine ⟨1, zero_lt_one, fun ρ hρ => ?_⟩
    have hρ0 : 0 < ρ := lt_of_lt_of_le (Real.rpow_pos_of_pos (p_pos p) _) hρ.1
    have hρ1 : ρ < 1 := hρ.2
    constructor
    · rw [tendsto_atTop_nat_iff]
      -- Pick ρ₁ = (ρ + 1) / 2 ∈ (ρ, 1)
      let ρ₁ := (ρ + 1) / 2
      have hρ₁0 : 0 < ρ₁ := by dsimp only [ρ₁]; linarith
      have hρ₁1 : ρ₁ < 1 := by dsimp only [ρ₁]; linarith
      have hρ_lt_ρ₁ : ρ < ρ₁ := by dsimp only [ρ₁]; linarith
      obtain ⟨M, hM, hh_bdd⟩ := hh_bdd_all ρ₁ hρ₁0 hρ₁1
      obtain ⟨C, hC, hterm_bdd⟩ := posTerm_bound p k E hMonic hdeg hEis h hh_neg hρ₁0 hρ₁1 hM hh_bdd
      have hratio_lt : ρ / ρ₁ < 1 := (div_lt_one hρ₁0).mpr hρ_lt_ρ₁
      have htend : Tendsto (fun m : ℕ => (C * M) * (ρ / ρ₁) ^ m) atTop (𝓝 0) := by
        have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ0.le hρ₁0.le) hratio_lt
        simpa using h1.const_mul (C * M)
      refine squeeze_zero (fun m => mul_nonneg (coeffAbs_nonneg p k _) (zpow_nonneg hρ0.le _))
        (fun m => ?_) htend
      have hle : coeffAbs p k (x_val m) ≤ (C * M) / ρ₁ ^ m := by
        refine coeffAbs_le_of_hasSum p k (div_nonneg (mul_nonneg hC.le hM) (pow_nonneg hρ₁0.le m))
          (hx_sum m) (fun n => ?_)
        rw [coeffAbs_neg, le_div_iff₀ (pow_pos hρ₁0 m)]
        refine (hterm_bdd n m).trans ?_
        have hpinv : ((p : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_lt_p p).le)
        calc ((p : ℝ) ^ n)⁻¹ * C * M ≤ 1 * C * M := by gcongr
          _ = C * M := by rw [one_mul]
      rw [zpow_natCast]
      calc coeffAbs p k (x_val m) * ρ ^ m
          ≤ ((C * M) / ρ₁ ^ m) * ρ ^ m := mul_le_mul_of_nonneg_right hle (pow_nonneg hρ0.le m)
        _ = (C * M) * (ρ / ρ₁) ^ m := by rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
    · rw [tendsto_atBot_neg_nat_iff]
      refine tendsto_atTop_of_eventually_const (i₀ := 1) (fun m hm => ?_)
      rw [hx_neg (-(m : ℤ)) (by omega), coeffAbs_zero, zero_mul]
  -- Prove cPhiSubCoeff Q x_val i = h i for all i : ℤ
  have hcPhi_x : ∀ i : ℤ, cPhiSubCoeff p k Q x_val i = h i := by
    intro i
    -- Show HasSum (fun n => -(posTerm (n+1) i - posTerm n i)) (cPhiSubCoeff Q x_val i)
    have hsum_cPhi : HasSum (fun n : ℕ => WithVal.toVal v (-(posTerm p k Q h (n + 1) i) - (-(posTerm p k Q h n i))))
        (WithVal.toVal v (cPhiSubCoeff p k Q x_val i)) := by
      have h1 : HasSum (fun n : ℕ => WithVal.toVal v (-(posTerm p k Q h (n + 1) i)))
          (WithVal.toVal v ((p : Coeff p k) *
            ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * phiCoeff p k x_val (i - (j : ℤ)))) := by
        have hrew : ∀ n : ℕ, -(posTerm p k Q h (n + 1) i) =
            (p : Coeff p k) * ∑ j ∈ Finset.range (Q.natDegree + 1),
              Q.coeff j * phiCoeff p k (fun m => -(posTerm p k Q h n m)) (i - (j : ℤ)) := by
          intro n
          have hphi_neg : ∀ m, phiCoeff p k (fun r => -(posTerm p k Q h n r)) m =
              -phiCoeff p k (posTerm p k Q h n) m := by
            intro m
            simp only [phiCoeff]
            split_ifs
            · rw [map_neg]
            · rw [neg_zero]
          simp_rw [hphi_neg, mul_neg, Finset.sum_neg_distrib, mul_neg]
          rw [cPhi_posTerm]
        simp_rw [hrew]
        refine hasSum_mul_left p k (p : Coeff p k) ?_
        refine hasSum_finset_sum p k (Finset.range (Q.natDegree + 1)) _ _ (fun j _ => ?_)
        refine hasSum_mul_left p k (Q.coeff j) ?_
        simp only [phiCoeff]
        split_ifs with hdiv
        · exact hasSum_frobenius p k (hx_sum ((i - (j : ℤ)) / (p : ℤ)))
        · rw [hasSum_iff_coeffAbs]
          intro ε hε
          exact ⟨∅, fun _ _ => by simpa [coeffAbs_zero] using hε⟩
      exact hasSum_sub p k h1 (hx_sum i)
    -- Also show telescoping sum equals h i
    have htend_pos : Tendsto (fun n : ℕ => coeffAbs p k (-(posTerm p k Q h n i))) atTop (𝓝 0) := by
      by_cases hi : i < 0
      · have h0 : ∀ n, coeffAbs p k (-(posTerm p k Q h n i)) = 0 := fun n => by
          rw [posTerm_eq_zero_of_neg p k Q h hh_neg n hi, neg_zero, coeffAbs_zero]
        simp_rw [h0]
        exact tendsto_const_nhds
      · set m : ℕ := i.toNat
        have hm_eq : (m : ℤ) = i := Int.toNat_of_nonneg (not_lt.mp hi)
        rw [← hm_eq]
        obtain ⟨M, hM, hh_bdd⟩ := hh_bdd_all (1 / 2) (by norm_num) (by norm_num)
        obtain ⟨C, hC, hterm_bdd⟩ := posTerm_bound p k E hMonic hdeg hEis h hh_neg
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hM hh_bdd
        have htend : Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ n * (C * M / (1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
          have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (p_pos p).le)
            (inv_lt_one_of_one_lt₀ (one_lt_p p))
          simpa using h1.mul_const (C * M / (1 / 2 : ℝ) ^ m)
        refine squeeze_zero (fun n => coeffAbs_nonneg p k _) (fun n => ?_) htend
        rw [coeffAbs_neg]
        have h1 := hterm_bdd n m
        have h2 := (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m)).mpr h1
        refine h2.trans_eq ?_
        rw [inv_pow]; ring
    have htele := hasSum_telescope p k (fun n => -(posTerm p k Q h n i)) htend_pos
    rw [posTerm_zero, neg_neg] at htele
    exact hasSum_unique p k hsum_cPhi htele
  -- Step 6: Construct y ∈ Robba p k with -(m * y m) = g m
  let y_val : ℤ → Coeff p k := fun i => if i = 0 then 0 else -(g i / (i : Coeff p k))
  have hy_robba : ∃ r_y : ℝ, 0 < r_y ∧
      ∀ ρ : ℝ, ρ ∈ Set.Ico (Real.rpow (p : ℝ) (-r_y)) 1 →
        Tendsto (fun i : ℤ => coeffAbs p k (y_val i) * ρ ^ i) atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun i : ℤ => coeffAbs p k (y_val i) * ρ ^ i) atBot (𝓝 (0 : ℝ)) := by
    refine ⟨r' / 2, half_pos hr'_pos, fun ρ hρ => ?_⟩
    have hρ_pos : 0 < ρ := lt_of_lt_of_le (Real.rpow_pos_of_pos (p_pos p) _) hρ.1
    have hρ'_lt_ρ : ρ' < ρ := by
      have h1 : Real.rpow (p : ℝ) (-r') < Real.rpow (p : ℝ) (-(r' / 2)) :=
        Real.rpow_lt_rpow_of_exponent_lt (one_lt_p p) (by linarith)
      exact lt_of_lt_of_le h1 hρ.1
    constructor
    · rw [tendsto_atTop_nat_iff]
      refine tendsto_atTop_of_eventually_const (i₀ := 0) (fun m _ => ?_)
      dsimp only [y_val]
      split_ifs with hm0
      · rw [coeffAbs_zero, zero_mul]
      · rw [hg_supp m (Nat.cast_nonneg m), zero_div, neg_zero, coeffAbs_zero, zero_mul]
    · rw [tendsto_atBot_neg_nat_iff]
      have hratio_lt : ρ' / ρ < 1 := (div_lt_one hρ_pos).mpr hρ'_lt_ρ
      have hratio_nonneg : 0 ≤ ρ' / ρ := div_nonneg hρ'_pos.le hρ_pos.le
      -- m * (ρ' / ρ)^m → 0
      have htend_m : Tendsto (fun m : ℕ => M_g * ((m : ℝ) * (ρ' / ρ) ^ m)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ => (m : ℝ) * (ρ' / ρ) ^ m) atTop (𝓝 0) := by
          simpa using tendsto_self_mul_const_pow_of_lt_one hratio_nonneg hratio_lt
        simpa using h1.const_mul M_g
      refine squeeze_zero (fun m => mul_nonneg (coeffAbs_nonneg p k _) (zpow_nonneg hρ_pos.le _))
        (fun m => ?_) htend_m
      rcases m with _ | m
      · simp [y_val, coeffAbs_zero]
      · dsimp only [y_val]
        have hne : (-((m + 1 : ℕ) : ℤ)) ≠ 0 := by omega
        rw [if_neg hne, coeffAbs_neg, coeffAbs_div, Int.cast_neg, coeffAbs_neg, Int.cast_natCast]
        have hm_inv : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ coeffAbs p k (((m + 1 : ℕ) : Coeff p k)) :=
          natCast_inv_le_coeffAbs p k (m + 1) (Nat.succ_ne_zero m)
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
        have habs_div : coeffAbs p k (g (-((m + 1 : ℕ) : ℤ))) /
            coeffAbs p k (((m + 1 : ℕ) : Coeff p k)) ≤
            coeffAbs p k (g (-((m + 1 : ℕ) : ℤ))) * ((m + 1 : ℕ) : ℝ) := by
          rw [div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ (coeffAbs_nonneg p k _)
          have h1 := inv_anti₀ (inv_pos.mpr hm_pos) hm_inv
          rwa [inv_inv] at h1
        have h1 : coeffAbs p k (g (-((m + 1 : ℕ) : ℤ))) /
            coeffAbs p k (((m + 1 : ℕ) : Coeff p k)) * ρ ^ (-((m + 1 : ℕ) : ℤ)) ≤
            (coeffAbs p k (g (-((m + 1 : ℕ) : ℤ))) * ρ' ^ (-((m + 1 : ℕ) : ℤ))) *
              (((m + 1 : ℕ) : ℝ) * (ρ' / ρ) ^ (m + 1)) := by
          refine (mul_le_mul_of_nonneg_right habs_div (zpow_nonneg hρ_pos.le _)).trans_eq ?_
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow]
          field_simp [hρ'_pos.ne', hρ_pos.ne']
        exact h1.trans (mul_le_mul_of_nonneg_right (hMg (m + 1))
          (mul_nonneg hm_pos.le (pow_nonneg hratio_nonneg _)))
  -- Final assembly
  refine ⟨⟨x_val, hx_robba⟩, ⟨y_val, hy_robba⟩, fun i => ?_⟩
  have hterm_eq : ∀ j : ℕ,
      -(lambdaCoeff p k Q j * ((i - (j : ℤ) : ℤ) : Coeff p k) * y_val (i - (j : ℤ))) =
      lambdaCoeff p k Q j * g (i - (j : ℤ)) := by
    intro j
    set m : ℤ := i - (j : ℤ)
    dsimp only [y_val]
    by_cases hm0 : m = 0
    · rw [if_pos hm0, hm0, hg_supp 0 le_rfl]
      simp
    · rw [if_neg hm0]
      have : CharZero (Coeff p k) := charZero_coeff p k
      have hm_ne : (m : Coeff p k) ≠ 0 := Int.cast_ne_zero.mpr hm0
      rw [mul_neg, neg_neg, mul_assoc, mul_div_cancel₀ _ hm_ne]
  have hrhs_eq : f.val i - cPhiSubCoeff p k Q x_val i = lg i := by
    rw [hcPhi_x i]
    dsimp only [h]
    ring
  simpa only [hterm_eq, hrhs_eq] using hlg i

end MainProof

end OMA.P_mo_390160

theorem OMA.solution : type_of% @OMA.S_mo_390160.main :=
  OMA.P_mo_390160.main_proof


