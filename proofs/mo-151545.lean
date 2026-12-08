import OMAStatements.S_mo_151545

open OMA.S_mo_151545 MvPolynomial

namespace OMA.P_mo_151545

lemma ker_map_constantCoeff {K : Type*} [Field K] {n m : ℕ} :
    RingHom.ker (MvPolynomial.map (constantCoeff : MvPolynomial (Fin m) K →+* K) :
      MvPolynomial (Fin n) (MvPolynomial (Fin m) K) →+* MvPolynomial (Fin n) K) =
    (RingHom.ker (constantCoeff : MvPolynomial (Fin m) K →+* K)).map
      (algebraMap (MvPolynomial (Fin m) K) (MvPolynomial (Fin n) (MvPolynomial (Fin m) K))) := by
  apply le_antisymm
  · intro p hp
    rw [RingHom.mem_ker] at hp
    rw [p.as_sum]
    apply Ideal.sum_mem
    intro d _
    have hc : constantCoeff (p.coeff d) = 0 := by
      have h := congr_arg (fun q => MvPolynomial.coeff d q) hp
      simpa [MvPolynomial.coeff_map] using h
    have hmem : p.coeff d ∈ RingHom.ker (constantCoeff : MvPolynomial (Fin m) K →+* K) := hc
    have hC : MvPolynomial.C (p.coeff d) ∈
        (RingHom.ker (constantCoeff : MvPolynomial (Fin m) K →+* K)).map
          (algebraMap (MvPolynomial (Fin m) K) (MvPolynomial (Fin n) (MvPolynomial (Fin m) K))) :=
      Ideal.mem_map_of_mem _ hmem
    rw [MvPolynomial.monomial_eq]
    exact Ideal.mul_mem_right _ _ hC
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [RingHom.mem_ker] at ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change MvPolynomial.map constantCoeff (MvPolynomial.C a) = 0
    rw [MvPolynomial.map_C, ha, map_zero]

lemma mem_mul_span_range_iff {S : Type*} [CommRing S] {r : ℕ}
    (M : Ideal S) (f : Fin r → S) (x : S) :
    x ∈ M * Ideal.span (Set.range f) ↔
      ∃ h : Fin r → S, (∀ i, h i ∈ M) ∧ x = ∑ i, h i * f i := by
  constructor
  · intro hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro m hm y hy
      obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hy
      refine ⟨fun i => m * c i, fun i => M.mul_mem_right (c i) hm, ?_⟩
      simp [Finset.mul_sum, mul_assoc]
    · rintro _ _ ⟨h₁, hh₁, rfl⟩ ⟨h₂, hh₂, rfl⟩
      refine ⟨fun i => h₁ i + h₂ i, fun i => M.add_mem (hh₁ i) (hh₂ i), ?_⟩
      simp [add_mul, Finset.sum_add_distrib]
  · rintro ⟨h, hh, rfl⟩
    refine Ideal.sum_mem _ fun i _ => ?_
    exact Ideal.mul_mem_mul (hh i) (Ideal.subset_span ⟨i, rfl⟩)

lemma mem_ideal_map_exists_sum {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (I : Ideal R) {x : S} (hx : x ∈ I.map φ) :
    ∃ (k : ℕ) (a : Fin k → R) (u : Fin k → S), (∀ j, a j ∈ I) ∧ x = ∑ j, φ (a j) * u j := by
  rw [Ideal.map] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨1, fun _ => a, fun _ => 1, fun _ => ha, by simp⟩
  · exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  · rintro _ _ _ _ ⟨k₁, a₁, u₁, ha₁, rfl⟩ ⟨k₂, a₂, u₂, ha₂, rfl⟩
    refine ⟨k₁ + k₂, Fin.append a₁ a₂, Fin.append u₁ u₂, ?_, ?_⟩
    · intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa using ha₁ i
      · simpa using ha₂ i
    · rw [Fin.sum_univ_add]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp
  · rintro s _ _ ⟨k, a, u, ha, rfl⟩
    refine ⟨k, a, fun j => s * u j, ha, ?_⟩
    simp [Finset.mul_sum, mul_left_comm]

lemma rel_lift_iff_inter_le_mul {K : Type*} [Field K] {n m r : ℕ}
    (f : Fin r → MvPolynomial (Fin n) (MvPolynomial (Fin m) K)) :
    (∀ g : Fin r → MvPolynomial (Fin n) K,
        ∑ i, g i * MvPolynomial.map constantCoeff (f i) = 0 →
        ∃ G : Fin r → MvPolynomial (Fin n) (MvPolynomial (Fin m) K),
          ∑ i, G i * f i = 0 ∧ ∀ i, MvPolynomial.map constantCoeff (G i) = g i) ↔
    Ideal.span (Set.range f) ⊓
      (RingHom.ker (constantCoeff : MvPolynomial (Fin m) K →+* K)).map
        (algebraMap (MvPolynomial (Fin m) K) (MvPolynomial (Fin n) (MvPolynomial (Fin m) K))) ≤
      (RingHom.ker (constantCoeff : MvPolynomial (Fin m) K →+* K)).map
        (algebraMap (MvPolynomial (Fin m) K) (MvPolynomial (Fin n) (MvPolynomial (Fin m) K))) *
      Ideal.span (Set.range f) := by
  let R := MvPolynomial (Fin m) K
  let S := MvPolynomial (Fin n) R
  let I : Ideal S := Ideal.span (Set.range f)
  let π₀ : S →+* MvPolynomial (Fin n) K := MvPolynomial.map constantCoeff
  let mS : Ideal S := (RingHom.ker (constantCoeff : R →+* K)).map (algebraMap R S)
  have hker : RingHom.ker π₀ = mS := ker_map_constantCoeff
  constructor
  · intro h s hs
    obtain ⟨hsI, hsmS⟩ := hs
    obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hsI
    have hsum : ∑ i, π₀ (a i) * π₀ (f i) = 0 := by
      have : π₀ (∑ i, a i * f i) = 0 := by
        rw [← RingHom.mem_ker, hker]
        exact hsmS
      simpa [map_sum, map_mul] using this
    obtain ⟨G, hGsum, hGmap⟩ := h (fun i => π₀ (a i)) hsum
    rw [mem_mul_span_range_iff]
    refine ⟨fun i => a i - G i, fun i => ?_, ?_⟩
    · change a i - G i ∈ mS
      rw [← hker, RingHom.mem_ker, map_sub, hGmap i, sub_self]
    · simp [sub_mul, Finset.sum_sub_distrib, hGsum]
  · intro hle g hg
    let lift : MvPolynomial (Fin n) K →+* S := MvPolynomial.map MvPolynomial.C
    have hπlift : ∀ p : MvPolynomial (Fin n) K, π₀ (lift p) = p := by
      intro p
      change MvPolynomial.map constantCoeff (MvPolynomial.map MvPolynomial.C p) = p
      rw [MvPolynomial.map_map]
      have : (constantCoeff : R →+* K).comp MvPolynomial.C = RingHom.id K := by
        ext x
        simp
      rw [this, MvPolynomial.map_id]
    set s : S := ∑ i, lift (g i) * f i
    have hsI : s ∈ I := Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have hsmS : s ∈ mS := by
      rw [← hker, RingHom.mem_ker]
      simp only [s, map_sum, map_mul, hπlift]
      exact hg
    have hsmul : s ∈ mS * I := hle ⟨hsI, hsmS⟩
    obtain ⟨h, hh, hseq⟩ := (mem_mul_span_range_iff mS f s).mp hsmul
    refine ⟨fun i => lift (g i) - h i, ?_, fun i => ?_⟩
    · simp [sub_mul, Finset.sum_sub_distrib, ← hseq, s]
    · rw [map_sub, hπlift]
      have : π₀ (h i) = 0 := by
        rw [← RingHom.mem_ker, hker]
        exact hh i
      rw [this, sub_zero]

lemma ker_constantCoeff_isMaximal {K : Type*} [Field K] {m : ℕ} :
    (RingHom.ker (constantCoeff : MvPolynomial (Fin m) K →+* K)).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro k
  exact ⟨MvPolynomial.C k, by simp⟩

set_option maxHeartbeats 800000 in
lemma inter_le_mul_of_flat_at_primes {K : Type*} [Field K] {n m r : ℕ}
    (f : Fin r → MvPolynomial (Fin n) (MvPolynomial (Fin m) K))
    (hflat : ∀ Q : PrimeSpectrum
          (MvPolynomial (Fin n) (MvPolynomial (Fin m) K) ⧸ Ideal.span (Set.range f)),
        Q.asIdeal.comap (algebraMap (MvPolynomial (Fin m) K)
            (MvPolynomial (Fin n) (MvPolynomial (Fin m) K) ⧸ Ideal.span (Set.range f))) =
          RingHom.ker (constantCoeff : MvPolynomial (Fin m) K →+* K) →
        Module.Flat (MvPolynomial (Fin m) K) (Localization.AtPrime Q.asIdeal)) :
    Ideal.span (Set.range f) ⊓
      (RingHom.ker (constantCoeff : MvPolynomial (Fin m) K →+* K)).map
        (algebraMap (MvPolynomial (Fin m) K) (MvPolynomial (Fin n) (MvPolynomial (Fin m) K))) ≤
      (RingHom.ker (constantCoeff : MvPolynomial (Fin m) K →+* K)).map
        (algebraMap (MvPolynomial (Fin m) K) (MvPolynomial (Fin n) (MvPolynomial (Fin m) K))) *
      Ideal.span (Set.range f) := by
  let R := MvPolynomial (Fin m) K
  let S := MvPolynomial (Fin n) R
  let I : Ideal S := Ideal.span (Set.range f)
  let B := S ⧸ I
  let mR : Ideal R := RingHom.ker (constantCoeff : R →+* K)
  let mS : Ideal S := mR.map (algebraMap R S)
  haveI : mR.IsMaximal := ker_constantCoeff_isMaximal
  intro x hx
  obtain ⟨hxI, hxmS⟩ := hx
  let Kx : Ideal S := (mS * I).colon {x}
  have hKx_mem : ∀ c : S, c ∈ Kx ↔ c * x ∈ mS * I := by
    intro c
    rw [Submodule.mem_colon_singleton]
    simp [smul_eq_mul]
  have hI_le : I ≤ Kx := by
    intro c hc
    rw [hKx_mem, mul_comm c x]
    exact Ideal.mul_mem_mul hxmS hc
  have hmS_le : mS ≤ Kx := by
    intro c hc
    rw [hKx_mem]
    exact Ideal.mul_mem_mul hc hxI
  by_contra hxnot
  have hKx_ne : Kx ≠ ⊤ := by
    intro htop
    have h1 : (1 : S) ∈ Kx := htop.symm ▸ Submodule.mem_top
    rw [hKx_mem, one_mul] at h1
    exact hxnot h1
  obtain ⟨P, hPmax, hKx_le_P⟩ := Ideal.exists_le_maximal Kx hKx_ne
  haveI : P.IsMaximal := hPmax
  haveI : P.IsPrime := hPmax.isPrime
  have hI_le_P : I ≤ P := hI_le.trans hKx_le_P
  have hmS_le_P : mS ≤ P := hmS_le.trans hKx_le_P
  let mkI : S →+* B := Ideal.Quotient.mk I
  have hmkI_ker : RingHom.ker mkI = I := Ideal.mk_ker
  have hQ_prime : (P.map mkI).IsPrime := by
    apply Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    rw [hmkI_ker]
    exact hI_le_P
  let Q : PrimeSpectrum B := ⟨P.map mkI, hQ_prime⟩
  have hQ_comap_R : Q.asIdeal.comap (algebraMap R B) = mR := by
    have hmR_le : mR ≤ Q.asIdeal.comap (algebraMap R B) := by
      intro a ha
      rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply R S B, Ideal.Quotient.algebraMap_eq]
      have : algebraMap R S a ∈ P := hmS_le_P (Ideal.mem_map_of_mem _ ha)
      exact Ideal.mem_map_of_mem mkI this
    have hne : Q.asIdeal.comap (algebraMap R B) ≠ ⊤ := by
      intro htop
      have h1 : (1 : R) ∈ Q.asIdeal.comap (algebraMap R B) := htop.symm ▸ Submodule.mem_top
      rw [Ideal.mem_comap, map_one] at h1
      exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    exact (Ideal.IsMaximal.eq_of_le ‹mR.IsMaximal› hne hmR_le).symm
  haveI : Module.Flat R (Localization.AtPrime Q.asIdeal) := hflat Q hQ_comap_R
  obtain ⟨k, a, u, ha, hx_eq⟩ := mem_ideal_map_exists_sum (algebraMap R S) mR hxmS
  let algB := (inferInstance : Algebra B (Localization.AtPrime Q.asIdeal)).algebraMap
  let φB : S →+* Localization.AtPrime Q.asIdeal :=
    ({ toFun := fun s => algB (mkI s)
       map_one' := by rw [mkI.map_one]; exact algB.map_one
       map_mul' := fun x y => by rw [mkI.map_mul]; exact algB.map_mul _ _
       map_zero' := by rw [mkI.map_zero]; exact algB.map_zero
       map_add' := fun x y => by rw [mkI.map_add]; exact algB.map_add _ _ } :
      S →+* Localization.AtPrime Q.asIdeal)
  have hφB_R : ∀ r : R, φB (algebraMap R S r) =
      algebraMap R (Localization.AtPrime Q.asIdeal) r := by
    intro r
    change algB (mkI (algebraMap R S r)) = _
    rw [IsScalarTower.algebraMap_apply R B (Localization.AtPrime Q.asIdeal),
      IsScalarTower.algebraMap_apply R S B, Ideal.Quotient.algebraMap_eq]
  have hφB_rel : ∑ j : Fin k, a j • φB (u j) = 0 := by
    have hsum : ∑ j : Fin k, a j • φB (u j) = φB x := by
      rw [hx_eq, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Algebra.smul_def, hφB_R]
    rw [hsum]
    change algB (mkI x) = 0
    have : mkI x = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hxI
    rw [this]
    exact algB.map_zero
  obtain ⟨l, b, v, hv_eq, hab_eq⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
      (R := R) (M := Localization.AtPrime Q.asIdeal) hφB_rel
  have hv_rep : ∀ p : Fin l, ∃ (vp : S) (sp : S), sp ∉ P ∧
      φB sp * v p = φB vp := by
    intro p
    obtain ⟨⟨bp, ⟨qb, hqb⟩⟩, hvp⟩ := IsLocalization.surj Q.asIdeal.primeCompl (v p)
    obtain ⟨vp, rfl⟩ := Ideal.Quotient.mk_surjective bp
    obtain ⟨sp, rfl⟩ := Ideal.Quotient.mk_surjective qb
    have hsp : sp ∉ P := by
      intro hmem
      exact hqb (Ideal.mem_map_of_mem mkI hmem)
    refine ⟨vp, sp, hsp, ?_⟩
    dsimp only at hvp
    rw [mul_comm]
    change v p * algB (mkI sp) = algB (mkI vp)
    exact hvp
  choose vtilde s hs_not_P hsv using hv_rep
  let s_prod : S := ∏ p : Fin l, s p
  have hs_prod_not_P : s_prod ∉ P := by
    intro hmem
    have : ∃ p ∈ (Finset.univ : Finset (Fin l)), s p ∈ P :=
      (hPmax.isPrime.prod_mem_iff).mp hmem
    obtain ⟨p, _, hp⟩ := this
    exact hs_not_P p hp
  let w : Fin l → S := fun p => vtilde p * ∏ q ∈ Finset.univ.erase p, s q
  have hsw : ∀ p : Fin l, φB s_prod * v p = φB (w p) := by
    intro p
    have hsplit : s_prod = (∏ q ∈ Finset.univ.erase p, s q) * s p := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ s (Finset.mem_univ p)]
    calc φB s_prod * v p
        = φB (∏ q ∈ Finset.univ.erase p, s q) * (φB (s p) * v p) := by
            rw [hsplit, map_mul, mul_assoc]
      _ = φB (∏ q ∈ Finset.univ.erase p, s q) * φB (vtilde p) := by rw [hsv p]
      _ = φB (w p) := by rw [← map_mul, mul_comm]
  have hdiff_zero : ∀ j : Fin k,
      φB (s_prod * u j - ∑ p : Fin l, algebraMap R S (b j p) * w p) = 0 := by
    intro j
    dsimp only at hv_eq
    rw [map_sub, map_mul, map_sum, hv_eq j, Finset.mul_sum]
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, ← hsw p, Algebra.smul_def, hφB_R]
    ring
  have hkill : ∀ j : Fin k, ∃ t : S, t ∉ P ∧
      t * (s_prod * u j - ∑ p : Fin l, algebraMap R S (b j p) * w p) ∈ I := by
    intro j
    have h0 : algB
        (mkI (s_prod * u j - ∑ p : Fin l, algebraMap R S (b j p) * w p)) = 0 := hdiff_zero j
    obtain ⟨⟨c, hc⟩, hc0⟩ :=
      (IsLocalization.map_eq_zero_iff Q.asIdeal.primeCompl
        (Localization.AtPrime Q.asIdeal) _).mp h0
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective c
    have ht : t ∉ P := by
      intro hmem
      exact hc (Ideal.mem_map_of_mem mkI hmem)
    refine ⟨t, ht, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact hc0
  choose t ht_not_P ht_mem using hkill
  let t_prod : S := ∏ j : Fin k, t j
  have ht_prod_not_P : t_prod ∉ P := by
    intro hmem
    have : ∃ j ∈ (Finset.univ : Finset (Fin k)), t j ∈ P :=
      (hPmax.isPrime.prod_mem_iff).mp hmem
    obtain ⟨j, _, hj⟩ := this
    exact ht_not_P j hj
  have ht_prod_mem : ∀ j : Fin k,
      t_prod * (s_prod * u j - ∑ p : Fin l, algebraMap R S (b j p) * w p) ∈ I := by
    intro j
    have hsplit : t_prod = (∏ j' ∈ Finset.univ.erase j, t j') * t j := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ t (Finset.mem_univ j)]
    rw [hsplit, mul_assoc]
    exact Ideal.mul_mem_left I _ (ht_mem j)
  have hts_mem : (t_prod * s_prod) * x ∈ mS * I := by
    have hdecomp : (t_prod * s_prod) * x =
        ∑ j : Fin k, algebraMap R S (a j) *
          (t_prod * (s_prod * u j - ∑ p : Fin l, algebraMap R S (b j p) * w p)) +
        ∑ p : Fin l, algebraMap R S (∑ j : Fin k, a j * b j p) * (t_prod * w p) := by
      rw [hx_eq, Finset.mul_sum]
      simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      have h1 : ∑ j : Fin k, t_prod * s_prod * (algebraMap R S (a j) * u j) =
          ∑ j : Fin k, algebraMap R S (a j) * (t_prod * (s_prod * u j)) := by
        refine Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ p : Fin l, ∑ j : Fin k,
            algebraMap R S (a j) * (t_prod * (algebraMap R S (b j p) * w p)) =
          ∑ p : Fin l, ∑ j : Fin k,
            algebraMap R S (a j * b j p) * (t_prod * w p) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul]
        ring
      rw [h1, h2, sub_add_cancel]
    rw [hdecomp]
    have hsecond : ∑ p : Fin l, algebraMap R S (∑ j : Fin k, a j * b j p) * (t_prod * w p) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [hab_eq p, map_zero, zero_mul]
    rw [hsecond, add_zero]
    refine Ideal.sum_mem _ fun j _ => ?_
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (ha j)) (ht_prod_mem j)
  have hts_in_P : t_prod * s_prod ∈ P := hKx_le_P ((hKx_mem _).mpr hts_mem)
  rcases hPmax.isPrime.mem_or_mem hts_in_P with h1 | h2
  · exact ht_prod_not_P h1
  · exact hs_prod_not_P h2

lemma step_one_inter_le_mul {R T : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [Module.Flat R T]
    (m : Ideal R) [m.IsMaximal] (J : Ideal T)
    (hJm : J ⊓ m.map (algebraMap R T) ≤ m.map (algebraMap R T) * J)
    (a b : Ideal R) (x : R)
    (hb : b = a ⊔ Ideal.span {x})
    (hm : m * Ideal.span {x} ≤ a)
    (hJb : J ⊓ b.map (algebraMap R T) ≤ b.map (algebraMap R T) * J) :
    J ⊓ a.map (algebraMap R T) ≤ a.map (algebraMap R T) * J := by
  set φ := algebraMap R T
  by_cases hxa : x ∈ a
  · have hba : b = a := by
      rw [hb, sup_eq_left, Ideal.span_singleton_le_iff_mem]
      exact hxa
    rwa [← hba]
  · intro y ⟨hyJ, hya⟩
    have hyb : y ∈ b.map φ * J := hJb ⟨hyJ, Ideal.map_mono (hb ▸ le_sup_left) hya⟩
    rw [hb, Ideal.map_sup, Ideal.sup_mul, Submodule.mem_sup] at hyb
    obtain ⟨z, hz, xw, hxw, rfl⟩ := hyb
    have hxw_mem : xw ∈ Ideal.span {φ x} * J := by
      simpa [Ideal.map_span] using hxw
    obtain ⟨w, hwJ, rfl⟩ : ∃ w ∈ J, φ x * w = xw := by
      refine Submodule.mul_induction_on hxw_mem ?_ ?_
      · intro r hr t ht
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
        exact ⟨c * t, J.mul_mem_left c ht, by ring⟩
      · rintro _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩
        exact ⟨w₁ + w₂, J.add_mem hw₁ hw₂, by ring⟩
    have hxw_a : φ x * w ∈ a.map φ := by
      have hz_a : z ∈ a.map φ := Ideal.mul_le_left hz
      have := (a.map φ).sub_mem hya hz_a
      simpa using this
    obtain ⟨k, c, t, hc, hrel⟩ := mem_ideal_map_exists_sum φ a hxw_a
    let r : Fin (k + 1) → R := Fin.cons x (fun j => -c j)
    let u : Fin (k + 1) → T := Fin.cons w t
    have hru : ∑ i : Fin (k + 1), r i • u i = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [r, u, Fin.cons_zero, Fin.cons_succ, Algebra.smul_def, map_neg, neg_mul]
      rw [Finset.sum_neg_distrib, hrel, add_neg_cancel]
    obtain ⟨l, d, v, hu_eq, hrd_eq⟩ :=
      Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R) (M := T) hru
    have hcolon_eq : a.colon {x} = m := by
      have hm_le : m ≤ a.colon {x} := by
        intro q hq
        rw [Submodule.mem_colon_singleton, smul_eq_mul]
        exact hm (Ideal.mul_mem_mul hq (Ideal.subset_span rfl))
      have hne : a.colon {x} ≠ ⊤ := by
        intro htop
        have h1 : (1 : R) ∈ a.colon {x} := htop.symm ▸ Submodule.mem_top
        rw [Submodule.mem_colon_singleton, one_smul] at h1
        exact hxa h1
      exact (Ideal.IsMaximal.eq_of_le ‹m.IsMaximal› hne hm_le).symm
    have hd0_mem : ∀ p : Fin l, d 0 p ∈ m := by
      intro p
      rw [← hcolon_eq, Submodule.mem_colon_singleton, smul_eq_mul]
      have hp := hrd_eq p
      rw [Fin.sum_univ_succ] at hp
      simp only [r, Fin.cons_zero, Fin.cons_succ, neg_mul, Finset.sum_neg_distrib] at hp
      have heq : d 0 p * x = ∑ j : Fin k, c j * d j.succ p := by
        rw [mul_comm]
        exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hp)
      rw [heq]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hc j)
    have hw_m : w ∈ m.map φ := by
      have hw0 := hu_eq 0
      simp only [u, Fin.cons_zero, Algebra.smul_def] at hw0
      rw [hw0]
      exact Ideal.sum_mem _ fun p _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem φ (hd0_mem p))
    have hw_mJ : w ∈ m.map φ * J := hJm ⟨hwJ, hw_m⟩
    have hxw_aJ : φ x * w ∈ a.map φ * J := by
      have h1 : φ x * w ∈ Ideal.span {φ x} * (m.map φ * J) :=
        Ideal.mul_mem_mul (Ideal.subset_span rfl) hw_mJ
      rw [← mul_assoc, mul_comm (Ideal.span {φ x}) (m.map φ), ← Set.image_singleton,
        ← Ideal.map_span, ← Ideal.map_mul] at h1
      exact Ideal.mul_mono (Ideal.map_mono hm) le_rfl h1
    exact (a.map φ * J).add_mem hz hxw_aJ

lemma step_finset_inter_le_mul {R T : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [Module.Flat R T]
    (m : Ideal R) [m.IsMaximal] (J : Ideal T)
    (hJm : J ⊓ m.map (algebraMap R T) ≤ m.map (algebraMap R T) * J)
    (c₁ : Ideal R) :
    ∀ s : Finset R, (∀ x ∈ s, m * Ideal.span {x} ≤ c₁) →
      J ⊓ (c₁ ⊔ Ideal.span (s : Set R)).map (algebraMap R T) ≤
        (c₁ ⊔ Ideal.span (s : Set R)).map (algebraMap R T) * J →
      J ⊓ c₁.map (algebraMap R T) ≤ c₁.map (algebraMap R T) * J := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ h
    simpa using h
  | insert x s' hxs ih =>
    intro hm h
    apply ih (fun y hy => hm y (Finset.mem_insert_of_mem hy))
    have hsup : c₁ ⊔ Ideal.span ((insert x s' : Finset R) : Set R) =
        (c₁ ⊔ Ideal.span (s' : Set R)) ⊔ Ideal.span {x} := by
      rw [Finset.coe_insert, Ideal.span_insert, sup_assoc, sup_comm (Ideal.span {x}), ← sup_assoc]
    have hmx : m * Ideal.span {x} ≤ c₁ ⊔ Ideal.span (s' : Set R) :=
      (hm x (Finset.mem_insert_self x s')).trans le_sup_left
    exact step_one_inter_le_mul m J hJm (c₁ ⊔ Ideal.span (s' : Set R))
      (c₁ ⊔ Ideal.span ((insert x s' : Finset R) : Set R)) x hsup hmx h

lemma step_pow_inter_le_mul {R T : Type*} [CommRing R] [CommRing T]
    [IsNoetherianRing R] [Algebra R T] [Module.Flat R T]
    (m : Ideal R) [m.IsMaximal] (J : Ideal T)
    (hJm : J ⊓ m.map (algebraMap R T) ≤ m.map (algebraMap R T) * J)
    (a : Ideal R) :
    ∀ k : ℕ, J ⊓ (a ⊔ m ^ k).map (algebraMap R T) ≤ (a ⊔ m ^ k).map (algebraMap R T) * J := by
  intro k
  induction k with
  | zero =>
    simp [Ideal.map_top]
  | succ k ih =>
    have hfg : (a ⊔ m ^ k).FG := IsNoetherian.noetherian _
    obtain ⟨s, hs⟩ := hfg
    apply step_finset_inter_le_mul m J hJm (a ⊔ m ^ (k + 1)) s
    · intro x hx
      have hx_mem : x ∈ a ⊔ m ^ k := hs ▸ Ideal.subset_span hx
      have h1 : m * Ideal.span {x} ≤ m * (a ⊔ m ^ k) :=
        Ideal.mul_mono le_rfl (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_mem))
      have h2 : m * (a ⊔ m ^ k) ≤ a ⊔ m ^ (k + 1) := by
        rw [Ideal.mul_sup, ← pow_succ']
        exact sup_le_sup Ideal.mul_le_right le_rfl
      exact h1.trans h2
    · have heq : (a ⊔ m ^ (k + 1)) ⊔ Ideal.span (s : Set R) = a ⊔ m ^ k := by
        rw [hs, sup_eq_right]
        exact sup_le_sup le_rfl (Ideal.pow_le_pow_right (Nat.le_succ k))
      rwa [heq]

lemma all_ideals_inter_le_mul {R T : Type*} [CommRing R] [CommRing T]
    [IsNoetherianRing R] [IsNoetherianRing T] [IsLocalRing T]
    [Algebra R T] [Module.Flat R T]
    (m : Ideal R) [m.IsMaximal] (hmT : m.map (algebraMap R T) ≠ ⊤)
    (J : Ideal T)
    (hJm : J ⊓ m.map (algebraMap R T) ≤ m.map (algebraMap R T) * J)
    (a : Ideal R) :
    J ⊓ a.map (algebraMap R T) ≤ a.map (algebraMap R T) * J := by
  let φ := algebraMap R T
  let aJ : Ideal T := a.map φ * J
  let Ksub : Submodule T J := Submodule.comap J.subtype aJ
  let M := J ⧸ Ksub
  haveI : Module.Finite T J := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian J)
  haveI : Module.Finite T M := Module.Finite.of_surjective Ksub.mkQ (Submodule.mkQ_surjective Ksub)
  intro y ⟨hyJ, hya⟩
  let ybar : M := Submodule.Quotient.mk ⟨y, hyJ⟩
  have hybar_mem : ybar ∈ ⨅ k : ℕ, (m.map φ) ^ k • (⊤ : Submodule T M) := by
    rw [Submodule.mem_iInf]
    intro k
    have hyk : y ∈ (a ⊔ m ^ k).map φ * J :=
      step_pow_inter_le_mul m J hJm a k ⟨hyJ, Ideal.map_mono le_sup_left hya⟩
    rw [Ideal.map_sup, Ideal.sup_mul, Ideal.map_pow, Submodule.mem_sup] at hyk
    obtain ⟨z, hz, w, hw, hzw⟩ := hyk
    have hwJ : w ∈ J := Ideal.mul_le_right hw
    have hybar_eq : ybar = Submodule.Quotient.mk (⟨w, hwJ⟩ : J) := by
      change Submodule.Quotient.mk (⟨y, hyJ⟩ : J) = Submodule.Quotient.mk (⟨w, hwJ⟩ : J)
      rw [Submodule.Quotient.eq]
      change y - w ∈ aJ
      have : y - w = z := by rw [← hzw]; ring
      rwa [this]
    rw [hybar_eq]
    have hsmul : ∀ u : T, u ∈ (m.map φ) ^ k * J →
        ∃ (huJ : u ∈ J), (Submodule.Quotient.mk ⟨u, huJ⟩ : M) ∈
          (m.map φ) ^ k • (⊤ : Submodule T M) := by
      intro u hu
      refine Submodule.mul_induction_on hu ?_ ?_
      · intro r hr t ht
        refine ⟨Ideal.mul_mem_left J r ht, ?_⟩
        have heq : (⟨r * t, Ideal.mul_mem_left J r ht⟩ : J) = r • ⟨t, ht⟩ := rfl
        rw [heq, Submodule.Quotient.mk_smul]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
      · rintro u₁ u₂ ⟨hu₁J, h₁⟩ ⟨hu₂J, h₂⟩
        refine ⟨J.add_mem hu₁J hu₂J, ?_⟩
        have heq : (⟨u₁ + u₂, J.add_mem hu₁J hu₂J⟩ : J) = ⟨u₁, hu₁J⟩ + ⟨u₂, hu₂J⟩ := rfl
        rw [heq, Submodule.Quotient.mk_add]
        exact Submodule.add_mem _ h₁ h₂
    obtain ⟨_, hmem⟩ := hsmul w hw
    exact hmem
  have hbot : (⨅ k : ℕ, (m.map φ) ^ k • (⊤ : Submodule T M)) = ⊥ :=
    Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (m.map φ) hmT
  rw [hbot, Submodule.mem_bot] at hybar_mem
  have h0 : (⟨y, hyJ⟩ : J) ∈ Ksub := (Submodule.Quotient.mk_eq_zero Ksub).mp hybar_mem
  exact h0

lemma flat_quotient_of_inter_le_mul {R T : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [Module.Flat R T]
    (J : Ideal T)
    (hall : ∀ a : Ideal R, J ⊓ a.map (algebraMap R T) ≤ a.map (algebraMap R T) * J) :
    Module.Flat R (T ⧸ J) := by
  set φ := algebraMap R T
  apply Module.Flat.of_forall_isTrivialRelation
  intro l r xbar hrel
  have hlift : ∀ i : Fin l, ∃ x : T, Ideal.Quotient.mk J x = xbar i :=
    fun i => Ideal.Quotient.mk_surjective (xbar i)
  choose x hx using hlift
  have hsumJ : ∑ i : Fin l, φ (r i) * x i ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    have hrel' : ∑ i : Fin l, Ideal.Quotient.mk J (φ (r i)) * Ideal.Quotient.mk J (x i) = 0 := by
      simpa only [hx, Algebra.smul_def, IsScalarTower.algebraMap_apply R T (T ⧸ J),
        Ideal.Quotient.algebraMap_eq] using hrel
    simpa only [map_mul] using hrel'
  set a : Ideal R := Ideal.span (Set.range r)
  have hsum_a : ∑ i : Fin l, φ (r i) * x i ∈ a.map φ := by
    refine Ideal.sum_mem _ fun i _ => ?_
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem φ (Ideal.subset_span ⟨i, rfl⟩))
  have hsum_aJ : ∑ i : Fin l, φ (r i) * x i ∈ J * Ideal.span (Set.range (φ ∘ r)) := by
    have h1 := hall a ⟨hsumJ, hsum_a⟩
    rwa [mul_comm, Ideal.map_span, ← Set.range_comp] at h1
  obtain ⟨y, hyJ, hy_eq⟩ := (mem_mul_span_range_iff J (φ ∘ r) _).mp hsum_aJ
  have hT_rel : ∑ i : Fin l, r i • (x i - y i) = 0 := by
    simp only [Algebra.smul_def, mul_sub, Finset.sum_sub_distrib]
    rw [hy_eq]
    have : ∑ i : Fin l, φ (r i) * y i = ∑ i : Fin l, y i * (φ ∘ r) i := by
      refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    rw [this, sub_self]
  obtain ⟨k, c, u, hu_eq, hrc_eq⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R) (M := T) hT_rel
  refine ⟨k, c, fun p => Ideal.Quotient.mk J (u p), fun i => ?_, hrc_eq⟩
  have hxi : Ideal.Quotient.mk J (x i - y i) = xbar i := by
    rw [map_sub, hx i, (Ideal.Quotient.eq_zero_iff_mem).mpr (hyJ i), sub_zero]
  dsimp only at hu_eq
  rw [← hxi, hu_eq i, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [Algebra.smul_def]

lemma flat_atPrime_of_inter_le_mul {R S : Type*} [CommRing R] [CommRing S]
    [IsNoetherianRing R] [IsNoetherianRing S]
    [Algebra R S] [Module.Flat R S]
    (m : Ideal R) [m.IsMaximal]
    (I : Ideal S)
    (hI : I ⊓ m.map (algebraMap R S) ≤ m.map (algebraMap R S) * I)
    (Q : PrimeSpectrum (S ⧸ I))
    (hQ : Q.asIdeal.comap (algebraMap R (S ⧸ I)) = m) :
    Module.Flat R (Localization.AtPrime Q.asIdeal) := by
  let mkI : S →+* S ⧸ I := Ideal.Quotient.mk I
  let P : Ideal S := Q.asIdeal.comap mkI
  haveI : P.IsPrime := Ideal.IsPrime.comap mkI
  let T := Localization.AtPrime P
  let J : Ideal T := I.map (algebraMap S T)
  haveI : IsNoetherianRing T := IsLocalization.isNoetherianRing P.primeCompl T inferInstance
  haveI : Module.Flat S T := IsLocalization.flat T P.primeCompl
  haveI : Module.Flat R T := Module.Flat.trans R S T
  have hJm : J ⊓ m.map (algebraMap R T) ≤ m.map (algebraMap R T) * J := by
    intro y ⟨hyJ, hym⟩
    obtain ⟨⟨a, ⟨u, hu⟩⟩, hy_eq⟩ := IsLocalization.surj P.primeCompl y
    have hya : y = IsLocalization.mk' T a ⟨u, hu⟩ :=
      (IsLocalization.eq_mk'_iff_mul_eq (M := P.primeCompl)).mpr hy_eq
    rw [hya] at hyJ hym ⊢
    obtain ⟨v, hv, hva⟩ : ∃ v ∈ P.primeCompl, v * a ∈ I := by
      rw [SetLike.mem_coe] at hyJ
      change IsLocalization.mk' T a ⟨u, hu⟩ ∈ I.map (algebraMap S T) at hyJ
      rw [IsLocalization.mk'_mem_map_algebraMap_iff] at hyJ
      exact hyJ
    have hmT_eq : m.map (algebraMap R T) = (m.map (algebraMap R S)).map (algebraMap S T) := by
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R S T]
    obtain ⟨w, hw, hwa⟩ : ∃ w ∈ P.primeCompl, w * a ∈ m.map (algebraMap R S) := by
      rw [SetLike.mem_coe, hmT_eq, IsLocalization.mk'_mem_map_algebraMap_iff] at hym
      exact hym
    have hvwa : (v * w) * a ∈ m.map (algebraMap R S) * I := by
      apply hI
      refine ⟨?_, ?_⟩
      · rw [mul_comm v w, mul_assoc]
        exact Ideal.mul_mem_left I w hva
      · rw [mul_assoc]
        exact Ideal.mul_mem_left _ v hwa
    have hvw_mem : v * w ∈ P.primeCompl := P.primeCompl.mul_mem hv hw
    have hmk_eq : IsLocalization.mk' T a ⟨u, hu⟩ =
        IsLocalization.mk' T ((v * w) * a) ⟨(v * w) * u, P.primeCompl.mul_mem hvw_mem hu⟩ := by
      apply IsLocalization.mk'_eq_of_eq
      ring
    rw [hmk_eq, hmT_eq, ← Ideal.map_mul]
    rw [IsLocalization.mk'_mem_map_algebraMap_iff]
    exact ⟨1, P.primeCompl.one_mem, by simpa using hvwa⟩
  have hmT_ne : m.map (algebraMap R T) ≠ ⊤ := by
    intro htop
    have h1 : (1 : T) ∈ m.map (algebraMap R T) := htop.symm ▸ Submodule.mem_top
    rw [show m.map (algebraMap R T) = (m.map (algebraMap R S)).map (algebraMap S T) by
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R S T]] at h1
    rw [← map_one (algebraMap S T), ← IsLocalization.mk'_one (M := P.primeCompl) T (1 : S),
      IsLocalization.mk'_mem_map_algebraMap_iff] at h1
    obtain ⟨w, hw, hw1⟩ := h1
    rw [mul_one] at hw1
    have hmS_le_P : m.map (algebraMap R S) ≤ P := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      have hmem : r ∈ Q.asIdeal.comap (algebraMap R (S ⧸ I)) := hQ.symm ▸ hr
      rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply R S (S ⧸ I)] at hmem
      exact hmem
    exact hw (hmS_le_P hw1)
  haveI : Module.Flat R (T ⧸ J) :=
    flat_quotient_of_inter_le_mul J (all_ideals_inter_le_mul m hmT_ne J hJm)
  let toBQ : S →+* Localization.AtPrime Q.asIdeal :=
    (algebraMap (S ⧸ I) (Localization.AtPrime Q.asIdeal)).comp mkI
  have htoBQ_unit : ∀ s : P.primeCompl, IsUnit (toBQ s) := by
    intro ⟨s, hs⟩
    exact IsLocalization.map_units (M := Q.asIdeal.primeCompl)
      (Localization.AtPrime Q.asIdeal) ⟨mkI s, hs⟩
  let φ : T →+* Localization.AtPrime Q.asIdeal := IsLocalization.lift htoBQ_unit
  have hφ_J : ∀ t ∈ J, φ t = 0 := by
    intro t ht
    obtain ⟨⟨a, ⟨u, hu⟩⟩, ht_eq⟩ := IsLocalization.surj P.primeCompl t
    have hta : t = IsLocalization.mk' T a ⟨u, hu⟩ :=
      (IsLocalization.eq_mk'_iff_mul_eq (M := P.primeCompl)).mpr ht_eq
    rw [hta] at ht ⊢
    rw [IsLocalization.mk'_mem_map_algebraMap_iff] at ht
    obtain ⟨w, hw, hwa⟩ := ht
    have hunit : IsUnit (φ (algebraMap S T (w * u))) := by
      rw [IsLocalization.lift_eq]
      exact htoBQ_unit ⟨w * u, P.primeCompl.mul_mem hw hu⟩
    apply hunit.mul_left_cancel
    rw [mul_zero, ← map_mul]
    have hmul : algebraMap S T (w * u) * IsLocalization.mk' T a ⟨u, hu⟩ =
        algebraMap S T (w * a) := by
      rw [map_mul, mul_assoc, mul_comm (algebraMap S T u), IsLocalization.mk'_spec, ← map_mul]
    rw [hmul, IsLocalization.lift_eq]
    change algebraMap (S ⧸ I) (Localization.AtPrime Q.asIdeal) (mkI (w * a)) = 0
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hwa, map_zero]
  let Φ : T ⧸ J →+* Localization.AtPrime Q.asIdeal := Ideal.Quotient.lift J φ hφ_J
  let toTJ : S →+* T ⧸ J := (Ideal.Quotient.mk J).comp (algebraMap S T)
  have htoTJ_I : ∀ a ∈ I, toTJ a = 0 := by
    intro a ha
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_map_of_mem _ ha)
  let ψ : S ⧸ I →+* T ⧸ J := Ideal.Quotient.lift I toTJ htoTJ_I
  have hψ_unit : ∀ b : Q.asIdeal.primeCompl, IsUnit (ψ b) := by
    intro ⟨b, hb⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hs : s ∈ P.primeCompl := hb
    have hu : IsUnit (algebraMap S T s) := IsLocalization.map_units T ⟨s, hs⟩
    change IsUnit (Ideal.Quotient.mk J (algebraMap S T s))
    exact hu.map (Ideal.Quotient.mk J)
  let Ψ : Localization.AtPrime Q.asIdeal →+* T ⧸ J := IsLocalization.lift hψ_unit
  have hΦΨ : Φ.comp Ψ = RingHom.id _ := by
    apply IsLocalization.ringHom_ext Q.asIdeal.primeCompl
    apply Ideal.Quotient.ringHom_ext
    ext s
    change Φ (Ψ (algebraMap (S ⧸ I) (Localization.AtPrime Q.asIdeal) (mkI s))) =
      algebraMap (S ⧸ I) (Localization.AtPrime Q.asIdeal) (mkI s)
    rw [IsLocalization.lift_eq]
    change Φ (Ideal.Quotient.mk J (algebraMap S T s)) = toBQ s
    rw [Ideal.Quotient.lift_mk, IsLocalization.lift_eq]
  have hΨΦ : Ψ.comp Φ = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext P.primeCompl
    ext s
    change Ψ (Φ (Ideal.Quotient.mk J (algebraMap S T s))) =
      Ideal.Quotient.mk J (algebraMap S T s)
    rw [Ideal.Quotient.lift_mk, IsLocalization.lift_eq]
    change Ψ (algebraMap (S ⧸ I) (Localization.AtPrime Q.asIdeal) (mkI s)) =
      Ideal.Quotient.mk J (algebraMap S T s)
    rw [IsLocalization.lift_eq]
    rfl
  let e : Localization.AtPrime Q.asIdeal ≃ₗ[R] T ⧸ J :=
    { toFun := Ψ
      invFun := Φ
      left_inv := fun x => RingHom.congr_fun hΦΨ x
      right_inv := fun x => RingHom.congr_fun hΨΦ x
      map_add' := Ψ.map_add
      map_smul' := fun r x => by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul]
        obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (Ψ x)
        rw [← ht]
        change Ψ (algebraMap R (Localization.AtPrime Q.asIdeal) r) * Ideal.Quotient.mk J t =
          Ideal.Quotient.mk J (r • t)
        rw [Algebra.smul_def, map_mul]
        congr 1
        rw [IsScalarTower.algebraMap_apply R (S ⧸ I) (Localization.AtPrime Q.asIdeal),
          IsLocalization.lift_eq]
        change ψ (mkI (algebraMap R S r)) =
          Ideal.Quotient.mk J (algebraMap S T (algebraMap R S r))
        rfl }
  exact Module.Flat.of_linearEquiv e

end OMA.P_mo_151545

theorem OMA.solution : type_of% @OMA.S_mo_151545.main := by
  intro K _ n m r f
  rw [OMA.P_mo_151545.rel_lift_iff_inter_le_mul]
  constructor
  · exact OMA.P_mo_151545.inter_le_mul_of_flat_at_primes f
  · intro h Q hQ
    haveI : (RingHom.ker (constantCoeff : MvPolynomial (Fin m) K →+* K)).IsMaximal :=
      OMA.P_mo_151545.ker_constantCoeff_isMaximal
    exact OMA.P_mo_151545.flat_atPrime_of_inter_le_mul _ _ h Q hQ
