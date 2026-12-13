import OMAStatements.S_mo_475352

open OMA.S_mo_475352
open scoped TensorProduct

namespace OMA.P_mo_475352

universe u

section RingConstruction

abbrev BaseField : Type u := ULift.{u} (ZMod 2)

abbrev CoeffRing : Type u := MvPolynomial (Fin 2) BaseField

abbrev K : Type u := FractionRing CoeffRing

noncomputable instance instMulSemiringActionK : MulSemiringAction (Multiplicative ℕ) K where
  smul n x := x ^ (2 ^ Multiplicative.toAdd n)
  one_smul x := by change x ^ (2 ^ 0) = x; simp
  mul_smul a b x := by
    change x ^ (2 ^ (Multiplicative.toAdd a + Multiplicative.toAdd b)) =
      (x ^ (2 ^ Multiplicative.toAdd b)) ^ (2 ^ Multiplicative.toAdd a)
    rw [← pow_mul, pow_add, mul_comm]
  smul_zero a := zero_pow (pow_ne_zero _ two_ne_zero)
  smul_add a x y := by
    change (x + y) ^ (2 ^ Multiplicative.toAdd a) =
      x ^ (2 ^ Multiplicative.toAdd a) + y ^ (2 ^ Multiplicative.toAdd a)
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : CharP K 2 := charP_of_injective_algebraMap (IsFractionRing.injective CoeffRing K) 2
    exact add_pow_char_pow x y 2 (Multiplicative.toAdd a)
  smul_one a := one_pow _
  smul_mul a x y := mul_pow x y _

abbrev S : Type u := SkewPolynomial K

lemma φ_apply (x : K) : SkewPolynomial.φ x = x ^ 2 := by
  change (Multiplicative.ofAdd 1 : Multiplicative ℕ) • x = x ^ 2
  change x ^ (2 ^ 1) = x ^ 2
  simp

lemma φ_iterate_eq_pow (n : ℕ) (x : K) : SkewPolynomial.φ^[n] x = x ^ (2 ^ n) := by
  rw [SkewPolynomial.φ_iterate_apply]
  rfl

lemma φ_iterate_ne_zero (n : ℕ) {x : K} (hx : x ≠ 0) : SkewPolynomial.φ^[n] x ≠ 0 := by
  rw [φ_iterate_eq_pow]
  exact pow_ne_zero _ hx

noncomputable def deg (p : S) : ℕ :=
  if h : p.support.Nonempty then p.support.max' h else 0

lemma coeff_eq_zero_of_deg_lt {p : S} {k : ℕ} (hk : deg p < k) : p.coeff k = 0 := by
  by_contra hne
  have hmem : k ∈ p.support := (SkewPolynomial.mem_support_iff).mpr hne
  have hne_supp : p.support.Nonempty := ⟨k, hmem⟩
  have hle : k ≤ deg p := by
    rw [deg, dif_pos hne_supp]
    exact Finset.le_max' _ _ hmem
  omega

lemma coeff_deg_ne_zero {p : S} (hp : p ≠ 0) : p.coeff (deg p) ≠ 0 := by
  have hne_supp : p.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hp (SkewPolynomial.support_eq_empty.mp h)
  have hmem : deg p ∈ p.support := by
    rw [deg, dif_pos hne_supp]
    exact Finset.max'_mem _ _
  exact (SkewPolynomial.mem_support_iff).mp hmem

lemma coeff_finset_sum_S {ι : Type*} (s : Finset ι) (f : ι → S) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma coeff_mul_eq_sum (p q : S) (k : ℕ) :
    (p * q).coeff k = ∑ i ∈ p.support, ∑ j ∈ q.support,
      if i + j = k then p.coeff i * SkewPolynomial.φ^[i] (q.coeff j) else 0 := by
  conv_lhs => rw [SkewPolynomial.mul_def, SkewPolynomial.sum_def]
  rw [coeff_finset_sum_S]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SkewPolynomial.sum_def, coeff_finset_sum_S]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [SkewPolynomial.coeff_monomial]

lemma coeff_mul_deg (p q : S) :
    (p * q).coeff (deg p + deg q) =
      p.coeff (deg p) * SkewPolynomial.φ^[deg p] (q.coeff (deg q)) := by
  rw [coeff_mul_eq_sum]
  by_cases hp : p = 0
  · subst hp; simp [deg]
  by_cases hq : q = 0
  · subst hq; simp [deg]
  have hne_p : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simp [hp])
  have hne_q : q.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simp [hq])
  have hp_mem : deg p ∈ p.support := by rw [deg, dif_pos hne_p]; exact Finset.max'_mem _ _
  have hq_mem : deg q ∈ q.support := by rw [deg, dif_pos hne_q]; exact Finset.max'_mem _ _
  rw [Finset.sum_eq_single (deg p)]
  · rw [Finset.sum_eq_single (deg q)]
    · rw [if_pos rfl]
    · intro j hj hne
      have hjle : j ≤ deg q := by rw [deg, dif_pos hne_q]; exact Finset.le_max' _ _ hj
      have : deg p + j ≠ deg p + deg q := by omega
      rw [if_neg this]
    · intro habs; exact absurd hq_mem habs
  · intro i hi hne
    have hile : i ≤ deg p := by rw [deg, dif_pos hne_p]; exact Finset.le_max' _ _ hi
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjle : j ≤ deg q := by rw [deg, dif_pos hne_q]; exact Finset.le_max' _ _ hj
    have : i + j ≠ deg p + deg q := by omega
    rw [if_neg this]
  · intro habs; exact absurd hp_mem habs

lemma coeff_mul_eq_zero_of_lt {p q : S} {k : ℕ} (hk : deg p + deg q < k) :
    (p * q).coeff k = 0 := by
  rw [coeff_mul_eq_sum]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  have hne_p : p.support.Nonempty := ⟨i, hi⟩
  have hne_q : q.support.Nonempty := ⟨j, hj⟩
  have hile : i ≤ deg p := by rw [deg, dif_pos hne_p]; exact Finset.le_max' _ _ hi
  have hjle : j ≤ deg q := by rw [deg, dif_pos hne_q]; exact Finset.le_max' _ _ hj
  have : i + j ≠ k := by omega
  rw [if_neg this]

lemma deg_le_of_forall {p : S} {n : ℕ} (h : ∀ k, n < k → p.coeff k = 0) : deg p ≤ n := by
  by_cases hp : p.support.Nonempty
  · rw [deg, dif_pos hp]
    refine Finset.max'_le _ _ _ fun k hk => ?_
    by_contra hlt
    exact (SkewPolynomial.mem_support_iff.mp hk) (h k (Nat.lt_of_not_ge hlt))
  · rw [deg, dif_neg hp]
    exact Nat.zero_le n

instance instNoZeroDivisorsS : NoZeroDivisors S where
  eq_zero_or_eq_zero_of_mul_eq_zero {p q} hpq := by
    by_contra h
    push_neg at h
    have h1 : p.coeff (deg p) ≠ 0 := coeff_deg_ne_zero h.1
    have h2 : SkewPolynomial.φ^[deg p] (q.coeff (deg q)) ≠ 0 :=
      φ_iterate_ne_zero _ (coeff_deg_ne_zero h.2)
    have h3 : (p * q).coeff (deg p + deg q) ≠ 0 := by
      rw [coeff_mul_deg]
      exact mul_ne_zero h1 h2
    rw [hpq, SkewPolynomial.coeff_zero] at h3
    exact h3 rfl

lemma deg_mul {p q : S} (hp : p ≠ 0) (hq : q ≠ 0) : deg (p * q) = deg p + deg q := by
  refine le_antisymm (deg_le_of_forall fun k hk => coeff_mul_eq_zero_of_lt hk) ?_
  have hne : (p * q).coeff (deg p + deg q) ≠ 0 := by
    rw [coeff_mul_deg]
    exact mul_ne_zero (coeff_deg_ne_zero hp) (φ_iterate_ne_zero _ (coeff_deg_ne_zero hq))
  have hmem : deg p + deg q ∈ (p * q).support := (SkewPolynomial.mem_support_iff).mpr hne
  have hne_supp : (p * q).support.Nonempty := ⟨_, hmem⟩
  conv_rhs => rw [deg, dif_pos hne_supp]
  exact Finset.le_max' _ _ hmem

lemma deg_monomial (n : ℕ) {c : K} (hc : c ≠ 0) :
    deg (SkewPolynomial.monomial n c) = n := by
  rw [deg, dif_pos (by simp [hc])]
  simp [hc]

lemma add_ne_zero_of_deg_lt {p q : S} (hq : q ≠ 0) (hlt : deg p < deg q) : p + q ≠ 0 := by
  intro heq
  have h0 : (p + q).coeff (deg q) = 0 := by rw [heq, SkewPolynomial.coeff_zero]
  rw [SkewPolynomial.coeff_add, coeff_eq_zero_of_deg_lt hlt, zero_add] at h0
  exact coeff_deg_ne_zero hq h0

lemma coeff_monomial_mul_same {k : ℕ} {c : K} {p : S} :
    (SkewPolynomial.monomial k c * p).coeff (k + deg p) = c * SkewPolynomial.φ^[k] (p.coeff (deg p)) := by
  by_cases hc : c = 0
  · subst hc; simp
  · have h := coeff_mul_deg (SkewPolynomial.monomial k c) p
    rw [deg_monomial k hc] at h
    simpa [SkewPolynomial.coeff_monomial] using h

lemma deg_sub_leading_lt {p q : S} (hp : p ≠ 0) (hq : q ≠ 0) (hle : deg q ≤ deg p) :
    let k := deg p - deg q
    let c := p.coeff (deg p) * (SkewPolynomial.φ^[k] (q.coeff (deg q)))⁻¹
    let r := p - SkewPolynomial.monomial k c * q
    r = 0 ∨ deg r < deg p := by
  intro k c r
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  have hc_ne : c ≠ 0 := by
    refine mul_ne_zero (coeff_deg_ne_zero hp) (inv_ne_zero (φ_iterate_ne_zero _ (coeff_deg_ne_zero hq)))
  have hdeg_m : deg (SkewPolynomial.monomial k c) = k := deg_monomial k hc_ne
  have hdeg_mq : deg (SkewPolynomial.monomial k c * q) = deg p := by
    rw [deg_mul (by simp [hc_ne]) hq, hdeg_m]
    omega
  have hcoeff_r : r.coeff (deg p) = 0 := by
    change (p - SkewPolynomial.monomial k c * q).coeff (deg p) = 0
    rw [SkewPolynomial.coeff_sub]
    have hkd : k + deg q = deg p := by omega
    have hm : (SkewPolynomial.monomial k c * q).coeff (deg p) = p.coeff (deg p) := by
      conv_lhs => rw [← hkd, coeff_monomial_mul_same]
      dsimp only [c]
      rw [mul_assoc, inv_mul_cancel₀ (φ_iterate_ne_zero _ (coeff_deg_ne_zero hq)), mul_one]
    rw [hm, sub_self]
  have hr_le : deg r ≤ deg p := by
    refine deg_le_of_forall fun m hm => ?_
    change (p - SkewPolynomial.monomial k c * q).coeff m = 0
    rw [SkewPolynomial.coeff_sub, coeff_eq_zero_of_deg_lt hm,
      coeff_eq_zero_of_deg_lt (hdeg_mq ▸ hm), sub_zero]
  exact lt_of_le_of_ne hr_le fun heq => coeff_deg_ne_zero hr (heq ▸ hcoeff_r)

lemma oreConditionAux : ∀ N (a b : S), b ≠ 0 → deg a + deg b ≤ N →
    ∃ a' b' : S, b' ≠ 0 ∧ b' * a = a' * b := by
  intro N
  induction N with
  | zero =>
    intro a b hb hN
    by_cases ha : a = 0
    · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
    · have ha0 : deg a = 0 := by omega
      have hb0 : deg b = 0 := by omega
      have ha_c : a.coeff 0 ≠ 0 := ha0 ▸ coeff_deg_ne_zero ha
      have hb_c : b.coeff 0 ≠ 0 := hb0 ▸ coeff_deg_ne_zero hb
      let c := a.coeff 0 * (b.coeff 0)⁻¹
      have hc_ne : c ≠ 0 := mul_ne_zero ha_c (inv_ne_zero hb_c)
      have hc : SkewPolynomial.monomial 0 c * b = a := by
        ext m
        by_cases hm : m = 0
        · subst hm
          have h := coeff_mul_deg (SkewPolynomial.monomial 0 c) b
          rw [deg_monomial 0 hc_ne, hb0, zero_add, SkewPolynomial.coeff_monomial, if_pos rfl,
            Function.iterate_zero_apply] at h
          rw [h]
          dsimp only [c]
          rw [mul_assoc, inv_mul_cancel₀ hb_c, mul_one]
        · have hm0 : 0 < m := Nat.pos_of_ne_zero hm
          have ha_m : a.coeff m = 0 := coeff_eq_zero_of_deg_lt (ha0 ▸ hm0)
          have hbm : (SkewPolynomial.monomial 0 c * b).coeff m = 0 :=
            coeff_mul_eq_zero_of_lt (by rw [deg_monomial 0 hc_ne, hb0]; exact hm0)
          rw [ha_m, hbm]
      exact ⟨SkewPolynomial.monomial 0 c, 1, one_ne_zero, by rw [one_mul, hc]⟩
  | succ N ih =>
    intro a b hb hN
    by_cases ha : a = 0
    · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
    by_cases hle : deg b ≤ deg a
    · set k := deg a - deg b
      set c := a.coeff (deg a) * (SkewPolynomial.φ^[k] (b.coeff (deg b)))⁻¹
      set a₁ := a - SkewPolynomial.monomial k c * b
      rcases deg_sub_leading_lt ha hb hle with h0 | hlt
      · have h_eq : a = SkewPolynomial.monomial k c * b := sub_eq_zero.mp h0
        exact ⟨SkewPolynomial.monomial k c, 1, one_ne_zero, by rw [one_mul, h_eq]⟩
      · change deg a₁ < deg a at hlt
        have hle1 : deg a₁ + deg b ≤ N := by omega
        rcases ih a₁ b hb hle1 with ⟨a'₁, b', hb', hrel⟩
        refine ⟨a'₁ + b' * SkewPolynomial.monomial k c, b', hb', ?_⟩
        have ha_eq : a = a₁ + SkewPolynomial.monomial k c * b := by simp [a₁]
        calc b' * a = b' * (a₁ + SkewPolynomial.monomial k c * b) := by rw [ha_eq]
          _ = b' * a₁ + b' * (SkewPolynomial.monomial k c * b) := mul_add _ _ _
          _ = a'₁ * b + (b' * SkewPolynomial.monomial k c) * b := by rw [hrel, mul_assoc]
          _ = (a'₁ + b' * SkewPolynomial.monomial k c) * b := (add_mul _ _ _).symm
    · have hlt_ab : deg a < deg b := lt_of_not_ge hle
      set k := deg b - deg a
      set c := b.coeff (deg b) * (SkewPolynomial.φ^[k] (a.coeff (deg a)))⁻¹
      set b₁ := b - SkewPolynomial.monomial k c * a
      have hc_ne : c ≠ 0 :=
        mul_ne_zero (coeff_deg_ne_zero hb) (inv_ne_zero (φ_iterate_ne_zero _ (coeff_deg_ne_zero ha)))
      have hm_ne : SkewPolynomial.monomial k c ≠ 0 := by simp [hc_ne]
      by_cases hb₁0 : b₁ = 0
      · have h_eq : b = SkewPolynomial.monomial k c * a := sub_eq_zero.mp hb₁0
        exact ⟨1, SkewPolynomial.monomial k c, hm_ne, by rw [one_mul, h_eq]⟩
      · have hlt : deg b₁ < deg b := by
          rcases deg_sub_leading_lt hb ha (le_of_lt hlt_ab) with h0 | hlt'
          · exact absurd h0 hb₁0
          · exact hlt'
        have hle1 : deg a + deg b₁ ≤ N := by omega
        rcases ih a b₁ hb₁0 hle1 with ⟨v, u, hu, hrel⟩
        have hv : v ≠ 0 := by
          intro hv0
          rw [hv0, zero_mul] at hrel
          rcases mul_eq_zero.mp hrel with hu0 | ha0
          · exact hu hu0
          · exact ha ha0
        have hdeg_eq : deg u + deg a = deg v + deg b₁ := by
          rw [← deg_mul hu ha, hrel, deg_mul hv hb₁0]
        have hdeg_lt : deg u < deg (v * SkewPolynomial.monomial k c) := by
          rw [deg_mul hv hm_ne, deg_monomial k hc_ne]
          omega
        have hu'_ne : u + v * SkewPolynomial.monomial k c ≠ 0 :=
          add_ne_zero_of_deg_lt (mul_ne_zero hv hm_ne) hdeg_lt
        refine ⟨v, u + v * SkewPolynomial.monomial k c, hu'_ne, ?_⟩
        have hb_eq : b = b₁ + SkewPolynomial.monomial k c * a := by simp [b₁]
        calc (u + v * SkewPolynomial.monomial k c) * a
            = u * a + v * (SkewPolynomial.monomial k c * a) := by rw [add_mul, mul_assoc]
          _ = v * b₁ + v * (SkewPolynomial.monomial k c * a) := by rw [hrel]
          _ = v * (b₁ + SkewPolynomial.monomial k c * a) := (mul_add _ _ _).symm
          _ = v * b := by rw [← hb_eq]

noncomputable instance instOreSetS : OreLocalization.OreSet (nonZeroDivisors S) := by
  have h : ∀ (r : S) (s : nonZeroDivisors S), ∃ (r' : S) (s' : nonZeroDivisors S),
      (s' : S) * r = r' * s := by
    intro r s
    have hs : (s : S) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2
    rcases oreConditionAux (deg r + deg (s : S)) r s hs le_rfl with ⟨r', s', hs', hrel⟩
    exact ⟨r', ⟨s', mem_nonZeroDivisors_iff_ne_zero.mpr hs'⟩, hrel⟩
  choose r' s' hrel using h
  exact OreLocalization.oreSetOfNoZeroDivisors r' s' hrel

abbrev D : Type u := OreLocalization (nonZeroDivisors S) S

noncomputable def ιS : S →+* D := OreLocalization.numeratorRingHom

lemma ιS_injective : Function.Injective ιS := by
  refine OreLocalization.numeratorHom_inj fun x hx y hy => ?_
  have hx0 : x ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hx
  exact (mul_eq_zero.mp hy).resolve_left hx0

end RingConstruction

section SubringAndWitness

abbrev R : Type u := MonoidAlgebra BaseField (FreeMonoid (Fin 4))

noncomputable def u₀ : CoeffRing := MvPolynomial.X 0
noncomputable def v₀ : CoeffRing := MvPolynomial.X 1
noncomputable def uK : K := algebraMap CoeffRing K u₀
noncomputable def vK : K := algebraMap CoeffRing K v₀

noncomputable def baseExp : Fin 4 → (Fin 2 →₀ ℕ)
  | 0 => 0
  | 1 => Finsupp.single 0 1
  | 2 => Finsupp.single 1 2
  | 3 => Finsupp.single 0 1 + Finsupp.single 1 2

noncomputable def genCoeff (i : Fin 4) : CoeffRing :=
  MvPolynomial.monomial (baseExp i) 1

noncomputable def genS (i : Fin 4) : S :=
  SkewPolynomial.monomial 1 (algebraMap CoeffRing K (genCoeff i))

noncomputable def hBase : BaseField →+* S :=
  SkewPolynomial.CRingHom.comp ((algebraMap CoeffRing K).comp MvPolynomial.C)

lemma hBase_comm (x : BaseField) (y : S) : Commute (hBase x) y := by
  rcases x with ⟨x⟩
  fin_cases x
  · change Commute (hBase 0) y
    rw [map_zero]
    exact Commute.zero_left y
  · change Commute (hBase 1) y
    rw [map_one]
    exact Commute.one_left y

noncomputable def h : R →+* S :=
  MonoidAlgebra.liftNCRingHom hBase (FreeMonoid.lift genS) fun x y => hBase_comm x (FreeMonoid.lift genS y)

noncomputable def expWord : List (Fin 4) → (Fin 2 →₀ ℕ)
  | [] => 0
  | i :: l => baseExp i + 2 • expWord l

lemma lift_genS_eq (w : FreeMonoid (Fin 4)) :
    FreeMonoid.lift genS w =
      SkewPolynomial.monomial w.toList.length
        (algebraMap CoeffRing K (MvPolynomial.monomial (expWord w.toList) 1)) := by
  induction l : w.toList generalizing w with
  | nil =>
    have hw : w = 1 := FreeMonoid.toList.injective l
    subst hw
    simp [expWord, SkewPolynomial.C_1]
  | cons i t ih =>
    have hw : w = FreeMonoid.of i * FreeMonoid.ofList t :=
      FreeMonoid.toList.injective (by simpa using l)
    rw [hw, map_mul, FreeMonoid.lift_eval_of, ih (FreeMonoid.ofList t) rfl]
    simp only [FreeMonoid.toList_ofList, genS, genCoeff, SkewPolynomial.monomial_mul_monomial,
      φ_iterate_eq_pow, pow_one, add_comm 1 t.length, ← map_pow, ← map_mul,
      MvPolynomial.monomial_mul, MvPolynomial.monomial_pow, one_pow, one_mul, expWord]
    simp [List.length_cons, add_comm]

lemma h_single (w : FreeMonoid (Fin 4)) (c : BaseField) :
    h (MonoidAlgebra.single w c) =
      SkewPolynomial.monomial w.toList.length
        (algebraMap CoeffRing K (MvPolynomial.monomial (expWord w.toList) c)) := by
  rw [h, MonoidAlgebra.liftNCRingHom_single, lift_genS_eq, hBase]
  simp only [RingHom.coe_comp, Function.comp_apply, SkewPolynomial.CRingHom_eq_C,
    SkewPolynomial.C_mul_monomial, ← map_mul, MvPolynomial.C_mul_monomial, mul_one]

lemma even_expWord_one (l : List (Fin 4)) : 2 ∣ expWord l 1 := by
  induction l with
  | nil => simp [expWord]
  | cons i t ih =>
    rcases ih with ⟨k, hk⟩
    fin_cases i <;> simp [expWord, baseExp, hk] <;> omega

lemma expWord_inj_of_length : ∀ {l₁ l₂ : List (Fin 4)},
    l₁.length = l₂.length → expWord l₁ = expWord l₂ → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ hlen _
    exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons i₁ t₁ ih =>
    intro l₂ hlen hexp
    cases l₂ with
    | nil => simp at hlen
    | cons i₂ t₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have h0 : (expWord (i₁ :: t₁)) 0 = (expWord (i₂ :: t₂)) 0 := congrArg (· 0) hexp
      have h1 : (expWord (i₁ :: t₁)) 1 = (expWord (i₂ :: t₂)) 1 := congrArg (· 1) hexp
      have ⟨k₁, hk₁⟩ := even_expWord_one t₁
      have ⟨k₂, hk₂⟩ := even_expWord_one t₂
      simp only [expWord, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hk₁, hk₂] at h0 h1
      have hi : i₁ = i₂ ∧ expWord t₁ 0 = expWord t₂ 0 ∧ k₁ = k₂ := by
        fin_cases i₁ <;> fin_cases i₂ <;> simp [baseExp] at h0 h1 <;> omega
      rcases hi with ⟨hi_eq, ht0, hk_eq⟩
      subst hi_eq
      have ht_eq : expWord t₁ = expWord t₂ := by
        ext j
        fin_cases j
        · exact ht0
        · simp [hk₁, hk₂, hk_eq]
      rw [ih hlen ht_eq]

lemma expWord_one_add_two_le (l : List (Fin 4)) :
    expWord l 1 + 2 ≤ 2 ^ (l.length + 1) := by
  induction l with
  | nil => simp [expWord]
  | cons i t ih =>
    simp only [expWord, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, List.length_cons, pow_succ']
    have hb : baseExp i 1 ≤ 2 := by fin_cases i <;> simp [baseExp]
    omega

lemma expWord_append_singleton (l : List (Fin 4)) (i : Fin 4) :
    expWord (l ++ [i]) = expWord l + (2 ^ l.length) • baseExp i := by
  induction l with
  | nil => simp [expWord]
  | cons j t ih =>
    simp only [List.cons_append, expWord, ih, smul_add, add_assoc, List.length_cons]
    congr 1
    rw [smul_smul, pow_succ']

lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → S) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma coeff_mul_C (p : S) (c : K) (n : ℕ) :
    (p * SkewPolynomial.C c).coeff n = p.coeff n * SkewPolynomial.φ^[n] c := by
  induction p using SkewPolynomial.induction with
  | h0 => simp
  | ha m r q _ _ ih =>
    rw [add_mul, SkewPolynomial.coeff_add, SkewPolynomial.coeff_add,
      SkewPolynomial.monomial_mul_C, ih, add_mul]
    simp_rw [SkewPolynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp

lemma h_apply_coeff (r : R) (n : ℕ) :
    (h r).coeff n = algebraMap CoeffRing K
      (∑ w ∈ r.coeff.support with w.toList.length = n,
        MvPolynomial.monomial (expWord w.toList) (r.coeff w)) := by
  have hr : r = r.coeff.sum (fun w c => MonoidAlgebra.single w c) :=
    (MonoidAlgebra.sum_coeff_single r).symm
  conv_lhs => rw [hr]
  rw [Finsupp.sum, map_sum, coeff_finset_sum]
  simp_rw [h_single, SkewPolynomial.coeff_monomial]
  rw [map_sum, ← Finset.sum_filter]

lemma h_injective : Function.Injective h := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra hr0
  have hsupp : r.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by simpa using hr0)
  rcases hsupp with ⟨w, hw⟩
  have hcoeff_w : r.coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
  set n := w.toList.length
  have h0 : (h r).coeff n = 0 := by rw [hr, SkewPolynomial.coeff_zero]
  rw [h_apply_coeff] at h0
  have hpoly0 : (∑ l ∈ r.coeff.support with l.toList.length = n,
      MvPolynomial.monomial (expWord l.toList) (r.coeff l)) = 0 :=
    (IsFractionRing.injective CoeffRing K) (by simpa using h0)
  have hc := congrArg (MvPolynomial.coeff (expWord w.toList)) hpoly0
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single w] at hc
  · simp [hcoeff_w] at hc
  · intro l hl hne
    have hlen : l.toList.length = n := (Finset.mem_filter.mp hl).2
    rw [if_neg]
    intro heq
    exact hne (FreeMonoid.toList.injective (expWord_inj_of_length hlen heq))
  · intro hnot
    have hw' : w ∈ r.coeff.support.filter (fun l => l.toList.length = n) :=
      Finset.mem_filter.mpr ⟨hw, rfl⟩
    exact absurd hw' hnot

noncomputable def ι : R →+* D := ιS.comp h

lemma ι_injective : Function.Injective ι := ιS_injective.comp h_injective

lemma mem_ker_imp_last_lt_two {r₀ r₁ : R} (heq : h r₀ * SkewPolynomial.C vK = h r₁) :
    ∀ w ∈ r₀.coeff.support, ∃ w' : List (Fin 4), ∃ i : Fin 2,
      w.toList = w' ++ [Fin.castLE (by decide) i] := by
  intro w hw
  have hcoeff_w : r₀.coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
  set n := w.toList.length
  have hcoeff_eq : (h r₀ * SkewPolynomial.C vK).coeff n = (h r₁).coeff n := by rw [heq]
  have hr₀_mul : (h r₀ * SkewPolynomial.C vK).coeff n =
      (h r₀).coeff n * vK ^ (2 ^ n) := by
    rw [coeff_mul_C, φ_iterate_eq_pow]
  rw [hr₀_mul, h_apply_coeff, h_apply_coeff] at hcoeff_eq
  have hvK_pow : vK ^ (2 ^ n) =
      algebraMap CoeffRing K (MvPolynomial.monomial (Finsupp.single (1 : Fin 2) (2 ^ n)) 1) := by
    rw [vK, v₀, MvPolynomial.X, ← map_pow, MvPolynomial.monomial_pow, one_pow,
      Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hvK_pow, ← map_mul, Finset.sum_mul] at hcoeff_eq
  have hpoly_eq : (∑ l ∈ r₀.coeff.support with l.toList.length = n,
      MvPolynomial.monomial (expWord l.toList) (r₀.coeff l) *
        MvPolynomial.monomial (Finsupp.single (1 : Fin 2) (2 ^ n)) 1) =
      ∑ l' ∈ r₁.coeff.support with l'.toList.length = n,
        MvPolynomial.monomial (expWord l'.toList) (r₁.coeff l') :=
    (IsFractionRing.injective CoeffRing K) hcoeff_eq
  have hm_lhs : MvPolynomial.coeff (expWord w.toList + Finsupp.single (1 : Fin 2) (2 ^ n))
      (∑ l ∈ r₀.coeff.support with l.toList.length = n,
        MvPolynomial.monomial (expWord l.toList) (r₀.coeff l) *
          MvPolynomial.monomial (Finsupp.single (1 : Fin 2) (2 ^ n)) 1) = r₀.coeff w := by
    simp only [MvPolynomial.monomial_mul, mul_one, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single w]
    · rw [if_pos rfl]
    · intro l hl hne
      have hlen : l.toList.length = n := (Finset.mem_filter.mp hl).2
      rw [if_neg]
      intro heq'
      have heq'' : expWord l.toList = expWord w.toList := by
        ext j
        have hj := congrArg (· j) heq'
        simp only [Finsupp.coe_add, Pi.add_apply] at hj
        omega
      exact hne (FreeMonoid.toList.injective (expWord_inj_of_length hlen heq''))
    · intro hnot
      have hw' : w ∈ r₀.coeff.support.filter (fun l => l.toList.length = n) :=
        Finset.mem_filter.mpr ⟨hw, rfl⟩
      exact absurd hw' hnot
  have hm := congrArg (MvPolynomial.coeff (expWord w.toList + Finsupp.single (1 : Fin 2) (2 ^ n))) hpoly_eq
  rw [hm_lhs] at hm
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hm
  cases hlist : w.toList using List.reverseRecOn with
  | nil =>
    exfalso
    have hn0 : n = 0 := by simp [n, hlist]
    have hzero : (∑ l' ∈ r₁.coeff.support with l'.toList.length = n,
        if expWord l'.toList = expWord w.toList + Finsupp.single (1 : Fin 2) (2 ^ n) then r₁.coeff l' else 0) = 0 := by
      refine Finset.sum_eq_zero fun l' hl' => ?_
      have hl'0 : l'.toList = [] := List.length_eq_zero_iff.mp ((Finset.mem_filter.mp hl').2.trans hn0)
      rw [if_neg]
      intro heq'
      have h1 := congrArg (· (1 : Fin 2)) heq'
      simp [hl'0, hlist, expWord, hn0] at h1
    rw [hzero] at hm
    exact hcoeff_w hm
  | append_singleton w' j =>
    have hj : j = 0 ∨ j = 1 := by
      by_contra hnot
      have hj23 : j = 2 ∨ j = 3 := by fin_cases j <;> simp_all
      have h_ge : 2 ^ (n + 1) ≤ ((expWord w.toList + Finsupp.single (1 : Fin 2) (2 ^ n)) : Fin 2 →₀ ℕ) 1 := by
        have hlen_w : w'.length + 1 = n := by simp [n, hlist]
        have hbe : 2 ≤ baseExp j 1 := by rcases hj23 with rfl | rfl <;> simp [baseExp]
        rw [hlist, expWord_append_singleton]
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finsupp.single_eq_same]
        have h2n : 2 ^ n = 2 * 2 ^ w'.length := by rw [← hlen_w, pow_succ']
        have h2n1 : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
        have hmul : 2 ^ n ≤ 2 ^ w'.length * (baseExp j) 1 := by
          calc 2 ^ n = 2 ^ w'.length * 2 := by rw [h2n, mul_comm]
            _ ≤ 2 ^ w'.length * (baseExp j) 1 := Nat.mul_le_mul_left _ hbe
        omega
      have hzero : (∑ l' ∈ r₁.coeff.support with l'.toList.length = n,
          if expWord l'.toList = expWord w.toList + Finsupp.single (1 : Fin 2) (2 ^ n) then r₁.coeff l' else 0) = 0 := by
        refine Finset.sum_eq_zero fun l' hl' => ?_
        have hlt := expWord_one_add_two_le l'.toList
        have hlen' : l'.toList.length = n := (Finset.mem_filter.mp hl').2
        rw [hlen'] at hlt
        rw [if_neg]
        intro heq'
        have h1 := congrArg (· (1 : Fin 2)) heq'
        omega
      rw [hzero] at hm
      exact hcoeff_w hm
    rcases hj with rfl | rfl
    · exact ⟨w', 0, rfl⟩
    · exact ⟨w', 1, rfl⟩

lemma ker_coeff_one_eq_zero {r₀ r₁ : R} (heq : h r₀ * SkewPolynomial.C vK = h r₁) :
    r₀.coeff 1 = 0 := by
  by_contra hne
  rcases mem_ker_imp_last_lt_two heq 1 (Finsupp.mem_support_iff.mpr hne) with ⟨w', i, hlist⟩
  have h1 : ([] : List (Fin 4)).length = (w' ++ [Fin.castLE (by decide) i]).length :=
    congrArg List.length hlist
  simp at h1

noncomputable def coeffRight0 : R →+ R :=
  MonoidAlgebra.liftNC (MonoidAlgebra.singleAddHom (1 : FreeMonoid (Fin 4))) fun w =>
    match w.toList.reverse with
    | 0 :: rest => MonoidAlgebra.single (FreeMonoid.ofList rest.reverse) 1
    | _ => 0

lemma coeffRight0_single (w : FreeMonoid (Fin 4)) (c : BaseField) :
    coeffRight0 (MonoidAlgebra.single w c) =
      match w.toList.reverse with
      | 0 :: rest => MonoidAlgebra.single (FreeMonoid.ofList rest.reverse) c
      | _ => 0 := by
  rw [coeffRight0, MonoidAlgebra.liftNC_single]
  simp only [MonoidAlgebra.singleAddHom_apply]
  cases hrev : w.toList.reverse with
  | nil => simp
  | cons a rest =>
    fin_cases a
    · simp only [Fin.zero_eta]
      rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]
    · simp
    · simp
    · simp

lemma coeffRight0_mul_of_coeff_one_eq_zero (s r : R) (hr1 : r.coeff 1 = 0) :
    coeffRight0 (s * r) = s * coeffRight0 r := by
  have hs : s = s.coeff.sum (fun u a => MonoidAlgebra.single u a) :=
    (MonoidAlgebra.sum_coeff_single s).symm
  have hr : r = r.coeff.sum (fun w b => MonoidAlgebra.single w b) :=
    (MonoidAlgebra.sum_coeff_single r).symm
  conv_lhs => rw [hs, hr, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum, MonoidAlgebra.single_mul_single]
  conv_rhs => rw [hs, hr, Finsupp.sum, Finsupp.sum, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w hw => ?_
  have hw1 : w ≠ 1 := by
    intro h
    subst h
    exact Finsupp.mem_support_iff.mp hw hr1
  have hne_list : w.toList ≠ [] := by
    intro h
    exact hw1 (FreeMonoid.toList.injective h)
  rw [coeffRight0_single, coeffRight0_single]
  have hrev_mul : (u * w).toList.reverse = w.toList.reverse ++ u.toList.reverse := by
    rw [FreeMonoid.toList_mul, List.reverse_append]
  cases hrev : w.toList.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hne_list
  | cons a rest =>
    rw [hrev_mul, hrev, List.cons_append]
    fin_cases a
    · simp only [Fin.zero_eta]
      rw [MonoidAlgebra.single_mul_single]
      congr 1
      apply FreeMonoid.toList.injective
      simp [FreeMonoid.toList_mul]
    · simp
    · simp
    · simp

noncomputable def aElem : D := ιS (SkewPolynomial.C vK)

noncomputable def x₀ : R := MonoidAlgebra.single (FreeMonoid.of 0) 1
noncomputable def x₁ : R := MonoidAlgebra.single (FreeMonoid.of 1) 1
noncomputable def y₀ : R := MonoidAlgebra.single (FreeMonoid.of 2) 1
noncomputable def y₁ : R := MonoidAlgebra.single (FreeMonoid.of 3) 1

lemma h_x₀_mul_vK : h x₀ * SkewPolynomial.C vK = h y₀ := by
  simp only [x₀, y₀, h_single, FreeMonoid.toList_of, List.length_singleton, expWord, baseExp,
    smul_zero, add_zero]
  rw [SkewPolynomial.monomial_mul_C, φ_iterate_eq_pow, pow_one, MvPolynomial.monomial_zero',
    MvPolynomial.C_1, map_one, one_mul, vK, v₀, MvPolynomial.X, ← map_pow, MvPolynomial.monomial_pow]
  simp

lemma h_x₁_mul_vK : h x₁ * SkewPolynomial.C vK = h y₁ := by
  simp only [x₁, y₁, h_single, FreeMonoid.toList_of, List.length_singleton, expWord, baseExp,
    smul_zero, add_zero]
  rw [SkewPolynomial.monomial_mul_C, φ_iterate_eq_pow, pow_one, vK, v₀, MvPolynomial.X,
    ← map_pow, ← map_mul, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul]
  simp

lemma ι_x₀_mul_a : ι x₀ * aElem = ι y₀ := by
  rw [ι, aElem, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, h_x₀_mul_vK]

lemma ι_x₁_mul_a : ι x₁ * aElem = ι y₁ := by
  rw [ι, aElem, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, h_x₁_mul_vK]

lemma ι_x₁_ne_zero : ι x₁ ≠ 0 := by
  intro h0
  have hx10 : x₁ = 0 := ι_injective (by simpa using h0)
  have hc := congrArg (fun r : R => r.coeff (FreeMonoid.of 1)) hx10
  simp [x₁] at hc

lemma ker_mul_of_eq {r₀ r₁ : R} (heq : ι r₀ * aElem = ι (-r₁)) (s : R) :
    coeffRight0 (s * r₀) = s * coeffRight0 r₀ := by
  have heqS : h r₀ * SkewPolynomial.C vK = h (-r₁) := by
    apply ιS_injective
    simpa [ι, aElem] using heq
  exact coeffRight0_mul_of_coeff_one_eq_zero s r₀ (ker_coeff_one_eq_zero heqS)

lemma coeffRight0_x₀ : coeffRight0 x₀ = 1 := by
  dsimp only [x₀]
  rw [coeffRight0_single]
  simp [FreeMonoid.toList_of]
  rfl

lemma coeffRight0_x₁ : coeffRight0 x₁ = 0 := by
  dsimp only [x₁]
  rw [coeffRight0_single]
  simp [FreeMonoid.toList_of]

end SubringAndWitness

def RWrap : Type u := R
def DWrap : Type u := D

noncomputable instance instRingRWrap : Ring RWrap := inferInstanceAs (Ring R)
noncomputable instance instDivisionRingDWrap : DivisionRing DWrap := inferInstanceAs (DivisionRing D)

noncomputable def ιWrap : RWrap →+* DWrap := ι
lemma ιWrap_injective : Function.Injective ιWrap := ι_injective

noncomputable def aWrap : DWrap := aElem
noncomputable def x₀W : RWrap := x₀
noncomputable def x₁W : RWrap := x₁
noncomputable def y₀W : RWrap := y₀
noncomputable def y₁W : RWrap := y₁

lemma ιWrap_x₀_mul_a : ιWrap x₀W * aWrap = ιWrap y₀W := ι_x₀_mul_a
lemma ιWrap_x₁_mul_a : ιWrap x₁W * aWrap = ιWrap y₁W := ι_x₁_mul_a
lemma ιWrap_x₁_ne_zero : ιWrap x₁W ≠ 0 := ι_x₁_ne_zero

noncomputable def coeffRight0W : RWrap →+ RWrap := coeffRight0
lemma coeffRight0W_x₀ : coeffRight0W x₀W = 1 := coeffRight0_x₀
lemma coeffRight0W_x₁ : coeffRight0W x₁W = 0 := coeffRight0_x₁
lemma coeffRight0W_mul_of_eq {r₀ r₁ : RWrap} (heq : ιWrap r₀ * aWrap = ιWrap (-r₁)) (s : RWrap) :
    coeffRight0W (s * r₀) = s * coeffRight0W r₀ := ker_mul_of_eq heq s

end OMA.P_mo_475352

theorem OMA.solution : type_of% @OMA.S_mo_475352.main := by
  refine ⟨OMA.P_mo_475352.RWrap, OMA.P_mo_475352.DWrap, inferInstance, inferInstance,
    OMA.P_mo_475352.ιWrap, OMA.P_mo_475352.ιWrap_injective, ?_⟩
  letI : Module OMA.P_mo_475352.RWrap OMA.P_mo_475352.DWrap :=
    Module.compHom OMA.P_mo_475352.DWrap OMA.P_mo_475352.ιWrap
  let M : Submodule OMA.P_mo_475352.RWrap OMA.P_mo_475352.DWrap :=
    Submodule.span OMA.P_mo_475352.RWrap {OMA.P_mo_475352.aWrap, (1 : OMA.P_mo_475352.DWrap)}
  let q : (Fin 2 → OMA.P_mo_475352.RWrap) →ₗ[OMA.P_mo_475352.RWrap] M :=
    { toFun := fun f =>
        ⟨f 0 • OMA.P_mo_475352.aWrap + f 1 • (1 : OMA.P_mo_475352.DWrap),
          Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
      map_add' := fun f g => by
        ext
        simp only [Pi.add_apply, add_smul, Submodule.coe_add]
        abel
      map_smul' := fun r f => by
        ext
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply,
          SetLike.val_smul] }
  have hq_surj : Function.Surjective q := by
    rintro ⟨m, hm⟩
    rcases Submodule.mem_span_pair.mp hm with ⟨r₀, r₁, hmr⟩
    refine ⟨fun i => if i = 0 then r₀ else r₁, ?_⟩
    ext
    simpa [q] using hmr
  have hv₀_mem : (fun i : Fin 2 => if i = 0 then OMA.P_mo_475352.x₀W else -OMA.P_mo_475352.y₀W) ∈
      LinearMap.ker q := by
    rw [LinearMap.mem_ker]
    ext
    change OMA.P_mo_475352.x₀W • OMA.P_mo_475352.aWrap +
        (-OMA.P_mo_475352.y₀W) • (1 : OMA.P_mo_475352.DWrap) = 0
    change OMA.P_mo_475352.ιWrap OMA.P_mo_475352.x₀W * OMA.P_mo_475352.aWrap +
        OMA.P_mo_475352.ιWrap (-OMA.P_mo_475352.y₀W) * 1 = 0
    rw [OMA.P_mo_475352.ιWrap_x₀_mul_a, map_neg, mul_one, add_neg_cancel]
  have hv₁_mem : (fun i : Fin 2 => if i = 0 then OMA.P_mo_475352.x₁W else -OMA.P_mo_475352.y₁W) ∈
      LinearMap.ker q := by
    rw [LinearMap.mem_ker]
    ext
    change OMA.P_mo_475352.x₁W • OMA.P_mo_475352.aWrap +
        (-OMA.P_mo_475352.y₁W) • (1 : OMA.P_mo_475352.DWrap) = 0
    change OMA.P_mo_475352.ιWrap OMA.P_mo_475352.x₁W * OMA.P_mo_475352.aWrap +
        OMA.P_mo_475352.ιWrap (-OMA.P_mo_475352.y₁W) * 1 = 0
    rw [OMA.P_mo_475352.ιWrap_x₁_mul_a, map_neg, mul_one, add_neg_cancel]
  let v₀ : LinearMap.ker q := ⟨_, hv₀_mem⟩
  let v₁ : LinearMap.ker q := ⟨_, hv₁_mem⟩
  let d : OMA.P_mo_475352.DWrap := -(OMA.P_mo_475352.ιWrap OMA.P_mo_475352.x₀W *
    (OMA.P_mo_475352.ιWrap OMA.P_mo_475352.x₁W)⁻¹)
  let z : OMA.P_mo_475352.DWrap ⊗[ℤ] LinearMap.ker q :=
    ((1 : OMA.P_mo_475352.DWrap) ⊗ₜ[ℤ] v₀) + (d ⊗ₜ[ℤ] v₁)
  refine ⟨M, 2, q, hq_surj, z, ?_, ?_⟩
  · have hker_eq : ∀ v : LinearMap.ker q,
        OMA.P_mo_475352.ιWrap (v.1 0) * OMA.P_mo_475352.aWrap =
          OMA.P_mo_475352.ιWrap (-v.1 1) := by
      intro v
      have hv := LinearMap.mem_ker.mp v.2
      have hv0 := congrArg Subtype.val hv
      change v.1 0 • OMA.P_mo_475352.aWrap + v.1 1 • (1 : OMA.P_mo_475352.DWrap) = 0 at hv0
      change OMA.P_mo_475352.ιWrap (v.1 0) * OMA.P_mo_475352.aWrap +
          OMA.P_mo_475352.ιWrap (v.1 1) * 1 = 0 at hv0
      rwa [mul_one, add_eq_zero_iff_eq_neg, ← map_neg] at hv0
    let π : LinearMap.ker q →ₗ[OMA.P_mo_475352.RWrap] OMA.P_mo_475352.RWrap :=
      { toFun := fun v => OMA.P_mo_475352.coeffRight0W (v.1 0)
        map_add' := fun a b => by simp [map_add]
        map_smul' := fun s a => by
          simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          exact OMA.P_mo_475352.coeffRight0W_mul_of_eq (hker_eq a) s }
    let B : OMA.P_mo_475352.DWrap →ₗ[ℤ] LinearMap.ker q →ₗ[ℤ] OMA.P_mo_475352.DWrap :=
      { toFun := fun b =>
          { toFun := fun v => b * OMA.P_mo_475352.ιWrap (π v)
            map_add' := fun u w => by simp [map_add, mul_add]
            map_smul' := fun n u => by
              simp only [LinearMap.map_smul, map_zsmul, mul_smul_comm, RingHom.id_apply] }
        map_add' := fun b₁ b₂ => by
          ext u
          simp [add_mul]
        map_smul' := fun n b => by
          ext u
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_mul_assoc,
            RingHom.id_apply] }
    let Ψ : (OMA.P_mo_475352.DWrap ⊗[ℤ] LinearMap.ker q) →+ OMA.P_mo_475352.DWrap :=
      (TensorProduct.lift B).toAddMonoidHom
    have hker : ∀ x ∈ balancingRelations OMA.P_mo_475352.ιWrap, Ψ x = 0 := by
      intro x hx
      rw [balancingRelations] at hx
      induction hx using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨b, r, v, rfl⟩
        rw [map_sub]
        simp only [Ψ, LinearMap.toAddMonoidHom_coe, TensorProduct.lift.tmul, B,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.map_smul, smul_eq_mul, map_mul,
          mul_assoc, sub_self]
      | zero => exact map_zero Ψ
      | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
      | smul n _ _ ih => rw [map_zsmul, ih, zsmul_zero]
    intro hz
    have hΨz : Ψ z = 0 := hker z hz
    have hπ0 : π v₀ = 1 := by
      dsimp only [π, v₀]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, OMA.P_mo_475352.coeffRight0W_x₀]
    have hπ1 : π v₁ = 0 := by
      dsimp only [π, v₁]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, OMA.P_mo_475352.coeffRight0W_x₁]
    have h1 : Ψ z = 1 := by
      dsimp only [z, Ψ]
      rw [map_add, LinearMap.toAddMonoidHom_coe, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      simp only [B, LinearMap.coe_mk, AddHom.coe_mk, hπ0, hπ1, map_one, map_zero,
        mul_one, mul_zero, add_zero]
    rw [h1] at hΨz
    exact one_ne_zero hΨz
  · let e₀ : Fin 2 → OMA.P_mo_475352.RWrap := fun i => if i = 0 then 1 else 0
    let e₁ : Fin 2 → OMA.P_mo_475352.RWrap := fun i => if i = 1 then 1 else 0
    have hv₀_eq : (v₀ : Fin 2 → OMA.P_mo_475352.RWrap) =
        OMA.P_mo_475352.x₀W • e₀ + (-OMA.P_mo_475352.y₀W) • e₁ := by
      ext i; fin_cases i <;> simp [v₀, e₀, e₁]
    have hv₁_eq : (v₁ : Fin 2 → OMA.P_mo_475352.RWrap) =
        OMA.P_mo_475352.x₁W • e₀ + (-OMA.P_mo_475352.y₁W) • e₁ := by
      ext i; fin_cases i <;> simp [v₁, e₀, e₁]
    have hrel (b : OMA.P_mo_475352.DWrap) (r : OMA.P_mo_475352.RWrap)
        (v : Fin 2 → OMA.P_mo_475352.RWrap) :
        (b ⊗ₜ[ℤ] (r • v)) - ((b * OMA.P_mo_475352.ιWrap r) ⊗ₜ[ℤ] v) ∈
          balancingRelations OMA.P_mo_475352.ιWrap := by
      rw [← neg_sub]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨b, r, v, rfl⟩)
    have hsum_e₀ : ((1 : OMA.P_mo_475352.DWrap) * OMA.P_mo_475352.ιWrap OMA.P_mo_475352.x₀W) ⊗ₜ[ℤ] e₀ +
        (d * OMA.P_mo_475352.ιWrap OMA.P_mo_475352.x₁W) ⊗ₜ[ℤ] e₀ = 0 := by
      rw [← TensorProduct.add_tmul]
      have h0 : (1 : OMA.P_mo_475352.DWrap) * OMA.P_mo_475352.ιWrap OMA.P_mo_475352.x₀W +
          d * OMA.P_mo_475352.ιWrap OMA.P_mo_475352.x₁W = 0 := by
        dsimp only [d]
        rw [one_mul, neg_mul, mul_assoc, inv_mul_cancel₀ OMA.P_mo_475352.ιWrap_x₁_ne_zero,
          mul_one, add_neg_cancel]
      rw [h0, TensorProduct.zero_tmul]
    have hsum_e₁ : ((1 : OMA.P_mo_475352.DWrap) * OMA.P_mo_475352.ιWrap (-OMA.P_mo_475352.y₀W)) ⊗ₜ[ℤ] e₁ +
        (d * OMA.P_mo_475352.ιWrap (-OMA.P_mo_475352.y₁W)) ⊗ₜ[ℤ] e₁ = 0 := by
      rw [← TensorProduct.add_tmul]
      have h0 : (1 : OMA.P_mo_475352.DWrap) * OMA.P_mo_475352.ιWrap (-OMA.P_mo_475352.y₀W) +
          d * OMA.P_mo_475352.ιWrap (-OMA.P_mo_475352.y₁W) = 0 := by
        dsimp only [d]
        rw [one_mul, map_neg, map_neg, neg_mul, mul_neg, neg_neg,
          ← OMA.P_mo_475352.ιWrap_x₀_mul_a, ← OMA.P_mo_475352.ιWrap_x₁_mul_a,
          ← mul_assoc, mul_assoc (OMA.P_mo_475352.ιWrap OMA.P_mo_475352.x₀W),
          inv_mul_cancel₀ OMA.P_mo_475352.ιWrap_x₁_ne_zero, mul_one, neg_add_cancel]
      rw [h0, TensorProduct.zero_tmul]
    have hmap : TensorProduct.map LinearMap.id ((LinearMap.ker q).subtype.restrictScalars ℤ) z =
        (((1 : OMA.P_mo_475352.DWrap) ⊗ₜ[ℤ] (OMA.P_mo_475352.x₀W • e₀)) -
          ((1 * OMA.P_mo_475352.ιWrap OMA.P_mo_475352.x₀W) ⊗ₜ[ℤ] e₀)) +
        ((d ⊗ₜ[ℤ] (OMA.P_mo_475352.x₁W • e₀)) -
          ((d * OMA.P_mo_475352.ιWrap OMA.P_mo_475352.x₁W) ⊗ₜ[ℤ] e₀)) +
        (((1 : OMA.P_mo_475352.DWrap) ⊗ₜ[ℤ] ((-OMA.P_mo_475352.y₀W) • e₁)) -
          ((1 * OMA.P_mo_475352.ιWrap (-OMA.P_mo_475352.y₀W)) ⊗ₜ[ℤ] e₁)) +
        ((d ⊗ₜ[ℤ] ((-OMA.P_mo_475352.y₁W) • e₁)) -
          ((d * OMA.P_mo_475352.ιWrap (-OMA.P_mo_475352.y₁W)) ⊗ₜ[ℤ] e₁)) := by
      dsimp only [z]
      rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
      simp only [LinearMap.id_apply, LinearMap.restrictScalars_apply, Submodule.coe_subtype,
        hv₀_eq, hv₁_eq, TensorProduct.tmul_add]
      calc (1 ⊗ₜ[ℤ] (OMA.P_mo_475352.x₀W • e₀) + 1 ⊗ₜ[ℤ] ((-OMA.P_mo_475352.y₀W) • e₁)) +
            (d ⊗ₜ[ℤ] (OMA.P_mo_475352.x₁W • e₀) + d ⊗ₜ[ℤ] ((-OMA.P_mo_475352.y₁W) • e₁))
          = (1 ⊗ₜ[ℤ] (OMA.P_mo_475352.x₀W • e₀) + d ⊗ₜ[ℤ] (OMA.P_mo_475352.x₁W • e₀)) +
            (1 ⊗ₜ[ℤ] ((-OMA.P_mo_475352.y₀W) • e₁) + d ⊗ₜ[ℤ] ((-OMA.P_mo_475352.y₁W) • e₁)) -
            (((1 : OMA.P_mo_475352.DWrap) * OMA.P_mo_475352.ιWrap OMA.P_mo_475352.x₀W) ⊗ₜ[ℤ] e₀ +
              (d * OMA.P_mo_475352.ιWrap OMA.P_mo_475352.x₁W) ⊗ₜ[ℤ] e₀) -
            (((1 : OMA.P_mo_475352.DWrap) * OMA.P_mo_475352.ιWrap (-OMA.P_mo_475352.y₀W)) ⊗ₜ[ℤ] e₁ +
              (d * OMA.P_mo_475352.ιWrap (-OMA.P_mo_475352.y₁W)) ⊗ₜ[ℤ] e₁) := by
            rw [hsum_e₀, hsum_e₁, sub_zero, sub_zero]
            abel
        _ = _ := by abel
    rw [hmap]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (hrel 1 OMA.P_mo_475352.x₀W e₀) (hrel d OMA.P_mo_475352.x₁W e₀))
      (hrel 1 (-OMA.P_mo_475352.y₀W) e₁)) (hrel d (-OMA.P_mo_475352.y₁W) e₁)
