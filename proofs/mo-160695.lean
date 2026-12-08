import OMAStatements.S_mo_160695

open OMA.S_mo_160695

namespace OMA.P_mo_160695

section BinaryForms

variable (k : Type*) [Field k]

private noncomputable def binDeg (r : ℕ) (i : Fin (r + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![i.1, r - i.1]

private lemma binDeg_apply_zero (r : ℕ) (i : Fin (r + 1)) :
    binDeg r i 0 = i.1 := by
  simp [binDeg]

private lemma binDeg_apply_one (r : ℕ) (i : Fin (r + 1)) :
    binDeg r i 1 = r - i.1 := by
  simp [binDeg]

private lemma binDeg_degree (r : ℕ) (i : Fin (r + 1)) :
    (binDeg r i).degree = r := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, binDeg_apply_zero, binDeg_apply_one]
  omega

private lemma binDeg_injective (r : ℕ) : Function.Injective (binDeg r) := by
  intro i j h
  have h0 : binDeg r i 0 = binDeg r j 0 := congrArg (fun f => f 0) h
  rw [binDeg_apply_zero, binDeg_apply_zero] at h0
  exact Fin.ext h0

private lemma eq_binDeg_of_degree {r : ℕ} {d : Fin 2 →₀ ℕ} (hd : d.degree = r) :
    ∃ i : Fin (r + 1), d = binDeg r i := by
  have hsum : d 0 + d 1 = r := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
    exact hd
  refine ⟨⟨d 0, by omega⟩, ?_⟩
  ext j
  fin_cases j
  · simp [binDeg_apply_zero]
  · simp [binDeg_apply_one]; omega

private noncomputable def binaryFormsEquiv (r : ℕ) :
    BinaryForms k r ≃ₗ[k] (Fin (r + 1) → k) where
  toFun p i := MvPolynomial.coeff (binDeg r i) p.1
  map_add' p q := by ext i; simp
  map_smul' c p := by ext i; simp
  invFun v :=
    ⟨Finset.univ.sum (fun i : Fin (r + 1) => MvPolynomial.monomial (binDeg r i) (v i)), by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ =>
        MvPolynomial.isHomogeneous_monomial (v i) (binDeg_degree r i))⟩
  left_inv p := by
    apply Subtype.ext
    ext d
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hd : d.degree = r
    · obtain ⟨i, rfl⟩ := eq_binDeg_of_degree hd
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [if_neg]
        exact fun h => hji (binDeg_injective r h)
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · rw [Finset.sum_eq_zero]
      · exact (MvPolynomial.IsHomogeneous.coeff_eq_zero p.2 hd).symm
      · intro i _
        rw [if_neg]
        intro h
        exact hd (h ▸ binDeg_degree r i)
  right_inv v := by
    ext j
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [if_neg]
      exact fun h => hij (binDeg_injective r h)
    · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma finrank_binaryForms (r : ℕ) :
    Module.finrank k (BinaryForms k r) = r + 1 := by
  rw [(binaryFormsEquiv k r).finrank_eq, Module.finrank_fin_fun]

private lemma finrank_coefficientTuples (n r : ℕ) :
    Module.finrank k (CoefficientTuples k n r) = (n + 1) * (r + 1) := by
  have : Module.Finite k (BinaryForms k r) :=
    Module.Finite.equiv (binaryFormsEquiv k r).symm
  rw [Module.finrank_pi_fintype]
  simp [finrank_binaryForms]

private lemma mapExpectedDimension_eq (n d r : ℕ) :
    mapExpectedDimension k n d r = affineExpectedDimension n d r - 1 := by
  unfold mapExpectedDimension affineExpectedDimension
  rw [finrank_coefficientTuples, finrank_binaryForms]
  push_cast
  ring

private lemma finite_binaryForms [Finite k] (r : ℕ) : Finite (BinaryForms k r) :=
  Equiv.finite_iff (binaryFormsEquiv k r).toEquiv |>.mpr inferInstance

private lemma natCard_binaryForms [Finite k] (r : ℕ) :
    Nat.card (BinaryForms k r) = (Nat.card k) ^ (r + 1) := by
  rw [Nat.card_congr (binaryFormsEquiv k r).toEquiv, Nat.card_fun, Nat.card_fin]

private noncomputable def nonzeroEquivUnitsProdProj (V : Type*) [AddCommGroup V] [Module k V] :
    {v : V // v ≠ 0} ≃ kˣ × Projectivization k V where
  toFun v :=
    let L := Projectivization.mk k v.1 v.2
    let a := Classical.choose (Projectivization.exists_smul_eq_mk_rep k v.1 v.2)
    (a⁻¹, L)
  invFun p :=
    ⟨p.1 • p.2.rep, by
      intro h
      have h0 : p.2.rep = 0 := by
        have := congrArg (fun w => p.1⁻¹ • w) h
        simpa using this
      exact Projectivization.rep_nonzero p.2 h0⟩
  left_inv v := by
    apply Subtype.ext
    dsimp only
    set a := Classical.choose (Projectivization.exists_smul_eq_mk_rep k v.1 v.2)
    have ha : a • v.1 = (Projectivization.mk k v.1 v.2).rep :=
      Classical.choose_spec (Projectivization.exists_smul_eq_mk_rep k v.1 v.2)
    rw [← ha, inv_smul_smul]
  right_inv p := by
    rcases p with ⟨c, L⟩
    dsimp only
    have hmk : Projectivization.mk k (c • L.rep)
        (by
          intro h
          have h0 : L.rep = 0 := by
            have := congrArg (fun w => c⁻¹ • w) h
            simpa using this
          exact Projectivization.rep_nonzero L h0) = L := by
      calc Projectivization.mk k (c • L.rep) _
          = Projectivization.mk k L.rep (Projectivization.rep_nonzero L) := by
            rw [Projectivization.mk_eq_mk_iff]
            exact ⟨c, rfl⟩
        _ = L := Projectivization.mk_rep L
    apply Prod.ext
    · set a := Classical.choose (Projectivization.exists_smul_eq_mk_rep k (c • L.rep) _)
      have ha : a • (c • L.rep) = (Projectivization.mk k (c • L.rep) _).rep :=
        Classical.choose_spec (Projectivization.exists_smul_eq_mk_rep k (c • L.rep) _)
      rw [hmk] at ha
      have hmul : (a * c) • L.rep = (1 : kˣ) • L.rep := by
        simpa [mul_smul] using ha
      have hne : L.rep ≠ 0 := Projectivization.rep_nonzero L
      have hac : (a * c : k) = 1 := by
        have hsub : ((a * c : k) - 1) • L.rep = 0 := by
          rw [sub_smul, one_smul]
          exact sub_eq_zero.mpr (by simpa [Units.smul_def] using hmul)
        rcases smul_eq_zero.mp hsub with h1 | h2
        · exact sub_eq_zero.mp h1
        · exact (hne h2).elim
      have hac' : a * c = 1 := Units.ext hac
      exact inv_eq_of_mul_eq_one_right hac'
    · exact hmk

private lemma natCard_proj_mul [Finite k] (e : ℕ) :
    (Nat.card k - 1) * Nat.card (Projectivization k (BinaryForms k e)) =
      (Nat.card k) ^ (e + 1) - 1 := by
  have : Finite (BinaryForms k e) := finite_binaryForms k e
  have : Fintype k := Fintype.ofFinite k
  have : Fintype (BinaryForms k e) := Fintype.ofFinite (BinaryForms k e)
  have h1 : Nat.card {v : BinaryForms k e // v ≠ 0} =
      Nat.card kˣ * Nat.card (Projectivization k (BinaryForms k e)) := by
    rw [Nat.card_congr (nonzeroEquivUnitsProdProj k (BinaryForms k e)), Nat.card_prod]
  have h2 : Nat.card {v : BinaryForms k e // v ≠ 0} = Nat.card (BinaryForms k e) - 1 := by
    classical
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    simpa using Fintype.card_subtype_compl (fun v : BinaryForms k e => v = 0)
  have h3 : Nat.card kˣ = Nat.card k - 1 := by
    classical
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_units k
  rw [← natCard_binaryForms k e, ← h2, h1, h3]

private lemma card_proj_real_mul [Finite k] (e : ℕ) :
    ((Nat.card k : ℝ) - 1) * (Nat.card (Projectivization k (BinaryForms k e)) : ℝ) =
      (Nat.card k : ℝ) ^ (e + 1) - 1 := by
  have hq : 1 ≤ Nat.card k := Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  have hqpow : 1 ≤ (Nat.card k) ^ (e + 1) := one_le_pow₀ hq
  have hnat := natCard_proj_mul k e
  have hcast : (((Nat.card k - 1) * Nat.card (Projectivization k (BinaryForms k e)) : ℕ) : ℝ) =
      (((Nat.card k) ^ (e + 1) - 1 : ℕ) : ℝ) := congrArg Nat.cast hnat
  push_cast [hq, hqpow] at hcast
  exact hcast

end BinaryForms

section PowerSeriesIdentity

variable (k : Type*) [Field k] [Finite k]

private lemma card_proj_zero :
    (Nat.card (Projectivization k (BinaryForms k 0)) : ℝ) = 1 := by
  have h := card_proj_real_mul k 0
  have hq1 : (Nat.card k : ℝ) - 1 ≠ 0 := by
    have : Fintype k := Fintype.ofFinite k
    have h2 : 2 ≤ Nat.card k := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    have : (2 : ℝ) ≤ (Nat.card k : ℝ) := by exact_mod_cast h2
    linarith
  apply mul_left_cancel₀ hq1
  simpa using h

private lemma card_proj_one :
    (Nat.card (Projectivization k (BinaryForms k 1)) : ℝ) = (Nat.card k : ℝ) + 1 := by
  have h := card_proj_real_mul k 1
  have hq1 : (Nat.card k : ℝ) - 1 ≠ 0 := by
    have : Fintype k := Fintype.ofFinite k
    have h2 : 2 ≤ Nat.card k := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    have : (2 : ℝ) ≤ (Nat.card k : ℝ) := by exact_mod_cast h2
    linarith
  apply mul_left_cancel₀ hq1
  rw [h]
  ring

private lemma card_proj_rec (e : ℕ) :
    (Nat.card (Projectivization k (BinaryForms k (e + 2))) : ℝ) -
      (1 + (Nat.card k : ℝ)) * (Nat.card (Projectivization k (BinaryForms k (e + 1))) : ℝ) +
      (Nat.card k : ℝ) * (Nat.card (Projectivization k (BinaryForms k e)) : ℝ) = 0 := by
  have hq1 : (Nat.card k : ℝ) - 1 ≠ 0 := by
    have : Fintype k := Fintype.ofFinite k
    have h2 : 2 ≤ Nat.card k := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    have : (2 : ℝ) ≤ (Nat.card k : ℝ) := by exact_mod_cast h2
    linarith
  apply mul_left_cancel₀ hq1
  rw [mul_zero]
  have h0 := card_proj_real_mul k e
  have h1 := card_proj_real_mul k (e + 1)
  have h2 := card_proj_real_mul k (e + 2)
  have hexp :
      ((Nat.card k : ℝ) - 1) *
        ((Nat.card (Projectivization k (BinaryForms k (e + 2))) : ℝ) -
          (1 + (Nat.card k : ℝ)) * (Nat.card (Projectivization k (BinaryForms k (e + 1))) : ℝ) +
          (Nat.card k : ℝ) * (Nat.card (Projectivization k (BinaryForms k e)) : ℝ)) =
      ((Nat.card k : ℝ) - 1) * (Nat.card (Projectivization k (BinaryForms k (e + 2))) : ℝ) -
        (1 + (Nat.card k : ℝ)) *
          (((Nat.card k : ℝ) - 1) * (Nat.card (Projectivization k (BinaryForms k (e + 1))) : ℝ)) +
        (Nat.card k : ℝ) *
          (((Nat.card k : ℝ) - 1) * (Nat.card (Projectivization k (BinaryForms k e)) : ℝ)) := by
    ring
  rw [hexp, h0, h1, h2]
  ring

private lemma euler_product_eq_one (t : ℝ) :
    let q : ℝ := Nat.card k
    let W : ℕ → ℝ := fun e => (Nat.card (Projectivization k (BinaryForms k e)) : ℝ) * t ^ e
    (1 - PowerSeries.monomial 1 t) * (1 - PowerSeries.monomial 1 (q * t)) * PowerSeries.mk W = 1 := by
  intro q W
  have hP : (1 - PowerSeries.monomial 1 t) * (1 - PowerSeries.monomial 1 (q * t)) =
      (1 : PowerSeries ℝ) - PowerSeries.C (t + q * t) * PowerSeries.X +
        PowerSeries.C (q * t ^ 2) * PowerSeries.X ^ 2 := by
    have hm : ∀ a : ℝ, PowerSeries.monomial 1 a = PowerSeries.C a * PowerSeries.X := by
      intro a
      ext m
      rw [PowerSeries.coeff_monomial, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      split_ifs <;> simp
    rw [hm t, hm (q * t)]
    ring_nf
    simp [map_add, map_mul, pow_two]
    ring
  rw [hP]
  ext m
  rw [PowerSeries.coeff_one]
  have hmul :
      ((1 : PowerSeries ℝ) - PowerSeries.C (t + q * t) * PowerSeries.X +
          PowerSeries.C (q * t ^ 2) * PowerSeries.X ^ 2) * PowerSeries.mk W =
      PowerSeries.mk W - PowerSeries.C (t + q * t) * (PowerSeries.X * PowerSeries.mk W) +
        PowerSeries.C (q * t ^ 2) * (PowerSeries.X ^ 2 * PowerSeries.mk W) := by
    ring
  rw [hmul]
  rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  cases m with
  | zero =>
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, ↓reduceIte]
    have hX2 : PowerSeries.coeff 0 (PowerSeries.X ^ 2 * PowerSeries.mk W) = 0 := by
      rw [pow_two, mul_assoc, PowerSeries.coeff_zero_X_mul]
    rw [hX2, mul_zero, add_zero]
    simp only [W, pow_zero, mul_one]
    exact card_proj_zero k
  | succ m =>
    cases m with
    | zero =>
      simp only [Nat.reduceEqDiff, ↓reduceIte, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul]
      have hX2 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * PowerSeries.mk W) = 0 := by
        rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
      rw [hX2, mul_zero, add_zero]
      simp only [W, zero_add, pow_zero, pow_one, mul_one, card_proj_zero, card_proj_one]
      ring
    | succ e =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, PowerSeries.coeff_mk,
        PowerSeries.coeff_succ_X_mul]
      have hX2 : PowerSeries.coeff (e + 2) (PowerSeries.X ^ 2 * PowerSeries.mk W) = W e := by
        rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_mk]
      rw [hX2]
      simp only [W]
      have hrec := card_proj_rec k e
      have hfac :
          (Nat.card (Projectivization k (BinaryForms k (e + 2))) : ℝ) * t ^ (e + 2) -
            (t + q * t) * ((Nat.card (Projectivization k (BinaryForms k (e + 1))) : ℝ) * t ^ (e + 1)) +
            q * t ^ 2 * ((Nat.card (Projectivization k (BinaryForms k e)) : ℝ) * t ^ e) =
          t ^ (e + 2) *
            ((Nat.card (Projectivization k (BinaryForms k (e + 2))) : ℝ) -
              (1 + q) * (Nat.card (Projectivization k (BinaryForms k (e + 1))) : ℝ) +
              q * (Nat.card (Projectivization k (BinaryForms k e)) : ℝ)) := by
        ring
      rw [hfac, hrec, mul_zero]

end PowerSeriesIdentity

section HomogeneousDivisors

variable {k : Type*} [Field k]

private lemma homogeneousComponent_ne_zero_of_mem_deg
    {f : MvPolynomial (Fin 2) k} {j : ℕ}
    (hj : j ∈ f.support.image Finsupp.degree) :
    MvPolynomial.homogeneousComponent j f ≠ 0 := by
  rw [Finset.mem_image] at hj
  rcases hj with ⟨d, hd, rfl⟩
  intro h0
  have hcoeff := congrArg (MvPolynomial.coeff d) h0
  rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl, MvPolynomial.coeff_zero] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hd) hcoeff

private lemma homogeneousComponent_eq_zero_of_lt_min
    {f : MvPolynomial (Fin 2) k} {m j : ℕ}
    (hm : ∀ d ∈ f.support, m ≤ d.degree) (hj : j < m) :
    MvPolynomial.homogeneousComponent j f = 0 := by
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
  split_ifs with hd
  · by_contra hne
    have hmem : d ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
    have := hm d hmem
    omega
  · rfl

private lemma homogeneousComponent_eq_zero_of_gt_max
    {f : MvPolynomial (Fin 2) k} {M j : ℕ}
    (hM : ∀ d ∈ f.support, d.degree ≤ M) (hj : M < j) :
    MvPolynomial.homogeneousComponent j f = 0 := by
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
  split_ifs with hd
  · by_contra hne
    have hmem : d ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
    have := hM d hmem
    omega
  · rfl

private lemma sum_homogeneousComponent_Icc
    (f : MvPolynomial (Fin 2) k) {m M : ℕ}
    (hm : ∀ d ∈ f.support, m ≤ d.degree)
    (hM : ∀ d ∈ f.support, d.degree ≤ M) :
    (Finset.Icc m M).sum (fun i => MvPolynomial.homogeneousComponent i f) = f := by
  ext d
  rw [MvPolynomial.coeff_sum]
  by_cases hd : d ∈ f.support
  · have hmem : d.degree ∈ Finset.Icc m M := Finset.mem_Icc.mpr ⟨hm d hd, hM d hd⟩
    rw [Finset.sum_eq_single d.degree]
    · rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl]
    · intro j _ hne
      rw [MvPolynomial.coeff_homogeneousComponent, if_neg hne.symm]
    · intro hnot; exact (hnot hmem).elim
  · have h0 : MvPolynomial.coeff d f = 0 := by
      by_contra hne
      exact hd (MvPolynomial.mem_support_iff.mpr hne)
    rw [h0]
    apply Finset.sum_eq_zero
    intro j _
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs <;> simp [h0]

private lemma homogeneousComponent_mul_of_bounds
    {q s : MvPolynomial (Fin 2) k} {mq Mq ms Ms n : ℕ}
    (hmq : ∀ d ∈ q.support, mq ≤ d.degree) (hMq : ∀ d ∈ q.support, d.degree ≤ Mq)
    (hms : ∀ d ∈ s.support, ms ≤ d.degree) (hMs : ∀ d ∈ s.support, d.degree ≤ Ms) :
    MvPolynomial.homogeneousComponent n (q * s) =
      (Finset.Icc mq Mq).sum (fun i =>
        (Finset.Icc ms Ms).sum (fun j =>
          if i + j = n then
            MvPolynomial.homogeneousComponent i q * MvPolynomial.homogeneousComponent j s
          else 0)) := by
  conv_lhs =>
    rw [← sum_homogeneousComponent_Icc q hmq hMq, ← sum_homogeneousComponent_Icc s hms hMs]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have hhom : (MvPolynomial.homogeneousComponent i q * MvPolynomial.homogeneousComponent j s).IsHomogeneous (i + j) :=
    (MvPolynomial.homogeneousComponent_isHomogeneous i q).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous j s)
  split_ifs with hij
  · subst hij
    exact MvPolynomial.homogeneousComponent_eq_self hhom
  · ext d
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
    split_ifs with hd
    · exact hhom.coeff_eq_zero (hd.symm ▸ Ne.symm hij)
    · rfl

private lemma isHomogeneous_of_mul
    {p q s : MvPolynomial (Fin 2) k} {r : ℕ}
    (hp : p.IsHomogeneous r) (hp0 : p ≠ 0) (heq : p = q * s) :
    q.IsHomogeneous q.totalDegree ∧ s.IsHomogeneous s.totalDegree ∧
      q.totalDegree + s.totalDegree = r := by
  have hq0 : q ≠ 0 := by intro h; subst h; simp at heq; exact hp0 heq
  have hs0 : s ≠ 0 := by intro h; subst h; simp at heq; exact hp0 heq
  have hDq : (q.support.image Finsupp.degree).Nonempty :=
    (MvPolynomial.support_nonempty.mpr hq0).image _
  have hDs : (s.support.image Finsupp.degree).Nonempty :=
    (MvPolynomial.support_nonempty.mpr hs0).image _
  set mq := (q.support.image Finsupp.degree).min' hDq
  set Mq := (q.support.image Finsupp.degree).max' hDq
  set ms := (s.support.image Finsupp.degree).min' hDs
  set Ms := (s.support.image Finsupp.degree).max' hDs
  have hmq : ∀ d ∈ q.support, mq ≤ d.degree := fun d hd =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hd)
  have hMq : ∀ d ∈ q.support, d.degree ≤ Mq := fun d hd =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hd)
  have hms : ∀ d ∈ s.support, ms ≤ d.degree := fun d hd =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hd)
  have hMs : ∀ d ∈ s.support, d.degree ≤ Ms := fun d hd =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hd)
  have hle_q : mq ≤ Mq := Finset.min'_le _ _ (Finset.max'_mem _ hDq)
  have hle_s : ms ≤ Ms := Finset.min'_le _ _ (Finset.max'_mem _ hDs)
  have hmin_ne : MvPolynomial.homogeneousComponent (mq + ms) p ≠ 0 := by
    rw [heq, homogeneousComponent_mul_of_bounds hmq hMq hms hMs]
    rw [Finset.sum_eq_single mq]
    · rw [Finset.sum_eq_single ms]
      · rw [if_pos rfl]
        exact mul_ne_zero
          (homogeneousComponent_ne_zero_of_mem_deg (Finset.min'_mem _ hDq))
          (homogeneousComponent_ne_zero_of_mem_deg (Finset.min'_mem _ hDs))
      · intro j hj hne
        rw [Finset.mem_Icc] at hj
        rw [if_neg]; omega
      · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨le_rfl, hle_s⟩)).elim
    · intro i hi hne
      rw [Finset.mem_Icc] at hi
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [if_neg]; omega
    · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨le_rfl, hle_q⟩)).elim
  have hmax_ne : MvPolynomial.homogeneousComponent (Mq + Ms) p ≠ 0 := by
    rw [heq, homogeneousComponent_mul_of_bounds hmq hMq hms hMs]
    rw [Finset.sum_eq_single Mq]
    · rw [Finset.sum_eq_single Ms]
      · rw [if_pos rfl]
        exact mul_ne_zero
          (homogeneousComponent_ne_zero_of_mem_deg (Finset.max'_mem _ hDq))
          (homogeneousComponent_ne_zero_of_mem_deg (Finset.max'_mem _ hDs))
      · intro j hj hne
        rw [Finset.mem_Icc] at hj
        rw [if_neg]; omega
      · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨hle_s, le_rfl⟩)).elim
    · intro i hi hne
      rw [Finset.mem_Icc] at hi
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [if_neg]; omega
    · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨hle_q, le_rfl⟩)).elim
  have hmin_eq : mq + ms = r := by
    by_contra hne
    apply hmin_ne
    ext d
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
    split_ifs with hd
    · exact hp.coeff_eq_zero (hd.symm ▸ hne)
    · rfl
  have hmax_eq : Mq + Ms = r := by
    by_contra hne
    apply hmax_ne
    ext d
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
    split_ifs with hd
    · exact hp.coeff_eq_zero (hd.symm ▸ hne)
    · rfl
  have hq_eq : mq = Mq := by omega
  have hs_eq : ms = Ms := by omega
  have hq_hom : q.IsHomogeneous Mq := by
    intro d hd
    have hmem : d ∈ q.support := MvPolynomial.mem_support_iff.mpr hd
    have h1 := hmq d hmem
    have h2 := hMq d hmem
    change (Finsupp.weight (fun _ : Fin 2 => (1 : ℕ))) d = Mq
    rw [← Finsupp.degree_eq_weight_one]
    omega
  have hs_hom : s.IsHomogeneous Ms := by
    intro d hd
    have hmem : d ∈ s.support := MvPolynomial.mem_support_iff.mpr hd
    have h1 := hms d hmem
    have h2 := hMs d hmem
    change (Finsupp.weight (fun _ : Fin 2 => (1 : ℕ))) d = Ms
    rw [← Finsupp.degree_eq_weight_one]
    omega
  have htdq : q.totalDegree = Mq := hq_hom.totalDegree hq0
  have htds : s.totalDegree = Ms := hs_hom.totalDegree hs0
  rw [htdq, htds]
  exact ⟨hq_hom, hs_hom, hmax_eq⟩

end HomogeneousDivisors

section DivisorBijection

variable (k : Type*) [Field k]

private lemma smul_mul_isHomogeneous {e r : ℕ} (he : e ≤ r)
    (c : k) (g : BinaryForms k e) (y : BinaryForms k (r - e)) :
    (c • ((g : MvPolynomial (Fin 2) k) * (y : MvPolynomial (Fin 2) k))).IsHomogeneous r := by
  have hmul : ((g : MvPolynomial (Fin 2) k) * (y : MvPolynomial (Fin 2) k)).IsHomogeneous r := by
    have h := g.2.mul y.2
    rwa [Nat.add_sub_cancel' he] at h
  rw [MvPolynomial.smul_eq_C_mul]
  exact hmul.C_mul c

private lemma fermat_of_mul {n d r e : ℕ} (he : e ≤ r)
    (c : k) (g : BinaryForms k e) (y : CoefficientTuples k n (r - e))
    (hy : FermatEquation k (n := n) (r := r - e) d y) :
    FermatEquation k (n := n) (r := r) d
      (fun i => ⟨c • ((g : MvPolynomial (Fin 2) k) * (y i : MvPolynomial (Fin 2) k)),
        smul_mul_isHomogeneous k he c g (y i)⟩) := by
  unfold FermatEquation at hy ⊢
  simp only [MvPolynomial.smul_eq_C_mul, ← mul_assoc, mul_pow]
  rw [← Finset.mul_sum, hy, mul_zero]

private lemma exists_gcd_decomp {n d r : ℕ} (x : AffinePoints k n d r) (hx : x.1 ≠ 0) :
    ∃ (e : Fin (r + 1)) (g : BinaryForms k e.1) (y : CoefficientTuples k n (r - e.1)),
      g ≠ 0 ∧ y ≠ 0 ∧
      FermatEquation k (n := n) (r := r - e.1) d y ∧
      (∀ h : MvPolynomial (Fin 2) k,
        (∀ i : Fin (n + 1), h ∣ (y i : MvPolynomial (Fin 2) k)) → IsUnit h) ∧
      (∀ i : Fin (n + 1),
        (x.1 i : MvPolynomial (Fin 2) k) = (g : MvPolynomial (Fin 2) k) * (y i : MvPolynomial (Fin 2) k)) := by
  classical
  let : StrongNormalizationMonoid (MvPolynomial (Fin 2) k) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let : NormalizedGCDMonoid (MvPolynomial (Fin 2) k) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid (MvPolynomial (Fin 2) k)
  let g0 : MvPolynomial (Fin 2) k :=
    Finset.univ.gcd (fun i : Fin (n + 1) => (x.1 i : MvPolynomial (Fin 2) k))
  have hx_ex : ∃ i0 : Fin (n + 1), (x.1 i0 : MvPolynomial (Fin 2) k) ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hx (funext fun i => Subtype.ext (hall i))
  rcases hx_ex with ⟨i0, hi0⟩
  have hg0_dvd : ∀ i : Fin (n + 1), g0 ∣ (x.1 i : MvPolynomial (Fin 2) k) := fun i =>
    Finset.gcd_dvd (Finset.mem_univ i)
  have hg0_ne : g0 ≠ 0 := by
    intro h0
    rcases hg0_dvd i0 with ⟨s, hs⟩
    rw [h0, zero_mul] at hs
    exact hi0 hs
  rcases hg0_dvd i0 with ⟨s0, hs0⟩
  have hhom0 := isHomogeneous_of_mul (x.1 i0).2 hi0 hs0
  set e : ℕ := g0.totalDegree
  have he_le : e ≤ r := by omega
  have hg0_hom : g0.IsHomogeneous e := hhom0.1
  let g : BinaryForms k e := ⟨g0, hg0_hom⟩
  have hg_ne : g ≠ 0 := fun h => hg0_ne (congrArg Subtype.val h)
  have hy_ex : ∀ i : Fin (n + 1), ∃ yi : BinaryForms k (r - e),
      (x.1 i : MvPolynomial (Fin 2) k) = g0 * (yi : MvPolynomial (Fin 2) k) := by
    intro i
    rcases hg0_dvd i with ⟨si, hsi⟩
    by_cases hxi : (x.1 i : MvPolynomial (Fin 2) k) = 0
    · refine ⟨0, ?_⟩
      simp [hxi]
    · have hhomi := isHomogeneous_of_mul (x.1 i).2 hxi hsi
      have hdeg_si : si.totalDegree = r - e := by omega
      refine ⟨⟨si, hdeg_si ▸ hhomi.2.1⟩, hsi⟩
  let y : CoefficientTuples k n (r - e) := fun i => Classical.choose (hy_ex i)
  have hy_spec : ∀ i : Fin (n + 1),
      (x.1 i : MvPolynomial (Fin 2) k) = g0 * (y i : MvPolynomial (Fin 2) k) :=
    fun i => Classical.choose_spec (hy_ex i)
  have hy_ne : y ≠ 0 := by
    intro h0
    have := hy_spec i0
    rw [h0] at this
    simp at this
    exact hi0 (congrArg Subtype.val this)
  have hy_fermat : FermatEquation k (n := n) (r := r - e) d y := by
    unfold FermatEquation
    have hsum : g0 ^ d * Finset.univ.sum (fun i : Fin (n + 1) => (y i : MvPolynomial (Fin 2) k) ^ d) = 0 := by
      rw [Finset.mul_sum]
      calc Finset.univ.sum (fun i => g0 ^ d * (y i : MvPolynomial (Fin 2) k) ^ d)
          = Finset.univ.sum (fun i => (g0 * (y i : MvPolynomial (Fin 2) k)) ^ d) := by
            simp_rw [mul_pow]
        _ = Finset.univ.sum (fun i => (x.1 i : MvPolynomial (Fin 2) k) ^ d) := by
            simp_rw [← hy_spec]
        _ = 0 := x.2
    exact (mul_eq_zero.mp hsum).resolve_left (pow_ne_zero d hg0_ne)
  have hy_prim : ∀ h : MvPolynomial (Fin 2) k,
      (∀ i : Fin (n + 1), h ∣ (y i : MvPolynomial (Fin 2) k)) → IsUnit h := by
    intro h hh
    have hdvd_all : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
        g0 * h ∣ (x.1 i : MvPolynomial (Fin 2) k) := by
      intro i _
      rw [hy_spec i]
      exact mul_dvd_mul_left g0 (hh i)
    have hdvd_g0 : g0 * h ∣ g0 := Finset.dvd_gcd hdvd_all
    rcases hdvd_g0 with ⟨u, hu⟩
    have h1 : g0 * (h * u) = g0 * 1 := by
      rw [← mul_assoc, ← hu, mul_one]
    have hhu : h * u = 1 := mul_left_cancel₀ hg0_ne h1
    exact isUnit_iff_exists_inv.mpr ⟨u, hhu⟩
  exact ⟨⟨e, Nat.lt_succ_of_le he_le⟩, g, y, hg_ne, hy_ne, hy_fermat, hy_prim, hy_spec⟩

private lemma mapPoints_prop_of_mk {n d m : ℕ}
    (y : CoefficientTuples k n m) (hy0 : y ≠ 0)
    (hyf : FermatEquation k (n := n) (r := m) d y)
    (hyp : ∀ h : MvPolynomial (Fin 2) k,
      (∀ i : Fin (n + 1), h ∣ (y i : MvPolynomial (Fin 2) k)) → IsUnit h) :
    FermatEquation k (n := n) (r := m) d (Projectivization.mk k y hy0).rep ∧
      ∀ h : MvPolynomial (Fin 2) k,
        (∀ i : Fin (n + 1), h ∣ ((Projectivization.mk k y hy0).rep i : MvPolynomial (Fin 2) k)) →
        IsUnit h := by
  rcases Projectivization.exists_smul_eq_mk_rep k y hy0 with ⟨a, ha⟩
  constructor
  · unfold FermatEquation at hyf ⊢
    have hrep : ∀ i : Fin (n + 1),
        ((Projectivization.mk k y hy0).rep i : MvPolynomial (Fin 2) k) =
        MvPolynomial.C (a : k) * (y i : MvPolynomial (Fin 2) k) := by
      intro i
      have hi := congrArg (fun f : CoefficientTuples k n m => (f i : MvPolynomial (Fin 2) k)) ha
      simpa [Units.smul_def, MvPolynomial.smul_eq_C_mul] using hi.symm
    simp_rw [hrep, mul_pow, ← Finset.mul_sum, hyf, mul_zero]
  · intro h hh
    apply hyp h
    intro i
    have hi := congrArg (fun f : CoefficientTuples k n m => (f i : MvPolynomial (Fin 2) k)) ha
    have hrep : ((Projectivization.mk k y hy0).rep i : MvPolynomial (Fin 2) k) =
        MvPolynomial.C (a : k) * (y i : MvPolynomial (Fin 2) k) := by
      simpa [Units.smul_def, MvPolynomial.smul_eq_C_mul] using hi.symm
    have hhi := hh i
    rw [hrep] at hhi
    rcases hhi with ⟨u, hu⟩
    refine ⟨MvPolynomial.C ((a⁻¹ : kˣ) : k) * u, ?_⟩
    have hmul := congrArg (fun p => MvPolynomial.C ((a⁻¹ : kˣ) : k) * p) hu
    simp only [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at hmul
    calc (y i : MvPolynomial (Fin 2) k)
        = MvPolynomial.C ((a⁻¹ : kˣ) : k) * h * u := hmul
      _ = h * (MvPolynomial.C ((a⁻¹ : kˣ) : k) * u) := by ring

private lemma right_inv_aux {n d r : ℕ}
    {e e' : Fin (r + 1)} {c : kˣ}
    {Lg : Projectivization k (BinaryForms k e.1)}
    {Ly : MapPoints k n d (r - e.1)}
    {g' : BinaryForms k e'.1} {y' : CoefficientTuples k n (r - e'.1)}
    (hg'0 : g' ≠ 0) (hy'0 : y' ≠ 0)
    (hy'f : FermatEquation k (n := n) (r := r - e'.1) d y')
    (hy'p : ∀ h : MvPolynomial (Fin 2) k,
      (∀ i : Fin (n + 1), h ∣ (y' i : MvPolynomial (Fin 2) k)) → IsUnit h)
    (hmul_eq : ∀ i : Fin (n + 1),
      (g' : MvPolynomial (Fin 2) k) * (y' i : MvPolynomial (Fin 2) k) =
      MvPolynomial.C (c : k) * ((Lg.rep : MvPolynomial (Fin 2) k) * (Ly.1.rep i : MvPolynomial (Fin 2) k))) :
    (⟨e', (Classical.choose (Projectivization.exists_smul_eq_mk_rep k g' hg'0) *
      Classical.choose (Projectivization.exists_smul_eq_mk_rep k y' hy'0))⁻¹,
      Projectivization.mk k g' hg'0,
      ⟨Projectivization.mk k y' hy'0, mapPoints_prop_of_mk k y' hy'0 hy'f hy'p⟩⟩ :
      Σ e : Fin (r + 1),
        kˣ × Projectivization k (BinaryForms k e.1) × MapPoints k n d (r - e.1)) =
    ⟨e, c, Lg, Ly⟩ := by
  classical
  let : StrongNormalizationMonoid (MvPolynomial (Fin 2) k) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let : NormalizedGCDMonoid (MvPolynomial (Fin 2) k) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid (MvPolynomial (Fin 2) k)
  have hLg_ne : (Lg.rep : MvPolynomial (Fin 2) k) ≠ 0 := fun h0 =>
    Projectivization.rep_nonzero Lg (Subtype.ext h0)
  have hg'_ne : (g' : MvPolynomial (Fin 2) k) ≠ 0 := fun h0 =>
    hg'0 (Subtype.ext h0)
  have hdiv1 : (Lg.rep : MvPolynomial (Fin 2) k) ∣ (g' : MvPolynomial (Fin 2) k) := by
    let g_gcd := gcd (g' : MvPolynomial (Fin 2) k) (Lg.rep : MvPolynomial (Fin 2) k)
    have hd1 : g_gcd ∣ (g' : MvPolynomial (Fin 2) k) := gcd_dvd_left _ _
    have hd2 : g_gcd ∣ (Lg.rep : MvPolynomial (Fin 2) k) := gcd_dvd_right _ _
    rcases hd1 with ⟨a1, ha1⟩
    rcases hd2 with ⟨a2, ha2⟩
    have ha1_coprime : ∀ h : MvPolynomial (Fin 2) k, h ∣ a1 → h ∣ a2 → IsUnit h := by
      intro h h1 h2
      have hg_ne : g_gcd ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at ha2
        exact hLg_ne ha2
      have hd_g' : g_gcd * h ∣ (g' : MvPolynomial (Fin 2) k) := by
        rw [ha1]; exact mul_dvd_mul_left g_gcd h1
      have hd_Lg : g_gcd * h ∣ (Lg.rep : MvPolynomial (Fin 2) k) := by
        rw [ha2]; exact mul_dvd_mul_left g_gcd h2
      have hd_gcd : g_gcd * h ∣ g_gcd := dvd_gcd hd_g' hd_Lg
      rcases hd_gcd with ⟨u, hu⟩
      have h1' : g_gcd * (h * u) = g_gcd * 1 := by rw [← mul_assoc, ← hu, mul_one]
      exact isUnit_iff_exists_inv.mpr ⟨u, mul_left_cancel₀ hg_ne h1'⟩
    have ha2_dvd_y' : ∀ i : Fin (n + 1), a2 ∣ (y' i : MvPolynomial (Fin 2) k) := by
      intro i
      have hprod : a1 * (y' i : MvPolynomial (Fin 2) k) =
          a2 * (MvPolynomial.C (c : k) * (Ly.1.rep i : MvPolynomial (Fin 2) k)) := by
        have hi := hmul_eq i
        rw [ha1, ha2] at hi
        have hg_ne : g_gcd ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at ha2
          exact hLg_ne ha2
        apply mul_left_cancel₀ hg_ne
        calc g_gcd * (a1 * (y' i : MvPolynomial (Fin 2) k))
            = (g_gcd * a1) * (y' i : MvPolynomial (Fin 2) k) := by ring
          _ = MvPolynomial.C (c : k) * ((g_gcd * a2) * (Ly.1.rep i : MvPolynomial (Fin 2) k)) := hi
          _ = g_gcd * (a2 * (MvPolynomial.C (c : k) * (Ly.1.rep i : MvPolynomial (Fin 2) k))) := by ring
      have ha2_ne : a2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at ha2
        exact hLg_ne ha2
      exact UniqueFactorizationMonoid.dvd_of_dvd_mul_right_of_no_prime_factors ha2_ne
        (fun h2 h1 hp => hp.not_isUnit (ha1_coprime _ h1 h2))
        ⟨MvPolynomial.C (c : k) * (Ly.1.rep i : MvPolynomial (Fin 2) k), hprod⟩
    have ha2_unit : IsUnit a2 := hy'p a2 ha2_dvd_y'
    rcases ha2_unit with ⟨u2, hu2⟩
    refine ⟨(u2⁻¹ : (MvPolynomial (Fin 2) k)ˣ) * a1, ?_⟩
    calc (g' : MvPolynomial (Fin 2) k)
        = g_gcd * a1 := ha1
      _ = (g_gcd * (u2 : MvPolynomial (Fin 2) k)) * ((u2⁻¹ : (MvPolynomial (Fin 2) k)ˣ) * a1) := by
          rw [mul_assoc, ← mul_assoc (u2 : MvPolynomial (Fin 2) k), Units.mul_inv, one_mul]
      _ = (Lg.rep : MvPolynomial (Fin 2) k) * ((u2⁻¹ : (MvPolynomial (Fin 2) k)ˣ) * a1) := by
          rw [hu2, ← ha2]
  rcases hdiv1 with ⟨w, hw⟩
  have hw_dvd_Ly : ∀ i : Fin (n + 1), w ∣ (Ly.1.rep i : MvPolynomial (Fin 2) k) := by
    intro i
    have hi := hmul_eq i
    rw [hw] at hi
    have h1 : w * (y' i : MvPolynomial (Fin 2) k) =
        MvPolynomial.C (c : k) * (Ly.1.rep i : MvPolynomial (Fin 2) k) := by
      apply mul_left_cancel₀ hLg_ne
      calc (Lg.rep : MvPolynomial (Fin 2) k) * (w * (y' i : MvPolynomial (Fin 2) k))
          = ((Lg.rep : MvPolynomial (Fin 2) k) * w) * (y' i : MvPolynomial (Fin 2) k) := by ring
        _ = MvPolynomial.C (c : k) * ((Lg.rep : MvPolynomial (Fin 2) k) * (Ly.1.rep i : MvPolynomial (Fin 2) k)) := hi
        _ = (Lg.rep : MvPolynomial (Fin 2) k) * (MvPolynomial.C (c : k) * (Ly.1.rep i : MvPolynomial (Fin 2) k)) := by ring
    refine ⟨MvPolynomial.C ((c⁻¹ : kˣ) : k) * (y' i : MvPolynomial (Fin 2) k), ?_⟩
    have hmul_inv := congrArg (fun q => MvPolynomial.C ((c⁻¹ : kˣ) : k) * q) h1
    simp only [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at hmul_inv
    calc (Ly.1.rep i : MvPolynomial (Fin 2) k)
        = MvPolynomial.C ((c⁻¹ : kˣ) : k) * w * (y' i : MvPolynomial (Fin 2) k) := hmul_inv.symm
      _ = w * (MvPolynomial.C ((c⁻¹ : kˣ) : k) * (y' i : MvPolynomial (Fin 2) k)) := by ring
  have hw_unit : IsUnit w := Ly.2.2 w hw_dvd_Ly
  rcases (MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hw_unit) with ⟨u0, hu0, rfl⟩
  rcases hu0 with ⟨u, rfl⟩
  have he_eq : e' = e := by
    apply Fin.ext
    have h1 : (g' : MvPolynomial (Fin 2) k).totalDegree = e'.1 := g'.2.totalDegree hg'_ne
    have h2 : (Lg.rep : MvPolynomial (Fin 2) k).totalDegree = e.1 := Lg.rep.2.totalDegree hLg_ne
    have hhom : (g' : MvPolynomial (Fin 2) k).IsHomogeneous e.1 := by
      rw [hw, mul_comm]
      exact Lg.rep.2.C_mul (u : k)
    have h3 : (g' : MvPolynomial (Fin 2) k).totalDegree = e.1 := hhom.totalDegree hg'_ne
    omega
  subst he_eq
  congr 1
  have hg'_smul : g' = u • Lg.rep := by
    apply Subtype.ext
    rw [Units.smul_def, SetLike.val_smul, MvPolynomial.smul_eq_C_mul, hw, mul_comm]
  have hLg_eq : Projectivization.mk k g' hg'0 = Lg := by
    calc Projectivization.mk k g' hg'0
        = Projectivization.mk k Lg.rep (Projectivization.rep_nonzero Lg) := by
          rw [Projectivization.mk_eq_mk_iff]
          exact ⟨u, hg'_smul.symm⟩
      _ = Lg := Projectivization.mk_rep Lg
  have hy'_smul : y' = (c * u⁻¹) • Ly.1.rep := by
    funext i
    apply Subtype.ext
    have hi := hmul_eq i
    rw [hw] at hi
    have h1 : MvPolynomial.C (u : k) * (y' i : MvPolynomial (Fin 2) k) =
        MvPolynomial.C (c : k) * (Ly.1.rep i : MvPolynomial (Fin 2) k) := by
      apply mul_left_cancel₀ hLg_ne
      calc (Lg.rep : MvPolynomial (Fin 2) k) * (MvPolynomial.C (u : k) * (y' i : MvPolynomial (Fin 2) k))
          = ((Lg.rep : MvPolynomial (Fin 2) k) * MvPolynomial.C (u : k)) * (y' i : MvPolynomial (Fin 2) k) := by ring
        _ = MvPolynomial.C (c : k) * ((Lg.rep : MvPolynomial (Fin 2) k) * (Ly.1.rep i : MvPolynomial (Fin 2) k)) := hi
        _ = (Lg.rep : MvPolynomial (Fin 2) k) * (MvPolynomial.C (c : k) * (Ly.1.rep i : MvPolynomial (Fin 2) k)) := by ring
    have hmul_inv := congrArg (fun q => MvPolynomial.C ((u⁻¹ : kˣ) : k) * q) h1
    simp only [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at hmul_inv
    change (y' i : MvPolynomial (Fin 2) k) =
      (((c * u⁻¹ : kˣ) : k) • (Ly.1.rep i : MvPolynomial (Fin 2) k))
    rw [MvPolynomial.smul_eq_C_mul, hmul_inv]
    simp only [Units.val_mul, mul_comm]
  have hLy_eq : (⟨Projectivization.mk k y' hy'0, mapPoints_prop_of_mk k y' hy'0 hy'f hy'p⟩ :
      MapPoints k n d (r - e'.1)) = Ly := by
    apply Subtype.ext
    calc Projectivization.mk k y' hy'0
        = Projectivization.mk k Ly.1.rep (Projectivization.rep_nonzero Ly.1) := by
          rw [Projectivization.mk_eq_mk_iff]
          exact ⟨c * u⁻¹, hy'_smul.symm⟩
      _ = Ly.1 := Projectivization.mk_rep Ly.1
  set ag := Classical.choose (Projectivization.exists_smul_eq_mk_rep k g' hg'0)
  have hag : ag • g' = (Projectivization.mk k g' hg'0).rep :=
    Classical.choose_spec (Projectivization.exists_smul_eq_mk_rep k g' hg'0)
  set ay := Classical.choose (Projectivization.exists_smul_eq_mk_rep k y' hy'0)
  have hay : ay • y' = (Projectivization.mk k y' hy'0).rep :=
    Classical.choose_spec (Projectivization.exists_smul_eq_mk_rep k y' hy'0)
  have hag_u : ag * u = 1 := by
    rw [hLg_eq, hg'_smul, ← mul_smul] at hag
    have hval := congrArg Subtype.val hag
    simp only [Units.smul_def, SetLike.val_smul, MvPolynomial.smul_eq_C_mul] at hval
    have hC : MvPolynomial.C (((ag * u : kˣ) : k)) = (1 : MvPolynomial (Fin 2) k) :=
      mul_right_cancel₀ hLg_ne (by simpa using hval)
    rw [← map_one MvPolynomial.C] at hC
    exact Units.ext (MvPolynomial.C_injective (Fin 2) k hC)
  have hay_cu : ay * (c * u⁻¹) = 1 := by
    have hLy1_eq : Projectivization.mk k y' hy'0 = Ly.1 := congrArg Subtype.val hLy_eq
    rw [hLy1_eq, hy'_smul, ← mul_smul] at hay
    have hne : Ly.1.rep ≠ 0 := Projectivization.rep_nonzero Ly.1
    have hex : ∃ i : Fin (n + 1), (Ly.1.rep i : MvPolynomial (Fin 2) k) ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hne (funext fun i => Subtype.ext (hall i))
    rcases hex with ⟨i, hi⟩
    have hval := congrArg (fun f : CoefficientTuples k n (r - e'.1) => (f i : MvPolynomial (Fin 2) k)) hay
    simp only [Units.smul_def, Pi.smul_apply, SetLike.val_smul, MvPolynomial.smul_eq_C_mul] at hval
    have hC : MvPolynomial.C (((ay * (c * u⁻¹) : kˣ) : k)) = (1 : MvPolynomial (Fin 2) k) :=
      mul_right_cancel₀ hi (by simpa using hval)
    rw [← map_one MvPolynomial.C] at hC
    exact Units.ext (MvPolynomial.C_injective (Fin 2) k hC)
  have hc_eq : (ag * ay)⁻¹ = c := by
    have h1 : ag = u⁻¹ := eq_inv_of_mul_eq_one_left hag_u
    have h2 : ay = u * c⁻¹ := by
      have := eq_inv_of_mul_eq_one_left hay_cu
      simpa [mul_inv_rev] using this
    rw [h1, h2]
    group
  exact Prod.ext hc_eq (Prod.ext hLg_eq hLy_eq)

private lemma smul_mul_ne_zero {n r e : ℕ} (he : e ≤ r)
    (c : kˣ) (Lg : Projectivization k (BinaryForms k e))
    (Ly : Projectivization k (CoefficientTuples k n (r - e))) :
    (fun i : Fin (n + 1) =>
      (⟨(c : k) • ((Lg.rep : MvPolynomial (Fin 2) k) * (Ly.rep i : MvPolynomial (Fin 2) k)),
        smul_mul_isHomogeneous k he (c : k) Lg.rep (Ly.rep i)⟩ : BinaryForms k r)) ≠ 0 := by
  intro h0
  have hy_ne : Ly.rep ≠ 0 := Projectivization.rep_nonzero Ly
  have hg_ne : (Lg.rep : MvPolynomial (Fin 2) k) ≠ 0 := fun hg =>
    Projectivization.rep_nonzero Lg (Subtype.ext hg)
  apply hy_ne
  funext i
  have hi := congrArg (fun f : CoefficientTuples k n r => (f i : MvPolynomial (Fin 2) k)) h0
  simp only [Pi.zero_apply, ZeroMemClass.coe_zero, MvPolynomial.smul_eq_C_mul] at hi
  have hC : (MvPolynomial.C (c : k) : MvPolynomial (Fin 2) k) ≠ 0 := by
    simpa using c.ne_zero
  have hprod : (Lg.rep : MvPolynomial (Fin 2) k) * (Ly.rep i : MvPolynomial (Fin 2) k) = 0 :=
    (mul_eq_zero.mp hi).resolve_left hC
  exact Subtype.ext ((mul_eq_zero.mp hprod).resolve_left hg_ne)

private noncomputable def nonzeroAffineToFun (n d r : ℕ)
    (x : {x : AffinePoints k n d r // x.1 ≠ 0}) :
    Σ e : Fin (r + 1),
      kˣ × Projectivization k (BinaryForms k e.1) × MapPoints k n d (r - e.1) :=
  let h := exists_gcd_decomp k x.1 x.2
  let e := Classical.choose h
  let g := Classical.choose (Classical.choose_spec h)
  let y := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  let hg0 := hspec.1
  let hy0 := hspec.2.1
  let hyf := hspec.2.2.1
  let hyp := hspec.2.2.2.1
  let Lg : Projectivization k (BinaryForms k e.1) := Projectivization.mk k g hg0
  let Ly : MapPoints k n d (r - e.1) :=
    ⟨Projectivization.mk k y hy0, mapPoints_prop_of_mk k y hy0 hyf hyp⟩
  let ag := Classical.choose (Projectivization.exists_smul_eq_mk_rep k g hg0)
  let ay := Classical.choose (Projectivization.exists_smul_eq_mk_rep k y hy0)
  ⟨e, (ag * ay)⁻¹, Lg, Ly⟩

private noncomputable def nonzeroAffineInvFun (n d r : ℕ)
    (p : Σ e : Fin (r + 1),
      kˣ × Projectivization k (BinaryForms k e.1) × MapPoints k n d (r - e.1)) :
    {x : AffinePoints k n d r // x.1 ≠ 0} :=
  let e := p.1
  let c := p.2.1
  let Lg := p.2.2.1
  let Ly := p.2.2.2
  let he : e.1 ≤ r := Nat.le_of_lt_succ e.2
  let xfun : CoefficientTuples k n r := fun i =>
    ⟨(c : k) • ((Lg.rep : MvPolynomial (Fin 2) k) * (Ly.1.rep i : MvPolynomial (Fin 2) k)),
      smul_mul_isHomogeneous k he (c : k) Lg.rep (Ly.1.rep i)⟩
  ⟨⟨xfun, fermat_of_mul k he (c : k) Lg.rep Ly.1.rep Ly.2.1⟩,
    smul_mul_ne_zero k he c Lg Ly.1⟩

private lemma nonzeroAffineLeftInv (n d r : ℕ)
    (x : {x : AffinePoints k n d r // x.1 ≠ 0}) :
    nonzeroAffineInvFun k n d r (nonzeroAffineToFun k n d r x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  apply Subtype.ext
  simp only [nonzeroAffineInvFun, nonzeroAffineToFun]
  set h := exists_gcd_decomp k x.1 x.2
  set e := Classical.choose h
  set g := Classical.choose (Classical.choose_spec h)
  set y := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  have hg0 := hspec.1
  have hy0 := hspec.2.1
  have hmul := hspec.2.2.2.2
  set ag := Classical.choose (Projectivization.exists_smul_eq_mk_rep k g hg0)
  have hag : ag • g = (Projectivization.mk k g hg0).rep :=
    Classical.choose_spec (Projectivization.exists_smul_eq_mk_rep k g hg0)
  set ay := Classical.choose (Projectivization.exists_smul_eq_mk_rep k y hy0)
  have hay : ay • y = (Projectivization.mk k y hy0).rep :=
    Classical.choose_spec (Projectivization.exists_smul_eq_mk_rep k y hy0)
  have hag_val : ((Projectivization.mk k g hg0).rep : MvPolynomial (Fin 2) k) =
      MvPolynomial.C (ag : k) * (g : MvPolynomial (Fin 2) k) := by
    have := congrArg Subtype.val hag
    simpa [Units.smul_def, MvPolynomial.smul_eq_C_mul] using this.symm
  have hay_val : ((Projectivization.mk k y hy0).rep i : MvPolynomial (Fin 2) k) =
      MvPolynomial.C (ay : k) * (y i : MvPolynomial (Fin 2) k) := by
    have := congrArg (fun f : CoefficientTuples k n (r - e.1) => (f i : MvPolynomial (Fin 2) k)) hay
    simpa [Units.smul_def, MvPolynomial.smul_eq_C_mul] using this.symm
  change (((ag * ay)⁻¹ : kˣ) : k) •
    (((Projectivization.mk k g hg0).rep : MvPolynomial (Fin 2) k) *
      ((Projectivization.mk k y hy0).rep i : MvPolynomial (Fin 2) k)) =
    (x.1.1 i : MvPolynomial (Fin 2) k)
  rw [hag_val, hay_val, hmul i, MvPolynomial.smul_eq_C_mul]
  have hinv : (MvPolynomial.C (((ag * ay)⁻¹ : kˣ) : k) * MvPolynomial.C (ag : k) *
      MvPolynomial.C (ay : k) : MvPolynomial (Fin 2) k) = 1 := by
    rw [← map_mul, ← map_mul]
    have : (((ag * ay)⁻¹ : kˣ) : k) * (ag : k) * (ay : k) = 1 := by
      rw [mul_assoc, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [this, map_one]
  change MvPolynomial.C (((ag * ay)⁻¹ : kˣ) : k) *
      (MvPolynomial.C (ag : k) * (g : MvPolynomial (Fin 2) k) *
        (MvPolynomial.C (ay : k) * (y i : MvPolynomial (Fin 2) k))) =
      (g : MvPolynomial (Fin 2) k) * (y i : MvPolynomial (Fin 2) k)
  linear_combination ((g : MvPolynomial (Fin 2) k) * (y i : MvPolynomial (Fin 2) k)) * hinv

private lemma nonzeroAffineRightInv (n d r : ℕ)
    (p : Σ e : Fin (r + 1),
      kˣ × Projectivization k (BinaryForms k e.1) × MapPoints k n d (r - e.1)) :
    nonzeroAffineToFun k n d r (nonzeroAffineInvFun k n d r p) = p := by
  rcases p with ⟨e, c, Lg, Ly⟩
  set x := nonzeroAffineInvFun k n d r ⟨e, c, Lg, Ly⟩
  dsimp only [nonzeroAffineToFun]
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (exists_gcd_decomp k x.1 x.2)))
  exact right_inv_aux k hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 (fun i => by
    have hi := hspec.2.2.2.2 i
    have hx : (x.1.1 i : MvPolynomial (Fin 2) k) =
        MvPolynomial.C (c : k) * ((Lg.rep : MvPolynomial (Fin 2) k) * (Ly.1.rep i : MvPolynomial (Fin 2) k)) := by
      simp [x, nonzeroAffineInvFun, MvPolynomial.smul_eq_C_mul]
    exact hi.symm.trans hx)

private noncomputable def nonzeroAffineEquiv (n d r : ℕ) :
    {x : AffinePoints k n d r // x.1 ≠ 0} ≃
      Σ e : Fin (r + 1),
        kˣ × Projectivization k (BinaryForms k e.1) × MapPoints k n d (r - e.1) where
  toFun := nonzeroAffineToFun k n d r
  invFun := nonzeroAffineInvFun k n d r
  left_inv := nonzeroAffineLeftInv k n d r
  right_inv := nonzeroAffineRightInv k n d r

private lemma natCard_affinePoints [Finite k] (n d r : ℕ) (hd : 0 < d) :
    Nat.card (AffinePoints k n d r) =
      1 + (Nat.card k - 1) * (Finset.range (r + 1)).sum (fun e =>
        Nat.card (Projectivization k (BinaryForms k e)) * Nat.card (MapPoints k n d (r - e))) := by
  have : Fintype k := Fintype.ofFinite k
  have : ∀ m, Finite (BinaryForms k m) := fun m => finite_binaryForms k m
  have : ∀ m, Finite (CoefficientTuples k n m) := fun m => Pi.finite
  have : Finite (AffinePoints k n d r) := Subtype.finite
  have : Fintype (AffinePoints k n d r) := Fintype.ofFinite _
  have hzero_ferm : FermatEquation k (n := n) (r := r) d 0 := by
    unfold FermatEquation
    simp [zero_pow (Nat.ne_of_gt hd)]
  let z0 : AffinePoints k n d r := ⟨0, hzero_ferm⟩
  have hsplit : Nat.card (AffinePoints k n d r) =
      1 + Nat.card {x : AffinePoints k n d r // x.1 ≠ 0} := by
    classical
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have h1 : Fintype.card {x : AffinePoints k n d r // x.1 ≠ 0} =
        Fintype.card {x : AffinePoints k n d r // x ≠ z0} := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
      constructor
      · intro h hx; exact h (congrArg Subtype.val hx)
      · intro h hx; exact h (Subtype.ext hx)
    rw [h1]
    have hcompl := Fintype.card_subtype_compl (fun x : AffinePoints k n d r => x = z0)
    have hpos : 1 ≤ Fintype.card (AffinePoints k n d r) := Fintype.card_pos_iff.mpr ⟨z0⟩
    simp only [Fintype.card_unique] at hcompl
    change Fintype.card {x : AffinePoints k n d r // x ≠ z0} =
      Fintype.card (AffinePoints k n d r) - 1 at hcompl
    omega
  rw [hsplit]
  congr 1
  rw [Nat.card_congr (nonzeroAffineEquiv k n d r)]
  have : ∀ e : Fin (r + 1), Finite (Projectivization k (BinaryForms k e.1)) := by
    intro e
    exact Finite.of_surjective (Projectivization.mk' k)
      (fun L => Projectivization.ind (fun v hv => ⟨⟨v, hv⟩, rfl⟩) L)
  have : ∀ e : Fin (r + 1), Finite (MapPoints k n d (r - e.1)) := by
    intro e
    have : Finite (Projectivization k (CoefficientTuples k n (r - e.1))) :=
      Finite.of_surjective (Projectivization.mk' k)
        (fun L => Projectivization.ind (fun v hv => ⟨⟨v, hv⟩, rfl⟩) L)
    exact Subtype.finite
  rw [Nat.card_sigma]
  simp only [Nat.card_prod]
  rw [← Finset.mul_sum]
  have hunits : Nat.card kˣ = Nat.card k - 1 := by
    classical
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_units k
  rw [hunits]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun e =>
    Nat.card (Projectivization k (BinaryForms k e)) * Nat.card (MapPoints k n d (r - e)))]

private lemma normalizedAffineCount_eq [Finite k] (n d r : ℕ) (hd : 0 < d) :
    let q : ℝ := Nat.card k
    let t : ℝ := q ^ ((d : ℤ) - (n : ℤ) - 1)
    let W : ℕ → ℝ := fun e => (Nat.card (Projectivization k (BinaryForms k e)) : ℝ) * t ^ e
    normalizedAffineCount k n d r =
      q ^ (-(affineExpectedDimension n d r)) +
        (1 - q⁻¹) * (Finset.range (r + 1)).sum
          (fun e => W e * normalizedMapCount k n d (r - e)) := by
  intro q t W
  have hq_pos : (0 : ℝ) < q := by
    dsimp only [q]
    exact_mod_cast (Nat.card_pos (α := k))
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hq1 : 1 ≤ Nat.card k := Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  unfold normalizedAffineCount
  rw [natCard_affinePoints k n d r hd]
  push_cast [hq1]
  rw [add_div, one_div, ← zpow_neg]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e he => ?_)
  have he_le : e ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp he)
  unfold normalizedMapCount
  rw [mapExpectedDimension_eq k n d (r - e)]
  have hexp :
      affineExpectedDimension n d r =
        (affineExpectedDimension n d (r - e) - 1) + 1 +
          (e : ℤ) * ((n : ℤ) + 1 - (d : ℤ)) := by
    unfold affineExpectedDimension
    have hsub : ((r - e : ℕ) : ℤ) = (r : ℤ) - (e : ℤ) := Int.ofNat_sub he_le
    rw [hsub]
    ring
  have hq_pow :
      q ^ (affineExpectedDimension n d r) =
        q ^ (affineExpectedDimension n d (r - e) - 1) * q *
          q ^ ((e : ℤ) * ((n : ℤ) + 1 - (d : ℤ))) := by
    rw [hexp, zpow_add₀ hq_ne, zpow_add₀ hq_ne, zpow_one]
  have ht_pow : t ^ e = (q ^ ((e : ℤ) * ((n : ℤ) + 1 - (d : ℤ))))⁻¹ := by
    simp only [t]
    rw [← zpow_natCast, ← zpow_mul, ← zpow_neg]
    congr 1
    ring
  have h1q : (q - 1) / q = 1 - q⁻¹ := by
    field_simp
  simp only [W]
  rw [hq_pow, ht_pow]
  have hne1 : q ^ (affineExpectedDimension n d (r - e) - 1) ≠ 0 := zpow_ne_zero _ hq_ne
  have hne2 : q ^ ((e : ℤ) * ((n : ℤ) + 1 - (d : ℤ))) ≠ 0 := zpow_ne_zero _ hq_ne
  field_simp [hq_ne, hne1, hne2]
  dsimp only [q]
  ring

end DivisorBijection

section Counterexample

variable (k : Type*) [Field k] [Finite k]

private noncomputable def affinePointsD1Equiv (r : ℕ) :
    AffinePoints k 3 1 r ≃ (Fin 3 → BinaryForms k r) where
  toFun x i := x.1 i.castSucc
  invFun y :=
    ⟨![y 0, y 1, y 2, -(y 0 + y 1 + y 2)], by
      unfold FermatEquation
      simp [Fin.sum_univ_four]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · apply Subtype.ext
      have hx := x.2
      unfold FermatEquation at hx
      simp only [pow_one] at hx
      rw [Fin.sum_univ_four] at hx
      change (-(x.1 0 + x.1 1 + x.1 2) : BinaryForms k r).1 = (x.1 3 : MvPolynomial (Fin 2) k)
      simp only [Submodule.coe_neg, Submodule.coe_add]
      linear_combination -hx
  right_inv y := by
    ext i
    fin_cases i <;> rfl

private lemma normalizedAffineCount_3_1 (r : ℕ) :
    normalizedAffineCount k 3 1 r = 1 := by
  unfold normalizedAffineCount
  have hcard : Nat.card (AffinePoints k 3 1 r) = (Nat.card k) ^ (3 * (r + 1)) := by
    rw [Nat.card_congr (affinePointsD1Equiv k r), Nat.card_fun, Nat.card_fin,
      natCard_binaryForms k r, ← pow_mul, mul_comm]
  have hexp : affineExpectedDimension 3 1 r = (3 * (r + 1) : ℕ) := by
    unfold affineExpectedDimension
    push_cast
    ring
  rw [hcard, hexp, zpow_natCast]
  push_cast
  have hq_pos : (0 : ℝ) < (Nat.card k : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := k))
  exact div_self (pow_ne_zero _ hq_pos.ne')

private lemma not_bigO_counterexample :
    let q : ℝ := Nat.card k
    ¬ (∀ n d : ℕ, 0 < d → d + 1 < n →
      let z : ℝ := q ^ ((d : ℤ) - (n : ℤ))
      Asymptotics.IsBigO Filter.atTop
        (fun r : ℕ => normalizedAffineCount k n d r -
          (1 - q⁻¹) * normalizedMapCount k n d r * (1 / ((1 - z) * (1 - q * z))))
        (fun r : ℕ => q ^ ((r : ℤ) * ((d : ℤ) - (n : ℤ) - 1)))) := by
  intro q hAll
  have hO := hAll 3 1 (by omega) (by omega)
  dsimp only at hO
  set t : ℝ := q ^ ((1 : ℤ) - (3 : ℤ) - 1)
  set z : ℝ := q ^ ((1 : ℤ) - (3 : ℤ))
  have hq_gt1 : (1 : ℝ) < q := by
    have : Fintype k := Fintype.ofFinite k
    have h2 : 2 ≤ Nat.card k := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    have : (2 : ℝ) ≤ q := by
      dsimp only [q]
      exact_mod_cast h2
    linarith
  have hq_pos : (0 : ℝ) < q := by linarith
  have hq_ne : q ≠ 0 := hq_pos.ne'
  set W : ℕ → ℝ := fun e => (Nat.card (Projectivization k (BinaryForms k e)) : ℝ) * t ^ e
  set B : ℕ → ℝ := fun r => normalizedMapCount k 3 1 r
  set C : ℕ → ℝ := fun r => 1 - q ^ (-(affineExpectedDimension 3 1 r))
  -- From normalizedAffineCount_eq, PowerSeries.mk C = C (1 - q⁻¹) * (PowerSeries.mk W * PowerSeries.mk B)
  have hseries : PowerSeries.mk C =
      PowerSeries.C (1 - q⁻¹) * (PowerSeries.mk W * PowerSeries.mk B) := by
    ext r
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
    have hA := normalizedAffineCount_eq k 3 1 r (by omega)
    dsimp only at hA
    rw [normalizedAffineCount_3_1 k r] at hA
    have hC : C r = (1 - q⁻¹) * (Finset.range (r + 1)).sum (fun e => W e * B (r - e)) := by
      change 1 = q ^ (-(affineExpectedDimension 3 1 r)) +
        (1 - q⁻¹) * (Finset.range (r + 1)).sum (fun e => W e * B (r - e)) at hA
      simp only [C]
      linarith
    rw [hC]
    congr 1
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (PowerSeries.mk W) * PowerSeries.coeff j (PowerSeries.mk B)) r]
    simp only [PowerSeries.coeff_mk]
  have hP := euler_product_eq_one k t
  dsimp only at hP
  have hB_series :
      PowerSeries.C (1 - q⁻¹) * PowerSeries.mk B =
        (1 - PowerSeries.monomial 1 t) * (1 - PowerSeries.monomial 1 (q * t)) * PowerSeries.mk C := by
    calc PowerSeries.C (1 - q⁻¹) * PowerSeries.mk B
        = PowerSeries.C (1 - q⁻¹) * (1 * PowerSeries.mk B) := by rw [one_mul]
      _ = PowerSeries.C (1 - q⁻¹) *
            (((1 - PowerSeries.monomial 1 t) * (1 - PowerSeries.monomial 1 (q * t)) *
              PowerSeries.mk W) * PowerSeries.mk B) := by rw [hP]
      _ = (1 - PowerSeries.monomial 1 t) * (1 - PowerSeries.monomial 1 (q * t)) *
            (PowerSeries.C (1 - q⁻¹) * (PowerSeries.mk W * PowerSeries.mk B)) := by ring
      _ = (1 - PowerSeries.monomial 1 t) * (1 - PowerSeries.monomial 1 (q * t)) *
            PowerSeries.mk C := by rw [← hseries]
  have hP_exp :
      (1 - PowerSeries.monomial 1 t) * (1 - PowerSeries.monomial 1 (q * t)) =
        (1 : PowerSeries ℝ) - PowerSeries.C (t + q * t) * PowerSeries.X +
          PowerSeries.C (q * t ^ 2) * PowerSeries.X ^ 2 := by
    have hm : ∀ a : ℝ, PowerSeries.monomial 1 a = PowerSeries.C a * PowerSeries.X := by
      intro a
      ext m
      rw [PowerSeries.coeff_monomial, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      split_ifs <;> simp
    rw [hm t, hm (q * t)]
    ring_nf
    simp [map_add, map_mul, pow_two]
    ring
  have hB_const : ∀ r : ℕ, 2 ≤ r → (1 - q⁻¹) * B r = (1 - t) * (1 - q * t) := by
    intro r hr
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have hcoeff := congrArg (PowerSeries.coeff (m + 2)) hB_series
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hP_exp] at hcoeff
    have hmul :
        ((1 : PowerSeries ℝ) - PowerSeries.C (t + q * t) * PowerSeries.X +
            PowerSeries.C (q * t ^ 2) * PowerSeries.X ^ 2) * PowerSeries.mk C =
        PowerSeries.mk C - PowerSeries.C (t + q * t) * (PowerSeries.X * PowerSeries.mk C) +
          PowerSeries.C (q * t ^ 2) * (PowerSeries.X ^ 2 * PowerSeries.mk C) := by
      ring
    rw [hmul] at hcoeff
    rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk] at hcoeff
    have hX2 : PowerSeries.coeff (m + 2) (PowerSeries.X ^ 2 * PowerSeries.mk C) = C m := by
      rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk]
    rw [hX2] at hcoeff
    rw [hcoeff]
    have hC_val : ∀ j : ℕ, C j = 1 - q ^ (-3 : ℤ) * t ^ j := by
      intro j
      simp only [C, t]
      congr 1
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hq_ne]
      congr 1
      unfold affineExpectedDimension
      ring
    rw [hC_val (m + 2), hC_val (m + 1), hC_val m]
    ring
  -- Now evaluate the function in hO for r ≥ 2
  have hz_eq : z = q * t := by
    simp only [z, t]
    rw [← zpow_one_add₀ hq_ne]
    congr 1
  have hqz_eq : q * z = q⁻¹ := by
    simp only [z]
    rw [← zpow_one_add₀ hq_ne, ← zpow_neg_one]
    congr 1
  have h1z_ne : 1 - z ≠ 0 := by
    have hz_lt : z < 1 := by
      simp only [z]
      exact zpow_lt_one_of_neg₀ hq_gt1 (by omega)
    linarith
  have h1qz_ne : 1 - q * z ≠ 0 := by
    rw [hqz_eq]
    have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_gt1
    linarith
  set c_val : ℝ := 1 - (1 - t) / (1 - q⁻¹)
  have hc_ne : c_val ≠ 0 := by
    simp only [c_val]
    have ht_lt : t < q⁻¹ := by
      simp only [t]
      rw [← zpow_neg_one]
      exact zpow_lt_zpow_right₀ hq_gt1 (by omega)
    have h1q_pos : 0 < 1 - q⁻¹ := by
      have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_gt1
      linarith
    intro heq
    have hdiv : (1 - t) / (1 - q⁻¹) = 1 := by linarith
    have : 1 - t = 1 - q⁻¹ := (div_eq_one_iff_eq h1q_pos.ne').mp hdiv
    linarith
  have hfun_const : ∀ r : ℕ, 2 ≤ r →
      normalizedAffineCount k 3 1 r -
        (1 - q⁻¹) * normalizedMapCount k 3 1 r * (1 / ((1 - z) * (1 - q * z))) = c_val := by
    intro r hr
    rw [normalizedAffineCount_3_1 k r]
    change 1 - (1 - q⁻¹) * B r * (1 / ((1 - z) * (1 - q * z))) = c_val
    rw [hB_const r hr, ← hz_eq, hqz_eq]
    simp only [c_val]
    have h1q_ne : 1 - q⁻¹ ≠ 0 := by
      have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_gt1
      linarith
    field_simp [h1z_ne, h1q_ne]
  have htend_rhs :
      Filter.Tendsto (fun r : ℕ => q ^ ((r : ℤ) * ((1 : ℤ) - (3 : ℤ) - 1)))
        Filter.atTop (nhds 0) := by
    have hbase : 0 ≤ q ^ (-3 : ℤ) ∧ q ^ (-3 : ℤ) < 1 :=
      ⟨(zpow_pos hq_pos _).le, zpow_lt_one_of_neg₀ hq_gt1 (by omega)⟩
    have hpow : Filter.Tendsto (fun r : ℕ => (q ^ (-3 : ℤ)) ^ r) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hbase.1 hbase.2
    refine hpow.congr (fun r => ?_)
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  have htend_lhs :
      Filter.Tendsto
        (fun r : ℕ => normalizedAffineCount k 3 1 r -
          (1 - q⁻¹) * normalizedMapCount k 3 1 r * (1 / ((1 - z) * (1 - q * z))))
        Filter.atTop (nhds 0) :=
    hO.trans_tendsto htend_rhs
  have htend_c :
      Filter.Tendsto
        (fun r : ℕ => normalizedAffineCount k 3 1 r -
          (1 - q⁻¹) * normalizedMapCount k 3 1 r * (1 / ((1 - z) * (1 - q * z))))
        Filter.atTop (nhds c_val) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with r hr
    exact (hfun_const r hr).symm
  exact hc_ne (tendsto_nhds_unique htend_c htend_lhs)

end Counterexample

end OMA.P_mo_160695

theorem OMA.solution : type_of% @OMA.S_mo_160695.main := by
  intro k _ _
  refine ⟨?_, OMA.P_mo_160695.not_bigO_counterexample k⟩
  intro n d hd
  refine ⟨?_, ?_, ?_⟩
  · intro r
    exact OMA.P_mo_160695.mapExpectedDimension_eq k n d r
  · intro r
    exact OMA.P_mo_160695.normalizedAffineCount_eq k n d r hd
  · exact OMA.P_mo_160695.euler_product_eq_one k _
