import OMAStatements.S_mo_225213

open OMA.S_mo_225213
open Polynomial
open scoped Classical

noncomputable section

namespace OMA.P_mo_225213

/-! ### Part 1: Model coefficients, discriminants, and nonconstant j-invariant -/

private def a4Q : ℚ[X] := 42 * X ^ 3 + 7 * X ^ 2
private def a6Q : ℚ[X] := 9 * X ^ 6 - 343 * X ^ 2

private lemma rationalModel_a₁ : rationalModel.a₁ = 0 := by
  simp [rationalModel, integralModel, WeierstrassCurve.map]

private lemma rationalModel_a₂ : rationalModel.a₂ = 0 := by
  simp [rationalModel, integralModel, WeierstrassCurve.map]

private lemma rationalModel_a₃ : rationalModel.a₃ = 0 := by
  simp [rationalModel, integralModel, WeierstrassCurve.map]

private lemma rationalModel_a₄ :
    rationalModel.a₄ = algebraMap ℚ[X] (RatFunc ℚ) a4Q := by
  simp [rationalModel, integralModel, WeierstrassCurve.map, coefficients, a4Q]

private lemma rationalModel_a₆ :
    rationalModel.a₆ = algebraMap ℚ[X] (RatFunc ℚ) a6Q := by
  simp [rationalModel, integralModel, WeierstrassCurve.map, coefficients, a6Q]

private lemma reducedModel_a₁ : reducedModel.a₁ = 0 := by
  simp [reducedModel, integralModel, WeierstrassCurve.map]

private lemma reducedModel_a₂ : reducedModel.a₂ = 0 := by
  simp [reducedModel, integralModel, WeierstrassCurve.map]

private lemma reducedModel_a₃ : reducedModel.a₃ = 0 := by
  simp [reducedModel, integralModel, WeierstrassCurve.map]

private lemma reducedModel_a₄ : reducedModel.a₄ = 0 := by
  have h1 : ((42 * X ^ 3 + 7 * X ^ 2 : ℤ[X]).map (Int.castRingHom (ZMod 7))) = 0 := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_ofNat, Polynomial.map_X]
    have h42 : (42 : (ZMod 7)[X]) = 0 := by
      rw [← map_ofNat C 42, show (42 : ZMod 7) = 0 by decide, map_zero]
    have h7 : (7 : (ZMod 7)[X]) = 0 := by
      rw [← map_ofNat C 7, show (7 : ZMod 7) = 0 by decide, map_zero]
    rw [h42, h7]
    ring
  simp [reducedModel, integralModel, WeierstrassCurve.map, coefficients, h1]

private lemma reducedModel_a₆ :
    reducedModel.a₆ = algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (2 * X ^ 6) := by
  have h1 : ((9 * X ^ 6 - 343 * X ^ 2 : ℤ[X]).map (Int.castRingHom (ZMod 7))) = 2 * X ^ 6 := by
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_ofNat, Polynomial.map_X]
    have h9 : (9 : (ZMod 7)[X]) = 2 := by
      rw [← map_ofNat C 9, ← map_ofNat C 2, show (9 : ZMod 7) = 2 by decide]
    have h343 : (343 : (ZMod 7)[X]) = 0 := by
      rw [← map_ofNat C 343, show (343 : ZMod 7) = 0 by decide, map_zero]
    rw [h9, h343]
    ring
  simp [reducedModel, integralModel, WeierstrassCurve.map, coefficients, h1]

private def deltaQ : ℚ[X] :=
  -16 * (4 * a4Q ^ 3 + 27 * a6Q ^ 2)

private lemma deltaQ_expanded :
    deltaQ = -34992 * X ^ 12 - 4741632 * X ^ 9 + 296352 * X ^ 8 - 395136 * X ^ 7 -
      21952 * X ^ 6 - 50824368 * X ^ 4 := by
  simp only [deltaQ, a4Q, a6Q]
  ring

private lemma deltaQ_coeff_12 : deltaQ.coeff 12 = -34992 := by
  rw [deltaQ_expanded]
  simp [Polynomial.coeff_X_pow]

private lemma deltaQ_ne_zero : deltaQ ≠ 0 := by
  intro h
  have h12 := congrArg (fun p => p.coeff 12) h
  rw [deltaQ_coeff_12, Polynomial.coeff_zero] at h12
  norm_num at h12

private lemma rationalModel_Δ_eq :
    rationalModel.Δ = algebraMap ℚ[X] (RatFunc ℚ) deltaQ := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    rationalModel_a₁, rationalModel_a₂, rationalModel_a₃, rationalModel_a₄, rationalModel_a₆,
    deltaQ, map_neg, map_mul, map_add, map_pow, map_ofNat]
  ring

private lemma rationalModel_Δ_ne_zero : rationalModel.Δ ≠ 0 := by
  rw [rationalModel_Δ_eq]
  exact RatFunc.algebraMap_ne_zero deltaQ_ne_zero

private lemma reducedModel_Δ_eq :
    reducedModel.Δ = algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (X ^ 12) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    reducedModel_a₁, reducedModel_a₂, reducedModel_a₃, reducedModel_a₄, reducedModel_a₆,
    map_mul, map_pow, map_ofNat]
  have h1728 : (-1728 : RatFunc (ZMod 7)) = 1 := by
    rw [show (-1728 : RatFunc (ZMod 7)) = algebraMap (ZMod 7) (RatFunc (ZMod 7)) (-1728) by
      rw [map_neg, map_ofNat], show (-1728 : ZMod 7) = 1 by decide, map_one]
  calc
    -(0 ^ 2 + 4 * 0) ^ 2 *
        (0 ^ 2 * (2 * (algebraMap (ZMod 7)[X] (RatFunc (ZMod 7))) X ^ 6) +
            4 * 0 * (2 * (algebraMap (ZMod 7)[X] (RatFunc (ZMod 7))) X ^ 6) -
          0 * 0 * 0 + 0 * 0 ^ 2 - 0 ^ 2) -
      8 * (2 * 0 + 0 * 0) ^ 3 -
      27 * (0 ^ 2 + 4 * (2 * (algebraMap (ZMod 7)[X] (RatFunc (ZMod 7))) X ^ 6)) ^ 2 +
      9 * (0 ^ 2 + 4 * 0) * (2 * 0 + 0 * 0) *
        (0 ^ 2 + 4 * (2 * (algebraMap (ZMod 7)[X] (RatFunc (ZMod 7))) X ^ 6))
      = (-1728 : RatFunc (ZMod 7)) * (algebraMap (ZMod 7)[X] (RatFunc (ZMod 7))) X ^ 12 := by ring
    _ = (algebraMap (ZMod 7)[X] (RatFunc (ZMod 7))) X ^ 12 := by rw [h1728, one_mul]

private lemma reducedModel_Δ_ne_zero : reducedModel.Δ ≠ 0 := by
  rw [reducedModel_Δ_eq]
  exact RatFunc.algebraMap_ne_zero (pow_ne_zero 12 Polynomial.X_ne_zero)

private lemma rationalModel_j_nonconst :
    ∃ h : rationalModel.IsElliptic, letI := h;
      ∀ q : ℚ, rationalModel.j ≠ algebraMap ℚ (RatFunc ℚ) q := by
  refine ⟨⟨isUnit_iff_ne_zero.mpr rationalModel_Δ_ne_zero⟩, ?_⟩
  letI : rationalModel.IsElliptic := ⟨isUnit_iff_ne_zero.mpr rationalModel_Δ_ne_zero⟩
  intro q hq
  have hc4 : rationalModel.c₄ = algebraMap ℚ[X] (RatFunc ℚ) (-48 * a4Q) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      rationalModel_a₁, rationalModel_a₂, rationalModel_a₃, rationalModel_a₄,
      map_neg, map_mul, map_ofNat]
    ring
  have hj : rationalModel.Δ * rationalModel.j = rationalModel.c₄ ^ 3 := by
    rw [WeierstrassCurve.j, ← mul_assoc, ← WeierstrassCurve.coe_Δ', Units.mul_inv, one_mul]
  have hpoly_rat : algebraMap ℚ[X] (RatFunc ℚ) (deltaQ * C q) =
      algebraMap ℚ[X] (RatFunc ℚ) ((-48 * a4Q) ^ 3) := by
    have hCq : algebraMap ℚ[X] (RatFunc ℚ) (C q) = algebraMap ℚ (RatFunc ℚ) q :=
      (IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ) q).symm
    rw [map_mul, ← rationalModel_Δ_eq, hCq, ← hq, hj, hc4, map_pow]
  have hpoly : deltaQ * C q = (-48 * a4Q) ^ 3 :=
    IsFractionRing.injective ℚ[X] (RatFunc ℚ) hpoly_rat
  have hdeg : ((-48 * a4Q) ^ 3).natDegree ≤ 9 := by
    simp only [a4Q]
    compute_degree!
  have hcoeff0 : ((-48 * a4Q) ^ 3).coeff 12 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff12 : (deltaQ * C q).coeff 12 = (-34992 : ℚ) * q := by
    rw [Polynomial.coeff_mul_C, deltaQ_coeff_12]
  have hq0 : q = 0 := by
    have := congrArg (fun p => p.coeff 12) hpoly
    rw [hcoeff12, hcoeff0] at this
    linarith
  subst hq0
  rw [map_zero, mul_zero] at hpoly
  have hev := congrArg (Polynomial.eval (1 : ℚ)) hpoly
  simp [a4Q] at hev
  norm_num at hev

/-! ### Part 2: `Module.rank ℤ reducedModel.Point = 0` via Wronskian + Frobenius descent -/

private lemma natDegree_wronskian_add_one_le {f g : (ZMod 7)[X]}
    (h : f * derivative g - derivative f * g ≠ 0) :
    (f * derivative g - derivative f * g).natDegree + 1 ≤ f.natDegree + g.natDegree := by
  have h1 : ∀ p q : (ZMod 7)[X], p * derivative q ≠ 0 →
      (p * derivative q).natDegree + 1 ≤ p.natDegree + q.natDegree := by
    intro p q hpq
    have hp : p ≠ 0 := left_ne_zero_of_mul hpq
    have hdq : derivative q ≠ 0 := right_ne_zero_of_mul hpq
    have hqdeg : 1 ≤ q.natDegree := by
      by_contra hlt
      push Not at hlt
      have hq0 : q.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, Polynomial.derivative_C] at hdq
      exact hdq rfl
    have h1 := Polynomial.natDegree_mul hp hdq
    have h2 := Polynomial.natDegree_derivative_le q
    omega
  by_cases hfg : f * derivative g = 0
  · rw [hfg, zero_sub, Polynomial.natDegree_neg]
    have hgf : g * derivative f ≠ 0 := by
      intro h0
      apply h
      rw [hfg, zero_sub, neg_eq_zero, mul_comm]
      exact h0
    have := h1 g f hgf
    rw [mul_comm] at this
    omega
  · by_cases hgf : derivative f * g = 0
    · rw [hgf, sub_zero]
      exact h1 f g hfg
    · have hle := Polynomial.natDegree_sub_le (f * derivative g) (derivative f * g)
      have hA := h1 f g hfg
      have hB := h1 g f (by rwa [mul_comm])
      rw [mul_comm] at hB
      omega

private lemma sum_pow_seven {ι : Type*} (s : Finset ι) (f : ι → (ZMod 7)[X]) :
    (∑ i ∈ s, f i) ^ 7 = ∑ i ∈ s, (f i) ^ 7 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

private lemma exists_seventh_root_of_derivative_eq_zero (P : (ZMod 7)[X])
    (hP : derivative P = 0) : ∃ Q : (ZMod 7)[X], P = Q ^ 7 := by
  let Q : (ZMod 7)[X] :=
    ∑ i ∈ Finset.range (P.natDegree / 7 + 1), C (P.coeff (7 * i)) * X ^ i
  refine ⟨Q, ?_⟩
  have hQ7 : Q ^ 7 = ∑ i ∈ Finset.range (P.natDegree / 7 + 1),
      (C (P.coeff (7 * i)) * X ^ i) ^ 7 := sum_pow_seven _ _
  ext n
  rw [hQ7, Polynomial.finset_sum_coeff]
  have hterm : ∀ i : ℕ, ((C (P.coeff (7 * i)) * X ^ i) ^ 7).coeff n =
      if n = 7 * i then P.coeff (7 * i) else 0 := by
    intro i
    rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm i 7]
    have hfermat : (P.coeff (7 * i)) ^ 7 = P.coeff (7 * i) := ZMod.pow_card _
    rw [hfermat, Polynomial.coeff_C_mul_X_pow]
  simp_rw [hterm]
  by_cases hn : 7 ∣ n
  · obtain ⟨k, rfl⟩ := hn
    by_cases hk : k < P.natDegree / 7 + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk
        simp [hbk.symm]
      · intro hk'
        exact absurd (Finset.mem_range.mpr hk) hk'
    · rw [Finset.sum_eq_zero]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · intro b hb
        have hblt := Finset.mem_range.mp hb
        have hne : 7 * k ≠ 7 * b := by omega
        simp [hne]
  · rw [Finset.sum_eq_zero]
    · have hdn : (derivative P).coeff (n - 1) = 0 := by rw [hP, Polynomial.coeff_zero]
      have hn0 : n ≠ 0 := by intro h0; subst h0; exact hn (dvd_zero 7)
      rw [Polynomial.coeff_derivative] at hdn
      have hsub : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)
      rw [hsub] at hdn
      have hn7 : ((n : ZMod 7)) ≠ 0 := by
        intro h0
        exact hn ((ZMod.natCast_eq_zero_iff n 7).mp h0)
      have hcast : ((n - 1 : ℕ) : ZMod 7) + 1 = (n : ZMod 7) := by
        rw [← Nat.cast_add_one, hsub]
      rw [hcast] at hdn
      exact (mul_eq_zero.mp hdn).resolve_right hn7
    · intro b _
      have hne : n ≠ 7 * b := by intro h; exact hn ⟨b, h⟩
      simp [hne]

private lemma isCoprime_of_pow_right {R : Type*} [CommRing R] {a b : R} {n : ℕ} (hn : n ≠ 0)
    (h : IsCoprime a (b ^ n)) : IsCoprime a b := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ] at huv
  exact ⟨u, v * b ^ m, by linear_combination huv⟩

private lemma isCoprime_of_pow_left {R : Type*} [CommRing R] {a b : R} {n : ℕ} (hn : n ≠ 0)
    (h : IsCoprime (a ^ n) b) : IsCoprime a b :=
  (isCoprime_of_pow_right hn h.symm).symm

private lemma zmod7_ofNat_ne_zero (k : ℕ) [k.AtLeastTwo] (hk : (OfNat.ofNat k : ZMod 7) ≠ 0) :
    (OfNat.ofNat k : (ZMod 7)[X]) ≠ 0 := by
  rw [← map_ofNat C k]
  exact Polynomial.C_ne_zero.mpr hk

private lemma reduced_poly_const_aux :
    ∀ n : ℕ, ∀ A B C_p : (ZMod 7)[X],
      A.natDegree + B.natDegree + C_p.natDegree ≤ n →
      C_p ≠ 0 → IsCoprime A C_p → B ^ 2 = A ^ 3 + 2 * C_p ^ 6 →
      A.natDegree = 0 ∧ B.natDegree = 0 ∧ C_p.natDegree = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B C_p hdeg hC hcop heq
    have h2ne : (2 : (ZMod 7)[X]) ≠ 0 := zmod7_ofNat_ne_zero 2 (by decide)
    by_cases hA : A = 0
    · subst hA
      have hCu : IsUnit C_p := isCoprime_zero_left.mp hcop
      have hCd : C_p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hCu
      have hB2 : (B ^ 2).natDegree = 0 := by
        rw [heq, zero_pow (by decide : 3 ≠ 0), zero_add,
          Polynomial.natDegree_mul h2ne (pow_ne_zero 6 hC), Polynomial.natDegree_pow, hCd]
        have h2d : (2 : (ZMod 7)[X]).natDegree = 0 := Polynomial.natDegree_ofNat 2
        omega
      rw [Polynomial.natDegree_pow] at hB2
      exact ⟨by simp, by omega, hCd⟩
    · by_cases hB : B = 0
      · subst hB
        have h5eq : (5 : (ZMod 7)[X]) = -2 := by
          rw [← map_ofNat C 5, ← map_ofNat C 2, ← map_neg, show (5 : ZMod 7) = -2 by decide]
        have hA3 : A ^ 3 = 5 * C_p ^ 6 := by
          rw [h5eq]
          linear_combination -heq
        have hCdvd : C_p ∣ A ^ 3 := ⟨5 * C_p ^ 5, by rw [hA3]; ring⟩
        have hcop3 : IsCoprime (A ^ 3) C_p := hcop.pow_left
        have hCu : IsUnit C_p := hcop3.isUnit_of_dvd' hCdvd dvd_rfl
        have hCd : C_p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hCu
        have h5ne : (5 : (ZMod 7)[X]) ≠ 0 := zmod7_ofNat_ne_zero 5 (by decide)
        have hA3d : (A ^ 3).natDegree = 0 := by
          rw [hA3, Polynomial.natDegree_mul h5ne (pow_ne_zero 6 hC), Polynomial.natDegree_pow, hCd]
          have h5d : (5 : (ZMod 7)[X]).natDegree = 0 := Polynomial.natDegree_ofNat 5
          omega
        rw [Polynomial.natDegree_pow] at hA3d
        exact ⟨by omega, by simp, hCd⟩
      · have hcop_C6 : IsCoprime A (C_p ^ 6) := hcop.pow_right
        have hcop_AC6 : IsCoprime A (2 * C_p ^ 6) := by
          obtain ⟨u, v, huv⟩ := hcop_C6
          have h8 : (4 * 2 : (ZMod 7)[X]) = 1 := by
            rw [← map_ofNat C 4, ← map_ofNat C 2, ← map_mul,
              show (4 * 2 : ZMod 7) = 1 by decide, map_one]
          exact ⟨u, 4 * v, by linear_combination huv + v * C_p ^ 6 * h8⟩
        have hcop_AB : IsCoprime A B := by
          have hAB2 : IsCoprime A (B ^ 2) := by
            rw [heq]
            obtain ⟨u, v, huv⟩ := hcop_AC6
            exact ⟨u - v * A ^ 2, v, by linear_combination huv⟩
          exact isCoprime_of_pow_right (by decide : 2 ≠ 0) hAB2
        have hcop_BC : IsCoprime B C_p := by
          have hB2C : IsCoprime (B ^ 2) C_p := by
            rw [heq]
            have hcop3 : IsCoprime (A ^ 3) C_p := hcop.pow_left
            obtain ⟨u, v, huv⟩ := hcop3
            exact ⟨u, v - u * 2 * C_p ^ 5, by linear_combination huv⟩
          exact isCoprime_of_pow_left (by decide : 2 ≠ 0) hB2C
        set a := A ^ 3
        set b := 2 * C_p ^ 6
        set c := B ^ 2
        have habc : a + b = c := heq.symm
        set W := a * derivative b - derivative a * b
        have hdabc : derivative a + derivative b = derivative c := by
          rw [← Polynomial.derivative_add, habc]
        have hW_ac : W = a * derivative c - derivative a * c := by
          linear_combination a * hdabc - derivative a * habc
        have hW_bc : W = derivative b * c - b * derivative c := by
          linear_combination derivative b * habc - b * hdabc
        have hda : derivative a = 3 * A ^ 2 * derivative A := by
          simp only [a, Polynomial.derivative_pow, Nat.cast_ofNat, map_ofNat]
        have hdb : derivative b = 12 * C_p ^ 5 * derivative C_p := by
          simp only [b, Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add,
            Polynomial.derivative_pow, Nat.cast_ofNat, map_ofNat]
          ring
        have hdc : derivative c = 2 * B * derivative B := by
          simp only [c, Polynomial.derivative_pow, Nat.cast_ofNat, map_ofNat]
          ring
        have hdvdA : A ^ 2 ∣ W := by
          refine ⟨A * derivative b - 3 * derivative A * b, ?_⟩
          simp only [W, a, hda]
          ring
        have hdvdC : C_p ^ 5 ∣ W := by
          refine ⟨a * (12 * derivative C_p) - derivative a * (2 * C_p), ?_⟩
          simp only [W, b, hdb]
          ring
        have hdvdB : B ∣ W := by
          refine ⟨a * (2 * derivative B) - derivative a * B, ?_⟩
          rw [hW_ac, hdc]
          simp only [c]
          ring
        have hdvdABC : A ^ 2 * B * C_p ^ 5 ∣ W := by
          have h1 : IsCoprime (A ^ 2) B := hcop_AB.pow_left
          have h2 : IsCoprime (A ^ 2 * B) (C_p ^ 5) :=
            (hcop.pow_left.mul_left hcop_BC).pow_right
          exact h2.mul_dvd (h1.mul_dvd hdvdA hdvdB) hdvdC
        by_cases hW : W ≠ 0
        · exfalso
          have hleW : (A ^ 2 * B * C_p ^ 5).natDegree ≤ W.natDegree :=
            Polynomial.natDegree_le_of_dvd hdvdABC hW
          have hprod_deg : (A ^ 2 * B * C_p ^ 5).natDegree =
              2 * A.natDegree + B.natDegree + 5 * C_p.natDegree := by
            rw [Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero 2 hA) hB) (pow_ne_zero 5 hC),
              Polynomial.natDegree_mul (pow_ne_zero 2 hA) hB,
              Polynomial.natDegree_pow, Polynomial.natDegree_pow]
          have ha_deg : a.natDegree = 3 * A.natDegree := Polynomial.natDegree_pow A 3
          have hb_deg : b.natDegree = 6 * C_p.natDegree := by
            rw [Polynomial.natDegree_mul h2ne (pow_ne_zero 6 hC),
              Polynomial.natDegree_ofNat, zero_add, Polynomial.natDegree_pow]
          have hc_deg : c.natDegree = 2 * B.natDegree := Polynomial.natDegree_pow B 2
          have h1 : W.natDegree + 1 ≤ a.natDegree + b.natDegree :=
            natDegree_wronskian_add_one_le (f := a) (g := b) hW
          have h2 : W.natDegree + 1 ≤ a.natDegree + c.natDegree := by
            rw [hW_ac]
            exact natDegree_wronskian_add_one_le (f := a) (g := c) (hW_ac ▸ hW)
          have h3 : W.natDegree + 1 ≤ b.natDegree + c.natDegree := by
            have hW' : b * derivative c - derivative b * c ≠ 0 := by
              intro h0
              apply hW
              rw [hW_bc]
              linear_combination -h0
            have h3' := natDegree_wronskian_add_one_le hW'
            have hW_neg : (b * derivative c - derivative b * c).natDegree = W.natDegree := by
              rw [hW_bc, ← Polynomial.natDegree_neg]
              congr 1
              ring
            rw [hW_neg] at h3'
            exact h3'
          omega
        · push Not at hW
          have hcop_ab : IsCoprime a b := hcop_AC6.pow_left
          have ha_dvd : a ∣ derivative a := by
            have : a ∣ derivative a * b := ⟨derivative b, by linear_combination -hW⟩
            exact hcop_ab.dvd_of_dvd_mul_right this
          have hb_dvd : b ∣ derivative b := by
            have : b ∣ a * derivative b := ⟨derivative a, by linear_combination hW⟩
            exact hcop_ab.symm.dvd_of_dvd_mul_left this
          have hda0 : derivative a = 0 := by
            by_contra hne
            have hle := Polynomial.natDegree_le_of_dvd ha_dvd hne
            have hlt : (derivative a).natDegree < a.natDegree := by
              have h1 := Polynomial.natDegree_derivative_le a
              have ha0 : a.natDegree ≠ 0 := by
                intro h0
                rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C] at hne
                exact hne rfl
              omega
            omega
          have hdb0 : derivative b = 0 := by
            by_contra hne
            have hle := Polynomial.natDegree_le_of_dvd hb_dvd hne
            have hlt : (derivative b).natDegree < b.natDegree := by
              have h1 := Polynomial.natDegree_derivative_le b
              have hb0 : b.natDegree ≠ 0 := by
                intro h0
                rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C] at hne
                exact hne rfl
              omega
            omega
          have hdc0 : derivative c = 0 := by rw [← hdabc, hda0, hdb0, add_zero]
          have hdA0 : derivative A = 0 := by
            rw [hda] at hda0
            have h3ne : (3 : (ZMod 7)[X]) ≠ 0 := zmod7_ofNat_ne_zero 3 (by decide)
            exact (mul_eq_zero.mp hda0).resolve_left (mul_ne_zero h3ne (pow_ne_zero 2 hA))
          have hdB0 : derivative B = 0 := by
            rw [hdc] at hdc0
            exact (mul_eq_zero.mp hdc0).resolve_left (mul_ne_zero h2ne hB)
          have hdC0 : derivative C_p = 0 := by
            rw [hdb] at hdb0
            have h12ne : (12 : (ZMod 7)[X]) ≠ 0 := zmod7_ofNat_ne_zero 12 (by decide)
            exact (mul_eq_zero.mp hdb0).resolve_left (mul_ne_zero h12ne (pow_ne_zero 5 hC))
          obtain ⟨A₁, rfl⟩ := exists_seventh_root_of_derivative_eq_zero A hdA0
          obtain ⟨B₁, rfl⟩ := exists_seventh_root_of_derivative_eq_zero B hdB0
          obtain ⟨C₁, rfl⟩ := exists_seventh_root_of_derivative_eq_zero C_p hdC0
          have hC₁ : C₁ ≠ 0 := fun h0 => hC (by rw [h0, zero_pow (by decide : 7 ≠ 0)])
          have hcop₁ : IsCoprime A₁ C₁ :=
            isCoprime_of_pow_right (by decide : 7 ≠ 0) (isCoprime_of_pow_left (by decide : 7 ≠ 0) hcop)
          have heq₁ : B₁ ^ 2 = A₁ ^ 3 + 2 * C₁ ^ 6 := by
            have hpow7 : (B₁ ^ 2 - (A₁ ^ 3 + 2 * C₁ ^ 6)) ^ 7 = 0 := by
              rw [sub_pow_char, add_pow_char, mul_pow]
              have h27 : (2 : (ZMod 7)[X]) ^ 7 = 2 := by
                rw [← map_ofNat C 2, ← map_pow, show (2 : ZMod 7) ^ 7 = 2 by decide]
              rw [h27]
              have h1 : (B₁ ^ 2) ^ 7 = (B₁ ^ 7) ^ 2 := by ring
              have h2 : (A₁ ^ 3) ^ 7 = (A₁ ^ 7) ^ 3 := by ring
              have h3 : (C₁ ^ 6) ^ 7 = (C₁ ^ 7) ^ 6 := by ring
              rw [h1, h2, h3]
              linear_combination heq
            exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow7)
          by_cases hsum0 : A₁.natDegree + B₁.natDegree + C₁.natDegree = 0
          · rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_pow]
            omega
          · have hlt : A₁.natDegree + B₁.natDegree + C₁.natDegree < n := by
              rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hdeg
              omega
            obtain ⟨h1, h2, h3⟩ := ih _ hlt A₁ B₁ C₁ le_rfl hC₁ hcop₁ heq₁
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_pow,
              h1, h2, h3]
            exact ⟨rfl, rfl, rfl⟩

private lemma reduced_ratfunc_const {u v : RatFunc (ZMod 7)} (h : v ^ 2 = u ^ 3 + 2) :
    ∃ u₀ v₀ : ZMod 7,
      u = algebraMap (ZMod 7) (RatFunc (ZMod 7)) u₀ ∧
      v = algebraMap (ZMod 7) (RatFunc (ZMod 7)) v₀ := by
  set P := u.num
  set Q := u.denom
  set R := v.num
  set S := v.denom
  have hQ : Q ≠ 0 := u.denom_ne_zero
  have hS : S ≠ 0 := v.denom_ne_zero
  have hQ_alg : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) Q ≠ 0 := RatFunc.algebraMap_ne_zero hQ
  have hS_alg : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) S ≠ 0 := RatFunc.algebraMap_ne_zero hS
  have hpoly_rat : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (R ^ 2 * Q ^ 3) =
      algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (S ^ 2 * (P ^ 3 + 2 * Q ^ 3)) := by
    have hu : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) P /
        algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) Q = u := u.num_div_denom
    have hv : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) R /
        algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) S = v := v.num_div_denom
    rw [← hu, ← hv] at h
    simp only [map_mul, map_pow, map_add, map_ofNat]
    field_simp at h
    linear_combination h
  have hpoly : R ^ 2 * Q ^ 3 = S ^ 2 * (P ^ 3 + 2 * Q ^ 3) :=
    IsFractionRing.injective (ZMod 7)[X] (RatFunc (ZMod 7)) hpoly_rat
  have hcopPQ : IsCoprime P Q := u.isCoprime_num_denom
  have hcopRS : IsCoprime R S := v.isCoprime_num_denom
  have hcop_P3_Q3 : IsCoprime (P ^ 3 + 2 * Q ^ 3) (Q ^ 3) := by
    have h1 : IsCoprime (P ^ 3) (Q ^ 3) := hcopPQ.pow_left.pow_right
    obtain ⟨a, b, hab⟩ := h1
    exact ⟨a, b - 2 * a, by linear_combination hab⟩
  have hcop_R2_S2 : IsCoprime (R ^ 2) (S ^ 2) := hcopRS.pow_left.pow_right
  have hQ3_dvd_S2 : Q ^ 3 ∣ S ^ 2 := by
    have : Q ^ 3 ∣ S ^ 2 * (P ^ 3 + 2 * Q ^ 3) := ⟨R ^ 2, by rw [← hpoly, mul_comm]⟩
    exact hcop_P3_Q3.symm.dvd_of_dvd_mul_right this
  have hS2_dvd_Q3 : S ^ 2 ∣ Q ^ 3 := by
    have : S ^ 2 ∣ R ^ 2 * Q ^ 3 := ⟨P ^ 3 + 2 * Q ^ 3, by rw [hpoly]⟩
    exact hcop_R2_S2.symm.dvd_of_dvd_mul_left this
  have hQ3_eq_S2 : Q ^ 3 = S ^ 2 :=
    Polynomial.eq_of_monic_of_associated (u.monic_denom.pow 3) (v.monic_denom.pow 2)
      (associated_of_dvd_dvd hQ3_dvd_S2 hS2_dvd_Q3)
  have hQ_dvd_S : Q ∣ S := by
    have hQ2_dvd_S2 : Q ^ 2 ∣ S ^ 2 := ⟨Q, by rw [← hQ3_eq_S2]; ring⟩
    set d := EuclideanDomain.gcd Q S
    obtain ⟨Q₁, hQ₁⟩ := EuclideanDomain.gcd_dvd_left Q S
    obtain ⟨S₁, hS₁⟩ := EuclideanDomain.gcd_dvd_right Q S
    change Q = d * Q₁ at hQ₁
    change S = d * S₁ at hS₁
    have hd0 : d ≠ 0 := fun h0 => hQ (by rw [hQ₁, h0, zero_mul])
    have hcop₁ : IsCoprime Q₁ S₁ := by
      set gA := EuclideanDomain.gcdA Q S
      set gB := EuclideanDomain.gcdB Q S
      refine ⟨gA, gB, ?_⟩
      apply mul_left_cancel₀ hd0
      have hbez : d = Q * gA + S * gB := EuclideanDomain.gcd_eq_gcd_ab Q S
      rw [hQ₁, hS₁] at hbez
      linear_combination -hbez
    have hQ₁2_dvd : Q₁ ^ 2 ∣ S₁ ^ 2 := by
      obtain ⟨k, hk⟩ := hQ2_dvd_S2
      refine ⟨k, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero 2 hd0)
      calc d ^ 2 * S₁ ^ 2 = (d * S₁) ^ 2 := by ring
        _ = S ^ 2 := by rw [← hS₁]
        _ = Q ^ 2 * k := hk
        _ = (d * Q₁) ^ 2 * k := by rw [hQ₁]
        _ = d ^ 2 * (Q₁ ^ 2 * k) := by ring
    have hu : IsUnit (Q₁ ^ 2) := (hcop₁.pow_left.pow_right).isUnit_of_dvd' dvd_rfl hQ₁2_dvd
    have hu₁ : IsUnit Q₁ := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp hu
    obtain ⟨u₁, hu₁_eq⟩ := hu₁
    exact ⟨↑u₁⁻¹ * S₁, by
      have hmul : (u₁ : (ZMod 7)[X]) * (↑u₁⁻¹ : (ZMod 7)[X]) = 1 := by exact_mod_cast u₁.mul_inv
      rw [hQ₁, hS₁, ← hu₁_eq]
      linear_combination -d * S₁ * hmul⟩
  obtain ⟨C_p, hS_eq⟩ := hQ_dvd_S
  have hQ_eq : Q = C_p ^ 2 := by
    have h1 : Q ^ 2 * Q = Q ^ 2 * C_p ^ 2 := by
      calc Q ^ 2 * Q = Q ^ 3 := by ring
        _ = S ^ 2 := hQ3_eq_S2
        _ = (Q * C_p) ^ 2 := by rw [hS_eq]
        _ = Q ^ 2 * C_p ^ 2 := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hQ) h1
  have hC_ne : C_p ≠ 0 := fun h0 => hQ (by rw [hQ_eq, h0]; simp)
  have hS_eq3 : S = C_p ^ 3 := by rw [hS_eq, hQ_eq]; ring
  have hR2 : R ^ 2 = P ^ 3 + 2 * C_p ^ 6 := by
    have h1 : R ^ 2 * C_p ^ 6 = (P ^ 3 + 2 * C_p ^ 6) * C_p ^ 6 := by
      calc R ^ 2 * C_p ^ 6 = R ^ 2 * Q ^ 3 := by rw [hQ_eq]; ring
        _ = S ^ 2 * (P ^ 3 + 2 * Q ^ 3) := hpoly
        _ = (C_p ^ 3) ^ 2 * (P ^ 3 + 2 * (C_p ^ 2) ^ 3) := by rw [hS_eq3, hQ_eq]
        _ = (P ^ 3 + 2 * C_p ^ 6) * C_p ^ 6 := by ring
    exact mul_right_cancel₀ (pow_ne_zero 6 hC_ne) h1
  have hcopPC : IsCoprime P C_p := by
    rw [hQ_eq] at hcopPQ
    exact isCoprime_of_pow_right (by decide : 2 ≠ 0) hcopPQ
  obtain ⟨hPd, hRd, hCd⟩ := reduced_poly_const_aux _ P R C_p le_rfl hC_ne hcopPC hR2
  have hQd : Q.natDegree = 0 := by rw [hQ_eq, Polynomial.natDegree_pow, hCd]
  have hSd : S.natDegree = 0 := by rw [hS_eq3, Polynomial.natDegree_pow, hCd]
  refine ⟨P.coeff 0 / Q.coeff 0, R.coeff 0 / S.coeff 0, ?_, ?_⟩
  · have hP_eq : u.num = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hPd
    have hQ_eq' : u.denom = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQd
    have hC_alg : ∀ c : ZMod 7, algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (C c) =
        algebraMap (ZMod 7) (RatFunc (ZMod 7)) c := fun c =>
      (IsScalarTower.algebraMap_apply (ZMod 7) (ZMod 7)[X] (RatFunc (ZMod 7)) c).symm
    rw [← u.num_div_denom, hP_eq, hQ_eq', hC_alg, hC_alg, map_div₀]
  · have hR_eq : v.num = C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hRd
    have hS_eq' : v.denom = C (S.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hSd
    have hC_alg : ∀ c : ZMod 7, algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (C c) =
        algebraMap (ZMod 7) (RatFunc (ZMod 7)) c := fun c =>
      (IsScalarTower.algebraMap_apply (ZMod 7) (ZMod 7)[X] (RatFunc (ZMod 7)) c).symm
    rw [← v.num_div_denom, hR_eq, hS_eq', hC_alg, hC_alg, map_div₀]

private lemma reducedModel_point_finite : Finite reducedModel.Point := by
  let t : RatFunc (ZMod 7) := algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) X
  have ht : t ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hchar : ∀ P : reducedModel.Point,
      ∃ o : Option (ZMod 7 × ZMod 7),
        match P, o with
        | .zero, none => True
        | .some x y _, some (u₀, v₀) =>
            x = algebraMap (ZMod 7) (RatFunc (ZMod 7)) u₀ * t ^ 2 ∧
            y = algebraMap (ZMod 7) (RatFunc (ZMod 7)) v₀ * t ^ 3
        | _, _ => False := by
    rintro (_ | ⟨x, y, h⟩)
    · exact ⟨none, trivial⟩
    · have heq : y ^ 2 = x ^ 3 + 2 * t ^ 6 := by
        have h1 := h.1
        rw [WeierstrassCurve.Affine.equation_iff] at h1
        rw [reducedModel_a₁, reducedModel_a₂, reducedModel_a₃, reducedModel_a₄,
          reducedModel_a₆] at h1
        have ha6 : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (2 * X ^ 6) = 2 * t ^ 6 := by
          simp only [t, map_mul, map_pow, map_ofNat]
        rw [ha6] at h1
        linear_combination h1
      have huv : (y / t ^ 3) ^ 2 = (x / t ^ 2) ^ 3 + 2 := by
        field_simp [ht]
        linear_combination heq
      obtain ⟨u₀, v₀, hu, hv⟩ := reduced_ratfunc_const huv
      refine ⟨some (u₀, v₀), ?_, ?_⟩
      · rw [← hu]; field_simp [ht]
      · rw [← hv]; field_simp [ht]
  choose f hf using hchar
  have hinj : Function.Injective f := by
    intro P₁ P₂ hEq
    cases P₁ with
    | zero =>
      cases P₂ with
      | zero => rfl
      | some x₂ y₂ h₂ =>
        have h1 := hf .zero
        have h2 := hf (.some x₂ y₂ h₂)
        cases hf1 : f .zero <;> rw [hf1] at h1 hEq
        · rw [← hEq] at h2; exact False.elim h2
        · exact False.elim h1
    | some x₁ y₁ h₁ =>
      cases P₂ with
      | zero =>
        have h1 := hf (.some x₁ y₁ h₁)
        have h2 := hf .zero
        cases hf2 : f .zero <;> rw [hf2] at h2 hEq
        · rw [hEq] at h1; exact False.elim h1
        · exact False.elim h2
      | some x₂ y₂ h₂ =>
        have h1 := hf (.some x₁ y₁ h₁)
        have h2 := hf (.some x₂ y₂ h₂)
        cases hf1 : f (.some x₁ y₁ h₁) with
        | none => rw [hf1] at h1; exact False.elim h1
        | some uv =>
          rw [hf1] at h1 hEq
          rw [← hEq] at h2
          rcases h1 with ⟨hx₁, hy₁⟩
          rcases h2 with ⟨hx₂, hy₂⟩
          have hx : x₁ = x₂ := hx₁.trans hx₂.symm
          have hy : y₁ = y₂ := hy₁.trans hy₂.symm
          subst hx hy
          rfl
  exact Finite.of_injective f hinj

private lemma reducedModel_rank_zero : Module.rank ℤ reducedModel.Point = 0 := by
  haveI : Finite reducedModel.Point := reducedModel_point_finite
  rw [rank_eq_zero_iff]
  intro P
  obtain ⟨n, hn, hord⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite P)
  refine ⟨(n : ℤ), by exact_mod_cast hn.ne', ?_⟩
  rw [natCast_zsmul]
  exact hord

/-! ### Part 3: `0 < Module.rank ℤ rationalModel.Point` via p-adic formal group -/

private def IsPValGe (p : ℚ[X]) (k : ℕ) (x : RatFunc ℚ) : Prop :=
  ∃ u v : ℚ[X], ¬ p ∣ v ∧
    x = algebraMap ℚ[X] (RatFunc ℚ) (p ^ k * u) / algebraMap ℚ[X] (RatFunc ℚ) v

private lemma IsPValGe_zero {p : ℚ[X]} (hp : Prime p) (k : ℕ) : IsPValGe p k 0 :=
  ⟨0, 1, hp.not_dvd_one, by simp⟩

private lemma IsPValGe_algebraMap {p : ℚ[X]} (hp : Prime p) (a : ℚ[X]) :
    IsPValGe p 0 (algebraMap ℚ[X] (RatFunc ℚ) a) :=
  ⟨a, 1, hp.not_dvd_one, by simp⟩

private lemma IsPValGe_mono {p : ℚ[X]} {m k : ℕ} (hmk : m ≤ k) {x : RatFunc ℚ}
    (hx : IsPValGe p k x) : IsPValGe p m x := by
  obtain ⟨u, v, hv, rfl⟩ := hx
  refine ⟨p ^ (k - m) * u, v, hv, ?_⟩
  congr 1
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hmk]

private lemma IsPValGe_neg {p : ℚ[X]} {k : ℕ} {x : RatFunc ℚ}
    (hx : IsPValGe p k x) : IsPValGe p k (-x) := by
  obtain ⟨u, v, hv, rfl⟩ := hx
  refine ⟨-u, v, hv, ?_⟩
  simp [neg_div]

private lemma IsPValGe_add {p : ℚ[X]} (hp : Prime p) {k : ℕ} {x y : RatFunc ℚ}
    (hx : IsPValGe p k x) (hy : IsPValGe p k y) : IsPValGe p k (x + y) := by
  obtain ⟨u₁, v₁, hv₁, rfl⟩ := hx
  obtain ⟨u₂, v₂, hv₂, rfl⟩ := hy
  have hv₁0 : algebraMap ℚ[X] (RatFunc ℚ) v₁ ≠ 0 :=
    RatFunc.algebraMap_ne_zero (fun h0 => hv₁ (h0 ▸ dvd_zero p))
  have hv₂0 : algebraMap ℚ[X] (RatFunc ℚ) v₂ ≠ 0 :=
    RatFunc.algebraMap_ne_zero (fun h0 => hv₂ (h0 ▸ dvd_zero p))
  refine ⟨u₁ * v₂ + u₂ * v₁, v₁ * v₂, hp.not_dvd_mul hv₁ hv₂, ?_⟩
  rw [div_add_div _ _ hv₁0 hv₂0, ← map_mul, ← map_mul, ← map_add, ← map_mul]
  congr 2
  ring

private lemma IsPValGe_sub {p : ℚ[X]} (hp : Prime p) {k : ℕ} {x y : RatFunc ℚ}
    (hx : IsPValGe p k x) (hy : IsPValGe p k y) : IsPValGe p k (x - y) := by
  rw [sub_eq_add_neg]
  exact IsPValGe_add hp hx (IsPValGe_neg hy)

private lemma IsPValGe_mul {p : ℚ[X]} (hp : Prime p) {k m : ℕ} {x y : RatFunc ℚ}
    (hx : IsPValGe p k x) (hy : IsPValGe p m y) : IsPValGe p (k + m) (x * y) := by
  obtain ⟨u₁, v₁, hv₁, rfl⟩ := hx
  obtain ⟨u₂, v₂, hv₂, rfl⟩ := hy
  refine ⟨u₁ * u₂, v₁ * v₂, hp.not_dvd_mul hv₁ hv₂, ?_⟩
  rw [div_mul_div_comm, ← map_mul, ← map_mul]
  congr 2
  ring

private lemma IsPValGe_one_add_ne_zero {p : ℚ[X]} {k : ℕ} (hk : 1 ≤ k) {x : RatFunc ℚ}
    (hx : IsPValGe p k x) : 1 + x ≠ 0 ∧ IsPValGe p 0 (1 + x)⁻¹ := by
  obtain ⟨u, v, hv, rfl⟩ := hx
  have hv0 : v ≠ 0 := fun h0 => hv (h0 ▸ dvd_zero p)
  have hv_alg : algebraMap ℚ[X] (RatFunc ℚ) v ≠ 0 := RatFunc.algebraMap_ne_zero hv0
  have hpk : p ∣ p ^ k * u := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) u
  have hsum_ndvd : ¬ p ∣ (v + p ^ k * u) := by
    intro hd
    exact hv ((dvd_add_left hpk).mp hd)
  have hsum_ne : v + p ^ k * u ≠ 0 := fun h0 => hsum_ndvd (h0 ▸ dvd_zero p)
  have hsum_eq : (1 : RatFunc ℚ) +
      algebraMap ℚ[X] (RatFunc ℚ) (p ^ k * u) / algebraMap ℚ[X] (RatFunc ℚ) v =
      algebraMap ℚ[X] (RatFunc ℚ) (v + p ^ k * u) / algebraMap ℚ[X] (RatFunc ℚ) v := by
    rw [map_add, add_div, div_self hv_alg]
  rw [hsum_eq]
  refine ⟨div_ne_zero (RatFunc.algebraMap_ne_zero hsum_ne) hv_alg, ?_⟩
  refine ⟨v, v + p ^ k * u, hsum_ndvd, ?_⟩
  rw [inv_div, pow_zero, one_mul]

private lemma formal_group_add {p : ℚ[X]} (hp : Prime p) {r : ℕ} (hr : 1 ≤ r)
    {x₁ y₁ x₂ y₂ : RatFunc ℚ}
    {h₁ : rationalModel.Nonsingular x₁ y₁} {h₂ : rationalModel.Nonsingular x₂ y₂}
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hz₁ : IsPValGe p r (-x₁ / y₁)) (hw₁ : IsPValGe p (3 * r) (-1 / y₁))
    (hz₂ : IsPValGe p r (-x₂ / y₂)) (hw₂ : IsPValGe p (3 * r) (-1 / y₂))
    (hsum : ¬ IsPValGe p (r + 1) ((-x₁ / y₁) + (-x₂ / y₂))) :
    ∃ (x₃ y₃ : RatFunc ℚ) (h₃ : rationalModel.Nonsingular x₃ y₃),
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ ∧
      y₃ ≠ 0 ∧
      IsPValGe p r (-x₃ / y₃) ∧
      IsPValGe p (3 * r) (-1 / y₃) ∧
      IsPValGe p (r + 1) ((-x₃ / y₃) - ((-x₁ / y₁) + (-x₂ / y₂))) := by
  have hxy : ¬ (x₁ = x₂ ∧ y₁ = rationalModel.negY x₂ y₂) := by
    rintro ⟨rfl, hy⟩
    rw [WeierstrassCurve.Affine.negY, rationalModel_a₁, rationalModel_a₃] at hy
    have hy' : y₁ = -y₂ := by linear_combination hy
    apply hsum
    rw [hy', div_neg, neg_add_cancel]
    exact IsPValGe_zero hp (r + 1)
  have hadd := WeierstrassCurve.Affine.Point.add_some hxy (h₁ := h₁) (h₂ := h₂)
  set ℓ := rationalModel.slope x₁ x₂ y₁ y₂
  set x₃ := rationalModel.addX x₁ x₂ ℓ
  set y₃ := rationalModel.addY x₁ x₂ y₁ ℓ
  set a₄ := rationalModel.a₄
  set a₆ := rationalModel.a₆
  have ha₄ : IsPValGe p 0 a₄ := by
    show IsPValGe p 0 rationalModel.a₄
    rw [rationalModel_a₄]
    exact IsPValGe_algebraMap hp a4Q
  have ha₆ : IsPValGe p 0 a₆ := by
    show IsPValGe p 0 rationalModel.a₆
    rw [rationalModel_a₆]
    exact IsPValGe_algebraMap hp a6Q
  set z₁ := -x₁ / y₁
  set w₁ := -1 / y₁
  set z₂ := -x₂ / y₂
  set w₂ := -1 / y₂
  have hw₁0 : w₁ ≠ 0 := div_ne_zero (by norm_num) hy₁
  have hw₂0 : w₂ ≠ 0 := div_ne_zero (by norm_num) hy₂
  have heq₁ : y₁ ^ 2 = x₁ ^ 3 + a₄ * x₁ + a₆ := by
    have h := h₁.1
    rw [WeierstrassCurve.Affine.equation_iff, rationalModel_a₁, rationalModel_a₂,
      rationalModel_a₃] at h
    linear_combination h
  have heq₂ : y₂ ^ 2 = x₂ ^ 3 + a₄ * x₂ + a₆ := by
    have h := h₂.1
    rw [WeierstrassCurve.Affine.equation_iff, rationalModel_a₁, rationalModel_a₂,
      rationalModel_a₃] at h
    linear_combination h
  have hzw₁ : w₁ = z₁ ^ 3 + a₄ * z₁ * w₁ ^ 2 + a₆ * w₁ ^ 3 := by
    simp only [z₁, w₁]
    field_simp [hy₁]
    linear_combination -heq₁
  have hzw₂ : w₂ = z₂ ^ 3 + a₄ * z₂ * w₂ ^ 2 + a₆ * w₂ ^ 3 := by
    simp only [z₂, w₂]
    field_simp [hy₂]
    linear_combination -heq₂
  set numα := z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 + a₄ * w₂ ^ 2
  set denα := 1 - a₄ * z₁ * (w₁ + w₂) - a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)
  have hdenα_sub : IsPValGe p (4 * r) (-a₄ * z₁ * (w₁ + w₂) - a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) := by
    have h1 : IsPValGe p (0 + r + 3 * r) ((-a₄) * z₁ * (w₁ + w₂)) :=
      IsPValGe_mul hp (IsPValGe_mul hp (IsPValGe_neg ha₄) hz₁) (IsPValGe_add hp hw₁ hw₂)
    have h2 : IsPValGe p (0 + (3 * r + 3 * r)) (a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) := by
      have hw12 : IsPValGe p (3 * r + 3 * r) (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2) := by
        rw [sq, sq]
        exact IsPValGe_add hp (IsPValGe_add hp (IsPValGe_mul hp hw₁ hw₁) (IsPValGe_mul hp hw₁ hw₂))
          (IsPValGe_mul hp hw₂ hw₂)
      exact IsPValGe_mul hp ha₆ hw12
    have h1' : IsPValGe p (4 * r) (-a₄ * z₁ * (w₁ + w₂)) := by
      convert h1 using 1; omega
    have h2' : IsPValGe p (4 * r) (a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) :=
      IsPValGe_mono (by omega) h2
    exact IsPValGe_sub hp h1' h2'
  have hdenα_eq : denα = 1 + (-a₄ * z₁ * (w₁ + w₂) - a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) := by
    simp only [denα]; ring
  obtain ⟨hdenα_ne, hdenα_inv⟩ := hdenα_eq ▸ IsPValGe_one_add_ne_zero (by omega) hdenα_sub
  set α := numα / denα
  have hα_val : IsPValGe p (2 * r) α := by
    have hnum : IsPValGe p (2 * r) numα := by
      have h1 : IsPValGe p (r + r) (z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2) := by
        rw [sq, sq]
        exact IsPValGe_add hp (IsPValGe_add hp (IsPValGe_mul hp hz₂ hz₂) (IsPValGe_mul hp hz₁ hz₂))
          (IsPValGe_mul hp hz₁ hz₁)
      have h2 : IsPValGe p (0 + (3 * r + 3 * r)) (a₄ * w₂ ^ 2) := by
        rw [sq]; exact IsPValGe_mul hp ha₄ (IsPValGe_mul hp hw₂ hw₂)
      exact IsPValGe_add hp (IsPValGe_mono (by omega) h1) (IsPValGe_mono (by omega) h2)
    simpa [α, div_eq_mul_inv] using IsPValGe_mul hp hnum hdenα_inv
  set β := w₁ - α * z₁
  have hβ_val : IsPValGe p (3 * r) β := by
    have h1 : IsPValGe p (2 * r + r) (α * z₁) := IsPValGe_mul hp hα_val hz₁
    exact IsPValGe_sub hp hw₁ (IsPValGe_mono (by omega) h1)
  have hw2_sub : w₂ - w₁ = α * (z₂ - z₁) := by
    rw [show α = numα / denα from rfl, div_mul_eq_mul_div, eq_div_iff hdenα_ne]
    simp only [denα, numα]
    linear_combination hzw₂ - hzw₁
  have hw₂_line : w₂ = α * z₂ + β := by
    simp only [β]
    linear_combination hw2_sub
  have hw₁_line : w₁ = α * z₁ + β := by simp [β]
  have hx1_eq : x₁ = z₁ / w₁ := by simp only [z₁, w₁]; field_simp [hy₁]
  have hx2_eq : x₂ = z₂ / w₂ := by simp only [z₂, w₂]; field_simp [hy₂]
  have hy1_eq : y₁ = -1 / w₁ := by simp only [w₁]; field_simp [hy₁]
  have hy2_eq : y₂ = -1 / w₂ := by simp only [w₂]; field_simp [hy₂]
  have hβ_ne : β ≠ 0 := by
    by_cases hx : x₁ = x₂
    · have hy_eq : y₁ = y₂ := by
        have hsq : y₁ ^ 2 = y₂ ^ 2 := by rw [heq₁, heq₂, hx]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · exact h
        · exfalso
          apply hxy
          refine ⟨hx, ?_⟩
          rw [WeierstrassCurve.Affine.negY, rationalModel_a₁, rationalModel_a₃]
          linear_combination h
      subst hx hy_eq
      have hβ_den : β * denα = -2 * w₁ := by
        simp only [β, α]
        field_simp [hdenα_ne]
        simp only [denα, numα]
        linear_combination 3 * hzw₁
      intro h0
      rw [h0, zero_mul] at hβ_den
      have : (-2 : RatFunc ℚ) * w₁ = 0 := hβ_den.symm
      exact mul_ne_zero (by norm_num) hw₁0 this
    · intro h0
      rw [h0, add_zero] at hw₁_line hw₂_line
      apply hx
      rw [hx1_eq, hx2_eq, div_eq_div_iff hw₁0 hw₂0, hw₁_line, hw₂_line]
      ring
  have hℓ_eq : ℓ = α / β := by
    by_cases hx : x₁ = x₂
    · have hy_ne : y₁ ≠ rationalModel.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
      have hy_eq : y₁ = y₂ := by
        have hsq : y₁ ^ 2 = y₂ ^ 2 := by rw [heq₁, heq₂, hx]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · exact h
        · exfalso; apply hy_ne
          rw [WeierstrassCurve.Affine.negY, rationalModel_a₁, rationalModel_a₃]
          linear_combination h
      subst hx hy_eq
      have hslope := rationalModel.slope_of_Y_ne rfl hy_ne
      simp only [ℓ, hslope, WeierstrassCurve.Affine.negY, rationalModel_a₁, rationalModel_a₂,
        rationalModel_a₃]
      have hβ_den : β * denα = -2 * w₁ := by
        simp only [β, α]
        field_simp [hdenα_ne]
        simp only [denα, numα]
        linear_combination 3 * hzw₁
      have hnum_eq : numα = 3 * z₁ ^ 2 + a₄ * w₁ ^ 2 := by simp only [numα]; ring
      have hα_div_β : α / β = numα / (-2 * w₁) := by
        rw [show α = numα / denα from rfl, div_div, mul_comm denα β, hβ_den]
      rw [hα_div_β, hnum_eq]
      simp only [z₁, w₁, a₄]
      field_simp [hy₁]
      ring
    · have hslope := rationalModel.slope_of_X_ne (y₁ := y₁) (y₂ := y₂) hx
      simp only [ℓ, hslope]
      have hsub_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
      rw [div_eq_div_iff hsub_ne hβ_ne, hx1_eq, hx2_eq, hy1_eq, hy2_eq]
      field_simp [hw₁0, hw₂0]
      rw [hw₁_line, hw₂_line]
      ring
  set Dz := 1 + a₄ * α ^ 2 + a₆ * α ^ 3
  have hDz_sub : IsPValGe p (4 * r) (a₄ * α ^ 2 + a₆ * α ^ 3) := by
    have h1 : IsPValGe p (0 + (2 * r + 2 * r)) (a₄ * α ^ 2) := by
      rw [sq]; exact IsPValGe_mul hp ha₄ (IsPValGe_mul hp hα_val hα_val)
    have h2 : IsPValGe p (0 + (2 * r + 2 * r + 2 * r)) (a₆ * α ^ 3) := by
      have hα3 : IsPValGe p (2 * r + 2 * r + 2 * r) (α ^ 3) := by
        rw [pow_three, ← mul_assoc]
        exact IsPValGe_mul hp (IsPValGe_mul hp hα_val hα_val) hα_val
      exact IsPValGe_mul hp ha₆ hα3
    exact IsPValGe_add hp (IsPValGe_mono (by omega) h1) (IsPValGe_mono (by omega) h2)
  have hDz_eq : Dz = 1 + (a₄ * α ^ 2 + a₆ * α ^ 3) := by simp only [Dz]; ring
  obtain ⟨hDz_ne, hDz_inv⟩ := hDz_eq ▸ IsPValGe_one_add_ne_zero (by omega) hDz_sub
  have hy₃_eq : y₃ = (1 - α * x₃) / β := by
    simp only [y₃, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, rationalModel_a₁, rationalModel_a₃]
    rw [show rationalModel.addX x₁ x₂ ℓ = x₃ from rfl, hℓ_eq, hx1_eq, hy1_eq]
    field_simp [hβ_ne, hw₁0]
    rw [hw₁_line]
    ring
  have heq₃ : y₃ ^ 2 = x₃ ^ 3 + a₄ * x₃ + a₆ := by
    have h := (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy).1
    rw [WeierstrassCurve.Affine.equation_iff, rationalModel_a₁, rationalModel_a₂,
      rationalModel_a₃] at h
    linear_combination h
  have hy₃_ne : y₃ ≠ 0 := by
    intro h0
    rw [h0] at hy₃_eq heq₃
    have h1ax : α * x₃ = 1 := by
      have := (div_eq_zero_iff.mp hy₃_eq.symm).resolve_right hβ_ne
      linear_combination -this
    apply hDz_ne
    calc Dz = 1 + a₄ * α ^ 2 + a₆ * α ^ 3 := rfl
      _ = (α * x₃) ^ 3 + a₄ * (α * x₃) * α ^ 2 + a₆ * α ^ 3 := by rw [h1ax]; ring
      _ = α ^ 3 * (x₃ ^ 3 + a₄ * x₃ + a₆) := by ring
      _ = α ^ 3 * 0 ^ 2 := by rw [← heq₃]
      _ = 0 := by ring
  have hvieta := rationalModel.addPolynomial_slope h₁.1 h₂.1 hxy
  rw [WeierstrassCurve.Affine.addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq,
    Cubic.toPoly_injective] at hvieta
  have he₁ : x₁ + x₂ + x₃ = ℓ ^ 2 := by
    have := congrArg Cubic.b hvieta
    simp only [rationalModel_a₁, rationalModel_a₂,
      show rationalModel.slope x₁ x₂ y₁ y₂ = ℓ from rfl,
      show rationalModel.addX x₁ x₂ ℓ = x₃ from rfl] at this
    linear_combination this
  have he₂ : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = a₄ - 2 * ℓ * (y₁ - ℓ * x₁) := by
    have := congrArg Cubic.c hvieta
    simp only [rationalModel_a₁, rationalModel_a₃,
      show rationalModel.a₄ = a₄ from rfl,
      show rationalModel.slope x₁ x₂ y₁ y₂ = ℓ from rfl,
      show rationalModel.addX x₁ x₂ ℓ = x₃ from rfl] at this
    linear_combination -this
  have he₃ : x₁ * x₂ * x₃ = -(a₆ - (y₁ - ℓ * x₁) ^ 2) := by
    have := congrArg Cubic.d hvieta
    simp only [rationalModel_a₃,
      show rationalModel.a₆ = a₆ from rfl,
      show rationalModel.slope x₁ x₂ y₁ y₂ = ℓ from rfl,
      show rationalModel.addX x₁ x₂ ℓ = x₃ from rfl] at this
    linear_combination this
  have hν : y₁ - ℓ * x₁ = -1 / β := by
    rw [hℓ_eq, hx1_eq, hy1_eq]
    field_simp [hβ_ne, hw₁0]
    linear_combination -hw₁_line
  rw [hν] at he₂ he₃
  rw [hℓ_eq] at he₁ he₂
  set z₃ := -x₃ / y₃
  set w₃ := -1 / y₃
  have h1ax₁ : 1 - α * x₁ = -β * y₁ := by
    rw [hx1_eq, hy1_eq]; field_simp [hw₁0]; linear_combination hw₁_line
  have h1ax₂ : 1 - α * x₂ = -β * y₂ := by
    rw [hx2_eq, hy2_eq]; field_simp [hw₂0]; linear_combination hw₂_line
  have h1ax₃ : 1 - α * x₃ = β * y₃ := by
    rw [hy₃_eq]; field_simp [hβ_ne]
  have hDz_prod : (1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃) = Dz := by
    have h1 : (1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃) =
        1 - α * (x₁ + x₂ + x₃) + α ^ 2 * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) -
          α ^ 3 * (x₁ * x₂ * x₃) := by ring
    rw [h1, he₁, he₂, he₃]
    simp only [Dz]
    field_simp [hβ_ne]
    ring
  have hDz_z : Dz * (z₁ + z₂ - z₃) = -(2 * a₄ * α * β + 3 * a₆ * α ^ 2 * β) := by
    rw [← hDz_prod]
    have hz1' : (1 - α * x₁) * z₁ = β * x₁ := by
      rw [h1ax₁]; simp only [z₁]; field_simp [hy₁]
    have hz2' : (1 - α * x₂) * z₂ = β * x₂ := by
      rw [h1ax₂]; simp only [z₂]; field_simp [hy₂]
    have hz3' : (1 - α * x₃) * (-z₃) = β * x₃ := by
      rw [h1ax₃]; simp only [z₃]; field_simp [hy₃_ne]
    have hsum_z : (1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃) * (z₁ + z₂ - z₃) =
        β * ((x₁ + x₂ + x₃) - 2 * α * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) +
          3 * α ^ 2 * (x₁ * x₂ * x₃)) := by
      calc (1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃) * (z₁ + z₂ - z₃)
          = (1 - α * x₂) * (1 - α * x₃) * ((1 - α * x₁) * z₁) +
            (1 - α * x₁) * (1 - α * x₃) * ((1 - α * x₂) * z₂) +
            (1 - α * x₁) * (1 - α * x₂) * ((1 - α * x₃) * (-z₃)) := by ring
        _ = (1 - α * x₂) * (1 - α * x₃) * (β * x₁) +
            (1 - α * x₁) * (1 - α * x₃) * (β * x₂) +
            (1 - α * x₁) * (1 - α * x₂) * (β * x₃) := by rw [hz1', hz2', hz3']
        _ = β * ((x₁ + x₂ + x₃) - 2 * α * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) +
            3 * α ^ 2 * (x₁ * x₂ * x₃)) := by ring
    rw [hsum_z, he₁, he₂, he₃]
    field_simp [hβ_ne]
    ring
  have hz₃_diff : z₃ - (z₁ + z₂) = (2 * a₄ * α * β + 3 * a₆ * α ^ 2 * β) / Dz := by
    rw [eq_div_iff hDz_ne]
    linear_combination -hDz_z
  have herr_val : IsPValGe p (5 * r) (z₃ - (z₁ + z₂)) := by
    rw [hz₃_diff, div_eq_mul_inv]
    have hnum : IsPValGe p (5 * r) (2 * a₄ * α * β + 3 * a₆ * α ^ 2 * β) := by
      have h2 : IsPValGe p 0 (2 : RatFunc ℚ) := by
        rw [← map_ofNat (algebraMap ℚ[X] (RatFunc ℚ)) 2]
        exact IsPValGe_algebraMap hp 2
      have h3 : IsPValGe p 0 (3 : RatFunc ℚ) := by
        rw [← map_ofNat (algebraMap ℚ[X] (RatFunc ℚ)) 3]
        exact IsPValGe_algebraMap hp 3
      have ht1 : IsPValGe p (0 + 0 + 2 * r + 3 * r) (2 * a₄ * α * β) :=
        IsPValGe_mul hp (IsPValGe_mul hp (IsPValGe_mul hp h2 ha₄) hα_val) hβ_val
      have ht2 : IsPValGe p (0 + 0 + (2 * r + 2 * r) + 3 * r) (3 * a₆ * α ^ 2 * β) := by
        rw [sq]
        exact IsPValGe_mul hp
          (IsPValGe_mul hp (IsPValGe_mul hp h3 ha₆) (IsPValGe_mul hp hα_val hα_val)) hβ_val
      exact IsPValGe_add hp (IsPValGe_mono (by omega) ht1) (IsPValGe_mono (by omega) ht2)
    simpa using IsPValGe_mul hp hnum hDz_inv
  have herr_r1 : IsPValGe p (r + 1) (z₃ - (z₁ + z₂)) := IsPValGe_mono (by omega) herr_val
  have hz₃_val : IsPValGe p r z₃ := by
    have : z₃ = (z₁ + z₂) + (z₃ - (z₁ + z₂)) := by ring
    rw [this]
    exact IsPValGe_add hp (IsPValGe_add hp hz₁ hz₂) (IsPValGe_mono (by omega) herr_val)
  have hw₃_eq : w₃ = α * z₃ - β := by
    simp only [w₃, z₃]
    field_simp [hy₃_ne]
    linear_combination -h1ax₃
  have hw₃_val : IsPValGe p (3 * r) w₃ := by
    rw [hw₃_eq]
    exact IsPValGe_sub hp (IsPValGe_mono (by omega) (IsPValGe_mul hp hα_val hz₃_val)) hβ_val
  exact ⟨x₃, y₃, WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy, hadd, hy₃_ne,
    hz₃_val, hw₃_val, herr_r1⟩

private def fPoly : ℚ[X] := 3 * X ^ 3 + 343
private def numLPoly : ℚ[X] := 42 * X ^ 3 + 7 * X ^ 2 + 7203

private lemma fPoly_bezout :
    (126 * X ^ 2 + 63 * X - 43211 : ℚ[X]) * fPoly +
    (-9 * X ^ 2 - 3 * X + 3087 : ℚ[X]) * numLPoly = 7414288 := by
  simp only [fPoly, numLPoly]
  ring

private lemma exists_prime_factor_pow (p f : ℚ[X]) (hp : Prime p) (hf : f ≠ 0) (hd : p ∣ f) :
    ∃ r : ℕ, ∃ g : ℚ[X], 1 ≤ r ∧ ¬ p ∣ g ∧ f = p ^ r * g := by
  have hdegp : 1 ≤ p.natDegree := by
    by_contra hlt
    push Not at hlt
    have hp0 : p.natDegree = 0 := by omega
    have hpu : IsUnit p := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hp0]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro h0; apply hp.ne_zero; rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, h0, map_zero]))
    exact hp.not_isUnit hpu
  have haux : ∀ n : ℕ, ∀ f : ℚ[X], f.natDegree ≤ n → f ≠ 0 →
      ∃ r : ℕ, ∃ g : ℚ[X], ¬ p ∣ g ∧ f = p ^ r * g := by
    intro n
    induction n with
    | zero =>
      intro f hdeg hf0
      refine ⟨0, f, ?_, by simp⟩
      intro hdvd
      have := Polynomial.natDegree_le_of_dvd hdvd hf0
      omega
    | succ n ih =>
      intro f hdeg hf0
      by_cases hpd : p ∣ f
      · obtain ⟨f₁, rfl⟩ := hpd
        have hf₁ : f₁ ≠ 0 := right_ne_zero_of_mul hf0
        have hmul_deg := Polynomial.natDegree_mul hp.ne_zero hf₁
        obtain ⟨r, g, hng, hfg⟩ := ih f₁ (by omega) hf₁
        refine ⟨r + 1, g, hng, ?_⟩
        rw [hfg]; ring
      · exact ⟨0, f, hpd, by simp⟩
  obtain ⟨r, g, hng, hfg⟩ := haux f.natDegree f le_rfl hf
  have hr : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero, one_mul] at hfg
    exact hng (hfg ▸ hd)
  exact ⟨r, g, hr, hng, hfg⟩

private lemma rationalModel_rank_pos : 0 < Module.rank ℤ rationalModel.Point := by
  let xP : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) 49
  let yP : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) fPoly
  have hf_ne : fPoly ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval (0 : ℚ)) h0
    simp [fPoly] at this
  have hyP_ne : yP ≠ 0 := RatFunc.algebraMap_ne_zero hf_ne
  have heqP : rationalModel.Equation xP yP := by
    rw [WeierstrassCurve.Affine.equation_iff, rationalModel_a₁, rationalModel_a₂,
      rationalModel_a₃, rationalModel_a₄, rationalModel_a₆]
    simp only [xP, yP, fPoly, a4Q, a6Q, map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  have hnsP : rationalModel.Nonsingular xP yP := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨heqP, Or.inr ?_⟩
    rw [rationalModel_a₁, rationalModel_a₃]
    intro h
    have : (2 : RatFunc ℚ) * yP = 0 := by linear_combination h
    exact hyP_ne ((mul_eq_zero.mp this).resolve_left (by norm_num))
  let P : rationalModel.Point := .some xP yP hnsP
  have hyP_ne_neg : yP ≠ rationalModel.negY xP yP := by
    rw [WeierstrassCurve.Affine.negY, rationalModel_a₁, rationalModel_a₃]
    intro h
    have : (2 : RatFunc ℚ) * yP = 0 := by linear_combination h
    exact hyP_ne ((mul_eq_zero.mp this).resolve_left (by norm_num))
  have hQ_add : P + P = .some _ _ (WeierstrassCurve.Affine.nonsingular_add hnsP hnsP
      (fun h => hyP_ne_neg h.2)) :=
    WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyP_ne_neg
  let Q : rationalModel.Point := P + P
  set ℓP := rationalModel.slope xP xP yP yP
  set xQ := rationalModel.addX xP xP ℓP
  set yQ := rationalModel.addY xP xP yP ℓP
  have hQ_eq : Q = .some xQ yQ (WeierstrassCurve.Affine.nonsingular_add hnsP hnsP
      (fun h => hyP_ne_neg h.2)) := hQ_add
  have hf_not_unit : ¬ IsUnit fPoly := by
    intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hdeg3 : fPoly.natDegree = 3 := by
      simp only [fPoly]; compute_degree!
    omega
  obtain ⟨p, hirr, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor hf_not_unit hf_ne
  have hp : Prime p := hirr.prime
  obtain ⟨r, g, hr, hpg, hf_eq⟩ := exists_prime_factor_pow p fPoly hp hf_ne hpdvd
  let numX : ℚ[X] := numLPoly ^ 2 - 392 * fPoly ^ 2
  let numY : ℚ[X] := -numLPoly * (numX - 196 * fPoly ^ 2) - 8 * fPoly ^ 4
  have hp_numL : ¬ p ∣ numLPoly := by
    intro hd
    have h1 : p ∣ (7414288 : ℚ[X]) := by
      rw [← fPoly_bezout]
      exact dvd_add (dvd_mul_of_dvd_right hpdvd _) (dvd_mul_of_dvd_right hd _)
    have hunit : IsUnit (7414288 : ℚ[X]) := by
      rw [← map_ofNat C 7414288]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
    exact hp.not_isUnit (isUnit_of_dvd_unit h1 hunit)
  have hp_numX : ¬ p ∣ numX := by
    intro hd
    have h1 : p ∣ numLPoly ^ 2 := by
      have : numLPoly ^ 2 = numX + 392 * fPoly ^ 2 := by simp only [numX]; ring
      rw [this]
      exact dvd_add hd (dvd_mul_of_dvd_right (dvd_pow hpdvd (by decide : 2 ≠ 0)) _)
    exact hp_numL (hp.dvd_of_dvd_pow h1)
  have hp_numY : ¬ p ∣ numY := by
    intro hd
    have h1 : p ∣ numLPoly * numX := by
      have : numLPoly * numX = -numY + 196 * numLPoly * fPoly ^ 2 - 8 * fPoly ^ 4 := by
        simp only [numY]; ring
      rw [this]
      exact dvd_sub (dvd_add hd.neg_right (dvd_mul_of_dvd_right (dvd_pow hpdvd (by decide : 2 ≠ 0)) _))
        (dvd_mul_of_dvd_right (dvd_pow hpdvd (by decide : 4 ≠ 0)) _)
    rcases hp.dvd_or_dvd h1 with h | h
    · exact hp_numL h
    · exact hp_numX h
  have hf_alg : algebraMap ℚ[X] (RatFunc ℚ) fPoly ≠ 0 := hyP_ne
  have hℓP_eq : ℓP = algebraMap ℚ[X] (RatFunc ℚ) numLPoly /
      algebraMap ℚ[X] (RatFunc ℚ) (2 * fPoly) := by
    have hslope := rationalModel.slope_of_Y_ne rfl hyP_ne_neg
    simp only [ℓP, hslope, WeierstrassCurve.Affine.negY, rationalModel_a₁, rationalModel_a₂,
      rationalModel_a₃, rationalModel_a₄, xP, yP, numLPoly, a4Q, map_add, map_mul, map_pow,
      map_ofNat]
    field_simp [hf_alg]
    ring
  have hxQ_eq : xQ = algebraMap ℚ[X] (RatFunc ℚ) numX /
      algebraMap ℚ[X] (RatFunc ℚ) (4 * fPoly ^ 2) := by
    simp only [xQ, WeierstrassCurve.Affine.addX, rationalModel_a₁, rationalModel_a₂,
      hℓP_eq, xP, numX, map_mul, map_pow, map_sub, map_ofNat]
    field_simp [hf_alg]
    ring
  have hyQ_eq : yQ = algebraMap ℚ[X] (RatFunc ℚ) numY /
      algebraMap ℚ[X] (RatFunc ℚ) (8 * fPoly ^ 3) := by
    simp only [yQ, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, rationalModel_a₁, rationalModel_a₃]
    rw [show rationalModel.addX xP xP ℓP = xQ from rfl, hℓP_eq, hxQ_eq]
    simp only [xP, yP, numY, map_mul, map_pow, map_sub, map_neg, map_ofNat]
    field_simp [hf_alg]
    ring
  have hnumY_ne : numY ≠ 0 := fun h0 => hp_numY (h0 ▸ dvd_zero p)
  have hyQ_ne : yQ ≠ 0 := by
    rw [hyQ_eq]
    exact div_ne_zero (RatFunc.algebraMap_ne_zero hnumY_ne)
      (RatFunc.algebraMap_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hf_ne)))
  have hzQ_eq : -xQ / yQ =
      algebraMap ℚ[X] (RatFunc ℚ) (p ^ r * (-2 * g * numX)) /
      algebraMap ℚ[X] (RatFunc ℚ) numY := by
    rw [hxQ_eq, hyQ_eq, hf_eq]
    simp only [map_mul, map_pow, map_neg, map_ofNat]
    have hg_ne : algebraMap ℚ[X] (RatFunc ℚ) g ≠ 0 :=
      RatFunc.algebraMap_ne_zero (fun h0 => hpg (h0 ▸ dvd_zero p))
    have hp_alg : algebraMap ℚ[X] (RatFunc ℚ) p ≠ 0 := RatFunc.algebraMap_ne_zero hp.ne_zero
    have hnumY_alg : algebraMap ℚ[X] (RatFunc ℚ) numY ≠ 0 := RatFunc.algebraMap_ne_zero hnumY_ne
    field_simp [hg_ne, hp_alg, hnumY_alg]
    ring
  have hwQ_eq : -1 / yQ =
      algebraMap ℚ[X] (RatFunc ℚ) (p ^ (3 * r) * (-8 * g ^ 3)) /
      algebraMap ℚ[X] (RatFunc ℚ) numY := by
    rw [hyQ_eq, hf_eq]
    simp only [map_mul, map_pow, map_neg, map_ofNat]
    have hnumY_alg : algebraMap ℚ[X] (RatFunc ℚ) numY ≠ 0 := RatFunc.algebraMap_ne_zero hnumY_ne
    field_simp [hnumY_alg]
    ring
  have hzQ_val : IsPValGe p r (-xQ / yQ) := ⟨-2 * g * numX, numY, hp_numY, hzQ_eq⟩
  have hwQ_val : IsPValGe p (3 * r) (-1 / yQ) := ⟨-8 * g ^ 3, numY, hp_numY, hwQ_eq⟩
  have hnzQ_not : ∀ m : ℕ, 1 ≤ m → ¬ IsPValGe p (r + 1) ((m : RatFunc ℚ) * (-xQ / yQ)) := by
    intro m hm hval
    obtain ⟨u', v', hv', heq⟩ := hval
    rw [hzQ_eq] at heq
    have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnumY_alg : algebraMap ℚ[X] (RatFunc ℚ) numY ≠ 0 := RatFunc.algebraMap_ne_zero hnumY_ne
    have hv'_alg : algebraMap ℚ[X] (RatFunc ℚ) v' ≠ 0 :=
      RatFunc.algebraMap_ne_zero (fun h0 => hv' (h0 ▸ dvd_zero p))
    have hrat : algebraMap ℚ[X] (RatFunc ℚ) (C (m : ℚ) * (p ^ r * (-2 * g * numX)) * v') =
        algebraMap ℚ[X] (RatFunc ℚ) (p ^ (r + 1) * u' * numY) := by
      have hm_cast : algebraMap ℚ[X] (RatFunc ℚ) (C (m : ℚ)) = (m : RatFunc ℚ) := by
        rw [RatFunc.algebraMap_C, map_natCast]
      have h1 : (m : RatFunc ℚ) * (algebraMap ℚ[X] (RatFunc ℚ) (p ^ r * (-2 * g * numX)) /
          algebraMap ℚ[X] (RatFunc ℚ) numY) =
          algebraMap ℚ[X] (RatFunc ℚ) (p ^ (r + 1) * u') / algebraMap ℚ[X] (RatFunc ℚ) v' := heq
      simp only [map_mul, map_pow, map_neg, map_ofNat] at h1 ⊢
      rw [hm_cast]
      field_simp [hnumY_alg, hv'_alg] at h1
      linear_combination h1
    have hpoly := IsFractionRing.injective ℚ[X] (RatFunc ℚ) hrat
    have hcancel : C (m : ℚ) * (-2 * g * numX) * v' = p * u' * numY := by
      apply mul_left_cancel₀ (pow_ne_zero r hp.ne_zero)
      linear_combination hpoly
    have hdvd : p ∣ C (m : ℚ) * (-2 * g * numX) * v' := ⟨u' * numY, by rw [hcancel]; ring⟩
    have hcu : ¬ p ∣ C (m : ℚ) := fun h => hp.not_isUnit
      (isUnit_of_dvd_unit h (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hm_ne)))
    have h2u : ¬ p ∣ (-2 : ℚ[X]) := by
      intro h
      have h2unit : IsUnit (-2 : ℚ[X]) := by
        rw [show (-2 : ℚ[X]) = C (-2 : ℚ) by rw [map_neg, map_ofNat]]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
      exact hp.not_isUnit (isUnit_of_dvd_unit h h2unit)
    have hnot : ¬ p ∣ C (m : ℚ) * (-2 * g * numX) * v' :=
      hp.not_dvd_mul (hp.not_dvd_mul hcu (hp.not_dvd_mul (hp.not_dvd_mul h2u hpg) hp_numX)) hv'
    exact hnot hdvd
  have hind : ∀ n : ℕ, 1 ≤ n →
      ∃ (xₙ yₙ : RatFunc ℚ) (hₙ : rationalModel.Nonsingular xₙ yₙ),
        n • Q = WeierstrassCurve.Affine.Point.some xₙ yₙ hₙ ∧
        yₙ ≠ 0 ∧
        IsPValGe p r (-xₙ / yₙ) ∧
        IsPValGe p (3 * r) (-1 / yₙ) ∧
        IsPValGe p (r + 1) ((-xₙ / yₙ) - (n : RatFunc ℚ) * (-xQ / yQ)) := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk
        refine ⟨xQ, yQ, WeierstrassCurve.Affine.nonsingular_add hnsP hnsP (fun h => hyP_ne_neg h.2),
          by simpa using hQ_eq, hyQ_ne, hzQ_val, hwQ_val, ?_⟩
        simpa using IsPValGe_zero hp (r + 1)
      · obtain ⟨xₖ, yₖ, hₖ, hkeq, hyₖ, hzₖ, hwₖ, hdiffₖ⟩ := ih (by omega)
        have hsum_not : ¬ IsPValGe p (r + 1) ((-xₖ / yₖ) + (-xQ / yQ)) := by
          intro hval
          apply hnzQ_not (k + 1) (by omega)
          have hrew : ((k + 1 : ℕ) : RatFunc ℚ) * (-xQ / yQ) =
              ((-xₖ / yₖ) + (-xQ / yQ)) - ((-xₖ / yₖ) - (k : RatFunc ℚ) * (-xQ / yQ)) := by
            push_cast; ring
          rw [hrew]
          exact IsPValGe_sub hp hval hdiffₖ
        obtain ⟨x₃, y₃, h₃, hadd3, hy₃, hz₃, hw₃, herr₃⟩ :=
          formal_group_add hp hr hyₖ hyQ_ne hzₖ hwₖ hzQ_val hwQ_val hsum_not
        refine ⟨x₃, y₃, h₃, ?_, hy₃, hz₃, hw₃, ?_⟩
        · rw [add_nsmul, one_nsmul, hkeq, hQ_eq]
          exact hadd3
        · have hrew : (-x₃ / y₃) - ((k + 1 : ℕ) : RatFunc ℚ) * (-xQ / yQ) =
              ((-x₃ / y₃) - ((-xₖ / yₖ) + (-xQ / yQ))) +
              ((-xₖ / yₖ) - (k : RatFunc ℚ) * (-xQ / yQ)) := by
            push_cast; ring
          rw [hrew]
          exact IsPValGe_add hp herr₃ hdiffₖ
  have hQ_inf : ∀ z : ℤ, z • Q = 0 → z = 0 := by
    intro z hz
    by_contra hz0
    rcases Int.lt_or_gt_of_ne hz0 with hlt | hgt
    · have hpos : 0 < -z := neg_pos.mpr hlt
      have hneg : (-z) • Q = 0 := by rw [neg_zsmul, hz, neg_zero]
      lift -z to ℕ using hpos.le with n hn
      have hn1 : 1 ≤ n := by omega
      obtain ⟨xₙ, yₙ, hₙ, hneq, _⟩ := hind n hn1
      have : n • Q = 0 := by rwa [← natCast_zsmul]
      rw [hneq, WeierstrassCurve.Affine.Point.zero_def] at this
      cases this
    · lift z to ℕ using hgt.le with n hn
      have hn1 : 1 ≤ n := by omega
      obtain ⟨xₙ, yₙ, hₙ, hneq, _⟩ := hind n hn1
      have : n • Q = 0 := by rwa [← natCast_zsmul]
      rw [hneq, WeierstrassCurve.Affine.Point.zero_def] at this
      cases this
  have hli : LinearIndependent ℤ (fun (_ : Unit) => Q) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : g () • Q = 0 := by simpa using hg
    have hgi : g () = 0 := hQ_inf (g ()) h0
    cases i
    exact hgi
  have h1 : (1 : Cardinal) ≤ Module.rank ℤ rationalModel.Point := by
    simpa using hli.cardinal_le_rank
  exact lt_of_lt_of_le zero_lt_one h1

end OMA.P_mo_225213

theorem OMA.solution : type_of% @OMA.S_mo_225213.main := by
  exact ⟨OMA.P_mo_225213.rationalModel_Δ_ne_zero,
    OMA.P_mo_225213.reducedModel_Δ_ne_zero,
    OMA.P_mo_225213.rationalModel_j_nonconst,
    OMA.P_mo_225213.reducedModel_rank_zero,
    OMA.P_mo_225213.rationalModel_rank_pos⟩
