import OMAStatements.S_mo_243634

open OMA.S_mo_243634
open MvPolynomial AlgebraicGeometry DirectSum CategoryTheory

namespace OMA.P_mo_243634

noncomputable section

abbrev K2 : Type := AlgebraicClosure (ZMod 2)

abbrev A2 : Type := MvPolynomial (Fin 2) K2

abbrev u2 : A2 := MvPolynomial.X 0

abbrev v2 : A2 := MvPolynomial.X 1

noncomputable def fEx : Fin 3 → MvPolynomial (Fin 3) A2
  | 0 => MvPolynomial.C u2 * MvPolynomial.X 0 - MvPolynomial.C v2 * MvPolynomial.X 1
  | 1 => MvPolynomial.C u2 * MvPolynomial.X 1 - MvPolynomial.C v2 * MvPolynomial.X 2
  | 2 => MvPolynomial.C u2 * MvPolynomial.X 2 - MvPolynomial.C v2 * MvPolynomial.X 0

lemma hfEx : ∀ i, fEx i ∈ 𝒜 A2 2 1 := by
  intro i
  rw [MvPolynomial.mem_homogeneousSubmodule]
  fin_cases i <;>
    exact MvPolynomial.IsHomogeneous.sub
      (MvPolynomial.isHomogeneous_C_mul_X _ _)
      (MvPolynomial.isHomogeneous_C_mul_X _ _)

abbrev S2 : Type := MvPolynomial (Fin 3) A2 ⧸ linIdeal fEx

abbrev q2 : MvPolynomial (Fin 3) A2 →+* S2 := Ideal.Quotient.mk (linIdeal fEx)

lemma q2_mem (p : MvPolynomial (Fin 3) A2) {d : ℕ} (hp : p ∈ 𝒜 A2 2 d) :
    q2 p ∈ qGr (linIdeal fEx) d :=
  ⟨p, hp, rfl⟩

lemma rel_01 :
    q2 (MvPolynomial.X 1) * q2 (MvPolynomial.C u2 * MvPolynomial.X 1) =
      q2 (MvPolynomial.X 0) * q2 (MvPolynomial.C u2 * MvPolynomial.X 2) := by
  have h : MvPolynomial.X 1 * (MvPolynomial.C u2 * MvPolynomial.X 1) -
      MvPolynomial.X 0 * (MvPolynomial.C u2 * MvPolynomial.X 2) =
      MvPolynomial.X 1 * fEx 1 - MvPolynomial.X 2 * fEx 0 := by
    simp only [fEx]
    ring
  rw [← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, h]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Submodule.sub_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))

lemma rel_12 :
    q2 (MvPolynomial.X 2) * q2 (MvPolynomial.C u2 * MvPolynomial.X 2) =
      q2 (MvPolynomial.X 1) * q2 (MvPolynomial.C u2 * MvPolynomial.X 0) := by
  have h : MvPolynomial.X 2 * (MvPolynomial.C u2 * MvPolynomial.X 2) -
      MvPolynomial.X 1 * (MvPolynomial.C u2 * MvPolynomial.X 0) =
      MvPolynomial.X 2 * fEx 2 - MvPolynomial.X 0 * fEx 1 := by
    simp only [fEx]
    ring
  rw [← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, h]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Submodule.sub_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨2, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)))

lemma rel_20 :
    q2 (MvPolynomial.X 0) * q2 (MvPolynomial.C u2 * MvPolynomial.X 0) =
      q2 (MvPolynomial.X 2) * q2 (MvPolynomial.C u2 * MvPolynomial.X 1) := by
  have h : MvPolynomial.X 0 * (MvPolynomial.C u2 * MvPolynomial.X 0) -
      MvPolynomial.X 2 * (MvPolynomial.C u2 * MvPolynomial.X 1) =
      MvPolynomial.X 0 * fEx 0 - MvPolynomial.X 1 * fEx 2 := by
    simp only [fEx]
    ring
  rw [← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, h]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Submodule.sub_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨2, rfl⟩)))

lemma exists_X_notMem [GradedAlgebra (qGr (linIdeal fEx))]
    (p : ProjectiveSpectrum (qGr (linIdeal fEx))) :
    q2 (MvPolynomial.X 0) ∉ p.asHomogeneousIdeal ∨
      q2 (MvPolynomial.X 1) ∉ p.asHomogeneousIdeal ∨
      q2 (MvPolynomial.X 2) ∉ p.asHomogeneousIdeal := by
  classical
  by_contra! H
  rcases H with ⟨h0, h1, h2⟩
  refine p.not_irrelevant_le ?_
  intro z hz
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hz
  rw [← DirectSum.sum_support_decompose (qGr (linIdeal fEx)) z]
  refine p.asHomogeneousIdeal.toIdeal.sum_mem fun d _ => ?_
  by_cases hd : d = 0
  · subst hd
    rw [← GradedRing.proj_apply, hz]
    exact p.asHomogeneousIdeal.toIdeal.zero_mem
  · obtain ⟨r, hr, hr_eq⟩ := (DirectSum.decompose (qGr (linIdeal fEx)) z d).2
    rw [← hr_eq]
    change q2 r ∈ p.asHomogeneousIdeal.toIdeal
    clear hr_eq
    rw [SetLike.mem_coe, MvPolynomial.mem_homogeneousSubmodule] at hr
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    induction hr using MvPolynomial.IsWeightedHomogeneous.induction_on with
    | zero => simp
    | add p₁ p₂ _ _ ih₁ ih₂ =>
      rw [map_add]
      exact p.asHomogeneousIdeal.toIdeal.add_mem ih₁ ih₂
    | monomial m a hm =>
      have hdeg : ∑ i : Fin 3, m i = d := by
        change (Finsupp.linearCombination ℕ 1) m = d at hm
        rw [← hm, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
        simp
      have hex : ∃ i : Fin 3, 0 < m i := by
        by_contra! hm0
        have : ∑ i : Fin 3, m i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hm0 i)
        omega
      obtain ⟨i, hi⟩ := hex
      have hsub : Finsupp.single i 1 ≤ m := by
        intro j
        by_cases hj : j = i
        · subst hj; simpa using Nat.succ_le_of_lt hi
        · simp [hj]
      have hmul : MvPolynomial.monomial m a =
          MvPolynomial.X i * MvPolynomial.monomial (m - Finsupp.single i 1) a := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_tsub_cancel_of_le hsub]
      rw [hmul, map_mul]
      refine p.asHomogeneousIdeal.toIdeal.mul_mem_right _ ?_
      fin_cases i
      · exact h0
      · exact h1
      · exact h2

lemma nonempty_X_ex : Nonempty (X fEx hfEx) := by
  letI := linGradedAlgebra fEx hfEx
  let ψA : A2 →+* K2 := MvPolynomial.eval (fun _ => 0)
  let ψ0 : MvPolynomial (Fin 3) A2 →+* Polynomial K2 :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp ψA) fun i => if i = 0 then Polynomial.X else 0
  have hψ0_mem : ∀ i, ψ0 (fEx i) = 0 := by
    intro i
    fin_cases i <;> simp [ψ0, ψA, fEx, u2, v2]
  have hker : linIdeal fEx ≤ RingHom.ker ψ0 := by
    rw [linIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hψ0_mem i
  let ψ : S2 →+* Polynomial K2 := Ideal.Quotient.lift (linIdeal fEx) ψ0 hker
  have hψ_hom : ∀ (d : ℕ) (y : S2), y ∈ qGr (linIdeal fEx) d →
      ∃ c : K2, ψ y = Polynomial.C c * Polynomial.X ^ d := by
    rintro d _ ⟨p, hp, rfl⟩
    change ∃ c : K2, ψ0 p = Polynomial.C c * Polynomial.X ^ d
    rw [SetLike.mem_coe, MvPolynomial.mem_homogeneousSubmodule] at hp
    induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add p₁ p₂ _ _ ih₁ ih₂ =>
      obtain ⟨c₁, hc₁⟩ := ih₁
      obtain ⟨c₂, hc₂⟩ := ih₂
      exact ⟨c₁ + c₂, by simp [map_add, hc₁, hc₂, add_mul]⟩
    | monomial m a hm =>
      have hdeg : m 0 + m 1 + m 2 = d := by
        have : ∑ i : Fin 3, m i = d := by
          change (Finsupp.linearCombination ℕ 1) m = d at hm
          rw [← hm, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
          simp
        simpa [Fin.sum_univ_three, add_assoc] using this
      have hψm : ψ0 (MvPolynomial.monomial m a) =
          Polynomial.C (ψA a) * ∏ i : Fin 3, (if i = 0 then Polynomial.X else 0) ^ m i := by
        dsimp only [ψ0]
        rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        rfl
      rw [hψm, Fin.prod_univ_three]
      by_cases hm1 : m 1 = 0
      · by_cases hm2 : m 2 = 0
        · have hm0 : m 0 = d := by omega
          exact ⟨ψA a, by simp [hm1, hm2, hm0]⟩
        · exact ⟨0, by simp [hm2]⟩
      · exact ⟨0, by simp [hm1]⟩
  let P : HomogeneousIdeal (qGr (linIdeal fEx)) :=
    { __ := RingHom.ker ψ
      is_homogeneous' := fun d z hz => by
        classical
        rw [RingHom.mem_ker] at hz ⊢
        obtain ⟨c, hc⟩ := hψ_hom d _ (DirectSum.decompose (qGr (linIdeal fEx)) z d).2
        have hsum : z = ∑ i ∈ (DirectSum.decompose (qGr (linIdeal fEx)) z).support,
            (DirectSum.decompose (qGr (linIdeal fEx)) z i : S2) :=
          (DirectSum.sum_support_decompose (qGr (linIdeal fEx)) z).symm
        have hcoeff : (ψ z).coeff d = c := by
          conv_lhs => rw [hsum, map_sum, Polynomial.finset_sum_coeff]
          have hterm : ∀ i ∈ (DirectSum.decompose (qGr (linIdeal fEx)) z).support,
              (ψ (DirectSum.decompose (qGr (linIdeal fEx)) z i : S2)).coeff d =
                if i = d then c else 0 := by
            intro i _
            split_ifs with hid
            · subst hid; simp [hc]
            · obtain ⟨ci, hci⟩ := hψ_hom i _ (DirectSum.decompose (qGr (linIdeal fEx)) z i).2
              simp [hci, Polynomial.coeff_C_mul_X_pow, Ne.symm hid]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          split_ifs with hmem
          · rfl
          · have hz0 : (DirectSum.decompose (qGr (linIdeal fEx)) z d : S2) = 0 := by
              rw [DFinsupp.notMem_support_iff.mp hmem, ZeroMemClass.coe_zero]
            rw [hz0, map_zero] at hc
            have hc0 : 0 = c := by
              have := congr_arg (fun p : Polynomial K2 => p.coeff d) hc
              simpa [Polynomial.coeff_C_mul_X_pow] using this
            exact hc0
        rw [hz, Polynomial.coeff_zero] at hcoeff
        rw [hc, ← hcoeff, map_zero, zero_mul] }
  have hP_prime : P.toIdeal.IsPrime := RingHom.ker_isPrime ψ
  have hP_rel : ¬ HomogeneousIdeal.irrelevant (qGr (linIdeal fEx)) ≤ P := by
    intro hle
    have hx0 : q2 (MvPolynomial.X 0) ∈ HomogeneousIdeal.irrelevant (qGr (linIdeal fEx)) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff]
      have hmem : q2 (MvPolynomial.X 0) ∈ qGr (linIdeal fEx) 1 :=
        q2_mem _ (MvPolynomial.isHomogeneous_X A2 0)
      rw [GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne (qGr (linIdeal fEx)) hmem (by decide)]
    have hx0P := hle hx0
    change ψ (q2 (MvPolynomial.X 0)) = 0 at hx0P
    have hx0_val : ψ (q2 (MvPolynomial.X 0)) = Polynomial.X := by
      change ψ0 (MvPolynomial.X 0) = Polynomial.X
      dsimp only [ψ0]
      rw [MvPolynomial.eval₂Hom_X', if_pos rfl]
    rw [hx0_val] at hx0P
    exact Polynomial.X_ne_zero hx0P
  exact ⟨⟨P, hP_prime, hP_rel⟩⟩

def globalSection_abs {A S : Type} [CommRing A] [CommRing S] [Algebra A S]
    (ℬ : ℕ → Submodule A S) [GradedAlgebra ℬ]
    (x₀ x₁ x₂ u₀ u₁ u₂ : S)
    (hx₀ : x₀ ∈ ℬ 1) (hx₁ : x₁ ∈ ℬ 1) (hx₂ : x₂ ∈ ℬ 1)
    (hu₀ : u₀ ∈ ℬ 1) (hu₁ : u₁ ∈ ℬ 1) (hu₂ : u₂ ∈ ℬ 1)
    (hcover : ∀ p : ProjectiveSpectrum ℬ,
      x₀ ∉ p.asHomogeneousIdeal ∨ x₁ ∉ p.asHomogeneousIdeal ∨ x₂ ∉ p.asHomogeneousIdeal)
    (h01 : x₁ * u₁ = x₀ * u₂) (h12 : x₂ * u₂ = x₁ * u₀) (h20 : x₀ * u₀ = x₂ * u₁) :
    Γ(Proj ℬ, ⊤) := by
  classical
  refine ⟨fun p => ?_, ?_⟩
  · exact if h0 : x₀ ∉ p.1.asHomogeneousIdeal then
      HomogeneousLocalization.mk ⟨1, ⟨u₁, hu₁⟩, ⟨x₀, hx₀⟩, h0⟩
    else if h1 : x₁ ∉ p.1.asHomogeneousIdeal then
      HomogeneousLocalization.mk ⟨1, ⟨u₂, hu₂⟩, ⟨x₁, hx₁⟩, h1⟩
    else
      have h2 : x₂ ∉ p.1.asHomogeneousIdeal := (hcover p.1).resolve_left h0 |>.resolve_left h1
      HomogeneousLocalization.mk ⟨1, ⟨u₀, hu₀⟩, ⟨x₂, hx₂⟩, h2⟩
  · have hl_mk_eq : ∀ {q : ProjectiveSpectrum ℬ} {a b c d : S}
        (ha : a ∈ ℬ 1) (hb : b ∈ ℬ 1) (hc : c ∈ ℬ 1) (hd : d ∈ ℬ 1)
        (hb' : b ∉ q.asHomogeneousIdeal) (hd' : d ∉ q.asHomogeneousIdeal),
        d * a = b * c →
        (HomogeneousLocalization.mk ⟨1, ⟨a, ha⟩, ⟨b, hb⟩, hb'⟩ :
            HomogeneousLocalization.AtPrime ℬ q.asHomogeneousIdeal.toIdeal) =
          HomogeneousLocalization.mk ⟨1, ⟨c, hc⟩, ⟨d, hd⟩, hd'⟩ := by
      intro q a b c d ha hb hc hd hb' hd' heq
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      exact heq
    rintro ⟨x, _⟩
    rcases hcover x with h0 | h1 | h2
    · refine ⟨ProjectiveSpectrum.basicOpen ℬ x₀, h0, le_top.hom,
        1, ⟨u₁, hu₁⟩, ⟨x₀, hx₀⟩, fun y => y.2, fun y => ?_⟩
      exact dif_pos y.2
    · refine ⟨ProjectiveSpectrum.basicOpen ℬ x₁, h1, le_top.hom,
        1, ⟨u₂, hu₂⟩, ⟨x₁, hx₁⟩, fun y => y.2, fun y => ?_⟩
      change (if h0 : x₀ ∉ y.1.asHomogeneousIdeal then
          HomogeneousLocalization.mk ⟨1, ⟨u₁, hu₁⟩, ⟨x₀, hx₀⟩, h0⟩
        else if h1 : x₁ ∉ y.1.asHomogeneousIdeal then
          HomogeneousLocalization.mk ⟨1, ⟨u₂, hu₂⟩, ⟨x₁, hx₁⟩, h1⟩
        else
          HomogeneousLocalization.mk ⟨1, ⟨u₀, hu₀⟩, ⟨x₂, hx₂⟩,
            (hcover y.1).resolve_left h0 |>.resolve_left h1⟩) =
        HomogeneousLocalization.mk ⟨1, ⟨u₂, hu₂⟩, ⟨x₁, hx₁⟩, y.2⟩
      by_cases hy0 : x₀ ∉ y.1.asHomogeneousIdeal
      · rw [dif_pos hy0]
        exact hl_mk_eq hu₁ hx₀ hu₂ hx₁ hy0 y.2 h01
      · have hy1 : x₁ ∉ y.1.asHomogeneousIdeal := y.2
        rw [dif_neg hy0, dif_pos hy1]
    · refine ⟨ProjectiveSpectrum.basicOpen ℬ x₂, h2, le_top.hom,
        1, ⟨u₀, hu₀⟩, ⟨x₂, hx₂⟩, fun y => y.2, fun y => ?_⟩
      change (if h0 : x₀ ∉ y.1.asHomogeneousIdeal then
          HomogeneousLocalization.mk ⟨1, ⟨u₁, hu₁⟩, ⟨x₀, hx₀⟩, h0⟩
        else if h1 : x₁ ∉ y.1.asHomogeneousIdeal then
          HomogeneousLocalization.mk ⟨1, ⟨u₂, hu₂⟩, ⟨x₁, hx₁⟩, h1⟩
        else
          HomogeneousLocalization.mk ⟨1, ⟨u₀, hu₀⟩, ⟨x₂, hx₂⟩,
            (hcover y.1).resolve_left h0 |>.resolve_left h1⟩) =
        HomogeneousLocalization.mk ⟨1, ⟨u₀, hu₀⟩, ⟨x₂, hx₂⟩, y.2⟩
      by_cases hy0 : x₀ ∉ y.1.asHomogeneousIdeal
      · rw [dif_pos hy0]
        exact hl_mk_eq hu₁ hx₀ hu₀ hx₂ hy0 y.2 h20.symm
      · by_cases hy1 : x₁ ∉ y.1.asHomogeneousIdeal
        · rw [dif_neg hy0, dif_pos hy1]
          exact hl_mk_eq hu₂ hx₁ hu₀ hx₂ hy1 y.2 h12
        · rw [dif_neg hy0, dif_neg hy1]

lemma globalSection_abs_apply {A S : Type} [CommRing A] [CommRing S] [Algebra A S]
    (ℬ : ℕ → Submodule A S) [GradedAlgebra ℬ]
    (x₀ x₁ x₂ u₀ u₁ u₂ : S)
    (hx₀ : x₀ ∈ ℬ 1) (hx₁ : x₁ ∈ ℬ 1) (hx₂ : x₂ ∈ ℬ 1)
    (hu₀ : u₀ ∈ ℬ 1) (hu₁ : u₁ ∈ ℬ 1) (hu₂ : u₂ ∈ ℬ 1)
    (hcover : ∀ p : ProjectiveSpectrum ℬ,
      x₀ ∉ p.asHomogeneousIdeal ∨ x₁ ∉ p.asHomogeneousIdeal ∨ x₂ ∉ p.asHomogeneousIdeal)
    (h01 : x₁ * u₁ = x₀ * u₂) (h12 : x₂ * u₂ = x₁ * u₀) (h20 : x₀ * u₀ = x₂ * u₁)
    (p : ProjectiveSpectrum ℬ) (hp : x₀ ∉ p.asHomogeneousIdeal) :
    (globalSection_abs ℬ x₀ x₁ x₂ u₀ u₁ u₂ hx₀ hx₁ hx₂ hu₀ hu₁ hu₂ hcover h01 h12 h20).1
        ⟨p, trivial⟩ =
      HomogeneousLocalization.mk ⟨1, ⟨u₁, hu₁⟩, ⟨x₀, hx₀⟩, hp⟩ := by
  dsimp [globalSection_abs]
  exact dif_pos hp

def globalSectionEx : Γ(X fEx hfEx, ⊤) :=
  letI := linGradedAlgebra fEx hfEx
  globalSection_abs (qGr (linIdeal fEx))
    (q2 (MvPolynomial.X 0)) (q2 (MvPolynomial.X 1)) (q2 (MvPolynomial.X 2))
    (q2 (MvPolynomial.C u2 * MvPolynomial.X 0))
    (q2 (MvPolynomial.C u2 * MvPolynomial.X 1))
    (q2 (MvPolynomial.C u2 * MvPolynomial.X 2))
    (q2_mem _ (MvPolynomial.isHomogeneous_X A2 0))
    (q2_mem _ (MvPolynomial.isHomogeneous_X A2 1))
    (q2_mem _ (MvPolynomial.isHomogeneous_X A2 2))
    (q2_mem _ (MvPolynomial.isHomogeneous_C_mul_X u2 0))
    (q2_mem _ (MvPolynomial.isHomogeneous_C_mul_X u2 1))
    (q2_mem _ (MvPolynomial.isHomogeneous_C_mul_X u2 2))
    exists_X_notMem rel_01 rel_12 rel_20

lemma res_globalSectionsMap_abs {A S : Type} [CommRing A] [CommRing S] [Algebra A S]
    (ℬ : ℕ → Submodule A S) [GradedAlgebra ℬ] (g : S) (hg : g ∈ ℬ 1) (a : A) :
    ((Proj.basicOpen ℬ g).ι.appTop ≫ (Proj.basicOpen ℬ g).topIso.hom)
        (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
          (Proj.toSpecZero ℬ ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (ℬ 0)))).appTop).hom a) =
      Proj.awayToSection ℬ g
        (HomogeneousLocalization.fromZeroRingHom ℬ _ (algebraMap A (ℬ 0) a)) := by
  let U : (Proj ℬ).Opens := Proj.basicOpen ℬ g
  let toSpecP : Proj ℬ ⟶ Spec (CommRingCat.of A) :=
    Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (algebraMap A (ℬ 0)))
  have hdiag : Proj.basicOpenToSpec ℬ g ≫
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom ℬ _)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (ℬ 0))) =
      U.ι ≫ toSpecP := by
    dsimp only [toSpecP]
    have h1 : Proj.basicOpenToSpec ℬ g ≫ Proj.awayι ℬ g hg Nat.one_pos = U.ι := by
      rw [← Proj.basicOpenIsoSpec_hom ℬ g hg Nat.one_pos, Proj.awayι, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, ← Proj.awayι_toSpecZero _ _ hg Nat.one_pos, ← Category.assoc, h1,
      Category.assoc]
  have hcomp := congr_arg (fun m => (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      Scheme.Hom.appTop m ≫ U.topIso.hom) hdiag
  have hbot : (Proj.basicOpenToSpec ℬ g).appTop =
      (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection ℬ g ≫ U.topIso.inv := by
    rw [Proj.basicOpenToSpec, Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop,
      Scheme.ΓSpecIso_naturality_assoc]
  have hL : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (Proj.basicOpenToSpec ℬ g ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom ℬ _)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (ℬ 0)))).appTop ≫
      U.topIso.hom =
      CommRingCat.ofHom (algebraMap A (ℬ 0)) ≫
        CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom ℬ _) ≫
        Proj.awayToSection ℬ g := by
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Category.assoc, Category.assoc, hbot]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc,
      Iso.inv_hom_id_assoc]
  have hR : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (U.ι ≫ toSpecP).appTop ≫ U.topIso.hom =
      CommRingCat.ofHom (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        toSpecP.appTop).hom) ≫ U.ι.appTop ≫ U.topIso.hom := by
    rw [Scheme.Hom.comp_appTop, Category.assoc]
    rfl
  exact (congr_arg (fun m => m.hom a) (hL.symm.trans (hcomp.trans hR))).symm

lemma mem_away_eq_abs {A S : Type} [CommRing A] [CommRing S] [Algebra A S]
    (ℬ : ℕ → Submodule A S) [GradedAlgebra ℬ] (g num : S) (hg : g ∈ ℬ 1) (hnum : num ∈ ℬ 1)
    (a : A) (s : Γ(Proj ℬ, ⊤))
    (hs : ∀ (p : ProjectiveSpectrum ℬ) (hp : g ∉ p.asHomogeneousIdeal),
      s.1 ⟨p, trivial⟩ = HomogeneousLocalization.mk ⟨1, ⟨num, hnum⟩, ⟨g, hg⟩, hp⟩)
    (ha : ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (Proj.toSpecZero ℬ ≫
          Spec.map (CommRingCat.ofHom (algebraMap A (ℬ 0)))).appTop).hom a = s) :
    ∃ M : ℕ, g ^ M * (num - algebraMap A S a * g) = 0 := by
  let U : (Proj ℬ).Opens := Proj.basicOpen ℬ g
  let sAway : HomogeneousLocalization.Away ℬ g :=
    HomogeneousLocalization.mk ⟨1, ⟨num, hnum⟩, ⟨g, hg⟩, ⟨1, pow_one g⟩⟩
  have hres_s : (U.ι.appTop ≫ U.topIso.hom) s = Proj.awayToSection ℬ g sAway := by
    apply Subtype.ext
    funext ⟨p, hp⟩
    change s.1 ⟨p, trivial⟩ = _
    rw [hs p hp]
    rfl
  have hres_a := res_globalSectionsMap_abs ℬ g hg a
  have h_away_eq : HomogeneousLocalization.fromZeroRingHom ℬ _ (algebraMap A (ℬ 0) a) = sAway := by
    haveI : IsIso (Proj.awayToSection ℬ g) :=
      (Proj.basicOpenIsoAway ℬ g hg Nat.one_pos).isIso_hom
    apply (ConcreteCategory.bijective_of_isIso (Proj.awayToSection ℬ g)).1
    calc Proj.awayToSection ℬ g
            (HomogeneousLocalization.fromZeroRingHom ℬ _ (algebraMap A (ℬ 0) a))
        = (U.ι.appTop ≫ U.topIso.hom)
            (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
              (Proj.toSpecZero ℬ ≫
                Spec.map (CommRingCat.ofHom (algebraMap A (ℬ 0)))).appTop).hom a) :=
          hres_a.symm
      _ = (U.ι.appTop ≫ U.topIso.hom) s := by rw [ha]
      _ = Proj.awayToSection ℬ g sAway := hres_s
  have h_val : Localization.mk (algebraMap A (ℬ 0) a : S) (1 : Submonoid.powers g) =
      Localization.mk num (⟨g, ⟨1, pow_one g⟩⟩ : Submonoid.powers g) :=
    congr_arg HomogeneousLocalization.val h_away_eq
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h_val
  obtain ⟨⟨c, hc⟩, h_eq⟩ := h_val
  obtain ⟨M, rfl⟩ := hc
  dsimp only [Submonoid.coe_one, OneMemClass.coe_one] at h_eq
  have halg : (algebraMap A (ℬ 0) a : S) = algebraMap A S a := by
    have h1 : ((1 : ℬ 0) : S) = 1 := rfl
    rw [Algebra.algebraMap_eq_smul_one, SetLike.val_smul, h1, Algebra.smul_def, mul_one]
  rw [halg, one_mul] at h_eq
  refine ⟨M, ?_⟩
  rw [mul_sub, sub_eq_zero, mul_comm (algebraMap A S a) g]
  exact h_eq.symm

lemma mem_linIdeal_of_away_eq (a : A2)
    (ha : globalSectionsMap fEx hfEx a = globalSectionEx) :
    ∃ M : ℕ, MvPolynomial.X 0 ^ M *
      (MvPolynomial.C u2 * MvPolynomial.X 1 - MvPolynomial.C a * MvPolynomial.X 0) ∈
      linIdeal fEx := by
  letI := linGradedAlgebra fEx hfEx
  obtain ⟨M, h_eq⟩ := mem_away_eq_abs (qGr (linIdeal fEx)) (q2 (MvPolynomial.X 0))
    (q2 (MvPolynomial.C u2 * MvPolynomial.X 1))
    (q2_mem _ (MvPolynomial.isHomogeneous_X A2 0))
    (q2_mem _ (MvPolynomial.isHomogeneous_C_mul_X u2 1))
    a globalSectionEx
    (fun p hp => globalSection_abs_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hp)
    ha
  refine ⟨M, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, map_sub, map_mul, map_mul]
  exact h_eq

abbrev R3 : Type := AddMonoidAlgebra K2 (ZMod 3)

def t3 : R3 := AddMonoidAlgebra.single (1 : ZMod 3) (1 : K2)

lemma t3_pow_three : t3 ^ 3 = 1 := by
  have h2 : t3 ^ 2 = AddMonoidAlgebra.single (2 : ZMod 3) (1 : K2) := by
    rw [t3, pow_two, AddMonoidAlgebra.single_mul_single, one_mul]
    rfl
  rw [pow_succ, h2, t3, AddMonoidAlgebra.single_mul_single, one_mul]
  have hsum : (2 : ZMod 3) + 1 = 0 := by decide
  rw [hsum]
  rfl

noncomputable def φA : A2 →+* Polynomial R3 :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap K2 R3)) fun i =>
    if i = 0 then Polynomial.C t3 * Polynomial.X else Polynomial.X

lemma φA_coeff_zero (p : A2) : (φA p).coeff 0 = algebraMap K2 R3 (p.coeff 0) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [φA, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coeff_C_zero,
      MvPolynomial.coeff_C, if_pos rfl]
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, map_add, hp, hq]
  | mul_X p j _ =>
    have hcoeff0 : (p * MvPolynomial.X j).coeff 0 = 0 := by
      rw [MvPolynomial.coeff_mul_X', if_neg (by simp)]
    rw [hcoeff0, map_zero, map_mul, φA, MvPolynomial.eval₂Hom_X']
    fin_cases j <;> dsimp
    · change (φA p * (Polynomial.C t3 * Polynomial.X)).coeff 0 = 0
      rw [show φA p * (Polynomial.C t3 * Polynomial.X) =
          (φA p * Polynomial.C t3) * Polynomial.X by ring, Polynomial.coeff_mul_X_zero]
    · change (φA p * Polynomial.X).coeff 0 = 0
      rw [Polynomial.coeff_mul_X_zero]

lemma φA_coeff_one (p : A2) :
    (φA p).coeff 1 =
      algebraMap K2 R3 (p.coeff (Finsupp.single 0 1)) * t3 +
      algebraMap K2 R3 (p.coeff (Finsupp.single 1 1)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [φA, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coeff_C_ne_zero (by decide)]
    have h0 : (MvPolynomial.C c : A2).coeff (Finsupp.single 0 1) = 0 := by
      rw [MvPolynomial.coeff_C, if_neg]
      intro h
      have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h
      simp at this
    have h1 : (MvPolynomial.C c : A2).coeff (Finsupp.single 1 1) = 0 := by
      rw [MvPolynomial.coeff_C, if_neg]
      intro h
      have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h
      simp at this
    rw [h0, h1, map_zero, zero_mul, zero_add]
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
      map_add, map_add, add_mul, hp, hq]
    ring
  | mul_X p j _ =>
    rw [map_mul, φA, MvPolynomial.eval₂Hom_X']
    fin_cases j <;> dsimp
    · change (φA p * (Polynomial.C t3 * Polynomial.X)).coeff 1 = _
      rw [show φA p * (Polynomial.C t3 * Polynomial.X) = Polynomial.C t3 * (φA p * Polynomial.X) by ring,
        Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, φA_coeff_zero]
      have h00 : (p * MvPolynomial.X 0).coeff (Finsupp.single 0 1) = p.coeff 0 := by
        rw [MvPolynomial.coeff_mul_X', if_pos (by simp), tsub_self]
      have h01 : (p * MvPolynomial.X 0).coeff (Finsupp.single 1 1) = 0 := by
        rw [MvPolynomial.coeff_mul_X', if_neg (by simp)]
      have hsingle0 : ∀ c : K2, AddMonoidAlgebra.single (0 : ZMod 3) c = algebraMap K2 R3 c :=
        fun _ => rfl
      rw [h00, h01, hsingle0, hsingle0, map_zero, add_zero, mul_comm]
    · change (φA p * Polynomial.X).coeff 1 = _
      rw [Polynomial.coeff_mul_X, φA_coeff_zero]
      have h10 : (p * MvPolynomial.X 1).coeff (Finsupp.single 0 1) = 0 := by
        rw [MvPolynomial.coeff_mul_X', if_neg (by simp)]
      have h11 : (p * MvPolynomial.X 1).coeff (Finsupp.single 1 1) = p.coeff 0 := by
        rw [MvPolynomial.coeff_mul_X', if_pos (by simp), tsub_self]
      have hsingle0 : ∀ c : K2, AddMonoidAlgebra.single (0 : ZMod 3) c = algebraMap K2 R3 c :=
        fun _ => rfl
      rw [h10, h11, hsingle0, hsingle0, map_zero, zero_mul, zero_add]

noncomputable def φEx : MvPolynomial (Fin 3) A2 →+* Polynomial R3 :=
  MvPolynomial.eval₂Hom φA fun i =>
    match i with
    | 0 => 1
    | 1 => Polynomial.C t3
    | 2 => Polynomial.C (t3 ^ 2)

lemma φEx_ker : linIdeal fEx ≤ RingHom.ker φEx := by
  rw [linIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]
  fin_cases i
  · simp only [fEx, map_sub, map_mul, φEx, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      φA, u2, v2, ↓reduceIte, if_neg (by decide : (1 : Fin 2) ≠ 0)]
    ring
  · simp only [fEx, map_sub, map_mul, φEx, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      φA, u2, v2, ↓reduceIte, if_neg (by decide : (1 : Fin 2) ≠ 0)]
    rw [mul_comm (Polynomial.C t3) Polynomial.X, mul_assoc, ← map_mul, ← pow_two, sub_self]
  · simp only [fEx, map_sub, map_mul, φEx, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      φA, u2, v2, ↓reduceIte, if_neg (by decide : (1 : Fin 2) ≠ 0)]
    rw [mul_comm (Polynomial.C t3) Polynomial.X, mul_assoc, ← map_mul, ← pow_succ',
      t3_pow_three, map_one, sub_self]

lemma no_witness_in_linIdeal (a : A2) (M : ℕ)
    (hmem : MvPolynomial.X 0 ^ M *
      (MvPolynomial.C u2 * MvPolynomial.X 1 - MvPolynomial.C a * MvPolynomial.X 0) ∈
      linIdeal fEx) : False := by
  have hφ_zero := φEx_ker hmem
  rw [RingHom.mem_ker, map_mul, map_pow, map_sub, map_mul, map_mul] at hφ_zero
  have hφ0 : φEx (MvPolynomial.X 0) = 1 := MvPolynomial.eval₂Hom_X' _ _ 0
  have hφ1 : φEx (MvPolynomial.X 1) = Polynomial.C t3 := MvPolynomial.eval₂Hom_X' _ _ 1
  have hφu : φEx (MvPolynomial.C u2) = Polynomial.C t3 * Polynomial.X := by
    rw [φEx, MvPolynomial.eval₂Hom_C, φA, u2, MvPolynomial.eval₂Hom_X', if_pos rfl]
  have hφa : φEx (MvPolynomial.C a) = φA a := MvPolynomial.eval₂Hom_C _ _ a
  rw [hφ0, one_pow, one_mul, hφu, hφ1, hφa, mul_one] at hφ_zero
  have hcoeff1 := congr_arg (fun p : Polynomial R3 => p.coeff 1) hφ_zero
  rw [Polynomial.coeff_zero, Polynomial.coeff_sub] at hcoeff1
  have hlhs : ((Polynomial.C t3 * Polynomial.X) * Polynomial.C t3).coeff 1 = t3 ^ 2 := by
    rw [mul_right_comm, ← map_mul, ← pow_two, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_one, mul_one]
  rw [hlhs, φA_coeff_one, sub_eq_zero] at hcoeff1
  have hev := congr_arg (fun r : R3 => r.coeff (2 : ZMod 3)) hcoeff1
  have ht2_at2 : (t3 ^ 2).coeff (2 : ZMod 3) = (1 : K2) := by
    have h2 : t3 ^ 2 = AddMonoidAlgebra.single (2 : ZMod 3) (1 : K2) := by
      rw [t3, pow_two, AddMonoidAlgebra.single_mul_single, one_mul]
      rfl
    rw [h2, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl]
  have hrhs_at2 : (algebraMap K2 R3 (a.coeff (Finsupp.single 0 1)) * t3 +
      algebraMap K2 R3 (a.coeff (Finsupp.single 1 1))).coeff (2 : ZMod 3) = (0 : K2) := by
    have hmap : ∀ c : K2, algebraMap K2 R3 c = AddMonoidAlgebra.single (0 : ZMod 3) c := fun _ => rfl
    have ht1 : algebraMap K2 R3 (a.coeff (Finsupp.single 0 1)) * t3 =
        AddMonoidAlgebra.single (1 : ZMod 3) (a.coeff (Finsupp.single 0 1)) := by
      rw [hmap, t3, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    have ht0 : algebraMap K2 R3 (a.coeff (Finsupp.single 1 1)) =
        AddMonoidAlgebra.single (0 : ZMod 3) (a.coeff (Finsupp.single 1 1)) := hmap _
    rw [ht1, ht0, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finsupp.single_apply,
      Finsupp.single_apply, if_neg (by decide), if_neg (by decide), zero_add]
  rw [ht2_at2, hrhs_at2] at hev
  exact one_ne_zero hev

lemma not_surjective_ex : ¬ Function.Surjective (globalSectionsMap fEx hfEx) := by
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj globalSectionEx
  obtain ⟨M, hmem⟩ := mem_linIdeal_of_away_eq a ha
  exact no_witness_in_linIdeal a M hmem

end

end OMA.P_mo_243634

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243634.main) := by
  intro h
  exact OMA.P_mo_243634.not_surjective_ex
    (h 2 OMA.P_mo_243634.A2 2 3 OMA.P_mo_243634.fEx OMA.P_mo_243634.hfEx
      OMA.P_mo_243634.nonempty_X_ex)
