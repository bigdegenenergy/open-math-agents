import OMAStatements.S_mo_361856

open OMA.S_mo_361856

namespace OMA.P_mo_361856

open Finsupp Finset.HasAntidiagonal
open scoped BigOperators Topology

private lemma coeffWeight_nonneg {σ : Type*} {r : ℝ} (hr : 0 ≤ r)
    (f : MvPowerSeries σ ℂ) (a : σ →₀ ℕ) : 0 ≤ coeffWeight r f a :=
  mul_nonneg (norm_nonneg _) (pow_nonneg hr _)

private lemma coeffWeight_mono {σ : Type*} {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (f : MvPowerSeries σ ℂ) (a : σ →₀ ℕ) : coeffWeight r f a ≤ coeffWeight s f a :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs _) (norm_nonneg _)

private lemma summable_coeffWeight_mono {σ : Type*} {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    {f : MvPowerSeries σ ℂ} (h : Summable (coeffWeight s f)) : Summable (coeffWeight r f) :=
  h.of_nonneg_of_le (coeffWeight_nonneg hr f) (coeffWeight_mono hr hrs f)

private lemma coeffWeight_mul_le {σ : Type*} [DecidableEq σ] {r : ℝ} (hr : 0 ≤ r)
    (f g : MvPowerSeries σ ℂ) (a : σ →₀ ℕ) :
    coeffWeight r (f * g) a ≤
      ∑ ij ∈ antidiagonal a, coeffWeight r f ij.1 * coeffWeight r g ij.2 := by
  calc
    coeffWeight r (f * g) a ≤
        (∑ ij ∈ antidiagonal a, ‖MvPowerSeries.coeff ij.1 f * MvPowerSeries.coeff ij.2 g‖) *
          r ^ degree a := by
      unfold coeffWeight
      rw [MvPowerSeries.coeff_mul]
      exact mul_le_mul_of_nonneg_right (norm_sum_le ..) (pow_nonneg hr _)
    _ = ∑ ij ∈ antidiagonal a, coeffWeight r f ij.1 * coeffWeight r g ij.2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      have deq : degree a = degree ij.1 + degree ij.2 := by
        rw [← (mem_antidiagonal.mp hij), map_add]
      simp only [norm_mul, coeffWeight, deq, pow_add]
      ring

private lemma finite_degree_le {σ : Type*} [Finite σ] (N : ℕ) :
    {a : σ →₀ ℕ | degree a ≤ N}.Finite := by
  classical
  haveI : Fintype σ := Fintype.ofFinite σ
  let f : {a : σ →₀ ℕ | degree a ≤ N} → (σ → Fin (N + 1)) := fun a i ↦
    ⟨a.1 i, Nat.lt_succ_of_le (le_trans (Finsupp.le_degree i a.1) a.2)⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun hab i)
  exact Finite.of_injective f hf

private lemma isUnit_of_constantCoeff_ne_zero {σ : Type*} [Finite σ] {f : convergent σ}
    (hf : MvPowerSeries.constantCoeff f.val ≠ 0) : IsUnit f := by
  classical
  have hunit : IsUnit f.val := (MvPowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr hf)
  rcases hunit with ⟨u_ps, hu_ps⟩
  let g : MvPowerSeries σ ℂ := (u_ps⁻¹ : (MvPowerSeries σ ℂ)ˣ).val
  have hfg : f.val * g = 1 := by
    rw [← hu_ps]
    exact Units.mul_inv u_ps
  suffices hg : g ∈ convergent σ by
    exact isUnit_iff_exists_inv.mpr ⟨⟨g, hg⟩, Subtype.ext hfg⟩
  let c : ℂ := MvPowerSeries.constantCoeff f.val
  let u : MvPowerSeries σ ℂ := 1 - MvPowerSeries.C c⁻¹ * f.val
  let h : MvPowerSeries σ ℂ := MvPowerSeries.C c * g
  have hu_mem : u ∈ convergent σ := by
    have hc_mem : MvPowerSeries.C c⁻¹ ∈ convergent σ := (convergent σ).algebraMap_mem c⁻¹
    exact (convergent σ).sub_mem (convergent σ).one_mem ((convergent σ).mul_mem hc_mem f.2)
  have hu0 : MvPowerSeries.constantCoeff u = 0 := by
    simp [u, c, inv_mul_cancel₀ hf]
  have hh_eq : h = 1 + u * h := by
    have h1 : (1 - u) * h = 1 := by
      simp only [u, sub_sub_cancel, h]
      calc
        MvPowerSeries.C c⁻¹ * f.val * (MvPowerSeries.C c * g)
            = MvPowerSeries.C (c⁻¹ * c) * (f.val * g) := by
              rw [map_mul]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hf, map_one, hfg, mul_one]
    have h1' : h - u * h = 1 := by
      simpa [sub_mul, one_mul] using h1
    exact eq_add_of_sub_eq h1'
  have hh0 : MvPowerSeries.coeff 0 h = 1 := by
    have h1 : MvPowerSeries.constantCoeff h = 1 := by
      have := congrArg MvPowerSeries.constantCoeff hh_eq
      simp [hu0] at this
      exact this
    exact h1
  rcases hu_mem with ⟨r₀, hr₀, hsum₀⟩
  let S₀ : ℝ := ∑' a, coeffWeight r₀ u a
  have hS₀_nonneg : 0 ≤ S₀ := tsum_nonneg (coeffWeight_nonneg hr₀.le u)
  let r : ℝ := min r₀ (r₀ / (2 * (S₀ + 1)))
  have hr_pos : 0 < r := lt_min hr₀ (div_pos hr₀ (by positivity))
  have hr_le : r ≤ r₀ := min_le_left _ _
  have hsum_r : Summable (coeffWeight r u) := summable_coeffWeight_mono hr_pos.le hr_le hsum₀
  have hbound_u : ∀ a, coeffWeight r u a ≤ (r / r₀) * coeffWeight r₀ u a := by
    intro a
    by_cases ha : a = 0
    · subst ha
      have hu0' : MvPowerSeries.coeff 0 u = 0 := hu0
      simp [coeffWeight, hu0']
    · have hdeg : 1 ≤ degree a := by
        have hpos : degree a ≠ 0 := by
          intro h0
          apply ha
          ext i
          have hi := Finsupp.le_degree i a
          rw [h0] at hi
          simp [Nat.eq_zero_of_le_zero hi]
        omega
      have hdiv : r / r₀ ≤ 1 := (div_le_one hr₀).mpr hr_le
      have hpow : (r / r₀) ^ degree a ≤ r / r₀ := by
        calc
          (r / r₀) ^ degree a ≤ (r / r₀) ^ 1 := pow_le_pow_of_le_one (div_nonneg hr_pos.le hr₀.le) hdiv hdeg
          _ = r / r₀ := pow_one _
      have hr_pow : r ^ degree a = (r / r₀) ^ degree a * r₀ ^ degree a := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hr₀.ne')]
      unfold coeffWeight
      rw [hr_pow]
      calc
        ‖MvPowerSeries.coeff a u‖ * ((r / r₀) ^ degree a * r₀ ^ degree a)
            = (r / r₀) ^ degree a * (‖MvPowerSeries.coeff a u‖ * r₀ ^ degree a) := by ring
        _ ≤ (r / r₀) * (‖MvPowerSeries.coeff a u‖ * r₀ ^ degree a) := by
          exact mul_le_mul_of_nonneg_right hpow (mul_nonneg (norm_nonneg _) (pow_nonneg hr₀.le _))
  have htsum_u : ∑' a, coeffWeight r u a ≤ 1 / 2 := by
    have hle1 : ∑' a, coeffWeight r u a ≤ ∑' a, (r / r₀) * coeffWeight r₀ u a :=
      hsum_r.tsum_le_tsum hbound_u (hsum₀.mul_left (r / r₀))
    rw [tsum_mul_left] at hle1
    have hr_le2 : r ≤ r₀ / (2 * (S₀ + 1)) := min_le_right _ _
    have hdiv2 : r / r₀ ≤ 1 / (2 * (S₀ + 1)) := by
      rw [div_le_iff₀ hr₀]
      calc
        r ≤ r₀ / (2 * (S₀ + 1)) := hr_le2
        _ = 1 / (2 * (S₀ + 1)) * r₀ := by ring
    calc
      ∑' a, coeffWeight r u a ≤ (r / r₀) * S₀ := hle1
      _ ≤ (1 / (2 * (S₀ + 1))) * S₀ := mul_le_mul_of_nonneg_right hdiv2 hS₀_nonneg
      _ ≤ 1 / 2 := by
        have hpos : 0 < 2 * (S₀ + 1) := by positivity
        rw [one_div_mul_eq_div, div_le_iff₀ hpos]
        linarith
  have hsum_h : Summable (coeffWeight r h) := by
    refine summable_of_sum_le (c := 2) (coeffWeight_nonneg hr_pos.le h) ?_
    intro F
    let N : ℕ := F.sup degree
    let D : Finset (σ →₀ ℕ) := (finite_degree_le (σ := σ) N).toFinset
    have hFD : F ⊆ D := by
      intro a ha
      rw [Set.Finite.mem_toFinset]
      exact Finset.le_sup (f := degree) ha
    have h0D : (0 : σ →₀ ℕ) ∈ D := by
      rw [Set.Finite.mem_toFinset]
      simp
    have hA_le : ∑ a ∈ D, coeffWeight r h a ≤ 2 := by
      let A := ∑ a ∈ D, coeffWeight r h a
      have h1 : A ≤ 1 + ∑ a ∈ D, ∑ ij ∈ antidiagonal a, coeffWeight r u ij.1 * coeffWeight r h ij.2 := by
        have hterm : ∀ a ∈ D, coeffWeight r h a ≤
            (if a = 0 then (1 : ℝ) else 0) +
              ∑ ij ∈ antidiagonal a, coeffWeight r u ij.1 * coeffWeight r h ij.2 := by
          intro a _
          by_cases ha : a = 0
          · subst ha
            have h0_eq : coeffWeight r h 0 = 1 := by
              simp [coeffWeight, hh0]
            rw [h0_eq, if_pos rfl]
            have hnn : 0 ≤ ∑ ij ∈ antidiagonal (0 : σ →₀ ℕ), coeffWeight r u ij.1 * coeffWeight r h ij.2 :=
              Finset.sum_nonneg fun ij _ ↦ mul_nonneg (coeffWeight_nonneg hr_pos.le u _) (coeffWeight_nonneg hr_pos.le h _)
            linarith
          · rw [if_neg ha, zero_add]
            have ha_eq : MvPowerSeries.coeff a h = MvPowerSeries.coeff a (u * h) := by
              conv_lhs => rw [hh_eq]
              simp [MvPowerSeries.coeff_one, ha]
            have hcw : coeffWeight r h a = coeffWeight r (u * h) a := by
              simp [coeffWeight, ha_eq]
            rw [hcw]
            exact coeffWeight_mul_le hr_pos.le u h a
        calc
          A ≤ ∑ a ∈ D, ((if a = 0 then (1 : ℝ) else 0) +
                ∑ ij ∈ antidiagonal a, coeffWeight r u ij.1 * coeffWeight r h ij.2) :=
            Finset.sum_le_sum hterm
          _ = (∑ a ∈ D, if a = 0 then (1 : ℝ) else 0) +
                ∑ a ∈ D, ∑ ij ∈ antidiagonal a, coeffWeight r u ij.1 * coeffWeight r h ij.2 :=
            Finset.sum_add_distrib
          _ = 1 + ∑ a ∈ D, ∑ ij ∈ antidiagonal a, coeffWeight r u ij.1 * coeffWeight r h ij.2 := by
            simp [h0D]
      have h2 : ∑ a ∈ D, ∑ ij ∈ antidiagonal a, coeffWeight r u ij.1 * coeffWeight r h ij.2 ≤
          (∑ b ∈ D, coeffWeight r u b) * A := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro ij hij
            rw [Finset.mem_biUnion] at hij
            rcases hij with ⟨a, haD, haij⟩
            rw [mem_antidiagonal] at haij
            rw [Set.Finite.mem_toFinset] at haD
            have hdeg : degree ij.1 + degree ij.2 ≤ N := by
              rw [← map_add, haij]; exact haD
            rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
            exact ⟨le_trans (Nat.le_add_right _ _) hdeg, le_trans (Nat.le_add_left _ _) hdeg⟩
          · intro ij _ _
            exact mul_nonneg (coeffWeight_nonneg hr_pos.le u _) (coeffWeight_nonneg hr_pos.le h _)
        · intro a₁ _ a₂ _ hne
          change Disjoint (antidiagonal a₁) (antidiagonal a₂)
          rw [Finset.disjoint_left]
          intro ij h1 h2
          rw [mem_antidiagonal] at h1 h2
          exact hne (h1.symm.trans h2)
      have h3 : ∑ b ∈ D, coeffWeight r u b ≤ 1 / 2 :=
        le_trans (hsum_r.sum_le_tsum D (fun b _ ↦ coeffWeight_nonneg hr_pos.le u b)) htsum_u
      have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun a _ ↦ coeffWeight_nonneg hr_pos.le h a
      have h4 : (∑ b ∈ D, coeffWeight r u b) * A ≤ (1 / 2) * A :=
        mul_le_mul_of_nonneg_right h3 hA_nonneg
      linarith
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hFD fun a _ _ ↦ coeffWeight_nonneg hr_pos.le h a) hA_le
  have hh_mem : h ∈ convergent σ := ⟨r, hr_pos, hsum_h⟩
  have hg_eq : g = MvPowerSeries.C c⁻¹ * h := by
    have hc : c ≠ 0 := hf
    simp only [h, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  rw [hg_eq]
  exact (convergent σ).mul_mem ((convergent σ).algebraMap_mem c⁻¹) hh_mem

private noncomputable def locToConv : PlaneLocal →ₐ[ℂ] PlaneAnalytic :=
  IsLocalization.liftAlgHom (S := PlaneLocal) (M := origin.primeCompl) (f := polyToConv (Fin 2)) <| by
    intro s
    apply isUnit_of_constantCoeff_ne_zero
    have hs : MvPolynomial.constantCoeff s.1 ≠ 0 := s.2
    change MvPowerSeries.coeff 0 (s.1 : MvPowerSeries (Fin 2) ℂ) ≠ 0
    rw [MvPolynomial.coeff_coe, ← MvPolynomial.constantCoeff_eq]
    exact hs

private lemma locToConv_algebraMap (p : PlanePoly) :
    locToConv (algebraMap PlanePoly PlaneLocal p) = polyToConv (Fin 2) p :=
  IsLocalization.lift_eq _ p

private lemma origin_eq_span_X :
    origin = Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set PlanePoly) := by
  apply le_antisymm
  · intro p hp
    have hp0 : MvPolynomial.constantCoeff p = 0 := hp
    rw [MvPolynomial.as_sum p]
    refine Ideal.sum_mem _ fun a ha ↦ ?_
    by_cases h0 : a = 0
    · subst h0
      have : MvPolynomial.coeff 0 p = 0 := by
        simpa [MvPolynomial.constantCoeff_eq] using hp0
      simp [this]
    · have hne : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
        by_contra h
        push_neg at h
        apply h0
        ext i
        fin_cases i
        · exact h.1
        · exact h.2
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
      rcases hne with h0' | h1'
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0'
        rw [hm, pow_succ]
        have hX0 : MvPolynomial.X (0 : Fin 2) ∈
            Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set PlanePoly) :=
          Ideal.subset_span (by simp)
        convert Ideal.mul_mem_left _
          (MvPolynomial.C (MvPolynomial.coeff a p) * MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ a 1) hX0 using 1
        ring
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h1'
        rw [hm, pow_succ]
        have hX1 : MvPolynomial.X (1 : Fin 2) ∈
            Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set PlanePoly) :=
          Ideal.subset_span (by simp)
        convert Ideal.mul_mem_left _
          (MvPolynomial.C (MvPolynomial.coeff a p) * MvPolynomial.X 0 ^ a 0 * MvPolynomial.X 1 ^ m) hX1 using 1
        ring
  · rw [Ideal.span_le]
    rintro x (rfl | rfl) <;> simp [origin]

private noncomputable def maxAnalytic : Ideal PlaneAnalytic :=
  Ideal.span ({coord 0, coord 1} : Set PlaneAnalytic)

private lemma coeff_eq_zero_of_mem_maxAnalytic_pow {k : ℕ} {h : PlaneAnalytic}
    (hh : h ∈ maxAnalytic ^ k) :
    ∀ a : Fin 2 →₀ ℕ, degree a < k → MvPowerSeries.coeff a h.val = 0 := by
  induction k generalizing h with
  | zero =>
    intro a ha
    omega
  | succ k ih =>
    rw [pow_succ'] at hh
    refine Submodule.mul_induction_on hh ?_ ?_
    · intro x hx y hy a ha
      have hx0 : MvPowerSeries.constantCoeff x.val = 0 := by
        rw [maxAnalytic, Ideal.mem_span_pair] at hx
        rcases hx with ⟨u, v, rfl⟩
        have h0 : MvPowerSeries.constantCoeff (coord 0).val = 0 := by
          change MvPowerSeries.coeff 0 ((MvPolynomial.X 0 : PlanePoly) : MvPowerSeries (Fin 2) ℂ) = 0
          rw [MvPolynomial.coeff_coe, ← MvPolynomial.constantCoeff_eq]
          simp
        have h1 : MvPowerSeries.constantCoeff (coord 1).val = 0 := by
          change MvPowerSeries.coeff 0 ((MvPolynomial.X 1 : PlanePoly) : MvPowerSeries (Fin 2) ℂ) = 0
          rw [MvPolynomial.coeff_coe, ← MvPolynomial.constantCoeff_eq]
          simp
        change MvPowerSeries.constantCoeff (u.val * (coord 0).val + v.val * (coord 1).val) = 0
        simp [h0, h1]
      change MvPowerSeries.coeff a (x.val * y.val) = 0
      rw [MvPowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      intro ij hij
      rw [mem_antidiagonal] at hij
      by_cases hij1 : ij.1 = 0
      · rw [hij1]
        have : MvPowerSeries.coeff 0 x.val = 0 := hx0
        rw [this, zero_mul]
      · have hdeg1 : 1 ≤ degree ij.1 := by
          have : degree ij.1 ≠ 0 := by
            intro h0
            apply hij1
            ext i
            have hi := Finsupp.le_degree i ij.1
            rw [h0] at hi
            simp [Nat.eq_zero_of_le_zero hi]
          omega
        have hdeg2 : degree ij.2 < k := by
          have hsum : degree ij.1 + degree ij.2 = degree a := by
            rw [← map_add, hij]
          omega
        rw [ih hy ij.2 hdeg2, mul_zero]
    · intro x y hx hy a ha
      change MvPowerSeries.coeff a (x.val + y.val) = 0
      rw [map_add, hx a ha, hy a ha, add_zero]

private lemma mem_maxAnalytic_pow_of_coeff_eq_zero {k : ℕ} {h : PlaneAnalytic}
    (hh : ∀ a : Fin 2 →₀ ℕ, degree a < k → MvPowerSeries.coeff a h.val = 0) :
    h ∈ maxAnalytic ^ k := by
  induction k generalizing h with
  | zero =>
    simp
  | succ k ih =>
    rcases h.2 with ⟨r, hr, hsum⟩
    let h₀_ps : MvPowerSeries (Fin 2) ℂ := fun a ↦ MvPowerSeries.coeff (a + Finsupp.single 0 1) h.val
    let h₁_ps : MvPowerSeries (Fin 2) ℂ := fun a ↦
      if a 0 = 0 then MvPowerSeries.coeff (a + Finsupp.single 1 1) h.val else 0
    have hh₀_mem : h₀_ps ∈ convergent (Fin 2) := by
      refine ⟨r, hr, ?_⟩
      have hcomp : Summable (fun a : Fin 2 →₀ ℕ ↦ coeffWeight r h.val (a + Finsupp.single 0 1)) :=
        hsum.comp_injective (add_left_injective _)
      refine (hcomp.mul_left r⁻¹).congr fun a ↦ ?_
      have hdeg : degree (a + Finsupp.single (0 : Fin 2) 1) = degree a + 1 := by
        simp [map_add, Finsupp.degree_single]
      simp only [coeffWeight, hdeg, pow_succ]
      change r⁻¹ * (‖MvPowerSeries.coeff (a + Finsupp.single 0 1) h.val‖ * (r ^ degree a * r)) =
        ‖MvPowerSeries.coeff (a + Finsupp.single 0 1) h.val‖ * r ^ degree a
      field_simp [hr.ne']
    have hh₁_mem : h₁_ps ∈ convergent (Fin 2) := by
      refine ⟨r, hr, ?_⟩
      have hcomp : Summable (fun a : Fin 2 →₀ ℕ ↦ coeffWeight r h.val (a + Finsupp.single 1 1)) :=
        hsum.comp_injective (add_left_injective _)
      refine (hcomp.mul_left r⁻¹).of_nonneg_of_le (coeffWeight_nonneg hr.le h₁_ps) fun a ↦ ?_
      have hdeg : degree (a + Finsupp.single (1 : Fin 2) 1) = degree a + 1 := by
        simp [map_add, Finsupp.degree_single]
      by_cases ha0 : a 0 = 0
      · simp only [coeffWeight, hdeg, pow_succ]
        change ‖(if a 0 = 0 then MvPowerSeries.coeff (a + Finsupp.single 1 1) h.val else 0)‖ * r ^ degree a ≤
          r⁻¹ * (‖MvPowerSeries.coeff (a + Finsupp.single 1 1) h.val‖ * (r ^ degree a * r))
        rw [if_pos ha0]
        have : r⁻¹ * (‖MvPowerSeries.coeff (a + Finsupp.single 1 1) h.val‖ * (r ^ degree a * r)) =
            ‖MvPowerSeries.coeff (a + Finsupp.single 1 1) h.val‖ * r ^ degree a := by
          field_simp [hr.ne']
        exact le_of_eq this.symm
      · simp only [coeffWeight]
        change ‖(if a 0 = 0 then MvPowerSeries.coeff (a + Finsupp.single 1 1) h.val else 0)‖ * r ^ degree a ≤ _
        rw [if_neg ha0, norm_zero, zero_mul]
        exact mul_nonneg (inv_nonneg.mpr hr.le) (coeffWeight_nonneg hr.le h.val _)
    let h₀ : PlaneAnalytic := ⟨h₀_ps, hh₀_mem⟩
    let h₁ : PlaneAnalytic := ⟨h₁_ps, hh₁_mem⟩
    have hsplit : h = coord 0 * h₀ + coord 1 * h₁ := by
      have hcoord : ∀ i : Fin 2, (coord i).val = MvPowerSeries.X i := by
        intro i
        change ((MvPolynomial.X i : PlanePoly) : MvPowerSeries (Fin 2) ℂ) = MvPowerSeries.X i
        exact MvPolynomial.coe_X i
      apply Subtype.ext
      ext a
      change MvPowerSeries.coeff a h.val =
        MvPowerSeries.coeff a ((coord 0).val * h₀_ps + (coord 1).val * h₁_ps)
      rw [hcoord 0, hcoord 1, map_add]
      have hX0 : MvPowerSeries.coeff a (MvPowerSeries.X 0 * h₀_ps) =
          if 1 ≤ a 0 then MvPowerSeries.coeff a h.val else 0 := by
        simp only [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, Finsupp.single_le_iff]
        split_ifs with h1
        · rw [one_mul]
          have hsub : a - Finsupp.single 0 1 + Finsupp.single 0 1 = a := by
            ext i
            fin_cases i
            · simp; omega
            · simp
          change MvPowerSeries.coeff (a - Finsupp.single 0 1 + Finsupp.single 0 1) h.val = _
          rw [hsub]
        · rfl
      have hX1 : MvPowerSeries.coeff a (MvPowerSeries.X 1 * h₁_ps) =
          if a 0 = 0 ∧ 1 ≤ a 1 then MvPowerSeries.coeff a h.val else 0 := by
        simp only [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, Finsupp.single_le_iff]
        let a' : Fin 2 →₀ ℕ := a - Finsupp.single 1 1
        split_ifs with h1 h2 h2
        · rw [one_mul]
          have hsub : a' + Finsupp.single 1 1 = a := by
            ext i
            fin_cases i
            · simp [a']
            · simp [a']; omega
          change (if a' 0 = 0 then MvPowerSeries.coeff (a' + Finsupp.single 1 1) h.val else 0) = _
          have h0' : a' 0 = 0 := by simp [a', h2.1]
          rw [if_pos h0', hsub]
        · rw [one_mul]
          change (if a' 0 = 0 then MvPowerSeries.coeff (a' + Finsupp.single 1 1) h.val else 0) = 0
          have h0' : a' 0 ≠ 0 := by
            simp only [a', Finsupp.tsub_apply, Finsupp.single_apply]
            have : (1 : Fin 2) ≠ 0 := by decide
            simp [this]
            intro h0''
            exact h2 ⟨h0'', h1⟩
          rw [if_neg h0']
        · exfalso; exact h1 h2.2
        · rfl
      rw [hX0, hX1]
      by_cases ha0 : 1 ≤ a 0
      · have hne : ¬ (a 0 = 0 ∧ 1 ≤ a 1) := by omega
        rw [if_pos ha0, if_neg hne, add_zero]
      · have ha00 : a 0 = 0 := by omega
        by_cases ha1 : 1 ≤ a 1
        · rw [if_neg ha0, if_pos ⟨ha00, ha1⟩, zero_add]
        · have ha10 : a 1 = 0 := by omega
          have ha_zero : a = 0 := by
            ext i; fin_cases i <;> simp [ha00, ha10]
          rw [if_neg ha0, if_neg (by omega), add_zero, ha_zero]
          exact hh 0 (by simp)
    have hh₀_mem_pow : h₀ ∈ maxAnalytic ^ k := by
      apply ih
      intro a ha
      have hdeg : degree (a + Finsupp.single (0 : Fin 2) 1) < k + 1 := by
        simp [map_add, Finsupp.degree_single]; omega
      exact hh _ hdeg
    have hh₁_mem_pow : h₁ ∈ maxAnalytic ^ k := by
      apply ih
      intro a ha
      change (if a 0 = 0 then MvPowerSeries.coeff (a + Finsupp.single 1 1) h.val else 0) = 0
      split_ifs
      · have hdeg : degree (a + Finsupp.single (1 : Fin 2) 1) < k + 1 := by
          simp [map_add, Finsupp.degree_single]; omega
        exact hh _ hdeg
      · rfl
    rw [hsplit, pow_succ']
    exact Ideal.add_mem _
      (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hh₀_mem_pow)
      (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hh₁_mem_pow)

private lemma planeLocal_residue_surj (a : PlaneLocal) :
    ∃ c : ℂ, a - algebraMap ℂ PlaneLocal c ∈ IsLocalRing.maximalIdeal PlaneLocal := by
  induction a using Localization.induction_on with
  | H x =>
    rcases x with ⟨p, ⟨s, hs⟩⟩
    have hs0 : MvPolynomial.constantCoeff s ≠ 0 := hs
    let c : ℂ := MvPolynomial.constantCoeff p / MvPolynomial.constantCoeff s
    refine ⟨c, ?_⟩
    have hdiff : Localization.mk p ⟨s, hs⟩ - algebraMap ℂ PlaneLocal c =
        Localization.mk (p - MvPolynomial.C c * s) ⟨s, hs⟩ := by
      rw [IsScalarTower.algebraMap_apply ℂ PlanePoly PlaneLocal c]
      rw [← Localization.mk_one_eq_algebraMap]
      rw [Localization.sub_mk]
      simp [Localization.mk_eq_mk', mul_comm]
    rw [hdiff, Localization.mk_eq_mk']
    have hmem : p - MvPolynomial.C c * s ∈ origin := by
      change MvPolynomial.constantCoeff (p - MvPolynomial.C c * s) = 0
      simp [c, div_mul_cancel₀ _ hs0]
    have h1 : algebraMap PlanePoly PlaneLocal (p - MvPolynomial.C c * s) ∈
        IsLocalRing.maximalIdeal PlaneLocal :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff PlaneLocal origin _).mpr hmem
    have hmk : IsLocalization.mk' PlaneLocal (p - MvPolynomial.C c * s) ⟨s, hs⟩ =
        algebraMap PlanePoly PlaneLocal (p - MvPolynomial.C c * s) *
          IsLocalization.mk' PlaneLocal 1 ⟨s, hs⟩ := by
      rw [← IsLocalization.mk'_one (M := origin.primeCompl) PlaneLocal (p - MvPolynomial.C c * s),
        ← IsLocalization.mk'_mul, mul_one, one_mul]
    rw [hmk]
    exact Ideal.mul_mem_right _ _ h1

private lemma simple_module_annihilated_and_length_one
    {A M : Type*} [CommRing A] [IsLocalRing A] [Algebra ℂ A]
    [AddCommGroup M] [Module A M] [Module ℂ M]
    [IsScalarTower ℂ A M] [IsSimpleModule A M]
    (hres : ∀ a : A, ∃ c : ℂ, a - algebraMap ℂ A c ∈ IsLocalRing.maximalIdeal A) :
    (∀ a ∈ IsLocalRing.maximalIdeal A, ∀ x : M, a • x = 0) ∧
      Module.length ℂ M = 1 := by
  haveI : Nontrivial M := IsSimpleModule.nontrivial A M
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  let f : A →ₗ[A] M := LinearMap.toSpanSingleton A M x
  have hf_surj : Function.Surjective f := by
    have hne : LinearMap.range f ≠ ⊥ := by
      intro hbot
      have hx_mem : x ∈ LinearMap.range f := ⟨1, by simp [f]⟩
      rw [hbot] at hx_mem
      exact hx hx_mem
    have htop : LinearMap.range f = ⊤ :=
      (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left hne
    intro y
    have hy : y ∈ LinearMap.range f := htop ▸ trivial
    exact hy
  have hker_max : Ideal.IsMaximal (LinearMap.ker f) := by
    have hne : LinearMap.ker f ≠ ⊤ := by
      intro htop
      have h1 : (1 : A) ∈ LinearMap.ker f := htop ▸ trivial
      simp [f] at h1
      exact hx h1
    refine ⟨⟨hne, fun J hJ ↦ ?_⟩⟩
    by_contra hJtop
    have hmap_ne_bot : Submodule.map f J ≠ ⊥ := by
      intro hbot
      have hle : J ≤ LinearMap.ker f := by
        intro a ha
        have : f a ∈ Submodule.map f J := Submodule.mem_map_of_mem ha
        rw [hbot] at this
        exact this
      exact hJ.not_ge hle
    have hmap_top : Submodule.map f J = ⊤ :=
      (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left hmap_ne_bot
    have hx_mem : x ∈ Submodule.map f J := hmap_top ▸ trivial
    rcases hx_mem with ⟨a, haJ, hfa⟩
    have h1a : 1 - a ∈ LinearMap.ker f := by
      change (1 - a) • x = 0
      rw [sub_smul, one_smul]
      have ha' : a • x = x := hfa
      rw [ha', sub_self]
    have h1 : (1 : A) ∈ J := by
      have := J.add_mem (hJ.le h1a) haJ
      simpa using this
    exact hJtop (Ideal.eq_top_of_isUnit_mem J h1 isUnit_one)
  have hker_eq : LinearMap.ker f = IsLocalRing.maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal hker_max
  constructor
  · intro a ha y
    rcases hf_surj y with ⟨b, rfl⟩
    have hab : a * b ∈ LinearMap.ker f := by
      rw [hker_eq]
      exact Ideal.mul_mem_right b _ ha
    change a • (b • x) = 0
    rw [← mul_smul]
    exact hab
  · let e : ℂ →ₗ[ℂ] M :=
      { toFun := fun c ↦ c • x
        map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ x
        map_smul' := fun c₁ c₂ ↦ by simp [mul_smul] }
    have he_inj : Function.Injective e := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      by_contra hc0
      have hc' : c • x = 0 := hc
      have h1 : c⁻¹ • (c • x) = 0 := by rw [hc', smul_zero]
      rw [inv_smul_smul₀ hc0] at h1
      exact hx h1
    have he_surj : Function.Surjective e := by
      intro y
      rcases hf_surj y with ⟨a, rfl⟩
      rcases hres a with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have h0 : (a - algebraMap ℂ A c) • x = 0 := by
        rw [← hker_eq] at hc
        exact hc
      rw [sub_smul] at h0
      change c • x = a • x
      rw [← algebraMap_smul A c x]
      exact (sub_eq_zero.mp h0).symm
    have he_equiv : ℂ ≃ₗ[ℂ] M := LinearEquiv.ofBijective e ⟨he_inj, he_surj⟩
    rw [← he_equiv.length_eq, Module.length_eq_finrank]
    simp

private lemma local_finite_length_props
    {A M : Type*} [CommRing A] [IsLocalRing A] [Algebra ℂ A]
    [AddCommGroup M] [Module A M] [Module ℂ M]
    [IsScalarTower ℂ A M]
    (hres : ∀ a : A, ∃ c : ℂ, a - algebraMap ℂ A c ∈ IsLocalRing.maximalIdeal A)
    (hfin : Module.length A M ≠ ⊤) :
    Module.length A M = Module.length ℂ M ∧
      ∃ k : ℕ, ∀ a ∈ (IsLocalRing.maximalIdeal A) ^ k, ∀ x : M, a • x = 0 := by
  have hfl : IsFiniteLength A M := Module.length_ne_top_iff.mp hfin
  obtain ⟨s, hs1, hs2⟩ := isFiniteLength_iff_exists_compositionSeries.mp hfl
  have hlen : Module.length A M = s.length :=
    (Module.length_compositionSeries s hs1 hs2).symm
  have hstep : ∀ i : Fin s.length,
      (∀ a ∈ IsLocalRing.maximalIdeal A, ∀ x ∈ s i.succ, a • x ∈ s i.castSucc) ∧
        Module.length ℂ (s i.succ) = Module.length ℂ (s i.castSucc) + 1 := by
    intro i
    have hcov : s i.castSucc ⋖ s i.succ := s.step i
    have hle : s i.castSucc ≤ s i.succ := hcov.le
    let N : Submodule A (s i.succ) := (s i.castSucc).comap (s i.succ).subtype
    haveI hsimple : IsSimpleModule A (s i.succ ⧸ N) := (covBy_iff_quot_is_simple hle).mp hcov
    have hsimp := simple_module_annihilated_and_length_one (A := A) (M := s i.succ ⧸ N) hres
    constructor
    · intro a ha x hx
      have h0 : a • (Submodule.Quotient.mk ⟨x, hx⟩ : s i.succ ⧸ N) = 0 := hsimp.1 a ha _
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
      exact h0
    · let incl : s i.castSucc →ₗ[ℂ] s i.succ :=
        (Submodule.inclusion hle).restrictScalars ℂ
      let proj : s i.succ →ₗ[ℂ] (s i.succ ⧸ N) := N.mkQ.restrictScalars ℂ
      have hinj : Function.Injective incl := Submodule.inclusion_injective hle
      have hsurj : Function.Surjective proj := Submodule.mkQ_surjective N
      have hexact : Function.Exact incl proj := by
        intro y
        change Submodule.Quotient.mk y = (0 : s i.succ ⧸ N) ↔ _
        rw [Submodule.Quotient.mk_eq_zero]
        constructor
        · intro hy
          exact ⟨⟨y.1, hy⟩, rfl⟩
        · rintro ⟨⟨z, hz⟩, rfl⟩
          exact hz
      rw [Module.length_eq_add_of_exact incl proj hinj hsurj hexact, hsimp.2]
  have hind : ∀ j : ℕ, (hj : j ≤ s.length) →
      (∀ a ∈ (IsLocalRing.maximalIdeal A) ^ j, ∀ x ∈ s ⟨j, Nat.lt_succ_of_le hj⟩, a • x = 0) ∧
        Module.length ℂ (s ⟨j, Nat.lt_succ_of_le hj⟩) = j := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hbot : s ⟨0, Nat.lt_succ_of_le hj⟩ = ⊥ := hs1
      constructor
      · intro a _ x hx
        rw [hbot, Submodule.mem_bot] at hx
        rw [hx, smul_zero]
      · have hsub : Subsingleton (s ⟨0, Nat.lt_succ_of_le hj⟩) := by
          rw [hbot]
          infer_instance
        exact Module.length_eq_zero_iff.mpr hsub
    | succ j ih =>
      intro hj
      have hj' : j ≤ s.length := Nat.le_of_succ_le hj
      have ih' := ih hj'
      let i : Fin s.length := ⟨j, hj⟩
      have hst := hstep i
      constructor
      · intro a ha x hx
        rw [pow_succ'] at ha
        refine Submodule.mul_induction_on ha ?_ ?_
        · intro r hr b hb
          rw [mul_comm, mul_smul]
          exact ih'.1 b hb (r • x) (hst.1 r hr x hx)
        · intro a₁ a₂ h₁ h₂
          rw [add_smul, h₁, h₂, add_zero]
      · have heq := hst.2
        change Module.length ℂ (s ⟨j + 1, Nat.lt_succ_of_le hj⟩) =
          Module.length ℂ (s ⟨j, Nat.lt_succ_of_le hj'⟩) + 1 at heq
        rw [heq, ih'.2]
        simp
  have hfinal := hind s.length le_rfl
  have htop : s ⟨s.length, Nat.lt_succ_self _⟩ = ⊤ := hs2
  constructor
  · rw [hlen]
    let f : ↥(s ⟨s.length, Nat.lt_succ_self _⟩) →ₗ[ℂ] M :=
      (s ⟨s.length, Nat.lt_succ_self _⟩).subtype.restrictScalars ℂ
    have hf_inj : Function.Injective f := Submodule.subtype_injective _
    have hf_surj : Function.Surjective f := fun x ↦ ⟨⟨x, by rw [htop]; trivial⟩, rfl⟩
    have hlen_eq : Module.length ℂ ↥(s ⟨s.length, Nat.lt_succ_self _⟩) = Module.length ℂ M :=
      le_antisymm (Module.length_le_of_injective f hf_inj) (Module.length_le_of_surjective f hf_surj)
    rw [← hlen_eq, hfinal.2]
  · refine ⟨s.length, fun a ha x ↦ ?_⟩
    have hx : x ∈ s ⟨s.length, Nat.lt_succ_self _⟩ := by rw [htop]; trivial
    exact hfinal.1 a ha x hx

lemma algQuot_equiv_analyticQuot (f g : PlanePoly)
    (hfin : Module.length PlaneLocal (AlgQuot f g) ≠ ⊤) :
    Module.length PlaneLocal (AlgQuot f g) =
      Module.length ℂ (PlaneAnalytic ⧸ Ideal.span ({polyToConv (Fin 2) f, polyToConv (Fin 2) g} : Set PlaneAnalytic)) := by
  classical
  have hprops := local_finite_length_props planeLocal_residue_surj hfin
  rw [hprops.1]
  rcases hprops.2 with ⟨k, hk⟩
  have hmk_le : (IsLocalRing.maximalIdeal PlaneLocal) ^ k ≤ localEq f g := by
    intro a ha
    have h0 : a • (Ideal.Quotient.mk (localEq f g) 1 : AlgQuot f g) = 0 := hk a ha _
    change Submodule.Quotient.mk (p := localEq f g) (a • (1 : PlaneLocal)) = 0 at h0
    rw [smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  let I_an : Ideal PlaneAnalytic := Ideal.span {polyToConv (Fin 2) f, polyToConv (Fin 2) g}
  have hmap_le : Ideal.map locToConv (localEq f g) ≤ I_an := by
    rw [localEq, Ideal.map_span]
    rw [Ideal.span_le]
    rintro _ ⟨_, (rfl | rfl), rfl⟩
    · exact Ideal.subset_span (by simp [locToConv_algebraMap])
    · exact Ideal.subset_span (by simp [locToConv_algebraMap])
  have hmA_eq : IsLocalRing.maximalIdeal PlaneLocal =
      Ideal.span ({algebraMap PlanePoly PlaneLocal (MvPolynomial.X 0),
        algebraMap PlanePoly PlaneLocal (MvPolynomial.X 1)} : Set PlaneLocal) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal origin PlaneLocal]
    have h1 := congrArg (Ideal.map (algebraMap PlanePoly PlaneLocal)) origin_eq_span_X
    rw [h1, Ideal.map_span]
    simp [Set.image_pair]
  have hmB_le : maxAnalytic ^ k ≤ I_an := by
    have hmap_max : Ideal.map locToConv (IsLocalRing.maximalIdeal PlaneLocal) = maxAnalytic := by
      rw [hmA_eq, Ideal.map_span, maxAnalytic]
      simp [Set.image_pair, locToConv_algebraMap, coord]
    rw [← hmap_max, ← Ideal.map_pow]
    exact le_trans (Ideal.map_mono hmk_le) hmap_le
  let ψ_alg : AlgQuot f g →ₐ[ℂ] PlaneAnalytic ⧸ I_an :=
    Ideal.Quotient.liftₐ (localEq f g) ((Ideal.Quotient.mkₐ ℂ I_an).comp locToConv) fun a ha ↦ by
      change (Ideal.Quotient.mk I_an) (locToConv a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact hmap_le (Ideal.mem_map_of_mem locToConv ha)
  have trunc_exists : ∀ h : PlaneAnalytic, ∃ p : PlanePoly, h - polyToConv (Fin 2) p ∈ maxAnalytic ^ k := by
    intro h
    let D : Finset (Fin 2 →₀ ℕ) := (finite_degree_le (σ := Fin 2) k).toFinset
    let p : PlanePoly := ∑ a ∈ D, MvPolynomial.monomial a (MvPowerSeries.coeff a h.val)
    refine ⟨p, mem_maxAnalytic_pow_of_coeff_eq_zero fun a ha ↦ ?_⟩
    have haD : a ∈ D := by
      rw [Set.Finite.mem_toFinset]
      exact le_of_lt ha
    change MvPowerSeries.coeff a (h.val - (p : MvPowerSeries (Fin 2) ℂ)) = 0
    rw [map_sub, MvPolynomial.coeff_coe]
    have hp_coeff : MvPolynomial.coeff a p = MvPowerSeries.coeff a h.val := by
      simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        simp [hba]
      · intro hnot
        exact absurd haD hnot
    rw [hp_coeff, sub_self]
  have hsurj : Function.Surjective ψ_alg := by
    intro y
    induction y using Quotient.inductionOn' with
    | h h =>
      rcases trunc_exists h with ⟨p, hp⟩
      refine ⟨Ideal.Quotient.mk (localEq f g) (algebraMap PlanePoly PlaneLocal p), ?_⟩
      change Ideal.Quotient.mk I_an (locToConv (algebraMap PlanePoly PlaneLocal p)) = Ideal.Quotient.mk I_an h
      rw [locToConv_algebraMap, eq_comm, Ideal.Quotient.eq]
      exact hmB_le hp
  have hinj : Function.Injective ψ_alg := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Quotient.inductionOn' with
    | h a =>
      change Ideal.Quotient.mk I_an (locToConv a) = 0 at hx
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair] at hx
      rcases hx with ⟨u, v, huv⟩
      rcases trunc_exists u with ⟨pu, hpu⟩
      rcases trunc_exists v with ⟨pv, hpv⟩
      let y : PlaneLocal := a - algebraMap PlanePoly PlaneLocal pu * algebraMap PlanePoly PlaneLocal f -
        algebraMap PlanePoly PlaneLocal pv * algebraMap PlanePoly PlaneLocal g
      have hy_mem_B : locToConv y ∈ maxAnalytic ^ k := by
        have hy_eq : locToConv y = (u - polyToConv (Fin 2) pu) * polyToConv (Fin 2) f +
            (v - polyToConv (Fin 2) pv) * polyToConv (Fin 2) g := by
          simp only [y, map_sub, map_mul, locToConv_algebraMap]
          rw [← huv]
          ring
        rw [hy_eq]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hpu) (Ideal.mul_mem_right _ _ hpv)
      have hy_mem_A : y ∈ localEq f g := by
        revert hy_mem_B
        induction y using Localization.induction_on with
        | H q_s =>
          intro hy_mem_B
          rcases q_s with ⟨q, ⟨s, hs⟩⟩
          have hq_mem_B : polyToConv (Fin 2) q ∈ maxAnalytic ^ k := by
            have hmul : locToConv (algebraMap PlanePoly PlaneLocal s) * locToConv (Localization.mk q ⟨s, hs⟩) =
                polyToConv (Fin 2) q := by
              rw [← map_mul, Localization.mk_eq_mk', IsLocalization.mul_mk'_eq_mk'_of_mul]
              have hcancel : IsLocalization.mk' PlaneLocal (s * q) ⟨s, hs⟩ =
                  algebraMap PlanePoly PlaneLocal q :=
                IsLocalization.mk'_mul_cancel_left q ⟨s, hs⟩
              rw [hcancel, locToConv_algebraMap]
            rw [← hmul]
            exact Ideal.mul_mem_left _ _ hy_mem_B
          have hq_coeff : ∀ b : Fin 2 →₀ ℕ, degree b < k → MvPolynomial.coeff b q = 0 := by
            intro b hb
            have h1 := coeff_eq_zero_of_mem_maxAnalytic_pow hq_mem_B b hb
            change MvPowerSeries.coeff b (q : MvPowerSeries (Fin 2) ℂ) = 0 at h1
            rwa [MvPolynomial.coeff_coe] at h1
          have hq_mem_orig : q ∈ origin ^ k := by
            rw [MvPolynomial.as_sum q]
            refine Ideal.sum_mem _ fun b hb ↦ ?_
            have hdeg : k ≤ degree b := by
              by_contra hlt
              push_neg at hlt
              have hb0 : MvPolynomial.coeff b q = 0 := hq_coeff b hlt
              exact (MvPolynomial.mem_support_iff.mp hb) hb0
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
            have hX0 : MvPolynomial.X (0 : Fin 2) ∈ origin := by simp [origin]
            have hX1 : MvPolynomial.X (1 : Fin 2) ∈ origin := by simp [origin]
            have hpow : MvPolynomial.X (0 : Fin 2) ^ b 0 * MvPolynomial.X (1 : Fin 2) ^ b 1 ∈
                origin ^ (b 0 + b 1) := by
              rw [pow_add]
              exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hX0 (b 0)) (Ideal.pow_mem_pow hX1 (b 1))
            have hdeg_eq : b 0 + b 1 = degree b := by
              rw [Finsupp.degree_apply, ← Fin.sum_univ_two]
              exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
                simpa using hi).symm
            rw [hdeg_eq] at hpow
            have hle : origin ^ degree b ≤ origin ^ k := Ideal.pow_le_pow_right hdeg
            exact Ideal.mul_mem_left _ _ (hle hpow)
          have hq_mem_mA : algebraMap PlanePoly PlaneLocal q ∈ (IsLocalRing.maximalIdeal PlaneLocal) ^ k := by
            rw [← IsLocalization.AtPrime.map_eq_maximalIdeal origin PlaneLocal, ← Ideal.map_pow]
            exact Ideal.mem_map_of_mem _ hq_mem_orig
          have hmk_mem : Localization.mk q ⟨s, hs⟩ ∈ (IsLocalRing.maximalIdeal PlaneLocal) ^ k := by
            rw [Localization.mk_eq_mk']
            have hmk : IsLocalization.mk' PlaneLocal q ⟨s, hs⟩ =
                algebraMap PlanePoly PlaneLocal q * IsLocalization.mk' PlaneLocal 1 ⟨s, hs⟩ := by
              rw [← IsLocalization.mk'_one (M := origin.primeCompl) PlaneLocal q,
                ← IsLocalization.mk'_mul, mul_one, one_mul]
            rw [hmk]
            exact Ideal.mul_mem_right _ _ hq_mem_mA
          exact hmk_le hmk_mem
      have ha_mem : a ∈ localEq f g := by
        have ha_eq : a = y + algebraMap PlanePoly PlaneLocal pu * algebraMap PlanePoly PlaneLocal f +
            algebraMap PlanePoly PlaneLocal pv * algebraMap PlanePoly PlaneLocal g := by
          simp only [y]; ring
        rw [ha_eq]
        refine Ideal.add_mem _ (Ideal.add_mem _ hy_mem_A ?_) ?_
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr ha_mem
  have hequiv : AlgQuot f g ≃ₗ[ℂ] PlaneAnalytic ⧸ I_an :=
    LinearEquiv.ofBijective ψ_alg.toLinearMap ⟨hinj, hsurj⟩
  exact hequiv.length_eq

private noncomputable def univarX : ↥(convergent Unit) :=
  polyToConv Unit (MvPolynomial.X ())

private noncomputable def uOrder (h : ↥(convergent Unit)) : ℕ :=
  (PowerSeries.order (h.val : PowerSeries ℂ)).toNat

private lemma univarX_val : (univarX.val : PowerSeries ℂ) = PowerSeries.X := by
  ext n
  rw [PowerSeries.coeff_X]
  change MvPowerSeries.coeff (Finsupp.single () n)
    ((MvPolynomial.X () : MvPolynomial Unit ℂ) : MvPowerSeries Unit ℂ) = _
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_X']
  simp [Finsupp.single_eq_single_iff, eq_comm]

private lemma univar_shift_mem {f : ↥(convergent Unit)} (k : ℕ) :
    (PowerSeries.mk fun m ↦ PowerSeries.coeff (k + m) (f.val : PowerSeries ℂ)) ∈ convergent Unit := by
  rcases f.2 with ⟨r, hr, hsum⟩
  refine ⟨r, hr, ?_⟩
  have hcomp : Summable (fun a : Unit →₀ ℕ ↦ coeffWeight r f.val (a + Finsupp.single () k)) :=
    hsum.comp_injective (add_left_injective _)
  refine (hcomp.mul_left (r ^ k)⁻¹).congr fun a ↦ ?_
  have ha_eq : a = Finsupp.single () (a ()) := by
    ext ⟨⟩; simp
  have hdeg : degree (a + Finsupp.single () k) = a () + k := by
    rw [map_add, Finsupp.degree_single]
    conv_lhs => rw [ha_eq, Finsupp.degree_single]
  have hdeg_a : degree a = a () := by
    conv_lhs => rw [ha_eq, Finsupp.degree_single]
  have hcoeff1 : MvPowerSeries.coeff (a + Finsupp.single () k) f.val =
      PowerSeries.coeff (k + a ()) (f.val : PowerSeries ℂ) := by
    have hadd : a + Finsupp.single () k = Finsupp.single () (k + a ()) := by
      ext ⟨⟩; simp [add_comm]
    rw [hadd]
    rfl
  have hcoeff2 : MvPowerSeries.coeff a (PowerSeries.mk fun m ↦ PowerSeries.coeff (k + m) (f.val : PowerSeries ℂ)) =
      PowerSeries.coeff (k + a ()) (f.val : PowerSeries ℂ) := by
    conv_lhs => rw [ha_eq]
    change PowerSeries.coeff (a ()) (PowerSeries.mk fun m ↦ PowerSeries.coeff (k + m) (f.val : PowerSeries ℂ)) = _
    simp
  simp only [coeffWeight, hdeg, hdeg_a, hcoeff1, hcoeff2, pow_add]
  have hrk : r ^ k ≠ 0 := pow_ne_zero k hr.ne'
  field_simp [hrk]

private lemma univar_factor {h : ↥(convergent Unit)} (hh : h ≠ 0) :
    ∃ u : ↥(convergent Unit), IsUnit u ∧ univarCoeff u 0 ≠ 0 ∧ h = univarX ^ (uOrder h) * u := by
  set k := uOrder h
  have hh_val : (h.val : PowerSeries ℂ) ≠ 0 := fun h0 ↦ hh (Subtype.ext h0)
  let u_ps : PowerSeries ℂ := PowerSeries.mk fun m ↦ PowerSeries.coeff (k + m) (h.val : PowerSeries ℂ)
  let u : ↥(convergent Unit) := ⟨u_ps, univar_shift_mem k⟩
  have hu0 : univarCoeff u 0 ≠ 0 := by
    simp only [univarCoeff, u, u_ps, PowerSeries.coeff_mk, add_zero]
    exact PowerSeries.coeff_order hh_val
  have hu_unit : IsUnit u := by
    apply isUnit_of_constantCoeff_ne_zero
    have h0 : MvPowerSeries.constantCoeff u.val = univarCoeff u 0 := by
      change PowerSeries.constantCoeff (u.val : PowerSeries ℂ) = PowerSeries.coeff 0 (u.val : PowerSeries ℂ)
      exact (PowerSeries.coeff_zero_eq_constantCoeff_apply (u.val : PowerSeries ℂ)).symm
    rw [h0]
    exact hu0
  refine ⟨u, hu_unit, hu0, ?_⟩
  apply Subtype.ext
  change (h.val : PowerSeries ℂ) = (univarX.val : PowerSeries ℂ) ^ k * u_ps
  rw [univarX_val]
  ext n
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hkn
  · simp only [u_ps, PowerSeries.coeff_mk]
    rw [Nat.add_sub_of_le hkn]
  · push_neg at hkn
    exact PowerSeries.coeff_of_lt_order_toNat n hkn

private lemma univar_quot_length {h : ↥(convergent Unit)} (hh : h ≠ 0) :
    Module.length ℂ (↥(convergent Unit) ⧸ (Ideal.span ({h} : Set ↥(convergent Unit))).restrictScalars ℂ) =
      (uOrder h : ℕ∞) := by
  set k := uOrder h
  obtain ⟨u, hu_unit, _, hfac⟩ := univar_factor hh
  have hspan : Ideal.span ({h} : Set ↥(convergent Unit)) = Ideal.span ({univarX ^ k} : Set ↥(convergent Unit)) := by
    rw [hfac, Ideal.span_singleton_mul_right_unit hu_unit]
  rw [hspan]
  let φ : ↥(convergent Unit) →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun := fun f i ↦ univarCoeff f i.val
      map_add' := fun f g ↦ by ext i; simp [univarCoeff]
      map_smul' := fun c f ↦ by ext i; simp [univarCoeff] }
  have hker : LinearMap.ker φ = (Ideal.span ({univarX ^ k} : Set ↥(convergent Unit))).restrictScalars ℂ := by
    ext f
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
    constructor
    · intro hf
      let q_ps : PowerSeries ℂ := PowerSeries.mk fun m ↦ PowerSeries.coeff (k + m) (f.val : PowerSeries ℂ)
      refine ⟨⟨q_ps, univar_shift_mem k⟩, ?_⟩
      apply Subtype.ext
      change (f.val : PowerSeries ℂ) = (univarX.val : PowerSeries ℂ) ^ k * q_ps
      rw [univarX_val]
      ext n
      rw [PowerSeries.coeff_X_pow_mul']
      split_ifs with hkn
      · simp only [q_ps, PowerSeries.coeff_mk]
        rw [Nat.add_sub_of_le hkn]
      · push_neg at hkn
        have := congrFun hf ⟨n, hkn⟩
        simpa [φ, univarCoeff] using this
    · rintro ⟨q, rfl⟩
      ext i
      change univarCoeff (univarX ^ k * q) i.val = 0
      simp only [univarCoeff]
      change PowerSeries.coeff i.val ((univarX.val : PowerSeries ℂ) ^ k * (q.val : PowerSeries ℂ)) = 0
      rw [univarX_val, PowerSeries.coeff_X_pow_mul', if_neg (not_le.mpr i.2)]
  have hsurj : Function.Surjective φ := by
    intro v
    refine ⟨∑ j : Fin k, algebraMap ℂ ↥(convergent Unit) (v j) * univarX ^ j.val, ?_⟩
    ext i
    rw [map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · change PowerSeries.coeff i.val (PowerSeries.C (v i) * (univarX.val : PowerSeries ℂ) ^ i.val) = v i
      rw [univarX_val, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one]
    · intro j _ hji
      change PowerSeries.coeff i.val (PowerSeries.C (v j) * (univarX.val : PowerSeries ℂ) ^ j.val) = 0
      rw [univarX_val, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (Fin.val_ne_of_ne hji.symm), mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  let e := Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ φ.quotKerEquivOfSurjective hsurj
  rw [e.length_eq, Module.length_eq_finrank]
  simp

private lemma evalUnivar_analyticAt (f : ↥(convergent Unit)) :
    AnalyticAt ℂ (evalUnivar f) 0 := by
  rcases f.2 with ⟨r, hr, hsum⟩
  let r_nn : NNReal := ⟨r, hr.le⟩
  have hr_pos : (0 : ENNReal) < r_nn := ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hr)
  let p := FormalMultilinearSeries.ofScalars ℂ (univarCoeff f)
  have hsum_nat : Summable fun n : ℕ ↦ ‖p n‖ * (r_nn : ℝ) ^ n := by
    have hcomp : Summable fun n : ℕ ↦ coeffWeight r f.val (Finsupp.single () n) :=
      hsum.comp_injective (Finsupp.single_injective ())
    refine hcomp.congr fun n ↦ ?_
    simp only [coeffWeight, Finsupp.degree_single, p, FormalMultilinearSeries.ofScalars_norm]
    rfl
  have hrad : (r_nn : ENNReal) ≤ p.radius :=
    FormalMultilinearSeries.le_radius_of_summable_norm p hsum_nat
  exact ⟨p, p.radius, p.hasFPowerSeriesOnBall (lt_of_lt_of_le hr_pos hrad)⟩

lemma evalUnivar_analyticOrderAt {h : ↥(convergent Unit)} (hh : h ≠ 0) :
    analyticOrderAt (evalUnivar h) 0 = (uOrder h : ℕ∞) := by
  set k := uOrder h
  obtain ⟨u, _, hu0, hfac⟩ := univar_factor hh
  have hh_an : AnalyticAt ℂ (evalUnivar h) 0 := evalUnivar_analyticAt h
  have hu_an : AnalyticAt ℂ (evalUnivar u) 0 := evalUnivar_analyticAt u
  rw [hh_an.analyticOrderAt_eq_natCast]
  refine ⟨evalUnivar u, hu_an, ?_, ?_⟩
  · simpa [evalUnivar, FormalMultilinearSeries.ofScalarsSum_zero] using hu0
  · rcases u.2 with ⟨r, hr, hsum_u⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hsum_uz : Summable fun m : ℕ ↦ univarCoeff u m * z ^ m := by
      apply Summable.of_norm
      have hcomp : Summable fun m : ℕ ↦ coeffWeight r u.val (Finsupp.single () m) :=
        hsum_u.comp_injective (Finsupp.single_injective ())
      refine hcomp.of_nonneg_of_le (fun m ↦ norm_nonneg _) fun m ↦ ?_
      simp only [norm_mul, norm_pow, coeffWeight, Finsupp.degree_single]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le m) (norm_nonneg _)
    have hcoeff_h : ∀ n : ℕ, univarCoeff h n = if k ≤ n then univarCoeff u (n - k) else 0 := by
      intro n
      have hval : (h.val : PowerSeries ℂ) = PowerSeries.X ^ k * (u.val : PowerSeries ℂ) := by
        have := congrArg Subtype.val hfac
        simpa [univarX_val] using this
      change PowerSeries.coeff n (h.val : PowerSeries ℂ) = _
      rw [hval, PowerSeries.coeff_X_pow_mul']
      rfl
    have hsum_hz : Summable fun n : ℕ ↦ univarCoeff h n * z ^ n := by
      have hshift : Summable fun n : ℕ ↦ if k ≤ n then univarCoeff u (n - k) * z ^ n else 0 := by
        rw [← summable_nat_add_iff k]
        have hmul : Summable fun m : ℕ ↦ z ^ k * (univarCoeff u m * z ^ m) := hsum_uz.mul_left (z ^ k)
        refine hmul.congr fun m ↦ ?_
        simp only [show k ≤ m + k by omega, ↓reduceIte, Nat.add_sub_cancel, pow_add]
        ring
      refine hshift.congr fun n ↦ ?_
      rw [hcoeff_h n]
      split_ifs <;> simp
    simp only [evalUnivar, FormalMultilinearSeries.ofScalarsSum_eq_tsum, smul_eq_mul, sub_zero]
    rw [← hsum_hz.sum_add_tsum_nat_add k]
    have hzero : ∑ i ∈ Finset.range k, univarCoeff h i * z ^ i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [hcoeff_h i, if_neg (not_le.mpr hi), zero_mul]
    rw [hzero, zero_add]
    have htail : (fun m : ℕ ↦ univarCoeff h (m + k) * z ^ (m + k)) =
        fun m : ℕ ↦ z ^ k * (univarCoeff u m * z ^ m) := by
      ext m
      rw [hcoeff_h (m + k), if_pos (by omega), Nat.add_sub_cancel, pow_add]
      ring
    rw [htail, tsum_mul_left]

private lemma pi_quot_length_aux {U : Type*} [CommRing U] [Algebra ℂ U] {n : ℕ} (a : Fin n → U) :
    Module.length ℂ ((Fin n → U) ⧸ (Ideal.span ({a} : Set (Fin n → U))).restrictScalars ℂ) =
      ∑ i : Fin n, Module.length ℂ (U ⧸ (Ideal.span ({a i} : Set U)).restrictScalars ℂ) := by
  let φ : (Fin n → U) →ₗ[ℂ]
      (∀ i : Fin n, U ⧸ (Ideal.span ({a i} : Set U)).restrictScalars ℂ) :=
    { toFun := fun f i ↦ Submodule.Quotient.mk (f i)
      map_add' := fun f g ↦ by funext i; rfl
      map_smul' := fun c f ↦ by funext i; rfl }
  have hker : LinearMap.ker φ = (Ideal.span ({a} : Set (Fin n → U))).restrictScalars ℂ := by
    ext f
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
    constructor
    · intro hf
      have hcomp : ∀ i : Fin n, ∃ q : U, f i = a i * q := by
        intro i
        have hi := congrFun hf i
        change Submodule.Quotient.mk (f i) =
          (0 : U ⧸ (Ideal.span ({a i} : Set U)).restrictScalars ℂ) at hi
        rw [Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hi
        exact hi
      choose q hq using hcomp
      exact ⟨q, funext hq⟩
    · rintro ⟨q, rfl⟩
      funext i
      change Submodule.Quotient.mk (a i * q i) =
        (0 : U ⧸ (Ideal.span ({a i} : Set U)).restrictScalars ℂ)
      rw [Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hsurj : Function.Surjective φ := by
    intro v
    have hcomp : ∀ i : Fin n, ∃ f : U,
        Submodule.Quotient.mk (p := (Ideal.span ({a i} : Set U)).restrictScalars ℂ) f = v i :=
      fun i ↦ Submodule.Quotient.mk_surjective _ (v i)
    choose f hf using hcomp
    exact ⟨f, funext hf⟩
  let e := Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ φ.quotKerEquivOfSurjective hsurj
  rw [e.length_eq, Module.length_pi_of_fintype]

lemma pi_quot_length {n : ℕ} (a : Discs n) (ha : ∀ i, a i ≠ 0) :
    Module.length ℂ (Discs n ⧸ (Ideal.span ({a} : Set (Discs n))).restrictScalars ℂ) =
      ∑ i : Fin n, (uOrder (a i) : ℕ∞) := by
  rw [pi_quot_length_aux a]
  apply Finset.sum_congr rfl
  intro i _
  exact univar_quot_length (ha i)

lemma powers_linearIndependent {s : ↥(convergent Unit)} (hs_ne : s ≠ 0)
    (hs0 : PowerSeries.constantCoeff (s.val : PowerSeries ℂ) = 0) :
    LinearIndependent ℂ (fun m : ℕ ↦ s ^ m) := by
  let ps : PowerSeries ℂ := s.val
  have hs_val : ps ≠ 0 := fun h ↦ hs_ne (Subtype.ext h)
  have hord_pos : 0 < PowerSeries.order ps :=
    pos_iff_ne_zero.mpr (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mpr hs0)
  have hord_fin : PowerSeries.order ps ≠ ⊤ :=
    PowerSeries.order_eq_top.not.mpr hs_val
  set d := (PowerSeries.order ps).toNat
  have hd_eq : (d : ℕ∞) = PowerSeries.order ps := ENat.coe_toNat hord_fin
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, Nat.cast_zero] at hd_eq
    exact hord_pos.ne' hd_eq.symm
  rw [linearIndependent_iff']
  intro F c hsum m hm
  by_contra hcm
  let S : Finset ℕ := F.filter fun k ↦ c k ≠ 0
  have hS_ne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, hcm⟩⟩
  let m₀ := S.min' hS_ne
  have hm₀_S : m₀ ∈ S := Finset.min'_mem S hS_ne
  have hm₀_F : m₀ ∈ F := (Finset.mem_filter.mp hm₀_S).1
  have hcm₀ : c m₀ ≠ 0 := (Finset.mem_filter.mp hm₀_S).2
  have hsum_val : (∑ k ∈ F, c k • s ^ k).val = 0 := congrArg Subtype.val hsum
  have hcoeff0 : PowerSeries.coeff (m₀ * d) ((∑ k ∈ F, c k • s ^ k).val : PowerSeries ℂ) = 0 := by
    rw [hsum_val]; simp
  have hcoeff_sum : PowerSeries.coeff (m₀ * d) ((∑ k ∈ F, c k • s ^ k).val : PowerSeries ℂ) =
      ∑ k ∈ F, c k * PowerSeries.coeff (m₀ * d) (ps ^ k) := by
    have hval : ((∑ k ∈ F, c k • s ^ k).val : PowerSeries ℂ) =
        ∑ k ∈ F, c k • (ps ^ k) := by
      simp [ps, AddSubmonoidClass.coe_finset_sum]
    rw [hval, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp [PowerSeries.coeff_smul, smul_eq_mul]
  rw [hcoeff_sum] at hcoeff0
  have hsingle : ∑ k ∈ F, c k * PowerSeries.coeff (m₀ * d) (ps ^ k) =
      c m₀ * PowerSeries.coeff (m₀ * d) (ps ^ m₀) := by
    apply Finset.sum_eq_single m₀
    · intro k hkF hkm₀
      by_cases hck : c k = 0
      · rw [hck, zero_mul]
      · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨hkF, hck⟩
        have hlt : m₀ < k := lt_of_le_of_ne (Finset.min'_le S k hkS) (Ne.symm hkm₀)
        have hord_k : PowerSeries.order (ps ^ k) = (k * d : ℕ) := by
          rw [PowerSeries.order_pow, ← hd_eq]
          simp [nsmul_eq_mul]
        have hlt_ord : ((m₀ * d : ℕ) : ℕ∞) < PowerSeries.order (ps ^ k) := by
          rw [hord_k, Nat.cast_lt]
          exact Nat.mul_lt_mul_of_pos_right hlt hd_pos
        rw [PowerSeries.coeff_of_lt_order (m₀ * d) hlt_ord, mul_zero]
    · intro hnot
      exact absurd hm₀_F hnot
  rw [hsingle] at hcoeff0
  have hord_m0 : PowerSeries.order (ps ^ m₀) = (m₀ * d : ℕ) := by
    rw [PowerSeries.order_pow, ← hd_eq]
    simp [nsmul_eq_mul]
  have hpow_ne : ps ^ m₀ ≠ 0 := pow_ne_zero m₀ hs_val
  have hcoeff_ne : PowerSeries.coeff (m₀ * d) (ps ^ m₀) ≠ 0 := by
    have htoNat : (PowerSeries.order (ps ^ m₀)).toNat = m₀ * d := by
      rw [hord_m0, ENat.toNat_coe]
    rw [← htoNat]
    exact PowerSeries.coeff_order hpow_ne
  exact mul_ne_zero hcm₀ hcoeff_ne hcoeff0

lemma sub_quot_length_eq {C : Type*} [AddCommGroup C] [Module ℂ C]
    {A B : Submodule ℂ C} (hAB : A ≤ B) :
    Module.length ℂ (C ⧸ A) = Module.length ℂ (B ⧸ A.comap B.subtype) + Module.length ℂ (C ⧸ B) := by
  let f : B ⧸ A.comap B.subtype →ₗ[ℂ] C ⧸ A :=
    Submodule.mapQ (A.comap B.subtype) A B.subtype (fun x hx ↦ hx)
  let g : C ⧸ A →ₗ[ℂ] C ⧸ B := Submodule.factor hAB
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Quotient.inductionOn' with
    | h b =>
      change Submodule.Quotient.mk b.1 = (0 : C ⧸ A) at hx
      rw [Submodule.Quotient.mk_eq_zero] at hx
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx
  have hg : Function.Surjective g := Submodule.factor_surjective hAB
  have hexact : Function.Exact f g := by
    intro y
    induction y using Quotient.inductionOn' with
    | h c =>
      change Submodule.Quotient.mk c = (0 : C ⧸ B) ↔ _
      rw [Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hc
        exact ⟨Submodule.Quotient.mk ⟨c, hc⟩, rfl⟩
      · rintro ⟨x, hx⟩
        induction x using Quotient.inductionOn' with
        | h b =>
          change Submodule.Quotient.mk b.1 = Submodule.Quotient.mk c at hx
          rw [Submodule.Quotient.eq] at hx
          have hc_eq : c = b.1 - (b.1 - c) := by abel
          rw [hc_eq]
          exact B.sub_mem b.2 (hAB hx)
  exact Module.length_eq_add_of_exact f g hf hg hexact

lemma conductor_length_eq
    {B C : Type*} [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]
    (pb : B →ₐ[ℂ] C) (f_conv g_conv : B)
    (hker : RingHom.ker pb.toRingHom = Ideal.span ({f_conv} : Set B))
    (hmul_inj : Function.Injective (LinearMap.mulLeft ℂ (pb g_conv)))
    (hCR_fin : Module.length ℂ (C ⧸ pb.range.toSubmodule) ≠ ⊤) :
    Module.length ℂ (B ⧸ Ideal.span ({f_conv, g_conv} : Set B)) =
      Module.length ℂ (C ⧸ (Ideal.span ({pb g_conv} : Set C)).restrictScalars ℂ) := by
  let R_sub : Submodule ℂ C := pb.range.toSubmodule
  let g_val : C := pb g_conv
  let gC : Submodule ℂ C := (Ideal.span ({g_val} : Set C)).restrictScalars ℂ
  let mul_g : C →ₗ[ℂ] C := LinearMap.mulLeft ℂ g_val
  let gR : Submodule ℂ C := R_sub.map mul_g
  let gR_in_R : Submodule ℂ R_sub := gR.comap R_sub.subtype
  have hgR_le_R : gR ≤ R_sub := by
    rintro _ ⟨r, hr, rfl⟩
    exact pb.range.mul_mem ⟨g_conv, rfl⟩ hr
  have hgR_le_gC : gR ≤ gC := by
    rintro _ ⟨r, _, rfl⟩
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  let φ : B →ₗ[ℂ] (R_sub ⧸ gR_in_R) :=
    gR_in_R.mkQ.comp (pb.rangeRestrict.toLinearMap)
  have hφ_surj : Function.Surjective φ :=
    (Submodule.mkQ_surjective gR_in_R).comp pb.rangeRestrict_surjective
  have hφ_ker : LinearMap.ker φ =
      (Ideal.span ({f_conv, g_conv} : Set B)).restrictScalars ℂ := by
    ext a
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem]
    change Submodule.Quotient.mk (pb.rangeRestrict a) = (0 : R_sub ⧸ gR_in_R) ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Ideal.mem_span_pair]
    change pb a ∈ gR ↔ _
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, hab⟩
      have hsub : pb (a - b * g_conv) = 0 := by
        simp only [map_sub, map_mul]
        change pb a - pb b * g_val = 0
        have h1 : g_val * pb b = pb a := hab
        rw [← h1]
        ring
      have hker_f : a - b * g_conv ∈ Ideal.span ({f_conv} : Set B) := by
        rw [← hker]
        exact hsub
      rw [Ideal.mem_span_singleton] at hker_f
      rcases hker_f with ⟨c, hc⟩
      refine ⟨c, b, ?_⟩
      linear_combination -hc
    · rintro ⟨c, b, hab⟩
      refine ⟨pb b, ⟨b, rfl⟩, ?_⟩
      have hf0 : pb f_conv = 0 := by
        have : f_conv ∈ RingHom.ker pb.toRingHom := by
          rw [hker]; exact Ideal.subset_span rfl
        exact this
      change g_val * pb b = pb a
      rw [← hab, map_add, map_mul, map_mul, hf0, mul_zero, zero_add, mul_comm]
  let e_an_R := Submodule.quotEquivOfEq _ _ hφ_ker.symm ≪≫ₗ φ.quotKerEquivOfSurjective hφ_surj
  have hlen1 : Module.length ℂ (B ⧸ Ideal.span ({f_conv, g_conv} : Set B)) =
      Module.length ℂ (R_sub ⧸ gR_in_R) := by
    change Module.length ℂ (B ⧸ (Ideal.span ({f_conv, g_conv} : Set B)).restrictScalars ℂ) = _
    exact e_an_R.length_eq
  have hchain1 := sub_quot_length_eq hgR_le_R
  have hchain2 := sub_quot_length_eq hgR_le_gC
  have he_CR_gCgR : (C ⧸ R_sub) ≃ₗ[ℂ] (gC ⧸ gR.comap gC.subtype) := by
    let ψ : C →ₗ[ℂ] (gC ⧸ gR.comap gC.subtype) :=
      { toFun := fun c ↦ Submodule.Quotient.mk ⟨g_val * c, Ideal.mul_mem_right c _ (Ideal.subset_span rfl)⟩
        map_add' := fun c₁ c₂ ↦ by
          rw [← Submodule.Quotient.mk_add]
          congr 1; apply Subtype.ext; exact mul_add g_val c₁ c₂
        map_smul' := fun k c ↦ by
          rw [← Submodule.Quotient.mk_smul]
          congr 1; apply Subtype.ext; exact mul_smul_comm k g_val c }
    have hψ_ker : LinearMap.ker ψ = R_sub := by
      ext c
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk _ = (0 : gC ⧸ gR.comap gC.subtype) ↔ c ∈ R_sub
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      change g_val * c ∈ gR ↔ c ∈ R_sub
      constructor
      · rintro ⟨r, hr, hrc⟩
        have hrc' : r = c := hmul_inj hrc
        rwa [← hrc']
      · intro hc
        exact ⟨c, hc, rfl⟩
    have hψ_surj : Function.Surjective ψ := by
      intro y
      induction y using Quotient.inductionOn' with
      | h x =>
        rcases x with ⟨z, hz⟩
        rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hz
        rcases hz with ⟨c, rfl⟩
        exact ⟨c, rfl⟩
    exact Submodule.quotEquivOfEq _ _ hψ_ker.symm ≪≫ₗ ψ.quotKerEquivOfSurjective hψ_surj
  have heq_len : Module.length ℂ (R_sub ⧸ gR_in_R) + Module.length ℂ (C ⧸ R_sub) =
      Module.length ℂ (C ⧸ R_sub) + Module.length ℂ (C ⧸ gC) := by
    rw [← hchain1, hchain2, ← he_CR_gCgR.length_eq]
  rw [add_comm (Module.length ℂ (C ⧸ R_sub))] at heq_len
  rw [hlen1]
  exact WithTop.add_right_cancel hCR_fin heq_len

end OMA.P_mo_361856

theorem OMA.solution : type_of% @OMA.S_mo_361856.main := by
  intro p f g n _ _ _ ν hfin
  let f' := centered p f
  let g' := centered p g
  rw [OMA.P_mo_361856.algQuot_equiv_analyticQuot f' g' hfin]
  have hfin_an : Module.length ℂ (PlaneAnalytic ⧸
      Ideal.span ({polyToConv (Fin 2) f', polyToConv (Fin 2) g'} : Set PlaneAnalytic)) ≠ ⊤ := by
    rw [← OMA.P_mo_361856.algQuot_equiv_analyticQuot f' g' hfin]
    exact hfin
  let g_conv : PlaneAnalytic := polyToConv (Fin 2) g'
  let g_val : Discs n := ν.pullback g_conv
  have hg_ne : ∀ i : Fin n, g_val i ≠ 0 := by
    intro i hi
    obtain ⟨j, hj⟩ := ν.nonconstant i
    let s : ↥(convergent Unit) := ν.pullback (coord j) i
    have hs_ne : s ≠ 0 := fun h0 ↦ hj (congrArg Subtype.val h0)
    have hs0 : PowerSeries.constantCoeff (s.val : PowerSeries ℂ) = 0 := ν.at_origin i j
    let ev : PlaneAnalytic →ₗ[ℂ] ↥(convergent Unit) :=
      { toFun := fun a ↦ ν.pullback a i
        map_add' := fun a b ↦ by simp [map_add]
        map_smul' := fun c a ↦ by simp [map_smul] }
    have hev_ker : (Ideal.span ({polyToConv (Fin 2) f', g_conv} : Set PlaneAnalytic)).restrictScalars ℂ ≤
        LinearMap.ker ev := by
      intro a ha
      rw [Submodule.restrictScalars_mem, Ideal.mem_span_pair] at ha
      rcases ha with ⟨u, v, rfl⟩
      have hf0 : ν.pullback (polyToConv (Fin 2) f') = 0 := by
        have : polyToConv (Fin 2) f' ∈ RingHom.ker ν.pullback.toRingHom := by
          rw [ν.kernel]; exact Ideal.subset_span rfl
        exact this
      change ν.pullback (u * polyToConv (Fin 2) f' + v * g_conv) i = 0
      simp only [map_add, map_mul, hf0, mul_zero, zero_add]
      change ν.pullback v i * g_val i = 0
      rw [hi, mul_zero]
    let evQ : (PlaneAnalytic ⧸ (Ideal.span ({polyToConv (Fin 2) f', g_conv} : Set PlaneAnalytic)).restrictScalars ℂ) →ₗ[ℂ]
        ↥(convergent Unit) :=
      Submodule.liftQ _ ev hev_ker
    have hli : LinearIndependent ℂ (fun m : ℕ ↦
        Submodule.Quotient.mk (p := (Ideal.span ({polyToConv (Fin 2) f', g_conv} : Set PlaneAnalytic)).restrictScalars ℂ)
          (coord j ^ m)) := by
      have hcomp : (fun m : ℕ ↦ s ^ m) = evQ ∘ (fun m : ℕ ↦
          Submodule.Quotient.mk (p := (Ideal.span ({polyToConv (Fin 2) f', g_conv} : Set PlaneAnalytic)).restrictScalars ℂ)
            (coord j ^ m)) := by
        funext m
        change s ^ m = ν.pullback (coord j ^ m) i
        rw [map_pow]
        rfl
      have hli_s := OMA.P_mo_361856.powers_linearIndependent hs_ne hs0
      rw [hcomp] at hli_s
      exact LinearIndependent.of_comp evQ hli_s
    have hle_top := Module.length_le_of_injective _ (linearIndependent_iff_injective_finsuppLinearCombination.mp hli)
    rw [Module.length_finsupp, ENat.card_eq_top_of_infinite] at hle_top
    have h1 : Module.length ℂ ℂ = 1 := by rw [Module.length_eq_finrank]; simp
    rw [h1, mul_one, top_le_iff] at hle_top
    exact hfin_an hle_top
  have hmul_g_inj : Function.Injective (LinearMap.mulLeft ℂ g_val) := by
    intro a b hab
    funext i
    have hi : g_val i * a i = g_val i * b i := congrFun hab i
    have hi_val : (g_val i).val * (a i).val = (g_val i).val * (b i).val := congrArg Subtype.val hi
    have hgi_val : (g_val i).val ≠ 0 := fun h0 ↦ hg_ne i (Subtype.ext h0)
    have hmul_eq : (a i).val = (b i).val := mul_left_cancel₀ hgi_val hi_val
    exact Subtype.ext hmul_eq
  have hCR_fin : Module.length ℂ (Discs n ⧸ ν.pullback.range.toSubmodule) ≠ ⊤ := by
    obtain ⟨d, hd_ne, hd_cond⟩ := ν.conductor
    have hd_le : (Ideal.span ({ν.pullback d} : Set (Discs n))).restrictScalars ℂ ≤ ν.pullback.range.toSubmodule := by
      intro x hx
      rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hx
      rcases hx with ⟨b, rfl⟩
      obtain ⟨a, ha⟩ := hd_cond b
      exact ⟨a, ha⟩
    have hle := Module.length_le_of_surjective (Submodule.factor hd_le) (Submodule.factor_surjective hd_le)
    have hlen_d := OMA.P_mo_361856.pi_quot_length (ν.pullback d) hd_ne
    have hne_top : Module.length ℂ (Discs n ⧸ (Ideal.span ({ν.pullback d} : Set (Discs n))).restrictScalars ℂ) ≠ ⊤ := by
      rw [hlen_d]
      exact WithTop.sum_ne_top.mpr fun i _ ↦ ENat.coe_ne_top _
    exact ne_top_of_le_ne_top hne_top hle
  rw [OMA.P_mo_361856.conductor_length_eq ν.pullback (polyToConv (Fin 2) f') g_conv ν.kernel hmul_g_inj hCR_fin]
  rw [OMA.P_mo_361856.pi_quot_length g_val hg_ne]
  apply Finset.sum_congr rfl
  intro i _
  simpa [g_val, g_conv] using (OMA.P_mo_361856.evalUnivar_analyticOrderAt (hg_ne i)).symm

