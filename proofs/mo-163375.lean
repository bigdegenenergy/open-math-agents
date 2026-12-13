import OMAStatements.S_mo_163375
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open OMA.S_mo_163375

namespace OMA.P_mo_163375

def Bmat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -1; 1, 1]

def Amat (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I, 0; t, -Complex.I]

lemma Bmat_det : Bmat.det = 1 := by
  simp [Bmat, Matrix.det_fin_two]

lemma Amat_det (t : ℂ) : (Amat t).det = 1 := by
  simp [Amat, Matrix.det_fin_two]

def B_sl : SL2C :=
  ⟨Bmat, Bmat_det⟩

def A_sl (t : ℂ) : SL2C :=
  ⟨Amat t, Amat_det t⟩

def genMap (t : ℂ) : Bool → SL2C
  | true => A_sl t
  | false => B_sl

lemma genMap_rel (t : ℂ) :
    ∀ r ∈ ({trefoilRel} : Set (FreeGroup Bool)), FreeGroup.lift (genMap t) r = 1 := by
  intro r hr
  rw [Set.mem_singleton_iff] at hr
  subst hr
  simp only [trefoilRel, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, genMap]
  have hsq : A_sl t ^ 2 = B_sl ^ 3 := by
    apply Subtype.ext
    change Amat t ^ 2 = Bmat ^ 3
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [Amat, Bmat, pow_two, pow_succ, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring_nf
      try simp only [Complex.I_sq]
      try norm_num
      try ring
  rw [hsq, mul_inv_cancel]

noncomputable def σ (t : ℂ) : TrefoilGroup →* SL2C :=
  PresentedGroup.toGroup (genMap_rel t)

noncomputable def ρ : TrefoilGroup →* SL2C :=
  σ 0

def genA : TrefoilGroup :=
  PresentedGroup.of true

def genB : TrefoilGroup :=
  PresentedGroup.of false

lemma σ_genA (t : ℂ) : σ t genA = A_sl t := by
  simp [σ, genA, genMap]

lemma σ_genB (t : ℂ) : σ t genB = B_sl := by
  simp [σ, genB, genMap]

lemma ρ_genA : ρ genA = A_sl 0 :=
  σ_genA 0

lemma ρ_genB : ρ genB = B_sl :=
  σ_genB 0

private lemma sl_inv_val (M : SL2C) : (M⁻¹).1 = Matrix.adjugate M.1 := rfl
private lemma sl_mul_val (M N : SL2C) : (M * N).1 = M.1 * N.1 := rfl

lemma genA_sq_eq_genB_cube : genA ^ 2 = genB ^ 3 := by
  have hmem : FreeGroup.of true ^ (2 : ℕ) * (FreeGroup.of false ^ (3 : ℕ))⁻¹ ∈
      ({trefoilRel} : Set (FreeGroup Bool)) :=
    Set.mem_singleton trefoilRel
  have heq := PresentedGroup.mk_eq_mk_of_mul_inv_mem hmem
  simpa only [genA, genB, PresentedGroup.of, map_pow] using heq

lemma ρ_isNonAbelian : IsNonAbelian ρ := by
  refine ⟨genA, genB, ?_⟩
  intro h
  have h01 := congr_arg (fun M : SL2C => M.1 0 1) h
  rw [sl_mul_val, sl_mul_val, ρ_genA, ρ_genB] at h01
  simp [A_sl, B_sl, Amat, Bmat, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have him := congr_arg Complex.im h01
  norm_num at him

lemma σ_isIrreducible (t : ℂ) (ht : ‖t‖ < 1) : IsIrreducible (σ t) := by
  intro v hv
  by_contra! h
  obtain ⟨c₁, hc₁⟩ := h genA
  obtain ⟨c₂, hc₂⟩ := h genB
  rw [σ_genA] at hc₁
  rw [σ_genB] at hc₂
  have hA0 : Complex.I * v 0 = c₁ * v 0 := by
    have := congr_fun hc₁ 0
    simpa [A_sl, Amat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hA1 : t * v 0 - Complex.I * v 1 = c₁ * v 1 := by
    have := congr_fun hc₁ 1
    simpa [A_sl, Amat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using this
  have hB0 : -v 1 = c₂ * v 0 := by
    have := congr_fun hc₂ 0
    simpa [B_sl, Bmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hB1 : v 0 + v 1 = c₂ * v 1 := by
    have := congr_fun hc₂ 1
    simpa [B_sl, Bmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hv₀ : v 0 ≠ 0 := by
    intro h0
    have hv1 : v 1 = 0 := by
      have : -v 1 = 0 := by simpa [h0] using hB0
      exact neg_eq_zero.mp this
    apply hv
    ext i
    fin_cases i <;> assumption
  have hc1_eq : c₁ = Complex.I := by
    have : (Complex.I - c₁) * v 0 = 0 := by linear_combination hA0
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hv₀)).symm
  have hlin : 2 * Complex.I * v 1 = t * v 0 := by
    rw [hc1_eq] at hA1
    linear_combination -hA1
  have hquad : v 0 ^ 2 + v 0 * v 1 + v 1 ^ 2 = 0 := by
    linear_combination v 0 * hB1 - v 1 * hB0
  have hpoly : (t ^ 2 + 2 * Complex.I * t - 4) * v 0 ^ 2 = 0 := by
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -4 * hquad + (-2 * Complex.I * v 0 - t * v 0 - 2 * Complex.I * v 1) * hlin +
      4 * (v 0 * v 1 + v 1 ^ 2) * hI
  have hroot : t ^ 2 + 2 * Complex.I * t = 4 := by
    have := (mul_eq_zero.mp hpoly).resolve_right (pow_ne_zero 2 hv₀)
    exact sub_eq_zero.mp this
  have hnorm : ‖t ^ 2 + 2 * Complex.I * t‖ < 4 := by
    calc
      ‖t ^ 2 + 2 * Complex.I * t‖ ≤ ‖t ^ 2‖ + ‖2 * Complex.I * t‖ := norm_add_le _ _
      _ = ‖t‖ ^ 2 + 2 * ‖t‖ := by
          simp [norm_pow, norm_mul, Complex.norm_I]
      _ < 1 ^ 2 + 2 * 1 := by
          have h0 : 0 ≤ ‖t‖ := norm_nonneg t
          nlinarith
      _ = 3 := by norm_num
      _ < 4 := by norm_num
  rw [hroot] at hnorm
  norm_num at hnorm

lemma σ_entries_analytic (g : TrefoilGroup) :
    ∀ i j : Fin 2, AnalyticOnNhd ℂ (fun t => (σ t g).1 i j) Set.univ := by
  let H : Subgroup TrefoilGroup :=
    { carrier := {g | ∀ i j : Fin 2, AnalyticOnNhd ℂ (fun t => (σ t g).1 i j) Set.univ}
      one_mem' := by
        intro i j
        have h1 : ∀ t : ℂ, (σ t 1).1 i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
          intro t; rw [map_one]; rfl
        simp_rw [h1, Matrix.one_apply]
        exact analyticOnNhd_const
      mul_mem' := by
        intro g₁ g₂ hg₁ hg₂ i j
        simp only [map_mul, sl_mul_val, Matrix.mul_apply, Fin.sum_univ_two]
        exact ((hg₁ i 0).mul (hg₂ 0 j)).add ((hg₁ i 1).mul (hg₂ 1 j))
      inv_mem' := by
        intro g hg i j
        have hcoe : ∀ t, ((σ t g⁻¹).1) i j =
            Matrix.adjugate (σ t g).1 i j := by
          intro t
          rw [map_inv, sl_inv_val]
        simp_rw [hcoe, Matrix.adjugate_fin_two]
        fin_cases i <;> fin_cases j
        · exact hg 1 1
        · exact (hg 0 1).neg
        · exact (hg 1 0).neg
        · exact hg 0 0 }
  change g ∈ H
  refine PresentedGroup.generated_by ({trefoilRel} : Set (FreeGroup Bool)) H ?_ g
  intro b
  cases b
  · intro i j
    have hconst : (fun t => (σ t (PresentedGroup.of false)).1 i j) = fun _ => Bmat i j := by
      ext t
      change (σ t genB).1 i j = Bmat i j
      rw [σ_genB]
      rfl
    rw [hconst]
    exact analyticOnNhd_const
  · intro i j
    have hgen : (fun t => (σ t (PresentedGroup.of true)).1 i j) = fun t => Amat t i j := by
      ext t
      change (σ t genA).1 i j = Amat t i j
      rw [σ_genA]
      rfl
    rw [hgen]
    fin_cases i <;> fin_cases j
    · exact analyticOnNhd_const
    · exact analyticOnNhd_const
    · exact analyticOnNhd_id
    · exact analyticOnNhd_const

lemma σ_char_analytic (g : TrefoilGroup) :
    AnalyticOnNhd ℂ (fun t => charOf (σ t) g) (Metric.ball 0 1) := by
  have h00 := (σ_entries_analytic g 0 0).mono (Set.subset_univ (Metric.ball 0 1))
  have h11 := (σ_entries_analytic g 1 1).mono (Set.subset_univ (Metric.ball 0 1))
  have hsum : (fun t => charOf (σ t) g) = fun t => (σ t g).1 0 0 + (σ t g).1 1 1 := by
    ext t
    simp [charOf, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  rw [hsum]
  exact h00.add h11

lemma char_ab (t : ℂ) : charOf (σ t) (genA * genB) = -t - Complex.I := by
  rw [charOf, map_mul, σ_genA, σ_genB, sl_mul_val]
  simp [A_sl, B_sl, Amat, Bmat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma IsAdCocycle_zero_of_gens {u : TrefoilGroup → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : IsAdCocycle ρ u) (ha : u genA = 0) (hb : u genB = 0) :
    ∀ g : TrefoilGroup, u g = 0 := by
  have h1 : u 1 = 0 := by
    have hmul := hu.2 1 1
    simp only [mul_one, map_one, inv_one] at hmul
    rw [show (1 : SL2C).1 = 1 from rfl, one_mul, mul_one] at hmul
    have hadd : u 1 + u 1 = u 1 + 0 := by rw [add_zero]; exact hmul.symm
    exact add_left_cancel hadd
  let H : Subgroup TrefoilGroup :=
    { carrier := {g | u g = 0}
      one_mem' := h1
      mul_mem' := by
        intro g₁ g₂ hg₁ hg₂
        change u g₁ = 0 at hg₁
        change u g₂ = 0 at hg₂
        change u (g₁ * g₂) = 0
        rw [hu.2 g₁ g₂, hg₁, hg₂]
        simp
      inv_mem' := by
        intro g hg
        change u g = 0 at hg
        change u g⁻¹ = 0
        have hmul := hu.2 g g⁻¹
        rw [mul_inv_cancel, h1, hg, zero_add] at hmul
        have hleft : (ρ g)⁻¹.1 * ((ρ g).1 * u g⁻¹ * (ρ g)⁻¹.1) * (ρ g).1 =
            (ρ g)⁻¹.1 * 0 * (ρ g).1 := by
          rw [← hmul]
        have hL : (ρ g)⁻¹.1 * (ρ g).1 = 1 := by
          rw [← sl_mul_val, inv_mul_cancel]; rfl
        have hR : (ρ g)⁻¹.1 * (ρ g).1 = 1 := hL
        calc
          u g⁻¹ = 1 * u g⁻¹ * 1 := by simp
          _ = ((ρ g)⁻¹.1 * (ρ g).1) * u g⁻¹ * ((ρ g)⁻¹.1 * (ρ g).1) := by rw [hL]
          _ = (ρ g)⁻¹.1 * ((ρ g).1 * u g⁻¹ * (ρ g)⁻¹.1) * (ρ g).1 := by
              simp only [Matrix.mul_assoc]
          _ = (ρ g)⁻¹.1 * 0 * (ρ g).1 := hleft
          _ = 0 := by simp }
  intro g
  exact PresentedGroup.generated_by ({trefoilRel} : Set (FreeGroup Bool)) H
    (fun b => by cases b <;> [exact hb; exact ha]) g

private lemma rhoA_val : (ρ genA).1 = !![Complex.I, 0; 0, -Complex.I] := by
  simp [ρ_genA, A_sl, Amat]

private lemma rhoA_inv_val : (ρ genA)⁻¹.1 = !![-Complex.I, 0; 0, Complex.I] := by
  rw [ρ_genA]
  change Matrix.adjugate (Amat 0) = _
  rw [Amat, Matrix.adjugate_fin_two_of]
  simp

private lemma rhoB_val : (ρ genB).1 = !![0, -1; 1, 1] := by
  simp [ρ_genB, B_sl, Bmat]

private lemma rhoB_inv_val : (ρ genB)⁻¹.1 = !![1, 1; -1, 0] := by
  rw [ρ_genB]
  change Matrix.adjugate Bmat = _
  rw [Bmat, Matrix.adjugate_fin_two_of]
  norm_num

private lemma rhoB2_val : (ρ (genB ^ 2)).1 = !![-1, -1; 1, 0] := by
  rw [pow_two, map_mul, ρ_genB]
  change Bmat * Bmat = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Bmat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma rhoB2_inv_val : (ρ (genB ^ 2))⁻¹.1 = !![0, 1; -1, -1] := by
  rw [pow_two, map_mul, ρ_genB]
  change Matrix.adjugate (Bmat * Bmat) = _
  have hB2 : Bmat * Bmat = !![-1, -1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Bmat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [hB2, Matrix.adjugate_fin_two_of]
  norm_num

private lemma rhoAB_val : (ρ (genA * genB)).1 = !![0, -Complex.I; -Complex.I, -Complex.I] := by
  rw [map_mul, ρ_genA, ρ_genB]
  change Amat 0 * Bmat = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Amat, Bmat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]

private lemma rhoAB_inv_val : (ρ (genA * genB))⁻¹.1 = !![-Complex.I, Complex.I; Complex.I, 0] := by
  rw [map_mul, ρ_genA, ρ_genB]
  change Matrix.adjugate (Amat 0 * Bmat) = _
  have hAB : Amat 0 * Bmat = !![0, -Complex.I; -Complex.I, -Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Amat, Bmat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]
  rw [hAB, Matrix.adjugate_fin_two_of]
  simp

lemma exp_add_eq_exp_mul_of_hom
    {u : ℕ → TrefoilGroup → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ n, IsAdCocycle ρ (u n))
    {ε : ℝ}
    (hsum : ∀ (g : TrefoilGroup) (t : ℂ), ‖t‖ < ε → Summable (fun n : ℕ => (t ^ (n + 1)) • u n g))
    (hhom : ∀ (t : ℂ), ‖t‖ < ε → ∀ (g₁ g₂ : TrefoilGroup),
      expLift u ρ t (g₁ * g₂) = expLift u ρ t g₁ * expLift u ρ t g₂)
    (g₁ g₂ : TrefoilGroup) (t : ℂ) (ht : ‖t‖ < ε) :
    NormedSpace.exp ((∑' n : ℕ, (t ^ (n + 1)) • u n g₁) +
        (ρ g₁).1 * (∑' n : ℕ, (t ^ (n + 1)) • u n g₂) * (ρ g₁)⁻¹.1) =
      NormedSpace.exp (∑' n : ℕ, (t ^ (n + 1)) • u n g₁) *
        NormedSpace.exp ((ρ g₁).1 * (∑' n : ℕ, (t ^ (n + 1)) • u n g₂) * (ρ g₁)⁻¹.1) := by
  have h1 : (∑' n : ℕ, (t ^ (n + 1)) • u n (g₁ * g₂)) =
      (∑' n : ℕ, (t ^ (n + 1)) • u n g₁) +
        (ρ g₁).1 * (∑' n : ℕ, (t ^ (n + 1)) • u n g₂) * (ρ g₁)⁻¹.1 := by
    have hcoc : (fun n : ℕ => (t ^ (n + 1)) • u n (g₁ * g₂)) =
        fun n => (t ^ (n + 1)) • u n g₁ +
          (ρ g₁).1 * ((t ^ (n + 1)) • u n g₂) * (ρ g₁)⁻¹.1 := by
      ext n
      rw [(hu n).2 g₁ g₂, smul_add, Matrix.mul_smul, Matrix.smul_mul]
    rw [hcoc]
    have hs1 := hsum g₁ t ht
    have hs2 : Summable (fun n : ℕ => (ρ g₁).1 * ((t ^ (n + 1)) • u n g₂) * (ρ g₁)⁻¹.1) :=
      ((hsum g₂ t ht).mul_left (ρ g₁).1).mul_right (ρ g₁)⁻¹.1
    rw [hs1.tsum_add hs2]
    congr 1
    rw [((hsum g₂ t ht).mul_left (ρ g₁).1).tsum_mul_right (ρ g₁)⁻¹.1,
      (hsum g₂ t ht).tsum_mul_left (ρ g₁).1]
  have hunit : ((ρ g₁).1 * (ρ g₁)⁻¹.1 = 1) ∧ ((ρ g₁)⁻¹.1 * (ρ g₁).1 = 1) := by
    constructor
    · rw [← sl_mul_val, mul_inv_cancel]; rfl
    · rw [← sl_mul_val, inv_mul_cancel]; rfl
  let Punit : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨(ρ g₁).1, (ρ g₁)⁻¹.1, hunit.1, hunit.2⟩
  have hconj : NormedSpace.exp ((ρ g₁).1 * (∑' n : ℕ, (t ^ (n + 1)) • u n g₂) * (ρ g₁)⁻¹.1) =
      (ρ g₁).1 * NormedSpace.exp (∑' n : ℕ, (t ^ (n + 1)) • u n g₂) * (ρ g₁)⁻¹.1 := by
    exact Matrix.exp_units_conj Punit _
  have hhom_t := hhom t ht g₁ g₂
  simp only [expLift, map_mul, sl_mul_val] at hhom_t
  have hcancel : NormedSpace.exp (∑' n : ℕ, (t ^ (n + 1)) • u n (g₁ * g₂)) *
      ((ρ g₁).1 * (ρ g₂).1) * ((ρ g₂)⁻¹.1 * (ρ g₁)⁻¹.1) =
      (NormedSpace.exp (∑' n : ℕ, (t ^ (n + 1)) • u n g₁) * (ρ g₁).1 *
        (NormedSpace.exp (∑' n : ℕ, (t ^ (n + 1)) • u n g₂) * (ρ g₂).1)) *
        ((ρ g₂)⁻¹.1 * (ρ g₁)⁻¹.1) := by
    rw [hhom_t]
  have h2unit : (ρ g₂).1 * (ρ g₂)⁻¹.1 = 1 := by
    rw [← sl_mul_val, mul_inv_cancel]; rfl
  have hcancel' : NormedSpace.exp (∑' n : ℕ, (t ^ (n + 1)) • u n (g₁ * g₂)) =
      NormedSpace.exp (∑' n : ℕ, (t ^ (n + 1)) • u n g₁) *
        ((ρ g₁).1 * NormedSpace.exp (∑' n : ℕ, (t ^ (n + 1)) • u n g₂) * (ρ g₁)⁻¹.1) := by
    calc
      NormedSpace.exp (∑' n : ℕ, (t ^ (n + 1)) • u n (g₁ * g₂))
        = NormedSpace.exp (∑' n : ℕ, (t ^ (n + 1)) • u n (g₁ * g₂)) *
            ((ρ g₁).1 * ((ρ g₂).1 * (ρ g₂)⁻¹.1) * (ρ g₁)⁻¹.1) := by
          rw [h2unit, mul_one, hunit.1, mul_one]
      _ = NormedSpace.exp (∑' n : ℕ, (t ^ (n + 1)) • u n (g₁ * g₂)) *
            ((ρ g₁).1 * (ρ g₂).1) * ((ρ g₂)⁻¹.1 * (ρ g₁)⁻¹.1) := by
          simp only [Matrix.mul_assoc]
      _ = (NormedSpace.exp (∑' n : ℕ, (t ^ (n + 1)) • u n g₁) * (ρ g₁).1 *
            (NormedSpace.exp (∑' n : ℕ, (t ^ (n + 1)) • u n g₂) * (ρ g₂).1)) *
            ((ρ g₂)⁻¹.1 * (ρ g₁)⁻¹.1) := hcancel
      _ = NormedSpace.exp (∑' n : ℕ, (t ^ (n + 1)) • u n g₁) *
            ((ρ g₁).1 * NormedSpace.exp (∑' n : ℕ, (t ^ (n + 1)) • u n g₂) *
              ((ρ g₂).1 * (ρ g₂)⁻¹.1) * (ρ g₁)⁻¹.1) := by
          simp only [Matrix.mul_assoc]
      _ = NormedSpace.exp (∑' n : ℕ, (t ^ (n + 1)) • u n g₁) *
            ((ρ g₁).1 * NormedSpace.exp (∑' n : ℕ, (t ^ (n + 1)) • u n g₂) * (ρ g₁)⁻¹.1) := by
          rw [h2unit, mul_one]
  rw [← h1, hcancel', ← hconj]


lemma cocycle_comm_imp_zero {u : TrefoilGroup → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : IsAdCocycle ρ u)
    (hcomm : ∀ g₁ g₂ : TrefoilGroup,
      u g₁ * ((ρ g₁).1 * u g₂ * (ρ g₁)⁻¹.1) = ((ρ g₁).1 * u g₂ * (ρ g₁)⁻¹.1) * u g₁) :
    u genA = 0 ∧ u genB = 0 := by
  let a1 := u genA 0 0
  let a2 := u genA 0 1
  let a3 := u genA 1 0
  let b1 := u genB 0 0
  let b2 := u genB 0 1
  let b3 := u genB 1 0
  have htra : u genA 1 1 = -a1 := by
    have ht := hu.1 genA
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at ht
    exact eq_neg_of_add_eq_zero_right ht
  have htrb : u genB 1 1 = -b1 := by
    have ht := hu.1 genB
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at ht
    exact eq_neg_of_add_eq_zero_right ht
  have hrel : u (genA ^ 2) = u (genB ^ 3) := by rw [genA_sq_eq_genB_cube]
  have hua2 : u (genA ^ 2) = u genA + (ρ genA).1 * u genA * (ρ genA)⁻¹.1 := by
    rw [pow_two, hu.2 genA genA]
  have hub3 : u (genB ^ 3) = u genB + (ρ genB).1 * u genB * (ρ genB)⁻¹.1 +
      (ρ (genB ^ 2)).1 * u genB * (ρ (genB ^ 2))⁻¹.1 := by
    have h2 : u (genB ^ 2) = u genB + (ρ genB).1 * u genB * (ρ genB)⁻¹.1 := by
      rw [pow_two, hu.2 genB genB]
    have hmul2 : (ρ (genB ^ 2)).1 = (ρ genB).1 * (ρ genB).1 := by
      rw [pow_two, map_mul, sl_mul_val]
    have hinv2 : (ρ (genB ^ 2))⁻¹.1 = (ρ genB)⁻¹.1 * (ρ genB)⁻¹.1 := by
      rw [pow_two, map_mul, mul_inv_rev, sl_mul_val]
    rw [pow_succ' genB 2, hu.2 genB (genB ^ 2), h2, hmul2, hinv2]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_assoc]
  rw [hua2, hub3] at hrel
  have hrel01 : (u genA + (ρ genA).1 * u genA * (ρ genA)⁻¹.1) 0 1 =
      (u genB + (ρ genB).1 * u genB * (ρ genB)⁻¹.1 +
        (ρ (genB ^ 2)).1 * u genB * (ρ (genB ^ 2))⁻¹.1) 0 1 := by
    rw [hrel]
  have hrel00 : (u genA + (ρ genA).1 * u genA * (ρ genA)⁻¹.1) 0 0 =
      (u genB + (ρ genB).1 * u genB * (ρ genB)⁻¹.1 +
        (ρ (genB ^ 2)).1 * u genB * (ρ (genB ^ 2))⁻¹.1) 0 0 := by
    rw [hrel]
  have hb1 : b1 = b2 - b3 := by
    rw [rhoA_val, rhoA_inv_val, rhoB_val, rhoB_inv_val, rhoB2_val, rhoB2_inv_val] at hrel01
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hrel01
    rw [htrb] at hrel01
    ring_nf at hrel01
    simp only [Complex.I_sq] at hrel01
    linear_combination hrel01 / 2
  have hb1' : u genB 0 0 = b2 - b3 := hb1
  have ha1 : a1 = 0 := by
    rw [rhoA_val, rhoA_inv_val, rhoB_val, rhoB_inv_val, rhoB2_val, rhoB2_inv_val] at hrel00
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hrel00
    rw [htrb, hb1, hb1'] at hrel00
    ring_nf at hrel00
    simp only [Complex.I_sq] at hrel00
    linear_combination hrel00 / 2
  have hbb := hcomm genB genB
  have hab := hcomm genA genB
  have habab := hcomm (genA * genB) (genA * genB)
  have hbb00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hbb
  have hab01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hab
  have hab10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hab
  have habab00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) habab
  have habab10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) habab
  rw [hu.2 genA genB] at habab00 habab10
  have ha1' : u genA 0 0 = 0 := ha1
  have eq_bb : b2 ^ 2 - b2 * b3 + b3 ^ 2 = 0 := by
    rw [rhoB_val, rhoB_inv_val] at hbb00
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hbb00
    rw [htrb, hb1, hb1'] at hbb00
    linear_combination hbb00
  have eq_ab01 : a2 * (b2 - b3) = 0 := by
    rw [rhoA_val, rhoA_inv_val] at hab01
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hab01
    rw [htra, htrb, ha1, hb1, ha1', hb1'] at hab01
    ring_nf at hab01
    simp only [Complex.I_sq] at hab01
    linear_combination -hab01 / 2
  have eq_ab10 : a3 * (b2 - b3) = 0 := by
    rw [rhoA_val, rhoA_inv_val] at hab10
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hab10
    rw [htra, htrb, ha1, hb1, ha1', hb1'] at hab10
    ring_nf at hab10
    simp only [Complex.I_sq] at hab10
    linear_combination hab10 / 2
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  have hI6 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Complex.I_sq]; norm_num
  have eq_abab00 : a2 ^ 2 - a2 * a3 - 4 * a2 * b2 + 3 * a2 * b3 - a3 ^ 2 + a3 * b2 + 2 * a3 * b3 +
      3 * b2 ^ 2 - 3 * b2 * b3 - b3 ^ 2 = 0 := by
    rw [rhoAB_val, rhoAB_inv_val, rhoA_val, rhoA_inv_val] at habab00
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at habab00
    rw [htra, htrb, ha1, hb1, ha1', hb1'] at habab00
    ring_nf at habab00
    simp only [Complex.I_sq, hI4, hI6] at habab00
    linear_combination habab00
  have eq_abab10 : a2 * b2 - a2 * b3 + a3 ^ 2 - 2 * a3 * b3 - 3 * b2 ^ 2 + 5 * b2 * b3 - b3 ^ 2 = 0 := by
    rw [rhoAB_val, rhoAB_inv_val, rhoA_val, rhoA_inv_val] at habab10
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at habab10
    rw [htra, htrb, ha1, hb1, ha1', hb1'] at habab10
    ring_nf at habab10
    simp only [Complex.I_sq, hI4, hI6] at habab10
    linear_combination -habab10 / 2
  have hb23 : b2 = b3 := by
    by_contra hne
    have hsub : b2 - b3 ≠ 0 := sub_ne_zero.mpr hne
    have ha2 : a2 = 0 := (mul_eq_zero.mp eq_ab01).resolve_right hsub
    have ha3 : a3 = 0 := (mul_eq_zero.mp eq_ab10).resolve_right hsub
    rw [ha2, ha3] at eq_abab00
    have hb3_sq : b3 ^ 2 = 0 := by
      linear_combination -(eq_abab00 - 3 * eq_bb) / 4
    have hb3 : b3 = 0 := sq_eq_zero_iff.mp hb3_sq
    rw [hb3] at eq_bb
    have hb2 : b2 = 0 := sq_eq_zero_iff.mp (by linear_combination eq_bb)
    exact hne (by rw [hb2, hb3])
  have hb3 : b3 = 0 := by
    rw [hb23] at eq_bb
    exact sq_eq_zero_iff.mp (by linear_combination eq_bb)
  have hb2 : b2 = 0 := hb23.trans hb3
  have ha3 : a3 = 0 := by
    rw [hb2, hb3] at eq_abab10
    exact sq_eq_zero_iff.mp (by linear_combination eq_abab10)
  have ha2 : a2 = 0 := by
    rw [hb2, hb3, ha3] at eq_abab00
    exact sq_eq_zero_iff.mp (by linear_combination eq_abab00)
  have hb1_0 : b1 = 0 := by rw [hb1, hb2, hb3, sub_self]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [a1, a2, a3, htra, ha1, ha2, ha3]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [b1, b2, b3, htrb, hb1_0, hb2, hb3]

section NormBounds
open scoped Matrix.Norms.Operator

private lemma two_pow_le_factorial_add_three (m : ℕ) : 2 ^ m ≤ (m + 3).factorial := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ', Nat.add_right_comm, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private lemma norm_exp_sub_quad_le_gen {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
    (Z : 𝔸) (hZ : ‖Z‖ ≤ 1) :
    ‖NormedSpace.exp Z - (1 + Z + (2⁻¹ : ℚ) • Z ^ 2)‖ ≤ 2 * ‖Z‖ ^ 3 := by
  rw [NormedSpace.exp_eq_tsum ℚ]
  dsimp only
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℚ) Z
  rw [← hs.sum_add_tsum_nat_add 3]
  have hsum3 : (∑ i ∈ Finset.range 3, ((Nat.factorial i : ℚ)⁻¹) • Z ^ i) = 1 + Z + (2⁻¹ : ℚ) • Z ^ 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum3, add_sub_cancel_left]
  have hterm : ∀ m : ℕ, ‖(((m + 3).factorial : ℚ)⁻¹) • Z ^ (m + 3)‖ ≤ ‖Z‖ ^ 3 * (2⁻¹ : ℝ) ^ m := by
    intro m
    rw [norm_smul, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_inv, Rat.cast_natCast]
    have hfac : (2 : ℝ) ^ m ≤ ((m + 3).factorial : ℝ) := by
      exact_mod_cast two_pow_le_factorial_add_three m
    have hinv_le : |(((m + 3).factorial : ℝ)⁻¹)| ≤ (2⁻¹ : ℝ) ^ m := by
      rw [abs_of_nonneg (by positivity), inv_pow]
      exact inv_anti₀ (by positivity) hfac
    have hpow : ‖Z ^ (m + 3)‖ ≤ ‖Z‖ ^ 3 := by
      calc
        ‖Z ^ (m + 3)‖ ≤ ‖Z‖ ^ (m + 3) := norm_pow_le' Z (by omega)
        _ = ‖Z‖ ^ 3 * ‖Z‖ ^ m := by rw [add_comm, pow_add]
        _ ≤ ‖Z‖ ^ 3 * 1 ^ m := by gcongr
        _ = ‖Z‖ ^ 3 := by simp
    calc
      |(((m + 3).factorial : ℝ)⁻¹)| * ‖Z ^ (m + 3)‖ ≤ (2⁻¹ : ℝ) ^ m * ‖Z‖ ^ 3 :=
          mul_le_mul hinv_le hpow (norm_nonneg _) (by positivity)
      _ = ‖Z‖ ^ 3 * (2⁻¹ : ℝ) ^ m := mul_comm _ _
  have hgeom : Summable (fun m : ℕ => ‖Z‖ ^ 3 * (2⁻¹ : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsn : Summable (fun m : ℕ => ‖(((m + 3).factorial : ℚ)⁻¹) • Z ^ (m + 3)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom
  calc
    ‖∑' m : ℕ, (((m + 3).factorial : ℚ)⁻¹) • Z ^ (m + 3)‖
      ≤ ∑' m : ℕ, ‖(((m + 3).factorial : ℚ)⁻¹) • Z ^ (m + 3)‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' m : ℕ, ‖Z‖ ^ 3 * (2⁻¹ : ℝ) ^ m := hsn.tsum_le_tsum hterm hgeom
    _ = ‖Z‖ ^ 3 * ∑' m : ℕ, (2⁻¹ : ℝ) ^ m := tsum_mul_left
    _ = ‖Z‖ ^ 3 * 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
    _ = 2 * ‖Z‖ ^ 3 := mul_comm _ _

private lemma norm_exp_sub_quad_le (Z : Matrix (Fin 2) (Fin 2) ℂ) (hZ : ‖Z‖ ≤ 1) :
    ‖NormedSpace.exp Z - (1 + Z + (2⁻¹ : ℚ) • Z ^ 2)‖ ≤ 2 * ‖Z‖ ^ 3 :=
  norm_exp_sub_quad_le_gen Z hZ

private lemma exists_bound_of_tendsto_zero (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (ht : Filter.Tendsto a Filter.atTop (nhds 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, a n ≤ B := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
  refine ⟨1 + ∑ i ∈ Finset.range N, a i, add_nonneg zero_le_one
    (Finset.sum_nonneg (fun i _ => ha i)), fun n => ?_⟩
  by_cases hn : n < N
  · have hle : a n ≤ ∑ i ∈ Finset.range N, a i :=
      Finset.single_le_sum (fun i _ => ha i) (Finset.mem_range.mpr hn)
    linarith
  · have hlt := hN n (Nat.le_of_not_lt hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha n)] at hlt
    have hs : 0 ≤ ∑ i ∈ Finset.range N, a i := Finset.sum_nonneg (fun i _ => ha i)
    linarith

private lemma tail_bound_of_summable
    {f : ℕ → Matrix (Fin 2) (Fin 2) ℂ} {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hf0 : ∀ n < k, f n = 0)
    (hsum : ∀ t : ℂ, ‖t‖ < ε → Summable (fun n : ℕ => (t ^ (n + 1)) • f n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → r ≤ ε / 4 →
      ‖(∑' n : ℕ, ((r : ℂ) ^ (n + 1)) • f n) - (r : ℂ) ^ (k + 1) • f k‖ ≤ C * r ^ (k + 2) := by
  have hhalf := (hsum ((ε / 2 : ℝ) : ℂ) (by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith)).tendsto_atTop_zero.norm
  have hhalf' : Filter.Tendsto (fun x => ‖(((ε / 2 : ℝ) : ℂ) ^ (x + 1)) • f x‖) Filter.atTop (nhds 0) := by
    simpa only [norm_zero] using hhalf
  obtain ⟨B, hB_nonneg, hB_le0⟩ := exists_bound_of_tendsto_zero _ (fun _ => norm_nonneg _) hhalf'
  have hB_le : ∀ n : ℕ, (ε / 2) ^ (n + 1) * ‖f n‖ ≤ B := by
    intro n
    have hnorm_eq : ‖(((ε / 2 : ℝ) : ℂ) ^ (n + 1)) • f n‖ = (ε / 2) ^ (n + 1) * ‖f n‖ := by
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [← hnorm_eq]
    exact hB_le0 n
  refine ⟨2 * B / (ε / 2) ^ (k + 2), by positivity, ?_⟩
  intro r hr0 hr4
  have hr_lt : ‖(r : ℂ)‖ < ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0]
    linarith
  have hs := hsum (r : ℂ) hr_lt
  rw [← hs.sum_add_tsum_nat_add (k + 1)]
  have hhead : (∑ i ∈ Finset.range (k + 1), ((r : ℂ) ^ (i + 1)) • f i) =
      ((r : ℂ) ^ (k + 1)) • f k := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by
      rw [hf0 i (Finset.mem_range.mp hi), smul_zero]), zero_add]
  rw [hhead, add_sub_cancel_left]
  have hterm : ∀ m : ℕ,
      ‖((r : ℂ) ^ (m + (k + 1) + 1)) • f (m + (k + 1))‖ ≤
        (B / (ε / 2) ^ (k + 2)) * r ^ (k + 2) * (2⁻¹ : ℝ) ^ m := by
    intro m
    have h1 : ‖((r : ℂ) ^ (m + (k + 1) + 1)) • f (m + (k + 1))‖ =
        r ^ (m + (k + 2)) * ‖f (m + (k + 1))‖ := by
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0, add_assoc]
    rw [h1]
    have hε2 : 0 < ε / 2 := by positivity
    have hmul : r ^ (m + (k + 2)) * ‖f (m + (k + 1))‖ =
        (r / (ε / 2)) ^ (m + (k + 2)) * ((ε / 2) ^ (m + (k + 2)) * ‖f (m + (k + 1))‖) := by
      rw [div_pow]
      field_simp
    rw [hmul]
    have hb := hB_le (m + (k + 1))
    rw [show m + (k + 1) + 1 = k + 2 + m by omega] at hb
    have hq : r / (ε / 2) ≤ 2⁻¹ := by
      rw [div_le_iff₀ hε2]
      linarith
    have hq0 : 0 ≤ r / (ε / 2) := div_nonneg hr0 hε2.le
    calc
      (r / (ε / 2)) ^ (m + (k + 2)) * ((ε / 2) ^ (m + (k + 2)) * ‖f (m + (k + 1))‖)
        = (r / (ε / 2)) ^ (k + 2 + m) * ((ε / 2) ^ (k + 2 + m) * ‖f (m + (k + 1))‖) := by
          rw [add_comm m (k + 2)]
      _ ≤ ((r / (ε / 2)) ^ (k + 2) * (r / (ε / 2)) ^ m) * B := by
          rw [pow_add]
          gcongr
      _ ≤ ((r / (ε / 2)) ^ (k + 2) * (2⁻¹ : ℝ) ^ m) * B := by
          gcongr
      _ = (B / (ε / 2) ^ (k + 2)) * r ^ (k + 2) * (2⁻¹ : ℝ) ^ m := by
          rw [div_pow]
          ring
  have hgeom : Summable (fun m : ℕ => (B / (ε / 2) ^ (k + 2)) * r ^ (k + 2) * (2⁻¹ : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsn : Summable (fun m : ℕ => ‖((r : ℂ) ^ (m + (k + 1) + 1)) • f (m + (k + 1))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom
  calc
    ‖∑' m : ℕ, ((r : ℂ) ^ (m + (k + 1) + 1)) • f (m + (k + 1))‖
      ≤ ∑' m : ℕ, ‖((r : ℂ) ^ (m + (k + 1) + 1)) • f (m + (k + 1))‖ :=
          norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' m : ℕ, (B / (ε / 2) ^ (k + 2)) * r ^ (k + 2) * (2⁻¹ : ℝ) ^ m :=
          hsn.tsum_le_tsum hterm hgeom
    _ = (B / (ε / 2) ^ (k + 2)) * r ^ (k + 2) * ∑' m : ℕ, (2⁻¹ : ℝ) ^ m := tsum_mul_left
    _ = (B / (ε / 2) ^ (k + 2)) * r ^ (k + 2) * 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
    _ = (2 * B / (ε / 2) ^ (k + 2)) * r ^ (k + 2) := by ring

set_option maxHeartbeats 800000 in
private lemma commute_of_exp_add_eq_exp_mul_aux
    (A₁ B₁ : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) (ε C₁ C₂ : ℝ)
    (hε : 0 < ε) (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (Xf Yf : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hXf : ∀ r : ℝ, 0 ≤ r → r ≤ ε / 4 → ‖Xf r - ((r : ℂ) ^ (k + 1)) • A₁‖ ≤ C₁ * r ^ (k + 2))
    (hYf : ∀ r : ℝ, 0 ≤ r → r ≤ ε / 4 → ‖Yf r - ((r : ℂ) ^ (k + 1)) • B₁‖ ≤ C₂ * r ^ (k + 2))
    (hexp : ∀ r : ℝ, 0 < r → r ≤ ε / 4 →
      NormedSpace.exp (Xf r + Yf r) = NormedSpace.exp (Xf r) * NormedSpace.exp (Yf r)) :
    A₁ * B₁ = B₁ * A₁ := by
  suffices hcomm : B₁ * A₁ - A₁ * B₁ = 0 by
    exact (sub_eq_zero.mp hcomm).symm
  obtain ⟨KA, hKA0, hKA_eq⟩ : ∃ KA : ℝ, 0 ≤ KA ∧ KA = ‖A₁‖ + C₁ := ⟨_, by positivity, rfl⟩
  obtain ⟨KB, hKB0, hKB_eq⟩ : ∃ KB : ℝ, 0 ≤ KB ∧ KB = ‖B₁‖ + C₂ := ⟨_, by positivity, rfl⟩
  obtain ⟨M, hM_pos, hM_eq⟩ : ∃ M : ℝ, 0 < M ∧
      M = 17 * (KA + KB) ^ 3 + (KA + KB) ^ 4 + 2 * (‖B₁‖ * C₁ + C₂ * ‖A₁‖ + C₂ * C₁) + 1 :=
    ⟨_, by positivity, rfl⟩
  have hM_ne : M ≠ 0 := hM_pos.ne'
  by_contra hne
  have hD_pos : 0 < ‖B₁ * A₁ - A₁ * B₁‖ := norm_pos_iff.mpr hne
  obtain ⟨r, hr_pos, hr_eps4, hr_1, hr_K, hr_D⟩ :
      ∃ r : ℝ, 0 < r ∧ r ≤ ε / 4 ∧ r ≤ 1 ∧ r ≤ 1 / (2 * (KA + KB + 1)) ∧
        r ≤ ‖B₁ * A₁ - A₁ * B₁‖ / (4 * M) :=
    ⟨min (min (ε / 4) 1) (min (1 / (2 * (KA + KB + 1))) (‖B₁ * A₁ - A₁ * B₁‖ / (4 * M))),
      by positivity,
      le_trans (min_le_left _ _) (min_le_left _ _),
      le_trans (min_le_left _ _) (min_le_right _ _),
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  have hKpos : KA + KB + 1 ≠ 0 := by positivity
  let X := Xf r
  let Y := Yf r
  let E₁ := X - ((r : ℂ) ^ (k + 1)) • A₁
  let E₂ := Y - ((r : ℂ) ^ (k + 1)) • B₁
  have hE₁ : ‖E₁‖ ≤ C₁ * r ^ (k + 2) := hXf r hr_pos.le hr_eps4
  have hE₂ : ‖E₂‖ ≤ C₂ * r ^ (k + 2) := hYf r hr_pos.le hr_eps4
  have hr_pow_k1 : ‖((r : ℂ) ^ (k + 1))‖ = r ^ (k + 1) := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hX_norm : ‖X‖ ≤ KA * r ^ (k + 1) := by
    have hX_eq : X = ((r : ℂ) ^ (k + 1)) • A₁ + E₁ := by simp [E₁]
    rw [hX_eq]
    calc
      ‖((r : ℂ) ^ (k + 1)) • A₁ + E₁‖ ≤ ‖((r : ℂ) ^ (k + 1)) • A₁‖ + ‖E₁‖ := norm_add_le _ _
      _ ≤ r ^ (k + 1) * ‖A₁‖ + C₁ * r ^ (k + 2) := by
          rw [norm_smul, hr_pow_k1]; gcongr
      _ ≤ r ^ (k + 1) * ‖A₁‖ + C₁ * r ^ (k + 1) := by
          have : r ^ (k + 2) ≤ r ^ (k + 1) := by
            rw [pow_succ]
            exact mul_le_of_le_one_right (pow_nonneg hr_pos.le _) hr_1
          gcongr
      _ = KA * r ^ (k + 1) := by rw [hKA_eq]; ring
  have hY_norm : ‖Y‖ ≤ KB * r ^ (k + 1) := by
    have hY_eq : Y = ((r : ℂ) ^ (k + 1)) • B₁ + E₂ := by simp [E₂]
    rw [hY_eq]
    calc
      ‖((r : ℂ) ^ (k + 1)) • B₁ + E₂‖ ≤ ‖((r : ℂ) ^ (k + 1)) • B₁‖ + ‖E₂‖ := norm_add_le _ _
      _ ≤ r ^ (k + 1) * ‖B₁‖ + C₂ * r ^ (k + 2) := by
          rw [norm_smul, hr_pow_k1]; gcongr
      _ ≤ r ^ (k + 1) * ‖B₁‖ + C₂ * r ^ (k + 1) := by
          have : r ^ (k + 2) ≤ r ^ (k + 1) := by
            rw [pow_succ]
            exact mul_le_of_le_one_right (pow_nonneg hr_pos.le _) hr_1
          gcongr
      _ = KB * r ^ (k + 1) := by rw [hKB_eq]; ring
  have hr_pow_le_r : r ^ (k + 1) ≤ r := by
    rw [pow_succ']
    exact mul_le_of_le_one_right hr_pos.le (pow_le_one₀ hr_pos.le hr_1)
  have hX_le_half : ‖X‖ ≤ 1 / 2 := by
    calc
      ‖X‖ ≤ KA * r ^ (k + 1) := hX_norm
      _ ≤ (KA + KB + 1) * r ^ (k + 1) := by gcongr; linarith
      _ ≤ (KA + KB + 1) * r := by gcongr
      _ ≤ (KA + KB + 1) * (1 / (2 * (KA + KB + 1))) := by gcongr
      _ = 1 / 2 := by field_simp [hKpos]
  have hY_le_half : ‖Y‖ ≤ 1 / 2 := by
    calc
      ‖Y‖ ≤ KB * r ^ (k + 1) := hY_norm
      _ ≤ (KA + KB + 1) * r ^ (k + 1) := by gcongr; linarith
      _ ≤ (KA + KB + 1) * r := by gcongr
      _ ≤ (KA + KB + 1) * (1 / (2 * (KA + KB + 1))) := by gcongr
      _ = 1 / 2 := by field_simp [hKpos]
  have hXY_le_one : ‖X + Y‖ ≤ 1 := by
    calc
      ‖X + Y‖ ≤ ‖X‖ + ‖Y‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hX_le_half hY_le_half
      _ = 1 := by norm_num
  have hX_le_one : ‖X‖ ≤ 1 := le_trans hX_le_half (by norm_num)
  have hY_le_one : ‖Y‖ ≤ 1 := le_trans hY_le_half (by norm_num)
  let P2 := fun Z : Matrix (Fin 2) (Fin 2) ℂ => 1 + Z + (2⁻¹ : ℚ) • Z ^ 2
  let errXY := NormedSpace.exp (X + Y) - P2 (X + Y)
  let errX := NormedSpace.exp X - P2 X
  let errY := NormedSpace.exp Y - P2 Y
  have herrXY : ‖errXY‖ ≤ 2 * (KA + KB) ^ 3 * r ^ (3 * k + 3) := by
    have hXY_norm : ‖X‖ + ‖Y‖ ≤ (KA + KB) * r ^ (k + 1) := by
      calc ‖X‖ + ‖Y‖ ≤ KA * r ^ (k + 1) + KB * r ^ (k + 1) := add_le_add hX_norm hY_norm
        _ = (KA + KB) * r ^ (k + 1) := by ring
    calc
      ‖errXY‖ ≤ 2 * ‖X + Y‖ ^ 3 := norm_exp_sub_quad_le _ hXY_le_one
      _ ≤ 2 * (‖X‖ + ‖Y‖) ^ 3 := by gcongr; exact norm_add_le _ _
      _ ≤ 2 * ((KA + KB) * r ^ (k + 1)) ^ 3 := by gcongr
      _ = 2 * (KA + KB) ^ 3 * r ^ (3 * k + 3) := by
          rw [mul_pow, ← pow_mul, show (k + 1) * 3 = 3 * k + 3 by omega]
          ring
  have herrX : ‖errX‖ ≤ 2 * KA ^ 3 * r ^ (3 * k + 3) := by
    calc
      ‖errX‖ ≤ 2 * ‖X‖ ^ 3 := norm_exp_sub_quad_le _ hX_le_one
      _ ≤ 2 * (KA * r ^ (k + 1)) ^ 3 := by gcongr
      _ = 2 * KA ^ 3 * r ^ (3 * k + 3) := by
          rw [mul_pow, ← pow_mul, show (k + 1) * 3 = 3 * k + 3 by omega]
          ring
  have herrY : ‖errY‖ ≤ 2 * KB ^ 3 * r ^ (3 * k + 3) := by
    calc
      ‖errY‖ ≤ 2 * ‖Y‖ ^ 3 := norm_exp_sub_quad_le _ hY_le_one
      _ ≤ 2 * (KB * r ^ (k + 1)) ^ 3 := by gcongr
      _ = 2 * KB ^ 3 * r ^ (3 * k + 3) := by
          rw [mul_pow, ← pow_mul, show (k + 1) * 3 = 3 * k + 3 by omega]
          ring
  have hP2_diff : P2 (X + Y) - P2 X * P2 Y =
      (2⁻¹ : ℚ) • (Y * X - X * Y) - (2⁻¹ : ℚ) • (X * Y ^ 2 + X ^ 2 * Y) - (4⁻¹ : ℚ) • (X ^ 2 * Y ^ 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [P2, Matrix.mul_apply, Matrix.one_apply, pow_two, Fin.sum_univ_two, Rat.smul_def]
      ring
  have hcomm_decomp : Y * X - X * Y =
      ((r : ℂ) ^ (2 * k + 2)) • (B₁ * A₁ - A₁ * B₁) +
        ((r : ℂ) ^ (k + 1)) • (B₁ * E₁ - E₁ * B₁ + E₂ * A₁ - A₁ * E₂) +
        (E₂ * E₁ - E₁ * E₂) := by
    have hX_eq : X = ((r : ℂ) ^ (k + 1)) • A₁ + E₁ := by simp [E₁]
    have hY_eq : Y = ((r : ℂ) ^ (k + 1)) • B₁ + E₂ := by simp [E₂]
    conv_lhs => rw [hX_eq, hY_eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_sub, smul_smul]
    have hpow : (r : ℂ) ^ (k + 1) * (r : ℂ) ^ (k + 1) = (r : ℂ) ^ (2 * k + 2) := by
      rw [← pow_add, show (k + 1) + (k + 1) = 2 * k + 2 by omega]
    rw [hpow]
    abel
  have h_eq : ((2⁻¹ : ℚ) • (((r : ℂ) ^ (2 * k + 2)) • (B₁ * A₁ - A₁ * B₁))) =
      (errX * P2 Y + P2 X * errY + errX * errY - errXY) +
        ((2⁻¹ : ℚ) • (X * Y ^ 2 + X ^ 2 * Y) + (4⁻¹ : ℚ) • (X ^ 2 * Y ^ 2)) -
        (2⁻¹ : ℚ) • (((r : ℂ) ^ (k + 1)) • (B₁ * E₁ - E₁ * B₁ + E₂ * A₁ - A₁ * E₂) +
          (E₂ * E₁ - E₁ * E₂)) := by
    have h1 : P2 (X + Y) = (errX + P2 X) * (errY + P2 Y) - errXY := by
      have hexpX : errX + P2 X = NormedSpace.exp X := by simp [errX]
      have hexpY : errY + P2 Y = NormedSpace.exp Y := by simp [errY]
      have hexpXY : errXY + P2 (X + Y) = NormedSpace.exp (X + Y) := by simp [errXY]
      rw [hexpX, hexpY, ← hexp r hr_pos hr_eps4, ← hexpXY, add_sub_cancel_left]
    have h2 : P2 (X + Y) - P2 X * P2 Y = errX * P2 Y + P2 X * errY + errX * errY - errXY := by
      rw [h1, add_mul, mul_add errX, mul_add (P2 X)]
      abel
    have h2' : (2⁻¹ : ℚ) • ((r : ℂ) ^ (2 * k + 2)) • (B₁ * A₁ - A₁ * B₁) =
        (P2 (X + Y) - P2 X * P2 Y) +
          ((2⁻¹ : ℚ) • (X * Y ^ 2 + X ^ 2 * Y) + (4⁻¹ : ℚ) • (X ^ 2 * Y ^ 2)) -
          (2⁻¹ : ℚ) • (((r : ℂ) ^ (k + 1)) • (B₁ * E₁ - E₁ * B₁ + E₂ * A₁ - A₁ * E₂) +
            (E₂ * E₁ - E₁ * E₂)) := by
      rw [hP2_diff, hcomm_decomp]
      simp only [smul_add]
      abel
    rw [h2', h2]
  have hP2X_norm : ‖P2 X‖ ≤ 2 := by
    calc
      ‖1 + X + (2⁻¹ : ℚ) • X ^ 2‖ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ + ‖X‖ + ‖(2⁻¹ : ℚ) • X ^ 2‖ :=
          norm_add_le _ _ |>.trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 1 + 1 / 2 + (2⁻¹ : ℝ) * (1 / 2) ^ 2 := by
          rw [norm_one, norm_smul, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_inv,
            Rat.cast_ofNat, abs_of_nonneg (by norm_num)]
          gcongr
          calc ‖X ^ 2‖ ≤ ‖X‖ ^ 2 := norm_pow_le' _ (by norm_num)
            _ ≤ (1 / 2) ^ 2 := by gcongr
      _ ≤ 2 := by norm_num
  have hP2Y_norm : ‖P2 Y‖ ≤ 2 := by
    calc
      ‖1 + Y + (2⁻¹ : ℚ) • Y ^ 2‖ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ + ‖Y‖ + ‖(2⁻¹ : ℚ) • Y ^ 2‖ :=
          norm_add_le _ _ |>.trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 1 + 1 / 2 + (2⁻¹ : ℝ) * (1 / 2) ^ 2 := by
          rw [norm_one, norm_smul, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_inv,
            Rat.cast_ofNat, abs_of_nonneg (by norm_num)]
          gcongr
          calc ‖Y ^ 2‖ ≤ ‖Y‖ ^ 2 := norm_pow_le' _ (by norm_num)
            _ ≤ (1 / 2) ^ 2 := by gcongr
      _ ≤ 2 := by norm_num
  have h_r2k3_le : r ^ (3 * k + 3) ≤ r ^ (2 * k + 3) := by
    have : 2 * k + 3 ≤ 3 * k + 3 := by omega
    exact pow_le_pow_of_le_one hr_pos.le hr_1 this
  have h_r4k4_le : r ^ (4 * k + 4) ≤ r ^ (2 * k + 3) := by
    have : 2 * k + 3 ≤ 4 * k + 4 := by omega
    exact pow_le_pow_of_le_one hr_pos.le hr_1 this
  have herr_sum : ‖errX * P2 Y + P2 X * errY + errX * errY - errXY‖ ≤
      16 * (KA + KB) ^ 3 * r ^ (2 * k + 3) := by
    have herrY_le1 : ‖errY‖ ≤ 2 := by
      have : ‖errY‖ ≤ 2 * ‖Y‖ ^ 3 := norm_exp_sub_quad_le _ hY_le_one
      calc ‖errY‖ ≤ 2 * ‖Y‖ ^ 3 := this
        _ ≤ 2 * (1 / 2) ^ 3 := by gcongr
        _ ≤ 2 := by norm_num
    calc
      ‖errX * P2 Y + P2 X * errY + errX * errY - errXY‖
        ≤ ‖errX * P2 Y‖ + ‖P2 X * errY‖ + ‖errX * errY‖ + ‖errXY‖ := by
          have ha := norm_sub_le (errX * P2 Y + P2 X * errY + errX * errY) errXY
          have hb := norm_add_le (errX * P2 Y + P2 X * errY) (errX * errY)
          have hc := norm_add_le (errX * P2 Y) (P2 X * errY)
          linarith
      _ ≤ ‖errX‖ * 2 + 2 * ‖errY‖ + ‖errX‖ * 2 + ‖errXY‖ := by
          gcongr
          · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hP2Y_norm (norm_nonneg _))
          · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hP2X_norm (norm_nonneg _))
          · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left herrY_le1 (norm_nonneg _))
      _ ≤ (2 * KA ^ 3 * r ^ (3 * k + 3)) * 2 + 2 * (2 * KB ^ 3 * r ^ (3 * k + 3)) +
            (2 * KA ^ 3 * r ^ (3 * k + 3)) * 2 + 2 * (KA + KB) ^ 3 * r ^ (3 * k + 3) := by
          gcongr
      _ ≤ (16 * (KA + KB) ^ 3) * r ^ (3 * k + 3) := by
          have hA3 : KA ^ 3 ≤ (KA + KB) ^ 3 := by gcongr; linarith
          have hB3 : KB ^ 3 ≤ (KA + KB) ^ 3 := by gcongr; linarith
          calc (2 * KA ^ 3 * r ^ (3 * k + 3)) * 2 + 2 * (2 * KB ^ 3 * r ^ (3 * k + 3)) +
                (2 * KA ^ 3 * r ^ (3 * k + 3)) * 2 + 2 * (KA + KB) ^ 3 * r ^ (3 * k + 3)
            = (8 * KA ^ 3 + 4 * KB ^ 3 + 2 * (KA + KB) ^ 3) * r ^ (3 * k + 3) := by ring
            _ ≤ (8 * (KA + KB) ^ 3 + 4 * (KA + KB) ^ 3 + 2 * (KA + KB) ^ 3) * r ^ (3 * k + 3) := by gcongr
            _ ≤ (16 * (KA + KB) ^ 3) * r ^ (3 * k + 3) := by
                have : 0 ≤ (KA + KB) ^ 3 := pow_nonneg (add_nonneg hKA0 hKB0) 3
                gcongr; linarith
      _ ≤ 16 * (KA + KB) ^ 3 * r ^ (2 * k + 3) := by gcongr
  have hcubic_sum : ‖(2⁻¹ : ℚ) • (X * Y ^ 2 + X ^ 2 * Y) + (4⁻¹ : ℚ) • (X ^ 2 * Y ^ 2)‖ ≤
      ((KA + KB) ^ 3 + (KA + KB) ^ 4) * r ^ (2 * k + 3) := by
    have hXY2 : ‖X * Y ^ 2‖ ≤ (KA + KB) ^ 3 * r ^ (3 * k + 3) := by
      calc ‖X * Y ^ 2‖ ≤ ‖X‖ * ‖Y‖ ^ 2 := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_pow_le' _ (by norm_num)) (norm_nonneg _))
        _ ≤ (KA * r ^ (k + 1)) * (KB * r ^ (k + 1)) ^ 2 := by gcongr
        _ = KA * KB ^ 2 * (r ^ (k + 1) * (r ^ (k + 1)) ^ 2) := by ring
        _ = KA * KB ^ 2 * r ^ (3 * k + 3) := by
            rw [← pow_succ', ← pow_mul, show (k + 1) * 3 = 3 * k + 3 by omega]
        _ ≤ (KA + KB) * (KA + KB) ^ 2 * r ^ (3 * k + 3) := by
            gcongr; linarith; linarith
        _ = (KA + KB) ^ 3 * r ^ (3 * k + 3) := by ring
    have hX2Y : ‖X ^ 2 * Y‖ ≤ (KA + KB) ^ 3 * r ^ (3 * k + 3) := by
      calc ‖X ^ 2 * Y‖ ≤ ‖X‖ ^ 2 * ‖Y‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_le' _ (by norm_num)) (norm_nonneg _))
        _ ≤ (KA * r ^ (k + 1)) ^ 2 * (KB * r ^ (k + 1)) := by gcongr
        _ = KA ^ 2 * KB * ((r ^ (k + 1)) ^ 2 * r ^ (k + 1)) := by ring
        _ = KA ^ 2 * KB * r ^ (3 * k + 3) := by
            rw [← pow_succ, ← pow_mul, show (k + 1) * 3 = 3 * k + 3 by omega]
        _ ≤ (KA + KB) ^ 2 * (KA + KB) * r ^ (3 * k + 3) := by
            gcongr; linarith; linarith
        _ = (KA + KB) ^ 3 * r ^ (3 * k + 3) := by ring
    have hX2Y2 : ‖X ^ 2 * Y ^ 2‖ ≤ (KA + KB) ^ 4 * r ^ (4 * k + 4) := by
      calc ‖X ^ 2 * Y ^ 2‖ ≤ ‖X‖ ^ 2 * ‖Y‖ ^ 2 := (norm_mul_le _ _).trans (mul_le_mul (norm_pow_le' _ (by norm_num)) (norm_pow_le' _ (by norm_num)) (norm_nonneg _) (by positivity))
        _ ≤ (KA * r ^ (k + 1)) ^ 2 * (KB * r ^ (k + 1)) ^ 2 := by gcongr
        _ = KA ^ 2 * KB ^ 2 * ((r ^ (k + 1)) ^ 2 * (r ^ (k + 1)) ^ 2) := by ring
        _ = KA ^ 2 * KB ^ 2 * r ^ (4 * k + 4) := by
            rw [← pow_mul, ← pow_add, show (k + 1) * 2 + (k + 1) * 2 = 4 * k + 4 by omega]
        _ ≤ (KA + KB) ^ 2 * (KA + KB) ^ 2 * r ^ (4 * k + 4) := by
            gcongr; linarith; linarith
        _ = (KA + KB) ^ 4 * r ^ (4 * k + 4) := by ring
    calc
      ‖(2⁻¹ : ℚ) • (X * Y ^ 2 + X ^ 2 * Y) + (4⁻¹ : ℚ) • (X ^ 2 * Y ^ 2)‖
        ≤ ‖(2⁻¹ : ℚ) • (X * Y ^ 2 + X ^ 2 * Y)‖ + ‖(4⁻¹ : ℚ) • (X ^ 2 * Y ^ 2)‖ := norm_add_le _ _
      _ ≤ (2⁻¹ : ℝ) * (‖X * Y ^ 2‖ + ‖X ^ 2 * Y‖) + (4⁻¹ : ℝ) * ‖X ^ 2 * Y ^ 2‖ := by
          rw [norm_smul, norm_smul, ← Rat.norm_cast_real, Real.norm_eq_abs, ← Rat.norm_cast_real,
            Real.norm_eq_abs, Rat.cast_inv, Rat.cast_ofNat, Rat.cast_inv, Rat.cast_ofNat,
            abs_of_nonneg (by norm_num), abs_of_nonneg (by norm_num)]
          gcongr
          exact norm_add_le _ _
      _ ≤ (2⁻¹ : ℝ) * (2 * (KA + KB) ^ 3 * r ^ (3 * k + 3)) + (4⁻¹ : ℝ) * ((KA + KB) ^ 4 * r ^ (4 * k + 4)) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left (add_le_add hXY2 hX2Y |>.trans_eq (by ring)) (by norm_num))
            (mul_le_mul_of_nonneg_left hX2Y2 (by norm_num))
      _ ≤ (KA + KB) ^ 3 * r ^ (2 * k + 3) + (KA + KB) ^ 4 * r ^ (2 * k + 3) := by
          have h1 : (2⁻¹ : ℝ) * (2 * (KA + KB) ^ 3 * r ^ (3 * k + 3)) ≤ (KA + KB) ^ 3 * r ^ (2 * k + 3) := by
            calc (2⁻¹ : ℝ) * (2 * (KA + KB) ^ 3 * r ^ (3 * k + 3))
              = (KA + KB) ^ 3 * r ^ (3 * k + 3) := by ring
              _ ≤ (KA + KB) ^ 3 * r ^ (2 * k + 3) :=
                  mul_le_mul_of_nonneg_left h_r2k3_le (pow_nonneg (add_nonneg hKA0 hKB0) 3)
          have h2 : (4⁻¹ : ℝ) * ((KA + KB) ^ 4 * r ^ (4 * k + 4)) ≤ (KA + KB) ^ 4 * r ^ (2 * k + 3) := by
            calc (4⁻¹ : ℝ) * ((KA + KB) ^ 4 * r ^ (4 * k + 4))
              ≤ 1 * ((KA + KB) ^ 4 * r ^ (4 * k + 4)) :=
                  mul_le_mul_of_nonneg_right (by norm_num)
                    (mul_nonneg (pow_nonneg (add_nonneg hKA0 hKB0) 4) (pow_nonneg hr_pos.le _))
              _ = (KA + KB) ^ 4 * r ^ (4 * k + 4) := one_mul _
              _ ≤ (KA + KB) ^ 4 * r ^ (2 * k + 3) :=
                  mul_le_mul_of_nonneg_left h_r4k4_le (pow_nonneg (add_nonneg hKA0 hKB0) 4)
          exact add_le_add h1 h2
      _ = ((KA + KB) ^ 3 + (KA + KB) ^ 4) * r ^ (2 * k + 3) := by ring
  have hlin_err : ‖(2⁻¹ : ℚ) • (((r : ℂ) ^ (k + 1)) • (B₁ * E₁ - E₁ * B₁ + E₂ * A₁ - A₁ * E₂) +
      (E₂ * E₁ - E₁ * E₂))‖ ≤ (‖B₁‖ * C₁ + C₂ * ‖A₁‖ + C₂ * C₁) * r ^ (2 * k + 3) := by
    have h1 : ‖B₁ * E₁ - E₁ * B₁ + E₂ * A₁ - A₁ * E₂‖ ≤ 2 * (‖B₁‖ * C₁ + C₂ * ‖A₁‖) * r ^ (k + 2) := by
      have htri : ‖B₁ * E₁ - E₁ * B₁ + E₂ * A₁ - A₁ * E₂‖ ≤
          ‖B₁ * E₁‖ + ‖E₁ * B₁‖ + ‖E₂ * A₁‖ + ‖A₁ * E₂‖ := by
        have ha := norm_sub_le (B₁ * E₁ - E₁ * B₁ + E₂ * A₁) (A₁ * E₂)
        have hb := norm_add_le (B₁ * E₁ - E₁ * B₁) (E₂ * A₁)
        have hc := norm_sub_le (B₁ * E₁) (E₁ * B₁)
        linarith
      calc ‖B₁ * E₁ - E₁ * B₁ + E₂ * A₁ - A₁ * E₂‖
        ≤ ‖B₁ * E₁‖ + ‖E₁ * B₁‖ + ‖E₂ * A₁‖ + ‖A₁ * E₂‖ := htri
        _ ≤ ‖B₁‖ * ‖E₁‖ + ‖E₁‖ * ‖B₁‖ + ‖E₂‖ * ‖A₁‖ + ‖A₁‖ * ‖E₂‖ :=
            add_le_add (add_le_add (add_le_add (norm_mul_le B₁ E₁) (norm_mul_le E₁ B₁))
              (norm_mul_le E₂ A₁)) (norm_mul_le A₁ E₂)
        _ ≤ ‖B₁‖ * (C₁ * r ^ (k + 2)) + (C₁ * r ^ (k + 2)) * ‖B₁‖ +
              (C₂ * r ^ (k + 2)) * ‖A₁‖ + ‖A₁‖ * (C₂ * r ^ (k + 2)) :=
            add_le_add (add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left hE₁ (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hE₁ (norm_nonneg _)))
              (mul_le_mul_of_nonneg_right hE₂ (norm_nonneg _)))
              (mul_le_mul_of_nonneg_left hE₂ (norm_nonneg _))
        _ = 2 * (‖B₁‖ * C₁ + C₂ * ‖A₁‖) * r ^ (k + 2) := by ring
    have h2 : ‖E₂ * E₁ - E₁ * E₂‖ ≤ 2 * (C₂ * C₁) * r ^ (2 * k + 4) := by
      have hpow2 : r ^ (k + 2) * r ^ (k + 2) = r ^ (2 * k + 4) := by
        rw [← pow_add, show (k + 2) + (k + 2) = 2 * k + 4 by omega]
      calc ‖E₂ * E₁ - E₁ * E₂‖ ≤ ‖E₂ * E₁‖ + ‖E₁ * E₂‖ := norm_sub_le (E₂ * E₁) (E₁ * E₂)
        _ ≤ ‖E₂‖ * ‖E₁‖ + ‖E₁‖ * ‖E₂‖ := add_le_add (norm_mul_le E₂ E₁) (norm_mul_le E₁ E₂)
        _ ≤ (C₂ * r ^ (k + 2)) * (C₁ * r ^ (k + 2)) + (C₁ * r ^ (k + 2)) * (C₂ * r ^ (k + 2)) :=
            add_le_add (mul_le_mul hE₂ hE₁ (norm_nonneg _) (by positivity))
              (mul_le_mul hE₁ hE₂ (norm_nonneg _) (by positivity))
        _ = 2 * (C₂ * C₁) * (r ^ (k + 2) * r ^ (k + 2)) := by ring
        _ = 2 * (C₂ * C₁) * r ^ (2 * k + 4) := by rw [hpow2]
    have h2' : ‖E₂ * E₁ - E₁ * E₂‖ ≤ 2 * (C₂ * C₁) * r ^ (2 * k + 3) := by
      have h_r2k4_le : r ^ (2 * k + 4) ≤ r ^ (2 * k + 3) :=
        pow_le_pow_of_le_one hr_pos.le hr_1 (by omega)
      exact h2.trans (mul_le_mul_of_nonneg_left h_r2k4_le (by positivity))
    rw [norm_smul, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_inv, Rat.cast_ofNat,
      abs_of_nonneg (by norm_num)]
    have hpow3 : r ^ (k + 1) * r ^ (k + 2) = r ^ (2 * k + 3) := by
      rw [← pow_add, show (k + 1) + (k + 2) = 2 * k + 3 by omega]
    calc (2⁻¹ : ℝ) * ‖((r : ℂ) ^ (k + 1)) • (B₁ * E₁ - E₁ * B₁ + E₂ * A₁ - A₁ * E₂) + (E₂ * E₁ - E₁ * E₂)‖
      ≤ (2⁻¹ : ℝ) * (‖((r : ℂ) ^ (k + 1)) • (B₁ * E₁ - E₁ * B₁ + E₂ * A₁ - A₁ * E₂)‖ + ‖E₂ * E₁ - E₁ * E₂‖) :=
          mul_le_mul_of_nonneg_left
            (norm_add_le (((r : ℂ) ^ (k + 1)) • (B₁ * E₁ - E₁ * B₁ + E₂ * A₁ - A₁ * E₂))
              (E₂ * E₁ - E₁ * E₂)) (by norm_num)
      _ ≤ (2⁻¹ : ℝ) * (r ^ (k + 1) * (2 * (‖B₁‖ * C₁ + C₂ * ‖A₁‖) * r ^ (k + 2)) + 2 * (C₂ * C₁) * r ^ (2 * k + 3)) := by
          rw [norm_smul, hr_pow_k1]
          exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 (pow_nonneg hr_pos.le _)) h2') (by norm_num)
      _ = (2⁻¹ : ℝ) * (2 * (‖B₁‖ * C₁ + C₂ * ‖A₁‖) * (r ^ (k + 1) * r ^ (k + 2)) + 2 * (C₂ * C₁) * r ^ (2 * k + 3)) := by ring
      _ = (‖B₁‖ * C₁ + C₂ * ‖A₁‖ + C₂ * C₁) * r ^ (2 * k + 3) := by rw [hpow3]; ring
  have h_lhs : ‖(2⁻¹ : ℚ) • (((r : ℂ) ^ (2 * k + 2)) • (B₁ * A₁ - A₁ * B₁))‖ =
      (2⁻¹ : ℝ) * r ^ (2 * k + 2) * ‖B₁ * A₁ - A₁ * B₁‖ := by
    rw [norm_smul, norm_smul, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_inv, Rat.cast_ofNat,
      abs_of_nonneg (by norm_num), norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    ring
  have h_bound : (2⁻¹ : ℝ) * r ^ (2 * k + 2) * ‖B₁ * A₁ - A₁ * B₁‖ ≤ M * r ^ (2 * k + 3) := by
    rw [← h_lhs, h_eq]
    calc ‖(errX * P2 Y + P2 X * errY + errX * errY - errXY) +
          ((2⁻¹ : ℚ) • (X * Y ^ 2 + X ^ 2 * Y) + (4⁻¹ : ℚ) • (X ^ 2 * Y ^ 2)) -
          (2⁻¹ : ℚ) • (((r : ℂ) ^ (k + 1)) • (B₁ * E₁ - E₁ * B₁ + E₂ * A₁ - A₁ * E₂) +
            (E₂ * E₁ - E₁ * E₂))‖
      ≤ ‖errX * P2 Y + P2 X * errY + errX * errY - errXY‖ +
          ‖(2⁻¹ : ℚ) • (X * Y ^ 2 + X ^ 2 * Y) + (4⁻¹ : ℚ) • (X ^ 2 * Y ^ 2)‖ +
          ‖(2⁻¹ : ℚ) • (((r : ℂ) ^ (k + 1)) • (B₁ * E₁ - E₁ * B₁ + E₂ * A₁ - A₁ * E₂) +
            (E₂ * E₁ - E₁ * E₂))‖ := by
          have ha := norm_sub_le
            ((errX * P2 Y + P2 X * errY + errX * errY - errXY) +
              ((2⁻¹ : ℚ) • (X * Y ^ 2 + X ^ 2 * Y) + (4⁻¹ : ℚ) • (X ^ 2 * Y ^ 2)))
            ((2⁻¹ : ℚ) • (((r : ℂ) ^ (k + 1)) • (B₁ * E₁ - E₁ * B₁ + E₂ * A₁ - A₁ * E₂) +
              (E₂ * E₁ - E₁ * E₂)))
          have hb := norm_add_le
            (errX * P2 Y + P2 X * errY + errX * errY - errXY)
            ((2⁻¹ : ℚ) • (X * Y ^ 2 + X ^ 2 * Y) + (4⁻¹ : ℚ) • (X ^ 2 * Y ^ 2))
          linarith
      _ ≤ 16 * (KA + KB) ^ 3 * r ^ (2 * k + 3) +
            ((KA + KB) ^ 3 + (KA + KB) ^ 4) * r ^ (2 * k + 3) +
            (‖B₁‖ * C₁ + C₂ * ‖A₁‖ + C₂ * C₁) * r ^ (2 * k + 3) :=
          add_le_add (add_le_add herr_sum hcubic_sum) hlin_err
      _ = (17 * (KA + KB) ^ 3 + (KA + KB) ^ 4 + (‖B₁‖ * C₁ + C₂ * ‖A₁‖ + C₂ * C₁)) * r ^ (2 * k + 3) := by ring
      _ ≤ M * r ^ (2 * k + 3) := by
          have hC : 0 ≤ ‖B₁‖ * C₁ + C₂ * ‖A₁‖ + C₂ * C₁ :=
            add_nonneg (add_nonneg (mul_nonneg (norm_nonneg B₁) hC₁0)
              (mul_nonneg hC₂0 (norm_nonneg A₁))) (mul_nonneg hC₂0 hC₁0)
          exact mul_le_mul_of_nonneg_right (by rw [hM_eq]; linarith) (pow_nonneg hr_pos.le _)
  have hr2k2_pos : 0 < r ^ (2 * k + 2) := pow_pos hr_pos _
  have h_div : (2⁻¹ : ℝ) * ‖B₁ * A₁ - A₁ * B₁‖ ≤ M * r := by
    have hpow : r ^ (2 * k + 3) = r ^ (2 * k + 2) * r := by rw [pow_succ]
    rw [hpow] at h_bound
    have h_bound' : (2⁻¹ : ℝ) * ‖B₁ * A₁ - A₁ * B₁‖ * r ^ (2 * k + 2) ≤ M * r * r ^ (2 * k + 2) := by
      linarith
    exact le_of_mul_le_mul_right h_bound' hr2k2_pos
  have h_contr : M * r ≤ (4⁻¹ : ℝ) * ‖B₁ * A₁ - A₁ * B₁‖ :=
    (mul_le_mul_of_nonneg_left hr_D hM_pos.le).trans_eq (by field_simp [hM_ne])
  linarith

lemma commute_of_exp_add_eq_exp_mul
    {u : ℕ → TrefoilGroup → Matrix (Fin 2) (Fin 2) ℂ} {k : ℕ}
    (hk0 : ∀ n < k, ∀ g, u n g = 0)
    {ε : ℝ} (hε : 0 < ε)
    (hsum : ∀ (g : TrefoilGroup) (t : ℂ), ‖t‖ < ε → Summable (fun n : ℕ => (t ^ (n + 1)) • u n g))
    (hexp : ∀ (g₁ g₂ : TrefoilGroup) (t : ℂ), ‖t‖ < ε →
      NormedSpace.exp ((∑' n : ℕ, (t ^ (n + 1)) • u n g₁) +
          (ρ g₁).1 * (∑' n : ℕ, (t ^ (n + 1)) • u n g₂) * (ρ g₁)⁻¹.1) =
        NormedSpace.exp (∑' n : ℕ, (t ^ (n + 1)) • u n g₁) *
          NormedSpace.exp ((ρ g₁).1 * (∑' n : ℕ, (t ^ (n + 1)) • u n g₂) * (ρ g₁)⁻¹.1))
    (g₁ g₂ : TrefoilGroup) :
    u k g₁ * ((ρ g₁).1 * u k g₂ * (ρ g₁)⁻¹.1) =
      ((ρ g₁).1 * u k g₂ * (ρ g₁)⁻¹.1) * u k g₁ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := tail_bound_of_summable hε (fun n hn => hk0 n hn g₁) (hsum g₁)
  obtain ⟨C₂, hC₂0, hC₂⟩ := tail_bound_of_summable hε (fun n hn => hk0 n hn g₂) (hsum g₂)
  refine commute_of_exp_add_eq_exp_mul_aux (u k g₁) ((ρ g₁).1 * u k g₂ * (ρ g₁)⁻¹.1) k ε
    C₁ (‖(ρ g₁).1‖ * ‖(ρ g₁)⁻¹.1‖ * C₂) hε hC₁0 (by positivity)
    (fun r => ∑' n : ℕ, ((r : ℂ) ^ (n + 1)) • u n g₁)
    (fun r => (ρ g₁).1 * (∑' n : ℕ, ((r : ℂ) ^ (n + 1)) • u n g₂) * (ρ g₁)⁻¹.1)
    hC₁ ?_ ?_
  · intro r hr0 hr4
    have hsub : (ρ g₁).1 * (∑' n : ℕ, ((r : ℂ) ^ (n + 1)) • u n g₂) * (ρ g₁)⁻¹.1 -
        ((r : ℂ) ^ (k + 1)) • ((ρ g₁).1 * u k g₂ * (ρ g₁)⁻¹.1) =
        (ρ g₁).1 * ((∑' n : ℕ, ((r : ℂ) ^ (n + 1)) • u n g₂) - ((r : ℂ) ^ (k + 1)) • u k g₂) *
          (ρ g₁)⁻¹.1 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsub]
    calc ‖(ρ g₁).1 * ((∑' n : ℕ, ((r : ℂ) ^ (n + 1)) • u n g₂) - ((r : ℂ) ^ (k + 1)) • u k g₂) *
          (ρ g₁)⁻¹.1‖
      ≤ ‖(ρ g₁).1 * ((∑' n : ℕ, ((r : ℂ) ^ (n + 1)) • u n g₂) - ((r : ℂ) ^ (k + 1)) • u k g₂)‖ *
          ‖(ρ g₁)⁻¹.1‖ := norm_mul_le _ _
      _ ≤ ‖(ρ g₁).1‖ * ‖(∑' n : ℕ, ((r : ℂ) ^ (n + 1)) • u n g₂) - ((r : ℂ) ^ (k + 1)) • u k g₂‖ *
          ‖(ρ g₁)⁻¹.1‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ ‖(ρ g₁).1‖ * (C₂ * r ^ (k + 2)) * ‖(ρ g₁)⁻¹.1‖ := by
          gcongr; exact hC₂ r hr0 hr4
      _ = ‖(ρ g₁).1‖ * ‖(ρ g₁)⁻¹.1‖ * C₂ * r ^ (k + 2) := by ring
  · intro r hr_pos hr4
    have hr_lt : ‖(r : ℂ)‖ < ε := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      linarith
    exact hexp g₁ g₂ (r : ℂ) hr_lt

end NormBounds

end OMA.P_mo_163375

theorem OMA.solution : type_of% @OMA.S_mo_163375.main := by
  open OMA.P_mo_163375 in
  refine ⟨ρ, 1, σ, one_pos, ρ_isNonAbelian, rfl, σ_isIrreducible, σ_char_analytic, ?_, ?_⟩
  · refine ⟨genA * genB, (1 / 2 : ℂ), ?_, ?_⟩
    · norm_num
    · rw [char_ab, show ρ = σ 0 from rfl, char_ab]
      norm_num
  · intro u hu ε hε ⟨hsum, hhom, htr⟩
    by_cases hex : ∃ n : ℕ, ∃ g : TrefoilGroup, u n g ≠ 0
    · classical
      let k := Nat.find hex
      have hk_min : ∀ n < k, ∀ g, u n g = 0 := by
        intro n hn g
        by_contra hne
        exact Nat.find_min hex hn ⟨g, hne⟩
      have hk_ne : ∃ g : TrefoilGroup, u k g ≠ 0 := Nat.find_spec hex
      have hcomm : ∀ g₁ g₂ : TrefoilGroup,
          u k g₁ * ((ρ g₁).1 * u k g₂ * (ρ g₁)⁻¹.1) =
            ((ρ g₁).1 * u k g₂ * (ρ g₁)⁻¹.1) * u k g₁ :=
        fun g₁ g₂ => commute_of_exp_add_eq_exp_mul hk_min hε hsum
          (fun a b t ht => exp_add_eq_exp_mul_of_hom hu hsum hhom a b t ht) g₁ g₂
      obtain ⟨ha, hb⟩ := cocycle_comm_imp_zero (hu k) hcomm
      have hzero := IsAdCocycle_zero_of_gens (hu k) ha hb
      obtain ⟨g, hg⟩ := hk_ne
      exact hg (hzero g)
    · push Not at hex
      let t : ℂ := ((min (ε / 2) (1 / 2) : ℝ) : ℂ)
      have ht_pos : 0 < min (ε / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
      have ht_eps : ‖t‖ < ε := by
        rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have htr_ab := htr t ht_eps (genA * genB)
      have hexp0 : expLift u ρ t (genA * genB) = (ρ (genA * genB)).1 := by
        simp only [expLift, hex, smul_zero, tsum_zero, NormedSpace.exp_zero, one_mul]
      rw [hexp0] at htr_ab
      change charOf ρ (genA * genB) = charOf (σ t) (genA * genB) at htr_ab
      rw [show ρ = σ 0 from rfl, char_ab, char_ab] at htr_ab
      have ht_zero : t = 0 := by linear_combination htr_ab
      have hre : min (ε / 2) (1 / 2) = 0 := by
        simpa [t] using congr_arg Complex.re ht_zero
      linarith