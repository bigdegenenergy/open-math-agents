import OMAStatements.S_mo_495492

open OMA.S_mo_495492
open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal

namespace OMA.P_mo_495492

noncomputable def r (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)

lemma rpos (n : ℕ) : 0 < r n := by unfold r; positivity

lemma rstep (n : ℕ) : 2 * r (n+1) = r n := by
  unfold r
  rw [pow_succ (1/2 : ℝ) (n+1)]
  ring

lemma ranti : Antitone r := by
  apply antitone_nat_of_succ_le
  intro n
  have := rstep n
  have := rpos (n+1)
  linarith

def box (n : ℕ) : Set (Fin 2 → ℝ) :=
  univ.pi (fun _ => Ioc (r n) (2 * r n))

lemma boxmeas (n : ℕ) : MeasurableSet (box n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

lemma boxdisj : Pairwise (fun i j => Disjoint (box i) (box j)) := by
  have aux (i j : ℕ) (h : i < j) : Disjoint (box i) (box j) := by
    refine Set.disjoint_left.mpr ?_
    intro x hi hj
    have h1 := (hi 0 (mem_univ _)).1
    have h2 := (hj 0 (mem_univ _)).2
    have hh := ranti (Nat.succ_le_of_lt h)
    rw [← rstep i] at h1
    linarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux i j h
  · exact (aux j i h).symm

lemma gaussian_lower (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ENNReal.ofReal (gaussianPDFReal 0 1 1 * (b-a)) ≤ gaussianReal 0 1 (Ioc a b) := by
  rw [gaussianReal_apply 0 (by norm_num)]
  calc
    _ = ∫⁻ x in Ioc a b, ENNReal.ofReal (gaussianPDFReal 0 1 1) := by
      rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    _ ≤ _ := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      unfold gaussianPDFReal
      apply mul_le_mul_of_nonneg_left
      · apply Real.exp_le_exp.mpr
        have hx0 : 0 ≤ x := ha.trans hx.1.le
        have hx1 : x ≤ 1 := hx.2.trans hb
        norm_num
        nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
      · positivity

lemma dotpos (x : Fin 2 → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  apply lt_of_le_of_ne
  · simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  · exact Ne.symm (fun h => hx (dotProduct_self_eq_zero.mp h))

lemma spos (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.PosDef) {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (S *ᵥ x) := by
  simpa using hS.dotProduct_mulVec_pos hx

lemma sne (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.PosDef) {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    S *ᵥ x ≠ 0 := by
  intro h
  have := spos S hS hx
  rw [h, dotProduct_zero] at this
  exact (lt_irrefl _ this)

lemma formula (S : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) (hx : x ≠ 0) :
    Mval S x = (x ⬝ᵥ (S *ᵥ x))^2 / (x ⬝ᵥ x)^3 := by
  have hv := dotpos x hx
  have hs : (Real.sqrt (x ⬝ᵥ x)) ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hv.le
  have hn := (Real.sqrt_pos.2 hv).ne'
  simp only [Mval, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp
  rw [show (Real.sqrt (x ⬝ᵥ x)) ^ 4 = (x ⬝ᵥ x)^2 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hs]]
  <;> ring

lemma scale (S : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) (hx : x ≠ 0)
    (t : ℝ) (ht : t ≠ 0) : Mval S (t • x) = Mval S x / t^2 := by
  have hh : t • x ≠ 0 := smul_ne_zero ht hx
  rw [formula S _ hh, formula S _ hx]
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have hv := (dotpos x hx).ne'
  field_simp
  <;> ring

lemma continuous_on (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.PosDef) :
    ContinuousOn (fun g => Mval S (S *ᵥ g)) (Icc (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 2)) := by
  let K := Icc (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 2)
  have gn : ∀ g ∈ K, S *ᵥ g ≠ 0 := by
    intro g hg
    apply sne S hS
    intro h
    have h1 := hg.1 0
    rw [h] at h1
    norm_num at h1
  apply ContinuousOn.congr (f := fun g => ((S *ᵥ g) ⬝ᵥ (S *ᵥ (S *ᵥ g)))^2 /
    ((S *ᵥ g) ⬝ᵥ (S *ᵥ g))^3)
  · apply ContinuousOn.div
    · unfold dotProduct mulVec
      fun_prop
    · unfold dotProduct mulVec
      fun_prop
    · intro g hg
      exact pow_ne_zero _ (dotpos _ (gn g hg)).ne'
  · intro g hg
    exact formula S _ (gn g hg)

end OMA.P_mo_495492

open OMA.P_mo_495492

theorem OMA.solution : type_of% @OMA.S_mo_495492.main := by
  intro S hS
  let K := Icc (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 2)
  obtain ⟨g, hg, hmin⟩ := (isCompact_Icc (a := fun _ : Fin 2 => (1 : ℝ)) (b := fun _ => 2)).exists_isMinOn
    ⟨fun _ => 1, le_rfl, by intro i; norm_num⟩ (continuous_on S hS)
  let c := Mval S (S *ᵥ g)
  have hc : 0 < c := by
    have hn : g ≠ 0 := by
      intro h
      have hh := hg.1 0
      rw [h] at hh
      norm_num at hh
    have hx := sne S hS hn
    dsimp [c]
    rw [formula S _ hx]
    exact div_pos (pow_pos (spos S hS hx) _) (pow_pos (dotpos _ hx) _)
  let p := gaussianPDFReal 0 1 1
  have hp : 0 < p := gaussianPDFReal_pos _ _ _ (by norm_num)
  let μ := Measure.pi fun _ : Fin 2 => gaussianReal 0 1
  let f := fun g => ENNReal.ofReal (Mval S (S *ᵥ g))
  have hl (n : ℕ) : ENNReal.ofReal (c * p^2) ≤ ∫⁻ z in box n, f z ∂μ := by
    have hr := rpos n
    have hr1 : 2 * r n ≤ 1 := by
      have h := ranti (Nat.zero_le n)
      have h0 : r 0 = 1/2 := by norm_num [r]
      rw [h0] at h
      linarith
    have hm : ENNReal.ofReal ((p * r n)^2) ≤ μ (box n) := by
      dsimp [μ, box]
      rw [Measure.pi_pi, Fin.prod_univ_two, pow_two, ENNReal.ofReal_mul (mul_nonneg hp.le hr.le)]
      have h := gaussian_lower (r n) (2*r n) hr.le (by linarith) hr1
      rw [show 2*r n - r n = r n by ring] at h
      exact mul_le_mul' h h
    have hpoint (z : Fin 2 → ℝ) (hz : z ∈ box n) : ENNReal.ofReal (c / r n ^ 2) ≤ f z := by
      let y : Fin 2 → ℝ := (r n)⁻¹ • z
      have hy : y ∈ K := by
        constructor <;> intro i <;>
          have hh := hz i (mem_univ _) <;>
          change _ ≤ _ at * <;>
          simp only [y, Pi.smul_apply, smul_eq_mul] <;>
          rw [← div_eq_inv_mul] <;>
          first | exact (le_div_iff₀ hr).2 (by linarith [hh.1]) | exact (div_le_iff₀ hr).2 hh.2
      have hn : y ≠ 0 := by
        intro h
        have hh := hy.1 0
        rw [h] at hh
        norm_num at hh
      have hz' : z = r n • y := by
        simp [y, smul_smul, hr.ne']
      dsimp [f]
      rw [hz', mulVec_smul, scale S _ (sne S hS hn) _ hr.ne']
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hmin hy) (sq_nonneg _))
    calc
      _ = ENNReal.ofReal (c / r n^2) * ENNReal.ofReal ((p * r n)^2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        <;> ring
      _ ≤ ENNReal.ofReal (c / r n^2) * μ (box n) := mul_le_mul_right hm _
      _ = ∫⁻ z in box n, ENNReal.ofReal (c / r n^2) ∂μ := (setLIntegral_const _ _).symm
      _ ≤ _ := setLIntegral_mono' (boxmeas n) hpoint
  change ∫⁻ z, f z ∂μ = ⊤
  apply top_unique
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (ENNReal.ofReal_pos.mpr (mul_pos hc (sq_pos_of_pos hp))).ne']
  calc
    _ ≤ ∑' n, ∫⁻ z in box n, f z ∂μ := ENNReal.tsum_le_tsum hl
    _ = ∫⁻ z in ⋃ n, box n, f z ∂μ := (lintegral_iUnion boxmeas boxdisj f).symm
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
