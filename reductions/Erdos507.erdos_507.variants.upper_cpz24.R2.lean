import FormalConjectures.ErdosProblems.«507»

/-!
# A Lipschitz-graph reduction for the CPZ bound

Credit: @bigdegenenergy.
-/

open Filter Topology Asymptotics Erdos507
open scoped EuclideanGeometry

namespace OMA.R_Erdos507_erdos_507_variants_upper_cpz24_R2

/-- A stronger bound for configurations supported on a 1-Lipschitz graph. -/
def H1 : Prop :=
  ∀ S : Finset ℝ², 5 ≤ S.card →
    (∃ f : ℝ → ℝ, LipschitzOnWith 1 f (Set.Icc (-1) 1) ∧
      ∀ p ∈ S, p 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p 1 = f (p 0)) →
    minTriangleArea S ≤ 64 / (S.card : ℝ) ^ 2

/-- The complementary uniform estimate for admissible configurations off such graphs.
The exponent error can be taken nonnegative, since increasing it only enlarges the bound. -/
def H2 : Prop :=
  ∃ (o : ℕ → ℝ) (C : ℝ) (N : ℕ),
    Tendsto o atTop (𝓝 0) ∧ (∀ n, 0 ≤ o n) ∧ 0 ≤ C ∧
    ∀ n ≥ N, ∀ S : Finset ℝ², S.card = n →
      (↑S : Set ℝ²) ⊆ Metric.closedBall 0 1 → ¬ Collinear ℝ (S : Set ℝ²) →
      (¬ ∃ f : ℝ → ℝ, LipschitzOnWith 1 f (Set.Icc (-1) 1) ∧
        ∀ p ∈ S, p 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p 1 = f (p 0)) →
      minTriangleArea S ≤ C * (upperBarrier n * (n : ℝ) ^ o n)

section

private lemma area_bound (a b c : ℝ²) {d : ℝ}
    (ha0 : |a 0 - c 0| ≤ d) (hb0 : |b 0 - c 0| ≤ d)
    (ha1 : |a 1 - c 1| ≤ d) (hb1 : |b 1 - c 1| ≤ d) :
    |EuclideanGeometry.triangle_area a b c| ≤ d ^ 2 := by
  have he : EuclideanGeometry.triangle_area a b c =
      ((a 0 - c 0) * (b 1 - c 1) - (b 0 - c 0) * (a 1 - c 1)) / 2 := by
    rw [EuclideanGeometry.triangle_area_eq_det]
    simp [Matrix.det_fin_three]
    ring
  have hm₁ := mul_le_mul ha0 hb1 (abs_nonneg _) ((abs_nonneg _).trans ha0)
  have hm₂ := mul_le_mul hb0 ha1 (abs_nonneg _) ((abs_nonneg _).trans hb0)
  rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)]
  exact (abs_sub _ _).trans (by rw [abs_mul, abs_mul]; linarith)

/-- Vertical strips of width `8 / S.card` put three distinct points in a single strip. -/
theorem graph_case : H1 := by
  classical
  intro S hS hg
  obtain ⟨f, hf, hgraph⟩ := hg
  let n : ℕ := S.card
  let r : ℝ := n
  have hn : 5 ≤ n := hS
  have hr : 0 < r := by dsimp [r]; exact_mod_cast (show 0 < n by omega)
  let t (p : ℝ²) : ℝ := (p 0 + 1) * r / 8
  let bin (p : ℝ²) : ℕ := ⌊t p⌋₊
  have ht (p : ℝ²) (hp : p ∈ S) : 0 ≤ t p ∧ t p ≤ r / 4 := by
    obtain ⟨hlo, hhi⟩ := (hgraph p hp).1
    dsimp [t]
    constructor
    · exact div_nonneg (mul_nonneg (by linarith) hr.le) (by norm_num)
    · have hm := mul_le_mul_of_nonneg_right (show p 0 + 1 ≤ 2 by linarith) hr.le
      linarith
  have hmap : ∀ p ∈ S, bin p ∈ Finset.range (n / 4 + 1) := by
    intro p hp
    have hb : ((bin p : ℕ) : ℝ) ≤ r / 4 :=
      (Nat.floor_le (ht p hp).1).trans (ht p hp).2
    have hc : 4 * bin p ≤ n := by
      have hc' : 4 * (bin p : ℝ) ≤ (n : ℝ) := by change 4 * (bin p : ℝ) ≤ r; linarith
      exact_mod_cast hc'
    apply Finset.mem_range.mpr
    omega
  have hcount : (Finset.range (n / 4 + 1)).card * 2 < S.card := by
    rw [Finset.card_range]
    change (n / 4 + 1) * 2 < n
    omega
  obtain ⟨k, -, hk⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap hcount
  obtain ⟨U, hU, hcard⟩ := Finset.exists_subset_card_eq (show
    3 ≤ (S.filter fun p => bin p = k).card by omega)
  let e := (Finset.equivFinOfCardEq hcard).symm
  let p : Fin 3 → ℝ² := fun i => (e i).val
  have hp (i : Fin 3) : p i ∈ S ∧ bin (p i) = k :=
    Finset.mem_filter.mp (hU (e i).property)
  have hx (i j : Fin 3) : |p i 0 - p j 0| ≤ 8 / r := by
    have hlo (i : Fin 3) : (k : ℝ) ≤ t (p i) := by
      rw [← (hp i).2]
      exact Nat.floor_le (ht _ (hp i).1).1
    have hhi (i : Fin 3) : t (p i) < (k : ℝ) + 1 := by
      rw [← (hp i).2]
      exact Nat.lt_floor_add_one _
    have h₁ := hlo i
    have h₂ := hlo j
    have h₃ := hhi i
    have h₄ := hhi j
    dsimp only [t] at h₁ h₂ h₃ h₄
    rw [abs_le]
    constructor
    · rw [← neg_div, div_le_iff₀ hr]
      linarith
    · rw [le_div_iff₀ hr]
      linarith
  have hy (i j : Fin 3) : |p i 1 - p j 1| ≤ 8 / r := by
    obtain ⟨hi, hie⟩ := hgraph _ (hp i).1
    obtain ⟨hj, hje⟩ := hgraph _ (hp j).1
    rw [hie, hje]
    exact (by simpa [Real.dist_eq] using hf.dist_le_mul (p i 0) hi (p j 0) hj :
      |f (p i 0) - f (p j 0)| ≤ |p i 0 - p j 0|).trans (hx i j)
  have hinj : Function.Injective p := fun _ _ h => e.injective (Subtype.ext h)
  have hmin : minTriangleArea S ≤ |EuclideanGeometry.triangle_area (p 0) (p 1) (p 2)| := by
    apply csInf_le
    · exact ⟨0, by rintro _ ⟨q, _, _, rfl⟩; exact abs_nonneg _⟩
    · exact ⟨p, hinj, fun i => (hp i).1, rfl⟩
  calc
    minTriangleArea S ≤ _ := hmin
    _ ≤ (8 / r) ^ 2 := area_bound _ _ _ (hx 0 2) (hx 1 2) (hy 0 2) (hy 1 2)
    _ = 64 / (S.card : ℝ) ^ 2 := by rw [div_pow]; norm_num [r, n]

end

/-- Bound each admissible minimum before taking the supremum. -/
theorem main : H1 → H2 → type_of% @Erdos507.erdos_507.variants.upper_cpz24 := by
  intro hgraph hrest
  obtain ⟨o, C, N, ho, ho₀, hC, hrest⟩ := hrest
  refine ⟨o, ho, IsBigO.of_bound (max 64 C) ?_⟩
  filter_upwards [eventually_ge_atTop (max 5 N)] with n hn
  have hn₅ : 5 ≤ n := (le_max_left _ _).trans hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hbar : 0 ≤ upperBarrier n := by unfold upperBarrier; positivity
  have hpow : (1 : ℝ) ≤ (n : ℝ) ^ o n := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hn₁ (ho₀ n)
  have hnonneg : 0 ≤ upperBarrier n * (n : ℝ) ^ o n :=
    mul_nonneg hbar (zero_le_one.trans hpow)
  have hbar' : upperBarrier n ≤ upperBarrier n * (n : ℝ) ^ o n := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hbar
  have hgcomp : 64 / (n : ℝ) ^ 2 ≤ 64 * upperBarrier n := by
    have hle : (n : ℝ) ^ ((7 : ℝ) / 6) ≤ (n : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
    rw [upperBarrier, mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by linarith) _) hle
  have hα₀ : 0 ≤ α n := by
    unfold α
    apply Real.sSup_nonneg
    rintro _ ⟨S, _, rfl⟩
    apply Real.sInf_nonneg
    rintro _ ⟨p, _, _, rfl⟩
    exact abs_nonneg _
  simp only [Real.norm_eq_abs, abs_of_nonneg hα₀, abs_of_nonneg hnonneg]
  unfold α
  apply Real.sSup_le _ (mul_nonneg (le_trans (by norm_num) (le_max_left _ _)) hnonneg)
  rintro _ ⟨S, ⟨hcard, hdisk, hcol⟩, rfl⟩
  by_cases hg : ∃ f : ℝ → ℝ, LipschitzOnWith 1 f (Set.Icc (-1) 1) ∧
    ∀ p ∈ S, p 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p 1 = f (p 0)
  · have hb := hgraph S (hcard.symm ▸ hn₅) hg
    rw [hcard] at hb
    exact hb.trans (hgcomp.trans ((mul_le_mul_of_nonneg_left hbar' (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hnonneg)))
  · exact (hrest n ((le_max_right _ _).trans hn) S hcard hdisk hcol hg).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg)

end OMA.R_Erdos507_erdos_507_variants_upper_cpz24_R2
