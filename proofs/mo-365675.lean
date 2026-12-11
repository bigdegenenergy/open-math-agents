import OMAStatements.S_mo_365675

open OMA.S_mo_365675
open Set MeasureTheory

namespace OMA.P_mo_365675

def reflect (p : Plane) : Plane := (-p.1, p.2)

def rightHalf : Set Plane := sheet ∩ {p | 0 ≤ p.1}

theorem reflect_mem (p : Plane) : reflect p ∈ sheet ↔ p ∈ sheet := by
  change |-p.1| + p.2 ≤ 1 ∧ 0 ≤ p.2 ↔ |p.1| + p.2 ≤ 1 ∧ 0 ≤ p.2
  rw [abs_neg]

theorem fold_mem (p : Plane) : fold p ∈ sheet ↔ p ∈ sheet := by
  change |(|p.1|)| + p.2 ≤ 1 ∧ 0 ≤ p.2 ↔ |p.1| + p.2 ≤ 1 ∧ 0 ≤ p.2
  rw [abs_abs]

theorem footprint : fold '' sheet = rightHalf := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(fold_mem q).2 hq, abs_nonneg q.1⟩
  · rintro ⟨hp, hpos⟩
    refine ⟨p, hp, ?_⟩
    exact Prod.ext (abs_of_nonneg hpos) rfl

theorem noCenter : ¬ ∃ c : Plane, ∀ p ∈ sheet, c + c - p ∈ sheet := by
  rintro ⟨c, hc⟩
  have hl := hc (-1, 0) (by norm_num [sheet])
  have hr := hc (1, 0) (by norm_num [sheet])
  have ht := hc (0, 1) (by norm_num [sheet])
  change |c.1 + c.1 - (-1)| + (c.2 + c.2 - 0) ≤ 1 ∧ 0 ≤ c.2 + c.2 - 0 at hl
  change |c.1 + c.1 - 1| + (c.2 + c.2 - 0) ≤ 1 ∧ 0 ≤ c.2 + c.2 - 0 at hr
  change |_| + _ ≤ 1 ∧ 0 ≤ c.2 + c.2 - 1 at ht
  linarith [hl.1, hr.1, ht.2, le_abs_self (c.1 + c.1 - (-1)),
    neg_le_abs (c.1 + c.1 - 1)]

theorem sheetBounds : 0 < volume sheet ∧ volume sheet < ⊤ := by
  have hin : Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2) ⊆ sheet := by
    rintro p ⟨⟨hx₀, hx₁⟩, hy₀, hy₁⟩
    change |p.1| + p.2 ≤ 1 ∧ 0 ≤ p.2
    rw [abs_of_nonneg hx₀]
    exact ⟨by linarith, hy₀⟩
  have hout : sheet ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro p ⟨hp, hy⟩
    exact ⟨⟨by linarith [neg_le_abs p.1], by linarith [le_abs_self p.1]⟩,
      hy, by linarith [abs_nonneg p.1]⟩
  constructor
  · refine lt_of_lt_of_le ?_ (measure_mono hin)
    change 0 < (volume.prod volume) (_ ×ˢ _)
    simp only [Measure.prod_prod, Real.volume_Icc]
    positivity
  · refine lt_of_le_of_lt (measure_mono hout) ?_
    change (volume.prod volume) (_ ×ˢ _) < ⊤
    simp only [Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem sheetArea : volume sheet = 2 * volume (fold '' sheet) := by
  rw [footprint]
  have hm : MeasurableSet rightHalf := by
    exact ((isClosed_le (continuous_fst.abs.add continuous_snd) continuous_const).inter
      (isClosed_le continuous_const continuous_snd)).measurableSet.inter
      (isClosed_le continuous_const continuous_fst).measurableSet
  have hp : MeasurePreserving reflect volume volume := by
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
  have hu : rightHalf ∪ reflect ⁻¹' rightHalf = sheet := by
    ext p
    change (p ∈ sheet ∧ 0 ≤ p.1) ∨ (reflect p ∈ sheet ∧ 0 ≤ -p.1) ↔ p ∈ sheet
    rw [reflect_mem]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_total 0 p.1 with hpos | hneg
      · exact Or.inl ⟨h, hpos⟩
      · exact Or.inr ⟨h, by linarith⟩
  have hn : volume (rightHalf ∩ reflect ⁻¹' rightHalf) = 0 := by
    apply measure_mono_null (t := ({0} : Set ℝ) ×ˢ (univ : Set ℝ))
    · rintro p ⟨⟨_, hpos⟩, _, hneg⟩
      change 0 ≤ p.1 at hpos
      change 0 ≤ -p.1 at hneg
      exact ⟨by simpa only [mem_singleton_iff] using
        (show p.1 = 0 by linarith), mem_univ _⟩
    · change (volume.prod volume) (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0
      rw [Measure.prod_prod, measure_singleton, zero_mul]
  have ha := measure_union_add_inter' (μ := (volume : Measure Plane)) hm
    (reflect ⁻¹' rightHalf)
  rw [hu, hn, add_zero, hp.measure_preimage hm.nullMeasurableSet, ← two_mul] at ha
  exact ha

theorem twoPreimages (y : Plane) (hy : y ∈ fold '' sheet) (hy₀ : y.1 ≠ 0) :
    ∃ p q : Plane, p ≠ q ∧
      ∀ x : Plane, (x ∈ sheet ∧ fold x = y) ↔ x = p ∨ x = q := by
  rw [footprint] at hy
  obtain ⟨hys, hyp⟩ := hy
  have hr : reflect y ∈ sheet := (reflect_mem y).2 hys
  have hfy : fold y = y := Prod.ext (abs_of_nonneg hyp) rfl
  have hfr : fold (reflect y) = y := by
    apply Prod.ext
    · change |-y.1| = y.1
      rw [abs_neg, abs_of_nonneg hyp]
    · rfl
  refine ⟨y, reflect y, ?_, ?_⟩
  · intro h
    have he := congrArg Prod.fst h
    change y.1 = -y.1 at he
    exact hy₀ (by linarith)
  · intro x
    constructor
    · rintro ⟨_, he⟩
      have hx := congrArg Prod.fst he
      have hy₂ := congrArg Prod.snd he
      change |x.1| = y.1 at hx
      rcases le_total 0 x.1 with h | h
      · rw [abs_of_nonneg h] at hx
        exact Or.inl (Prod.ext hx hy₂)
      · rw [abs_of_nonpos h] at hx
        exact Or.inr (Prod.ext (show x.1 = -y.1 by linarith) hy₂)
    · rintro (rfl | rfl)
      · exact ⟨hys, hfy⟩
      · exact ⟨hr, hfr⟩

end OMA.P_mo_365675

theorem OMA.solution : type_of% @OMA.S_mo_365675.main := by
  exact ⟨OMA.P_mo_365675.noCenter, OMA.P_mo_365675.sheetBounds,
    OMA.P_mo_365675.sheetArea, OMA.P_mo_365675.twoPreimages⟩
