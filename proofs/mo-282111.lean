import OMAStatements.S_mo_282111

open OMA.S_mo_282111

namespace OMA.P_mo_282111

open Set Metric BoundedContinuousFunction

abbrev J : Type := Set.Icc (0 : ℝ) (1 / 2)

abbrev Space : Type := J →ᵇ ℝ

def j0 : J := ⟨0, by norm_num⟩
noncomputable def jQuarter : J := ⟨1 / 4, by norm_num⟩
noncomputable def jHalf : J := ⟨1 / 2, by norm_num⟩

def X : Set Space :=
  { φ | (∀ x : J, 0 ≤ φ x ∧ φ x ≤ 1) ∧
    φ j0 = 0 ∧ φ jQuarter = 1 ∧ φ jHalf = 0 }

lemma isClosed_X : IsClosed X := by
  have h1 : IsClosed { φ : Space | ∀ x : J, 0 ≤ φ x ∧ φ x ≤ 1 } := by
    rw [show { φ : Space | ∀ x : J, 0 ≤ φ x ∧ φ x ≤ 1 } =
        ⋂ x : J, ((fun φ : Space => φ x) ⁻¹' Icc 0 1) by ext; simp]
    exact isClosed_iInter fun x => isClosed_Icc.preimage (continuous_eval_const (F := Space) x)
  have h2 : IsClosed { φ : Space | φ j0 = 0 } :=
    isClosed_singleton.preimage (continuous_eval_const j0)
  have h3 : IsClosed { φ : Space | φ jQuarter = 1 } :=
    isClosed_singleton.preimage (continuous_eval_const jQuarter)
  have h4 : IsClosed { φ : Space | φ jHalf = 0 } :=
    isClosed_singleton.preimage (continuous_eval_const jHalf)
  exact h1.inter (h2.inter (h3.inter h4))

lemma nonempty_X : X.Nonempty := by
  let f : C(J, ℝ) :=
    ⟨fun x => 1 - |4 * (x : ℝ) - 1|,
      continuous_const.sub (continuous_abs.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const))⟩
  refine ⟨mkOfCompact f, ⟨fun x => ?_, ?_, ?_, ?_⟩⟩
  · have hx0 : (0 : ℝ) ≤ x := x.2.1
    have hx1 : (x : ℝ) ≤ 1 / 2 := x.2.2
    have habs : |4 * (x : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    change 0 ≤ 1 - |4 * (x : ℝ) - 1| ∧ 1 - |4 * (x : ℝ) - 1| ≤ 1
    exact ⟨by linarith, by linarith [abs_nonneg (4 * (x : ℝ) - 1)]⟩
  · change 1 - |4 * (0 : ℝ) - 1| = 0
    norm_num
  · change 1 - |4 * ((1 / 4 : ℝ)) - 1| = 1
    norm_num
  · change 1 - |4 * ((1 / 2 : ℝ)) - 1| = 0
    norm_num

noncomputable def coord (φ : Space) (t : unitInterval) : ℝ :=
  if h : (t : ℝ) ≤ 1 / 2 then
    φ ⟨(t : ℝ), t.2.1, h⟩
  else
    2 * (t : ℝ) - 1

lemma coord_le_half (φ : Space) {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    coord φ t = φ ⟨(t : ℝ), t.2.1, ht⟩ := by
  dsimp only [coord]; rw [dif_pos ht]

lemma coord_gt_half (φ : Space) {t : unitInterval} (ht : 1 / 2 < (t : ℝ)) :
    coord φ t = 2 * (t : ℝ) - 1 := by
  have hnot : ¬ (t : ℝ) ≤ 1 / 2 := not_le_of_gt ht
  dsimp only [coord]; rw [dif_neg hnot]

lemma continuous_coord (φ : Space) (hφ : φ ∈ X) : Continuous (coord φ) := by
  have heq : coord φ = fun t : unitInterval =>
      if (t : ℝ) ≤ 1 / 2 then
        φ ⟨min (t : ℝ) (1 / 2), le_min t.2.1 (by norm_num), min_le_right _ _⟩
      else
        2 * (t : ℝ) - 1 := by
    ext t
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [coord, ht, ↓reduceDIte, ↓reduceIte]
      congr 1
      ext
      exact (min_eq_left ht).symm
    · dsimp only [coord]; rw [dif_neg ht, if_neg ht]
  rw [heq]
  refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const ?_
  · refine φ.continuous.comp ?_
    exact Continuous.subtype_mk (continuous_subtype_val.min continuous_const) _
  · exact (continuous_const.mul continuous_subtype_val).sub continuous_const
  · intro t ht
    have hmem : (⟨min (t : ℝ) (1 / 2), le_min t.2.1 (by norm_num), min_le_right _ _⟩ : J) = jHalf := by
      ext
      simp [jHalf, ht]
    rw [hmem, hφ.2.2.2, ht]
    norm_num

noncomputable def curveOf (φ : Space) (hφ : φ ∈ X) : C(unitInterval, EuclideanSpace ℝ (Fin 2)) where
  toFun t := WithLp.toLp 2 ![coord φ t, 0]
  continuous_toFun := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_coord φ hφ
    · exact continuous_const

lemma curveOf_eq_iff (φ : Space) (hφ : φ ∈ X) (s t : unitInterval) :
    curveOf φ hφ s = curveOf φ hφ t ↔ coord φ s = coord φ t := by
  constructor
  · intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    change coord φ s = coord φ t at h0
    exact h0
  · intro h
    ext i
    fin_cases i
    · change coord φ s = coord φ t; exact h
    · change (0 : ℝ) = 0; rfl

lemma second_visit (φ : Space) (hφ : φ ∈ X) :
    ∀ t : unitInterval, ∃ s : unitInterval, s ≠ t ∧ curveOf φ hφ s = curveOf φ hφ t := by
  intro t
  rcases lt_trichotomy (t : ℝ) (1 / 2) with ht | ht | ht
  · have ht_le : (t : ℝ) ≤ 1 / 2 := ht.le
    let x : J := ⟨(t : ℝ), t.2.1, ht_le⟩
    have hx_bounds := hφ.1 x
    by_cases hpos : 0 < φ x
    · have hs0 : 0 ≤ (φ x + 1) / 2 := by linarith
      have hs1 : (φ x + 1) / 2 ≤ 1 := by linarith
      let s : unitInterval := ⟨(φ x + 1) / 2, hs0, hs1⟩
      have hgt : 1 / 2 < (s : ℝ) := by change 1 / 2 < (φ x + 1) / 2; linarith
      refine ⟨s, ?_, ?_⟩
      · intro hst
        have hval : (s : ℝ) = (t : ℝ) := congr_arg Subtype.val hst
        linarith
      · rw [curveOf_eq_iff, coord_gt_half φ hgt, coord_le_half φ ht_le]
        change 2 * ((φ x + 1) / 2) - 1 = φ x
        linarith
    · have hzero : φ x = 0 := le_antisymm (not_lt.mp hpos) hx_bounds.1
      by_cases ht0 : (t : ℝ) = 0
      · let s : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
        refine ⟨s, ?_, ?_⟩
        · intro hst
          have hval : (s : ℝ) = (t : ℝ) := congr_arg Subtype.val hst
          dsimp [s] at hval
          linarith
        · rw [curveOf_eq_iff, coord_le_half φ (by norm_num), coord_le_half φ ht_le]
          have hs_eq : (⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ : J) = jHalf := rfl
          rw [hs_eq, hφ.2.2.2, hzero]
      · let s : unitInterval := ⟨0, by norm_num, by norm_num⟩
        refine ⟨s, ?_, ?_⟩
        · intro hst
          have hval : (s : ℝ) = (t : ℝ) := congr_arg Subtype.val hst
          exact ht0 hval.symm
        · rw [curveOf_eq_iff, coord_le_half φ (by norm_num), coord_le_half φ ht_le]
          have hs_eq : (⟨(0 : ℝ), by norm_num, by norm_num⟩ : J) = j0 := rfl
          rw [hs_eq, hφ.2.1, hzero]
  · let s : unitInterval := ⟨0, by norm_num, by norm_num⟩
    refine ⟨s, ?_, ?_⟩
    · intro hst
      have hval : (s : ℝ) = (t : ℝ) := congr_arg Subtype.val hst
      dsimp [s] at hval
      linarith
    · rw [curveOf_eq_iff, coord_le_half φ (by norm_num), coord_le_half φ ht.le]
      have hs_eq : (⟨(0 : ℝ), by norm_num, by norm_num⟩ : J) = j0 := rfl
      have ht_eq : (⟨(t : ℝ), t.2.1, ht.le⟩ : J) = jHalf := by ext; exact ht
      rw [hs_eq, ht_eq, hφ.2.1, hφ.2.2.2]
  · have hy0 : 0 ≤ 2 * (t : ℝ) - 1 := by linarith
    have hy1 : 2 * (t : ℝ) - 1 ≤ 1 := by have := t.2.2; linarith
    let f_iv : ℝ → ℝ := fun r => φ ⟨max 0 (min r (1 / 4)), le_max_left _ _, (max_le (by norm_num) (min_le_right _ _)).trans (by norm_num)⟩
    have hf_cont : ContinuousOn f_iv (Icc 0 (1 / 4)) := by
      refine (φ.continuous.comp ?_).continuousOn
      exact Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
    have hf0 : f_iv 0 = 0 := by
      have : (⟨max 0 (min (0 : ℝ) (1 / 4)), le_max_left _ _, (max_le (by norm_num) (min_le_right _ _)).trans (by norm_num)⟩ : J) = j0 := by
        ext; dsimp [j0]; norm_num
      simp only [f_iv, this, hφ.2.1]
    have hf1 : f_iv (1 / 4) = 1 := by
      have : (⟨max 0 (min (1 / 4 : ℝ) (1 / 4)), le_max_left _ _, (max_le (by norm_num) (min_le_right _ _)).trans (by norm_num)⟩ : J) = jQuarter := by
        ext; dsimp [jQuarter]; norm_num
      simp only [f_iv, this, hφ.2.2.1]
    have hymem : 2 * (t : ℝ) - 1 ∈ Icc (f_iv 0) (f_iv (1 / 4)) := by
      rw [hf0, hf1]; exact ⟨hy0, hy1⟩
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 4) hf_cont hymem
    let s : unitInterval := ⟨r, hr_mem.1, hr_mem.2.trans (by norm_num)⟩
    have hs_le : (s : ℝ) ≤ 1 / 2 := hr_mem.2.trans (by norm_num)
    refine ⟨s, ?_, ?_⟩
    · intro hst
      have hval : (s : ℝ) = (t : ℝ) := congr_arg Subtype.val hst
      have := hr_mem.2
      linarith
    · rw [curveOf_eq_iff, coord_le_half φ hs_le, coord_gt_half φ ht]
      have hclamp : max 0 (min r (1 / 4)) = r := by
        rw [min_eq_left hr_mem.2, max_eq_right hr_mem.1]
      have hJ : (⟨(s : ℝ), s.2.1, hs_le⟩ : J) =
          ⟨max 0 (min r (1 / 4)), le_max_left _ _, (max_le (by norm_num) (min_le_right _ _)).trans (by norm_num)⟩ := by
        ext; exact hclamp.symm
      rw [hJ]
      exact hr_eq

def Idx1 : Type := { pq : ℚ × ℚ // (0 : ℝ) ≤ pq.1 ∧ (pq.1 : ℝ) < pq.2 ∧ (pq.2 : ℝ) ≤ 1 / 2 }

instance : Countable Idx1 := Subtype.countable

def M (idx : Idx1) : Set X :=
  { φ : X |
    (∀ x y : J, (idx.1.1 : ℝ) ≤ x → (x : ℝ) ≤ y → (y : ℝ) ≤ idx.1.2 → φ.1 x ≤ φ.1 y) ∨
    (∀ x y : J, (idx.1.1 : ℝ) ≤ x → (x : ℝ) ≤ y → (y : ℝ) ≤ idx.1.2 → φ.1 y ≤ φ.1 x) }

lemma isClosed_M (idx : Idx1) : IsClosed (M idx) := by
  let p : ℝ := idx.1.1
  let q : ℝ := idx.1.2
  have hcont : ∀ z : J, Continuous (fun φ : X => φ.1 z) :=
    fun z => (continuous_eval_const z).comp continuous_subtype_val
  have hA : IsClosed { φ : X | ∀ x y : J, p ≤ x → (x : ℝ) ≤ y → (y : ℝ) ≤ q → φ.1 x ≤ φ.1 y } := by
    rw [show { φ : X | ∀ x y : J, p ≤ x → (x : ℝ) ≤ y → (y : ℝ) ≤ q → φ.1 x ≤ φ.1 y } =
        ⋂ (x : J) (y : J) (_ : p ≤ x) (_ : (x : ℝ) ≤ y) (_ : (y : ℝ) ≤ q),
          { φ : X | φ.1 x ≤ φ.1 y } by ext φ; simp only [mem_setOf_eq, mem_iInter]]
    refine isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact isClosed_le (hcont x) (hcont y)
  have hB : IsClosed { φ : X | ∀ x y : J, p ≤ x → (x : ℝ) ≤ y → (y : ℝ) ≤ q → φ.1 y ≤ φ.1 x } := by
    rw [show { φ : X | ∀ x y : J, p ≤ x → (x : ℝ) ≤ y → (y : ℝ) ≤ q → φ.1 y ≤ φ.1 x } =
        ⋂ (x : J) (y : J) (_ : p ≤ x) (_ : (x : ℝ) ≤ y) (_ : (y : ℝ) ≤ q),
          { φ : X | φ.1 y ≤ φ.1 x } by ext φ; simp only [mem_setOf_eq, mem_iInter]]
    refine isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact isClosed_le (hcont y) (hcont x)
  exact hA.union hB

lemma dense_compl_M (idx : Idx1) : Dense (M idx)ᶜ := by
  rw [Metric.dense_iff]
  intro φ ε hε
  let p : ℝ := idx.1.1
  let q : ℝ := idx.1.2
  have hp0 : 0 ≤ p := idx.2.1
  have hpq : p < q := idx.2.2.1
  have hqhalf : q ≤ 1 / 2 := idx.2.2.2
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_lt_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let m : ℝ := if (p + q) / 2 = 1 / 4 then (3 * p + q) / 4 else (p + q) / 2
  have hpm : p < m := by
    dsimp [m]; split_ifs <;> linarith
  have hmq : m < q := by
    dsimp [m]; split_ifs <;> linarith
  have hm_ne : m ≠ 1 / 4 := by
    dsimp [m]; split_ifs with h
    · linarith
    · exact h
  have hm_mem : m ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  let mJ : J := ⟨m, hm_mem⟩
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousAt_iff.mp (φ.1.continuous.continuousAt (x := mJ)) (δ / 4) (by linarith)
  let r : ℝ := min (min (r₀ / 2) ((m - p) / 2)) (min ((q - m) / 2) (|m - 1 / 4| / 2))
  have hr_pos : 0 < r := by
    refine lt_min (lt_min (half_pos hr₀_pos) (half_pos (sub_pos.mpr hpm)))
      (lt_min (half_pos (sub_pos.mpr hmq)) (half_pos (abs_pos.mpr (sub_ne_zero.mpr hm_ne))))
  have hr_lt_r₀ : r < r₀ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hr₀_pos)
  have hpmr : p < m - r := by
    have : r ≤ (m - p) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hmrq : m + r < q := by
    have : r ≤ (q - m) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hquarter_not : |1 / 4 - m| ≥ r := by
    have : r ≤ |m - 1 / 4| / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    rw [abs_sub_comm]
    linarith [abs_pos.mpr (sub_ne_zero.mpr hm_ne)]
  let v : ℝ := if φ.1 mJ ≤ 1 / 2 then φ.1 mJ + δ / 2 else φ.1 mJ - δ / 2
  have hv_mem : 0 ≤ v ∧ v ≤ 1 := by
    have hm_bounds := φ.2.1 mJ
    dsimp [v]
    split_ifs with h
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  let bump : ℝ → ℝ := fun x => max 0 (1 - |x - m| / r)
  have hbump_cont : Continuous bump :=
    continuous_const.max (continuous_const.sub ((continuous_abs.comp (continuous_id.sub continuous_const)).div_const r))
  have hbump_bounds : ∀ x, 0 ≤ bump x ∧ bump x ≤ 1 := fun x => by
    refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    have : 0 ≤ |x - m| / r := div_nonneg (abs_nonneg _) hr_pos.le
    linarith
  have hbump_zero : ∀ x, |x - m| ≥ r → bump x = 0 := fun x hx => by
    dsimp [bump]
    rw [max_eq_left]
    rw [sub_nonpos, one_le_div hr_pos]
    exact hx
  let ψ_c : C(J, ℝ) :=
    ⟨fun x => (1 - bump x) * φ.1 x + bump x * v,
      ((continuous_const.sub (hbump_cont.comp continuous_subtype_val)).mul φ.1.continuous).add
        ((hbump_cont.comp continuous_subtype_val).mul continuous_const)⟩
  let ψ_space : Space := mkOfCompact ψ_c
  have hψ_mem : ψ_space ∈ X := by
    refine ⟨fun x => ?_, ?_, ?_, ?_⟩
    · have hb := hbump_bounds x
      have hx := φ.2.1 x
      change 0 ≤ (1 - bump x) * φ.1 x + bump x * v ∧ (1 - bump x) * φ.1 x + bump x * v ≤ 1
      constructor
      · exact add_nonneg (mul_nonneg (by linarith) hx.1) (mul_nonneg hb.1 hv_mem.1)
      · nlinarith [hb.1, hb.2, hx.1, hx.2, hv_mem.1, hv_mem.2]
    · have hb0 : bump (j0 : ℝ) = 0 := hbump_zero 0 (by rw [abs_sub_comm]; rw [abs_of_nonneg (by linarith)]; linarith)
      change (1 - bump (j0 : ℝ)) * φ.1 j0 + bump (j0 : ℝ) * v = 0
      rw [hb0, φ.2.2.1]; ring
    · have hbq : bump (jQuarter : ℝ) = 0 := hbump_zero (1 / 4) hquarter_not
      change (1 - bump (jQuarter : ℝ)) * φ.1 jQuarter + bump (jQuarter : ℝ) * v = 1
      rw [hbq, φ.2.2.2.1]; ring
    · have hbh : bump (jHalf : ℝ) = 0 := hbump_zero (1 / 2) (by rw [abs_of_nonneg (by linarith)]; linarith)
      change (1 - bump (jHalf : ℝ)) * φ.1 jHalf + bump (jHalf : ℝ) * v = 0
      rw [hbh, φ.2.2.2.2]; ring
  let ψ : X := ⟨ψ_space, hψ_mem⟩
  refine ⟨ψ, ?_, ?_⟩
  · change dist ψ_space φ.1 < ε
    rw [BoundedContinuousFunction.dist_lt_iff_of_compact hε]
    intro x
    rw [Real.dist_eq]
    change |(1 - bump x) * φ.1 x + bump x * v - φ.1 x| < ε
    have hdiff_eq : (1 - bump x) * φ.1 x + bump x * v - φ.1 x = bump x * (v - φ.1 x) := by ring
    rw [hdiff_eq, abs_mul]
    have hb := hbump_bounds x
    rw [abs_of_nonneg hb.1]
    by_cases hxr : |((x : ℝ) - m)| < r
    · have hdist : dist x mJ < r₀ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        exact lt_trans hxr hr_lt_r₀
      have hφ_close : |φ.1 x - φ.1 mJ| < δ / 4 := by
        simpa [Real.dist_eq] using hr₀ hdist
      have hv_close : |v - φ.1 mJ| = δ / 2 := by
        dsimp [v]; split_ifs <;> simp [abs_of_pos, hδ_pos]
      have hvx : |v - φ.1 x| < 3 * δ / 4 := by
        calc |v - φ.1 x| = |(v - φ.1 mJ) + (φ.1 mJ - φ.1 x)| := by ring_nf
          _ ≤ |v - φ.1 mJ| + |φ.1 mJ - φ.1 x| := abs_add_le _ _
          _ = δ / 2 + |φ.1 x - φ.1 mJ| := by rw [hv_close, abs_sub_comm]
          _ < δ / 2 + δ / 4 := by linarith
          _ = 3 * δ / 4 := by ring
      calc bump x * |v - φ.1 x| ≤ 1 * |v - φ.1 x| := mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _)
        _ = |v - φ.1 x| := one_mul _
        _ < 3 * δ / 4 := hvx
        _ < ε := by linarith
    · have hbz : bump x = 0 := hbump_zero x (not_lt.mp hxr)
      rw [hbz, zero_mul]
      exact hε
  · intro hmem
    let xL : J := ⟨m - r, by linarith, by linarith⟩
    let xR : J := ⟨m + r, by linarith, by linarith⟩
    have hbL : bump (xL : ℝ) = 0 := hbump_zero (m - r) (by simp [abs_of_pos hr_pos])
    have hbR : bump (xR : ℝ) = 0 := hbump_zero (m + r) (by simp [abs_of_pos hr_pos])
    have hbM : bump (mJ : ℝ) = 1 := by dsimp [bump, mJ]; simp
    have hψL : ψ.1 xL = φ.1 xL := by
      change (1 - bump (xL : ℝ)) * φ.1 xL + bump (xL : ℝ) * v = φ.1 xL
      rw [hbL]; ring
    have hψR : ψ.1 xR = φ.1 xR := by
      change (1 - bump (xR : ℝ)) * φ.1 xR + bump (xR : ℝ) * v = φ.1 xR
      rw [hbR]; ring
    have hψM : ψ.1 mJ = v := by
      change (1 - bump (mJ : ℝ)) * φ.1 mJ + bump (mJ : ℝ) * v = v
      rw [hbM]; ring
    have hdL : dist xL mJ < r₀ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |(m - r) - m| < r₀
      simpa [abs_of_pos hr_pos] using hr_lt_r₀
    have hdR : dist xR mJ < r₀ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |(m + r) - m| < r₀
      simpa [abs_of_pos hr_pos] using hr_lt_r₀
    have hcL : |φ.1 xL - φ.1 mJ| < δ / 4 := by simpa [Real.dist_eq] using hr₀ hdL
    have hcR : |φ.1 xR - φ.1 mJ| < δ / 4 := by simpa [Real.dist_eq] using hr₀ hdR
    rcases abs_lt.mp hcL with ⟨hcL1, hcL2⟩
    rcases abs_lt.mp hcR with ⟨hcR1, hcR2⟩
    have hxL_p : p ≤ (xL : ℝ) := by change p ≤ m - r; linarith
    have hxL_m : (xL : ℝ) ≤ mJ := by change m - r ≤ m; linarith
    have hm_xR : (mJ : ℝ) ≤ xR := by change m ≤ m + r; linarith
    have hxR_q : (xR : ℝ) ≤ q := by change m + r ≤ q; linarith
    have hm_ge_p : p ≤ (mJ : ℝ) := by change p ≤ m; linarith
    have hm_le_q : (mJ : ℝ) ≤ q := by change m ≤ q; linarith
    rcases hmem with hmono | hanti
    · have h1 : ψ.1 xL ≤ ψ.1 mJ := hmono xL mJ hxL_p hxL_m hm_le_q
      have h2 : ψ.1 mJ ≤ ψ.1 xR := hmono mJ xR hm_ge_p hm_xR hxR_q
      rw [hψL] at h1; rw [hψM] at h1 h2; rw [hψR] at h2
      dsimp [v] at h1 h2
      split_ifs at h1 h2 <;> linarith
    · have h1 : ψ.1 mJ ≤ ψ.1 xL := hanti xL mJ hxL_p hxL_m hm_le_q
      have h2 : ψ.1 xR ≤ ψ.1 mJ := hanti mJ xR hm_ge_p hm_xR hxR_q
      rw [hψL] at h1; rw [hψM] at h1 h2; rw [hψR] at h2
      dsimp [v] at h1 h2
      split_ifs at h1 h2 <;> linarith

def Idx2 : Type :=
  { pqnm : ℚ × ℚ × ℕ × ℕ //
    (0 : ℝ) ≤ pqnm.1 ∧ (pqnm.1 : ℝ) < pqnm.2.1 ∧ (pqnm.2.1 : ℝ) ≤ 1 / 2 ∧
    0 < pqnm.2.2.1 ∧ 0 < pqnm.2.2.2 }

instance : Countable Idx2 := Subtype.countable

def S (idx : Idx2) : Set ((unitInterval →ᵇ J) × (unitInterval →ᵇ J)) :=
  { uv |
    ((uv.1 0 : J) : ℝ) = idx.1.1 ∧
    ((uv.1 1 : J) : ℝ) = idx.1.2.1 ∧
    Monotone uv.1 ∧
    (∀ t₁ t₂ : unitInterval, dist (uv.1 t₁) (uv.1 t₂) ≤ dist t₁ t₂) ∧
    (Monotone uv.2 ∨ Antitone uv.2) ∧
    1 / (idx.1.2.2.1 : ℝ) ≤ |((uv.2 1 : J) : ℝ) - ((uv.2 0 : J) : ℝ)| ∧
    (∀ t₁ t₂ : unitInterval, dist (uv.2 t₁) (uv.2 t₂) ≤ dist t₁ t₂) ∧
    ((∀ t : unitInterval, ((uv.2 t : J) : ℝ) ≤ (idx.1.1 : ℝ) - 1 / (idx.1.2.2.2 : ℝ)) ∨
     (∀ t : unitInterval, (idx.1.2.1 : ℝ) + 1 / (idx.1.2.2.2 : ℝ) ≤ ((uv.2 t : J) : ℝ))) }

lemma isCompact_Lip1 :
    IsCompact { f : unitInterval →ᵇ J | ∀ t₁ t₂ : unitInterval, dist (f t₁) (f t₂) ≤ dist t₁ t₂ } := by
  let A : Set (unitInterval →ᵇ J) := { f | ∀ t₁ t₂ : unitInterval, dist (f t₁) (f t₂) ≤ dist t₁ t₂ }
  have hclosed : IsClosed A := by
    rw [show A = ⋂ (t₁ : unitInterval) (t₂ : unitInterval),
        { f : unitInterval →ᵇ J | dist (f t₁) (f t₂) ≤ dist t₁ t₂ } by
      ext f; simp only [A, mem_setOf_eq, mem_iInter]]
    refine isClosed_iInter fun t₁ => isClosed_iInter fun t₂ => ?_
    exact isClosed_Iic.preimage ((continuous_eval_const t₁).dist (continuous_eval_const t₂))
  refine BoundedContinuousFunction.arzela_ascoli₁ A hclosed ?_
  intro x₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun y hy ⟨f, hf⟩ => lt_of_le_of_lt (hf x₀ y) (by simpa [dist_comm] using hy)⟩

lemma isCompact_S (idx : Idx2) : IsCompact (S idx) := by
  let Lip1 : Set (unitInterval →ᵇ J) := { f | ∀ t₁ t₂ : unitInterval, dist (f t₁) (f t₂) ≤ dist t₁ t₂ }
  have hsub : S idx ⊆ Lip1 ×ˢ Lip1 := fun uv huv => ⟨huv.2.2.2.1, huv.2.2.2.2.2.2.1⟩
  have hval : ∀ t : unitInterval, Continuous (fun f : unitInterval →ᵇ J => ((f t : J) : ℝ)) :=
    fun t => continuous_subtype_val.comp (continuous_eval_const t)
  have h1 : IsClosed { uv : (unitInterval →ᵇ J) × (unitInterval →ᵇ J) | ((uv.1 0 : J) : ℝ) = idx.1.1 } :=
    isClosed_singleton.preimage ((hval 0).comp continuous_fst)
  have h2 : IsClosed { uv : (unitInterval →ᵇ J) × (unitInterval →ᵇ J) | ((uv.1 1 : J) : ℝ) = idx.1.2.1 } :=
    isClosed_singleton.preimage ((hval 1).comp continuous_fst)
  have h3 : IsClosed { uv : (unitInterval →ᵇ J) × (unitInterval →ᵇ J) | Monotone uv.1 } := by
    have : { uv : (unitInterval →ᵇ J) × (unitInterval →ᵇ J) | Monotone uv.1 } =
        ⋂ (t₁ : unitInterval) (t₂ : unitInterval) (_ : t₁ ≤ t₂),
          { uv | ((uv.1 t₁ : J) : ℝ) ≤ ((uv.1 t₂ : J) : ℝ) } := by
      ext uv
      simp only [mem_setOf_eq, mem_iInter]
      exact ⟨fun h t₁ t₂ ht => h ht, fun h t₁ t₂ ht => h t₁ t₂ ht⟩
    rw [this]
    exact isClosed_iInter fun t₁ => isClosed_iInter fun t₂ => isClosed_iInter fun _ =>
      isClosed_le ((hval t₁).comp continuous_fst) ((hval t₂).comp continuous_fst)
  have h4 : IsClosed { uv : (unitInterval →ᵇ J) × (unitInterval →ᵇ J) |
      ∀ t₁ t₂ : unitInterval, dist (uv.1 t₁) (uv.1 t₂) ≤ dist t₁ t₂ } := by
    rw [show { uv : (unitInterval →ᵇ J) × (unitInterval →ᵇ J) |
        ∀ t₁ t₂ : unitInterval, dist (uv.1 t₁) (uv.1 t₂) ≤ dist t₁ t₂ } =
        ⋂ (t₁ : unitInterval) (t₂ : unitInterval),
          { uv | dist (uv.1 t₁) (uv.1 t₂) ≤ dist t₁ t₂ } by
      ext uv; simp only [mem_setOf_eq, mem_iInter]]
    exact isClosed_iInter fun t₁ => isClosed_iInter fun t₂ =>
      isClosed_Iic.preimage (((continuous_eval_const t₁).comp continuous_fst).dist
        ((continuous_eval_const t₂).comp continuous_fst))
  have h5 : IsClosed { uv : (unitInterval →ᵇ J) × (unitInterval →ᵇ J) | Monotone uv.2 ∨ Antitone uv.2 } := by
    have h5a : IsClosed { uv : (unitInterval →ᵇ J) × (unitInterval →ᵇ J) | Monotone uv.2 } := by
      have : { uv : (unitInterval →ᵇ J) × (unitInterval →ᵇ J) | Monotone uv.2 } =
          ⋂ (t₁ : unitInterval) (t₂ : unitInterval) (_ : t₁ ≤ t₂),
            { uv | ((uv.2 t₁ : J) : ℝ) ≤ ((uv.2 t₂ : J) : ℝ) } := by
        ext uv
        simp only [mem_setOf_eq, mem_iInter]
        exact ⟨fun h t₁ t₂ ht => h ht, fun h t₁ t₂ ht => h t₁ t₂ ht⟩
      rw [this]
      exact isClosed_iInter fun t₁ => isClosed_iInter fun t₂ => isClosed_iInter fun _ =>
        isClosed_le ((hval t₁).comp continuous_snd) ((hval t₂).comp continuous_snd)
    have h5b : IsClosed { uv : (unitInterval →ᵇ J) × (unitInterval →ᵇ J) | Antitone uv.2 } := by
      have : { uv : (unitInterval →ᵇ J) × (unitInterval →ᵇ J) | Antitone uv.2 } =
          ⋂ (t₁ : unitInterval) (t₂ : unitInterval) (_ : t₁ ≤ t₂),
            { uv | ((uv.2 t₂ : J) : ℝ) ≤ ((uv.2 t₁ : J) : ℝ) } := by
        ext uv
        simp only [mem_setOf_eq, mem_iInter]
        exact ⟨fun h t₁ t₂ ht => h ht, fun h t₁ t₂ ht => h t₁ t₂ ht⟩
      rw [this]
      exact isClosed_iInter fun t₁ => isClosed_iInter fun t₂ => isClosed_iInter fun _ =>
        isClosed_le ((hval t₂).comp continuous_snd) ((hval t₁).comp continuous_snd)
    exact h5a.union h5b
  have h6 : IsClosed { uv : (unitInterval →ᵇ J) × (unitInterval →ᵇ J) |
      1 / (idx.1.2.2.1 : ℝ) ≤ |((uv.2 1 : J) : ℝ) - ((uv.2 0 : J) : ℝ)| } :=
    isClosed_Ici.preimage (continuous_abs.comp (((hval 1).comp continuous_snd).sub ((hval 0).comp continuous_snd)))
  have h7 : IsClosed { uv : (unitInterval →ᵇ J) × (unitInterval →ᵇ J) |
      ∀ t₁ t₂ : unitInterval, dist (uv.2 t₁) (uv.2 t₂) ≤ dist t₁ t₂ } := by
    rw [show { uv : (unitInterval →ᵇ J) × (unitInterval →ᵇ J) |
        ∀ t₁ t₂ : unitInterval, dist (uv.2 t₁) (uv.2 t₂) ≤ dist t₁ t₂ } =
        ⋂ (t₁ : unitInterval) (t₂ : unitInterval),
          { uv | dist (uv.2 t₁) (uv.2 t₂) ≤ dist t₁ t₂ } by
      ext uv; simp only [mem_setOf_eq, mem_iInter]]
    exact isClosed_iInter fun t₁ => isClosed_iInter fun t₂ =>
      isClosed_Iic.preimage (((continuous_eval_const t₁).comp continuous_snd).dist
        ((continuous_eval_const t₂).comp continuous_snd))
  have h8 : IsClosed { uv : (unitInterval →ᵇ J) × (unitInterval →ᵇ J) |
      (∀ t : unitInterval, ((uv.2 t : J) : ℝ) ≤ (idx.1.1 : ℝ) - 1 / (idx.1.2.2.2 : ℝ)) ∨
      (∀ t : unitInterval, (idx.1.2.1 : ℝ) + 1 / (idx.1.2.2.2 : ℝ) ≤ ((uv.2 t : J) : ℝ)) } := by
    have h8a : IsClosed { uv : (unitInterval →ᵇ J) × (unitInterval →ᵇ J) |
        ∀ t : unitInterval, ((uv.2 t : J) : ℝ) ≤ (idx.1.1 : ℝ) - 1 / (idx.1.2.2.2 : ℝ) } := by
      rw [show { uv : (unitInterval →ᵇ J) × (unitInterval →ᵇ J) |
          ∀ t : unitInterval, ((uv.2 t : J) : ℝ) ≤ (idx.1.1 : ℝ) - 1 / (idx.1.2.2.2 : ℝ) } =
          ⋂ t : unitInterval, { uv | ((uv.2 t : J) : ℝ) ≤ (idx.1.1 : ℝ) - 1 / (idx.1.2.2.2 : ℝ) } by ext; simp]
      exact isClosed_iInter fun t => isClosed_Iic.preimage ((hval t).comp continuous_snd)
    have h8b : IsClosed { uv : (unitInterval →ᵇ J) × (unitInterval →ᵇ J) |
        ∀ t : unitInterval, (idx.1.2.1 : ℝ) + 1 / (idx.1.2.2.2 : ℝ) ≤ ((uv.2 t : J) : ℝ) } := by
      rw [show { uv : (unitInterval →ᵇ J) × (unitInterval →ᵇ J) |
          ∀ t : unitInterval, (idx.1.2.1 : ℝ) + 1 / (idx.1.2.2.2 : ℝ) ≤ ((uv.2 t : J) : ℝ) } =
          ⋂ t : unitInterval, { uv | (idx.1.2.1 : ℝ) + 1 / (idx.1.2.2.2 : ℝ) ≤ ((uv.2 t : J) : ℝ) } by ext; simp]
      exact isClosed_iInter fun t => isClosed_Ici.preimage ((hval t).comp continuous_snd)
    exact h8a.union h8b
  have hS_closed : IsClosed (S idx) :=
    h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))
  exact (isCompact_Lip1.prod isCompact_Lip1).of_isClosed_subset hS_closed hsub

def K (idx : Idx2) : Set X :=
  { φ : X | ∃ u v : unitInterval →ᵇ J, (u, v) ∈ S idx ∧ ∀ t : unitInterval, φ.1 (u t) = φ.1 (v t) }

lemma isClosed_K (idx : Idx2) : IsClosed (K idx) := by
  have : CompactSpace (S idx) := isCompact_iff_compactSpace.mp (isCompact_S idx)
  let C : Set (X × S idx) := { p | ∀ t : unitInterval, p.1.1 (p.2.1.1 t) = p.1.1 (p.2.1.2 t) }
  have hC_closed : IsClosed C := by
    rw [show C = ⋂ t : unitInterval, { p : X × S idx | p.1.1 (p.2.1.1 t) = p.1.1 (p.2.1.2 t) } by ext; simp [C]]
    refine isClosed_iInter fun t => ?_
    have heval1 : Continuous (fun p : X × S idx => p.1.1 (p.2.1.1 t)) :=
      continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_eval_const t).comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))))
    have heval2 : Continuous (fun p : X × S idx => p.1.1 (p.2.1.2 t)) :=
      continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_eval_const t).comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
    exact isClosed_eq heval1 heval2
  have hK_eq : K idx = Prod.fst '' C := by
    ext φ
    constructor
    · rintro ⟨u, v, huv, h⟩
      exact ⟨(φ, ⟨(u, v), huv⟩), h, rfl⟩
    · rintro ⟨⟨φ', ⟨⟨u, v⟩, huv⟩⟩, h, rfl⟩
      exact ⟨u, v, huv, h⟩
  rw [hK_eq]
  exact isClosedMap_fst_of_compactSpace _ hC_closed

lemma hat_sum_eq_one {M : ℕ} (hM : 0 < M) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    ∑ k ∈ Finset.range (M + 1), max 0 (1 - |x - (k : ℝ) * (1 / (2 * (M : ℝ)))| / (1 / (2 * (M : ℝ)))) = 1 := by
  let h : ℝ := 1 / (2 * (M : ℝ))
  have hh : 0 < h := by positivity
  have hMh : (M : ℝ) * h = 1 / 2 := by
    dsimp [h]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    field_simp
  by_cases hxM : x = 1 / 2
  · subst hxM
    rw [Finset.sum_eq_single M]
    · change max 0 (1 - |1 / 2 - (M : ℝ) * h| / h) = 1
      rw [hMh]; norm_num
    · intro k hk hne
      have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hk_lt : (k : ℝ) < M := by exact_mod_cast lt_of_le_of_ne hk_le hne
      rw [max_eq_left]
      rw [sub_nonpos, one_le_div hh, ← hMh, ← sub_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hk_lt.le) hh.le)]
      have h1 : (k : ℝ) + 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne hk_le hne)
      nlinarith
    · intro hm; exfalso; exact hm (Finset.mem_range.mpr (Nat.lt_succ_self M))
  · have hx_lt : x < (M : ℝ) * h := by rw [hMh]; exact lt_of_le_of_ne hx1 hxM
    let j : ℕ := Nat.floor (x / h)
    have hj_le : (j : ℝ) ≤ x / h := Nat.floor_le (div_nonneg hx0 hh.le)
    have hj_lt_succ : x / h < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hj_lt_M : j < M := by
      have : (j : ℝ) < M := lt_of_le_of_lt hj_le ((div_lt_iff₀ hh).mpr hx_lt)
      exact_mod_cast this
    have hjh_le : (j : ℝ) * h ≤ x := (le_div_iff₀ hh).mp hj_le
    have hx_lt_j1h : x < ((j + 1 : ℕ) : ℝ) * h := by
      push_cast; exact (div_lt_iff₀ hh).mp hj_lt_succ
    have hzero : ∀ k ∈ ((Finset.range (M + 1)).erase j).erase (j + 1),
        max 0 (1 - |x - (k : ℝ) * h| / h) = 0 := by
      intro k hk
      simp only [Finset.mem_erase, Finset.mem_range] at hk
      obtain ⟨hk1, hk0, _⟩ := hk
      rw [max_eq_left]
      rw [sub_nonpos, one_le_div hh]
      rcases lt_or_gt_of_ne hk0 with hlt | hgt
      · have hk_le : (k + 1 : ℕ) ≤ j := hlt
        have hk_real : ((k : ℝ) + 1) * h ≤ (j : ℝ) * h := by
          apply mul_le_mul_of_nonneg_right _ hh.le
          exact_mod_cast hk_le
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have h_ge : j + 2 ≤ k := by omega
        have hk_real : ((j + 1 : ℕ) : ℝ) * h + h ≤ (k : ℝ) * h := by
          have : ((j + 2 : ℕ) : ℝ) * h ≤ (k : ℝ) * h :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast h_ge) hh.le
          push_cast at this ⊢
          linarith
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
    have hmem_j : j ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    have hmem_j1 : j + 1 ∈ (Finset.range (M + 1)).erase j :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_j1,
      Finset.sum_eq_zero (fun k hk => hzero k hk), add_zero]
    have hterm1 : max 0 (1 - |x - (j : ℝ) * h| / h) = 1 - (x - (j : ℝ) * h) / h := by
      rw [abs_of_nonneg (sub_nonneg.mpr hjh_le), max_eq_right]
      rw [sub_nonneg, div_le_one hh]
      push_cast at hx_lt_j1h
      linarith
    have hterm2 : max 0 (1 - |x - ((j + 1 : ℕ) : ℝ) * h| / h) = 1 - (((j + 1 : ℕ) : ℝ) * h - x) / h := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx_lt_j1h.le), max_eq_right]
      rw [sub_nonneg, div_le_one hh]
      push_cast
      linarith
    rw [hterm1, hterm2]
    push_cast
    have hh_ne : h ≠ 0 := hh.ne'
    field_simp
    ring

lemma monotone_variation_sum {v : unitInterval → ℝ} (hv : Monotone v ∨ Antitone v)
    {K_cnt : ℕ} {t : ℕ → unitInterval} (ht : ∀ j₁ j₂, j₁ ≤ j₂ → t j₁ ≤ t j₂)
    (hv_bounds : ∀ r, 0 ≤ v r ∧ v r ≤ 1 / 2) :
    ∑ i ∈ Finset.range K_cnt, |v (t (2 * i + 1)) - v (t (2 * i))| ≤ 1 / 2 := by
  have hstep : ∀ i : ℕ, |v (t (2 * i + 1)) - v (t (2 * i))| ≤
      |v (t (2 * (i + 1))) - v (t (2 * i))| := by
    intro i
    have h1 : t (2 * i) ≤ t (2 * i + 1) := ht _ _ (by omega)
    have h2 : t (2 * i + 1) ≤ t (2 * (i + 1)) := ht _ _ (by omega)
    rcases hv with hm | ha
    · rw [abs_of_nonneg (sub_nonneg.mpr (hm h1)), abs_of_nonneg (sub_nonneg.mpr (hm (h1.trans h2)))]
      linarith [hm h2]
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ha h1)),
        abs_sub_comm (v (t (2 * (i + 1)))), abs_of_nonneg (sub_nonneg.mpr (ha (h1.trans h2)))]
      linarith [ha h2]
  have hsum_le : ∑ i ∈ Finset.range K_cnt, |v (t (2 * i + 1)) - v (t (2 * i))| ≤
      ∑ i ∈ Finset.range K_cnt, |v (t (2 * (i + 1))) - v (t (2 * i))| :=
    Finset.sum_le_sum fun i _ => hstep i
  have hteles : ∀ m : ℕ, ∑ i ∈ Finset.range m, |v (t (2 * (i + 1))) - v (t (2 * i))| =
      |v (t (2 * m)) - v (t 0)| := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have h0m : t 0 ≤ t (2 * m) := ht _ _ (by omega)
      have hmm : t (2 * m) ≤ t (2 * (m + 1)) := ht _ _ (by omega)
      rcases hv with hm | ha
      · rw [abs_of_nonneg (sub_nonneg.mpr (hm h0m)),
          abs_of_nonneg (sub_nonneg.mpr (hm hmm)),
          abs_of_nonneg (sub_nonneg.mpr (hm (h0m.trans hmm)))]
        ring
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ha h0m)),
          abs_sub_comm (v (t (2 * (m + 1)))), abs_of_nonneg (sub_nonneg.mpr (ha hmm)),
          abs_sub_comm (v (t (2 * (m + 1)))), abs_of_nonneg (sub_nonneg.mpr (ha (h0m.trans hmm)))]
        ring
  rw [hteles K_cnt] at hsum_le
  have h0 := hv_bounds (t 0)
  have hm := hv_bounds (t (2 * K_cnt))
  have hdiff : |v (t (2 * K_cnt)) - v (t 0)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact hsum_le.trans hdiff

set_option maxHeartbeats 800000 in
lemma dense_compl_K (idx : Idx2) : Dense (K idx)ᶜ := by
  rw [Metric.dense_iff]
  intro φ ε hε
  let p : ℝ := idx.1.1
  let q : ℝ := idx.1.2.1
  have hp0 : 0 ≤ p := idx.2.1
  have hpq : p < q := idx.2.2.1
  have hqhalf : q ≤ 1 / 2 := idx.2.2.2.1
  have huc : UniformContinuous φ.1 := CompactSpace.uniformContinuous_of_continuous φ.1.continuous
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp huc (ε / 3) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη_pos
  let N1 : ℕ := N + 1
  have hN1_pos : 0 < N1 := Nat.succ_pos N
  let M : ℕ := 4 * N1
  have hM_pos : 0 < M := by positivity
  let h : ℝ := 1 / (2 * (M : ℝ))
  have hh_pos : 0 < h := by positivity
  have hh_lt_eta : h < η := by
    calc h = 1 / (8 * (N1 : ℝ)) := by dsimp [h, M]; push_cast; ring
      _ < 1 / ((N : ℝ) + 1) := by
        apply one_div_lt_one_div_of_lt (by positivity)
        push_cast [N1]
        linarith
      _ = 1 / (N + 1 : ℝ) := rfl
      _ < η := hN
  let hat : ℕ → ℝ → ℝ := fun k x => max 0 (1 - |x - (k : ℝ) * h| / h)
  have hhat_cont : ∀ k, Continuous (hat k) := fun k =>
    continuous_const.max (continuous_const.sub ((continuous_abs.comp (continuous_id.sub continuous_const)).div_const h))
  have hhat_lip : ∀ k x y, |hat k x - hat k y| ≤ (1 / h) * |x - y| := fun k x y => by
    have h1 : |max (0 : ℝ) (1 - |x - k * h| / h) - max 0 (1 - |y - k * h| / h)| ≤
        |(1 - |x - k * h| / h) - (1 - |y - k * h| / h)| := by
      have : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
        rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
        · rw [max_eq_right ha, max_eq_right hb]
        · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
          linarith
        · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
            abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
          exact abs_nonneg _
      exact this _ _
    have h2 : |(1 - |x - k * h| / h) - (1 - |y - k * h| / h)| = |(|y - k * h| - |x - k * h|)| / h := by
      have : (1 - |x - k * h| / h) - (1 - |y - k * h| / h) = (|y - k * h| - |x - k * h|) / h := by ring
      rw [this, abs_div, abs_of_pos hh_pos]
    have h3 : |(|y - k * h| - |x - k * h|)| ≤ |x - y| := by
      rw [abs_sub_comm (|y - k * h|)]
      calc |(|x - k * h| - |y - k * h|)| ≤ |(x - k * h) - (y - k * h)| := abs_abs_sub_abs_le _ _
        _ = |x - y| := by ring_nf
    calc |hat k x - hat k y| ≤ |(1 - |x - k * h| / h) - (1 - |y - k * h| / h)| := h1
      _ = |(|y - k * h| - |x - k * h|)| / h := h2
      _ ≤ |x - y| / h := div_le_div_of_nonneg_right h3 hh_pos.le
      _ = (1 / h) * |x - y| := by ring
  let clamp : ℝ → J := fun r => ⟨max 0 (min r (1 / 2)), le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  let ψ_raw : ℝ → ℝ := fun x => ∑ k ∈ Finset.range (M + 1), φ.1 (clamp ((k : ℝ) * h)) * hat k x
  have hψ_cont : Continuous ψ_raw :=
    continuous_finset_sum _ fun k _ => continuous_const.mul (hhat_cont k)
  let L : ℝ := ((M + 1 : ℕ) : ℝ) * (1 / h)
  have hL_nonneg : 0 ≤ L := by positivity
  have hψ_lip : ∀ x y : ℝ, |ψ_raw x - ψ_raw y| ≤ L * |x - y| := fun x y => by
    calc |ψ_raw x - ψ_raw y|
        = |∑ k ∈ Finset.range (M + 1), φ.1 (clamp ((k : ℝ) * h)) * (hat k x - hat k y)| := by
          dsimp [ψ_raw]
          rw [← Finset.sum_sub_distrib]
          refine congr_arg abs (Finset.sum_congr rfl fun k _ => ?_)
          ring
      _ ≤ ∑ k ∈ Finset.range (M + 1), |φ.1 (clamp ((k : ℝ) * h)) * (hat k x - hat k y)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (M + 1), (1 / h) * |x - y| := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          have hφb := φ.2.1 (clamp ((k : ℝ) * h))
          rw [abs_of_nonneg hφb.1]
          calc φ.1 (clamp ((k : ℝ) * h)) * |hat k x - hat k y|
              ≤ 1 * |hat k x - hat k y| := mul_le_mul_of_nonneg_right hφb.2 (abs_nonneg _)
            _ = |hat k x - hat k y| := one_mul _
            _ ≤ (1 / h) * |x - y| := hhat_lip k x y
      _ = L * |x - y| := by simp [L]; ring
  have hψ_at_node : ∀ j ≤ M, ψ_raw ((j : ℝ) * h) = φ.1 (clamp ((j : ℝ) * h)) := fun j hj => by
    dsimp [ψ_raw]
    rw [Finset.sum_eq_single j]
    · simp [hat]
    · intro k hk hne
      have hk_diff : |(j : ℝ) - k| ≥ 1 := by
        have h1 : (j : ℤ) ≠ k := by exact_mod_cast hne.symm
        have h2 : |(j : ℤ) - k| ≥ 1 := Int.one_le_abs (sub_ne_zero.mpr h1)
        exact_mod_cast h2
      have hb0 : hat k ((j : ℝ) * h) = 0 := by
        dsimp [hat]
        rw [max_eq_left]
        rw [sub_nonpos, one_le_div hh_pos]
        have : (j : ℝ) * h - k * h = ((j : ℝ) - k) * h := by ring
        rw [this, abs_mul, abs_of_pos hh_pos]
        nlinarith
      rw [hb0, mul_zero]
    · intro hm; exfalso; exact hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hψ_bounds : ∀ x : J, 0 ≤ ψ_raw x ∧ ψ_raw x ≤ 1 := fun x => by
    dsimp [ψ_raw]
    have hsum1 := hat_sum_eq_one hM_pos x.2.1 x.2.2
    change ∑ k ∈ Finset.range (M + 1), hat k x = 1 at hsum1
    constructor
    · refine Finset.sum_nonneg fun k _ => mul_nonneg (φ.2.1 _).1 (le_max_left _ _)
    · calc ∑ k ∈ Finset.range (M + 1), φ.1 (clamp ((k : ℝ) * h)) * hat k x
          ≤ ∑ k ∈ Finset.range (M + 1), 1 * hat k x :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (φ.2.1 _).2 (le_max_left _ _)
        _ = 1 := by simp only [one_mul]; exact hsum1
  have hψ_close : ∀ x : J, |ψ_raw x - φ.1 x| ≤ ε / 3 := fun x => by
    have hsum1 := hat_sum_eq_one hM_pos x.2.1 x.2.2
    change ∑ k ∈ Finset.range (M + 1), hat k x = 1 at hsum1
    have hdiff : ψ_raw x - φ.1 x = ∑ k ∈ Finset.range (M + 1), (φ.1 (clamp ((k : ℝ) * h)) - φ.1 x) * hat k x := by
      dsimp [ψ_raw]
      have : φ.1 x = ∑ k ∈ Finset.range (M + 1), φ.1 x * hat k x := by
        rw [← Finset.mul_sum, hsum1, mul_one]
      nth_rw 1 [this]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hdiff]
    calc |∑ k ∈ Finset.range (M + 1), (φ.1 (clamp ((k : ℝ) * h)) - φ.1 x) * hat k x|
        ≤ ∑ k ∈ Finset.range (M + 1), |(φ.1 (clamp ((k : ℝ) * h)) - φ.1 x) * hat k x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (M + 1), (ε / 3) * hat k x := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hhat_nn : 0 ≤ hat k x := le_max_left _ _
          rw [abs_mul, abs_of_nonneg hhat_nn]
          by_cases hpos : 0 < hat k x
          · have hlt : |(x : ℝ) - (k : ℝ) * h| < h := by
              have h1 : 0 < 1 - |(x : ℝ) - (k : ℝ) * h| / h := by
                dsimp [hat] at hpos
                exact (lt_max_iff.mp hpos).resolve_left (lt_irrefl 0)
              rw [sub_pos, div_lt_one hh_pos] at h1
              exact h1
            have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hkh_mem : (k : ℝ) * h ∈ Icc (0 : ℝ) (1 / 2) := by
              refine ⟨by positivity, ?_⟩
              calc (k : ℝ) * h ≤ (M : ℝ) * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le) hh_pos.le
                _ = 1 / 2 := by dsimp [h]; have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'; field_simp
            have hclamp_eq : (clamp ((k : ℝ) * h) : ℝ) = (k : ℝ) * h := by
              dsimp [clamp]; rw [min_eq_left hkh_mem.2, max_eq_right hkh_mem.1]
            have hdist : dist (clamp ((k : ℝ) * h)) x < η := by
              rw [Subtype.dist_eq, Real.dist_eq, hclamp_eq, abs_sub_comm]
              exact lt_trans hlt hh_lt_eta
            have hφ_c : |φ.1 (clamp ((k : ℝ) * h)) - φ.1 x| < ε / 3 := by
              simpa [Real.dist_eq] using hη hdist
            exact mul_le_mul_of_nonneg_right hφ_c.le hpos.le
          · have hz : hat k x = 0 := le_antisymm (not_lt.mp hpos) (le_max_left _ _)
            simp [hz]
      _ = ε / 3 := by rw [← Finset.mul_sum, hsum1, mul_one]
  let m₀ : ℝ := if (p + q) / 2 = 1 / 4 then (3 * p + q) / 4 else (p + q) / 2
  have hpm₀ : p < m₀ := by dsimp [m₀]; split_ifs <;> linarith
  have hm₀q : m₀ < q := by dsimp [m₀]; split_ifs <;> linarith
  have hm₀_ne : m₀ ≠ 1 / 4 := by dsimp [m₀]; split_ifs with h_eq <;> [linarith; exact h_eq]
  let r : ℝ := min (min (m₀ - p) (q - m₀)) |m₀ - 1 / 4| / 2
  have hr_pos : 0 < r :=
    half_pos (lt_min (lt_min (sub_pos.mpr hpm₀) (sub_pos.mpr hm₀q)) (abs_pos.mpr (sub_ne_zero.mpr hm₀_ne)))
  have hpm₀r : p < m₀ - r := by
    have : r ≤ (m₀ - p) / 2 := by dsimp [r]; linarith [min_le_left (min (m₀ - p) (q - m₀)) |m₀ - 1 / 4|, min_le_left (m₀ - p) (q - m₀)]
    linarith
  have hm₀rq : m₀ + r < q := by
    have : r ≤ (q - m₀) / 2 := by dsimp [r]; linarith [min_le_left (min (m₀ - p) (q - m₀)) |m₀ - 1 / 4|, min_le_right (m₀ - p) (q - m₀)]
    linarith
  have hq_not_r : |1 / 4 - m₀| ≥ r := by
    have : r ≤ |m₀ - 1 / 4| / 2 := by dsimp [r]; linarith [min_le_right (min (m₀ - p) (q - m₀)) |m₀ - 1 / 4|]
    rw [abs_sub_comm]
    linarith [abs_pos.mpr (sub_ne_zero.mpr hm₀_ne)]
  let δ : ℝ := min (ε / 4) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_eps4 : δ ≤ ε / 4 := min_le_left _ _
  let β : ℝ → ℝ := fun x => max 0 (min 1 (2 - 2 * |x - m₀| / r))
  have hβ_cont : Continuous β :=
    continuous_const.max (continuous_const.min (continuous_const.sub ((continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))).div_const r)))
  have hβ_bounds : ∀ x, 0 ≤ β x ∧ β x ≤ 1 := fun x => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hβ_zero : ∀ x, |x - m₀| ≥ r → β x = 0 := fun x hx => by
    dsimp [β]
    rw [max_eq_left]
    refine min_le_of_right_le ?_
    rw [sub_nonpos, le_div_iff₀ hr_pos]
    linarith
  have hβ_one : ∀ x, |x - m₀| ≤ r / 2 → β x = 1 := fun x hx => by
    dsimp [β]
    have h1 : 1 ≤ 2 - 2 * |x - m₀| / r := by
      have : 2 * |x - m₀| / r ≤ 1 := by rw [div_le_one hr_pos]; linarith
      linarith
    rw [min_eq_left h1, max_eq_right (by norm_num)]
  have hβ_lip : ∀ x y : ℝ, |β x - β y| ≤ (2 / r) * |x - y| := fun x y => by
    have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
          abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
        exact abs_nonneg _
    have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b => by
      rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
      · rw [min_eq_right ha, min_eq_right hb]
      · rw [min_eq_right ha, min_eq_left hb, abs_sub_comm, abs_of_nonneg (by linarith),
          abs_sub_comm a b, abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]
        exact abs_nonneg _
    calc |β x - β y| ≤ |min 1 (2 - 2 * |x - m₀| / r) - min 1 (2 - 2 * |y - m₀| / r)| := hmax _ _
      _ ≤ |(2 - 2 * |x - m₀| / r) - (2 - 2 * |y - m₀| / r)| := hmin _ _
      _ = 2 / r * |(|y - m₀| - |x - m₀|)| := by
          have : (2 - 2 * |x - m₀| / r) - (2 - 2 * |y - m₀| / r) = (2 / r) * (|y - m₀| - |x - m₀|) := by ring
          rw [this, abs_mul, abs_of_pos (div_pos (by norm_num) hr_pos)]
      _ ≤ (2 / r) * |x - y| := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) hr_pos.le)
          rw [abs_sub_comm (|y - m₀|)]
          calc |(|x - m₀| - |y - m₀|)| ≤ |(x - m₀) - (y - m₀)| := abs_abs_sub_abs_le _ _
            _ = |x - y| := by ring_nf
  let ψ₁ : J → ℝ := fun x => ψ_raw x * (1 - δ * β x)
  let L' : ℝ := L + 2 / r
  have hψ₁_lip : ∀ x y : J, |ψ₁ x - ψ₁ y| ≤ L' * |(x : ℝ) - (y : ℝ)| := fun x y => by
    dsimp [ψ₁]
    have hdiff : ψ_raw x * (1 - δ * β x) - ψ_raw y * (1 - δ * β y) =
        (ψ_raw x - ψ_raw y) * (1 - δ * β x) + ψ_raw y * (δ * (β y - β x)) := by ring
    rw [hdiff]
    have hb := hβ_bounds x
    have hyb := hψ_bounds y
    have h1 : |1 - δ * β x| ≤ 1 := abs_le.mpr ⟨by nlinarith [hb.1, hb.2], by nlinarith [hb.1, hb.2]⟩
    calc |(ψ_raw x - ψ_raw y) * (1 - δ * β x) + ψ_raw y * (δ * (β y - β x))|
        ≤ |(ψ_raw x - ψ_raw y) * (1 - δ * β x)| + |ψ_raw y * (δ * (β y - β x))| := abs_add_le _ _
      _ = |ψ_raw x - ψ_raw y| * |1 - δ * β x| + |ψ_raw y| * (δ * |β y - β x|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hδ_pos]
      _ ≤ |ψ_raw x - ψ_raw y| * 1 + 1 * (1 * ((2 / r) * |(y : ℝ) - (x : ℝ)|)) := by
          refine add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) ?_
          refine mul_le_mul (by rw [abs_of_nonneg hyb.1]; exact hyb.2) ?_ (by positivity) (by norm_num)
          exact mul_le_mul (by linarith) (hβ_lip y x) (abs_nonneg _) (by norm_num)
      _ ≤ L * |(x : ℝ) - (y : ℝ)| + (2 / r) * |(x : ℝ) - (y : ℝ)| := by
          rw [mul_one, one_mul, one_mul, abs_sub_comm (y : ℝ) (x : ℝ)]
          linarith [hψ_lip x y]
      _ = L' * |(x : ℝ) - (y : ℝ)| := by dsimp [L']; ring
  obtain ⟨K_raw, hK_raw⟩ := exists_nat_gt ((L / 2 + L' * r) / δ)
  let K_cnt : ℕ := K_raw + 1
  have hK_pos : 0 < K_cnt := Nat.succ_pos K_raw
  have hK_ineq : L / 2 < (K_cnt : ℝ) * δ - L' * r := by
    have h1 : (L / 2 + L' * r) / δ < K_cnt := lt_trans hK_raw (by push_cast [K_cnt]; linarith)
    have h2 : L / 2 + L' * r < (K_cnt : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp h1
    linarith
  let d : ℝ := r / (2 * (K_cnt : ℝ))
  have hd_pos : 0 < d := by positivity
  let a' : ℝ := m₀ - r / 2
  let c : ℕ → ℝ := fun i => a' + (2 * (i : ℝ) + 1) * d
  let w : ℝ → ℝ := fun x => δ * ∑ i ∈ Finset.range K_cnt, max 0 (1 - |x - c i| / d)
  have hw_cont : Continuous w :=
    continuous_const.mul (continuous_finset_sum _ fun i _ =>
      continuous_const.max (continuous_const.sub ((continuous_abs.comp (continuous_id.sub continuous_const)).div_const d)))
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x =>
    mul_nonneg hδ_pos.le (Finset.sum_nonneg fun i _ => le_max_left _ _)
  have hw_le_delta : ∀ x, w x ≤ δ := fun x => by
    dsimp [w]
    suffices hsum : ∑ i ∈ Finset.range K_cnt, max 0 (1 - |x - c i| / d) ≤ 1 by
      nlinarith
    by_cases hex : ∃ i ∈ Finset.range K_cnt, 0 < max 0 (1 - |x - c i| / d)
    · obtain ⟨i₀, hi₀_mem, hi₀_pos⟩ := hex
      have hi₀_lt : |x - c i₀| < d := by
        have : 0 < 1 - |x - c i₀| / d := (lt_max_iff.mp hi₀_pos).resolve_left (lt_irrefl 0)
        rwa [sub_pos, div_lt_one hd_pos] at this
      rw [Finset.sum_eq_single i₀]
      · refine max_le (by norm_num) ?_
        have : 0 ≤ |x - c i₀| / d := div_nonneg (abs_nonneg _) hd_pos.le
        linarith
      · intro j hj hne
        rw [max_eq_left]
        rw [sub_nonpos, one_le_div hd_pos]
        have hdiff_c : |c j - c i₀| ≥ 2 * d := by
          have hij : |(j : ℤ) - i₀| ≥ 1 := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne))
          have hij_r : |(j : ℝ) - i₀| ≥ 1 := by exact_mod_cast hij
          have hc_eq : c j - c i₀ = 2 * ((j : ℝ) - i₀) * d := by dsimp [c]; ring
          rw [hc_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hd_pos]
          nlinarith only [hij_r, hd_pos]
        have htri : |c j - c i₀| ≤ |x - c i₀| + |x - c j| := by
          calc |c j - c i₀| = |(x - c i₀) - (x - c j)| := by ring_nf
            _ ≤ |x - c i₀| + |x - c j| := abs_sub _ _
        linarith
      · intro hnot; exfalso; exact hnot hi₀_mem
    · push_neg at hex
      have h0 : ∑ i ∈ Finset.range K_cnt, max 0 (1 - |x - c i| / d) ≤ ∑ _i ∈ Finset.range K_cnt, (0 : ℝ) :=
        Finset.sum_le_sum fun i hi => hex i hi
      simp at h0
      linarith
  have hw_zero_outside : ∀ x, |x - m₀| ≥ r / 2 → w x = 0 := fun x hx => by
    dsimp [w]
    suffices h0 : ∑ i ∈ Finset.range K_cnt, max 0 (1 - |x - c i| / d) = 0 by rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [max_eq_left]
    rw [sub_nonpos, one_le_div hd_pos]
    have hi_lt : (i : ℝ) + 1 ≤ K_cnt := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have hci_lo : a' + d ≤ c i := by
      dsimp [c]
      have hi_nn : (0 : ℝ) ≤ i := by positivity
      nlinarith
    have hci_hi : c i ≤ m₀ + r / 2 - d := by
      dsimp [c, a']
      have h2Kd : 2 * (K_cnt : ℝ) * d = r := by
        dsimp [d]
        have hK0 : (K_cnt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
        field_simp
      nlinarith
    rcases le_or_gt 0 (x - m₀) with hge | hlt
    · have hx_hi : m₀ + r / 2 ≤ x := by rw [abs_of_nonneg hge] at hx; linarith
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hx_lo : x ≤ m₀ - r / 2 := by rw [abs_of_neg hlt] at hx; linarith
      rw [abs_sub_comm, abs_of_nonneg (by dsimp [a'] at hci_lo; linarith)]
      dsimp [a'] at hci_lo
      linarith
  let φ_tilde_c : C(J, ℝ) :=
    ⟨fun x => ψ_raw x * (1 - δ * β x) + w x,
      ((hψ_cont.comp continuous_subtype_val).mul
        (continuous_const.sub (continuous_const.mul (hβ_cont.comp continuous_subtype_val)))).add
        (hw_cont.comp continuous_subtype_val)⟩
  let φ_tilde_space : Space := mkOfCompact φ_tilde_c
  have hφ_tilde_mem : φ_tilde_space ∈ X := by
    refine ⟨fun x => ?_, ?_, ?_, ?_⟩
    · change 0 ≤ ψ_raw x * (1 - δ * β x) + w x ∧ ψ_raw x * (1 - δ * β x) + w x ≤ 1
      have hb := hβ_bounds x
      have hψb := hψ_bounds x
      have hw0 := hw_nonneg x
      have hw1 := hw_le_delta x
      constructor
      · exact add_nonneg (mul_nonneg hψb.1 (by nlinarith [hb.1, hb.2])) hw0
      · by_cases hxr : |(x : ℝ) - m₀| ≤ r / 2
        · have hb1 : β x = 1 := hβ_one x hxr
          rw [hb1, mul_one]
          nlinarith [hψb.1, hψb.2, hw1]
        · have hwz : w x = 0 := hw_zero_outside x (not_lt.mp (fun hlt => hxr hlt.le))
          rw [hwz, add_zero]
          have h1 : 1 - δ * β x ≤ 1 := by nlinarith only [hδ_pos, hb.1]
          have h2 : 0 ≤ 1 - δ * β x := by nlinarith only [hδ_pos, hδ_le_half, hb.1, hb.2]
          calc ψ_raw x * (1 - δ * β x) ≤ 1 * 1 := mul_le_mul hψb.2 h1 h2 (by norm_num)
            _ = 1 := one_mul 1
    · have hb0 : β (j0 : ℝ) = 0 := hβ_zero 0 (by
        rw [abs_sub_comm, abs_of_nonneg (by linarith only [hp0, hpm₀r, hr_pos])]
        linarith only [hp0, hpm₀r])
      have hw0 : w (j0 : ℝ) = 0 := hw_zero_outside 0 (by
        rw [abs_sub_comm, abs_of_nonneg (by linarith only [hp0, hpm₀r, hr_pos])]
        linarith only [hp0, hpm₀r, hr_pos])
      have hnode0 : ψ_raw (j0 : ℝ) = φ.1 j0 := by
        have h0_eq : (j0 : ℝ) = ((0 : ℕ) : ℝ) * h := by dsimp [j0]; norm_num
        have hclamp_0 : clamp (((0 : ℕ) : ℝ) * h) = j0 := by
          ext; rw [← h0_eq]; dsimp [clamp, j0]; norm_num
        rw [h0_eq, hψ_at_node 0 (Nat.zero_le M), hclamp_0]
      change ψ_raw (j0 : ℝ) * (1 - δ * β (j0 : ℝ)) + w (j0 : ℝ) = 0
      rw [hb0, hw0, hnode0, φ.2.2.1]; ring
    · have hbq : β (jQuarter : ℝ) = 0 := hβ_zero (1 / 4) hq_not_r
      have hwq : w (jQuarter : ℝ) = 0 := hw_zero_outside (1 / 4) (by linarith only [hq_not_r, hr_pos])
      have hnodeq : ψ_raw (jQuarter : ℝ) = φ.1 jQuarter := by
        have hq_eq : (jQuarter : ℝ) = ((2 * N1 : ℕ) : ℝ) * h := by
          dsimp [jQuarter, h, M]; push_cast; field_simp
        have hclamp_q : clamp (((2 * N1 : ℕ) : ℝ) * h) = jQuarter := by
          ext; rw [← hq_eq]; dsimp [clamp, jQuarter]; norm_num
        rw [hq_eq, hψ_at_node (2 * N1) (by omega), hclamp_q]
      change ψ_raw (jQuarter : ℝ) * (1 - δ * β (jQuarter : ℝ)) + w (jQuarter : ℝ) = 1
      rw [hbq, hwq, hnodeq, φ.2.2.2.1]; ring
    · have hbh : β (jHalf : ℝ) = 0 := hβ_zero (1 / 2) (by
        rw [abs_of_nonneg (by linarith only [hqhalf, hm₀rq, hr_pos])]
        linarith only [hqhalf, hm₀rq])
      have hwh : w (jHalf : ℝ) = 0 := hw_zero_outside (1 / 2) (by
        rw [abs_of_nonneg (by linarith only [hqhalf, hm₀rq, hr_pos])]
        linarith only [hqhalf, hm₀rq, hr_pos])
      have hnodeh : ψ_raw (jHalf : ℝ) = φ.1 jHalf := by
        have hh_eq : (jHalf : ℝ) = (M : ℝ) * h := by
          dsimp [jHalf, h]; have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'; field_simp
        have hclamp_h : clamp ((M : ℝ) * h) = jHalf := by
          ext; rw [← hh_eq]; dsimp [clamp, jHalf]; norm_num
        rw [hh_eq, hψ_at_node M le_rfl, hclamp_h]
      change ψ_raw (jHalf : ℝ) * (1 - δ * β (jHalf : ℝ)) + w (jHalf : ℝ) = 0
      rw [hbh, hwh, hnodeh, φ.2.2.2.2]; ring
  let φ_tilde : X := ⟨φ_tilde_space, hφ_tilde_mem⟩
  refine ⟨φ_tilde, ?_, ?_⟩
  · change dist φ_tilde_space φ.1 < ε
    rw [BoundedContinuousFunction.dist_lt_iff_of_compact hε]
    intro x
    rw [Real.dist_eq]
    change |ψ_raw x * (1 - δ * β x) + w x - φ.1 x| < ε
    have hb := hβ_bounds x
    have hψb := hψ_bounds x
    have hw0 := hw_nonneg x
    have hw1 := hw_le_delta x
    have hstep1 : |ψ_raw x * (1 - δ * β x) + w x - ψ_raw x| ≤ δ := by
      have : ψ_raw x * (1 - δ * β x) + w x - ψ_raw x = w x - δ * β x * ψ_raw x := by ring
      rw [this]
      have hprod0 : 0 ≤ δ * β x * ψ_raw x := mul_nonneg (mul_nonneg hδ_pos.le hb.1) hψb.1
      have hprod1 : δ * β x * ψ_raw x ≤ δ := by
        calc δ * β x * ψ_raw x ≤ δ * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hb.2 hδ_pos.le) hψb.2 hψb.1 (by positivity)
          _ = δ := by ring
      exact abs_le.mpr ⟨by linarith only [hw0, hprod1], by linarith only [hw1, hprod0]⟩
    calc |ψ_raw x * (1 - δ * β x) + w x - φ.1 x|
        ≤ |ψ_raw x * (1 - δ * β x) + w x - ψ_raw x| + |ψ_raw x - φ.1 x| := abs_sub_le _ _ _
      _ ≤ δ + ε / 3 := add_le_add hstep1 (hψ_close x)
      _ ≤ ε / 4 + ε / 3 := by linarith
      _ < ε := by linarith
  · rintro ⟨u, v, huv_S, huv_eq⟩
    obtain ⟨hu0, hu1, hu_mono, _, hv_mono, _, _, hv_disj⟩ := huv_S
    let y : ℕ → ℝ := fun j => a' + (j : ℝ) * d
    have hy_mem : ∀ j ≤ 2 * K_cnt, y j ∈ Icc p q := fun j hj => by
      dsimp [y, a']
      have hj_r : (j : ℝ) ≤ 2 * K_cnt := by exact_mod_cast hj
      have hj_nn : (0 : ℝ) ≤ j := by positivity
      have h2Kd : 2 * (K_cnt : ℝ) * d = r := by
        dsimp [d]; have hK0 : (K_cnt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'; field_simp
      constructor <;> nlinarith
    have hy_J : ∀ j ≤ 2 * K_cnt, y j ∈ Icc (0 : ℝ) (1 / 2) := fun j hj =>
      ⟨hp0.trans (hy_mem j hj).1, (hy_mem j hj).2.trans hqhalf⟩
    have ht_ex : ∀ j ≤ 2 * K_cnt, ∃ t : unitInterval, ((u t : J) : ℝ) = y j := fun j hj => by
      let clamp_I : ℝ → unitInterval := fun t =>
        ⟨max 0 (min t 1), le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
      have hcont : ContinuousOn (fun t : ℝ => ((u (clamp_I t) : J) : ℝ)) (Icc 0 1) := by
        refine (continuous_subtype_val.comp (u.continuous.comp ?_)).continuousOn
        exact Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
      have hu_0 : ((u (clamp_I 0) : J) : ℝ) = p := by
        have h0_eq : clamp_I 0 = 0 := by ext; dsimp [clamp_I]; norm_num
        rw [h0_eq, hu0]
      have hu_1 : ((u (clamp_I 1) : J) : ℝ) = q := by
        have h1_eq : clamp_I 1 = 1 := by ext; dsimp [clamp_I]; norm_num
        rw [h1_eq, hu1]
      have hym : y j ∈ Icc (p : ℝ) q := hy_mem j hj
      rw [← hu_0, ← hu_1] at hym
      obtain ⟨r_val, hr_mem, hr_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hym
      refine ⟨⟨r_val, hr_mem⟩, ?_⟩
      have hcl : clamp_I r_val = ⟨r_val, hr_mem⟩ := by
        ext; dsimp [clamp_I]; rw [min_eq_left hr_mem.2, max_eq_right hr_mem.1]
      change ((u (clamp_I r_val) : J) : ℝ) = y j at hr_eq
      rw [hcl] at hr_eq
      exact hr_eq
    have ht_seq : ∃ t : ℕ → unitInterval, (∀ j ≤ 2 * K_cnt, ((u (t j) : J) : ℝ) = y j) ∧
        (∀ j₁ j₂, j₁ ≤ j₂ → t j₁ ≤ t j₂) := by
      classical
      let g_raw : ℕ → unitInterval := fun j =>
        if hj : j ≤ 2 * K_cnt then Classical.choose (ht_ex j hj) else 1
      have hg_eq : ∀ j (hj : j ≤ 2 * K_cnt), ((u (g_raw j) : J) : ℝ) = y j := fun j hj => by
        dsimp [g_raw]; rw [dif_pos hj]; exact Classical.choose_spec (ht_ex j hj)
      refine ⟨fun j => if j ≤ 2 * K_cnt then g_raw j else 1, fun j hj => by simp [hj, hg_eq j hj], fun j₁ j₂ hj => ?_⟩
      by_cases h2 : j₂ ≤ 2 * K_cnt
      · have h1 : j₁ ≤ 2 * K_cnt := hj.trans h2
        simp only [h1, h2, ↓reduceIte]
        by_contra hlt
        have hgt : g_raw j₂ < g_raw j₁ := not_le.mp hlt
        have hum : u (g_raw j₂) ≤ u (g_raw j₁) := hu_mono hgt.le
        have hum_r : ((u (g_raw j₂) : J) : ℝ) ≤ ((u (g_raw j₁) : J) : ℝ) := hum
        rw [hg_eq j₂ h2, hg_eq j₁ h1] at hum_r
        rcases eq_or_lt_of_le hj with rfl | hlt_j
        · exact lt_irrefl _ hgt
        · have : y j₁ < y j₂ := by
            dsimp [y]
            have : (j₁ : ℝ) < j₂ := by exact_mod_cast hlt_j
            nlinarith
          linarith
      · by_cases h1 : j₁ ≤ 2 * K_cnt
        · simp only [h1, h2, ↓reduceIte]; exact (g_raw j₁).2.2
        · simp [h1, h2]
    obtain ⟨t, ht_eq, ht_mono⟩ := ht_seq
    have hw_even : ∀ i < K_cnt, w (y (2 * i)) = 0 := fun i _ => by
      dsimp [w]
      suffices h0 : ∑ k ∈ Finset.range K_cnt, max 0 (1 - |y (2 * i) - c k| / d) = 0 by rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h_le : 1 - |y (2 * i) - c k| / d ≤ 0 := by
        rw [sub_nonpos, one_le_div hd_pos]
        have hdiff : y (2 * i) - c k = (2 * ((i : ℝ) - k) - 1) * d := by
          dsimp [y, c]; push_cast; ring
        rw [hdiff, abs_mul, abs_of_pos hd_pos]
        have hint : |(2 * ((i : ℤ) - k) - 1)| ≥ 1 := by
          apply Int.one_le_abs
          omega
        have hr_int : |2 * ((i : ℝ) - k) - 1| ≥ 1 := by exact_mod_cast hint
        nlinarith only [hr_int, hd_pos]
      rw [max_eq_left h_le]
    have hw_odd : ∀ i < K_cnt, w (y (2 * i + 1)) = δ := fun i hi => by
      dsimp [w]
      have heq_c : y (2 * i + 1) = c i := by dsimp [y, c]; push_cast; ring
      rw [heq_c, Finset.sum_eq_single i]
      · simp
      · intro k _ hne
        have h_le : 1 - |c i - c k| / d ≤ 0 := by
          rw [sub_nonpos, one_le_div hd_pos]
          have hc_eq : c i - c k = 2 * ((i : ℝ) - k) * d := by dsimp [c]; ring
          rw [hc_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hd_pos]
          have hint : |(i : ℤ) - k| ≥ 1 := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne.symm))
          have hr_int : |(i : ℝ) - k| ≥ 1 := by exact_mod_cast hint
          nlinarith only [hr_int, hd_pos]
        rw [max_eq_left h_le]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hi)
    have hv_outside : ∀ s : unitInterval, φ_tilde.1 (v s) = ψ_raw (v s) := fun s => by
      have hm_pos : 0 < (idx.1.2.2.2 : ℝ) := by exact_mod_cast idx.2.2.2.2.2
      have hv_dist : |((v s : J) : ℝ) - m₀| ≥ r := by
        rcases hv_disj with hvL | hvR
        · have h1 := hvL s
          have h2 : ((v s : J) : ℝ) < p := by linarith [show 0 < 1 / (idx.1.2.2.2 : ℝ) by positivity]
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        · have h1 := hvR s
          have h2 : q < ((v s : J) : ℝ) := by linarith [show 0 < 1 / (idx.1.2.2.2 : ℝ) by positivity]
          rw [abs_of_nonneg (by linarith)]
          linarith
      have hb0 : β ((v s : J) : ℝ) = 0 := hβ_zero ((v s : J) : ℝ) hv_dist
      have hw0 : w ((v s : J) : ℝ) = 0 := hw_zero_outside ((v s : J) : ℝ) (by linarith)
      change ψ_raw (v s) * (1 - δ * β (v s)) + w (v s) = ψ_raw (v s)
      rw [hb0, hw0]; ring
    have hstep_i : ∀ i ∈ Finset.range K_cnt,
        δ - L' * d ≤ L * |((v (t (2 * i + 1)) : J) : ℝ) - ((v (t (2 * i)) : J) : ℝ)| := fun i hi => by
      have hi_lt : i < K_cnt := Finset.mem_range.mp hi
      have h_2i1_le : 2 * i + 1 ≤ 2 * K_cnt := by omega
      have h_2i_le : 2 * i ≤ 2 * K_cnt := by omega
      let u1 : J := u (t (2 * i + 1))
      let u0 : J := u (t (2 * i))
      have hu1_val : (u1 : ℝ) = y (2 * i + 1) := ht_eq (2 * i + 1) h_2i1_le
      have hu0_val : (u0 : ℝ) = y (2 * i) := ht_eq (2 * i) h_2i_le
      have heq1 : φ_tilde.1 u1 = φ_tilde.1 (v (t (2 * i + 1))) := huv_eq (t (2 * i + 1))
      have heq0 : φ_tilde.1 u0 = φ_tilde.1 (v (t (2 * i))) := huv_eq (t (2 * i))
      have hlhs : δ - L' * d ≤ |φ_tilde.1 u1 - φ_tilde.1 u0| := by
        have hdiff_eq : φ_tilde.1 u1 - φ_tilde.1 u0 = (ψ₁ u1 - ψ₁ u0) + (w u1 - w u0) := by
          change (ψ₁ u1 + w u1) - (ψ₁ u0 + w u0) = _
          ring
        rw [hdiff_eq]
        have htri : |w u1 - w u0| ≤ |ψ₁ u1 - ψ₁ u0 + (w u1 - w u0)| + |ψ₁ u1 - ψ₁ u0| := by
          calc |w u1 - w u0| = |(ψ₁ u1 - ψ₁ u0 + (w u1 - w u0)) - (ψ₁ u1 - ψ₁ u0)| := by ring_nf
            _ ≤ |ψ₁ u1 - ψ₁ u0 + (w u1 - w u0)| + |ψ₁ u1 - ψ₁ u0| := abs_sub _ _
        have hw_diff : |w u1 - w u0| = δ := by
          rw [hu1_val, hu0_val, hw_odd i hi_lt, hw_even i hi_lt, sub_zero, abs_of_pos hδ_pos]
        have hψ₁_diff : |ψ₁ u1 - ψ₁ u0| ≤ L' * d := by
          calc |ψ₁ u1 - ψ₁ u0| ≤ L' * |(u1 : ℝ) - (u0 : ℝ)| := hψ₁_lip u1 u0
            _ = L' * |y (2 * i + 1) - y (2 * i)| := by rw [hu1_val, hu0_val]
            _ = L' * d := by
              have : y (2 * i + 1) - y (2 * i) = d := by dsimp [y]; push_cast; ring
              rw [this, abs_of_pos hd_pos]
        linarith
      have hrhs : |φ_tilde.1 u1 - φ_tilde.1 u0| ≤
          L * |((v (t (2 * i + 1)) : J) : ℝ) - ((v (t (2 * i)) : J) : ℝ)| := by
        rw [heq1, heq0, hv_outside, hv_outside]
        exact hψ_lip _ _
      exact hlhs.trans hrhs
    have hsum_step : ∑ i ∈ Finset.range K_cnt, (δ - L' * d) ≤
        ∑ i ∈ Finset.range K_cnt, L * |((v (t (2 * i + 1)) : J) : ℝ) - ((v (t (2 * i)) : J) : ℝ)| :=
      Finset.sum_le_sum hstep_i
    have hlhs_sum : ∑ _i ∈ Finset.range K_cnt, (δ - L' * d) = (K_cnt : ℝ) * δ - L' * (r / 2) := by
      have hKd : (K_cnt : ℝ) * d = r / 2 := by
        dsimp [d]; have hK0 : (K_cnt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'; field_simp
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [mul_sub, show (K_cnt : ℝ) * (L' * d) = L' * ((K_cnt : ℝ) * d) by ring, hKd]
    have hrhs_sum : ∑ i ∈ Finset.range K_cnt, L * |((v (t (2 * i + 1)) : J) : ℝ) - ((v (t (2 * i)) : J) : ℝ)| ≤ L / 2 := by
      rw [← Finset.mul_sum]
      have hvar := monotone_variation_sum (K_cnt := K_cnt) (v := fun r : unitInterval => ((v r : J) : ℝ))
        (by rcases hv_mono with hm | ha; exact Or.inl (fun a b h => hm h); exact Or.inr (fun a b h => ha h))
        ht_mono (fun r => (v r).2)
      nlinarith only [hvar, hL_nonneg]
    have hL'_nonneg : 0 ≤ L' := by dsimp [L']; positivity
    have h_half : L' * (r / 2) ≤ L' * r := by nlinarith only [hL'_nonneg, hr_pos]
    linarith only [hK_ineq, hsum_step, hlhs_sum, hrhs_sum, h_half]

lemma exists_good_phi : ∃ φ : X, (∀ idx : Idx1, φ ∉ M idx) ∧ (∀ idx : Idx2, φ ∉ K idx) := by
  haveI : CompleteSpace X := completeSpace_coe_iff_isComplete.mpr isClosed_X.isComplete
  haveI : Nonempty X := nonempty_X.to_subtype
  let U1 : Idx1 → Set X := fun idx => (M idx)ᶜ
  let U2 : Idx2 → Set X := fun idx => (K idx)ᶜ
  have h1 : Dense (⋂ idx : Idx1, U1 idx) :=
    dense_iInter_of_isOpen (fun idx => (isClosed_M idx).isOpen_compl) dense_compl_M
  have h2 : Dense (⋂ idx : Idx2, U2 idx) :=
    dense_iInter_of_isOpen (fun idx => (isClosed_K idx).isOpen_compl) dense_compl_K
  have h12 : Dense ((⋂ idx : Idx1, U1 idx) ∩ (⋂ idx : Idx2, U2 idx)) := by
    let F : Idx1 ⊕ Idx2 → Set X := Sum.elim U1 U2
    have hF : Dense (⋂ i, F i) := dense_iInter_of_isOpen
      (fun i => match i with | Sum.inl idx => (isClosed_M idx).isOpen_compl | Sum.inr idx => (isClosed_K idx).isOpen_compl)
      (fun i => match i with | Sum.inl idx => dense_compl_M idx | Sum.inr idx => dense_compl_K idx)
    have hEq : (⋂ i, F i) = (⋂ idx : Idx1, U1 idx) ∩ (⋂ idx : Idx2, U2 idx) := by
      ext φ; simp [F, Sum.forall]
    rwa [← hEq]
  obtain ⟨φ, hφ⟩ := h12.nonempty
  simp only [mem_inter_iff, mem_iInter, mem_compl_iff, U1, U2] at hφ
  exact ⟨φ, hφ⟩

lemma unique_reparam (φ : X) (hM : ∀ idx : Idx1, φ ∉ M idx) (hK : ∀ idx : Idx2, φ ∉ K idx) :
    ∀ f g : C(unitInterval, unitInterval),
      Function.Injective f → Function.Injective g →
      (∀ t : unitInterval, curveOf φ.1 φ.2 (f t) = curveOf φ.1 φ.2 (g t)) → f = g := by
  intro f g hf_inj hg_inj h_eq
  by_contra hne
  have hex : ∃ t₀ : unitInterval, f t₀ ≠ g t₀ := by
    by_contra h
    push_neg at h
    exact hne (ContinuousMap.ext h)
  obtain ⟨t₀, ht₀⟩ := hex
  let gap : ℝ := |(f t₀ : ℝ) - (g t₀ : ℝ)| / 3
  have hgap_pos : 0 < gap := div_pos (abs_pos.mpr (sub_ne_zero.mpr (fun h => ht₀ (Subtype.ext h)))) (by norm_num)
  obtain ⟨δf, hδf_pos, hδf⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := t₀)) gap hgap_pos
  obtain ⟨δg, hδg_pos, hδg⟩ := Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := t₀)) gap hgap_pos
  let δ : ℝ := min (min δf δg) 1
  have hδ_pos : 0 < δ := lt_min (lt_min hδf_pos hδg_pos) (by norm_num)
  let a₀ : ℝ := max 0 ((t₀ : ℝ) - δ / 2)
  let b₀ : ℝ := min 1 ((t₀ : ℝ) + δ / 2)
  have ha₀_lt_b₀ : a₀ < b₀ := by
    have ht0 := t₀.2
    dsimp [a₀, b₀]
    rcases le_or_gt ((t₀ : ℝ) - δ / 2) 0 with h1 | h1 <;> rcases le_or_gt 1 ((t₀ : ℝ) + δ / 2) with h2 | h2
    · rw [max_eq_left h1, min_eq_left h2]; norm_num
    · rw [max_eq_left h1, min_eq_right h2.le]; linarith [ht0.1]
    · rw [max_eq_right h1.le, min_eq_left h2]; linarith [ht0.2]
    · rw [max_eq_right h1.le, min_eq_right h2.le]; linarith
  have hsub_disj : ∀ s t : unitInterval, (s : ℝ) ∈ Icc a₀ b₀ → (t : ℝ) ∈ Icc a₀ b₀ → f s ≠ g t := by
    intro s t hs ht hfst
    have hs_dist : dist s t₀ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have h1 : a₀ ≤ s := hs.1
      have h2 : (s : ℝ) ≤ b₀ := hs.2
      dsimp [a₀, b₀] at h1 h2
      rw [abs_lt]
      constructor <;> linarith [le_max_right (0 : ℝ) ((t₀ : ℝ) - δ / 2), min_le_right (1 : ℝ) ((t₀ : ℝ) + δ / 2)]
    have ht_dist : dist t t₀ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have h1 : a₀ ≤ t := ht.1
      have h2 : (t : ℝ) ≤ b₀ := ht.2
      dsimp [a₀, b₀] at h1 h2
      rw [abs_lt]
      constructor <;> linarith [le_max_right (0 : ℝ) ((t₀ : ℝ) - δ / 2), min_le_right (1 : ℝ) ((t₀ : ℝ) + δ / 2)]
    have hf_s : |(f s : ℝ) - (f t₀ : ℝ)| < gap := by
      have := hδf (lt_of_lt_of_le hs_dist (le_trans (min_le_left _ _) (min_le_left _ _)))
      simpa [Subtype.dist_eq, Real.dist_eq] using this
    have hg_t : |(g t : ℝ) - (g t₀ : ℝ)| < gap := by
      have := hδg (lt_of_lt_of_le ht_dist (le_trans (min_le_left _ _) (min_le_right _ _)))
      simpa [Subtype.dist_eq, Real.dist_eq] using this
    have hval : (f s : ℝ) = (g t : ℝ) := congr_arg Subtype.val hfst
    have htri : |(f t₀ : ℝ) - (g t₀ : ℝ)| ≤ |(f s : ℝ) - (f t₀ : ℝ)| + |(g t : ℝ) - (g t₀ : ℝ)| := by
      calc |(f t₀ : ℝ) - (g t₀ : ℝ)| = |((f t₀ : ℝ) - (f s : ℝ)) + ((g t : ℝ) - (g t₀ : ℝ))| := by
            rw [hval]; ring_nf
        _ ≤ |(f t₀ : ℝ) - (f s : ℝ)| + |(g t : ℝ) - (g t₀ : ℝ)| := abs_add_le _ _
        _ = |(f s : ℝ) - (f t₀ : ℝ)| + |(g t : ℝ) - (g t₀ : ℝ)| := by rw [abs_sub_comm (f t₀ : ℝ)]
    dsimp [gap] at hgap_pos hf_s hg_t
    linarith
  have hpick_ivl : ∃ u₁ v₁ : unitInterval, u₁ < v₁ ∧ (u₁ : ℝ) ∈ Icc a₀ b₀ ∧ (v₁ : ℝ) ∈ Icc a₀ b₀ ∧
      (∀ t : unitInterval, u₁ ≤ t → t ≤ v₁ → (f t : ℝ) ≠ 1 / 2 ∧ (g t : ℝ) ≠ 1 / 2) := by
    let len : ℝ := b₀ - a₀
    have ha₀_nn : 0 ≤ a₀ := le_max_left _ _
    have hb₀_le1 : b₀ ≤ 1 := min_le_left _ _
    have hlen_pos : 0 < len := sub_pos.mpr ha₀_lt_b₀
    let I1_l : unitInterval := ⟨a₀ + len / 8, by linarith, by linarith⟩
    let I1_r : unitInterval := ⟨a₀ + 2 * len / 8, by linarith, by linarith⟩
    let I2_l : unitInterval := ⟨a₀ + 3 * len / 8, by linarith, by linarith⟩
    let I2_r : unitInterval := ⟨a₀ + 4 * len / 8, by linarith, by linarith⟩
    let I3_l : unitInterval := ⟨a₀ + 5 * len / 8, by linarith, by linarith⟩
    let I3_r : unitInterval := ⟨a₀ + 6 * len / 8, by linarith, by linarith⟩
    have hbad12 : ¬ ((∃ t ∈ Icc I1_l I1_r, (f t : ℝ) = 1 / 2) ∧ (∃ t ∈ Icc I2_l I2_r, (f t : ℝ) = 1 / 2)) := by
      rintro ⟨⟨t1, ht1, hf1⟩, ⟨t2, ht2, hf2⟩⟩
      have heq : f t1 = f t2 := Subtype.ext (hf1.trans hf2.symm)
      have ht_eq := hf_inj heq
      have hle1 : (t1 : ℝ) ≤ a₀ + 2 * len / 8 := ht1.2
      have hge2 : a₀ + 3 * len / 8 ≤ (t2 : ℝ) := ht2.1
      rw [ht_eq] at hle1
      linarith
    by_cases h1f : ∃ t ∈ Icc I1_l I1_r, (f t : ℝ) = 1 / 2
    · by_cases h2g : ∃ t ∈ Icc I2_l I2_r, (g t : ℝ) = 1 / 2
      · refine ⟨I3_l, I3_r, by change a₀ + 5 * len / 8 < a₀ + 6 * len / 8; linarith,
          ⟨by change a₀ ≤ a₀ + 5 * len / 8; linarith, by change a₀ + 5 * len / 8 ≤ b₀; linarith⟩,
          ⟨by change a₀ ≤ a₀ + 6 * len / 8; linarith, by change a₀ + 6 * len / 8 ≤ b₀; linarith⟩, fun t ht_l ht_r => ⟨?_, ?_⟩⟩
        · intro hft
          obtain ⟨t1, ht1, hf1⟩ := h1f
          have ht_eq := congr_arg Subtype.val (hf_inj (Subtype.ext (hf1.trans hft.symm)))
          have h1 : (t1 : ℝ) ≤ a₀ + 2 * len / 8 := ht1.2
          have h2 : a₀ + 5 * len / 8 ≤ (t : ℝ) := ht_l
          linarith
        · intro hgt
          obtain ⟨t2, ht2, hg2⟩ := h2g
          have ht_eq := congr_arg Subtype.val (hg_inj (Subtype.ext (hg2.trans hgt.symm)))
          have h1 : (t2 : ℝ) ≤ a₀ + 4 * len / 8 := ht2.2
          have h2 : a₀ + 5 * len / 8 ≤ (t : ℝ) := ht_l
          linarith
      · refine ⟨I2_l, I2_r, by change a₀ + 3 * len / 8 < a₀ + 4 * len / 8; linarith,
          ⟨by change a₀ ≤ a₀ + 3 * len / 8; linarith, by change a₀ + 3 * len / 8 ≤ b₀; linarith⟩,
          ⟨by change a₀ ≤ a₀ + 4 * len / 8; linarith, by change a₀ + 4 * len / 8 ≤ b₀; linarith⟩, fun t ht_l ht_r => ⟨?_, ?_⟩⟩
        · intro hft
          exact hbad12 ⟨h1f, ⟨t, ⟨ht_l, ht_r⟩, hft⟩⟩
        · intro hgt; exact h2g ⟨t, ⟨ht_l, ht_r⟩, hgt⟩
    · by_cases h1g : ∃ t ∈ Icc I1_l I1_r, (g t : ℝ) = 1 / 2
      · by_cases h2f : ∃ t ∈ Icc I2_l I2_r, (f t : ℝ) = 1 / 2
        · refine ⟨I3_l, I3_r, by change a₀ + 5 * len / 8 < a₀ + 6 * len / 8; linarith,
            ⟨by change a₀ ≤ a₀ + 5 * len / 8; linarith, by change a₀ + 5 * len / 8 ≤ b₀; linarith⟩,
            ⟨by change a₀ ≤ a₀ + 6 * len / 8; linarith, by change a₀ + 6 * len / 8 ≤ b₀; linarith⟩, fun t ht_l ht_r => ⟨?_, ?_⟩⟩
          · intro hft
            obtain ⟨t2, ht2, hf2⟩ := h2f
            have ht_eq := congr_arg Subtype.val (hf_inj (Subtype.ext (hf2.trans hft.symm)))
            have h1 : (t2 : ℝ) ≤ a₀ + 4 * len / 8 := ht2.2
            have h2 : a₀ + 5 * len / 8 ≤ (t : ℝ) := ht_l
            linarith
          · intro hgt
            obtain ⟨t1, ht1, hg1⟩ := h1g
            have ht_eq := congr_arg Subtype.val (hg_inj (Subtype.ext (hg1.trans hgt.symm)))
            have h1 : (t1 : ℝ) ≤ a₀ + 2 * len / 8 := ht1.2
            have h2 : a₀ + 5 * len / 8 ≤ (t : ℝ) := ht_l
            linarith
        · refine ⟨I2_l, I2_r, by change a₀ + 3 * len / 8 < a₀ + 4 * len / 8; linarith,
            ⟨by change a₀ ≤ a₀ + 3 * len / 8; linarith, by change a₀ + 3 * len / 8 ≤ b₀; linarith⟩,
            ⟨by change a₀ ≤ a₀ + 4 * len / 8; linarith, by change a₀ + 4 * len / 8 ≤ b₀; linarith⟩, fun t ht_l ht_r => ⟨?_, ?_⟩⟩
          · intro hft; exact h2f ⟨t, ⟨ht_l, ht_r⟩, hft⟩
          · intro hgt
            obtain ⟨t1, ht1, hg1⟩ := h1g
            have ht_eq := congr_arg Subtype.val (hg_inj (Subtype.ext (hg1.trans hgt.symm)))
            have h1 : (t1 : ℝ) ≤ a₀ + 2 * len / 8 := ht1.2
            have h2 : a₀ + 3 * len / 8 ≤ (t : ℝ) := ht_l
            linarith
      · refine ⟨I1_l, I1_r, by change a₀ + len / 8 < a₀ + 2 * len / 8; linarith,
          ⟨by change a₀ ≤ a₀ + len / 8; linarith, by change a₀ + len / 8 ≤ b₀; linarith⟩,
          ⟨by change a₀ ≤ a₀ + 2 * len / 8; linarith, by change a₀ + 2 * len / 8 ≤ b₀; linarith⟩, fun t ht_l ht_r => ⟨?_, ?_⟩⟩
        · intro hft; exact h1f ⟨t, ⟨ht_l, ht_r⟩, hft⟩
        · intro hgt; exact h1g ⟨t, ⟨ht_l, ht_r⟩, hgt⟩
  obtain ⟨u₁, v₁, huv₁, hu₁_mem, hv₁_mem, h_no_half⟩ := hpick_ivl
  have hf_side : (∀ t ∈ Icc u₁ v₁, (f t : ℝ) < 1 / 2) ∨ (∀ t ∈ Icc u₁ v₁, 1 / 2 < (f t : ℝ)) := by
    have hcont : ContinuousOn (fun t : unitInterval => (f t : ℝ)) (Icc u₁ v₁) :=
      (continuous_subtype_val.comp f.continuous).continuousOn
    rcases lt_or_gt_of_ne (h_no_half u₁ le_rfl huv₁.le).1 with hlt | hgt
    · left
      intro t ht
      by_contra hge
      have h12 : (1 / 2 : ℝ) ∈ Icc (f u₁ : ℝ) (f t : ℝ) := ⟨hlt.le, not_lt.mp hge⟩
      obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc ht.1 (hcont.mono (Icc_subset_Icc_right ht.2)) h12
      exact (h_no_half s hs_mem.1 (hs_mem.2.trans ht.2)).1 hs_eq
    · right
      intro t ht
      by_contra hle
      have h12 : (1 / 2 : ℝ) ∈ Icc (f t : ℝ) (f u₁ : ℝ) := ⟨not_lt.mp hle, hgt.le⟩
      obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' ht.1 (hcont.mono (Icc_subset_Icc_right ht.2)) h12
      exact (h_no_half s hs_mem.1 (hs_mem.2.trans ht.2)).1 hs_eq
  have hg_side : (∀ t ∈ Icc u₁ v₁, (g t : ℝ) < 1 / 2) ∨ (∀ t ∈ Icc u₁ v₁, 1 / 2 < (g t : ℝ)) := by
    have hcont : ContinuousOn (fun t : unitInterval => (g t : ℝ)) (Icc u₁ v₁) :=
      (continuous_subtype_val.comp g.continuous).continuousOn
    rcases lt_or_gt_of_ne (h_no_half u₁ le_rfl huv₁.le).2 with hlt | hgt
    · left
      intro t ht
      by_contra hge
      have h12 : (1 / 2 : ℝ) ∈ Icc (g u₁ : ℝ) (g t : ℝ) := ⟨hlt.le, not_lt.mp hge⟩
      obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc ht.1 (hcont.mono (Icc_subset_Icc_right ht.2)) h12
      exact (h_no_half s hs_mem.1 (hs_mem.2.trans ht.2)).2 hs_eq
    · right
      intro t ht
      by_contra hle
      have h12 : (1 / 2 : ℝ) ∈ Icc (g t : ℝ) (g u₁ : ℝ) := ⟨not_lt.mp hle, hgt.le⟩
      obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' ht.1 (hcont.mono (Icc_subset_Icc_right ht.2)) h12
      exact (h_no_half s hs_mem.1 (hs_mem.2.trans ht.2)).2 hs_eq
  have h_case_mixed : ∀ (fn1 fn2 : C(unitInterval, unitInterval)),
      Function.Injective fn1 → Function.Injective fn2 →
      (∀ t ∈ Icc u₁ v₁, (fn1 t : ℝ) < 1 / 2) → (∀ t ∈ Icc u₁ v₁, 1 / 2 < (fn2 t : ℝ)) →
      (∀ t : unitInterval, curveOf φ.1 φ.2 (fn1 t) = curveOf φ.1 φ.2 (fn2 t)) → False := by
    intro fn1 fn2 h1_inj h2_inj h1_lt h2_gt heq12
    have h1_mono : StrictMonoOn (fun t : unitInterval => (fn1 t : ℝ)) (Icc u₁ v₁) ∨
        StrictAntiOn (fun t : unitInterval => (fn1 t : ℝ)) (Icc u₁ v₁) :=
      ContinuousOn.strictMonoOn_of_injOn_Icc' huv₁.le
        (continuous_subtype_val.comp fn1.continuous).continuousOn
        (fun x _ y _ h => h1_inj (Subtype.ext h))
    have h2_mono : StrictMonoOn (fun t : unitInterval => (fn2 t : ℝ)) (Icc u₁ v₁) ∨
        StrictAntiOn (fun t : unitInterval => (fn2 t : ℝ)) (Icc u₁ v₁) :=
      ContinuousOn.strictMonoOn_of_injOn_Icc' huv₁.le
        (continuous_subtype_val.comp fn2.continuous).continuousOn
        (fun x _ y _ h => h2_inj (Subtype.ext h))
    let a : ℝ := min (fn1 u₁ : ℝ) (fn1 v₁ : ℝ)
    let b : ℝ := max (fn1 u₁ : ℝ) (fn1 v₁ : ℝ)
    have hab : a < b := by
      have hne1 : (fn1 u₁ : ℝ) ≠ (fn1 v₁ : ℝ) := fun h => huv₁.ne (h1_inj (Subtype.ext h))
      rcases lt_or_gt_of_ne hne1 with h | h
      · dsimp [a, b]; rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · dsimp [a, b]; rw [min_eq_right h.le, max_eq_left h.le]; exact h
    obtain ⟨p, hpa, hpb⟩ := exists_rat_btwn hab
    obtain ⟨q, hqp, hqb⟩ := exists_rat_btwn hpb
    have hp0 : (0 : ℝ) ≤ p := le_trans (le_min (fn1 u₁).2.1 (fn1 v₁).2.1) hpa.le
    have hqhalf : (q : ℝ) ≤ 1 / 2 := by
      have hb_lt : b < 1 / 2 := max_lt (h1_lt u₁ (left_mem_Icc.mpr huv₁.le)) (h1_lt v₁ (right_mem_Icc.mpr huv₁.le))
      linarith
    let idx : Idx1 := ⟨(p, q), hp0, by exact_mod_cast hqp, hqhalf⟩
    apply hM idx
    have h_surj : ∀ x : J, (p : ℝ) ≤ x → (x : ℝ) ≤ q → ∃ t ∈ Icc u₁ v₁, (fn1 t : ℝ) = x := by
      intro x hpx hxq
      have hxab : (x : ℝ) ∈ Icc a b := ⟨hpa.le.trans hpx, hxq.trans hqb.le⟩
      rcases h1_mono with hm | ha
      · have hau : a = fn1 u₁ := min_eq_left (hm (left_mem_Icc.mpr huv₁.le) (right_mem_Icc.mpr huv₁.le) huv₁).le
        have hbv : b = fn1 v₁ := max_eq_right (hm (left_mem_Icc.mpr huv₁.le) (right_mem_Icc.mpr huv₁.le) huv₁).le
        rw [hau, hbv] at hxab
        exact intermediate_value_Icc huv₁.le (continuous_subtype_val.comp fn1.continuous).continuousOn hxab
      · have hav : a = fn1 v₁ := min_eq_right (ha (left_mem_Icc.mpr huv₁.le) (right_mem_Icc.mpr huv₁.le) huv₁).le
        have hbu : b = fn1 u₁ := max_eq_left (ha (left_mem_Icc.mpr huv₁.le) (right_mem_Icc.mpr huv₁.le) huv₁).le
        rw [hav, hbu] at hxab
        exact intermediate_value_Icc' huv₁.le (continuous_subtype_val.comp fn1.continuous).continuousOn hxab
    have hval_eq : ∀ t ∈ Icc u₁ v₁, ∀ ht_lt : (fn1 t : ℝ) ≤ 1 / 2,
        φ.1 ⟨(fn1 t : ℝ), (fn1 t).2.1, ht_lt⟩ = 2 * (fn2 t : ℝ) - 1 := fun t ht ht_lt => by
      have hc := (curveOf_eq_iff φ.1 φ.2 (fn1 t) (fn2 t)).mp (heq12 t)
      rw [coord_le_half φ.1 ht_lt, coord_gt_half φ.1 (h2_gt t ht)] at hc
      exact hc
    rcases h1_mono with hm1 | ha1 <;> rcases h2_mono with hm2 | ha2
    · left
      intro x y hpx hxy hyq
      obtain ⟨tx, htx, htx_eq⟩ := h_surj x hpx (hxy.trans hyq)
      obtain ⟨ty, hty, hty_eq⟩ := h_surj y (hpx.trans hxy) hyq
      have htx_le_ty : tx ≤ ty := by
        by_contra hlt
        have := hm1 hty htx (not_le.mp hlt)
        linarith
      have h2_le := hm2.monotoneOn htx hty htx_le_ty
      have hx_le := (h1_lt tx htx).le
      have hy_le := (h1_lt ty hty).le
      have hxJ : x = ⟨(fn1 tx : ℝ), (fn1 tx).2.1, hx_le⟩ := Subtype.ext htx_eq.symm
      have hyJ : y = ⟨(fn1 ty : ℝ), (fn1 ty).2.1, hy_le⟩ := Subtype.ext hty_eq.symm
      rw [hxJ, hyJ, hval_eq tx htx hx_le, hval_eq ty hty hy_le]
      linarith
    · right
      intro x y hpx hxy hyq
      obtain ⟨tx, htx, htx_eq⟩ := h_surj x hpx (hxy.trans hyq)
      obtain ⟨ty, hty, hty_eq⟩ := h_surj y (hpx.trans hxy) hyq
      have htx_le_ty : tx ≤ ty := by
        by_contra hlt
        have := hm1 hty htx (not_le.mp hlt)
        linarith
      have h2_ge := ha2.antitoneOn htx hty htx_le_ty
      have hx_le := (h1_lt tx htx).le
      have hy_le := (h1_lt ty hty).le
      have hxJ : x = ⟨(fn1 tx : ℝ), (fn1 tx).2.1, hx_le⟩ := Subtype.ext htx_eq.symm
      have hyJ : y = ⟨(fn1 ty : ℝ), (fn1 ty).2.1, hy_le⟩ := Subtype.ext hty_eq.symm
      rw [hxJ, hyJ, hval_eq tx htx hx_le, hval_eq ty hty hy_le]
      linarith
    · right
      intro x y hpx hxy hyq
      obtain ⟨tx, htx, htx_eq⟩ := h_surj x hpx (hxy.trans hyq)
      obtain ⟨ty, hty, hty_eq⟩ := h_surj y (hpx.trans hxy) hyq
      have hty_le_tx : ty ≤ tx := by
        by_contra hlt
        have := ha1 htx hty (not_le.mp hlt)
        linarith
      have h2_le := hm2.monotoneOn hty htx hty_le_tx
      have hx_le := (h1_lt tx htx).le
      have hy_le := (h1_lt ty hty).le
      have hxJ : x = ⟨(fn1 tx : ℝ), (fn1 tx).2.1, hx_le⟩ := Subtype.ext htx_eq.symm
      have hyJ : y = ⟨(fn1 ty : ℝ), (fn1 ty).2.1, hy_le⟩ := Subtype.ext hty_eq.symm
      rw [hxJ, hyJ, hval_eq tx htx hx_le, hval_eq ty hty hy_le]
      linarith
    · left
      intro x y hpx hxy hyq
      obtain ⟨tx, htx, htx_eq⟩ := h_surj x hpx (hxy.trans hyq)
      obtain ⟨ty, hty, hty_eq⟩ := h_surj y (hpx.trans hxy) hyq
      have hty_le_tx : ty ≤ tx := by
        by_contra hlt
        have := ha1 htx hty (not_le.mp hlt)
        linarith
      have h2_ge := ha2.antitoneOn hty htx hty_le_tx
      have hx_le := (h1_lt tx htx).le
      have hy_le := (h1_lt ty hty).le
      have hxJ : x = ⟨(fn1 tx : ℝ), (fn1 tx).2.1, hx_le⟩ := Subtype.ext htx_eq.symm
      have hyJ : y = ⟨(fn1 ty : ℝ), (fn1 ty).2.1, hy_le⟩ := Subtype.ext hty_eq.symm
      rw [hxJ, hyJ, hval_eq tx htx hx_le, hval_eq ty hty hy_le]
      linarith
  rcases hf_side with hf_lt | hf_gt <;> rcases hg_side with hg_lt | hg_gt
  · -- Case 4: both f and g map [u₁, v₁] into [0, 1/2)
    have hf_mono : StrictMonoOn (fun t : unitInterval => (f t : ℝ)) (Icc u₁ v₁) ∨
        StrictAntiOn (fun t : unitInterval => (f t : ℝ)) (Icc u₁ v₁) :=
      ContinuousOn.strictMonoOn_of_injOn_Icc' huv₁.le
        (continuous_subtype_val.comp f.continuous).continuousOn
        (fun x _ y _ h => hf_inj (Subtype.ext h))
    have hg_mono : StrictMonoOn (fun t : unitInterval => (g t : ℝ)) (Icc u₁ v₁) ∨
        StrictAntiOn (fun t : unitInterval => (g t : ℝ)) (Icc u₁ v₁) :=
      ContinuousOn.strictMonoOn_of_injOn_Icc' huv₁.le
        (continuous_subtype_val.comp g.continuous).continuousOn
        (fun x _ y _ h => hg_inj (Subtype.ext h))
    let a : ℝ := min (f u₁ : ℝ) (f v₁ : ℝ)
    let b : ℝ := max (f u₁ : ℝ) (f v₁ : ℝ)
    have hab : a < b := by
      have hne1 : (f u₁ : ℝ) ≠ (f v₁ : ℝ) := fun h => huv₁.ne (hf_inj (Subtype.ext h))
      rcases lt_or_gt_of_ne hne1 with h | h
      · dsimp [a, b]; rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · dsimp [a, b]; rw [min_eq_right h.le, max_eq_left h.le]; exact h
    obtain ⟨p, hpa, hpb⟩ := exists_rat_btwn hab
    obtain ⟨q, hqp, hqb⟩ := exists_rat_btwn hpb
    have hp0 : (0 : ℝ) ≤ p := le_trans (le_min (f u₁).2.1 (f v₁).2.1) hpa.le
    have hqhalf : (q : ℝ) ≤ 1 / 2 := by
      have hb_lt : b < 1 / 2 := max_lt (hf_lt u₁ (left_mem_Icc.mpr huv₁.le)) (hf_lt v₁ (right_mem_Icc.mpr huv₁.le))
      linarith
    have hf_surj : ∀ r_val ∈ Icc a b, ∃ t ∈ Icc u₁ v₁, (f t : ℝ) = r_val := fun r_val hr => by
      rcases hf_mono with hm | ha
      · have hau : a = f u₁ := min_eq_left (hm (left_mem_Icc.mpr huv₁.le) (right_mem_Icc.mpr huv₁.le) huv₁).le
        have hbv : b = f v₁ := max_eq_right (hm (left_mem_Icc.mpr huv₁.le) (right_mem_Icc.mpr huv₁.le) huv₁).le
        rw [hau, hbv] at hr
        exact intermediate_value_Icc huv₁.le (continuous_subtype_val.comp f.continuous).continuousOn hr
      · have hav : a = f v₁ := min_eq_right (ha (left_mem_Icc.mpr huv₁.le) (right_mem_Icc.mpr huv₁.le) huv₁).le
        have hbu : b = f u₁ := max_eq_left (ha (left_mem_Icc.mpr huv₁.le) (right_mem_Icc.mpr huv₁.le) huv₁).le
        rw [hav, hbu] at hr
        exact intermediate_value_Icc' huv₁.le (continuous_subtype_val.comp f.continuous).continuousOn hr
    obtain ⟨tp, htp_mem, htp_eq⟩ := hf_surj p ⟨hpa.le, (hqp.trans hqb).le⟩
    obtain ⟨tq, htq_mem, htq_eq⟩ := hf_surj q ⟨(hpa.trans hqp).le, hqb.le⟩
    let u₃ : unitInterval := min tp tq
    let v₃ : unitInterval := max tp tq
    have huv₃ : u₃ < v₃ := by
      have hne_pq : tp ≠ tq := fun h => by subst h; linarith
      exact min_lt_max.mpr hne_pq
    have hsub₃ : Icc u₃ v₃ ⊆ Icc u₁ v₁ := Icc_subset_Icc (le_min htp_mem.1 htq_mem.1) (max_le htp_mem.2 htq_mem.2)
    have hf_ends : (f u₃ : ℝ) = p ∧ (f v₃ : ℝ) = q ∨ (f u₃ : ℝ) = q ∧ (f v₃ : ℝ) = p := by
      dsimp [u₃, v₃]
      rcases le_total tp tq with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]; exact Or.inl ⟨htp_eq, htq_eq⟩
      · rw [min_eq_right hle, max_eq_left hle]; exact Or.inr ⟨htq_eq, htp_eq⟩
    let c : ℝ := min (g u₃ : ℝ) (g v₃ : ℝ)
    let d : ℝ := max (g u₃ : ℝ) (g v₃ : ℝ)
    have hcd : c < d := by
      have hne_g : (g u₃ : ℝ) ≠ (g v₃ : ℝ) := fun h => huv₃.ne (hg_inj (Subtype.ext h))
      rcases lt_or_gt_of_ne hne_g with h | h
      · dsimp [c, d]; rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · dsimp [c, d]; rw [min_eq_right h.le, max_eq_left h.le]; exact h
    have hcd_disj : d < p ∨ (q : ℝ) < c := by
      have h_no_pq : ∀ y ∈ Icc c d, y ∉ Icc (p : ℝ) q := by
        intro y hy hy_pq
        have hg_iv : ∃ t ∈ Icc u₃ v₃, (g t : ℝ) = y := by
          rcases hg_mono with hm | ha
          · have h1 := (hm (hsub₃ (left_mem_Icc.mpr huv₃.le)) (hsub₃ (right_mem_Icc.mpr huv₃.le)) huv₃).le
            have hcu : c = g u₃ := min_eq_left h1
            have hdv : d = g v₃ := max_eq_right h1
            rw [hcu, hdv] at hy
            exact intermediate_value_Icc huv₃.le (continuous_subtype_val.comp g.continuous).continuousOn hy
          · have h1 := (ha (hsub₃ (left_mem_Icc.mpr huv₃.le)) (hsub₃ (right_mem_Icc.mpr huv₃.le)) huv₃).le
            have hcv : c = g v₃ := min_eq_right h1
            have hdu : d = g u₃ := max_eq_left h1
            rw [hcv, hdu] at hy
            exact intermediate_value_Icc' huv₃.le (continuous_subtype_val.comp g.continuous).continuousOn hy
        obtain ⟨tg, htg_mem, htg_eq⟩ := hg_iv
        have hf_iv : ∃ t ∈ Icc u₃ v₃, (f t : ℝ) = y := by
          rcases hf_ends with ⟨hfu, hfv⟩ | ⟨hfu, hfv⟩
          · rw [← hfu, ← hfv] at hy_pq
            exact intermediate_value_Icc huv₃.le (continuous_subtype_val.comp f.continuous).continuousOn hy_pq
          · rw [← hfu, ← hfv] at hy_pq
            exact intermediate_value_Icc' huv₃.le (continuous_subtype_val.comp f.continuous).continuousOn hy_pq
        obtain ⟨tf, htf_mem, htf_eq⟩ := hf_iv
        have htf_mem1 : (tf : ℝ) ∈ Icc a₀ b₀ :=
          ⟨hu₁_mem.1.trans (Subtype.coe_le_coe.mpr (hsub₃ htf_mem).1),
           (Subtype.coe_le_coe.mpr (hsub₃ htf_mem).2).trans hv₁_mem.2⟩
        have htg_mem1 : (tg : ℝ) ∈ Icc a₀ b₀ :=
          ⟨hu₁_mem.1.trans (Subtype.coe_le_coe.mpr (hsub₃ htg_mem).1),
           (Subtype.coe_le_coe.mpr (hsub₃ htg_mem).2).trans hv₁_mem.2⟩
        exact hsub_disj tf tg htf_mem1 htg_mem1 (Subtype.ext (htf_eq.trans htg_eq.symm))
      by_contra hnot
      push_neg at hnot
      have h_mid_mem_cd : max c p ∈ Icc c d := ⟨le_max_left _ _, max_le hcd.le hnot.1⟩
      have h_mid_mem_pq : max c p ∈ Icc (p : ℝ) q := ⟨le_max_right _ _, max_le hnot.2 (by exact_mod_cast hqp.le)⟩
      exact h_no_pq (max c p) h_mid_mem_cd h_mid_mem_pq
    obtain ⟨n0, hn0⟩ := exists_nat_one_div_lt (sub_pos.mpr hcd)
    let gap_cd : ℝ := if d < p then p - d else c - q
    have hgap_cd_pos : 0 < gap_cd := by
      dsimp [gap_cd]
      rcases hcd_disj with h | h
      · rw [if_pos h]; linarith
      · have hnot : ¬ d < p := by linarith
        rw [if_neg hnot]; linarith
    obtain ⟨m0, hm0⟩ := exists_nat_one_div_lt hgap_cd_pos
    let n : ℕ := n0 + 1
    let m : ℕ := m0 + 1
    let idx : Idx2 := ⟨(p, q, n, m), hp0, by exact_mod_cast hqp, hqhalf, Nat.succ_pos n0, Nat.succ_pos m0⟩
    apply hK idx
    have hqp_pos : 0 < (q : ℝ) - p := by exact_mod_cast sub_pos.mpr hqp
    have hdc_pos : 0 < d - c := sub_pos.mpr hcd
    let s_fun : Icc u₃ v₃ → unitInterval := fun t =>
      ⟨(|(f t.1 : ℝ) - (f u₃ : ℝ)| / ((q : ℝ) - p) + |(g t.1 : ℝ) - (g u₃ : ℝ)| / (d - c)) / 2,
        by positivity, by
          have hf_diff : |(f t.1 : ℝ) - (f u₃ : ℝ)| ≤ (q : ℝ) - p := by
            rcases hf_mono with hm | ha
            · have h1 := hm.monotoneOn (hsub₃ (left_mem_Icc.mpr huv₃.le)) (hsub₃ t.2) t.2.1
              have h2 := hm.monotoneOn (hsub₃ t.2) (hsub₃ (right_mem_Icc.mpr huv₃.le)) t.2.2
              have h_le : (f u₃ : ℝ) ≤ f t.1 ∧ (f t.1 : ℝ) ≤ f v₃ := ⟨h1, h2⟩
              rcases hf_ends with ⟨hfu, hfv⟩ | ⟨hfu, hfv⟩
              · rw [abs_of_nonneg (by linarith)]; linarith
              · linarith
            · have h1 := ha.antitoneOn (hsub₃ (left_mem_Icc.mpr huv₃.le)) (hsub₃ t.2) t.2.1
              have h2 := ha.antitoneOn (hsub₃ t.2) (hsub₃ (right_mem_Icc.mpr huv₃.le)) t.2.2
              rcases hf_ends with ⟨hfu, hfv⟩ | ⟨hfu, hfv⟩
              · linarith
              · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          have hg_diff : |(g t.1 : ℝ) - (g u₃ : ℝ)| ≤ d - c := by
            rcases hg_mono with hm | ha
            · have h1 := hm.monotoneOn (hsub₃ (left_mem_Icc.mpr huv₃.le)) (hsub₃ t.2) t.2.1
              have h2 := hm.monotoneOn (hsub₃ t.2) (hsub₃ (right_mem_Icc.mpr huv₃.le)) t.2.2
              have h_cd : c = g u₃ ∧ d = g v₃ := ⟨min_eq_left (h1.trans h2), max_eq_right (h1.trans h2)⟩
              rw [abs_of_nonneg (by linarith)]; linarith
            · have h1 := ha.antitoneOn (hsub₃ (left_mem_Icc.mpr huv₃.le)) (hsub₃ t.2) t.2.1
              have h2 := ha.antitoneOn (hsub₃ t.2) (hsub₃ (right_mem_Icc.mpr huv₃.le)) t.2.2
              have h_cd : c = g v₃ ∧ d = g u₃ := ⟨min_eq_right (h2.trans h1), max_eq_left (h2.trans h1)⟩
              rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          have h1 : |(f t.1 : ℝ) - (f u₃ : ℝ)| / ((q : ℝ) - p) ≤ 1 := (div_le_one hqp_pos).mpr hf_diff
          have h2 : |(g t.1 : ℝ) - (g u₃ : ℝ)| / (d - c) ≤ 1 := (div_le_one hdc_pos).mpr hg_diff
          linarith⟩
    have hs_cont : Continuous s_fun := by
      refine Continuous.subtype_mk ?_ _
      refine (((continuous_abs.comp ((continuous_subtype_val.comp (f.continuous.comp continuous_subtype_val)).sub continuous_const)).div_const _).add
        ((continuous_abs.comp ((continuous_subtype_val.comp (g.continuous.comp continuous_subtype_val)).sub continuous_const)).div_const _)).div_const 2
    have hs_smono : StrictMono s_fun := by
      intro t1 t2 hlt
      change (s_fun t1 : ℝ) < (s_fun t2 : ℝ)
      dsimp [s_fun]
      have hf_inc : |(f t1.1 : ℝ) - (f u₃ : ℝ)| < |(f t2.1 : ℝ) - (f u₃ : ℝ)| := by
        rcases hf_mono with hm | ha
        · have h01 : (f u₃ : ℝ) ≤ f t1.1 := hm.monotoneOn (hsub₃ (left_mem_Icc.mpr huv₃.le)) (hsub₃ t1.2) t1.2.1
          have h12 : (f t1.1 : ℝ) < f t2.1 := hm (hsub₃ t1.2) (hsub₃ t2.2) hlt
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · have h01 : (f t1.1 : ℝ) ≤ f u₃ := ha.antitoneOn (hsub₃ (left_mem_Icc.mpr huv₃.le)) (hsub₃ t1.2) t1.2.1
          have h12 : (f t2.1 : ℝ) < f t1.1 := ha (hsub₃ t1.2) (hsub₃ t2.2) hlt
          rw [abs_sub_comm (f t1.1 : ℝ), abs_of_nonneg (by linarith),
            abs_sub_comm (f t2.1 : ℝ), abs_of_nonneg (by linarith)]
          linarith
      have hg_inc : |(g t1.1 : ℝ) - (g u₃ : ℝ)| < |(g t2.1 : ℝ) - (g u₃ : ℝ)| := by
        rcases hg_mono with hm | ha
        · have h01 : (g u₃ : ℝ) ≤ g t1.1 := hm.monotoneOn (hsub₃ (left_mem_Icc.mpr huv₃.le)) (hsub₃ t1.2) t1.2.1
          have h12 : (g t1.1 : ℝ) < g t2.1 := hm (hsub₃ t1.2) (hsub₃ t2.2) hlt
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · have h01 : (g t1.1 : ℝ) ≤ g u₃ := ha.antitoneOn (hsub₃ (left_mem_Icc.mpr huv₃.le)) (hsub₃ t1.2) t1.2.1
          have h12 : (g t2.1 : ℝ) < g t1.1 := ha (hsub₃ t1.2) (hsub₃ t2.2) hlt
          rw [abs_sub_comm (g t1.1 : ℝ), abs_of_nonneg (by linarith),
            abs_sub_comm (g t2.1 : ℝ), abs_of_nonneg (by linarith)]
          linarith
      have h1 := div_lt_div_of_pos_right hf_inc hqp_pos
      have h2 := div_lt_div_of_pos_right hg_inc hdc_pos
      linarith
    have hs_0 : s_fun ⟨u₃, left_mem_Icc.mpr huv₃.le⟩ = 0 := by
      ext; simp [s_fun]
    have hs_1 : s_fun ⟨v₃, right_mem_Icc.mpr huv₃.le⟩ = 1 := by
      ext
      change (|(f v₃ : ℝ) - (f u₃ : ℝ)| / ((q : ℝ) - p) + |(g v₃ : ℝ) - (g u₃ : ℝ)| / (d - c)) / 2 = 1
      have hf_full : |(f v₃ : ℝ) - (f u₃ : ℝ)| = (q : ℝ) - p := by
        rcases hf_ends with ⟨hfu, hfv⟩ | ⟨hfu, hfv⟩
        · rw [hfu, hfv, abs_of_pos hqp_pos]
        · rw [hfu, hfv, abs_sub_comm, abs_of_pos hqp_pos]
      have hg_full : |(g v₃ : ℝ) - (g u₃ : ℝ)| = d - c := by
        rcases le_total (g u₃ : ℝ) (g v₃ : ℝ) with h | h
        · have hcu : c = g u₃ := min_eq_left h
          have hdv : d = g v₃ := max_eq_right h
          rw [← hcu, ← hdv, abs_of_pos hdc_pos]
        · have hcv : c = g v₃ := min_eq_right h
          have hdu : d = g u₃ := max_eq_left h
          rw [← hcv, ← hdu, abs_sub_comm, abs_of_pos hdc_pos]
      rw [hf_full, hg_full, div_self hqp_pos.ne', div_self hdc_pos.ne']
      norm_num
    have hs_surj : Function.Surjective s_fun := by
      intro r
      let lift_r : ℝ → Icc u₃ v₃ := fun x =>
        ⟨⟨max (u₃ : ℝ) (min x (v₃ : ℝ)),
          u₃.2.1.trans (le_max_left _ _),
          (max_le (show (u₃ : ℝ) ≤ v₃ from huv₃.le) (min_le_right x (v₃ : ℝ))).trans v₃.2.2⟩,
          le_max_left (u₃ : ℝ) _, max_le (show (u₃ : ℝ) ≤ v₃ from huv₃.le) (min_le_right x (v₃ : ℝ))⟩
      have h_lift_cont : Continuous lift_r :=
        Continuous.subtype_mk (Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _) _
      have hcont_r : ContinuousOn (fun x : ℝ => (s_fun (lift_r x) : ℝ)) (Icc (u₃ : ℝ) (v₃ : ℝ)) :=
        (continuous_subtype_val.comp (hs_cont.comp h_lift_cont)).continuousOn
      have hl_u : lift_r (u₃ : ℝ) = ⟨u₃, left_mem_Icc.mpr huv₃.le⟩ := by
        ext; change max (u₃ : ℝ) (min (u₃ : ℝ) (v₃ : ℝ)) = u₃
        rw [min_eq_left (show (u₃ : ℝ) ≤ v₃ from huv₃.le), max_self]
      have hl_v : lift_r (v₃ : ℝ) = ⟨v₃, right_mem_Icc.mpr huv₃.le⟩ := by
        ext; change max (u₃ : ℝ) (min (v₃ : ℝ) (v₃ : ℝ)) = v₃
        rw [min_self, max_eq_right (show (u₃ : ℝ) ≤ v₃ from huv₃.le)]
      have hr_mem : (r : ℝ) ∈ Icc (s_fun (lift_r (u₃ : ℝ)) : ℝ) (s_fun (lift_r (v₃ : ℝ)) : ℝ) := by
        rw [hl_u, hl_v, hs_0, hs_1]
        exact r.2
      obtain ⟨x, _, hx_eq⟩ := intermediate_value_Icc (show (u₃ : ℝ) ≤ v₃ from huv₃.le) hcont_r hr_mem
      exact ⟨lift_r x, Subtype.ext hx_eq⟩
    haveI : CompactSpace (Icc u₃ v₃) := isCompact_iff_compactSpace.mp isClosed_Icc.isCompact
    let s_homeo : Icc u₃ v₃ ≃ₜ unitInterval :=
      hs_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective s_fun ⟨hs_smono.injective, hs_surj⟩)
    let inv_symm : C(unitInterval, Icc u₃ v₃) := ⟨s_homeo.symm, s_homeo.symm.continuous⟩
    let rev_I : C(unitInterval, unitInterval) :=
      ⟨fun r => ⟨1 - (r : ℝ), by linarith [r.2.2], by linarith [r.2.1]⟩,
        Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _⟩
    let τ : C(unitInterval, Icc u₃ v₃) :=
      if (f u₃ : ℝ) = p then inv_symm else inv_symm.comp rev_I
    have hτ_01 : (τ 0 = ⟨u₃, left_mem_Icc.mpr huv₃.le⟩ ∧ τ 1 = ⟨v₃, right_mem_Icc.mpr huv₃.le⟩) ∨
        (τ 0 = ⟨v₃, right_mem_Icc.mpr huv₃.le⟩ ∧ τ 1 = ⟨u₃, left_mem_Icc.mpr huv₃.le⟩) := by
      dsimp [τ]
      split_ifs
      · left
        have h0 : s_homeo.symm 0 = ⟨u₃, left_mem_Icc.mpr huv₃.le⟩ :=
          s_homeo.injective ((s_homeo.apply_symm_apply 0).trans hs_0.symm)
        have h1 : s_homeo.symm 1 = ⟨v₃, right_mem_Icc.mpr huv₃.le⟩ :=
          s_homeo.injective ((s_homeo.apply_symm_apply 1).trans hs_1.symm)
        exact ⟨h0, h1⟩
      · right
        have hr0 : rev_I 0 = 1 := by ext; simp [rev_I]
        have hr1 : rev_I 1 = 0 := by ext; simp [rev_I]
        have h0 : s_homeo.symm 0 = ⟨u₃, left_mem_Icc.mpr huv₃.le⟩ :=
          s_homeo.injective ((s_homeo.apply_symm_apply 0).trans hs_0.symm)
        have h1 : s_homeo.symm 1 = ⟨v₃, right_mem_Icc.mpr huv₃.le⟩ :=
          s_homeo.injective ((s_homeo.apply_symm_apply 1).trans hs_1.symm)
        change s_homeo.symm (rev_I 0) = _ ∧ s_homeo.symm (rev_I 1) = _
        rw [hr0, hr1]
        exact ⟨h1, h0⟩
    have hτ_mono : Monotone τ ∨ Antitone τ := by
      have h_symm_mono : Monotone (s_homeo.symm : unitInterval → Icc u₃ v₃) := by
        intro a b hab
        by_contra hlt
        have hgt : s_homeo.symm b < s_homeo.symm a := not_le.mp hlt
        have hs_lt : s_fun (s_homeo.symm b) < s_fun (s_homeo.symm a) := hs_smono hgt
        have ha : s_fun (s_homeo.symm a) = a := s_homeo.apply_symm_apply a
        have hb : s_fun (s_homeo.symm b) = b := s_homeo.apply_symm_apply b
        rw [ha, hb] at hs_lt
        exact not_lt_of_ge hab hs_lt
      dsimp [τ]
      split_ifs
      · exact Or.inl h_symm_mono
      · refine Or.inr (fun a b hab => h_symm_mono ?_)
        change (1 - (b : ℝ)) ≤ 1 - (a : ℝ)
        linarith [show (a : ℝ) ≤ b from hab]
    have hs_τ_diff : ∀ r₁ r₂ : unitInterval, |(s_fun (τ r₂) : ℝ) - (s_fun (τ r₁) : ℝ)| = |(r₂ : ℝ) - (r₁ : ℝ)| := by
      intro r₁ r₂
      dsimp [τ]
      split_ifs
      · have h1 : s_fun (inv_symm r₁) = r₁ := s_homeo.apply_symm_apply r₁
        have h2 : s_fun (inv_symm r₂) = r₂ := s_homeo.apply_symm_apply r₂
        change |(s_fun (inv_symm r₂) : ℝ) - (s_fun (inv_symm r₁) : ℝ)| = _
        rw [h1, h2]
      · have h1 : s_fun (inv_symm (rev_I r₁)) = rev_I r₁ := s_homeo.apply_symm_apply (rev_I r₁)
        have h2 : s_fun (inv_symm (rev_I r₂)) = rev_I r₂ := s_homeo.apply_symm_apply (rev_I r₂)
        change |(s_fun (inv_symm (rev_I r₂)) : ℝ) - (s_fun (inv_symm (rev_I r₁)) : ℝ)| = _
        rw [h1, h2]
        change |(1 - (r₂ : ℝ)) - (1 - (r₁ : ℝ))| = _
        have : (1 - (r₂ : ℝ)) - (1 - (r₁ : ℝ)) = -((r₂ : ℝ) - (r₁ : ℝ)) := by ring
        rw [this, abs_neg]
    have h_fτ_in_J : ∀ r : unitInterval, (f (τ r).1 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := fun r =>
      ⟨(f (τ r).1).2.1, (hf_lt (τ r).1 (hsub₃ (τ r).2)).le⟩
    have h_gτ_in_J : ∀ r : unitInterval, (g (τ r).1 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := fun r =>
      ⟨(g (τ r).1).2.1, (hg_lt (τ r).1 (hsub₃ (τ r).2)).le⟩
    let u : unitInterval →ᵇ J := mkOfCompact
      ⟨fun r => ⟨(f (τ r).1 : ℝ), h_fτ_in_J r⟩,
        Continuous.subtype_mk (continuous_subtype_val.comp (f.continuous.comp (continuous_subtype_val.comp τ.continuous))) _⟩
    let v : unitInterval →ᵇ J := mkOfCompact
      ⟨fun r => ⟨(g (τ r).1 : ℝ), h_gτ_in_J r⟩,
        Continuous.subtype_mk (continuous_subtype_val.comp (g.continuous.comp (continuous_subtype_val.comp τ.continuous))) _⟩
    have hu_01 : ((u 0 : J) : ℝ) = p ∧ ((u 1 : J) : ℝ) = q := by
      rcases hτ_01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hfp : (f u₃ : ℝ) = p := by
          rcases hf_ends with ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · exfalso; dsimp [τ] at h0; rw [if_neg (by linarith)] at h0
            have hne := huv₃.ne
            have h0' : u₃ = v₃ := congr_arg Subtype.val (h0.symm.trans (by
              have : s_homeo.symm (rev_I 0) = ⟨v₃, right_mem_Icc.mpr huv₃.le⟩ := by
                have hr0 : rev_I 0 = 1 := by ext; simp [rev_I]
                rw [hr0]
                exact s_homeo.injective ((s_homeo.apply_symm_apply 1).trans hs_1.symm)
              exact this))
            exact hne h0'
        change (f (τ 0).1 : ℝ) = p ∧ (f (τ 1).1 : ℝ) = q
        rw [h0, h1]
        rcases hf_ends with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact ⟨hu, hv⟩
        · exfalso; linarith
      · change (f (τ 0).1 : ℝ) = p ∧ (f (τ 1).1 : ℝ) = q
        rw [h0, h1]
        rcases hf_ends with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exfalso
          have hfp : (f u₃ : ℝ) = p := hu
          dsimp [τ] at h0
          rw [if_pos hfp] at h0
          have heq_uv : u₃ = v₃ := congr_arg Subtype.val (by
            have : s_homeo.symm 0 = ⟨u₃, left_mem_Icc.mpr huv₃.le⟩ :=
              s_homeo.injective ((s_homeo.apply_symm_apply 0).trans hs_0.symm)
            exact this.symm.trans h0)
          exact huv₃.ne heq_uv
        · exact ⟨hv, hu⟩
    have hu_mono : Monotone u := by
      intro r₁ r₂ hr
      change (f (τ r₁).1 : ℝ) ≤ (f (τ r₂).1 : ℝ)
      rcases hτ_mono with hτm | hτa
      · have ht12 : (τ r₁).1 ≤ (τ r₂).1 := hτm hr
        rcases hf_mono with hm | ha
        · exact hm.monotoneOn (hsub₃ (τ r₁).2) (hsub₃ (τ r₂).2) ht12
        · exfalso
          have h1 := ha (hsub₃ (left_mem_Icc.mpr huv₃.le)) (hsub₃ (right_mem_Icc.mpr huv₃.le)) huv₃
          rcases hτ_01 with ⟨h0, h1'⟩ | ⟨h0, h1'⟩
          · have : (f (τ 0).1 : ℝ) = p := hu_01.1
            have : (f (τ 1).1 : ℝ) = q := hu_01.2
            rw [h0] at *; rw [h1'] at *; linarith
          · have ht0 : (τ 0) = ⟨v₃, right_mem_Icc.mpr huv₃.le⟩ := h0
            have ht1 : (τ 1) = ⟨u₃, left_mem_Icc.mpr huv₃.le⟩ := h1'
            have : (v₃ : ℝ) ≤ u₃ := by
              have hle : (τ 0 : Icc u₃ v₃) ≤ τ 1 := hτm (by norm_num : (0 : unitInterval) ≤ 1)
              rw [ht0, ht1] at hle
              exact hle
            exact absurd this (not_le_of_gt huv₃)
      · have ht12 : (τ r₂).1 ≤ (τ r₁).1 := hτa hr
        rcases hf_mono with hm | ha
        · exfalso
          have ht0 : (τ 1) ≤ (τ 0) := hτa (by norm_num : (0 : unitInterval) ≤ 1)
          rcases hτ_01 with ⟨h0, h1'⟩ | ⟨h0, h1'⟩
          · rw [h0, h1'] at ht0
            exact absurd (show v₃ ≤ u₃ from ht0) (not_le_of_gt huv₃)
          · have hfu : (f u₃ : ℝ) ≤ f v₃ := (hm (hsub₃ (left_mem_Icc.mpr huv₃.le)) (hsub₃ (right_mem_Icc.mpr huv₃.le)) huv₃).le
            have : (f (τ 0).1 : ℝ) = p := hu_01.1
            have : (f (τ 1).1 : ℝ) = q := hu_01.2
            rw [h0] at *; rw [h1'] at *; linarith
        · exact ha.antitoneOn (hsub₃ (τ r₂).2) (hsub₃ (τ r₁).2) ht12
    have hv_mono : Monotone v ∨ Antitone v := by
      rcases hτ_mono with hτm | hτa
      · rcases hg_mono with hm | ha
        · exact Or.inl (fun r₁ r₂ hr => hm.monotoneOn (hsub₃ (τ r₁).2) (hsub₃ (τ r₂).2) (hτm hr))
        · exact Or.inr (fun r₁ r₂ hr => ha.antitoneOn (hsub₃ (τ r₁).2) (hsub₃ (τ r₂).2) (hτm hr))
      · rcases hg_mono with hm | ha
        · exact Or.inr (fun r₁ r₂ hr => hm.monotoneOn (hsub₃ (τ r₂).2) (hsub₃ (τ r₁).2) (hτa hr))
        · exact Or.inl (fun r₁ r₂ hr => ha.antitoneOn (hsub₃ (τ r₂).2) (hsub₃ (τ r₁).2) (hτa hr))
    have h_lip_both : ∀ r₁ r₂ : unitInterval,
        dist (u r₁) (u r₂) ≤ dist r₁ r₂ ∧ dist (v r₁) (v r₂) ≤ dist r₁ r₂ := by
      intro r₁ r₂
      have hs_eq : |(s_fun (τ r₂) : ℝ) - (s_fun (τ r₁) : ℝ)| =
          (|(f (τ r₂).1 : ℝ) - (f (τ r₁).1 : ℝ)| / ((q : ℝ) - p) +
           |(g (τ r₂).1 : ℝ) - (g (τ r₁).1 : ℝ)| / (d - c)) / 2 := by
        have hcomp : (τ r₁ ≤ τ r₂) ∨ (τ r₂ ≤ τ r₁) := le_total _ _
        have h_abs_f : ∀ a b : Icc u₃ v₃, a ≤ b →
            |(f b.1 : ℝ) - (f u₃ : ℝ)| - |(f a.1 : ℝ) - (f u₃ : ℝ)| = |(f b.1 : ℝ) - (f a.1 : ℝ)| := by
          intro a b hab_le
          rcases hf_mono with hm | ha
          · have h0a := hm.monotoneOn (hsub₃ (left_mem_Icc.mpr huv₃.le)) (hsub₃ a.2) a.2.1
            have hab' := hm.monotoneOn (hsub₃ a.2) (hsub₃ b.2) hab_le
            rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
            ring
          · have h0a := ha.antitoneOn (hsub₃ (left_mem_Icc.mpr huv₃.le)) (hsub₃ a.2) a.2.1
            have hab' := ha.antitoneOn (hsub₃ a.2) (hsub₃ b.2) hab_le
            rw [abs_sub_comm (f b.1 : ℝ), abs_of_nonneg (by linarith),
              abs_sub_comm (f a.1 : ℝ), abs_of_nonneg (by linarith),
              abs_sub_comm (f b.1 : ℝ), abs_of_nonneg (by linarith)]
            ring
        have h_abs_g : ∀ a b : Icc u₃ v₃, a ≤ b →
            |(g b.1 : ℝ) - (g u₃ : ℝ)| - |(g a.1 : ℝ) - (g u₃ : ℝ)| = |(g b.1 : ℝ) - (g a.1 : ℝ)| := by
          intro a b hab_le
          rcases hg_mono with hm | ha
          · have h0a := hm.monotoneOn (hsub₃ (left_mem_Icc.mpr huv₃.le)) (hsub₃ a.2) a.2.1
            have hab' := hm.monotoneOn (hsub₃ a.2) (hsub₃ b.2) hab_le
            rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
            ring
          · have h0a := ha.antitoneOn (hsub₃ (left_mem_Icc.mpr huv₃.le)) (hsub₃ a.2) a.2.1
            have hab' := ha.antitoneOn (hsub₃ a.2) (hsub₃ b.2) hab_le
            rw [abs_sub_comm (g b.1 : ℝ), abs_of_nonneg (by linarith),
              abs_sub_comm (g a.1 : ℝ), abs_of_nonneg (by linarith),
              abs_sub_comm (g b.1 : ℝ), abs_of_nonneg (by linarith)]
            ring
        rcases hcomp with h12 | h21
        · have hs_le : (s_fun (τ r₁) : ℝ) ≤ (s_fun (τ r₂) : ℝ) := hs_smono.monotone h12
          rw [abs_of_nonneg (sub_nonneg.mpr hs_le)]
          change (s_fun (τ r₂) : ℝ) - (s_fun (τ r₁) : ℝ) = _
          dsimp [s_fun]
          have h_sub : (|(f (τ r₂).1 : ℝ) - (f u₃ : ℝ)| / ((q : ℝ) - p) + |(g (τ r₂).1 : ℝ) - (g u₃ : ℝ)| / (d - c)) / 2 -
              (|(f (τ r₁).1 : ℝ) - (f u₃ : ℝ)| / ((q : ℝ) - p) + |(g (τ r₁).1 : ℝ) - (g u₃ : ℝ)| / (d - c)) / 2 =
              ((|(f (τ r₂).1 : ℝ) - (f u₃ : ℝ)| - |(f (τ r₁).1 : ℝ) - (f u₃ : ℝ)|) / ((q : ℝ) - p) +
               (|(g (τ r₂).1 : ℝ) - (g u₃ : ℝ)| - |(g (τ r₁).1 : ℝ) - (g u₃ : ℝ)|) / (d - c)) / 2 := by ring
          rw [h_sub, h_abs_f (τ r₁) (τ r₂) h12, h_abs_g (τ r₁) (τ r₂) h12]
        · have hs_le : (s_fun (τ r₂) : ℝ) ≤ (s_fun (τ r₁) : ℝ) := hs_smono.monotone h21
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_le)]
          change (s_fun (τ r₁) : ℝ) - (s_fun (τ r₂) : ℝ) = _
          dsimp [s_fun]
          have h_sub : (|(f (τ r₁).1 : ℝ) - (f u₃ : ℝ)| / ((q : ℝ) - p) + |(g (τ r₁).1 : ℝ) - (g u₃ : ℝ)| / (d - c)) / 2 -
              (|(f (τ r₂).1 : ℝ) - (f u₃ : ℝ)| / ((q : ℝ) - p) + |(g (τ r₂).1 : ℝ) - (g u₃ : ℝ)| / (d - c)) / 2 =
              ((|(f (τ r₁).1 : ℝ) - (f u₃ : ℝ)| - |(f (τ r₂).1 : ℝ) - (f u₃ : ℝ)|) / ((q : ℝ) - p) +
               (|(g (τ r₁).1 : ℝ) - (g u₃ : ℝ)| - |(g (τ r₂).1 : ℝ) - (g u₃ : ℝ)|) / (d - c)) / 2 := by ring
          rw [h_sub, h_abs_f (τ r₂) (τ r₁) h21, h_abs_g (τ r₂) (τ r₁) h21,
            abs_sub_comm (f (τ r₁).1 : ℝ), abs_sub_comm (g (τ r₁).1 : ℝ)]
      rw [hs_τ_diff] at hs_eq
      have h_f_part : |(f (τ r₂).1 : ℝ) - (f (τ r₁).1 : ℝ)| / ((q : ℝ) - p) ≤ 2 * |(r₂ : ℝ) - (r₁ : ℝ)| := by
        have hg_nn : 0 ≤ |(g (τ r₂).1 : ℝ) - (g (τ r₁).1 : ℝ)| / (d - c) := div_nonneg (abs_nonneg _) hdc_pos.le
        linarith
      have h_g_part : |(g (τ r₂).1 : ℝ) - (g (τ r₁).1 : ℝ)| / (d - c) ≤ 2 * |(r₂ : ℝ) - (r₁ : ℝ)| := by
        have hf_nn : 0 ≤ |(f (τ r₂).1 : ℝ) - (f (τ r₁).1 : ℝ)| / ((q : ℝ) - p) := div_nonneg (abs_nonneg _) hqp_pos.le
        linarith
      have h2qp : 2 * ((q : ℝ) - p) ≤ 1 := by linarith
      have h2dc : 2 * (d - c) ≤ 1 := by
        have hd_lt : d < 1 / 2 := max_lt (hg_lt u₃ (hsub₃ (left_mem_Icc.mpr huv₃.le)))
          (hg_lt v₃ (hsub₃ (right_mem_Icc.mpr huv₃.le)))
        have hc_ge : 0 ≤ c := le_min (g u₃).2.1 (g v₃).2.1
        linarith
      constructor
      · rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
        change |(f (τ r₁).1 : ℝ) - (f (τ r₂).1 : ℝ)| ≤ |(r₁ : ℝ) - (r₂ : ℝ)|
        rw [abs_sub_comm (f (τ r₁).1 : ℝ), abs_sub_comm (r₁ : ℝ)]
        have h1 : |(f (τ r₂).1 : ℝ) - (f (τ r₁).1 : ℝ)| ≤ 2 * ((q : ℝ) - p) * |(r₂ : ℝ) - (r₁ : ℝ)| := by
          have := (div_le_iff₀ hqp_pos).mp h_f_part
          linarith
        exact h1.trans (mul_le_of_le_one_left (abs_nonneg _) h2qp)
      · rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
        change |(g (τ r₁).1 : ℝ) - (g (τ r₂).1 : ℝ)| ≤ |(r₁ : ℝ) - (r₂ : ℝ)|
        rw [abs_sub_comm (g (τ r₁).1 : ℝ), abs_sub_comm (r₁ : ℝ)]
        have h1 : |(g (τ r₂).1 : ℝ) - (g (τ r₁).1 : ℝ)| ≤ 2 * (d - c) * |(r₂ : ℝ) - (r₁ : ℝ)| := by
          have := (div_le_iff₀ hdc_pos).mp h_g_part
          linarith
        exact h1.trans (mul_le_of_le_one_left (abs_nonneg _) h2dc)
    have hv_span : 1 / (n : ℝ) ≤ |((v 1 : J) : ℝ) - ((v 0 : J) : ℝ)| := by
      have h_eq_dc : |((v 1 : J) : ℝ) - ((v 0 : J) : ℝ)| = d - c := by
        change |(g (τ 1).1 : ℝ) - (g (τ 0).1 : ℝ)| = d - c
        rcases hτ_01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> dsimp only
        · rcases le_total (g u₃ : ℝ) (g v₃ : ℝ) with h | h
          · rw [abs_of_nonneg (sub_nonneg.mpr h)]
            dsimp [c, d]; rw [min_eq_left h, max_eq_right h]
          · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
            dsimp [c, d]; rw [min_eq_right h, max_eq_left h]
        · rcases le_total (g u₃ : ℝ) (g v₃ : ℝ) with h | h
          · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
            dsimp [c, d]; rw [min_eq_left h, max_eq_right h]
          · rw [abs_of_nonneg (sub_nonneg.mpr h)]
            dsimp [c, d]; rw [min_eq_right h, max_eq_left h]
      rw [h_eq_dc]
      dsimp [n]
      push_cast
      exact hn0.le
    have hv_disj : (∀ r : unitInterval, ((v r : J) : ℝ) ≤ (p : ℝ) - 1 / (m : ℝ)) ∨
        (∀ r : unitInterval, (q : ℝ) + 1 / (m : ℝ) ≤ ((v r : J) : ℝ)) := by
      have hv_in_cd : ∀ r : unitInterval, ((v r : J) : ℝ) ∈ Icc c d := fun r => by
        change (g (τ r).1 : ℝ) ∈ Icc c d
        rcases hg_mono with hm | ha
        · have h1 := hm.monotoneOn (hsub₃ (left_mem_Icc.mpr huv₃.le)) (hsub₃ (τ r).2) (τ r).2.1
          have h2 := hm.monotoneOn (hsub₃ (τ r).2) (hsub₃ (right_mem_Icc.mpr huv₃.le)) (τ r).2.2
          dsimp [c, d]; rw [min_eq_left (h1.trans h2), max_eq_right (h1.trans h2)]
          exact ⟨h1, h2⟩
        · have h1 := ha.antitoneOn (hsub₃ (left_mem_Icc.mpr huv₃.le)) (hsub₃ (τ r).2) (τ r).2.1
          have h2 := ha.antitoneOn (hsub₃ (τ r).2) (hsub₃ (right_mem_Icc.mpr huv₃.le)) (τ r).2.2
          dsimp [c, d]; rw [min_eq_right (h2.trans h1), max_eq_left (h2.trans h1)]
          exact ⟨h2, h1⟩
      rcases hcd_disj with hdp | hqc
      · left
        intro r
        have h1 : 1 / (m : ℝ) < p - d := by
          dsimp [gap_cd, m] at hm0 ⊢; rw [if_pos hdp] at hm0; push_cast; exact hm0
        linarith [(hv_in_cd r).2]
      · right
        intro r
        have hnot : ¬ d < p := by linarith
        have h1 : 1 / (m : ℝ) < c - q := by
          dsimp [gap_cd, m] at hm0 ⊢; rw [if_neg hnot] at hm0; push_cast; exact hm0
        linarith [(hv_in_cd r).1]
    refine ⟨u, v, ⟨hu_01.1, hu_01.2, hu_mono, fun r₁ r₂ => (h_lip_both r₁ r₂).1,
      hv_mono, hv_span, fun r₁ r₂ => (h_lip_both r₁ r₂).2, hv_disj⟩, fun r => ?_⟩
    have hcr := (curveOf_eq_iff φ.1 φ.2 (f (τ r).1) (g (τ r).1)).mp (h_eq (τ r).1)
    have hf_le := (hf_lt (τ r).1 (hsub₃ (τ r).2)).le
    have hg_le := (hg_lt (τ r).1 (hsub₃ (τ r).2)).le
    rw [coord_le_half φ.1 hf_le, coord_le_half φ.1 hg_le] at hcr
    exact hcr
  · exact h_case_mixed f g hf_inj hg_inj hf_lt hg_gt h_eq
  · exact h_case_mixed g f hg_inj hf_inj hg_lt hf_gt (fun t => (h_eq t).symm)
  · have hc0 := (curveOf_eq_iff φ.1 φ.2 (f u₁) (g u₁)).mp (h_eq u₁)
    rw [coord_gt_half φ.1 (hf_gt u₁ (left_mem_Icc.mpr huv₁.le)),
      coord_gt_half φ.1 (hg_gt u₁ (left_mem_Icc.mpr huv₁.le))] at hc0
    have heq_u : f u₁ = g u₁ := Subtype.ext (by linarith)
    exact hsub_disj u₁ u₁ hu₁_mem hu₁_mem heq_u

end OMA.P_mo_282111

theorem OMA.solution : type_of% @OMA.S_mo_282111.main := by
  obtain ⟨φ, hM, hK⟩ := OMA.P_mo_282111.exists_good_phi
  exact ⟨OMA.P_mo_282111.curveOf φ.1 φ.2,
    OMA.P_mo_282111.second_visit φ.1 φ.2,
    OMA.P_mo_282111.unique_reparam φ hM hK⟩
