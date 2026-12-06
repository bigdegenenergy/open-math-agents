import OMAStatements.S_mo_338386

open OMA.S_mo_338386

namespace OMA.P_mo_338386

open scoped RealInnerProductSpace

/-! ### Section 1: Hilbert-space Jung theorem -/

lemma continuous_finset_sup'_sq_sub {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d)))
    (hA : A.Nonempty) :
    Continuous (fun y : EuclideanSpace ℝ (Fin d) => A.sup' hA (fun x => ‖x - y‖ ^ 2)) := by
  classical
  induction hA using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.sup'_singleton]
    fun_prop
  | cons a s has hs ih =>
    have hcont_a : Continuous (fun y : EuclideanSpace ℝ (Fin d) => ‖a - y‖ ^ 2) := by fun_prop
    have heq : (fun y : EuclideanSpace ℝ (Fin d) =>
        (s.cons a has).sup' (Finset.cons_nonempty has) (fun x => ‖x - y‖ ^ 2)) =
        fun y => max (‖a - y‖ ^ 2) (s.sup' hs (fun x => ‖x - y‖ ^ 2)) := by
      ext y
      exact Finset.sup'_cons hs (f := fun x => ‖x - y‖ ^ 2)
    rw [heq]
    exact hcont_a.max ih

lemma exists_jung_center {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) (hA : A.Nonempty)
    {η : ℝ} (hη : 0 ≤ η) (hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ η) :
    ∃ c ∈ convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin d))),
      ∀ x ∈ A, dist x c ≤ η / Real.sqrt 2 := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let C : Set E := convexHull ℝ (A : Set E)
  have hC_compact : IsCompact C := A.finite_toSet.isCompact_convexHull ℝ
  have hC_nonempty : C.Nonempty := by
    rcases hA with ⟨a, ha⟩
    exact ⟨a, subset_convexHull ℝ (A : Set E) ha⟩
  let f : E → ℝ := fun y => A.sup' hA (fun x => ‖x - y‖ ^ 2)
  have hf_cont : Continuous f := continuous_finset_sup'_sq_sub A hA
  rcases hC_compact.exists_isMinOn hC_nonempty hf_cont.continuousOn with ⟨c, hcC, hc_min⟩
  let R2 : ℝ := f c
  have hle_R2 : ∀ x ∈ A, ‖x - c‖ ^ 2 ≤ R2 := fun x hx => Finset.le_sup' (fun x => ‖x - c‖ ^ 2) hx
  let A₀ : Finset E := A.filter (fun x => ‖x - c‖ ^ 2 = R2)
  have hA₀_ne : A₀.Nonempty := by
    rcases Finset.exists_mem_eq_sup' hA (fun x => ‖x - c‖ ^ 2) with ⟨x, hxA, hx_eq⟩
    exact ⟨x, Finset.mem_filter.2 ⟨hxA, hx_eq.symm⟩⟩
  have hA₀_sub : (A₀ : Set E) ⊆ (A : Set E) := by
    intro x hx
    exact (Finset.mem_filter.1 hx).1
  have hc_mem_A₀ : c ∈ convexHull ℝ (A₀ : Set E) := by
    by_contra hc_not
    let C₀ : Set E := convexHull ℝ (A₀ : Set E)
    have hC₀_compact : IsCompact C₀ := A₀.finite_toSet.isCompact_convexHull ℝ
    have hC₀_ne : C₀.Nonempty := by
      rcases hA₀_ne with ⟨a, ha⟩
      exact ⟨a, subset_convexHull ℝ (A₀ : Set E) ha⟩
    have hC₀_conv : Convex ℝ C₀ := convex_convexHull ℝ (A₀ : Set E)
    rcases exists_norm_eq_iInf_of_complete_convex hC₀_ne hC₀_compact.isComplete hC₀_conv c with
      ⟨p, hpC₀, hp_min⟩
    have hp_ne_c : p ≠ c := fun h => hc_not (h ▸ hpC₀)
    have hpc_pos : 0 < ‖p - c‖ ^ 2 := by
      have : 0 < ‖p - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hp_ne_c)
      positivity
    have hinner : ∀ x ∈ A₀, ‖p - c‖ ^ 2 ≤ inner ℝ (x - c) (p - c) := by
      intro x hx
      have hle : inner ℝ (c - p) (x - p) ≤ 0 :=
        (norm_eq_iInf_iff_real_inner_le_zero hC₀_conv hpC₀).1 hp_min x
          (subset_convexHull ℝ (A₀ : Set E) hx)
      have hdecomp : x - c = (x - p) + (p - c) := by abel
      rw [hdecomp, inner_add_left, real_inner_self_eq_norm_sq]
      have hneg : inner ℝ (x - p) (p - c) = -inner ℝ (c - p) (x - p) := by
        rw [real_inner_comm, ← inner_neg_left, neg_sub]
      linarith
    have hpC : p ∈ C := convexHull_mono hA₀_sub hpC₀
    let B : Finset E := A.filter (fun x => ‖x - c‖ ^ 2 ≠ R2)
    have hB_lt : ∀ x ∈ B, ‖x - c‖ ^ 2 < R2 := by
      intro x hx
      have hxA := (Finset.mem_filter.1 hx).1
      have hxne := (Finset.mem_filter.1 hx).2
      exact lt_of_le_of_ne (hle_R2 x hxA) hxne
    have hB_ev : ∀ x ∈ B, ∀ᶠ t : ℝ in nhds 0, ‖x - ((1 - t) • c + t • p)‖ ^ 2 < R2 := by
      intro x hx
      have hcont_t : Continuous (fun t : ℝ => ‖x - ((1 - t) • c + t • p)‖ ^ 2) :=
        (continuous_const.sub (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))).norm.pow 2
      have h0 : ‖x - ((1 - (0 : ℝ)) • c + (0 : ℝ) • p)‖ ^ 2 < R2 := by
        simpa using hB_lt x hx
      exact hcont_t.continuousAt.eventually (gt_mem_nhds h0)
    have hall_ev : ∀ᶠ t : ℝ in nhds (0 : ℝ), ∀ x ∈ B, ‖x - ((1 - t) • c + t • p)‖ ^ 2 < R2 :=
      (Finset.eventually_all B).2 hB_ev
    rcases Metric.eventually_nhds_iff.1 hall_ev with ⟨ε, hε_pos, hε⟩
    let t : ℝ := min (1 / 2) (ε / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hε_pos)
    have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have ht_dist : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_pos)
    let ct : E := (1 - t) • c + t • p
    have hctC : ct ∈ C :=
      (convex_convexHull ℝ (A : Set E)) hcC hpC (by linarith) (le_of_lt ht_pos) (by ring)
    have hct_lt : f ct < R2 := by
      rw [Finset.sup'_lt_iff]
      intro x hxA
      by_cases hx0 : ‖x - c‖ ^ 2 = R2
      · have hxA₀ : x ∈ A₀ := Finset.mem_filter.2 ⟨hxA, hx0⟩
        have hsub : x - ct = (x - c) - t • (p - c) := by
          simp only [ct, sub_smul, one_smul, smul_sub]
          abel
        rw [hsub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hi := hinner x hxA₀
        have hsq : (t * ‖p - c‖) ^ 2 = t ^ 2 * ‖p - c‖ ^ 2 := by ring
        rw [hx0, hsq]
        have h1 : 2 * (t * inner ℝ (x - c) (p - c)) ≥ 2 * t * ‖p - c‖ ^ 2 := by nlinarith
        have h2 : t ^ 2 * ‖p - c‖ ^ 2 < 2 * t * ‖p - c‖ ^ 2 := by nlinarith
        linarith
      · exact hε ht_dist x (Finset.mem_filter.2 ⟨hxA, hx0⟩)
    have hle : R2 ≤ f ct := hc_min hctC
    linarith
  rcases (Finset.mem_convexHull' (R := ℝ)).1 hc_mem_A₀ with ⟨w, hw_nonneg, hw_sum, hw_eq⟩
  have hsum_zero : ∑ x ∈ A₀, w x • (x - c) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, hw_eq, ← Finset.sum_smul, hw_sum, one_smul, sub_self]
  have h_ident : ∑ x ∈ A₀, ∑ y ∈ A₀, w x * w y * ‖x - y‖ ^ 2 = 2 * R2 := by
    have h1 : ∀ x ∈ A₀, ∀ y ∈ A₀,
        w x * w y * ‖x - y‖ ^ 2 =
        w x * w y * R2 + w x * w y * R2 - 2 * inner ℝ (w x • (x - c)) (w y • (y - c)) := by
      intro x hx y hy
      have hx2 : ‖x - c‖ ^ 2 = R2 := (Finset.mem_filter.1 hx).2
      have hy2 : ‖y - c‖ ^ 2 = R2 := (Finset.mem_filter.1 hy).2
      have hxy : x - y = (x - c) - (y - c) := by abel
      rw [hxy, norm_sub_sq_real, hx2, hy2, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      ring
    calc ∑ x ∈ A₀, ∑ y ∈ A₀, w x * w y * ‖x - y‖ ^ 2
        = ∑ x ∈ A₀, ∑ y ∈ A₀,
            (w x * w y * R2 + w x * w y * R2 - 2 * inner ℝ (w x • (x - c)) (w y • (y - c))) := by
          refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => h1 x hx y hy
      _ = (∑ x ∈ A₀, ∑ y ∈ A₀, w x * w y * R2) + (∑ x ∈ A₀, ∑ y ∈ A₀, w x * w y * R2) -
            2 * ∑ x ∈ A₀, ∑ y ∈ A₀, inner ℝ (w x • (x - c)) (w y • (y - c)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 * R2 - 2 * inner ℝ (∑ x ∈ A₀, w x • (x - c)) (∑ y ∈ A₀, w y • (y - c)) := by
          have hS : ∑ x ∈ A₀, ∑ y ∈ A₀, w x * w y * R2 = R2 := by
            have : ∀ x, ∑ y ∈ A₀, w x * w y * R2 = w x * (∑ y ∈ A₀, w y) * R2 := by
              intro x
              rw [← Finset.sum_mul, ← Finset.mul_sum]
            simp_rw [this, hw_sum, mul_one, ← Finset.sum_mul, hw_sum, one_mul]
          rw [hS, sum_inner]
          simp_rw [inner_sum]
          ring
      _ = 2 * R2 := by
          rw [hsum_zero, inner_zero_left, mul_zero, sub_zero]
  have h_upper : ∑ x ∈ A₀, ∑ y ∈ A₀, w x * w y * ‖x - y‖ ^ 2 ≤ η ^ 2 := by
    calc ∑ x ∈ A₀, ∑ y ∈ A₀, w x * w y * ‖x - y‖ ^ 2
        ≤ ∑ x ∈ A₀, ∑ y ∈ A₀, w x * w y * η ^ 2 := by
          refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
          have hxy : ‖x - y‖ ≤ η := by
            rw [← dist_eq_norm]
            exact hdiam x (hA₀_sub hx) y (hA₀_sub hy)
          have hsq : ‖x - y‖ ^ 2 ≤ η ^ 2 := by nlinarith [norm_nonneg (x - y)]
          exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (hw_nonneg x hx) (hw_nonneg y hy))
      _ = η ^ 2 := by
          have : ∀ x, ∑ y ∈ A₀, w x * w y * η ^ 2 = w x * (∑ y ∈ A₀, w y) * η ^ 2 := by
            intro x
            rw [← Finset.sum_mul, ← Finset.mul_sum]
          simp_rw [this, hw_sum, mul_one, ← Finset.sum_mul, hw_sum, one_mul]
  refine ⟨c, hcC, fun x hx => ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖x - c‖ ^ 2 ≤ (η / Real.sqrt 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have := hle_R2 x hx
    linarith
  have hnonneg : 0 ≤ η / Real.sqrt 2 := div_nonneg hη (Real.sqrt_nonneg 2)
  nlinarith [norm_nonneg (x - c)]

/-! ### Section 2: Basic Chain Complex Lemmas -/

section ChainComplex

variable {E : Type} [MetricSpace E] {K : Set E}

lemma bd_zero (δ : ℝ) (n : ℕ) : bd K δ n 0 = 0 := by
  simp [bd]

lemma bd_single (δ : ℝ) (n : ℕ) (σ : Simp K δ (n + 1)) (a : ℤ) :
    bd K δ n (Finsupp.single σ a) =
      a • ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (face σ i) (1 : ℤ) := by
  simp [bd]

lemma bd_add (δ : ℝ) (n : ℕ) (c₁ c₂ : Simp K δ (n + 1) →₀ ℤ) :
    bd K δ n (c₁ + c₂) = bd K δ n c₁ + bd K δ n c₂ := by
  unfold bd
  rw [Finsupp.sum_add_index']
  · intro σ; simp
  · intro σ a b; rw [add_smul]

lemma bd_smul (δ : ℝ) (n : ℕ) (r : ℤ) (c : Simp K δ (n + 1) →₀ ℤ) :
    bd K δ n (r • c) = r • bd K δ n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [bd_zero]
  | add f g hf hg => rw [smul_add, bd_add, bd_add, hf, hg, smul_add]
  | single σ a =>
    rw [Finsupp.smul_single, bd_single, bd_single, smul_eq_mul, mul_smul]

lemma bd_neg (δ : ℝ) (n : ℕ) (c : Simp K δ (n + 1) →₀ ℤ) :
    bd K δ n (-c) = -bd K δ n c := by
  have := bd_smul (K := K) δ n (-1) c
  simpa using this

lemma bd_sub (δ : ℝ) (n : ℕ) (c₁ c₂ : Simp K δ (n + 1) →₀ ℤ) :
    bd K δ n (c₁ - c₂) = bd K δ n c₁ - bd K δ n c₂ := by
  rw [sub_eq_add_neg, bd_add, bd_neg, ← sub_eq_add_neg]

lemma bd_sum {ι : Type*} (δ : ℝ) (n : ℕ) (s : Finset ι) (f : ι → Simp K δ (n + 1) →₀ ℤ) :
    bd K δ n (∑ i ∈ s, f i) = ∑ i ∈ s, bd K δ n (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [bd_zero]
  | insert a s has ih => rw [Finset.sum_insert has, bd_add, ih, Finset.sum_insert has]

lemma aug_zero (δ : ℝ) : aug K δ 0 = 0 := by
  simp [aug]

lemma aug_single (δ : ℝ) (σ : Simp K δ 0) (a : ℤ) : aug K δ (Finsupp.single σ a) = a := by
  simp [aug]

lemma aug_add (δ : ℝ) (c₁ c₂ : Simp K δ 0 →₀ ℤ) :
    aug K δ (c₁ + c₂) = aug K δ c₁ + aug K δ c₂ := by
  unfold aug
  rw [Finsupp.sum_add_index']
  · intro _; rfl
  · intro _ _ _; rfl

lemma aug_smul (δ : ℝ) (r : ℤ) (c : Simp K δ 0 →₀ ℤ) :
    aug K δ (r • c) = r * aug K δ c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [aug_zero]
  | add f g hf hg => rw [smul_add, aug_add, aug_add, hf, hg, mul_add]
  | single σ a => rw [Finsupp.smul_single, aug_single, aug_single, smul_eq_mul]

lemma aug_neg (δ : ℝ) (c : Simp K δ 0 →₀ ℤ) : aug K δ (-c) = -aug K δ c := by
  have := aug_smul (K := K) δ (-1) c
  simpa using this

lemma aug_sub (δ : ℝ) (c₁ c₂ : Simp K δ 0 →₀ ℤ) :
    aug K δ (c₁ - c₂) = aug K δ c₁ - aug K δ c₂ := by
  rw [sub_eq_add_neg, aug_add, aug_neg, ← sub_eq_add_neg]

lemma aug_sum {ι : Type*} (δ : ℝ) (s : Finset ι) (f : ι → Simp K δ 0 →₀ ℤ) :
    aug K δ (∑ i ∈ s, f i) = ∑ i ∈ s, aug K δ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [aug_zero]
  | insert a s has ih => rw [Finset.sum_insert has, aug_add, ih, Finset.sum_insert has]

lemma aug_bd (δ : ℝ) (c : Simp K δ 1 →₀ ℤ) : aug K δ (bd K δ 0 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp [bd_zero, aug_zero]
  | add f g hf hg => rw [bd_add, aug_add, hf, hg, add_zero]
  | single σ a =>
    rw [bd_single, aug_smul, aug_sum]
    simp [Fin.sum_univ_two, aug_single]

lemma face_face {δ : ℝ} {n : ℕ} (σ : Simp K δ (n + 2))
    (i : Fin (n + 3)) (j : Fin (n + 2)) (hij : (i : ℕ) ≤ (j : ℕ)) :
    face (face σ j.succ) ⟨i.val, by omega⟩ = face (face σ i) j := by
  apply Subtype.ext
  funext k
  change σ.1 (j.succ.succAbove (Fin.succAbove ⟨i.val, by omega⟩ k)) =
    σ.1 (i.succAbove (j.succAbove k))
  apply congrArg σ.1
  apply Fin.ext
  dsimp only [Fin.succAbove]
  by_cases hk1 : k.val < i.val
  · have h1 : k.castSucc < (⟨i.val, by omega⟩ : Fin (n + 2)) := by simp [Fin.lt_def, hk1]
    have h2 : k.castSucc.castSucc < j.succ := by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
    have h3 : k.castSucc < j := by simp only [Fin.lt_def, Fin.val_castSucc]; omega
    have h4 : k.castSucc.castSucc < i := by simp only [Fin.lt_def, Fin.val_castSucc]; omega
    simp [h1, h2, h3, h4]
  · by_cases hk2 : k.val < j.val
    · have h1 : ¬ (k.castSucc < (⟨i.val, by omega⟩ : Fin (n + 2))) := by simp [Fin.lt_def, hk1]
      have h2 : k.succ.castSucc < j.succ := by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
      have h3 : k.castSucc < j := by simp only [Fin.lt_def, Fin.val_castSucc]; omega
      have h4 : ¬ (k.castSucc.castSucc < i) := by simp only [Fin.lt_def, Fin.val_castSucc]; omega
      simp [h1, h2, h3, h4]
    · have h1 : ¬ (k.castSucc < (⟨i.val, by omega⟩ : Fin (n + 2))) := by simp [Fin.lt_def, hk1]
      have h2 : ¬ (k.succ.castSucc < j.succ) := by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
      have h3 : ¬ (k.castSucc < j) := by simp only [Fin.lt_def, Fin.val_castSucc]; omega
      have h4 : ¬ (k.castSucc.succ < i) := by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
      simp [h1, h2, h3, h4]

lemma bd_bd (δ : ℝ) (n : ℕ) (c : Simp K δ (n + 2) →₀ ℤ) :
    bd K δ n (bd K δ (n + 1) c) = 0 := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp [bd_zero]
  | add f g hf hg => rw [bd_add, bd_add, hf, hg, add_zero]
  | single σ a =>
    rw [bd_single, bd_smul, bd_sum]
    suffices h : ∑ i : Fin (n + 3),
        bd K δ n (((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (face σ i) 1) = 0 by
      rw [h, smul_zero]
    simp_rw [bd_smul, bd_single, one_smul, Finset.smul_sum, smul_smul, ← pow_add]
    rw [← Finset.sum_product', Finset.univ_product_univ]
    let P : Fin (n + 3) × Fin (n + 2) → Prop := fun p => (p.1 : ℕ) ≤ (p.2 : ℕ)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
    have hbij :
        ∑ x ∈ Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => ¬ P p),
          ((-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ))) • Finsupp.single (face (face σ x.1) x.2) (1 : ℤ) =
        - ∑ x ∈ Finset.univ.filter P,
          ((-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ))) • Finsupp.single (face (face σ x.1) x.2) (1 : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij'
        (fun p => (⟨p.2.val, by omega⟩, ⟨p.1.val - 1, by omega⟩))
        (fun p => if hp : p.1.val < n + 2 then (p.2.succ, ⟨p.1.val, hp⟩) else (0, 0))
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_le] at hp ⊢
        omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hp
        have hcond : p.1.val < n + 2 := by omega
        simp only [hcond, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, P, not_le,
          Fin.val_succ]
        omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_le] at hp
        have hcond : p.2.val < n + 2 := p.2.isLt
        simp only [hcond, ↓reduceDIte]
        ext <;> simp <;> omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hp
        have hcond : p.1.val < n + 2 := by omega
        simp only [hcond, ↓reduceDIte]
        ext <;> simp
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_le] at hp
        have hlt : p.2.val < p.1.val := hp
        have hff := face_face σ ⟨p.2.val, by omega⟩ ⟨p.1.val - 1, by omega⟩ (by simp; omega)
        have h1 : (⟨p.1.val - 1, by omega⟩ : Fin (n + 2)).succ = p.1 := by
          ext; simp; omega
        have h2 : (⟨p.2.val, by omega⟩ : Fin (n + 2)) = p.2 := by ext; rfl
        rw [h1, h2] at hff
        rw [hff]
        rw [← neg_smul]
        congr 1
        have hexp : p.1.val + p.2.val = (p.2.val + (p.1.val - 1)) + 1 := by omega
        rw [hexp, pow_succ]
        ring
    rw [hbij, add_neg_cancel]

/-- Inclusion of simplices from scale `η` to scale `δ` when `η ≤ δ`. -/
def inclSimp {η δ : ℝ} (h : η ≤ δ) {n : ℕ} (σ : Simp K η n) : Simp K δ n :=
  ⟨σ.1, fun i j => (σ.2 i j).trans h⟩

/-- Inclusion of chains from scale `η` to scale `δ` when `η ≤ δ`. -/
noncomputable def inclC {η δ : ℝ} (h : η ≤ δ) {n : ℕ} (c : Simp K η n →₀ ℤ) :
    Simp K δ n →₀ ℤ :=
  Finsupp.mapDomain (inclSimp h) c

lemma inclC_zero {η δ : ℝ} (h : η ≤ δ) {n : ℕ} :
    inclC (K := K) h (0 : Simp K η n →₀ ℤ) = 0 := by
  simp [inclC]

lemma inclC_single {η δ : ℝ} (h : η ≤ δ) {n : ℕ} (σ : Simp K η n) (a : ℤ) :
    inclC (K := K) h (Finsupp.single σ a) = Finsupp.single (inclSimp h σ) a := by
  simp [inclC]

lemma inclC_add {η δ : ℝ} (h : η ≤ δ) {n : ℕ} (c₁ c₂ : Simp K η n →₀ ℤ) :
    inclC h (c₁ + c₂) = inclC h c₁ + inclC h c₂ := by
  simp [inclC, Finsupp.mapDomain_add]

lemma inclC_smul {η δ : ℝ} (h : η ≤ δ) {n : ℕ} (r : ℤ) (c : Simp K η n →₀ ℤ) :
    inclC h (r • c) = r • inclC h c := by
  simp [inclC, Finsupp.mapDomain_smul]

lemma inclC_sub {η δ : ℝ} (h : η ≤ δ) {n : ℕ} (c₁ c₂ : Simp K η n →₀ ℤ) :
    inclC h (c₁ - c₂) = inclC h c₁ - inclC h c₂ := by
  rw [sub_eq_add_neg, inclC_add, ← neg_one_smul ℤ c₂, inclC_smul, neg_one_smul, ← sub_eq_add_neg]

lemma inclC_sum {ι : Type*} {η δ : ℝ} (h : η ≤ δ) {n : ℕ} (s : Finset ι)
    (f : ι → Simp K η n →₀ ℤ) :
    inclC h (∑ i ∈ s, f i) = ∑ i ∈ s, inclC h (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [inclC_zero]
  | insert a s has ih => rw [Finset.sum_insert has, inclC_add, ih, Finset.sum_insert has]

lemma inclC_comp {η₁ η₂ η₃ : ℝ} (h₁ : η₁ ≤ η₂) (h₂ : η₂ ≤ η₃) {n : ℕ}
    (c : Simp K η₁ n →₀ ℤ) :
    inclC h₂ (inclC h₁ c) = inclC (h₁.trans h₂) c := by
  rw [inclC, inclC, inclC, ← Finsupp.mapDomain_comp]
  rfl

lemma inclC_id {η : ℝ} {n : ℕ} (c : Simp K η n →₀ ℤ) :
    inclC (le_refl η) c = c := by
  have hid : inclSimp (K := K) (le_refl η) (n := n) = id := by
    funext σ; rfl
  simp [inclC, hid]

lemma bd_inclC {η δ : ℝ} (h : η ≤ δ) (n : ℕ) (c : Simp K η (n + 1) →₀ ℤ) :
    bd K δ n (inclC h c) = inclC h (bd K η n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [inclC_zero, bd_zero]
  | add f g hf hg => rw [inclC_add, bd_add, bd_add, inclC_add, hf, hg]
  | single σ a =>
    rw [inclC_single, bd_single, bd_single, inclC_smul, inclC_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inclC_smul, inclC_single]
    rfl

lemma inclC_support_subset {η δ : ℝ} (h : η ≤ δ) {n : ℕ} (c : Simp K η n →₀ ℤ)
    {τ : Simp K δ n} (hτ : τ ∈ (inclC h c).support) :
    ∃ σ ∈ c.support, inclSimp h σ = τ := by
  classical
  have hmem := Finsupp.mapDomain_support hτ
  rcases Finset.mem_image.1 hmem with ⟨σ, hσ, rfl⟩
  exact ⟨σ, hσ, rfl⟩

/-- The constant 0-simplex at a vertex `p`. -/
def constSimp {δ : ℝ} (hδ : 0 ≤ δ) (p : K) : Simp K δ 0 :=
  ⟨fun _ => p, fun _ _ => by simpa using hδ⟩

lemma eq_constSimp {δ : ℝ} (hδ : 0 ≤ δ) (σ : Simp K δ 0) :
    σ = constSimp hδ (σ.1 0) := by
  apply Subtype.ext
  funext i
  rw [Fin.eq_zero i]
  rfl

/-- Cone of a simplex `σ` from a vertex `p`. -/
def coneSimp {δ : ℝ} {n : ℕ} (p : K) (σ : Simp K δ n)
    (h : ∀ i, dist (p : E) (σ.1 i : E) ≤ δ) : Simp K δ (n + 1) :=
  ⟨Fin.cons p σ.1, fun i j => by
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [Fin.cons_zero, dist_self]
        exact le_trans dist_nonneg (h 0)
      · simpa using h j'
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simpa [dist_comm] using h i'
      · simpa using σ.2 i' j'⟩

lemma face_coneSimp_zero {δ : ℝ} {n : ℕ} (p : K) (σ : Simp K δ n)
    (h : ∀ i, dist (p : E) (σ.1 i : E) ≤ δ) :
    face (coneSimp p σ h) 0 = σ := by
  apply Subtype.ext
  funext k
  simp [face, coneSimp]

lemma face_coneSimp_succ {δ : ℝ} {n : ℕ} (p : K) (σ : Simp K δ (n + 1))
    (h : ∀ i, dist (p : E) (σ.1 i : E) ≤ δ) (i : Fin (n + 2)) :
    face (coneSimp p σ h) i.succ = coneSimp p (face σ i) (fun k => h (i.succAbove k)) := by
  apply Subtype.ext
  funext k
  refine Fin.cases ?_ (fun k' => ?_) k
  · simp [face, coneSimp]
  · simp [face, coneSimp, Fin.succ_succAbove_succ]

lemma face_coneSimp_one_zero {δ : ℝ} (hδ : 0 ≤ δ) (p : K) (σ : Simp K δ 0)
    (h : ∀ i, dist (p : E) (σ.1 i : E) ≤ δ) :
    face (coneSimp p σ h) 1 = constSimp hδ p := by
  apply Subtype.ext
  funext k
  rw [Fin.eq_zero k]
  simp [face, coneSimp, constSimp]

/-- Total linear cone operator on chains. -/
noncomputable def cone {δ : ℝ} {n : ℕ} (p : K) (c : Simp K δ n →₀ ℤ) :
    Simp K δ (n + 1) →₀ ℤ := by
  classical
  exact c.sum (fun σ a =>
    if h : ∀ i, dist (p : E) (σ.1 i : E) ≤ δ then Finsupp.single (coneSimp p σ h) a else 0)

lemma cone_zero {δ : ℝ} {n : ℕ} (p : K) :
    cone (K := K) (δ := δ) (n := n) p 0 = 0 := by
  simp [cone]

lemma cone_single_of_le {δ : ℝ} {n : ℕ} (p : K) (σ : Simp K δ n) (a : ℤ)
    (h : ∀ i, dist (p : E) (σ.1 i : E) ≤ δ) :
    cone p (Finsupp.single σ a) = Finsupp.single (coneSimp p σ h) a := by
  classical
  simp [cone, h]

lemma cone_add {δ : ℝ} {n : ℕ} (p : K) (c₁ c₂ : Simp K δ n →₀ ℤ) :
    cone p (c₁ + c₂) = cone p c₁ + cone p c₂ := by
  classical
  unfold cone
  rw [Finsupp.sum_add_index']
  · intro σ; split_ifs <;> simp
  · intro σ a b; split_ifs <;> simp [Finsupp.single_add]

lemma cone_smul {δ : ℝ} {n : ℕ} (p : K) (r : ℤ) (c : Simp K δ n →₀ ℤ) :
    cone p (r • c) = r • cone p c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [cone_zero]
  | add f g hf hg => rw [smul_add, cone_add, cone_add, hf, hg, smul_add]
  | single σ a =>
    classical
    simp only [cone, Finsupp.smul_single, smul_eq_mul]
    rw [Finsupp.sum_single_index (by split_ifs <;> simp),
      Finsupp.sum_single_index (by split_ifs <;> simp)]
    split_ifs <;> simp [Finsupp.smul_single]

lemma cone_sub {δ : ℝ} {n : ℕ} (p : K) (c₁ c₂ : Simp K δ n →₀ ℤ) :
    cone p (c₁ - c₂) = cone p c₁ - cone p c₂ := by
  rw [sub_eq_add_neg, cone_add, ← neg_one_smul ℤ c₂, cone_smul, neg_one_smul, ← sub_eq_add_neg]

lemma cone_sum {ι : Type*} {δ : ℝ} {n : ℕ} (p : K) (s : Finset ι)
    (f : ι → Simp K δ n →₀ ℤ) :
    cone p (∑ i ∈ s, f i) = ∑ i ∈ s, cone p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [cone_zero]
  | insert a s has ih => rw [Finset.sum_insert has, cone_add, ih, Finset.sum_insert has]

lemma exists_mem_support_of_mem_support_sum {α ι : Type*} {s : Finset ι}
    {f : ι → (α →₀ ℤ)} {x : α} (hx : x ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, x ∈ (f i).support := by
  classical
  induction s using Finset.induction with
  | empty => simp at hx
  | insert a s has ih =>
    rw [Finset.sum_insert has] at hx
    rcases Finset.mem_union.1 (Finsupp.support_add hx) with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨i, hi, hxi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hxi⟩

lemma cone_support_verts {δ : ℝ} {n : ℕ} (p : K) (c : Simp K δ n →₀ ℤ)
    (P : K → Prop) (hp : P p) (hc : ∀ σ ∈ c.support, ∀ i, P (σ.1 i)) :
    ∀ τ ∈ (cone p c).support, ∀ j, P (τ.1 j) := by
  classical
  intro τ hτ
  unfold cone at hτ
  rw [Finsupp.sum] at hτ
  rcases exists_mem_support_of_mem_support_sum hτ with ⟨σ, hσ, hτ'⟩
  split_ifs at hτ' with h
  · have hEq : τ = coneSimp p σ h := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ')
    subst hEq
    intro j
    refine Fin.cases ?_ (fun j' => ?_) j
    · simpa [coneSimp] using hp
    · simpa [coneSimp] using hc σ hσ j'
  · simp at hτ'

lemma bd_cone_zero {δ : ℝ} (hδ : 0 ≤ δ) (p : K) (c : Simp K δ 0 →₀ ℤ)
    (hc : ∀ σ ∈ c.support, ∀ i, dist (p : E) (σ.1 i : E) ≤ δ) :
    bd K δ 0 (cone p c) = c - aug K δ c • Finsupp.single (constSimp hδ p) 1 := by
  classical
  have hdecomp : c = ∑ σ ∈ c.support, Finsupp.single σ (c σ) := (Finsupp.sum_single c).symm
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  rw [cone_sum, bd_sum, aug_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have h := hc σ hσ
  rw [cone_single_of_le p σ (c σ) h, bd_single, aug_single, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    face_coneSimp_zero, face_coneSimp_one_zero hδ]
  rw [smul_add, smul_neg, Finsupp.smul_single, smul_eq_mul, mul_one, ← sub_eq_add_neg]

lemma bd_cone_succ {δ : ℝ} {n : ℕ} (p : K) (c : Simp K δ (n + 1) →₀ ℤ)
    (hc : ∀ σ ∈ c.support, ∀ i, dist (p : E) (σ.1 i : E) ≤ δ) :
    bd K δ (n + 1) (cone p c) = c - cone p (bd K δ n c) := by
  classical
  have hdecomp : c = ∑ σ ∈ c.support, Finsupp.single σ (c σ) := (Finsupp.sum_single c).symm
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  rw [cone_sum, bd_sum, bd_sum, cone_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have h := hc σ hσ
  rw [cone_single_of_le p σ (c σ) h, bd_single, bd_single, cone_smul, cone_sum]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, face_coneSimp_zero, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  rw [smul_sub]
  refine congrArg₂ (· - ·) ?_ ?_
  · simp [Finsupp.smul_single]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cone_smul, cone_single_of_le p (face σ i) 1 (fun k => h (i.succAbove k)),
      face_coneSimp_succ]

end ChainComplex

/-! ### Section 3: Snap Map and Degree 0 Acyclicity -/

noncomputable def snap {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) : K :=
  ⟨Classical.choose (hcover x), (Classical.choose_spec (hcover x)).1⟩

lemma dist_snap {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    dist x (snap hcover x : EuclideanSpace ℝ (Fin d)) ≤ 1 :=
  (Classical.choose_spec (hcover x)).2

def edgeSimp {E : Type} [MetricSpace E] {K : Set E} {δ : ℝ} (hδ : 0 ≤ δ)
    (u v : K) (huv : dist (u : E) (v : E) ≤ δ) : Simp K δ 1 :=
  ⟨Fin.cons u (fun _ => v), fun i j => by
    fin_cases i <;> fin_cases j <;> simp [hδ, huv, dist_comm]⟩

lemma bd_edgeSimp {E : Type} [MetricSpace E] {K : Set E} {δ : ℝ} (hδ : 0 ≤ δ)
    (u v : K) (huv : dist (u : E) (v : E) ≤ δ) :
    bd K δ 0 (Finsupp.single (edgeSimp hδ u v huv) 1) =
      Finsupp.single (constSimp hδ v) 1 - Finsupp.single (constSimp hδ u) 1 := by
  rw [bd_single, one_smul, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, ← sub_eq_add_neg]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine congrArg (fun x => Finsupp.single x (1 : ℤ)) ?_
    apply Subtype.ext; funext k; rw [Fin.eq_zero k]; rfl
  · refine congrArg (fun x => Finsupp.single x (1 : ℤ)) ?_
    apply Subtype.ext; funext k; rw [Fin.eq_zero k]; rfl

lemma exists_path_chain {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {δ : ℝ} (hδ : 3 ≤ δ) (u v : K) :
    ∃ b : Simp K δ 1 →₀ ℤ,
      bd K δ 0 b = Finsupp.single (constSimp (by linarith) v) 1 -
        Finsupp.single (constSimp (by linarith) u) 1 := by
  have hδ0 : 0 ≤ δ := by linarith
  let m : ℕ := Nat.ceil (dist (u : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d))) + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  let pt : ℕ → EuclideanSpace ℝ (Fin d) := fun k =>
    (1 - (k : ℝ) / m) • (u : EuclideanSpace ℝ (Fin d)) +
      ((k : ℝ) / m) • (v : EuclideanSpace ℝ (Fin d))
  let w : ℕ → K := fun k => if k = 0 then u else if k = m then v else snap hcover (pt k)
  have hw_dist : ∀ k, dist (pt k) (w k : EuclideanSpace ℝ (Fin d)) ≤ 1 := by
    intro k
    simp only [w]
    split_ifs with h1 h2
    · subst h1; simp [pt]
    · subst h2
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      simp [pt, div_self hm_ne]
    · exact dist_snap hcover (pt k)
  have hstep : ∀ k, dist (w k : EuclideanSpace ℝ (Fin d)) (w (k + 1) : EuclideanSpace ℝ (Fin d)) ≤ δ := by
    intro k
    have hpt : dist (pt k) (pt (k + 1)) ≤ 1 := by
      rw [dist_eq_norm]
      have hdiff : pt k - pt (k + 1) = (1 / (m : ℝ)) • ((u : EuclideanSpace ℝ (Fin d)) - v) := by
        simp only [pt, Nat.cast_add, Nat.cast_one]
        module
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, one_div_mul_eq_div]
      rw [div_le_one hm_pos]
      have hceil : dist (u : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) ≤
          (Nat.ceil (dist (u : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d))) : ℝ) :=
        Nat.le_ceil _
      have : (m : ℝ) = (Nat.ceil (dist (u : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d))) : ℝ) + 1 := by
        simp [m]
      linarith
    calc dist (w k : EuclideanSpace ℝ (Fin d)) (w (k + 1) : EuclideanSpace ℝ (Fin d))
        ≤ dist (w k : EuclideanSpace ℝ (Fin d)) (pt k) + dist (pt k) (pt (k + 1)) +
            dist (pt (k + 1)) (w (k + 1) : EuclideanSpace ℝ (Fin d)) := by
          linarith [dist_triangle (w k : EuclideanSpace ℝ (Fin d)) (pt k) (w (k + 1) : EuclideanSpace ℝ (Fin d)),
            dist_triangle (pt k) (pt (k + 1)) (w (k + 1) : EuclideanSpace ℝ (Fin d))]
      _ ≤ 1 + 1 + 1 := by
          linarith [dist_comm (w k : EuclideanSpace ℝ (Fin d)) (pt k), hw_dist k, hw_dist (k + 1)]
      _ ≤ δ := by linarith
  refine ⟨∑ k ∈ Finset.range m, Finsupp.single (edgeSimp hδ0 (w k) (w (k + 1)) (hstep k)) 1, ?_⟩
  rw [bd_sum]
  simp_rw [bd_edgeSimp]
  rw [Finset.sum_range_sub (fun k => Finsupp.single (constSimp hδ0 (w k)) (1 : ℤ))]
  have hw0 : w 0 = u := by simp [w]
  have hwm : w m = v := by simp [w, m]
  rw [hw0, hwm]

lemma deg0_acyclic {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {δ : ℝ} (hδ : 3 ≤ δ) (c : Simp K δ 0 →₀ ℤ) (hc : aug K δ c = 0) :
    ∃ b : Simp K δ 1 →₀ ℤ, bd K δ 0 b = c := by
  classical
  have hδ0 : 0 ≤ δ := by linarith
  let p : K := snap hcover 0
  have hpath : ∀ σ : Simp K δ 0, ∃ b : Simp K δ 1 →₀ ℤ,
      bd K δ 0 b = Finsupp.single σ 1 - Finsupp.single (constSimp hδ0 p) 1 := by
    intro σ
    rcases exists_path_chain hcover hδ p (σ.1 0) with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rw [hb, ← eq_constSimp hδ0 σ]
  choose bfun hbfun using hpath
  refine ⟨∑ σ ∈ c.support, c σ • bfun σ, ?_⟩
  rw [bd_sum]
  simp_rw [bd_smul, hbfun, smul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ σ ∈ c.support, c σ • Finsupp.single σ (1 : ℤ) = c := by
    conv_rhs => rw [← Finsupp.sum_single c]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Finsupp.smul_single]
  have h2 : ∑ σ ∈ c.support, c σ • Finsupp.single (constSimp hδ0 p) (1 : ℤ) = 0 := by
    rw [← Finset.sum_smul]
    have hsum : ∑ σ ∈ c.support, c σ = aug K δ c := rfl
    rw [hsum, hc, zero_smul]
  rw [h1, h2, sub_zero]

/-! ### Section 4: Jung Subdivision and Chain Homotopy -/

noncomputable def simpVerts {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {η : ℝ} {n : ℕ}
    (σ : Simp K η n) : Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.image (fun i => (σ.1 i : EuclideanSpace ℝ (Fin d)))

lemma simpVerts_nonempty {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {η : ℝ} {n : ℕ}
    (σ : Simp K η n) : (simpVerts σ).Nonempty :=
  ⟨(σ.1 0 : EuclideanSpace ℝ (Fin d)), Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩⟩

lemma simpVerts_face_subset {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {η : ℝ} {n : ℕ}
    (σ : Simp K η (n + 1)) (i : Fin (n + 2)) :
    simpVerts (face σ i) ⊆ simpVerts σ := by
  intro x hx
  rcases Finset.mem_image.1 hx with ⟨k, _, rfl⟩
  exact Finset.mem_image.2 ⟨i.succAbove k, Finset.mem_univ _, rfl⟩

noncomputable def jungCenter {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {η : ℝ} {n : ℕ}
    (hη : 0 ≤ η) (σ : Simp K η n) : EuclideanSpace ℝ (Fin d) :=
  Classical.choose (exists_jung_center (simpVerts σ) (simpVerts_nonempty σ) hη (by
    intro x hx y hy
    rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.1 hy with ⟨j, _, rfl⟩
    exact σ.2 i j))

lemma jungCenter_mem {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {η : ℝ} {n : ℕ}
    (hη : 0 ≤ η) (σ : Simp K η n) :
    jungCenter hη σ ∈ convexHull ℝ (simpVerts σ : Set (EuclideanSpace ℝ (Fin d))) :=
  (Classical.choose_spec (exists_jung_center (simpVerts σ) (simpVerts_nonempty σ) hη (by
    intro x hx y hy
    rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.1 hy with ⟨j, _, rfl⟩
    exact σ.2 i j))).1

lemma dist_le_jungCenter {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {η : ℝ} {n : ℕ}
    (hη : 0 ≤ η) (σ : Simp K η n) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ simpVerts σ) :
    dist x (jungCenter hη σ) ≤ η / Real.sqrt 2 :=
  (Classical.choose_spec (exists_jung_center (simpVerts σ) (simpVerts_nonempty σ) hη (by
    intro x hx y hy
    rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.1 hy with ⟨j, _, rfl⟩
    exact σ.2 i j))).2 x hx

noncomputable def bary {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η : ℝ} (hη : 0 ≤ η) {n : ℕ} (σ : Simp K η n) : K :=
  snap hcover (jungCenter hη σ)

def Near {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {η : ℝ} {n : ℕ}
    (σ : Simp K η n) (w : K) : Prop :=
  ∃ x ∈ convexHull ℝ (simpVerts σ : Set (EuclideanSpace ℝ (Fin d))),
    dist (w : EuclideanSpace ℝ (Fin d)) x ≤ 1

lemma near_vert {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {η : ℝ} {n : ℕ}
    (σ : Simp K η n) (i : Fin (n + 1)) : Near σ (σ.1 i) :=
  ⟨(σ.1 i : EuclideanSpace ℝ (Fin d)),
    subset_convexHull ℝ _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩),
    by simp⟩

lemma near_bary {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η : ℝ} (hη : 0 ≤ η) {n : ℕ} (σ : Simp K η n) :
    Near σ (bary hcover hη σ) :=
  ⟨jungCenter hη σ, jungCenter_mem hη σ, by
    rw [dist_comm]
    exact dist_snap hcover (jungCenter hη σ)⟩

lemma near_of_face {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {η : ℝ} {n : ℕ}
    (σ : Simp K η (n + 1)) (i : Fin (n + 2)) {w : K} (hw : Near (face σ i) w) :
    Near σ w := by
  rcases hw with ⟨x, hx, hdist⟩
  exact ⟨x, convexHull_mono (Finset.coe_subset.2 (simpVerts_face_subset σ i)) hx, hdist⟩

lemma dist_bary_of_near {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η : ℝ} (hη : 0 ≤ η) {n : ℕ} (σ : Simp K η n) {w : K} (hw : Near σ w) :
    dist (bary hcover hη σ : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) ≤
      η / Real.sqrt 2 + 2 := by
  rcases hw with ⟨x, hx, hwx⟩
  have hball : convexHull ℝ (simpVerts σ : Set (EuclideanSpace ℝ (Fin d))) ⊆
      Metric.closedBall (jungCenter hη σ) (η / Real.sqrt 2) := by
    refine convexHull_min (fun y hy => ?_) (convex_closedBall _ _)
    exact Metric.mem_closedBall.2 (dist_le_jungCenter hη σ y hy)
  have hxc : dist x (jungCenter hη σ) ≤ η / Real.sqrt 2 := Metric.mem_closedBall.1 (hball hx)
  have hbc : dist (bary hcover hη σ : EuclideanSpace ℝ (Fin d)) (jungCenter hη σ) ≤ 1 := by
    rw [dist_comm]
    exact dist_snap hcover (jungCenter hη σ)
  calc dist (bary hcover hη σ : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d))
      ≤ dist (bary hcover hη σ : EuclideanSpace ℝ (Fin d)) (jungCenter hη σ) +
          dist (jungCenter hη σ) x + dist x (w : EuclideanSpace ℝ (Fin d)) := by
        linarith [dist_triangle (bary hcover hη σ : EuclideanSpace ℝ (Fin d)) (jungCenter hη σ)
            (w : EuclideanSpace ℝ (Fin d)),
          dist_triangle (jungCenter hη σ) x (w : EuclideanSpace ℝ (Fin d))]
    _ ≤ 1 + η / Real.sqrt 2 + 1 := by
        linarith [dist_comm (jungCenter hη σ) x, dist_comm x (w : EuclideanSpace ℝ (Fin d))]
    _ = η / Real.sqrt 2 + 2 := by ring

noncomputable def subdivSimp {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') :
    (n : ℕ) → Simp K η n → (Simp K η' n →₀ ℤ)
  | 0, σ => Finsupp.single (constSimp hη' (σ.1 0)) 1
  | n + 1, σ =>
      cone (bary hcover hη σ)
        (∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • subdivSimp hcover hη hη' n (face σ i))

noncomputable def subdivC {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (n : ℕ)
    (c : Simp K η n →₀ ℤ) : Simp K η' n →₀ ℤ :=
  c.sum (fun σ a => a • subdivSimp hcover hη hη' n σ)

lemma subdivC_zero {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (n : ℕ) :
    subdivC hcover hη hη' n 0 = 0 := by
  simp [subdivC]

lemma subdivC_single {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (n : ℕ) (σ : Simp K η n) (a : ℤ) :
    subdivC hcover hη hη' n (Finsupp.single σ a) = a • subdivSimp hcover hη hη' n σ := by
  simp [subdivC]

lemma subdivC_add {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (n : ℕ) (c₁ c₂ : Simp K η n →₀ ℤ) :
    subdivC hcover hη hη' n (c₁ + c₂) =
      subdivC hcover hη hη' n c₁ + subdivC hcover hη hη' n c₂ := by
  unfold subdivC
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; rw [add_smul]

lemma subdivC_smul {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (n : ℕ) (r : ℤ) (c : Simp K η n →₀ ℤ) :
    subdivC hcover hη hη' n (r • c) = r • subdivC hcover hη hη' n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [subdivC_zero]
  | add f g hf hg => rw [smul_add, subdivC_add, subdivC_add, hf, hg, smul_add]
  | single σ a => rw [Finsupp.smul_single, subdivC_single, subdivC_single, smul_eq_mul, mul_smul]

lemma subdivC_sum {ι : Type*} {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (n : ℕ)
    (s : Finset ι) (f : ι → Simp K η n →₀ ℤ) :
    subdivC hcover hη hη' n (∑ i ∈ s, f i) = ∑ i ∈ s, subdivC hcover hη hη' n (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [subdivC_zero]
  | insert a s has ih => rw [Finset.sum_insert has, subdivC_add, ih, Finset.sum_insert has]

lemma subdivSimp_near {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') :
    ∀ (n : ℕ) (σ : Simp K η n) (τ : Simp K η' n),
      τ ∈ (subdivSimp hcover hη hη' n σ).support → ∀ j, Near σ (τ.1 j)
  | 0, σ, τ, hτ, j => by
    simp only [subdivSimp] at hτ
    have hEq := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
    subst hEq
    simpa [constSimp] using near_vert σ 0
  | n + 1, σ, τ, hτ, j => by
    classical
    simp only [subdivSimp] at hτ
    refine cone_support_verts (bary hcover hη σ) _ (Near σ) (near_bary hcover hη σ) ?_ τ hτ j
    intro ρ hρ k
    rcases exists_mem_support_of_mem_support_sum hρ with ⟨i, _, hi⟩
    have hρ' : ρ ∈ (subdivSimp hcover hη hη' n (face σ i)).support :=
      Finsupp.support_smul hi
    exact near_of_face σ i (subdivSimp_near hcover hη hη' n (face σ i) ρ hρ' k)

lemma subdivC_bd_single {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (n : ℕ) (σ : Simp K η (n + 1)) :
    subdivC hcover hη hη' n (bd K η n (Finsupp.single σ 1)) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • subdivSimp hcover hη hη' n (face σ i) := by
  rw [bd_single, one_smul, subdivC_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [subdivC_smul, subdivC_single, one_smul]

lemma bd_subdivSimp {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (hstep : η / Real.sqrt 2 + 2 ≤ η') :
    ∀ (n : ℕ) (σ : Simp K η (n + 1)),
      bd K η' n (subdivSimp hcover hη hη' (n + 1) σ) =
        subdivC hcover hη hη' n (bd K η n (Finsupp.single σ 1)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro σ
    conv_lhs => rw [subdivSimp]
    rw [bd_cone_zero hη']
    · have haug : aug K η' (∑ i : Fin 2, ((-1 : ℤ) ^ (i : ℕ)) •
          subdivSimp hcover hη hη' 0 (face σ i)) = 0 := by
        rw [aug_sum]
        simp [Fin.sum_univ_two, subdivSimp, aug_smul, aug_single]
      rw [haug, zero_smul, sub_zero, subdivC_bd_single]
    · intro ρ hρ k
      rcases exists_mem_support_of_mem_support_sum hρ with ⟨i, _, hi⟩
      have hρ' := Finsupp.support_smul hi
      have hnear := near_of_face σ i (subdivSimp_near hcover hη hη' 0 (face σ i) ρ hρ' k)
      exact (dist_bary_of_near hcover hη σ hnear).trans hstep
  | succ m ih =>
    intro σ
    conv_lhs => rw [subdivSimp]
    rw [bd_cone_succ]
    · have hbd_zero : bd K η' m (∑ i : Fin (m + 3), ((-1 : ℤ) ^ (i : ℕ)) •
          subdivSimp hcover hη hη' (m + 1) (face σ i)) = 0 := by
        rw [bd_sum]
        simp_rw [bd_smul, ih, ← subdivC_smul]
        rw [← subdivC_sum]
        have hsum : ∑ i : Fin (m + 3), ((-1 : ℤ) ^ (i : ℕ)) •
            bd K η m (Finsupp.single (face σ i) 1) =
            bd K η m (bd K η (m + 1) (Finsupp.single σ 1)) := by
          rw [bd_single, one_smul, bd_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [bd_smul]
        rw [hsum, bd_bd, subdivC_zero]
      rw [hbd_zero, cone_zero, sub_zero, subdivC_bd_single]
    · intro ρ hρ k
      rcases exists_mem_support_of_mem_support_sum hρ with ⟨i, _, hi⟩
      have hρ' := Finsupp.support_smul hi
      have hnear := near_of_face σ i (subdivSimp_near hcover hη hη' (m + 1) (face σ i) ρ hρ' k)
      exact (dist_bary_of_near hcover hη σ hnear).trans hstep

lemma bd_subdivC {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (hstep : η / Real.sqrt 2 + 2 ≤ η')
    (n : ℕ) (c : Simp K η (n + 1) →₀ ℤ) :
    bd K η' n (subdivC hcover hη hη' (n + 1) c) =
      subdivC hcover hη hη' n (bd K η n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [subdivC_zero, bd_zero]
  | add f g hf hg => rw [subdivC_add, bd_add, bd_add, subdivC_add, hf, hg]
  | single σ a =>
    rw [subdivC_single, bd_smul, bd_subdivSimp hcover hη hη' hstep, ← subdivC_smul, ← bd_smul,
      Finsupp.smul_single, smul_eq_mul, mul_one]

noncomputable def homotopySimp {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (hη'η : η' ≤ η) :
    (n : ℕ) → Simp K η n → (Simp K η (n + 1) →₀ ℤ)
  | 0, _ => 0
  | n + 1, σ =>
      cone (bary hcover hη σ)
        (inclC hη'η (subdivSimp hcover hη hη' (n + 1) σ) - Finsupp.single σ 1 -
          ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • homotopySimp hcover hη hη' hη'η n (face σ i))

noncomputable def homotopyC {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (hη'η : η' ≤ η) (n : ℕ)
    (c : Simp K η n →₀ ℤ) : Simp K η (n + 1) →₀ ℤ :=
  c.sum (fun σ a => a • homotopySimp hcover hη hη' hη'η n σ)

lemma homotopyC_zero {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (hη'η : η' ≤ η) (n : ℕ) :
    homotopyC hcover hη hη' hη'η n 0 = 0 := by
  simp [homotopyC]

lemma homotopyC_single {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (hη'η : η' ≤ η) (n : ℕ)
    (σ : Simp K η n) (a : ℤ) :
    homotopyC hcover hη hη' hη'η n (Finsupp.single σ a) =
      a • homotopySimp hcover hη hη' hη'η n σ := by
  simp [homotopyC]

lemma homotopyC_add {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (hη'η : η' ≤ η) (n : ℕ)
    (c₁ c₂ : Simp K η n →₀ ℤ) :
    homotopyC hcover hη hη' hη'η n (c₁ + c₂) =
      homotopyC hcover hη hη' hη'η n c₁ + homotopyC hcover hη hη' hη'η n c₂ := by
  unfold homotopyC
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; rw [add_smul]

lemma homotopyC_smul {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (hη'η : η' ≤ η) (n : ℕ)
    (r : ℤ) (c : Simp K η n →₀ ℤ) :
    homotopyC hcover hη hη' hη'η n (r • c) = r • homotopyC hcover hη hη' hη'η n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [homotopyC_zero]
  | add f g hf hg => rw [smul_add, homotopyC_add, homotopyC_add, hf, hg, smul_add]
  | single σ a =>
    rw [Finsupp.smul_single, homotopyC_single, homotopyC_single, smul_eq_mul, mul_smul]

lemma homotopyC_sum {ι : Type*} {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (hη'η : η' ≤ η) (n : ℕ)
    (s : Finset ι) (f : ι → Simp K η n →₀ ℤ) :
    homotopyC hcover hη hη' hη'η n (∑ i ∈ s, f i) =
      ∑ i ∈ s, homotopyC hcover hη hη' hη'η n (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [homotopyC_zero]
  | insert a s has ih => rw [Finset.sum_insert has, homotopyC_add, ih, Finset.sum_insert has]

lemma homotopyC_bd_single {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (hη'η : η' ≤ η) (n : ℕ)
    (σ : Simp K η (n + 1)) :
    homotopyC hcover hη hη' hη'η n (bd K η n (Finsupp.single σ 1)) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        homotopySimp hcover hη hη' hη'η n (face σ i) := by
  rw [bd_single, one_smul, homotopyC_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [homotopyC_smul, homotopyC_single, one_smul]

lemma homotopySimp_near {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (hη'η : η' ≤ η) :
    ∀ (n : ℕ) (σ : Simp K η n) (τ : Simp K η (n + 1)),
      τ ∈ (homotopySimp hcover hη hη' hη'η n σ).support → ∀ j, Near σ (τ.1 j)
  | 0, _, _, hτ, _ => by simp [homotopySimp] at hτ
  | n + 1, σ, τ, hτ, j => by
    classical
    simp only [homotopySimp] at hτ
    refine cone_support_verts (bary hcover hη σ) _ (Near σ) (near_bary hcover hη σ) ?_ τ hτ j
    intro ρ hρ k
    have h1 := Finsupp.support_sub hρ
    rcases Finset.mem_union.1 h1 with h12 | h3
    · rcases Finset.mem_union.1 (Finsupp.support_sub h12) with h1' | h2'
      · rcases inclC_support_subset hη'η _ h1' with ⟨ρ', hρ', hEq⟩
        rw [← hEq]
        exact subdivSimp_near hcover hη hη' (n + 1) σ ρ' hρ' k
      · have hEq := Finset.mem_singleton.1 (Finsupp.support_single_subset h2')
        rw [hEq]
        exact near_vert σ k
    · rcases exists_mem_support_of_mem_support_sum h3 with ⟨i, _, hi⟩
      have hρ' := Finsupp.support_smul hi
      exact near_of_face σ i (homotopySimp_near hcover hη hη' hη'η n (face σ i) ρ hρ' k)

lemma bd_homotopySimp {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (hstep : η / Real.sqrt 2 + 2 ≤ η') (hη'η : η' ≤ η) :
    ∀ (n : ℕ) (σ : Simp K η (n + 1)),
      bd K η (n + 1) (homotopySimp hcover hη hη' hη'η (n + 1) σ) =
        inclC hη'η (subdivSimp hcover hη hη' (n + 1) σ) - Finsupp.single σ 1 -
          homotopyC hcover hη hη' hη'η n (bd K η n (Finsupp.single σ 1)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro σ
    conv_lhs => rw [homotopySimp]
    rw [bd_cone_succ]
    · have hbdD : bd K η 0 (inclC hη'η (subdivSimp hcover hη hη' 1 σ) - Finsupp.single σ 1 -
          ∑ i : Fin 2, ((-1 : ℤ) ^ (i : ℕ)) • homotopySimp hcover hη hη' hη'η 0 (face σ i)) = 0 := by
        have hsum0 : (∑ i : Fin 2, ((-1 : ℤ) ^ (i : ℕ)) •
            homotopySimp hcover hη hη' hη'η 0 (face σ i)) = 0 := by
          simp [homotopySimp]
        rw [hsum0, sub_zero, bd_sub, bd_inclC, bd_subdivSimp hcover hη hη' hstep, subdivC_bd_single,
          inclC_sum, bd_single, one_smul]
        suffices h : ∑ i : Fin 2, inclC hη'η (((-1 : ℤ) ^ (i : ℕ)) •
            subdivSimp hcover hη hη' 0 (face σ i)) =
            ∑ i : Fin 2, ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (face σ i) 1 by
          rw [h, sub_self]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inclC_smul, subdivSimp, inclC_single]
        congr 2
        exact (eq_constSimp hη (face σ i)).symm
      rw [hbdD, cone_zero, sub_zero, homotopyC_bd_single]
    · intro ρ hρ k
      have hnear : Near σ (ρ.1 k) := by
        rcases Finset.mem_union.1 (Finsupp.support_sub hρ) with h12 | h3
        · rcases Finset.mem_union.1 (Finsupp.support_sub h12) with h1' | h2'
          · rcases inclC_support_subset hη'η _ h1' with ⟨ρ', hρ', hEq⟩
            rw [← hEq]
            exact subdivSimp_near hcover hη hη' 1 σ ρ' hρ' k
          · have hEq := Finset.mem_singleton.1 (Finsupp.support_single_subset h2')
            rw [hEq]
            exact near_vert σ k
        · simp [homotopySimp] at h3
      exact ((dist_bary_of_near hcover hη σ hnear).trans hstep).trans hη'η
  | succ m ih =>
    intro σ
    conv_lhs => rw [homotopySimp]
    rw [bd_cone_succ]
    · have hbdD : bd K η (m + 1) (inclC hη'η (subdivSimp hcover hη hη' (m + 2) σ) -
          Finsupp.single σ 1 -
          ∑ i : Fin (m + 3), ((-1 : ℤ) ^ (i : ℕ)) •
            homotopySimp hcover hη hη' hη'η (m + 1) (face σ i)) = 0 := by
        rw [bd_sub, bd_sub, bd_inclC, bd_subdivSimp hcover hη hη' hstep, subdivC_bd_single,
          inclC_sum, bd_sum]
        have hHbd : ∑ i : Fin (m + 3), bd K η (m + 1) (((-1 : ℤ) ^ (i : ℕ)) •
            homotopySimp hcover hη hη' hη'η (m + 1) (face σ i)) =
            (∑ i : Fin (m + 3), inclC hη'η (((-1 : ℤ) ^ (i : ℕ)) •
              subdivSimp hcover hη hη' (m + 1) (face σ i))) -
            bd K η (m + 1) (Finsupp.single σ 1) := by
          simp_rw [bd_smul, ih, smul_sub, Finset.sum_sub_distrib]
          have hlast : ∑ i : Fin (m + 3), ((-1 : ℤ) ^ (i : ℕ)) •
              homotopyC hcover hη hη' hη'η m (bd K η m (Finsupp.single (face σ i) 1)) = 0 := by
            simp_rw [← homotopyC_smul]
            rw [← homotopyC_sum]
            have hbb : ∑ i : Fin (m + 3), ((-1 : ℤ) ^ (i : ℕ)) •
                bd K η m (Finsupp.single (face σ i) 1) =
                bd K η m (bd K η (m + 1) (Finsupp.single σ 1)) := by
              rw [bd_single, one_smul, bd_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [bd_smul]
            rw [hbb, bd_bd, homotopyC_zero]
          rw [hlast, sub_zero, bd_single, one_smul]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => (inclC_smul hη'η _ _).symm
        rw [hHbd, sub_self]
      rw [hbdD, cone_zero, sub_zero, homotopyC_bd_single]
    · intro ρ hρ k
      have hnear : Near σ (ρ.1 k) := by
        rcases Finset.mem_union.1 (Finsupp.support_sub hρ) with h12 | h3
        · rcases Finset.mem_union.1 (Finsupp.support_sub h12) with h1' | h2'
          · rcases inclC_support_subset hη'η _ h1' with ⟨ρ', hρ', hEq⟩
            rw [← hEq]
            exact subdivSimp_near hcover hη hη' (m + 2) σ ρ' hρ' k
          · have hEq := Finset.mem_singleton.1 (Finsupp.support_single_subset h2')
            rw [hEq]
            exact near_vert σ k
        · rcases exists_mem_support_of_mem_support_sum h3 with ⟨i, _, hi⟩
          have hρ' := Finsupp.support_smul hi
          exact near_of_face σ i (homotopySimp_near hcover hη hη' hη'η (m + 1) (face σ i) ρ hρ' k)
      exact ((dist_bary_of_near hcover hη σ hnear).trans hstep).trans hη'η

lemma subdiv_homologous {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {η η' : ℝ} (hη : 0 ≤ η) (hstep : η / Real.sqrt 2 + 2 ≤ η') (hη'η : η' ≤ η)
    {n : ℕ} (c : Simp K η (n + 1) →₀ ℤ) (hc : bd K η n c = 0) :
    ∃ (c' : Simp K η' (n + 1) →₀ ℤ) (b : Simp K η (n + 2) →₀ ℤ),
      bd K η' n c' = 0 ∧
      bd K η (n + 1) b = inclC hη'η c' - c ∧
      (∀ R : ℝ, (∀ σ ∈ c.support, ∀ i, ‖(σ.1 i : EuclideanSpace ℝ (Fin d))‖ ≤ R) →
        ∀ τ ∈ c'.support, ∀ j, ‖(τ.1 j : EuclideanSpace ℝ (Fin d))‖ ≤ R + 1) := by
  classical
  have hη' : 0 ≤ η' := by
    have : 0 ≤ η / Real.sqrt 2 := div_nonneg hη (Real.sqrt_nonneg 2)
    linarith
  refine ⟨subdivC hcover hη hη' (n + 1) c, homotopyC hcover hη hη' hη'η (n + 1) c, ?_, ?_, ?_⟩
  · rw [bd_subdivC hcover hη hη' hstep, hc, subdivC_zero]
  · have hlin : ∀ f : Simp K η (n + 1) →₀ ℤ,
        bd K η (n + 1) (homotopyC hcover hη hη' hη'η (n + 1) f) =
          inclC hη'η (subdivC hcover hη hη' (n + 1) f) - f -
            homotopyC hcover hη hη' hη'η n (bd K η n f) := by
      intro f
      induction f using Finsupp.induction_linear with
      | zero => simp [homotopyC_zero, subdivC_zero, inclC_zero, bd_zero]
      | add f₁ f₂ hf₁ hf₂ =>
        rw [homotopyC_add, bd_add, hf₁, hf₂, subdivC_add, inclC_add, bd_add, homotopyC_add]
        abel
      | single σ a =>
        rw [homotopyC_single, bd_smul, bd_homotopySimp hcover hη hη' hstep hη'η,
          subdivC_single, inclC_smul]
        rw [smul_sub, smul_sub]
        have : a • Finsupp.single σ (1 : ℤ) = Finsupp.single σ a := by
          simp [Finsupp.smul_single]
        rw [← homotopyC_smul, ← bd_smul, this]
    rw [hlin c, hc, homotopyC_zero, sub_zero]
  · intro R hR τ hτ j
    unfold subdivC at hτ
    rw [Finsupp.sum] at hτ
    rcases exists_mem_support_of_mem_support_sum hτ with ⟨σ, hσ, hτ'⟩
    have hτ'' := Finsupp.support_smul hτ'
    rcases subdivSimp_near hcover hη hη' (n + 1) σ τ hτ'' j with ⟨x, hx, hwx⟩
    have hball : convexHull ℝ (simpVerts σ : Set (EuclideanSpace ℝ (Fin d))) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      refine convexHull_min (fun y hy => ?_) (convex_closedBall _ _)
      rcases Finset.mem_image.1 hy with ⟨i, _, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hR σ hσ i
    have hxR : ‖x‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hball hx
    have hnorm : ‖(τ.1 j : EuclideanSpace ℝ (Fin d))‖ ≤ ‖x‖ + dist (τ.1 j : EuclideanSpace ℝ (Fin d)) x := by
      rw [dist_eq_norm]
      calc ‖(τ.1 j : EuclideanSpace ℝ (Fin d))‖
          = ‖x + ((τ.1 j : EuclideanSpace ℝ (Fin d)) - x)‖ := by abel_nf
        _ ≤ ‖x‖ + ‖(τ.1 j : EuclideanSpace ℝ (Fin d)) - x‖ := norm_add_le _ _
    linarith

/-! ### Section 5: Scale Reduction and Prism Contraction -/

lemma reduce_scale_to_14 {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {n : ℕ} :
    ∀ (m : ℕ) (η : ℝ) (h14 : 14 ≤ η) (hm : η ≤ 14 + m) (c : Simp K η (n + 1) →₀ ℤ),
      bd K η n c = 0 →
      ∃ (c' : Simp K 14 (n + 1) →₀ ℤ) (b : Simp K η (n + 2) →₀ ℤ),
        bd K 14 n c' = 0 ∧ bd K η (n + 1) b = inclC h14 c' - c := by
  intro m
  induction m with
  | zero =>
    intro η h14 hm c hc
    have hEq : η = 14 := by simp at hm; linarith
    subst hEq
    exact ⟨c, 0, hc, by rw [bd_zero, inclC_id, sub_self]⟩
  | succ m ih =>
    intro η h14 hm c hc
    by_cases hle : η ≤ 14 + m
    · exact ih η h14 hle c hc
    · let η' : ℝ := max 14 (η / Real.sqrt 2 + 2)
      have h14' : 14 ≤ η' := le_max_left _ _
      have hstep : η / Real.sqrt 2 + 2 ≤ η' := le_max_right _ _
      have hsqrt : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      have hshrink : η / Real.sqrt 2 + 2 ≤ η - 1 := by
        have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
        have h1 : η / Real.sqrt 2 ≤ (3 / 4) * η := by
          rw [div_le_iff₀ hpos]
          nlinarith
        linarith
      have hη'η : η' ≤ η := max_le h14 (by linarith)
      have hm' : η' ≤ 14 + m := by
        refine max_le (by linarith) ?_
        have : (14 : ℝ) + (m + 1 : ℕ) = 14 + m + 1 := by push_cast; ring
        linarith
      rcases subdiv_homologous hcover (by linarith) hstep hη'η c hc with ⟨c₁, b₁, hc₁, hb₁, _⟩
      rcases ih η' h14' hm' c₁ hc₁ with ⟨c', b₂, hc', hb₂⟩
      refine ⟨c', inclC hη'η b₂ + b₁, hc', ?_⟩
      rw [bd_add, bd_inclC, hb₂, inclC_sub, inclC_comp, hb₁]
      abel

/-- Prism simplex `(v_0, ..., v_k, f v_k, ..., f v_m)` for `k : Fin (m + 1)`. -/
def prismSimp {E : Type} [MetricSpace E] {K : Set E} {δ₁ δ₂ : ℝ} {m : ℕ}
    (f : K → K) (σ : Simp K δ₁ m) (k : Fin (m + 1))
    (h : ∀ i j,
      dist (σ.1 i : E) (σ.1 j : E) ≤ δ₂ ∧
      dist (σ.1 i : E) (f (σ.1 j) : E) ≤ δ₂ ∧
      dist (f (σ.1 i) : E) (f (σ.1 j) : E) ≤ δ₂) :
    Simp K δ₂ (m + 1) :=
  ⟨fun j => if hj : j.val ≤ k.val then σ.1 ⟨j.val, by omega⟩ else f (σ.1 ⟨j.val - 1, by omega⟩),
   fun a b => by
     dsimp only
     split_ifs with ha hb hb
     · exact (h _ _).1
     · exact (h _ _).2.1
     · rw [dist_comm]; exact (h _ _).2.1
     · exact (h _ _).2.2⟩

def pushSimp {E : Type} [MetricSpace E] {K : Set E} {δ₁ δ₂ : ℝ} {m : ℕ}
    (f : K → K) (σ : Simp K δ₁ m)
    (hf : ∀ i j, dist (f (σ.1 i) : E) (f (σ.1 j) : E) ≤ δ₂) : Simp K δ₂ m :=
  ⟨fun i => f (σ.1 i), hf⟩

lemma bd_prism_single {E : Type} [MetricSpace E] {K : Set E} {δ₁ δ₂ : ℝ}
    (h12 : δ₁ ≤ δ₂) {n : ℕ} (f : K → K) (σ : Simp K δ₁ (n + 1))
    (h : ∀ i j,
      dist (σ.1 i : E) (σ.1 j : E) ≤ δ₂ ∧
      dist (σ.1 i : E) (f (σ.1 j) : E) ≤ δ₂ ∧
      dist (f (σ.1 i) : E) (f (σ.1 j) : E) ≤ δ₂) :
    bd K δ₂ (n + 1) (∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) •
        Finsupp.single (prismSimp f σ k h) 1) +
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        (∑ k : Fin (n + 1), ((-1 : ℤ) ^ (k : ℕ)) •
          Finsupp.single (prismSimp f (face σ i) k (fun a b => h _ _)) 1) =
      Finsupp.single (pushSimp f σ (fun i j => (h i j).2.2)) 1 -
        Finsupp.single (inclSimp h12 σ) 1 := by
  classical
  let m := n + 1
  -- Rewrite the LHS double sum as a sum over Fin (m + 1) × Fin (m + 2)
  rw [bd_sum]
  simp_rw [bd_smul, bd_single, one_smul, Finset.smul_sum, smul_smul, ← pow_add]
  -- Split each j-sum into four disjoint regions: j < k, j = k, j = k + 1, j > k + 1
  let term : Fin (m + 1) → Fin (m + 2) → (Simp K δ₂ m →₀ ℤ) := fun k j =>
    ((-1 : ℤ) ^ ((k : ℕ) + (j : ℕ))) • Finsupp.single (face (prismSimp f σ k h) j) 1
  have hsplit : ∀ k : Fin (m + 1),
      (∑ j : Fin (m + 2), term k j) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => j.val < k.val), term k j) +
        (term k k.castSucc + term k k.succ) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => k.val + 1 < j.val), term k j) := by
    intro k
    have hdisj1 : Disjoint
        (Finset.univ.filter (fun j : Fin (m + 2) => j.val < k.val))
        {k.castSucc, k.succ} := by
      rw [Finset.disjoint_right]
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      rcases hj with rfl | rfl <;> simp
    have hdisj2 : Disjoint
        (Finset.univ.filter (fun j : Fin (m + 2) => j.val < k.val) ∪ {k.castSucc, k.succ})
        (Finset.univ.filter (fun j : Fin (m + 2) => k.val + 1 < j.val)) := by
      rw [Finset.disjoint_left]
      intro j hj
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, not_lt] at hj ⊢
      rcases hj with hlt | rfl | rfl
      · omega
      · simp
      · simp
    have hunion :
        (Finset.univ.filter (fun j : Fin (m + 2) => j.val < k.val) ∪ {k.castSucc, k.succ}) ∪
        Finset.univ.filter (fun j : Fin (m + 2) => k.val + 1 < j.val) = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, iff_true]
      by_cases h1 : j.val < k.val
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : j.val = k.val
        · exact Or.inl (Or.inr (Or.inl (Fin.ext h2)))
        · by_cases h3 : j.val = k.val + 1
          · exact Or.inl (Or.inr (Or.inr (Fin.ext h3)))
          · exact Or.inr (by omega)
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hne : k.castSucc ≠ k.succ := by
      intro heq
      have := congrArg Fin.val heq
      simp at this
    rw [Finset.sum_pair hne]
  have hbd_eq : ∑ k : Fin (m + 1), ∑ j : Fin (m + 2), term k j =
      (∑ k : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => j.val < k.val), term k j) +
      (∑ k : Fin (m + 1), (term k k.castSucc + term k k.succ)) +
      (∑ k : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => k.val + 1 < j.val), term k j) := by
    simp_rw [hsplit, Finset.sum_add_distrib]
  -- Evaluate the diagonal telescoping sum: ∑ k, (term k k.castSucc + term k k.succ)
  have hdiag : ∑ k : Fin (m + 1), (term k k.castSucc + term k k.succ) =
      Finsupp.single (pushSimp f σ (fun i j => (h i j).2.2)) 1 -
        Finsupp.single (inclSimp h12 σ) 1 := by
    let g : ℕ → (Simp K δ₂ m →₀ ℤ) := fun k =>
      if hk : k ≤ m + 1 then
        Finsupp.single ⟨fun j => if j.val < k then σ.1 j else f (σ.1 j), fun a b => by
          dsimp only
          split_ifs
          · exact (h a b).1
          · exact (h a b).2.1
          · rw [dist_comm]; exact (h b a).2.1
          · exact (h a b).2.2⟩ 1
      else 0
    have hterm_cast : ∀ k : Fin (m + 1), term k k.castSucc = g k.val := by
      intro k
      simp only [term, Fin.val_castSucc, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, g,
        show k.val ≤ m + 1 by omega, ↓reduceDIte]
      congr 1
      apply Subtype.ext
      funext j
      dsimp only [face, prismSimp, Fin.succAbove]
      by_cases hjk : j.castSucc < k.castSucc
      · have h1 : j.val < k.val := by
          simp only [Fin.lt_def, Fin.val_castSucc] at hjk; exact hjk
        have h2 : j.castSucc.val ≤ k.val := by simp; omega
        have hkj : ¬ (k < j) := fun hlt => by simp only [Fin.lt_def] at hlt; omega
        simp [hjk, h1, h2, hkj]
      · have h1 : ¬ (j.val < k.val) := by
          simp only [Fin.lt_def, Fin.val_castSucc] at hjk; exact hjk
        have h2 : ¬ (j.succ.val ≤ k.val) := by simp; omega
        simp [hjk, h1, h2]
    have hterm_succ : ∀ k : Fin (m + 1), term k k.succ = - g (k.val + 1) := by
      intro k
      simp only [term, Fin.val_succ, g, show k.val + 1 ≤ m + 1 by omega, ↓reduceDIte]
      have hsign : (-1 : ℤ) ^ (k.val + (k.val + 1)) = -1 := by
        rw [show k.val + (k.val + 1) = 2 * k.val + 1 by omega, pow_succ, pow_mul]
        norm_num
      rw [hsign, neg_one_smul]
      congr 2
      apply Subtype.ext
      funext j
      dsimp only [face, prismSimp, Fin.succAbove]
      by_cases hjk : j.castSucc < k.succ
      · have h1 : j.val < k.val + 1 := by
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hjk; exact hjk
        have h2 : j.castSucc.val ≤ k.val := by simp; omega
        have hkj : ¬ (k < j) := fun hlt => by simp only [Fin.lt_def] at hlt; omega
        simp [hjk, h1, h2, hkj]
      · have h1 : ¬ (j.val < k.val + 1) := by
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hjk; exact hjk
        have h2 : ¬ (j.succ.val ≤ k.val) := by simp; omega
        have hj : ¬ (j < k) := fun hlt => h1 (by simp only [Fin.lt_def] at hlt; omega)
        simp [hjk, h1, h2, hj]
    simp_rw [hterm_cast, hterm_succ, ← sub_eq_add_neg]
    rw [Fin.sum_univ_eq_sum_range (fun k => g k - g (k + 1))]
    rw [Finset.sum_range_sub' g (m + 1)]
    refine congrArg₂ (· - ·) ?_ ?_
    · simp only [g, Nat.zero_le, ↓reduceDIte]
      refine congrArg (fun x => Finsupp.single x (1 : ℤ)) ?_
      apply Subtype.ext; funext j; simp [pushSimp]
    · simp only [g, le_refl, ↓reduceDIte]
      refine congrArg (fun x => Finsupp.single x (1 : ℤ)) ?_
      apply Subtype.ext; funext j
      have hj : j.val < m + 1 := j.isLt
      simp [inclSimp, hj]
  -- Now split the prism(bd σ) sum into i ≤ k and k < i
  have hsecond :
      ∑ i : Fin (m + 1), ∑ k : Fin m,
        ((-1 : ℤ) ^ ((i : ℕ) + (k : ℕ))) •
          Finsupp.single (prismSimp f (face σ i) k (fun a b => h _ _)) (1 : ℤ) =
      - (∑ k : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => j.val < k.val), term k j) -
      (∑ k : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => k.val + 1 < j.val), term k j) := by
    rw [← Finset.sum_product', Finset.univ_product_univ]
    let Q : Fin (m + 1) × Fin m → Prop := fun p => p.1.val ≤ p.2.val
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Q]
    -- Part 1: i ≤ k corresponds to j < k' via (i, k) ↦ (k.succ, i.castSucc)
    have hpart1 :
        ∑ p ∈ Finset.univ.filter Q,
          ((-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ))) •
            Finsupp.single (prismSimp f (face σ p.1) p.2 (fun a b => h _ _)) (1 : ℤ) =
        - ∑ k : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => j.val < k.val), term k j := by
      have hsig :
          (∑ k : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => j.val < k.val), term k j) =
          ∑ s ∈ (Finset.univ : Finset (Fin (m + 1))).sigma
            (fun k => Finset.univ.filter (fun j : Fin (m + 2) => j.val < k.val)), term s.1 s.2 := by
        rw [Finset.sum_sigma]
      rw [hsig, ← Finset.sum_neg_distrib]
      refine Finset.sum_nbij'
        (fun p => ⟨p.2.succ, p.1.castSucc⟩)
        (fun s => if hs : s.2.val < m + 1 ∧ s.1.val - 1 < m then
          (⟨s.2.val, hs.1⟩, ⟨s.1.val - 1, hs.2⟩) else (0, 0))
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q] at hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and,
          Fin.val_castSucc, Fin.val_succ]
        omega
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
        have hcond : s.2.val < m + 1 ∧ s.1.val - 1 < m := ⟨by omega, by omega⟩
        simp only [hcond, and_self, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, Q]
        omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q] at hp
        have hcond : p.1.castSucc.val < m + 1 ∧ p.2.succ.val - 1 < m := by simp; omega
        simp only [hcond, and_self, ↓reduceDIte]
        ext <;> simp
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
        have hcond : s.2.val < m + 1 ∧ s.1.val - 1 < m := ⟨by omega, by omega⟩
        simp only [hcond, and_self, ↓reduceDIte]
        refine Sigma.ext ?_ (heq_of_eq ?_)
        · ext; simp; omega
        · ext; simp
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q] at hp
        simp only [term, Fin.val_succ, Fin.val_castSucc, ← neg_smul]
        have hsign : (-1 : ℤ) ^ (p.1.val + p.2.val) = -((-1 : ℤ) ^ (p.2.val + 1 + p.1.val)) := by
          rw [show p.2.val + 1 + p.1.val = (p.1.val + p.2.val) + 1 by omega, pow_succ]
          ring
        rw [hsign]
        congr 2
        apply Subtype.ext
        funext r
        dsimp only [face, prismSimp, Fin.succAbove]
        by_cases hr1 : r.val < p.1.val
        · have hle : r.val ≤ p.2.val := by omega
          have hlt1 : r.castSucc < p.1.castSucc := by simp [Fin.lt_def, hr1]
          have hlt2 : (⟨r.val, by omega⟩ : Fin m).castSucc < p.1 := by simp [Fin.lt_def, hr1]
          have hle2 : r.castSucc.val ≤ p.2.succ.val := by simp; omega
          simp only [hle, ↓reduceDIte, hlt1, ↓reduceIte, hle2, hlt2]
          apply congrArg σ.1; apply Fin.ext; simp
        · by_cases hr2 : r.val ≤ p.2.val
          · have hlt1 : ¬ (r.castSucc < p.1.castSucc) := by simp [Fin.lt_def, hr1]
            have hlt2 : ¬ ((⟨r.val, by omega⟩ : Fin m).castSucc < p.1) := by simp [Fin.lt_def, hr1]
            have hle2 : r.succ.val ≤ p.2.succ.val := by simp; omega
            simp only [hr2, ↓reduceDIte, hlt1, ↓reduceIte, hle2, hlt2]
            apply congrArg σ.1; apply Fin.ext; simp
          · have hlt1 : ¬ (r.castSucc < p.1.castSucc) := by simp [Fin.lt_def, hr1]
            have hlt2 : ¬ ((⟨r.val - 1, by omega⟩ : Fin m).castSucc < p.1) := by
              simp only [Fin.lt_def, Fin.val_castSucc]; omega
            have hle2 : ¬ (r.succ.val ≤ p.2.succ.val) := by simp; omega
            simp only [hr2, ↓reduceDIte, hlt1, ↓reduceIte, hle2, hlt2]
            apply congrArg f; apply congrArg σ.1; apply Fin.ext; simp only [Fin.val_succ]; omega
    -- Part 2: k < i corresponds to k' + 1 < j via (i, k) ↦ (k.castSucc, i.succ)
    have hpart2 :
        ∑ p ∈ Finset.univ.filter (fun p => ¬ Q p),
          ((-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ))) •
            Finsupp.single (prismSimp f (face σ p.1) p.2 (fun a b => h _ _)) (1 : ℤ) =
        - ∑ k : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => k.val + 1 < j.val), term k j := by
      have hsig :
          (∑ k : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => k.val + 1 < j.val), term k j) =
          ∑ s ∈ (Finset.univ : Finset (Fin (m + 1))).sigma
            (fun k => Finset.univ.filter (fun j : Fin (m + 2) => k.val + 1 < j.val)), term s.1 s.2 := by
        rw [Finset.sum_sigma]
      rw [hsig, ← Finset.sum_neg_distrib]
      refine Finset.sum_nbij'
        (fun p => ⟨p.2.castSucc, p.1.succ⟩)
        (fun s => if hs : s.2.val - 1 < m + 1 ∧ s.1.val < m then
          (⟨s.2.val - 1, hs.1⟩, ⟨s.1.val, hs.2⟩) else (0, 0))
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, not_le] at hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and,
          Fin.val_castSucc, Fin.val_succ]
        omega
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
        have hcond : s.2.val - 1 < m + 1 ∧ s.1.val < m := ⟨by omega, by omega⟩
        simp only [hcond, and_self, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, Q, not_le]
        omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, not_le] at hp
        have hcond : p.1.succ.val - 1 < m + 1 ∧ p.2.castSucc.val < m := by simp; omega
        simp only [hcond, and_self, ↓reduceDIte]
        ext <;> simp
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
        have hcond : s.2.val - 1 < m + 1 ∧ s.1.val < m := ⟨by omega, by omega⟩
        simp only [hcond, and_self, ↓reduceDIte]
        refine Sigma.ext ?_ (heq_of_eq ?_)
        · ext; simp
        · ext; simp; omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, not_le] at hp
        simp only [term, Fin.val_succ, Fin.val_castSucc, ← neg_smul]
        have hsign : (-1 : ℤ) ^ (p.1.val + p.2.val) = -((-1 : ℤ) ^ (p.2.val + (p.1.val + 1))) := by
          rw [show p.2.val + (p.1.val + 1) = (p.1.val + p.2.val) + 1 by omega, pow_succ]
          ring
        rw [hsign]
        congr 2
        apply Subtype.ext
        funext r
        dsimp only [face, prismSimp, Fin.succAbove]
        by_cases hr1 : r.val ≤ p.2.val
        · have hlt1 : r.castSucc < p.1.succ := by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
          have hlt2 : (⟨r.val, by omega⟩ : Fin m).castSucc < p.1 := by simp only [Fin.lt_def, Fin.val_castSucc]; omega
          have hle2 : r.castSucc.val ≤ p.2.castSucc.val := by simp; omega
          simp only [hr1, ↓reduceDIte, hlt1, ↓reduceIte, hle2, hlt2]
          apply congrArg σ.1; apply Fin.ext; simp
        · by_cases hr2 : r.val ≤ p.1.val
          · have hlt1 : r.castSucc < p.1.succ := by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
            have hlt2 : (⟨r.val - 1, by omega⟩ : Fin m).castSucc < p.1 := by simp only [Fin.lt_def, Fin.val_castSucc]; omega
            have hle2 : ¬ (r.castSucc.val ≤ p.2.castSucc.val) := by simp; omega
            simp only [hr1, ↓reduceDIte, hlt1, ↓reduceIte, hle2, hlt2]
            apply congrArg f; apply congrArg σ.1; apply Fin.ext; simp
          · have hlt1 : ¬ (r.castSucc < p.1.succ) := by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
            have hlt2 : ¬ ((⟨r.val - 1, by omega⟩ : Fin m).castSucc < p.1) := by simp only [Fin.lt_def, Fin.val_castSucc]; omega
            have hle2 : ¬ (r.succ.val ≤ p.2.castSucc.val) := by simp; omega
            simp only [hr1, ↓reduceDIte, hlt1, ↓reduceIte, hle2, hlt2]
            apply congrArg f; apply congrArg σ.1; apply Fin.ext; simp only [Fin.val_succ]; omega
    rw [hpart1, hpart2, sub_eq_add_neg]
  change (∑ k : Fin (m + 1), ∑ j : Fin (m + 2), term k j) + _ = _
  rw [hbd_eq, hdiag, hsecond]
  abel

lemma radial_step {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {n : ℕ} {R : ℝ} (hR : 18 < R)
    (c : Simp K 14 (n + 1) →₀ ℤ) (hc : bd K 14 n c = 0)
    (hball : ∀ σ ∈ c.support, ∀ i, ‖(σ.1 i : EuclideanSpace ℝ (Fin d))‖ ≤ R) :
    ∃ (c' : Simp K 14 (n + 1) →₀ ℤ) (b : Simp K 19 (n + 2) →₀ ℤ),
      bd K 14 n c' = 0 ∧
      bd K 19 (n + 1) b = inclC (by norm_num : (14 : ℝ) ≤ 19) c' -
        inclC (by norm_num : (14 : ℝ) ≤ 19) c ∧
      (∀ τ ∈ c'.support, ∀ j, ‖(τ.1 j : EuclideanSpace ℝ (Fin d))‖ ≤ R - 2) := by
  classical
  let ε : ℝ := 4 / R
  have hR_pos : 0 < R := by linarith
  have hε_pos : 0 < ε := div_pos (by norm_num) hR_pos
  have hε_lt : ε < 1 := by
    rw [div_lt_one hR_pos]
    linarith
  let f : K → K := fun v => snap hcover ((1 - ε) • (v : EuclideanSpace ℝ (Fin d)))
  have hf_norm : ∀ v : K, ‖(v : EuclideanSpace ℝ (Fin d))‖ ≤ R →
      ‖(f v : EuclideanSpace ℝ (Fin d))‖ ≤ R - 3 := by
    intro v hv
    have h1 := dist_snap hcover ((1 - ε) • (v : EuclideanSpace ℝ (Fin d)))
    rw [dist_eq_norm] at h1
    have h2 : ‖(f v : EuclideanSpace ℝ (Fin d))‖ ≤
        ‖(1 - ε) • (v : EuclideanSpace ℝ (Fin d))‖ +
          ‖(1 - ε) • (v : EuclideanSpace ℝ (Fin d)) - (f v : EuclideanSpace ℝ (Fin d))‖ := by
      calc ‖(f v : EuclideanSpace ℝ (Fin d))‖
          = ‖(1 - ε) • (v : EuclideanSpace ℝ (Fin d)) -
              ((1 - ε) • (v : EuclideanSpace ℝ (Fin d)) - (f v : EuclideanSpace ℝ (Fin d)))‖ := by
            abel_nf
        _ ≤ _ := norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg (by linarith)] at h2
    have h3 : (1 - ε) * ‖(v : EuclideanSpace ℝ (Fin d))‖ ≤ (1 - ε) * R :=
      mul_le_mul_of_nonneg_left hv (by linarith)
    have h4 : (1 - ε) * R = R - 4 := by
      simp only [ε]
      field_simp [ne_of_gt hR_pos]
    linarith
  have hf_move : ∀ v : K, ‖(v : EuclideanSpace ℝ (Fin d))‖ ≤ R →
      dist (v : EuclideanSpace ℝ (Fin d)) (f v : EuclideanSpace ℝ (Fin d)) ≤ 5 := by
    intro v hv
    have h1 := dist_snap hcover ((1 - ε) • (v : EuclideanSpace ℝ (Fin d)))
    have h2 : dist (v : EuclideanSpace ℝ (Fin d)) ((1 - ε) • (v : EuclideanSpace ℝ (Fin d))) ≤ 4 := by
      rw [dist_eq_norm]
      have hsub : (v : EuclideanSpace ℝ (Fin d)) - (1 - ε) • (v : EuclideanSpace ℝ (Fin d)) =
          ε • (v : EuclideanSpace ℝ (Fin d)) := by
        rw [sub_smul, one_smul, sub_sub_cancel]
      rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hε_pos)]
      have h3 : ε * ‖(v : EuclideanSpace ℝ (Fin d))‖ ≤ ε * R :=
        mul_le_mul_of_nonneg_left hv (le_of_lt hε_pos)
      have h4 : ε * R = 4 := div_mul_cancel₀ 4 (ne_of_gt hR_pos)
      linarith
    linarith [dist_triangle (v : EuclideanSpace ℝ (Fin d))
      ((1 - ε) • (v : EuclideanSpace ℝ (Fin d))) (f v : EuclideanSpace ℝ (Fin d))]
  have hf_pair : ∀ u v : K, dist (u : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) ≤ 14 →
      dist (f u : EuclideanSpace ℝ (Fin d)) (f v : EuclideanSpace ℝ (Fin d)) ≤ 16 := by
    intro u v huv
    have h1 := dist_snap hcover ((1 - ε) • (u : EuclideanSpace ℝ (Fin d)))
    have h2 := dist_snap hcover ((1 - ε) • (v : EuclideanSpace ℝ (Fin d)))
    have h3 : dist ((1 - ε) • (u : EuclideanSpace ℝ (Fin d)))
        ((1 - ε) • (v : EuclideanSpace ℝ (Fin d))) ≤ 14 := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
      nlinarith [dist_nonneg (x := (u : EuclideanSpace ℝ (Fin d))) (y := (v : EuclideanSpace ℝ (Fin d)))]
    calc dist (f u : EuclideanSpace ℝ (Fin d)) (f v : EuclideanSpace ℝ (Fin d))
        ≤ dist (f u : EuclideanSpace ℝ (Fin d)) ((1 - ε) • (u : EuclideanSpace ℝ (Fin d))) +
            dist ((1 - ε) • (u : EuclideanSpace ℝ (Fin d))) ((1 - ε) • (v : EuclideanSpace ℝ (Fin d))) +
            dist ((1 - ε) • (v : EuclideanSpace ℝ (Fin d))) (f v : EuclideanSpace ℝ (Fin d)) := by
          linarith [dist_triangle (f u : EuclideanSpace ℝ (Fin d))
              ((1 - ε) • (u : EuclideanSpace ℝ (Fin d))) (f v : EuclideanSpace ℝ (Fin d)),
            dist_triangle ((1 - ε) • (u : EuclideanSpace ℝ (Fin d)))
              ((1 - ε) • (v : EuclideanSpace ℝ (Fin d))) (f v : EuclideanSpace ℝ (Fin d))]
      _ ≤ 1 + 14 + 1 := by
          linarith [dist_comm (f u : EuclideanSpace ℝ (Fin d)) ((1 - ε) • (u : EuclideanSpace ℝ (Fin d)))]
      _ = 16 := by norm_num
  have h19 : ∀ (m : ℕ) (σ : Simp K 14 m),
      (∀ i, ‖(σ.1 i : EuclideanSpace ℝ (Fin d))‖ ≤ R) →
      ∀ i j,
        dist (σ.1 i : EuclideanSpace ℝ (Fin d)) (σ.1 j : EuclideanSpace ℝ (Fin d)) ≤ 19 ∧
        dist (σ.1 i : EuclideanSpace ℝ (Fin d)) (f (σ.1 j) : EuclideanSpace ℝ (Fin d)) ≤ 19 ∧
        dist (f (σ.1 i) : EuclideanSpace ℝ (Fin d)) (f (σ.1 j) : EuclideanSpace ℝ (Fin d)) ≤ 19 := by
    intro m σ hσ i j
    refine ⟨(σ.2 i j).trans (by norm_num), ?_, (hf_pair _ _ (σ.2 i j)).trans (by norm_num)⟩
    have hm := hf_move (σ.1 j) (hσ j)
    linarith [dist_triangle (σ.1 i : EuclideanSpace ℝ (Fin d)) (σ.1 j : EuclideanSpace ℝ (Fin d))
      (f (σ.1 j) : EuclideanSpace ℝ (Fin d)), σ.2 i j]
  let pushC : (m : ℕ) → (Simp K 14 m →₀ ℤ) → (Simp K 16 m →₀ ℤ) := fun m g =>
    g.sum (fun σ a => Finsupp.single (pushSimp f σ (fun i j => hf_pair _ _ (σ.2 i j))) a)
  have hpush_bd : bd K 16 n (pushC (n + 1) c) = pushC n (bd K 14 n c) := by
    have hlin : ∀ g : Simp K 14 (n + 1) →₀ ℤ,
        bd K 16 n (pushC (n + 1) g) = pushC n (bd K 14 n g) := by
      intro g
      have hadd : ∀ (m : ℕ) (g₁ g₂ : Simp K 14 m →₀ ℤ),
          pushC m (g₁ + g₂) = pushC m g₁ + pushC m g₂ := by
        intro m g₁ g₂
        simp only [pushC]
        rw [Finsupp.sum_add_index']
        · intro _; simp
        · intro _ _ _; rw [Finsupp.single_add]
      have hzero : ∀ m, pushC m 0 = 0 := fun m => by simp [pushC]
      have hsingle : ∀ (m : ℕ) (σ : Simp K 14 m) (a : ℤ),
          pushC m (Finsupp.single σ a) =
            Finsupp.single (pushSimp f σ (fun i j => hf_pair _ _ (σ.2 i j))) a := by
        intro m σ a; simp [pushC]
      have hsmul : ∀ (m : ℕ) (r : ℤ) (g : Simp K 14 m →₀ ℤ),
          pushC m (r • g) = r • pushC m g := by
        intro m r g
        induction g using Finsupp.induction_linear with
        | zero => simp [hzero]
        | add f₁ f₂ hf₁ hf₂ => rw [smul_add, hadd, hadd, hf₁, hf₂, smul_add]
        | single σ a => rw [Finsupp.smul_single, hsingle, hsingle, Finsupp.smul_single]
      have hsum : ∀ {ι : Type} (m : ℕ) (s : Finset ι) (F : ι → Simp K 14 m →₀ ℤ),
          pushC m (∑ i ∈ s, F i) = ∑ i ∈ s, pushC m (F i) := by
        intro ι m s F
        induction s using Finset.induction with
        | empty => simp [hzero]
        | insert a s has ih => rw [Finset.sum_insert has, hadd, ih, Finset.sum_insert has]
      induction g using Finsupp.induction_linear with
      | zero => simp [hzero, bd_zero]
      | add g₁ g₂ hg₁ hg₂ => rw [hadd, bd_add, bd_add, hadd, hg₁, hg₂]
      | single σ a =>
        rw [hsingle, bd_single, bd_single, hsmul, hsum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsmul, hsingle]
        rfl
    exact hlin c
  let c₁ : Simp K 16 (n + 1) →₀ ℤ := pushC (n + 1) c
  have hc₁ : bd K 16 n c₁ = 0 := by rw [hpush_bd, hc]; simp [pushC]
  -- Prism chain b₁ in Simp K 19 (n + 2)
  let prismC : (m : ℕ) → (Simp K 14 m →₀ ℤ) → (Simp K 19 (m + 1) →₀ ℤ) := fun m g =>
    g.sum (fun σ a =>
      if hσ : ∀ i, ‖(σ.1 i : EuclideanSpace ℝ (Fin d))‖ ≤ R then
        a • ∑ k : Fin (m + 1), ((-1 : ℤ) ^ (k : ℕ)) •
          Finsupp.single (prismSimp f σ k (h19 m σ hσ)) 1
      else 0)
  have hprism_add : ∀ (m : ℕ) (g₁ g₂ : Simp K 14 m →₀ ℤ),
      prismC m (g₁ + g₂) = prismC m g₁ + prismC m g₂ := by
    intro m g₁ g₂
    simp only [prismC]
    rw [Finsupp.sum_add_index']
    · intro _; split_ifs <;> simp
    · intro _ _ _; split_ifs <;> simp [add_smul]
  have hprism_zero : ∀ m, prismC m 0 = 0 := fun m => by simp [prismC]
  have hprism_smul : ∀ (m : ℕ) (r : ℤ) (g : Simp K 14 m →₀ ℤ),
      prismC m (r • g) = r • prismC m g := by
    intro m r g
    induction g using Finsupp.induction_linear with
    | zero => simp [hprism_zero]
    | add g₁ g₂ hg₁ hg₂ => rw [smul_add, hprism_add, hprism_add, hg₁, hg₂, smul_add]
    | single σ a =>
      simp only [prismC, Finsupp.smul_single, smul_eq_mul]
      rw [Finsupp.sum_single_index (by split_ifs <;> simp),
        Finsupp.sum_single_index (by split_ifs <;> simp)]
      split_ifs
      · rw [mul_smul]
      · simp
  have hprism_sum : ∀ {ι : Type} (m : ℕ) (s : Finset ι) (F : ι → Simp K 14 m →₀ ℤ),
      prismC m (∑ i ∈ s, F i) = ∑ i ∈ s, prismC m (F i) := by
    intro ι m s F
    induction s using Finset.induction with
    | empty => simp [hprism_zero]
    | insert a s has ih => rw [Finset.sum_insert has, hprism_add, ih, Finset.sum_insert has]
  have hbd_prism : bd K 19 (n + 1) (prismC (n + 1) c) =
      inclC (by norm_num : (16 : ℝ) ≤ 19) c₁ - inclC (by norm_num : (14 : ℝ) ≤ 19) c := by
    have hdecomp : c = ∑ σ ∈ c.support, Finsupp.single σ (c σ) := (Finsupp.sum_single c).symm
    have h0 : prismC n (bd K 14 n c) = 0 := by rw [hc, hprism_zero]
    rw [← add_zero (bd K 19 (n + 1) (prismC (n + 1) c)), ← h0]
    conv_lhs => rw [hdecomp]
    conv_rhs =>
      arg 1; simp only [c₁, pushC]; rw [Finsupp.sum]
    conv_rhs => arg 2; rw [hdecomp]
    rw [hprism_sum, bd_sum, bd_sum, hprism_sum, ← Finset.sum_add_distrib,
      inclC_sum, inclC_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hσR := hball σ hσ
    have h1 : prismC (n + 1) (Finsupp.single σ (c σ)) =
        c σ • ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) •
          Finsupp.single (prismSimp f σ k (h19 (n + 1) σ hσR)) 1 := by
      simp [prismC, hσR]
    have h2 : prismC n (bd K 14 n (Finsupp.single σ (c σ))) =
        c σ • ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          (∑ k : Fin (n + 1), ((-1 : ℤ) ^ (k : ℕ)) •
            Finsupp.single (prismSimp f (face σ i) k (fun a b => h19 (n + 1) σ hσR _ _)) 1) := by
      rw [bd_single, hprism_smul, hprism_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hprism_smul]
      have hfiR : ∀ k, ‖((face σ i).1 k : EuclideanSpace ℝ (Fin d))‖ ≤ R := fun k => hσR _
      simp [prismC, hfiR]
    rw [h1, h2, bd_smul, ← smul_add, bd_prism_single (by norm_num : (14 : ℝ) ≤ 19) f σ (h19 (n + 1) σ hσR)]
    rw [smul_sub, inclC_single, inclC_single, Finsupp.smul_single, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    rfl
  -- Now subdivide c₁ from scale 16 to scale 14!
  have h16_step : (16 : ℝ) / Real.sqrt 2 + 2 ≤ 14 := by
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hsq : (16 : ℝ) ≤ 12 * Real.sqrt 2 := by
      have : (16 : ℝ) ^ 2 ≤ (12 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      nlinarith
    have hdiv : (16 : ℝ) / Real.sqrt 2 ≤ 12 := (div_le_iff₀ hpos).2 hsq
    linarith
  rcases subdiv_homologous hcover (by norm_num : (0 : ℝ) ≤ 16) h16_step
    (by norm_num : (14 : ℝ) ≤ 16) c₁ hc₁ with ⟨c', b₂, hc', hb₂, hball'⟩
  refine ⟨c', inclC (by norm_num : (16 : ℝ) ≤ 19) b₂ + prismC (n + 1) c, hc', ?_, ?_⟩
  · rw [bd_add, bd_inclC, hb₂, inclC_sub, inclC_comp, hbd_prism]
    abel
  · have hc₁_ball : ∀ σ ∈ c₁.support, ∀ i, ‖(σ.1 i : EuclideanSpace ℝ (Fin d))‖ ≤ R - 3 := by
      intro σ hσ i
      simp only [c₁, pushC] at hσ
      rw [Finsupp.sum] at hσ
      rcases exists_mem_support_of_mem_support_sum hσ with ⟨ρ, hρ, hσ'⟩
      have hEq := Finset.mem_singleton.1 (Finsupp.support_single_subset hσ')
      subst hEq
      exact hf_norm (ρ.1 i) (hball ρ hρ i)
    intro τ hτ j
    have h := hball' (R - 3) hc₁_ball τ hτ j
    linarith

lemma deg_succ_14_boundary {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    {n : ℕ} :
    ∀ (N : ℕ) (c : Simp K 14 (n + 1) →₀ ℤ),
      bd K 14 n c = 0 →
      (∀ σ ∈ c.support, ∀ i, ‖(σ.1 i : EuclideanSpace ℝ (Fin d))‖ ≤ N) →
      ∃ b : Simp K 19 (n + 2) →₀ ℤ,
        bd K 19 (n + 1) b = inclC (by norm_num : (14 : ℝ) ≤ 19) c := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro c hc hball
    by_cases hN : N ≤ 18
    · let p : K := snap hcover 0
      have hp : ‖(p : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
        simpa [dist_zero_left] using dist_snap hcover 0
      refine ⟨cone p (inclC (by norm_num : (14 : ℝ) ≤ 19) c), ?_⟩
      rw [bd_cone_succ]
      · rw [bd_inclC, hc, inclC_zero, cone_zero, sub_zero]
      · intro τ hτ i
        rcases inclC_support_subset (by norm_num : (14 : ℝ) ≤ 19) c hτ with ⟨σ, hσ, rfl⟩
        have hσi : ‖(σ.1 i : EuclideanSpace ℝ (Fin d))‖ ≤ 18 :=
          (hball σ hσ i).trans (by exact_mod_cast hN)
        calc dist (p : EuclideanSpace ℝ (Fin d)) (σ.1 i : EuclideanSpace ℝ (Fin d))
            ≤ ‖(p : EuclideanSpace ℝ (Fin d))‖ + ‖(σ.1 i : EuclideanSpace ℝ (Fin d))‖ := by
              rw [dist_eq_norm]
              exact norm_sub_le _ _
          _ ≤ 1 + 18 := by linarith
          _ = 19 := by norm_num
    · have hR : (18 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hN)
      rcases radial_step hcover hR c hc hball with ⟨c', b₁, hc', hb₁, hball'⟩
      have hlt : N - 2 < N := by omega
      have hcast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      rcases ih (N - 2) hlt c' hc' (fun τ hτ j => by rw [hcast]; exact hball' τ hτ j) with ⟨b₂, hb₂⟩
      refine ⟨b₂ - b₁, ?_⟩
      rw [bd_sub, hb₂, hb₁]
      abel

end OMA.P_mo_338386

theorem OMA.solution : type_of% @OMA.S_mo_338386.main := by
  intro d K _ _ hcover _
  refine ⟨20, fun δ hδ => ⟨?_, ?_⟩⟩
  · intro c hc
    exact OMA.P_mo_338386.deg0_acyclic hcover (by linarith) c hc
  · intro n c hc
    have h14 : (14 : ℝ) ≤ δ := by linarith
    let m : ℕ := Nat.ceil (δ - 14)
    have hm : δ ≤ 14 + m := by
      have := Nat.le_ceil (δ - 14)
      linarith
    rcases OMA.P_mo_338386.reduce_scale_to_14 hcover m δ h14 hm c hc with ⟨c₁, b₁, hc₁, hb₁⟩
    classical
    let S : Finset ℝ := c₁.support.biUnion (fun σ =>
      Finset.univ.image (fun i => ‖(σ.1 i : EuclideanSpace ℝ (Fin d))‖))
    let R : ℝ := if hS : S.Nonempty then S.max' hS else 0
    let N : ℕ := Nat.ceil R
    have hball : ∀ σ ∈ c₁.support, ∀ i, ‖(σ.1 i : EuclideanSpace ℝ (Fin d))‖ ≤ N := by
      intro σ hσ i
      have hmem : ‖(σ.1 i : EuclideanSpace ℝ (Fin d))‖ ∈ S :=
        Finset.mem_biUnion.2 ⟨σ, hσ, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
      have hS : S.Nonempty := ⟨_, hmem⟩
      have hleR : ‖(σ.1 i : EuclideanSpace ℝ (Fin d))‖ ≤ R := by
        simp only [R, hS, ↓reduceDIte]
        exact Finset.le_max' S _ hmem
      exact hleR.trans (Nat.le_ceil R)
    rcases OMA.P_mo_338386.deg_succ_14_boundary hcover N c₁ hc₁ hball with ⟨b₂, hb₂⟩
    have h19 : (19 : ℝ) ≤ δ := by linarith
    refine ⟨OMA.P_mo_338386.inclC h19 b₂ - b₁, ?_⟩
    rw [OMA.P_mo_338386.bd_sub, OMA.P_mo_338386.bd_inclC, hb₂,
      OMA.P_mo_338386.inclC_comp, hb₁]
    abel
