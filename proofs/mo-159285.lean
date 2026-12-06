import OMAStatements.S_mo_159285

open OMA.S_mo_159285 Set MeasureTheory BigOperators Filter Topology
open scoped Interval

namespace OMA.P_mo_159285

lemma affineProductForm_holds (n : ℕ) : AffineProductForm n := by
  intro a b c d i j t
  dsimp [affineFactors]
  ring

lemma geometricProductForm_holds (n : ℕ) : GeometricProductForm n := by
  intro a b c d hb hd i j t
  dsimp [geometricFactors]
  rw [Real.rpow_def_of_pos (hb j), Real.rpow_def_of_pos (hd i j)]
  have h1 :
      a j * Real.exp (Real.log (b j) * (t - left j)) *
        (c i j * Real.exp (Real.log (d i j) * (t - left i - left j))) =
      a j * c i j *
        (Real.exp (Real.log (b j) * (t - left j)) *
          Real.exp (Real.log (d i j) * (t - left i - left j))) := by
    ring
  rw [h1, ← Real.exp_add, mul_assoc (a j * c i j), ← Real.exp_add]
  congr 2
  ring

lemma left_le_right {n : ℕ} (i : Fin n) : left i ≤ right i := by
  dsimp [left, right]
  linarith

lemma cell_subset_Icc {n : ℕ} (i : Fin n) : cell i ⊆ Icc (0 : ℝ) n := by
  intro t ht
  dsimp [cell, left, right] at ht
  refine ⟨by linarith [ht.1, Nat.cast_nonneg (α := ℝ) i.val], ?_⟩
  have hle : (i.val + 1 : ℕ) ≤ n := i.isLt
  have hle' : ((i.val : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hle
  linarith [ht.2]

lemma mem_Icc_exists_cell {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) n) :
    ∃ j : Fin n, t ∈ cell j := by
  by_cases htop : t = (n : ℝ)
  · refine ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ?_⟩
    dsimp [cell, left, right]
    have h1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
      ring
    exact ⟨by linarith, by linarith⟩
  · have hlt : t < (n : ℝ) := lt_of_le_of_ne ht.2 htop
    have hfl : Nat.floor t < n := (Nat.floor_lt ht.1).2 hlt
    refine ⟨⟨Nat.floor t, hfl⟩, ?_⟩
    dsimp [cell, left, right]
    exact ⟨Nat.floor_le ht.1, (Nat.lt_floor_add_one t).le⟩

lemma le_of_lt_cell {n : ℕ} {i j : Fin n} (hij : i < j) {s t : ℝ}
    (hs : s ∈ cell i) (ht : t ∈ cell j) : s ≤ t := by
  dsimp [cell, left, right] at hs ht
  have h1 : (i.val + 1 : ℕ) ≤ j.val := hij
  have h2 : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast h1
  linarith [hs.2, ht.1]

lemma integral_nat_eq_sum_aux :
    ∀ (m : ℕ) (g : ℝ → ℝ),
      (∀ i : Fin m, IntervalIntegrable g volume (left i) (right i)) →
      IntervalIntegrable g volume (0 : ℝ) (m : ℝ) ∧
        (∫ s in (0 : ℝ)..(m : ℝ), g s) = ∑ i : Fin m, ∫ s in left i..right i, g s
  | 0, g, _ => by
      simp [IntervalIntegrable.refl]
  | m + 1, g, hg => by
      have hg_prev : ∀ i : Fin m, IntervalIntegrable g volume (left i) (right i) := by
        intro i
        simpa [left, right] using hg i.castSucc
      have ih := integral_nat_eq_sum_aux m g hg_prev
      have hlast : IntervalIntegrable g volume (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
        simpa [left, right, Nat.cast_add, Nat.cast_one] using hg (Fin.last m)
      refine ⟨ih.1.trans hlast, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hlast, ih.2,
        Fin.sum_univ_castSucc]
      congr 1
      simpa [left, right, Nat.cast_add, Nat.cast_one]

lemma integral_nat_eq_sum {n : ℕ} (g : ℝ → ℝ)
    (hg : ∀ i : Fin n, IntervalIntegrable g volume (left i) (right i)) :
    (∫ s in (0 : ℝ)..(n : ℝ), g s) = ∑ i : Fin n, ∫ s in left i..right i, g s :=
  (integral_nat_eq_sum_aux n g hg).2

lemma continuousOn_union_of_isClosed {f : ℝ → ℝ} {s t : Set ℝ}
    (hs : IsClosed s) (ht : IsClosed t)
    (hfs : ContinuousOn f s) (hft : ContinuousOn f t) :
    ContinuousOn f (s ∪ t) := by
  intro x hx
  by_cases hxs : x ∈ s
  · by_cases hxt : x ∈ t
    · rw [ContinuousWithinAt, nhdsWithin_union]
      exact Tendsto.sup (hfs x hxs) (hft x hxt)
    · have hmem : tᶜ ∈ 𝓝 x := ht.isOpen_compl.mem_nhds hxt
      have heq : 𝓝[s ∪ t] x = 𝓝[s] x := by
        refine le_antisymm ?_ (nhdsWithin_mono x subset_union_left)
        rw [nhdsWithin_union]
        refine sup_le le_rfl ?_
        have hbot : 𝓝[t] x = ⊥ :=
          Filter.inf_eq_bot_iff.2 ⟨tᶜ, hmem, t, Filter.mem_principal_self t, compl_inter_self t⟩
        rw [hbot]
        exact bot_le
      rw [ContinuousWithinAt, heq]
      exact hfs x hxs
  · have hxt : x ∈ t := hx.resolve_left hxs
    have hmem : sᶜ ∈ 𝓝 x := hs.isOpen_compl.mem_nhds hxs
    have heq : 𝓝[s ∪ t] x = 𝓝[t] x := by
      refine le_antisymm ?_ (nhdsWithin_mono x subset_union_right)
      rw [nhdsWithin_union]
      refine sup_le ?_ le_rfl
      have hbot : 𝓝[s] x = ⊥ :=
        Filter.inf_eq_bot_iff.2 ⟨sᶜ, hmem, s, Filter.mem_principal_self s, compl_inter_self s⟩
      rw [hbot]
      exact bot_le
    rw [ContinuousWithinAt, heq]
    exact hft x hxt

lemma continuousOn_Icc_of_cells :
    ∀ (m : ℕ) (f : ℝ → ℝ),
      (∀ i : Fin m, ContinuousOn f (cell i)) →
      ContinuousOn f (Icc (0 : ℝ) m)
  | 0, f, _ => by
      have h0 : Icc (0 : ℝ) (0 : ℕ) = {0} := by simp
      rw [h0]
      exact continuousOn_singleton f 0
  | m + 1, f, hf => by
      have hprev : ContinuousOn f (Icc (0 : ℝ) m) :=
        continuousOn_Icc_of_cells m f (fun i => by simpa [cell, left, right] using hf i.castSucc)
      have hlast : ContinuousOn f (Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
        simpa [cell, left, right, Nat.cast_add, Nat.cast_one] using hf (Fin.last m)
      have hunion : Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) =
          Icc (0 : ℝ) (m : ℝ) ∪ Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
        ext x
        constructor
        · intro hx
          rcases le_total x (m : ℝ) with hxm | hmx
          · exact Or.inl ⟨hx.1, hxm⟩
          · exact Or.inr ⟨hmx, hx.2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · refine ⟨h1, le_trans h2 ?_⟩
            norm_cast
            omega
          · exact ⟨le_trans (Nat.cast_nonneg m) h1, h2⟩
      rw [hunion]
      exact continuousOn_union_of_isClosed isClosed_Icc isClosed_Icc hprev hlast

lemma integral_eq_sub_of_hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E} {a b c d : ℝ}
    (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b)
    (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hint : IntervalIntegrable f' volume c d) :
    (∫ t in c..d, f' t) = f d - f c := by
  have hcont : ContinuousOn f (Icc c d) :=
    ContinuousOn.mono (fun t ht => (hderiv t ht).continuousWithinAt) hsub
  have hd : ∀ t ∈ Ioo c d, HasDerivAt f (f' t) t := by
    intro t ht
    have hmem : Icc c d ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hmem' : Icc a b ∈ 𝓝 t := mem_of_superset hmem hsub
    exact (hderiv t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt hmem'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd hcont hd hint

lemma integral_hasDerivWithinAt_right_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} {a b c t : ℝ}
    (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) (hg : ContinuousOn g (Icc a b)) :
    HasDerivWithinAt (fun u => ∫ s in c..u, g s) (g t) (Icc a b) t := by
  haveI : Fact (t ∈ Icc a b) := ⟨ht⟩
  have hint : IntervalIntegrable g volume c t :=
    (hg.mono (Set.uIcc_subset_Icc hc ht)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivWithinAt_right hint
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)

lemma integral_hasDerivWithinAt_left_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} {a b c t : ℝ}
    (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) (hg : ContinuousOn g (Icc a b)) :
    HasDerivWithinAt (fun u => ∫ s in u..c, g s) (-(g t)) (Icc a b) t := by
  have h1 := (integral_hasDerivWithinAt_right_Icc hc ht hg).neg
  refine h1.congr (fun u _ => ?_) ?_
  · exact intervalIntegral.integral_symm c u
  · exact intervalIntegral.integral_symm c t

lemma fredholm_cell_integral {n : ℕ} (F : Factors n) (K : ℝ → ℝ → ℝ)
    (hK : KernelOnBlocks F K) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) n))
    (p q : Fin n → ℝ → ℝ)
    (hp : ∀ i, ∀ t ∈ cell i, p i t = ∫ s in left i..t, s * (F.a i s * f s))
    (hq : ∀ i, ∀ t ∈ cell i, q i t = ∫ s in t..right i, F.a i s * f s)
    (j : Fin n) {t : ℝ} (ht : t ∈ cell j) :
    (∫ s in (0 : ℝ)..(n : ℝ), K s t * f s) =
      ∑ i : Fin n, blockValue p q i j t * F.b i j t := by
  have hfi : ∀ i : Fin n, ContinuousOn f (cell i) :=
    fun i => hf.mono (cell_subset_Icc i)
  have hKint : ∀ i : Fin n, IntervalIntegrable (fun s => K s t * f s) volume (left i) (right i) := by
    intro i
    have hcont : ContinuousOn (fun s => min s t * F.a i s * F.b i j t * f s) (cell i) := by
      have h1 : ContinuousOn (fun s : ℝ => min s t) (cell i) :=
        (continuous_id.min continuous_const).continuousOn
      exact ((h1.mul (F.continuousA i).continuousOn).mul continuousOn_const).mul (hfi i)
    have heq : EqOn (fun s => K s t * f s) (fun s => min s t * F.a i s * F.b i j t * f s) (cell i) := by
      intro s hs
      dsimp only
      rw [hK i j s hs t ht]
    have hcont' : ContinuousOn (fun s => K s t * f s) (cell i) := hcont.congr heq
    exact hcont'.intervalIntegrable_of_Icc (left_le_right i)
  rw [integral_nat_eq_sum _ hKint]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hcongr_cell : ∀ g : ℝ → ℝ,
      (∀ s ∈ cell i, K s t * f s = g s) →
      (∫ s in left i..right i, K s t * f s) = ∫ s in left i..right i, g s := by
    intro g hg
    refine intervalIntegral.integral_congr ?_
    intro s hs
    rw [uIcc_of_le (left_le_right i)] at hs
    exact hg s hs
  by_cases hij : i < j
  · simp only [blockValue, hij, ↓reduceIte]
    rw [hp i (right i) ⟨left_le_right i, le_rfl⟩]
    rw [hcongr_cell (fun s => (s * (F.a i s * f s)) * F.b i j t) (fun s hs => by
      rw [hK i j s hs t ht, min_eq_left (le_of_lt_cell hij hs ht)]
      ring)]
    rw [intervalIntegral.integral_mul_const]
  · by_cases hji : j < i
    · simp only [blockValue, hij, hji, ↓reduceIte]
      rw [hq i (left i) ⟨le_rfl, left_le_right i⟩]
      rw [hcongr_cell (fun s => (t * F.b i j t) * (F.a i s * f s)) (fun s hs => by
        rw [hK i j s hs t ht, min_eq_right (le_of_lt_cell hji ht hs)]
        ring)]
      rw [intervalIntegral.integral_const_mul]
      ring
    · have heqij : i = j := le_antisymm (not_lt.1 hji) (not_lt.1 hij)
      subst heqij
      simp only [blockValue, lt_irrefl, ↓reduceIte]
      have h1int : IntervalIntegrable (fun s => K s t * f s) volume (left i) t :=
        (hKint i).mono_set (by
          rw [uIcc_of_le ht.1, uIcc_of_le (left_le_right i)]
          exact Icc_subset_Icc le_rfl ht.2)
      have h2int : IntervalIntegrable (fun s => K s t * f s) volume t (right i) :=
        (hKint i).mono_set (by
          rw [uIcc_of_le ht.2, uIcc_of_le (left_le_right i)]
          exact Icc_subset_Icc ht.1 le_rfl)
      rw [← intervalIntegral.integral_add_adjacent_intervals h1int h2int]
      have hleft : (∫ s in left i..t, K s t * f s) = p i t * F.b i i t := by
        rw [hp i t ht, ← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr ?_
        intro s hs
        rw [uIcc_of_le ht.1] at hs
        have hsc : s ∈ cell i := ⟨hs.1, le_trans hs.2 ht.2⟩
        dsimp only
        rw [hK i i s hsc t ht, min_eq_left hs.2]
        ring
      have hright : (∫ s in t..right i, K s t * f s) = t * q i t * F.b i i t := by
        rw [hq i t ht]
        have hrw : t * (∫ s in t..right i, F.a i s * f s) * F.b i i t =
            (t * F.b i i t) * ∫ s in t..right i, F.a i s * f s := by ring
        rw [hrw, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr ?_
        intro s hs
        rw [uIcc_of_le ht.2] at hs
        have hsc : s ∈ cell i := ⟨le_trans ht.1 hs.1, hs.2⟩
        dsimp only
        rw [hK i i s hsc t ht, min_eq_right hs.1]
        ring
      rw [hleft, hright]
      ring

lemma fredholm_iff_differentialSystem {n : ℕ} (hn : 0 < n) (F : Factors n) (K : ℝ → ℝ → ℝ)
    (hK : KernelOnBlocks F K) (lam : ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (0 : ℝ) n)) :
    Fredholm n K lam f ↔ DifferentialSystem F lam f := by
  have hcont_p : ∀ i : Fin n, ContinuousOn (fun s => s * (F.a i s * f s)) (cell i) :=
    fun i => continuousOn_id.mul ((F.continuousA i).continuousOn.mul (hf.mono (cell_subset_Icc i)))
  have hcont_q : ∀ i : Fin n, ContinuousOn (fun s => F.a i s * f s) (cell i) :=
    fun i => (F.continuousA i).continuousOn.mul (hf.mono (cell_subset_Icc i))
  constructor
  · intro hF
    refine ⟨fun i t => ∫ s in left i..t, s * (F.a i s * f s),
      fun i t => ∫ s in t..right i, F.a i s * f s, ?_, ?_⟩
    · intro i
      exact ⟨intervalIntegral.integral_same, intervalIntegral.integral_same⟩
    · intro j t ht
      refine ⟨?_, ?_, ?_⟩
      · exact integral_hasDerivWithinAt_right_Icc ⟨le_rfl, left_le_right j⟩ ht (hcont_p j)
      · exact integral_hasDerivWithinAt_left_Icc ⟨left_le_right j, le_rfl⟩ ht (hcont_q j)
      · rw [← fredholm_cell_integral F K hK f hf _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl) j ht]
        exact hF t (cell_subset_Icc j ht)
  · rintro ⟨p, q, hbc, hode⟩ t ht
    obtain ⟨j, hj⟩ := mem_Icc_exists_cell hn ht
    have hp_eq : ∀ i, ∀ s ∈ cell i, p i s = ∫ r in left i..s, r * (F.a i r * f r) := by
      intro i s hs
      have hint : IntervalIntegrable (fun r => r * (F.a i r * f r)) volume (left i) s :=
        ((hcont_p i).mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
      have heq := integral_eq_sub_of_hasDerivWithinAt_Icc hs.1 (Icc_subset_Icc le_rfl hs.2)
        (fun r hr => (hode i r hr).1) hint
      rw [heq, (hbc i).1, sub_zero]
    have hq_eq : ∀ i, ∀ s ∈ cell i, q i s = ∫ r in s..right i, F.a i r * f r := by
      intro i s hs
      have hint : IntervalIntegrable (fun r => -(F.a i r * f r)) volume s (right i) :=
        (((hcont_q i).neg).mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc hs.2
      have heq := integral_eq_sub_of_hasDerivWithinAt_Icc hs.2 (Icc_subset_Icc hs.1 le_rfl)
        (fun r hr => (hode i r hr).2.1) hint
      rw [intervalIntegral.integral_neg, (hbc i).2, zero_sub] at heq
      linarith
    rw [fredholm_cell_integral F K hK f hf p q hp_eq hq_eq j hj]
    exact (hode j t hj).2.2

lemma continuous_momentCoeff {n : ℕ} (i j : Fin n) :
    Continuous (momentCoeff i j) := by
  unfold momentCoeff
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    exact continuous_const
  · by_cases hji : j < i
    · simp only [hij, hji, ↓reduceIte]
      exact continuous_id.smul continuous_const
    · simp only [hij, hji, ↓reduceIte]
      have h1 : Continuous (fun t : ℝ =>
          ContinuousLinearMap.fst ℝ ℝ ℝ + t • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact (ContinuousLinearMap.compL ℝ (State n) (ℝ × ℝ) ℝ).flip
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Endpoints n)) |>.continuous.comp h1

lemma continuous_weightCoeff {n : ℕ} (F : Factors n) (lam : ℝ) (j : Fin n) :
    Continuous (weightCoeff F lam j) := by
  unfold weightCoeff
  have hsum : Continuous (fun t : ℝ => ∑ i : Fin n, F.b i j t • momentCoeff i j t) :=
    continuous_finset_sum _ (fun i _ => (F.continuousB i j).smul (continuous_momentCoeff i j))
  exact ((F.continuousA j).div_const lam).smul hsum

lemma continuous_field {n : ℕ} (F : Factors n) (lam : ℝ) (j : Fin n) :
    Continuous (field F lam j) := by
  unfold field
  have hL := continuous_weightCoeff F lam j
  have h1 : Continuous (fun t : ℝ => t • weightCoeff F lam j t) := continuous_id.smul hL
  have h2 : Continuous (fun t : ℝ => -(weightCoeff F lam j t)) := hL.neg
  have hprod1 : Continuous (fun t : ℝ =>
      (t • weightCoeff F lam j t).prod (-(weightCoeff F lam j t))) := by
    let f1 : ℝ → (State n →L[ℝ] ℝ) × (State n →L[ℝ] ℝ) := fun t =>
      (t • weightCoeff F lam j t, -(weightCoeff F lam j t))
    have hf1 : Continuous f1 := h1.prodMk h2
    have hmap : Continuous (fun p : (State n →L[ℝ] ℝ) × (State n →L[ℝ] ℝ) => p.1.prod p.2) :=
      (ContinuousLinearMap.prodₗᵢ ℝ (E := State n) (F := ℝ) (G := ℝ)).continuous
    exact hmap.comp hf1
  have hmap2 : Continuous (fun p : (State n →L[ℝ] ℝ × ℝ) × (State n →L[ℝ] Endpoints n) =>
      p.1.prod p.2) :=
    (ContinuousLinearMap.prodₗᵢ ℝ (E := State n) (F := ℝ × ℝ) (G := Endpoints n)).continuous
  exact hmap2.comp (hprod1.prodMk continuous_const)

lemma exists_field_bound {n : ℕ} (F : Factors n) (lam : ℝ) (j : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ cell j, ‖field F lam j t‖ ≤ C := by
  have hne : (cell j).Nonempty := ⟨left j, ⟨le_rfl, left_le_right j⟩⟩
  have hcont : ContinuousOn (fun t => ‖field F lam j t‖) (cell j) :=
    (continuous_field F lam j).norm.continuousOn
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  refine ⟨‖field F lam j t₀‖, norm_nonneg _, fun t ht => hmax ht⟩

lemma continuousOn_term {n : ℕ} (F : Factors n) (lam : ℝ) (j : Fin n) (x : Endpoints n) :
    ∀ m : ℕ, ContinuousOn (term (field F lam j) (left j) (initial j x) m) (cell j)
  | 0 => continuousOn_const
  | m + 1 => by
      have hm := continuousOn_term F lam j x m
      have hfg : ContinuousOn
          (fun s => field F lam j s (term (field F lam j) (left j) (initial j x) m s))
          (cell j) :=
        ((continuous_field F lam j).continuousOn).clm_apply hm
      intro t ht
      have hderiv := integral_hasDerivWithinAt_right_Icc ⟨le_rfl, left_le_right j⟩ ht hfg
      exact hderiv.continuousWithinAt

lemma term_norm_bound {n : ℕ} (F : Factors n) (lam : ℝ) (j : Fin n)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t ∈ cell j, ‖field F lam j t‖ ≤ C)
    (x : Endpoints n) :
    ∀ m : ℕ, ∀ t ∈ cell j,
      ‖term (field F lam j) (left j) (initial j x) m t‖ ≤
        ‖initial j x‖ * (C * (t - left j)) ^ m / (m.factorial : ℝ)
  | 0, t, _ => by
      simp [term]
  | m + 1, t, ht => by
      have hle : left j ≤ t := ht.1
      have hih := term_norm_bound F lam j hC0 hC x m
      have hbound_int :
          IntervalIntegrable
            (fun s => C * (‖initial j x‖ * (C * (s - left j)) ^ m / (m.factorial : ℝ)))
            volume (left j) t :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have h1 :
          ‖∫ s in left j..t,
              field F lam j s (term (field F lam j) (left j) (initial j x) m s)‖ ≤
          ∫ s in left j..t,
              C * (‖initial j x‖ * (C * (s - left j)) ^ m / (m.factorial : ℝ)) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hle ?_ hbound_int
        filter_upwards with s hs
        have hsc : s ∈ cell j := ⟨hs.1.le, le_trans hs.2 ht.2⟩
        calc
          ‖field F lam j s (term (field F lam j) (left j) (initial j x) m s)‖
              ≤ ‖field F lam j s‖ * ‖term (field F lam j) (left j) (initial j x) m s‖ :=
                ContinuousLinearMap.le_opNorm _ _
          _ ≤ C * (‖initial j x‖ * (C * (s - left j)) ^ m / (m.factorial : ℝ)) :=
                mul_le_mul (hC s hsc) (hih s hsc) (norm_nonneg _) hC0
      have hpow :
          (∫ s in left j..t, (s - left j) ^ m) = (t - left j) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
        rw [intervalIntegral.integral_comp_sub_right (fun u => u ^ m) (left j),
          sub_self, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
        push_cast
        rfl
      have hcalc :
          (∫ s in left j..t,
              C * (‖initial j x‖ * (C * (s - left j)) ^ m / (m.factorial : ℝ))) =
          ‖initial j x‖ * (C * (t - left j)) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        have hrw :
            (fun s => C * (‖initial j x‖ * (C * (s - left j)) ^ m / (m.factorial : ℝ))) =
            (fun s => (‖initial j x‖ * C ^ (m + 1) / (m.factorial : ℝ)) * (s - left j) ^ m) := by
          ext s
          rw [mul_pow, pow_succ]
          ring
        rw [hrw, intervalIntegral.integral_const_mul, hpow, Nat.factorial_succ, Nat.cast_mul,
          mul_pow]
        field_simp
      exact h1.trans_eq hcalc

lemma term_norm_bound_const {n : ℕ} (F : Factors n) (lam : ℝ) (j : Fin n)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t ∈ cell j, ‖field F lam j t‖ ≤ C)
    (x : Endpoints n) (m : ℕ) {t : ℝ} (ht : t ∈ cell j) :
    ‖term (field F lam j) (left j) (initial j x) m t‖ ≤
      ‖initial j x‖ * C ^ m / (m.factorial : ℝ) := by
  have h1 := term_norm_bound F lam j hC0 hC x m t ht
  have hsub : 0 ≤ t - left j := sub_nonneg.2 ht.1
  have hsub1 : t - left j ≤ 1 := by
    dsimp [cell, left, right] at ht ⊢
    linarith [ht.2]
  have hpow : (C * (t - left j)) ^ m ≤ C ^ m := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (pow_nonneg hC0 m) (pow_le_one₀ hsub hsub1)
  have h2 :
      ‖initial j x‖ * (C * (t - left j)) ^ m / (m.factorial : ℝ) ≤
        ‖initial j x‖ * C ^ m / (m.factorial : ℝ) := by
    gcongr
  exact h1.trans h2

lemma summable_term {n : ℕ} (F : Factors n) (lam : ℝ) (j : Fin n)
    (x : Endpoints n) {t : ℝ} (ht : t ∈ cell j) :
    Summable (fun m => term (field F lam j) (left j) (initial j x) m t) := by
  obtain ⟨C, hC0, hC⟩ := exists_field_bound F lam j
  have hsum : Summable (fun m => ‖initial j x‖ * (C ^ m / (m.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial C).mul_left ‖initial j x‖
  refine Summable.of_norm_bounded (g := fun m => ‖initial j x‖ * (C ^ m / (m.factorial : ℝ))) hsum ?_
  intro m
  simpa [mul_div_assoc] using term_norm_bound_const F lam j hC0 hC x m ht

lemma hasSum_term_flow {n : ℕ} (F : Factors n) (lam : ℝ) (j : Fin n)
    (x : Endpoints n) {t : ℝ} (ht : t ∈ cell j) :
    HasSum (fun m => term (field F lam j) (left j) (initial j x) m t) (flow F lam j x t) :=
  (summable_term F lam j x ht).hasSum

lemma flow_left {n : ℕ} (F : Factors n) (lam : ℝ) (j : Fin n) (x : Endpoints n) :
    flow F lam j x (left j) = initial j x := by
  unfold flow
  rw [tsum_eq_single 0]
  · rfl
  · intro m hm
    cases m with
    | zero => exact (hm rfl).elim
    | succ m => exact intervalIntegral.integral_same

set_option maxHeartbeats 800000 in
lemma continuousOn_flow {n : ℕ} (F : Factors n) (lam : ℝ) (j : Fin n) (x : Endpoints n) :
    ContinuousOn (flow F lam j x) (cell j) := by
  obtain ⟨C, hC0, hC⟩ := exists_field_bound F lam j
  have hsum : Summable (fun m => ‖initial j x‖ * (C ^ m / (m.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial C).mul_left ‖initial j x‖
  change ContinuousOn (fun t => ∑' m, term (field F lam j) (left j) (initial j x) m t) (cell j)
  exact continuousOn_tsum
    (f := fun m t => term (field F lam j) (left j) (initial j x) m t)
    (u := fun m => ‖initial j x‖ * (C ^ m / (m.factorial : ℝ)))
    (continuousOn_term F lam j x) hsum
    (fun m t ht => by simpa [mul_div_assoc] using term_norm_bound_const F lam j hC0 hC x m ht)

lemma flow_integral_eq {n : ℕ} (F : Factors n) (lam : ℝ) (j : Fin n) (x : Endpoints n)
    {t : ℝ} (ht : t ∈ cell j) :
    flow F lam j x t =
      initial j x + ∫ s in left j..t, field F lam j s (flow F lam j x s) := by
  obtain ⟨C, hC0, hC⟩ := exists_field_bound F lam j
  have hsum := summable_term F lam j x ht
  have hsplit : flow F lam j x t =
      initial j x + ∑' m, term (field F lam j) (left j) (initial j x) (m + 1) t := by
    unfold flow
    exact hsum.tsum_eq_zero_add
  rw [hsplit]
  congr 1
  have hsub : uIoc (left j) t ⊆ cell j := by
    rw [uIoc_of_le ht.1]
    intro s hs
    exact ⟨hs.1.le, le_trans hs.2 ht.2⟩
  let u : ℕ → ℝ := fun m => C * (‖initial j x‖ * (C ^ m / (m.factorial : ℝ)))
  have hu : Summable u :=
    ((Real.summable_pow_div_factorial C).mul_left ‖initial j x‖).mul_left C
  have hhas :
      HasSum
        (fun m => ∫ s in left j..t,
          field F lam j s (term (field F lam j) (left j) (initial j x) m s))
        (∫ s in left j..t, field F lam j s (flow F lam j x s)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ => u m) ?_ ?_ ?_ ?_ ?_
    · intro m
      have hc : ContinuousOn
          (fun s => field F lam j s (term (field F lam j) (left j) (initial j x) m s))
          (uIoc (left j) t) :=
        (((continuous_field F lam j).continuousOn).clm_apply
          (continuousOn_term F lam j x m)).mono hsub
      exact hc.aestronglyMeasurable measurableSet_uIoc
    · intro m
      filter_upwards with s hs
      have hsc : s ∈ cell j := hsub hs
      calc
        ‖field F lam j s (term (field F lam j) (left j) (initial j x) m s)‖
            ≤ ‖field F lam j s‖ * ‖term (field F lam j) (left j) (initial j x) m s‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * (‖initial j x‖ * C ^ m / (m.factorial : ℝ)) :=
              mul_le_mul (hC s hsc) (term_norm_bound_const F lam j hC0 hC x m hsc)
                (norm_nonneg _) hC0
        _ = u m := by simp [u, mul_div_assoc]
    · filter_upwards with _ _
      exact hu
    · exact intervalIntegrable_const
    · filter_upwards with s hs
      exact (field F lam j s).hasSum (hasSum_term_flow F lam j x (hsub hs))
  exact hhas.tsum_eq

lemma flow_hasDerivWithinAt {n : ℕ} (F : Factors n) (lam : ℝ) (j : Fin n) (x : Endpoints n)
    {t : ℝ} (ht : t ∈ cell j) :
    HasDerivWithinAt (flow F lam j x) (field F lam j t (flow F lam j x t)) (cell j) t := by
  have hcont : ContinuousOn (fun s => field F lam j s (flow F lam j x s)) (cell j) :=
    ((continuous_field F lam j).continuousOn).clm_apply (continuousOn_flow F lam j x)
  have hderiv := (integral_hasDerivWithinAt_right_Icc ⟨le_rfl, left_le_right j⟩ ht hcont).const_add
    (initial j x)
  exact hderiv.congr (fun s hs => flow_integral_eq F lam j x hs) (flow_integral_eq F lam j x ht)

lemma ode_unique_on_cell {n : ℕ} (F : Factors n) (lam : ℝ) (j : Fin n) (x : Endpoints n)
    (z : ℝ → State n) (hz0 : z (left j) = initial j x)
    (hz : ∀ t ∈ cell j, HasDerivWithinAt z (field F lam j t (z t)) (cell j) t) :
    EqOn z (flow F lam j x) (cell j) := by
  obtain ⟨C, hC0, hC⟩ := exists_field_bound F lam j
  let w : ℝ → State n := fun t => z t - flow F lam j x t
  have hw0 : w (left j) = 0 := by
    simp [w, hz0, flow_left]
  have hw_deriv : ∀ t ∈ cell j, HasDerivWithinAt w (field F lam j t (w t)) (cell j) t := by
    intro t ht
    have h1 := (hz t ht).sub (flow_hasDerivWithinAt F lam j x ht)
    rw [map_sub]
    exact h1
  have hw_cont : ContinuousOn w (cell j) := fun t ht => (hw_deriv t ht).continuousWithinAt
  have hne : (cell j).Nonempty := ⟨left j, ⟨le_rfl, left_le_right j⟩⟩
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hw_cont.norm
  let K : ℝ := ‖w t₀‖
  have hK0 : 0 ≤ K := norm_nonneg _
  have hw_le : ∀ t ∈ cell j, ‖w t‖ ≤ K := fun t ht => hmax ht
  have hw_int_eq : ∀ t ∈ cell j, w t = ∫ s in left j..t, field F lam j s (w s) := by
    intro t ht
    have hfc : ContinuousOn (fun s => field F lam j s (w s)) (cell j) :=
      ((continuous_field F lam j).continuousOn).clm_apply hw_cont
    have hint : IntervalIntegrable (fun s => field F lam j s (w s)) volume (left j) t :=
      (hfc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    have heq := integral_eq_sub_of_hasDerivWithinAt_Icc ht.1 (Icc_subset_Icc le_rfl ht.2)
      hw_deriv hint
    rw [heq, hw0, sub_zero]
  have hiter : ∀ m : ℕ, ∀ t ∈ cell j, ‖w t‖ ≤ K * (C * (t - left j)) ^ m / (m.factorial : ℝ) := by
    intro m
    induction m with
    | zero =>
        intro t ht
        simpa using hw_le t ht
    | succ m ih =>
        intro t ht
        rw [hw_int_eq t ht]
        have hbound_int :
            IntervalIntegrable
              (fun s => C * (K * (C * (s - left j)) ^ m / (m.factorial : ℝ)))
              volume (left j) t :=
          Continuous.intervalIntegrable (by fun_prop) _ _
        have h1 :
            ‖∫ s in left j..t, field F lam j s (w s)‖ ≤
              ∫ s in left j..t, C * (K * (C * (s - left j)) ^ m / (m.factorial : ℝ)) := by
          refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ hbound_int
          filter_upwards with s hs
          have hsc : s ∈ cell j := ⟨hs.1.le, le_trans hs.2 ht.2⟩
          calc
            ‖field F lam j s (w s)‖ ≤ ‖field F lam j s‖ * ‖w s‖ :=
              ContinuousLinearMap.le_opNorm _ _
            _ ≤ C * (K * (C * (s - left j)) ^ m / (m.factorial : ℝ)) :=
              mul_le_mul (hC s hsc) (ih s hsc) (norm_nonneg _) hC0
        have hpow :
            (∫ s in left j..t, (s - left j) ^ m) =
              (t - left j) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
          rw [intervalIntegral.integral_comp_sub_right (fun u => u ^ m) (left j),
            sub_self, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
          push_cast
          rfl
        have hcalc :
            (∫ s in left j..t, C * (K * (C * (s - left j)) ^ m / (m.factorial : ℝ))) =
              K * (C * (t - left j)) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
          have hrw :
              (fun s => C * (K * (C * (s - left j)) ^ m / (m.factorial : ℝ))) =
              (fun s => (K * C ^ (m + 1) / (m.factorial : ℝ)) * (s - left j) ^ m) := by
            ext s
            rw [mul_pow, pow_succ]
            ring
          rw [hrw, intervalIntegral.integral_const_mul, hpow, Nat.factorial_succ, Nat.cast_mul,
            mul_pow]
          field_simp
        exact h1.trans_eq hcalc
  intro t ht
  have htend : Tendsto (fun m : ℕ => K * (C ^ m / (m.factorial : ℝ))) atTop (𝓝 0) :=
    ((Real.summable_pow_div_factorial C).mul_left K).tendsto_atTop_zero
  have hle0 : ‖w t‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
    filter_upwards with m
    have h1 := hiter m t ht
    have hsub : 0 ≤ t - left j := sub_nonneg.2 ht.1
    have hsub1 : t - left j ≤ 1 := by
      dsimp [cell, left, right] at ht ⊢
      linarith [ht.2]
    have hpow : (C * (t - left j)) ^ m ≤ C ^ m := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (pow_nonneg hC0 m) (pow_le_one₀ hsub hsub1)
    have h2 : K * (C * (t - left j)) ^ m / (m.factorial : ℝ) ≤
        K * (C ^ m / (m.factorial : ℝ)) := by
      rw [← mul_div_assoc]
      gcongr
    exact h1.trans h2
  have hw_eq0 : w t = 0 := norm_le_zero_iff.1 hle0
  exact sub_eq_zero.1 hw_eq0

lemma initial_add {n : ℕ} (j : Fin n) (x y : Endpoints n) :
    initial j (x + y) = initial j x + initial j y := by
  ext <;> simp [initial]

lemma initial_smul {n : ℕ} (j : Fin n) (c : ℝ) (x : Endpoints n) :
    initial j (c • x) = c • initial j x := by
  ext <;> simp [initial]

lemma flow_add {n : ℕ} (F : Factors n) (lam : ℝ) (j : Fin n) (x y : Endpoints n) :
    EqOn (fun t => flow F lam j x t + flow F lam j y t) (flow F lam j (x + y)) (cell j) := by
  refine ode_unique_on_cell F lam j (x + y) (fun t => flow F lam j x t + flow F lam j y t) ?_ ?_
  · simp [flow_left, initial_add]
  · intro t ht
    have h := (flow_hasDerivWithinAt F lam j x ht).add (flow_hasDerivWithinAt F lam j y ht)
    rw [map_add]
    exact h

lemma flow_smul {n : ℕ} (F : Factors n) (lam : ℝ) (j : Fin n) (c : ℝ) (x : Endpoints n) :
    EqOn (fun t => c • flow F lam j x t) (flow F lam j (c • x)) (cell j) := by
  refine ode_unique_on_cell F lam j (c • x) (fun t => c • flow F lam j x t) ?_ ?_
  · simp [flow_left, initial_smul]
  · intro t ht
    have h := (flow_hasDerivWithinAt F lam j x ht).const_smul c
    rw [map_smul]
    exact h

lemma endpointResidual_add {n : ℕ} (F : Factors n) (lam : ℝ) (x y : Endpoints n) :
    endpointResidual F lam (x + y) = endpointResidual F lam x + endpointResidual F lam y := by
  ext i
  have hmem : ∀ j : Fin n, right j ∈ cell j := fun j => ⟨left_le_right j, le_rfl⟩
  cases i with
  | inl j =>
      have h := (flow_add F lam j x y (hmem j)).symm
      simp only [endpointResidual, Pi.add_apply, h, Prod.fst_add]
      ring
  | inr j =>
      have h := (flow_add F lam j x y (hmem j)).symm
      simp only [endpointResidual, Pi.add_apply, h, Prod.fst_add, Prod.snd_add]

lemma endpointResidual_smul {n : ℕ} (F : Factors n) (lam : ℝ) (c : ℝ) (x : Endpoints n) :
    endpointResidual F lam (c • x) = c • endpointResidual F lam x := by
  ext i
  have hmem : ∀ j : Fin n, right j ∈ cell j := fun j => ⟨left_le_right j, le_rfl⟩
  cases i with
  | inl j =>
      have h := (flow_smul F lam j c x (hmem j)).symm
      simp only [endpointResidual, Pi.smul_apply, smul_eq_mul, h, Prod.smul_fst]
      ring
  | inr j =>
      have h := (flow_smul F lam j c x (hmem j)).symm
      simp only [endpointResidual, Pi.smul_apply, smul_eq_mul, h, Prod.smul_fst, Prod.smul_snd]

lemma endpointResidual_zero {n : ℕ} (F : Factors n) (lam : ℝ) :
    endpointResidual F lam 0 = 0 := by
  have h := endpointResidual_smul F lam 0 0
  simpa using h

lemma matchingMatrix_mulVec {n : ℕ} (F : Factors n) (lam : ℝ) (x : Endpoints n) :
    (matchingMatrix F lam).mulVec x = endpointResidual F lam x := by
  let L : Endpoints n →ₗ[ℝ] Endpoints n :=
    { toFun := endpointResidual F lam
      map_add' := endpointResidual_add F lam
      map_smul' := endpointResidual_smul F lam }
  have hx : x = ∑ k : Sum (Fin n) (Fin n), x k • Pi.single k (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hL : L x = ∑ k : Sum (Fin n) (Fin n), x k • L (Pi.single k 1) := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => map_smul L (x k) _)
  ext i
  change (∑ k, matchingMatrix F lam i k * x k) = L x i
  rw [hL, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp [L, matchingMatrix, mul_comm]

lemma flow_snd_eq {n : ℕ} (F : Factors n) (lam : ℝ) (j : Fin n) (x : Endpoints n)
    {t : ℝ} (ht : t ∈ cell j) :
    (flow F lam j x t).2 = x := by
  have hderiv : ∀ s ∈ cell j, HasDerivWithinAt (fun r => (flow F lam j x r).2) 0 (cell j) s := by
    intro s hs
    have h := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Endpoints n)).hasFDerivAt.comp_hasDerivWithinAt
      s (flow_hasDerivWithinAt F lam j x hs)
    have h0 : (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Endpoints n)) (field F lam j s (flow F lam j x s)) = 0 := by
      simp [field]
    rw [h0] at h
    exact h
  have hint : IntervalIntegrable (fun _ : ℝ => (0 : Endpoints n)) volume (left j) t :=
    intervalIntegrable_const
  have heq := integral_eq_sub_of_hasDerivWithinAt_Icc ht.1 (Icc_subset_Icc le_rfl ht.2) hderiv hint
  rw [intervalIntegral.integral_zero, flow_left] at heq
  exact sub_eq_zero.1 heq.symm

lemma weightCoeff_eq_a_mul_response {n : ℕ} (F : Factors n) (lam : ℝ) (j : Fin n)
    (x : Endpoints n) (p q t : ℝ) :
    weightCoeff F lam j t ((p, q), x) =
      F.a j t * response F lam (fun i => x (.inl i)) (fun i => x (.inr i)) j t p q := by
  unfold weightCoeff response
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    smul_eq_mul]
  have hsum :
      (∑ i : Fin n, F.b i j t * momentCoeff i j t ((p, q), x)) =
      ∑ i : Fin n,
        (if i < j then x (.inl i) else if j < i then t * x (.inr i) else p + t * q) *
          F.b i j t := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold momentCoeff
    split_ifs <;> simp [mul_comm]
  rw [hsum]
  ring

lemma flow_pq_deriv {n : ℕ} (F : Factors n) (lam : ℝ) (j : Fin n) (x : Endpoints n)
    {t : ℝ} (ht : t ∈ cell j) :
    HasDerivWithinAt (fun s => (flow F lam j x s).1.1)
      (t * (F.a j t * trial F lam x j t)) (cell j) t ∧
    HasDerivWithinAt (fun s => (flow F lam j x s).1.2)
      (-(F.a j t * trial F lam x j t)) (cell j) t := by
  have hd := flow_hasDerivWithinAt F lam j x ht
  have hsnd : (flow F lam j x t).2 = x := flow_snd_eq F lam j x ht
  have hw : weightCoeff F lam j t (flow F lam j x t) = F.a j t * trial F lam x j t := by
    have hflow_eq : flow F lam j x t = (((flow F lam j x t).1.1, (flow F lam j x t).1.2), x) := by
      ext <;> simp [hsnd]
    rw [hflow_eq, weightCoeff_eq_a_mul_response]
    rfl
  constructor
  · have h1 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Endpoints n))).hasFDerivAt.comp_hasDerivWithinAt t hd
    have h1' :
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Endpoints n)))
            (field F lam j t (flow F lam j x t)) =
        t * (F.a j t * trial F lam x j t) := by
      simp [field, hw]
    rw [h1'] at h1
    exact h1
  · have h2 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Endpoints n))).hasFDerivAt.comp_hasDerivWithinAt t hd
    have h2' :
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Endpoints n)))
            (field F lam j t (flow F lam j x t)) =
        -(F.a j t * trial F lam x j t) := by
      simp [field, hw]
    rw [h2'] at h2
    exact h2

lemma continuousOn_trial {n : ℕ} (F : Factors n) (lam : ℝ) (x : Endpoints n) (j : Fin n) :
    ContinuousOn (trial F lam x j) (cell j) := by
  unfold trial response
  have hflow := continuousOn_flow F lam j x
  have hp : ContinuousOn (fun t => (flow F lam j x t).1.1) (cell j) :=
    (continuous_fst.comp continuous_fst).comp_continuousOn hflow
  have hq : ContinuousOn (fun t => (flow F lam j x t).1.2) (cell j) :=
    (continuous_snd.comp continuous_fst).comp_continuousOn hflow
  refine (continuousOn_finset_sum _ (fun i _ => ?_)).div_const lam
  split_ifs
  · exact continuousOn_const.mul (F.continuousB i j).continuousOn
  · exact (continuousOn_id.mul continuousOn_const).mul (F.continuousB i j).continuousOn
  · exact (hp.add (continuousOn_id.mul hq)).mul (F.continuousB i j).continuousOn

lemma exists_f_of_matchingMatrix_mulVec_eq_zero {n : ℕ} (hn : 0 < n) (F : Factors n)
    (K : ℝ → ℝ → ℝ) (hK : KernelOnBlocks F K) {lam : ℝ} (hlam : lam ≠ 0)
    (x : Endpoints n) (hx : (matchingMatrix F lam).mulVec x = 0) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc (0 : ℝ) n) ∧ Fredholm n K lam f ∧
      (∀ j t, t ∈ cell j → f t = trial F lam x j t) ∧
      (x ≠ 0 ↔ ∃ t ∈ Icc (0 : ℝ) n, f t ≠ 0) := by
  have hres : endpointResidual F lam x = 0 := by
    rw [← matchingMatrix_mulVec F lam x, hx]
  have hp_right : ∀ j : Fin n, (flow F lam j x (right j)).1.1 = x (.inl j) := by
    intro j
    have h := congr_fun hres (.inl j)
    dsimp [endpointResidual] at h
    linarith
  have hq_right : ∀ j : Fin n, (flow F lam j x (right j)).1.2 = 0 := by
    intro j
    have h := congr_fun hres (.inr j)
    simpa [endpointResidual] using h
  have hp_left : ∀ j : Fin n, (flow F lam j x (left j)).1.1 = 0 := by
    intro j
    simp [flow_left, initial]
  have hq_left : ∀ j : Fin n, (flow F lam j x (left j)).1.2 = x (.inr j) := by
    intro j
    simp [flow_left, initial]
  have hp_int : ∀ i : Fin n, ∀ t ∈ cell i,
      (flow F lam i x t).1.1 = ∫ s in left i..t, s * (F.a i s * trial F lam x i s) := by
    intro i t ht
    have hcont : ContinuousOn (fun s => s * (F.a i s * trial F lam x i s)) (cell i) :=
      continuousOn_id.mul ((F.continuousA i).continuousOn.mul (continuousOn_trial F lam x i))
    have hint : IntervalIntegrable (fun s => s * (F.a i s * trial F lam x i s)) volume (left i) t :=
      (hcont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    have heq := integral_eq_sub_of_hasDerivWithinAt_Icc ht.1 (Icc_subset_Icc le_rfl ht.2)
      (fun s hs => (flow_pq_deriv F lam i x hs).1) hint
    rw [heq, hp_left i, sub_zero]
  have hq_int : ∀ i : Fin n, ∀ t ∈ cell i,
      (flow F lam i x t).1.2 = ∫ s in t..right i, F.a i s * trial F lam x i s := by
    intro i t ht
    have hcont : ContinuousOn (fun s => -(F.a i s * trial F lam x i s)) (cell i) :=
      ((F.continuousA i).continuousOn.mul (continuousOn_trial F lam x i)).neg
    have hint : IntervalIntegrable (fun s => -(F.a i s * trial F lam x i s)) volume t (right i) :=
      (hcont.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
    have heq := integral_eq_sub_of_hasDerivWithinAt_Icc ht.2 (Icc_subset_Icc ht.1 le_rfl)
      (fun s hs => (flow_pq_deriv F lam i x hs).2) hint
    rw [intervalIntegral.integral_neg, hq_right i, zero_sub] at heq
    linarith
  let f : ℝ → ℝ :=
    fun t => (∑ i : Fin n, ∫ s in left i..right i, K s t * trial F lam x i s) / lam
  have hf_eq_trial : ∀ j : Fin n, ∀ t ∈ cell j, f t = trial F lam x j t := by
    intro j t ht
    dsimp only [f]
    conv_rhs => dsimp only [trial, response]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hcont_i : ContinuousOn (fun s => K s t * trial F lam x i s) (cell i) := by
      have h1 : ContinuousOn (fun s => min s t * F.a i s * F.b i j t * trial F lam x i s) (cell i) :=
        (((continuous_id.min continuous_const).continuousOn.mul
          (F.continuousA i).continuousOn).mul continuousOn_const).mul (continuousOn_trial F lam x i)
      exact h1.congr (fun s hs => by rw [hK i j s hs t ht])
    have hint_i : IntervalIntegrable (fun s => K s t * trial F lam x i s) volume (left i) (right i) :=
      hcont_i.intervalIntegrable_of_Icc (left_le_right i)
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      rw [← hp_right i, hp_int i (right i) ⟨left_le_right i, le_rfl⟩,
        ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [uIcc_of_le (left_le_right i)] at hs
      rw [hK i j s hs t ht, min_eq_left (le_of_lt_cell hij hs ht)]
      ring
    · by_cases hji : j < i
      · simp only [hij, hji, ↓reduceIte]
        rw [← hq_left i, hq_int i (left i) ⟨le_rfl, left_le_right i⟩]
        have hrw : t * (∫ s in left i..right i, F.a i s * trial F lam x i s) * F.b i j t =
            (t * F.b i j t) * ∫ s in left i..right i, F.a i s * trial F lam x i s := by ring
        rw [hrw, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun s hs => ?_)
        rw [uIcc_of_le (left_le_right i)] at hs
        rw [hK i j s hs t ht, min_eq_right (le_of_lt_cell hji ht hs)]
        ring
      · have heqij : i = j := le_antisymm (not_lt.1 hji) (not_lt.1 hij)
        subst heqij
        simp only [lt_irrefl, ↓reduceIte]
        have h1int : IntervalIntegrable (fun s => K s t * trial F lam x i s) volume (left i) t :=
          hint_i.mono_set (by
            rw [uIcc_of_le ht.1, uIcc_of_le (left_le_right i)]
            exact Icc_subset_Icc le_rfl ht.2)
        have h2int : IntervalIntegrable (fun s => K s t * trial F lam x i s) volume t (right i) :=
          hint_i.mono_set (by
            rw [uIcc_of_le ht.2, uIcc_of_le (left_le_right i)]
            exact Icc_subset_Icc ht.1 le_rfl)
        rw [← intervalIntegral.integral_add_adjacent_intervals h1int h2int]
        have hleft :
            (∫ s in left i..t, K s t * trial F lam x i s) = (flow F lam i x t).1.1 * F.b i i t := by
          rw [hp_int i t ht, ← intervalIntegral.integral_mul_const]
          refine intervalIntegral.integral_congr (fun s hs => ?_)
          rw [uIcc_of_le ht.1] at hs
          have hsc : s ∈ cell i := ⟨hs.1, le_trans hs.2 ht.2⟩
          rw [hK i i s hsc t ht, min_eq_left hs.2]
          ring
        have hright :
            (∫ s in t..right i, K s t * trial F lam x i s) =
              t * (flow F lam i x t).1.2 * F.b i i t := by
          rw [hq_int i t ht]
          have hrw : t * (∫ s in t..right i, F.a i s * trial F lam x i s) * F.b i i t =
              (t * F.b i i t) * ∫ s in t..right i, F.a i s * trial F lam x i s := by ring
          rw [hrw, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr (fun s hs => ?_)
          rw [uIcc_of_le ht.2] at hs
          have hsc : s ∈ cell i := ⟨le_trans ht.1 hs.1, hs.2⟩
          rw [hK i i s hsc t ht, min_eq_right hs.1]
          ring
        rw [hleft, hright]
        ring
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) n) :=
    continuousOn_Icc_of_cells n f (fun j =>
      (continuousOn_trial F lam x j).congr (fun t ht => hf_eq_trial j t ht))
  have hf_fred : Fredholm n K lam f := by
    intro t ht
    obtain ⟨j, hj⟩ := mem_Icc_exists_cell hn ht
    have hKint : ∀ i : Fin n, IntervalIntegrable (fun s => K s t * f s) volume (left i) (right i) := by
      intro i
      have h1 : ContinuousOn (fun s => min s t * F.a i s * F.b i j t * f s) (cell i) :=
        (((continuous_id.min continuous_const).continuousOn.mul
          (F.continuousA i).continuousOn).mul continuousOn_const).mul
          (hf_cont.mono (cell_subset_Icc i))
      exact (h1.congr (fun s hs => by rw [hK i j s hs t hj])).intervalIntegrable_of_Icc
        (left_le_right i)
    rw [integral_nat_eq_sum _ hKint]
    have hsum_eq :
        (∑ i : Fin n, ∫ s in left i..right i, K s t * f s) =
        ∑ i : Fin n, ∫ s in left i..right i, K s t * trial F lam x i s := by
      refine Finset.sum_congr rfl (fun i _ => intervalIntegral.integral_congr (fun s hs => ?_))
      rw [uIcc_of_le (left_le_right i)] at hs
      rw [hf_eq_trial i s hs]
    rw [hsum_eq]
    dsimp only [f]
    field_simp [hlam]
  refine ⟨f, hf_cont, hf_fred, hf_eq_trial, ?_⟩
  constructor
  · intro hxne
    by_contra hall
    push_neg at hall
    apply hxne
    ext k
    cases k with
    | inl i =>
        rw [← hp_right i, hp_int i (right i) ⟨left_le_right i, le_rfl⟩]
        have hzero : (∫ s in left i..right i, s * (F.a i s * trial F lam x i s)) =
            ∫ _ in left i..right i, (0 : ℝ) := by
          refine intervalIntegral.integral_congr (fun s hs => ?_)
          rw [uIcc_of_le (left_le_right i)] at hs
          have hfs : f s = 0 := hall s (cell_subset_Icc i hs)
          rw [← hf_eq_trial i s hs, hfs]
          ring
        rw [hzero, intervalIntegral.integral_zero]
        rfl
    | inr i =>
        rw [← hq_left i, hq_int i (left i) ⟨le_rfl, left_le_right i⟩]
        have hzero : (∫ s in left i..right i, F.a i s * trial F lam x i s) =
            ∫ _ in left i..right i, (0 : ℝ) := by
          refine intervalIntegral.integral_congr (fun s hs => ?_)
          rw [uIcc_of_le (left_le_right i)] at hs
          have hfs : f s = 0 := hall s (cell_subset_Icc i hs)
          rw [← hf_eq_trial i s hs, hfs]
          ring
        rw [hzero, intervalIntegral.integral_zero]
        rfl
  · rintro ⟨t, ht, hft⟩ hx0
    subst hx0
    obtain ⟨j, hj⟩ := mem_Icc_exists_cell hn ht
    have hflow0 : flow F lam j 0 t = 0 := by
      have h := flow_smul F lam j 0 0 hj
      simpa using h.symm
    have htr0 : trial F lam 0 j t = 0 := by
      simp [trial, response, hflow0]
    exact hft (by rw [hf_eq_trial j t hj, htr0])

lemma fredholm_iff_existsUnique_endpoint {n : ℕ} (hn : 0 < n) (F : Factors n)
    (K : ℝ → ℝ → ℝ) (hK : KernelOnBlocks F K) {lam : ℝ} (hlam : lam ≠ 0)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) n)) :
    Fredholm n K lam f ↔
      ∃! x : Endpoints n,
        (matchingMatrix F lam).mulVec x = 0 ∧
        ∀ j t, t ∈ cell j → f t = trial F lam x j t := by
  constructor
  · intro hF
    obtain ⟨p, q, hbc, hode⟩ := (fredholm_iff_differentialSystem hn F K hK lam f hf).1 hF
    let x : Endpoints n := fun k =>
      match k with
      | .inl i => p i (right i)
      | .inr i => q i (left i)
    have hflow_eq : ∀ j : Fin n, EqOn (fun t => ((p j t, q j t), x)) (flow F lam j x) (cell j) := by
      intro j
      refine ode_unique_on_cell F lam j x (fun t => ((p j t, q j t), x)) ?_ ?_
      · simp [initial, x, (hbc j).1]
      · intro t ht
        have hresp : response F lam (fun i => x (.inl i)) (fun i => x (.inr i)) j t (p j t) (q j t) =
            f t := by
          unfold response
          have hsum :
              (∑ i : Fin n,
                (if i < j then x (.inl i) else if j < i then t * x (.inr i) else p j t + t * q j t) *
                  F.b i j t) =
              ∑ i : Fin n, blockValue p q i j t * F.b i j t := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            unfold blockValue
            split_ifs with h1 h2
            · rfl
            · rfl
            · have heq : i = j := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
              subst heq
              rfl
          rw [hsum, (hode j t ht).2.2]
          field_simp [hlam]
        have hw : weightCoeff F lam j t ((p j t, q j t), x) = F.a j t * f t := by
          rw [weightCoeff_eq_a_mul_response, hresp]
        have hp' := (hode j t ht).1
        have hq' := (hode j t ht).2.1
        have hpq' := hp'.prodMk hq'
        have hz' := hpq'.prodMk (hasDerivWithinAt_const t (cell j) x)
        simpa [field, hw] using hz'
    have hres : endpointResidual F lam x = 0 := by
      ext k
      cases k with
      | inl j =>
          have h := (hflow_eq j ⟨left_le_right j, le_rfl⟩).symm
          simp [endpointResidual, h, x]
      | inr j =>
          have h := (hflow_eq j ⟨left_le_right j, le_rfl⟩).symm
          simp [endpointResidual, h, (hbc j).2]
    have hmul : (matchingMatrix F lam).mulVec x = 0 := by
      rw [matchingMatrix_mulVec, hres]
    have hftrial : ∀ j t, t ∈ cell j → f t = trial F lam x j t := by
      intro j t ht
      have h := (hflow_eq j ht).symm
      dsimp only [trial, response]
      rw [h]
      have hsum :
          (∑ i : Fin n,
            (if i < j then x (.inl i) else if j < i then t * x (.inr i) else p j t + t * q j t) *
              F.b i j t) =
          ∑ i : Fin n, blockValue p q i j t * F.b i j t := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        unfold blockValue
        split_ifs with h1 h2
        · rfl
        · rfl
        · have heq : i = j := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
          subst heq
          rfl
      rw [hsum, (hode j t ht).2.2]
      field_simp [hlam]
    refine ⟨x, ⟨hmul, hftrial⟩, ?_⟩
    rintro y ⟨hymul, hytr⟩
    have hyres : endpointResidual F lam y = 0 := by
      rw [← matchingMatrix_mulVec F lam y, hymul]
    have hp_eq : ∀ j : Fin n, ∀ t ∈ cell j,
        (flow F lam j y t).1.1 = ∫ s in left j..t, s * (F.a j s * f s) := by
      intro j t ht
      have hcont : ContinuousOn (fun s => s * (F.a j s * f s)) (cell j) :=
        continuousOn_id.mul ((F.continuousA j).continuousOn.mul (hf.mono (cell_subset_Icc j)))
      have hint : IntervalIntegrable (fun s => s * (F.a j s * f s)) volume (left j) t :=
        (hcont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
      have hderiv : ∀ s ∈ cell j,
          HasDerivWithinAt (fun r => (flow F lam j y r).1.1) (s * (F.a j s * f s)) (cell j) s := by
        intro s hs
        simpa [← hytr j s hs] using (flow_pq_deriv F lam j y hs).1
      have heq := integral_eq_sub_of_hasDerivWithinAt_Icc ht.1 (Icc_subset_Icc le_rfl ht.2)
        hderiv hint
      have h0 : (flow F lam j y (left j)).1.1 = 0 := by simp [flow_left, initial]
      rw [heq, h0, sub_zero]
    have hq_eq : ∀ j : Fin n, ∀ t ∈ cell j,
        (flow F lam j y t).1.2 = ∫ s in t..right j, F.a j s * f s := by
      intro j t ht
      have hcont : ContinuousOn (fun s => -(F.a j s * f s)) (cell j) :=
        ((F.continuousA j).continuousOn.mul (hf.mono (cell_subset_Icc j))).neg
      have hint : IntervalIntegrable (fun s => -(F.a j s * f s)) volume t (right j) :=
        (hcont.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
      have hderiv : ∀ s ∈ cell j,
          HasDerivWithinAt (fun r => (flow F lam j y r).1.2) (-(F.a j s * f s)) (cell j) s := by
        intro s hs
        simpa [← hytr j s hs] using (flow_pq_deriv F lam j y hs).2
      have heq := integral_eq_sub_of_hasDerivWithinAt_Icc ht.2 (Icc_subset_Icc ht.1 le_rfl)
        hderiv hint
      have h0 : (flow F lam j y (right j)).1.2 = 0 := by
        have h := congr_fun hyres (.inr j)
        simpa [endpointResidual] using h
      rw [intervalIntegral.integral_neg, h0, zero_sub] at heq
      linarith
    have hp_orig : ∀ j : Fin n, p j (right j) = ∫ s in left j..right j, s * (F.a j s * f s) := by
      intro j
      have hcont : ContinuousOn (fun s => s * (F.a j s * f s)) (cell j) :=
        continuousOn_id.mul ((F.continuousA j).continuousOn.mul (hf.mono (cell_subset_Icc j)))
      have hint : IntervalIntegrable (fun s => s * (F.a j s * f s)) volume (left j) (right j) :=
        hcont.intervalIntegrable_of_Icc (left_le_right j)
      have heq := integral_eq_sub_of_hasDerivWithinAt_Icc (left_le_right j) subset_rfl
        (fun s hs => (hode j s hs).1) hint
      rw [heq, (hbc j).1, sub_zero]
    have hq_orig : ∀ j : Fin n, q j (left j) = ∫ s in left j..right j, F.a j s * f s := by
      intro j
      have hcont : ContinuousOn (fun s => -(F.a j s * f s)) (cell j) :=
        ((F.continuousA j).continuousOn.mul (hf.mono (cell_subset_Icc j))).neg
      have hint : IntervalIntegrable (fun s => -(F.a j s * f s)) volume (left j) (right j) :=
        hcont.intervalIntegrable_of_Icc (left_le_right j)
      have heq := integral_eq_sub_of_hasDerivWithinAt_Icc (left_le_right j) subset_rfl
        (fun s hs => (hode j s hs).2.1) hint
      rw [intervalIntegral.integral_neg, (hbc j).2, zero_sub] at heq
      linarith
    ext k
    cases k with
    | inl j =>
        have hyj : (flow F lam j y (right j)).1.1 = y (.inl j) := by
          have h := congr_fun hyres (.inl j)
          dsimp [endpointResidual] at h
          linarith
        rw [← hyj, hp_eq j (right j) ⟨left_le_right j, le_rfl⟩, ← hp_orig j]
    | inr j =>
        have hyj : (flow F lam j y (left j)).1.2 = y (.inr j) := by
          simp [flow_left, initial]
        rw [← hyj, hq_eq j (left j) ⟨le_rfl, left_le_right j⟩, ← hq_orig j]
  · rintro ⟨x, ⟨hmul, hftrial⟩, -⟩
    obtain ⟨g, _, hg_fred, hg_trial, _⟩ :=
      exists_f_of_matchingMatrix_mulVec_eq_zero hn F K hK hlam x hmul
    have hfg : EqOn f g (Icc (0 : ℝ) n) := by
      intro t ht
      obtain ⟨j, hj⟩ := mem_Icc_exists_cell hn ht
      rw [hftrial j t hj, hg_trial j t hj]
    intro t ht
    have hint_eq : (∫ s in (0 : ℝ)..(n : ℝ), K s t * f s) =
        ∫ s in (0 : ℝ)..(n : ℝ), K s t * g s := by
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [uIcc_of_le (Nat.cast_nonneg n)] at hs
      rw [hfg hs]
    rw [hint_eq, hfg ht]
    exact hg_fred t ht

lemma det_eq_zero_iff_eigenfunction {n : ℕ} (hn : 0 < n) (F : Factors n)
    (K : ℝ → ℝ → ℝ) (hK : KernelOnBlocks F K) {lam : ℝ} (hlam : lam ≠ 0) :
    (matchingMatrix F lam).det = 0 ↔ ∃ f, Eigenfunction (n := n) K lam f := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨x, hxne, hmul⟩
    obtain ⟨f, hf_cont, hf_fred, _, hiff⟩ :=
      exists_f_of_matchingMatrix_mulVec_eq_zero hn F K hK hlam x hmul
    exact ⟨f, hf_cont, hf_fred, hiff.1 hxne⟩
  · rintro ⟨f, hf_cont, hf_fred, hne⟩
    obtain ⟨x, ⟨hmul, hftrial⟩, _⟩ :=
      (fredholm_iff_existsUnique_endpoint hn F K hK hlam f hf_cont).1 hf_fred
    obtain ⟨g, _, _, hg_trial, hiff⟩ :=
      exists_f_of_matchingMatrix_mulVec_eq_zero hn F K hK hlam x hmul
    have hfg : EqOn f g (Icc (0 : ℝ) n) := by
      intro t ht
      obtain ⟨j, hj⟩ := mem_Icc_exists_cell hn ht
      rw [hftrial j t hj, hg_trial j t hj]
    have hgne : ∃ t ∈ Icc (0 : ℝ) n, g t ≠ 0 := by
      obtain ⟨t, ht, hft⟩ := hne
      exact ⟨t, ht, by rwa [← hfg ht]⟩
    exact ⟨x, hiff.2 hgne, hmul⟩

lemma det_eq_zero_iff_normalized_eigenfunction {n : ℕ} (hn : 0 < n) (F : Factors n)
    (K : ℝ → ℝ → ℝ) (hK : KernelOnBlocks F K) {lam : ℝ} (hlam : lam ≠ 0) :
    (matchingMatrix F lam).det = 0 ↔
      ∃ f, Eigenfunction (n := n) K lam f ∧ (∫ t in (0 : ℝ)..(n : ℝ), (f t) ^ 2) = 1 := by
  rw [det_eq_zero_iff_eigenfunction hn F K hK hlam]
  constructor
  · rintro ⟨f, hf_cont, hf_fred, ⟨t₀, ht₀, hft₀⟩⟩
    have hpos_n : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsq_cont : ContinuousOn (fun t => (f t) ^ 2) (Icc (0 : ℝ) n) := hf_cont.pow 2
    have hIpos : 0 < ∫ t in (0 : ℝ)..(n : ℝ), (f t) ^ 2 := by
      have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        hpos_n continuousOn_const hsq_cont (fun t _ => sq_nonneg (f t))
        ⟨t₀, ht₀, sq_pos_of_ne_zero hft₀⟩
      simpa using hlt
    let c : ℝ := (Real.sqrt (∫ t in (0 : ℝ)..(n : ℝ), (f t) ^ 2))⁻¹
    have hc_ne : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hIpos).ne'
    refine ⟨fun t => c * f t, ?_, ?_⟩
    · refine ⟨continuousOn_const.mul hf_cont, ?_, ⟨t₀, ht₀, mul_ne_zero hc_ne hft₀⟩⟩
      intro t ht
      have hrw : (fun s => K s t * (c * f s)) = (fun s => c * (K s t * f s)) := by
        ext s
        ring
      rw [hrw, intervalIntegral.integral_const_mul, hf_fred t ht]
      ring
    · have hrw : (fun t => (c * f t) ^ 2) = (fun t => c ^ 2 * (f t) ^ 2) := by
        ext t
        ring
      rw [hrw, intervalIntegral.integral_const_mul]
      have hc2 : c ^ 2 = (∫ t in (0 : ℝ)..(n : ℝ), (f t) ^ 2)⁻¹ := by
        dsimp [c]
        rw [inv_pow, Real.sq_sqrt hIpos.le]
      rw [hc2, inv_mul_cancel₀ hIpos.ne']
  · rintro ⟨f, hf, _⟩
    exact ⟨f, hf⟩

end OMA.P_mo_159285

theorem OMA.solution : type_of% @OMA.S_mo_159285.main := by
  intro n hn F K hK lam
  refine ⟨OMA.P_mo_159285.affineProductForm_holds n,
    OMA.P_mo_159285.geometricProductForm_holds n,
    fun f hf => OMA.P_mo_159285.fredholm_iff_differentialSystem hn F K hK lam f hf, ?_⟩
  intro hlam
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨C, hC0, hC⟩ := OMA.P_mo_159285.exists_field_bound F lam j
    exact ⟨C, hC0, fun x m t ht => OMA.P_mo_159285.term_norm_bound F lam j hC0 hC x m t ht⟩
  · intro j x t ht
    exact OMA.P_mo_159285.hasSum_term_flow F lam j x ht
  · intro j x
    exact ⟨OMA.P_mo_159285.flow_left F lam j x,
      fun t ht => OMA.P_mo_159285.flow_hasDerivWithinAt F lam j x ht,
      fun z hz0 hz => OMA.P_mo_159285.ode_unique_on_cell F lam j x z hz0 hz⟩
  · intro x
    exact OMA.P_mo_159285.matchingMatrix_mulVec F lam x
  · intro f hf
    exact OMA.P_mo_159285.fredholm_iff_existsUnique_endpoint hn F K hK hlam f hf
  · intro x hx
    exact OMA.P_mo_159285.exists_f_of_matchingMatrix_mulVec_eq_zero hn F K hK hlam x hx
  · exact OMA.P_mo_159285.det_eq_zero_iff_eigenfunction hn F K hK hlam
  · exact OMA.P_mo_159285.det_eq_zero_iff_normalized_eigenfunction hn F K hK hlam
