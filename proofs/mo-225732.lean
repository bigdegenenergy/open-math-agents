import OMAStatements.S_mo_225732

open OMA.S_mo_225732
open scoped Topology Pointwise

namespace OMA.P_mo_225732

lemma facets {I V : Type} [Finite I] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (A : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    (s : Set V) (hs : ∀ x, x ∈ s ↔ ∀ i, A i x ≤ b i)
    (u : V) (hu : ∀ i, A i u < b i)
    (hv : ∀ i, ∃ v, (∀ j, j ≠ i → A j v ≤ b j) ∧ b i < A i v) :
    (∀ i, Module.finrank ℝ (affineSpan ℝ {x | x ∈ s ∧ A i x = b i}).direction =
      Module.finrank ℝ V - 1) ∧
    Function.Injective (fun i => {x | x ∈ s ∧ A i x = b i}) := by
  classical
  have strict : ∀ i, ∃ w, A i w = b i ∧ ∀ j, j ≠ i → A j w < b j := by
    intro i
    obtain ⟨v, hvo, hvi⟩ := hv i
    let t := (b i - A i u) / (A i v - A i u)
    have hd : 0 < A i v - A i u := by linarith [hu i]
    have ht : 0 < t := div_pos (sub_pos.mpr (hu i)) hd
    have ht' : t < 1 := (div_lt_one hd).2 (by linarith)
    have he : t * (A i v - A i u) = b i - A i u := by
      exact (div_mul_cancel₀ _ hd.ne')
    refine ⟨(1-t) • u + t • v, ?_, ?_⟩
    · simp only [map_add, map_smul, smul_eq_mul]
      linarith
    · intro j hj
      simp only [map_add, map_smul, smul_eq_mul]
      nlinarith [mul_pos (sub_pos.mpr ht') (sub_pos.mpr (hu j)),
        mul_nonneg ht.le (sub_nonneg.mpr (hvo j hj))]
  have wm : ∀ i w, A i w = b i → (∀ j, j ≠ i → A j w < b j) → w ∈ s := by
    intro i w hwi hwo
    apply (hs w).2
    intro j
    by_cases h : j = i
    · subst j; exact hwi.le
    · exact (hwo j h).le
  constructor
  · intro i
    obtain ⟨w, hwi, hwo⟩ := strict i
    let F := {x | x ∈ s ∧ A i x = b i}
    have hw : w ∈ F := ⟨wm i w hwi hwo, hwi⟩
    have hne : A i ≠ 0 := by
      intro h
      have h1 := hu i
      rw [h, LinearMap.zero_apply] at h1
      rw [h, LinearMap.zero_apply] at hwi
      linarith
    have hk : (affineSpan ℝ F).direction = LinearMap.ker (A i) := by
      apply le_antisymm
      · rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
        rintro x ⟨a, ha, c, hc, rfl⟩
        change A i (a - c) = 0
        rw [map_sub, ha.2, hc.2, sub_self]
      · intro v hv'
        have hvi : A i v = 0 := hv'
        have ev : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, ∀ j, j ≠ i → A j w + t * A j v < b j := by
          apply Filter.eventually_all.2
          intro j
          by_cases hj : j = i
          · exact Filter.Eventually.of_forall (fun _ h => (h hj).elim)
          · have hcont : Continuous (fun t : ℝ => A j w + t * A j v) := by fun_prop
            have hlim : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), A j w + t * A j v < b j :=
              hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hwo j hj)
            exact (hlim.filter_mono nhdsWithin_le_nhds).mono (fun _ h _ => h)
        obtain ⟨t, ht, hpos⟩ := (ev.and self_mem_nhdsWithin).exists
        have ht0 : t ≠ 0 := ne_of_gt hpos
        have hz : w + t • v ∈ F := by
          have hzi : A i (w + t • v) = b i := by simp [hwi, hvi]
          refine ⟨wm i _ hzi (fun j hj => ?_), hzi⟩
          simpa using ht j hj
        have hd := AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ F hz) (subset_affineSpan ℝ F hw)
        have htv : t • v ∈ (affineSpan ℝ F).direction := by
          change (w + t • v) - w ∈ _ at hd
          simpa only [add_sub_cancel_left] using hd
        simpa [smul_smul, ht0] using ((affineSpan ℝ F).direction.smul_mem t⁻¹ htv)
    change Module.finrank ℝ (affineSpan ℝ F).direction = _
    rw [hk]
    have he := Module.Dual.finrank_ker_add_one_of_ne_zero hne
    omega
  · intro i j he
    by_contra hij
    obtain ⟨w, hwi, hwo⟩ := strict i
    have hi : w ∈ {x | x ∈ s ∧ A i x = b i} := ⟨wm i w hwi hwo, hwi⟩
    have hj : w ∈ {x | x ∈ s ∧ A j x = b j} := by
      change w ∈ (fun i => {x | x ∈ s ∧ A i x = b i}) j
      rw [← he]
      exact hi
    exact (ne_of_lt (hwo j (Ne.symm hij))) hj.2

end OMA.P_mo_225732
open OMA.P_mo_225732

theorem OMA.solution : type_of% @OMA.S_mo_225732.main := by
  classical
  intro P _ _ _
  have hpoly : chainPolytope P = {g | (∀ p, 0 ≤ g p) ∧
      ∀ c : Finset P, IsMaxChain (· ≤ ·) (c : Set P) → ∑ p ∈ c, g p ≤ 1} := by
    ext g
    constructor
    · intro h
      exact ⟨h.1, fun c hc => h.2 c hc.1⟩
    · intro h
      refine ⟨h.1, ?_⟩
      intro c hc
      obtain ⟨M, hM, hsub⟩ := hc.exists_maxChain
      let d := M.toFinite.toFinset
      have hd : (d : Set P) = M := Set.Finite.coe_toFinset _
      have hc' : c ⊆ d := Finset.coe_subset.mp (hd ▸ hsub)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hc' (fun p _ _ => h.1 p)).trans
        (h.2 d (hd.symm ▸ hM))
  have hn : ∀ p : P, ∃ g : P → ℝ, (∀ q, q ≠ p → 0 ≤ g q) ∧
      (∀ c : Finset P, IsMaxChain (· ≤ ·) (c : Set P) → ∑ q ∈ c, g q ≤ 1) ∧ g p < 0 := by
    intro p
    refine ⟨fun q => if q = p then -1 else 0, ?_, ?_, by simp⟩
    · intro q hq; simp [hq]
    · intro c _
      refine le_trans (Finset.sum_nonpos fun q _ => ?_) (by norm_num)
      split <;> norm_num
  have hc : ∀ c : Finset P, IsMaxChain (· ≤ ·) (c : Set P) → ∃ g : P → ℝ,
      (∀ q, 0 ≤ g q) ∧ (∀ c' : Finset P, IsMaxChain (· ≤ ·) (c' : Set P) →
      c' ≠ c → ∑ q ∈ c', g q ≤ 1) ∧ 1 < ∑ q ∈ c, g q := by
    intro c h
    have hpos : 0 < c.card := Finset.card_pos.mpr (by exact h.nonempty_iff.mp inferInstance)
    let r : ℝ := (c.card : ℝ) - 1/2
    have hr : 0 < r := by
      unfold r
      have : (1 : ℝ) ≤ c.card := by exact_mod_cast hpos
      linarith
    have sum_formula (d : Finset P) :
        (∑ q ∈ d, if q ∈ c then 1/r else 0) = ((d ∩ c).card : ℝ) / r := by
      rw [← Finset.sum_filter]
      simp [div_eq_mul_inv, Finset.filter_mem_eq_inter]
    refine ⟨fun q => if q ∈ c then 1/r else 0, ?_, ?_, ?_⟩
    · intro q; dsimp; split <;> positivity
    · intro d hd hdc
      have hh : ¬ c ⊆ d := fun hh => hdc (Finset.coe_injective (h.2 hd.1 (Finset.coe_subset.mpr hh))).symm
      have hi : (d ∩ c).card < c.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun he => hh (he ▸ Finset.inter_subset_left)⟩)
      rw [sum_formula, div_le_one hr]
      have : ((d ∩ c).card : ℝ) + 1 ≤ c.card := by exact_mod_cast hi
      unfold r; linarith
    · rw [sum_formula, Finset.inter_self, one_lt_div hr]
      unfold r; linarith
  let I := P ⊕ {c : Finset P // IsMaxChain (· ≤ ·) (c : Set P)}
  let A : I → (P → ℝ) →ₗ[ℝ] ℝ := Sum.elim
    (fun p => -LinearMap.proj p) (fun c => ∑ p ∈ c.1, LinearMap.proj p)
  let b : I → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  have ha (p : P) (g : P → ℝ) : A (Sum.inl p) g = -g p := by simp [A]
  have hb (c : {c : Finset P // IsMaxChain (· ≤ ·) (c : Set P)}) (g : P → ℝ) :
      A (Sum.inr c) g = ∑ p ∈ c.1, g p := by simp [A, LinearMap.sum_apply]
  have hs : ∀ g, g ∈ chainPolytope P ↔ ∀ i, A i g ≤ b i := by
    intro g; rw [hpoly]
    constructor
    · intro h i; cases i with
      | inl p => simpa [ha, b] using h.1 p
      | inr c => simpa [hb, b] using h.2 c.1 c.2
    · intro h
      exact ⟨fun p => by simpa [ha, b] using h (Sum.inl p),
        fun c hc => by simpa [hb, b] using h (Sum.inr ⟨c,hc⟩)⟩
  let u : P → ℝ := fun _ => 1 / (Fintype.card P + 1 : ℝ)
  have hu : ∀ i, A i u < b i := by
    intro i; cases i with
    | inl p => simp [ha, b, u]; positivity
    | inr c =>
      simp only [hb, b, Sum.elim_inr, u, Finset.sum_const, nsmul_eq_mul]
      have h : (c.1.card : ℝ) ≤ Fintype.card P := by exact_mod_cast c.1.card_le_univ
      have hp : (0 : ℝ) < Fintype.card P + 1 := by positivity
      rw [mul_one_div, div_lt_one hp]; linarith
  have hv : ∀ i, ∃ v, (∀ j, j ≠ i → A j v ≤ b j) ∧ b i < A i v := by
    intro i; cases i with
    | inl p =>
      obtain ⟨g, hg, hg', hg''⟩ := hn p
      refine ⟨g, ?_, by simpa [ha, b] using hg''⟩
      intro j hj; cases j with
      | inl q => simpa [ha, b] using hg q (fun h => hj (congrArg Sum.inl h))
      | inr c => simpa [hb, b] using hg' c.1 c.2
    | inr c =>
      obtain ⟨g,hg,hg',hg''⟩ := hc c.1 c.2
      refine ⟨g, ?_, by simpa [hb,b] using hg''⟩
      intro j hj; cases j with
      | inl p => simpa [ha,b] using hg p
      | inr d => simpa [hb,b] using hg' d.1 d.2 (fun h => hj (congrArg Sum.inr (Subtype.ext h)))
  letI : Finite I := inferInstanceAs (Finite (P ⊕ {c : Finset P // IsMaxChain (· ≤ ·) (c : Set P)}))
  obtain ⟨hdim, hinj⟩ := facets A b _ hs u hu hv
  refine ⟨hpoly, ?_, ?_, hn, hc, ?_⟩
  · intro p
    have hf : {x | x ∈ chainPolytope P ∧ A (Sum.inl p) x = b (Sum.inl p)} =
        {g | g ∈ chainPolytope P ∧ g p = 0} := by ext x; simp [ha,b]
    have H := hdim (Sum.inl p)
    rw [hf, Module.finrank_fintype_fun_eq_card] at H
    exact H
  · intro c h
    have hf : {x | x ∈ chainPolytope P ∧ A (Sum.inr ⟨c,h⟩) x = b (Sum.inr ⟨c,h⟩)} =
        {g | g ∈ chainPolytope P ∧ ∑ p ∈ c, g p = 1} := by ext x; simp [hb,b]
    have H := hdim (Sum.inr ⟨c,h⟩)
    rw [hf, Module.finrank_fintype_fun_eq_card] at H
    exact H
  · convert hinj using 1
    funext i
    cases i <;> simp [ha,hb,b]
