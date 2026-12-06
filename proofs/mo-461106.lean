import OMAStatements.S_mo_461106

open OMA.S_mo_461106

namespace OMA.P_mo_461106

open Set Metric Filter Topology

lemma openPoly_sub (n : ℕ) :
    {z : Fin n → ℂ | ∀ i, ‖z i‖ < 1} ⊆ interior (closedPolydisc n) := by
  apply interior_maximal (fun z hz i => (hz i).le)
  have : {z : Fin n → ℂ | ∀ i, ‖z i‖ < 1} = ⋂ i, {z | ‖z i‖ < 1} := by ext; simp
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

lemma torus_closed (n : ℕ) : IsClosed (torus n) := by
  have : torus n = ⋂ i, {z : Fin n → ℂ | ‖z i‖ = 1} := by ext; simp [torus]
  rw [this]
  exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const

lemma poly_bdd (n : ℕ) : Bornology.IsBounded (closedPolydisc n) :=
  (isBounded_closedBall (x := (0 : Fin n → ℂ)) (r := 1)).subset (fun z hz => by
    rw [mem_closedBall_zero_iff]; exact (pi_norm_le_iff_of_nonneg zero_le_one).2 hz)

lemma torus_sub (n : ℕ) : torus n ⊆ closedPolydisc n := fun z hz i => (hz i).le

lemma u_eq_one (u : ℂ) (h1 : ‖u‖ ≤ 1) (h2 : 1 ≤ u.re) : u = 1 := by
  have hsq := Complex.sq_norm u
  rw [Complex.normSq_apply] at hsq
  have hre : u.re ≤ ‖u‖ := Complex.re_le_norm u
  have hn : 0 ≤ ‖u‖ := norm_nonneg u
  have h3 : u.im * u.im ≤ 0 := by nlinarith
  have h4 : u.im = 0 := mul_self_eq_zero.mp (le_antisymm h3 (mul_self_nonneg _))
  apply Complex.ext
  · simp; linarith
  · simpa using h4

lemma bound (n : ℕ) (f : (Fin n → ℂ) → ℂ) (hf : f ∈ A n) (z : Fin n → ℂ)
    (hz : z ∈ closedPolydisc n) :
    ‖f z‖ ≤ sSup ((fun w : Fin n → ℂ => ‖f w‖) '' torus n) := by
  set M := sSup ((fun w : Fin n → ℂ => ‖f w‖) '' torus n) with hM
  have hcont : ContinuousOn f (closedPolydisc n) := hf.1
  have hdiff : DifferentiableOn ℂ f (interior (closedPolydisc n)) := hf.2
  have htc : IsCompact (torus n) :=
    isCompact_of_isClosed_isBounded (torus_closed n) ((poly_bdd n).subset (torus_sub n))
  have hbdd : BddAbove ((fun w : Fin n → ℂ => ‖f w‖) '' torus n) :=
    (htc.image_of_continuousOn ((hcont.mono (torus_sub n)).norm)).bddAbove
  have hdA : ∀ w : Fin n → ℂ, (∀ i, ‖w i‖ < 1) → DifferentiableAt ℂ f w := fun w hw =>
    hdiff.differentiableAt (isOpen_interior.mem_nhds (openPoly_sub n hw))
  -- diagonal slice
  have diag : ∀ u ∈ torus n, ∀ l : ℂ, ‖l‖ ≤ 1 → ‖f (l • u)‖ ≤ M := by
    intro u hu l hl
    have hnorm : ∀ m : ℂ, ∀ i, ‖(m • u) i‖ = ‖m‖ := by
      intro m i; simp [Pi.smul_apply, hu i]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun m : ℂ => f (m • u))
      (U := ball (0 : ℂ) 1) isBounded_ball ⟨?_, ?_⟩ ?_ ?_
    · intro m hm
      rw [mem_ball_zero_iff] at hm
      have := hdA (m • u) (fun i => by rw [hnorm]; exact hm)
      exact (this.comp m ((differentiable_id.smul_const u) m)).differentiableWithinAt
    · rw [closure_ball 0 one_ne_zero]
      refine hcont.comp (continuous_id.smul continuous_const).continuousOn ?_
      intro m hm i
      rw [mem_closedBall_zero_iff] at hm
      show ‖(m • u) i‖ ≤ 1
      rw [hnorm]; exact hm
    · intro m hm
      rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hm
      apply le_csSup hbdd
      refine mem_image_of_mem _ ?_
      intro i; rw [hnorm]; exact hm
    · rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff]; exact hl
  -- radius r
  have rbound : ∀ r : ℝ, 0 < r → r < 1 → ∀ w : Fin n → ℂ, (∀ j, ‖w j‖ ≤ r) → ‖f w‖ ≤ M := by
    intro r hr0 hr1
    have Q : ∀ m : ℕ, ∀ w : Fin n → ℂ, (∀ j, ‖w j‖ ≤ r) →
        (∀ j : Fin n, m ≤ j.val → ‖w j‖ = r) → ‖f w‖ ≤ M := by
      intro m
      induction m with
      | zero =>
        intro w _ hw2
        have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
        have hu : ((r : ℂ)⁻¹ • w) ∈ torus n := by
          intro i
          simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hr0]
          rw [hw2 i (Nat.zero_le _)]; field_simp
        have := diag _ hu (r : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hr1.le)
        rwa [smul_inv_smul₀ hrC] at this
      | succ m ih =>
        intro w hw1 hw2
        by_cases hm : m < n
        · set i : Fin n := ⟨m, hm⟩ with hi
          have hupd : ∀ ζ : ℂ, ‖ζ‖ ≤ r → ∀ j, ‖Function.update w i ζ j‖ ≤ r := by
            intro ζ hζ j
            by_cases hj : j = i
            · subst hj; simpa using hζ
            · rw [Function.update_of_ne hj]; exact hw1 j
          have key := Complex.norm_le_of_forall_mem_frontier_norm_le
            (f := fun ζ : ℂ => f (Function.update w i ζ)) (U := ball (0 : ℂ) r) isBounded_ball
            (C := M) ?_ ?_ (z := w i) ?_
          · simpa using key
          · apply DifferentiableOn.diffContOnCl
            rw [closure_ball 0 hr0.ne']
            intro ζ hζ
            rw [mem_closedBall_zero_iff] at hζ
            have := hdA (Function.update w i ζ) (fun j => lt_of_le_of_lt (hupd ζ hζ j) hr1)
            exact (this.comp ζ (hasFDerivAt_update (𝕜 := ℂ) w ζ).differentiableAt).differentiableWithinAt
          · intro ζ hζ
            rw [frontier_ball 0 hr0.ne', mem_sphere_zero_iff_norm] at hζ
            apply ih _ (hupd ζ hζ.le)
            intro j hj
            by_cases hji : j = i
            · subst hji; simpa using hζ
            · rw [Function.update_of_ne hji]
              apply hw2 j
              have : j.val ≠ m := fun h => hji (Fin.ext (by simp [hi, h]))
              omega
          · rw [closure_ball 0 hr0.ne', mem_closedBall_zero_iff]; exact hw1 i
        · apply ih w hw1
          intro j hj
          exact absurd j.isLt (by omega)
    intro w hw
    exact Q n w hw (fun j hj => absurd j.isLt (by omega))
  -- limit r → 1
  have ht : Tendsto (fun r : ℝ => f ((r : ℂ) • z)) (𝓝[<] 1) (𝓝 (f z)) := by
    have h1 : Tendsto (fun r : ℝ => (r : ℂ) • z) (𝓝[<] 1) (𝓝[closedPolydisc n] z) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have : Tendsto (fun r : ℝ => (r : ℂ) • z) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) • z)) :=
          ((Complex.continuous_ofReal.smul continuous_const).tendsto 1)
        simp only [Complex.ofReal_one, one_smul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
        intro i
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr.1]
        nlinarith [hz i, hr.1, hr.2, norm_nonneg (z i)]
    exact (hcont z hz).tendsto.comp h1
  apply le_of_tendsto (continuous_norm.tendsto _ |>.comp ht)
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  apply rbound r hr.1 hr.2
  intro j
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr.1]
  nlinarith [hz j, hr.1, hr.2, norm_nonneg (z j)]

end OMA.P_mo_461106

open OMA.P_mo_461106 in
theorem OMA.solution : type_of% @OMA.S_mo_461106.main := by
  intro n
  apply Set.Subset.antisymm
  · apply Set.sInter_subset_of_mem
    refine ⟨torus_closed n, torus_sub n, ?_⟩
    intro f hf z hz
    exact bound n f hf z hz
  · intro p hp
    rw [ShilovBoundary, Set.mem_sInter]
    rintro E ⟨hEc, hEsub, hEb⟩
    by_contra hpE
    set f : (Fin n → ℂ) → ℂ := fun z => Complex.exp (∑ i, (starRingEnd ℂ) (p i) * z i) with hfdef
    have hfd : Differentiable ℂ f := by rw [hfdef]; fun_prop
    have hfA : f ∈ A n := ⟨hfd.continuous.continuousOn, hfd.differentiableOn⟩
    have hnf : ∀ z, ‖f z‖ = Real.exp (∑ i, ((starRingEnd ℂ) (p i) * z i).re) := by
      intro z; simp [hfdef, Complex.norm_exp, Complex.re_sum]
    have hpp : ∀ i, ((starRingEnd ℂ) (p i) * p i).re = 1 := by
      intro i
      have h1 : (starRingEnd ℂ) (p i) * p i = ((Complex.normSq (p i) : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      rw [h1, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hp i]; norm_num
    have hle : ∀ w ∈ closedPolydisc n, ∀ i, ((starRingEnd ℂ) (p i) * w i).re ≤ 1 := by
      intro w hw i
      calc ((starRingEnd ℂ) (p i) * w i).re ≤ ‖(starRingEnd ℂ) (p i) * w i‖ := Complex.re_le_norm _
        _ = ‖w i‖ := by rw [norm_mul, Complex.norm_conj, hp i, one_mul]
        _ ≤ 1 := hw i
    have hstrict : ∀ w ∈ closedPolydisc n, w ≠ p → ‖f w‖ < ‖f p‖ := by
      intro w hw hne
      rw [hnf, hnf, Real.exp_lt_exp]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      apply Finset.sum_lt_sum
      · intro j _; rw [hpp]; exact hle w hw j
      · refine ⟨i, Finset.mem_univ _, ?_⟩
        rw [hpp]
        by_contra hcon
        replace hcon := not_lt.mp hcon
        have hu := u_eq_one _ (by rw [norm_mul, Complex.norm_conj, hp i, one_mul]; exact hw i) hcon
        apply hi
        have h2 : p i * (starRingEnd ℂ) (p i) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hp i]; norm_num
        calc w i = (p i * (starRingEnd ℂ) (p i)) * w i := by rw [h2, one_mul]
          _ = p i * ((starRingEnd ℂ) (p i) * w i) := by ring
          _ = p i := by rw [hu, mul_one]
    have hpD : p ∈ closedPolydisc n := torus_sub n hp
    have hmain := hEb f hfA p hpD
    have hcomp : IsCompact E :=
      Metric.isCompact_of_isClosed_isBounded hEc ((poly_bdd n).subset hEsub)
    rcases E.eq_empty_or_nonempty with hE | hne
    · rw [hE, Set.image_empty, Real.sSup_empty] at hmain
      have : 0 < ‖f p‖ := by rw [hnf]; exact Real.exp_pos _
      linarith
    · obtain ⟨w, hwE, hmax⟩ := hcomp.exists_isMaxOn hne
        (hfd.continuous.norm.continuousOn)
      have hs : sSup ((fun w : Fin n → ℂ => ‖f w‖) '' E) ≤ ‖f w‖ := by
        apply csSup_le (hne.image _)
        rintro _ ⟨x, hx, rfl⟩
        exact isMaxOn_iff.mp hmax x hx
      have hwp : w ≠ p := fun h => hpE (h ▸ hwE)
      have := hstrict w (hEsub hwE) hwp
      linarith
