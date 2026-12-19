import OMAStatements.S_mo_279723

open OMA.S_mo_279723 Set Filter
open scoped ContDiff Topology BigOperators

namespace OMA.P_mo_279723

theorem onAxis (x : V) (hx : x.1 = 0) :
    x ∈ closure {y : V | y.1 * y.2 < 0} := by
  rcases x with ⟨u, v⟩
  change u = 0 at hx
  subst u
  rw [Metric.mem_closure_iff]
  intro e he
  have h : 0 < e / 2 := by linarith
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · refine ⟨(e / 2, v), mul_neg_of_pos_of_neg h hv, ?_⟩
    simp [Prod.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith : -(e / 2) ≤ 0), h.le,
      abs_of_pos h, he, show e / 2 < e by linarith]
  · refine ⟨(e / 2, -(e / 2)), mul_neg_of_pos_of_neg h (neg_neg_of_pos h), ?_⟩
    simp [Prod.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith : -(e / 2) ≤ 0), h.le,
      abs_of_pos h, he, show e / 2 < e by linarith]
  · refine ⟨(-(e / 2), v), mul_neg_of_neg_of_pos (neg_neg_of_pos h) hv, ?_⟩
    simp [Prod.dist_eq, Real.dist_eq, abs_of_nonneg h.le, he, show e / 2 < e by linarith]

theorem glueDerivative {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : V → F} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h : ∀ x : V, x.1 = 0 → f x = g x ∧ fderiv ℝ f x = fderiv ℝ g x) (x : V) :
    HasFDerivAt (fun y : V => if 0 < y.1 then f y else g y)
      (if 0 < x.1 then fderiv ℝ f x else fderiv ℝ g x) x := by
  rcases lt_trichotomy x.1 0 with hn | hz | hp
  · rw [if_neg hn.not_gt]
    apply (hg x).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const hn] with y hy
    exact if_neg hy.not_gt
  · rw [if_neg (by simp [hz])]
    have hx : (if 0 < x.1 then f x else g x) = g x := if_neg (by simp [hz])
    have hl : HasFDerivWithinAt (fun y : V => if 0 < y.1 then f y else g y)
        (fderiv ℝ g x) {y : V | 0 < y.1} x :=
      (((hf x).hasFDerivAt.hasFDerivWithinAt).congr
        (fun _ hy => if_pos hy) (hx.trans (h x hz).1.symm)).congr_fderiv (h x hz).2
    have hr : HasFDerivWithinAt (fun y : V => if 0 < y.1 then f y else g y)
        (fderiv ℝ g x) ({y : V | 0 < y.1}ᶜ) x :=
      ((hg x).hasFDerivAt.hasFDerivWithinAt).congr (fun _ hy => if_neg hy) hx
    exact (hl.union hr).hasFDerivAt (by simp)
  · rw [if_pos hp]
    apply (hf x).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt hp] with y hy
    exact if_pos hy

theorem glueSmoothNat (n : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : V → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : EqOn f g {y : V | y.1 * y.2 < 0}) :
    ContDiff ℝ n (fun y : V => if 0 < y.1 then f y else g y) := by
  have hf' := (contDiff_infty_iff_fderiv.mp hf).2
  have hg' := (contDiff_infty_iff_fderiv.mp hg).2
  have h' : EqOn (fderiv ℝ f) (fderiv ℝ g) {y : V | y.1 * y.2 < 0} := by
    intro y hy
    have ho : IsOpen {z : V | z.1 * z.2 < 0} :=
      isOpen_lt (continuous_fst.mul continuous_snd) continuous_const
    have hey : f =ᶠ[𝓝 y] g := Filter.mem_of_superset (ho.mem_nhds hy) h
    exact hey.fderiv_eq
  have hd := glueDerivative (contDiff_infty_iff_fderiv.mp hf).1
    (contDiff_infty_iff_fderiv.mp hg).1 fun x hx =>
      ⟨h.closure hf.continuous hg.continuous (onAxis x hx),
        h'.closure hf'.continuous hg'.continuous (onAxis x hx)⟩
  cases n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt)
  | succ n =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    have he := funext fun x => (hd x).fderiv
    rw [he]
    exact glueSmoothNat n hf' hg' h'
termination_by n

theorem splitInvariant {f : V → ℝ} (hf : invariant f) :
    compatible (branches f) ∧ joinSheets (branches f) = f := by
  obtain ⟨hs, ha, hw⟩ := hf
  have hp : ContDiff ℝ ∞ (branches f).1 := hs.comp (by fun_prop)
  have hn : ContDiff ℝ ∞ (branches f).2 := hs.comp (by fun_prop)
  have pos (u v : ℝ) (hu : 0 < u) : f (u, v) = (branches f).1 (u * v) := by
    simpa [branches, ne_of_gt hu, mul_comm u v] using (ha u hu 1 (u * v))
  have neg (u v : ℝ) (hu : u < 0) : f (u, v) = (branches f).2 (u * v) := by
    have hh := ha (-u) (neg_pos.mpr hu) (-1) (-(u * v))
    have he : -(u * v) / -u = v := by
      field_simp [ne_of_lt hu]
    simpa [branches, he] using hh
  have he : EqOn (branches f).1 (branches f).2 (Iio 0) := by
    intro s hs
    exact (hw 1 s).symm.trans (by simpa using neg s 1 hs)
  have hc : ∀ s ≤ 0, (branches f).1 s = (branches f).2 s := by
    intro s hs
    exact he.closure hp.continuous hn.continuous (by rwa [closure_Iio])
  have hzero : f (0, 0) = (branches f).1 0 := by
    have h : EqOn (fun t : ℝ => f (t, 0)) (fun _ => (branches f).1 0) (Ioi 0) :=
      fun t ht => by simpa using pos t 0 ht
    exact h.closure (by fun_prop) continuous_const (by rw [closure_Ioi]; exact self_mem_Ici)
  refine ⟨⟨hp, hn, hc⟩, ?_⟩
  funext x
  obtain ⟨u, v⟩ := x
  change (if 0 < u then (branches f).1 (u * v) else (branches f).2 (u * v)) = f (u, v)
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [if_neg hu.not_gt, neg u v hu]
  · simp only [lt_irrefl, zero_mul, if_false]
    rw [← hw 0 v]
    rcases lt_trichotomy v 0 with hv | rfl | hv
    · simpa using (neg v 0 hv).symm
    · rw [hzero, hc 0 le_rfl]
    · rw [pos v 0 hv, mul_zero, hc 0 le_rfl]
  · rw [if_pos hu, pos u v hu]

theorem joinCompatible {p : (ℝ → ℝ) × (ℝ → ℝ)} (hp : compatible p) :
    invariant (joinSheets p) ∧ branches (joinSheets p) = p := by
  obtain ⟨hp, hq, he⟩ := hp
  have hm : ContDiff ℝ ∞ (fun x : V => x.1 * x.2) := by fun_prop
  refine ⟨⟨contDiff_infty.mpr (fun n => glueSmoothNat n (hp.comp hm) (hq.comp hm)
    (fun x hx => he _ hx.le)), ?_, ?_⟩, ?_⟩
  · intro a ha u v
    have h : (a * u) * (v / a) = u * v := by
      field_simp [ne_of_gt ha]
    simp [joinSheets, h, mul_pos_iff_of_pos_left ha]
  · intro u v
    simp only [joinSheets, mul_comm v u]
    split <;> split <;> first | rfl | apply he | apply (he _ _).symm
    all_goals first
      | exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      | exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · apply Prod.ext <;> funext s <;> simp [branches, joinSheets]

theorem notGenerated :
    ¬ ∃ (n : ℕ) (g : Fin n → ℝ → ℝ),
      (∀ i, ContDiff ℝ ∞ (g i) ∧ ∀ t ≤ 0, g i t = 0) ∧
      ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (∀ t ≤ 0, h t = 0) →
        ∃ a : Fin n → ℝ → ℝ, (∀ i, Continuous (a i)) ∧
          ∀ t, h t = ∑ i, a i t * g i t := by
  rintro ⟨n, g, hg, hgen⟩
  have hd (i : Fin n) := (contDiff_infty_iff_deriv.mp (hg i).1).2
  have hz (i : Fin n) : ∀ t ≤ 0, deriv (g i) t = 0 := by
    have he : EqOn (deriv (g i)) (fun _ => (0 : ℝ)) (Iio 0) := by
      intro t ht
      have h : g i =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.mem_of_superset (isOpen_Iio.mem_nhds ht) fun s hs => (hg i).2 s hs.le
      simpa using h.deriv_eq
    intro t ht
    exact he.closure (hd i).continuous continuous_const (by rwa [closure_Iio])
  choose a ha he using fun i => hgen (deriv (g i)) (hd i) (hz i)
  let G (t : ℝ) (i : Fin n) := g i t
  let D (t : ℝ) (i : Fin n) := deriv (g i) t
  have dG (t : ℝ) : HasDerivAt G (D t) t :=
    hasDerivAt_pi.mpr fun i =>
      ((contDiff_infty_iff_deriv.mp (hg i).1).1 t).hasDerivAt
  let B (t : ℝ) := ∑ i, ∑ j, ‖a i j t‖
  have hB : Continuous B := by
    dsimp only [B]
    fun_prop
  obtain ⟨K, hK⟩ := bddAbove_def.mp
    (isCompact_Icc.bddAbove_image (f := B) (K := Icc (0 : ℝ) 1) hB.continuousOn)
  have bound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖D t‖ ≤ max K 0 * ‖G t‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    change ‖deriv (g i) t‖ ≤ _
    rw [he i]
    calc
      ‖∑ j, a i j t * g j t‖ ≤ ∑ j, ‖a i j t * g j t‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖a i j t‖ * ‖G t‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (G t) j) (norm_nonneg _)
      _ ≤ max K 0 * ‖G t‖ := by
        rw [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (Finset.single_le_sum (f := fun k => ∑ j, ‖a k j t‖)
          (fun _ _ => by positivity) (Finset.mem_univ i)).trans
          ((hK _ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩).trans (le_max_left _ _))
  have hG : G 1 = 0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun t _ => (dG t).continuousAt.continuousWithinAt)
    (fun t _ => (dG t).hasDerivWithinAt)
    (funext fun i => (hg i).2 0 le_rfl) bound 1 (by constructor <;> norm_num)
  obtain ⟨b, _, hb⟩ := hgen expNegInvGlue expNegInvGlue.contDiff
    (fun _ => expNegInvGlue.zero_of_nonpos)
  have hh := hb 1
  have hz' (i : Fin n) : g i 1 = 0 := congrFun hG i
  apply ne_of_gt (expNegInvGlue.pos_of_pos zero_lt_one)
  simpa only [hz', mul_zero, Finset.sum_const_zero] using hh

end OMA.P_mo_279723

open OMA.P_mo_279723

theorem OMA.solution : type_of% @OMA.S_mo_279723.main := by
  refine ⟨fun _ hf => splitInvariant hf, fun _ hp => joinCompatible hp, ?_, notGenerated⟩
  intro f hf
  obtain ⟨⟨hp, hq, _⟩, he⟩ := splitInvariant hf
  refine ⟨_, _, hp.add hq, hp.mul hq, ?_⟩
  intro x
  rw [← congrFun he x]
  unfold joinSheets
  split <;> ring
