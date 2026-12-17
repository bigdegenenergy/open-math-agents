import OMAStatements.S_mo_145781

namespace OMA.P_mo_145781

open OMA.S_mo_145781
open Set Filter Asymptotics
open scoped ContDiff Topology

private abbrev interval := Ioo (-2 : ℝ) 2
private abbrev Point := ↥interval
private abbrev Jet := ℕ → Point → ℝ

private def origin : Point := ⟨0, by constructor <;> norm_num⟩
private def endpoint : Point := ⟨1, by constructor <;> norm_num⟩

private def remainder (u : Jet) (j : ℕ) (x y : Point) : ℝ :=
  u j y - u j x - ((y : ℝ) - x) * u (j + 1) x

/-- Bounds and quadratic remainders are closed conditions in the product of jet values. -/
private def jetBall (M : ℕ → ℝ) : Set Jet :=
  {u | (∀ j x, ‖u j x‖ ≤ M j) ∧
    ∀ j x y, ‖remainder u j x y‖ ≤ M (j + 2) * ‖(y : ℝ) - x‖ ^ 2}

private theorem compact_jetBall (M : ℕ → ℝ) : IsCompact (jetBall M) := by
  apply IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun j : ℕ => isCompact_univ_pi fun _ : Point =>
      isCompact_closedBall (0 : ℝ) (M j))
  · have heval (j : ℕ) (x : Point) : Continuous (fun u : Jet => u j x) :=
      (continuous_apply x).comp (continuous_apply j)
    have hr (j : ℕ) (x y : Point) : Continuous (fun u => remainder u j x y) :=
      ((heval j y).sub (heval j x)).sub (continuous_const.mul (heval (j + 1) x))
    change IsClosed ({u : Jet | (∀ j x, ‖u j x‖ ≤ M j) ∧
      ∀ j x y, ‖remainder u j x y‖ ≤ M (j + 2) * ‖(y : ℝ) - x‖ ^ 2})
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun j => isClosed_iInter fun x =>
      isClosed_le (heval j x).norm continuous_const).inter
      (isClosed_iInter fun j => isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le (hr j x y).norm continuous_const)
  · intro u hu j _ x _
    simpa [Metric.mem_closedBall, dist_zero_right] using hu.1 j x

private theorem convex_jetBall (M : ℕ → ℝ) : Convex ℝ (jetBall M) := by
  intro u hu v hv a b ha hb hab
  have bound (p q C : ℝ) (hp : ‖p‖ ≤ C) (hq : ‖q‖ ≤ C) :
      ‖a * p + b * q‖ ≤ C := calc
    _ ≤ ‖a * p‖ + ‖b * q‖ := norm_add_le ..
    _ = a * ‖p‖ + b * ‖q‖ := by simp [norm_mul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * C + b * C := add_le_add (mul_le_mul_of_nonneg_left hp ha)
      (mul_le_mul_of_nonneg_left hq hb)
    _ = C := by rw [← add_mul, hab, one_mul]
  constructor
  · intro j x
    exact bound _ _ _ (hu.1 j x) (hv.1 j x)
  · intro j x y
    have heq : remainder (a • u + b • v) j x y =
        a * remainder u j x y + b * remainder v j x y := by
      simp only [remainder, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact bound _ _ _ (hu.2 j x y) (hv.2 j x y)

private theorem neg_mem_jetBall {M : ℕ → ℝ} {u : Jet} (hu : u ∈ jetBall M) :
    -u ∈ jetBall M := by
  constructor
  · intro j x
    simpa only [Pi.neg_apply, norm_neg] using hu.1 j x
  · intro j x y
    have heq : remainder (-u) j x y = -remainder u j x y := by
      simp only [remainder, Pi.neg_apply]
      ring
    rw [heq, norm_neg]
    exact hu.2 j x y

private noncomputable def extend (u : Jet) (j : ℕ) (x : ℝ) : ℝ :=
  if hx : x ∈ interval then u j ⟨x, hx⟩ else 0

private theorem extend_derivative {M : ℕ → ℝ} {u : Jet} (hu : u ∈ jetBall M)
    (j : ℕ) {x : ℝ} (hx : x ∈ interval) :
    HasDerivWithinAt (extend u j) (extend u (j + 1) x) interval x := by
  rw [hasDerivWithinAt_iff_isLittleO]
  apply Asymptotics.IsBigO.trans_isLittleO
    (g := fun y : ℝ => ‖y - x‖ ^ 2) _ (by
      exact (isLittleO_pow_sub_sub x (by omega : 1 < 2)).mono nhdsWithin_le_nhds)
  apply isBigO_iff.mpr
  refine ⟨M (j + 2), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  simpa only [extend, dif_pos hx, dif_pos hy, smul_eq_mul, norm_pow, norm_norm, remainder] using
    hu.2 j ⟨x, hx⟩ ⟨y, hy⟩

private theorem recover_jet {M : ℕ → ℝ} {u : Jet} (hu : u ∈ jetBall M) :
    ContDiffOn ℝ ∞ (extend u 0) interval ∧
      ∀ j x, x ∈ interval → iteratedDeriv j (extend u 0) x = extend u j x := by
  have huniq : UniqueDiffOn ℝ interval := isOpen_Ioo.uniqueDiffOn
  have heq (j : ℕ) : EqOn (iteratedDerivWithin j (extend u 0) interval) (extend u j) interval := by
    induction j with
    | zero => intro x _; simp
    | succ j ih =>
      intro x hx
      rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hx)]
      exact (extend_derivative hu j hx).derivWithin (huniq x hx)
  refine ⟨contDiffOn_of_differentiableOn_deriv (fun j _ x hx => ?_), fun j x hx => ?_⟩
  · exact ((extend_derivative hu j hx).differentiableWithinAt).congr (heq j) (heq j hx)
  · rw [← iteratedDerivWithin_of_isOpen isOpen_Ioo hx]
    exact heq j hx

private theorem flat_jet {M : ℕ → ℝ} (hqa : QuasianalyticWeight M)
    {u : Jet} (hu : u ∈ jetBall M) (h0 : ∀ j, u j origin = 0) : u 0 endpoint = 0 := by
  obtain ⟨hs, hj⟩ := recover_jet hu
  have h := hqa (extend u 0) hs ⟨1, 1, by norm_num, by norm_num, ?_⟩ ?_ endpoint.2
  · simpa only [extend, dif_pos endpoint.2, Pi.zero_apply] using h
  · intro j x hx
    simpa only [hj j x hx, extend, dif_pos hx, one_pow, one_mul] using hu.1 j ⟨x, hx⟩
  · intro j
    have hz : (0 : ℝ) ∈ interval := origin.2
    rw [hj j 0 hz, extend, dif_pos hz]
    exact h0 j

private theorem mem_jetBall_of_bounds {M : ℕ → ℝ} {g : ℝ → ℝ}
    (hs : ContDiffOn ℝ ∞ g interval)
    (hb : ∀ j x, x ∈ interval → ‖iteratedDeriv j g x‖ ≤ M j) :
    (fun j (x : Point) => iteratedDeriv j g x) ∈ jetBall M := by
  have hd (j : ℕ) {x : ℝ} (hx : x ∈ interval) :
      HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g x) x := by
    rw [iteratedDeriv_succ]
    have hj : (j : ℕ∞ω) < ∞ :=
      WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)
    have H := hs.differentiableOn_iteratedDerivWithin hj isOpen_Ioo.uniqueDiffOn
    have hd := (H.congr (iteratedDerivWithin_of_isOpen isOpen_Ioo).symm) x hx
    exact (hd.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hlip (j : ℕ) {x y : ℝ} (hx : x ∈ interval) (hy : y ∈ interval) :
      ‖iteratedDeriv j g y - iteratedDeriv j g x‖ ≤ M (j + 1) * ‖y - x‖ :=
    (convex_Ioo _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun _ hz => (hd j hz).hasDerivWithinAt) (hb (j + 1)) hx hy
  refine ⟨fun j x => hb j x x.2, fun j x y => ?_⟩
  let s := interval ∩ Metric.closedBall (x : ℝ) ‖(y : ℝ) - x‖
  have hx : (x : ℝ) ∈ s := ⟨x.2, Metric.mem_closedBall_self (norm_nonneg _)⟩
  have hy : (y : ℝ) ∈ s := ⟨y.2, by rw [Metric.mem_closedBall, dist_eq_norm]⟩
  let h := fun z : ℝ => iteratedDeriv j g z - (z - (x : ℝ)) * iteratedDeriv (j + 1) g x
  have hderiv (z : ℝ) (hz : z ∈ s) : HasDerivWithinAt h
      (iteratedDeriv (j + 1) g z - iteratedDeriv (j + 1) g x) s z := by
    have hp : HasDerivAt (fun y : ℝ => (y - (x : ℝ)) * iteratedDeriv (j + 1) g x)
        (iteratedDeriv (j + 1) g x) z := by
      simpa using (((hasDerivAt_id z).sub_const (x : ℝ)).mul_const (iteratedDeriv (j + 1) g x))
    exact ((hd j hz.1).sub hp).hasDerivWithinAt
  have hbound (z : ℝ) (hz : z ∈ s) :
      ‖iteratedDeriv (j + 1) g z - iteratedDeriv (j + 1) g x‖ ≤
        M (j + 2) * ‖(y : ℝ) - x‖ := by
    have hM : 0 ≤ M (j + 2) := (norm_nonneg _).trans (hb (j + 2) x x.2)
    exact (hlip (j + 1) x.2 hz.1).trans (mul_le_mul_of_nonneg_left
      (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz.2) hM)
  have H := ((convex_Ioo _ _).inter (convex_closedBall _ _)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound hx hy
  convert H using 1
  · congr 1
    simp only [h, remainder, sub_self, zero_mul, sub_zero]
    ring
  · ring

private def projection (n : ℕ) : Jet →ₗ[ℝ] (Fin n → ℝ) × ℝ where
  toFun u := (fun j => u j origin, u 0 endpoint)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem projection_continuous (n : ℕ) : Continuous (projection n) := by
  apply Continuous.prodMk
  · exact continuous_pi fun _ => (continuous_apply origin).comp (continuous_apply _)
  · exact (continuous_apply endpoint).comp (continuous_apply 0)

/-- Quasianalyticity and compactness rule out sufficiently long zero jets at a fixed nonzero endpoint value. -/
private theorem projection_missing {M : ℕ → ℝ} (hqa : QuasianalyticWeight M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (0, ε) ∉ projection n '' jetBall M := by
  let K := fun n : ℕ => {u ∈ jetBall M | (∀ j < n, u j origin = 0) ∧ u 0 endpoint = ε}
  have hmono : Antitone K := fun a b hab u hu =>
    ⟨hu.1, fun j hj => hu.2.1 j (hj.trans_le hab), hu.2.2⟩
  have heval (j : ℕ) (x : Point) : Continuous (fun u : Jet => u j x) :=
    (continuous_apply x).comp (continuous_apply j)
  have hclosed (n : ℕ) : IsClosed (K n) := by
    have hc : IsClosed ((⋂ j : ℕ, ⋂ _ : j < n, {u : Jet | u j origin = 0}) ∩
        {u : Jet | u 0 endpoint = ε}) :=
      (isClosed_iInter fun j => isClosed_iInter fun _ : j < n =>
        isClosed_eq (heval j origin) continuous_const).inter
        (isClosed_eq (heval 0 endpoint) continuous_const)
    simp only [K, Set.ofPred_and, Set.ofPred_forall]
    exact (compact_jetBall M).isClosed.inter hc
  have hempty : ∃ n, ¬ (K n).Nonempty := by
    by_contra! hn
    obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K (fun i => hmono (Nat.le_succ i)) hn
      ((compact_jetBall M).of_isClosed_subset (hclosed 0) (fun _ h => h.1)) hclosed
    have H (i : ℕ) : u ∈ K i := mem_iInter.mp hu i
    have hz := flat_jet hqa (H 0).1 (fun j => (H (j + 1)).2.1 j (Nat.lt_succ_self _))
    exact hε.ne' ((H 0).2.2.symm.trans hz)
  obtain ⟨N, hN⟩ := hempty
  refine ⟨N, fun n hn hmem => hN ?_⟩
  obtain ⟨u, hu, hp⟩ := hmem
  refine ⟨u, hmono hn ⟨hu, fun j hj => ?_, congrArg Prod.snd hp⟩⟩
  exact congrFun (congrArg Prod.fst hp) ⟨j, hj⟩

/-- Separate the missing point and normalize the separating functional by its endpoint coefficient. -/
private theorem approximate {M : ℕ → ℝ} (hM : ∀ j, 0 < M j)
    {n : ℕ} {ε : ℝ} (hε : 0 < ε) (hm : (0, ε) ∉ projection n '' jetBall M) :
    ∃ w : ℕ → ℝ, ∀ u ∈ jetBall M,
      ‖u 0 endpoint - ∑ j ∈ Finset.range n, w j * u j origin‖ < ε := by
  classical
  obtain ⟨L, b, hb, hb'⟩ := geometric_hahn_banach_closed_point
    ((convex_jetBall M).linear_image (projection n))
    (((compact_jetBall M).image (projection_continuous n)).isClosed) hm
  have hzero : (0 : Jet) ∈ jetBall M := by
    constructor
    · intro j x
      simpa using (hM j).le
    · intro j x y
      simpa [remainder] using mul_nonneg (hM (j + 2)).le (sq_nonneg ‖(y : ℝ) - x‖)
  let c := L (0, 1)
  have hscale (t : ℝ) : L (0, t) = t * c := by
    change L (0, t) = t • L (0, 1)
    rw [← L.map_smul]
    simp
  have hcb : b < ε * c := by rwa [hscale] at hb'
  have hb0 : 0 < b := by
    have := hb _ ⟨0, hzero, (projection n).map_zero⟩
    simpa using this
  have hc : 0 < c := pos_of_mul_pos_right (hb0.trans hcb) hε.le
  let a : Fin n → ℝ := fun j => L (Pi.single j 1, 0)
  let w : ℕ → ℝ := fun j => if hj : j < n then -(a ⟨j, hj⟩ / c) else 0
  refine ⟨w, fun u hu => ?_⟩
  have hL (v : Jet) :
      L (projection n v) = (∑ j : Fin n, a j * v j origin) + v 0 endpoint * c := by
    have he : projection n v =
        (∑ j : Fin n, v j origin • (Pi.single j 1, (0 : ℝ))) + (0, v 0 endpoint) := by
      ext1
      · change (fun j : Fin n => v j origin) = _
        simp only [Prod.fst_add, add_zero, Prod.fst_sum, Prod.smul_fst,
          ← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
      · simp [projection, Prod.snd_sum]
    rw [he, L.map_add, map_sum, hscale]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simpa only [a, smul_eq_mul, mul_comm] using L.map_smul (v j origin) (Pi.single j 1, 0)
  have hw : (∑ j ∈ Finset.range n, w j * u j origin) =
      -(∑ j : Fin n, a j * u j origin) / c := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [w, Fin.isLt, dite_true, ← Finset.sum_neg_distrib]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hp := hb _ ⟨u, hu, rfl⟩
  have hn := hb _ ⟨-u, neg_mem_jetBall hu, rfl⟩
  rw [map_neg, map_neg] at hn
  rw [hL] at hp hn
  have heq : u 0 endpoint - (∑ j ∈ Finset.range n, w j * u j origin) =
      ((∑ j : Fin n, a j * u j origin) + u 0 endpoint * c) / c := by
    rw [hw]
    field_simp
    ring
  rw [Real.norm_eq_abs, abs_lt, heq]
  constructor
  · apply (lt_div_iff₀ hc).2
    linarith
  · apply (div_lt_iff₀ hc).2
    linarith

private theorem universal_weights {M : ℕ → ℝ} (hM : ∀ j, 0 < M j)
    (hqa : QuasianalyticWeight M) :
    ∃ w : ℕ → ℕ → ℝ, ∀ u ∈ jetBall M,
      Tendsto (fun i : ℕ => ∑ j ∈ Finset.range (i + 1), w i j * u j origin)
        atTop (𝓝 (u 0 endpoint)) := by
  classical
  let e := fun k : ℕ => (M 0 + 1) / ((k : ℝ) + 1)
  have he (k : ℕ) : 0 < e k := div_pos (by have := hM 0; linarith) (by positivity)
  let good := fun i k : ℕ => ∃ w : ℕ → ℝ, ∀ u ∈ jetBall M,
    ‖u 0 endpoint - ∑ j ∈ Finset.range (i + 1), w j * u j origin‖ < e k
  have hgood (k : ℕ) : ∀ᶠ i in atTop, good i k := by
    obtain ⟨N, hN⟩ := projection_missing hqa (he k)
    filter_upwards [eventually_ge_atTop N] with i hi
    exact approximate hM (he k) (hN (i + 1) (hi.trans (Nat.le_succ _)))
  have hgood0 (i : ℕ) : good i 0 := by
    refine ⟨0, fun u hu => ?_⟩
    simpa [e] using (hu.1 0 endpoint).trans_lt (lt_add_one (M 0))
  -- Choose the best tolerance among the first i + 1 levels at each degree.
  let k := fun i : ℕ => Nat.findGreatest (good i) i
  have hk (i : ℕ) : good i (k i) := Nat.findGreatest_spec (Nat.zero_le i) (hgood0 i)
  choose w hw using hk
  refine ⟨w, fun u hu => Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ((M 0 + 1) / ε)
  have hem : e m < ε := by
    apply (div_lt_iff₀ (by positivity : 0 < (m : ℝ) + 1)).2
    have H := (div_lt_iff₀ hε).1 hm
    nlinarith
  have hed {a b : ℕ} (hab : a ≤ b) : e b ≤ e a := by
    exact div_le_div_of_nonneg_left (by have := hM 0; linarith) (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hab)
  refine eventually_atTop.mp ?_
  filter_upwards [hgood m, eventually_ge_atTop m] with i hi hmi
  have hmk : m ≤ k i := Nat.le_findGreatest hmi hi
  rw [dist_comm, dist_eq_norm]
  exact (hw i u hu).trans_le ((hed hmk).trans hem.le)

private theorem slice_formula {d : ℕ} {f : (Fin d → ℝ) → ℝ} {r : ℝ}
    (hs : ContDiffOn ℝ ∞ f (Metric.ball 0 r)) (x : Fin d → ℝ) {t : ℝ}
    (ht : t • x ∈ Metric.ball 0 r) (j : ℕ) :
    iteratedDeriv j (fun v : ℝ => f (v • x)) t =
      iteratedFDeriv ℝ j f (t • x) (fun _ => x) := by
  let g := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  change iteratedDeriv j (f ∘ g) t = _
  have ho : IsOpen (Metric.ball (0 : Fin d → ℝ) r) := Metric.isOpen_ball
  have hgo := ho.preimage g.continuous
  have hj : (j : ℕ∞ω) ≤ ∞ :=
    WithTop.coe_le_coe.mpr le_top
  have hgt : g t ∈ Metric.ball 0 r := ht
  rw [iteratedDeriv_eq_iteratedFDeriv,
    ← iteratedFDerivWithin_of_isOpen j hgo (show t ∈ g ⁻¹' Metric.ball 0 r from hgt),
    g.iteratedFDerivWithin_comp_right hs ho.uniqueDiffOn hgo.uniqueDiffOn hgt hj,
    iteratedFDerivWithin_of_isOpen j ho hgt]
  simp [g]

private theorem lift_weights (M : ℕ → ℝ) (hM : ∀ j, 0 < M j)
    (w : ℕ → ℕ → ℝ)
    (hw : ∀ u ∈ jetBall M,
      Tendsto (fun i : ℕ => ∑ j ∈ Finset.range (i + 1), w i j * u j origin)
        atTop (𝓝 (u 0 endpoint))) {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : InClass M f) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball 0 r,
      Tendsto (fun i : ℕ => ∑ j ∈ Finset.range (i + 1),
        w i j * iteratedFDeriv ℝ j f 0 (fun _ => x)) atTop (𝓝 (f x)) := by
  obtain ⟨r, A, B, hr, hA, hB, hs, hb⟩ := hf
  refine ⟨min (r / 2) B⁻¹, lt_min (by positivity) (by positivity), fun x hx => ?_⟩
  have hxn := mem_ball_zero_iff.mp hx
  have hx1 : ‖x‖ < r / 2 := hxn.trans_le (min_le_left ..)
  have hx2 : B * ‖x‖ ≤ 1 := by
    have H := mul_le_mul_of_nonneg_left (hxn.trans_le (min_le_right ..)).le hB.le
    simpa [hB.ne'] using H
  have ht (v : ℝ) (hv : v ∈ interval) : v • x ∈ Metric.ball 0 r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
    have hv' : |v| < 2 := abs_lt.mpr hv
    calc
      |v| * ‖x‖ ≤ 2 * ‖x‖ := mul_le_mul_of_nonneg_right hv'.le (norm_nonneg _)
      _ < r := by linarith
  -- A sufficiently short line segment absorbs the exponential factor in the derivative bounds.
  let g := fun v : ℝ => A⁻¹ * f (v • x)
  have hg : ContDiffOn ℝ ∞ g interval := by
    apply contDiffOn_const.mul
    exact hs.comp (((ContinuousLinearMap.id ℝ ℝ).smulRight x).contDiff.contDiffOn) ht
  have hformula (j : ℕ) (v : ℝ) (hv : v ∈ interval) :
      iteratedDeriv j g v = A⁻¹ * iteratedFDeriv ℝ j f (v • x) (fun _ => x) := by
    change iteratedDeriv j (fun v : ℝ => A⁻¹ • f (v • x)) v = _
    rw [iteratedDeriv_fun_const_smul_field, slice_formula hs x (ht v hv) j]
    rfl
  have hbound (j : ℕ) (v : ℝ) (hv : v ∈ interval) :
      ‖iteratedDeriv j g v‖ ≤ M j := by
    rw [hformula j v hv, norm_mul, Real.norm_eq_abs A⁻¹, abs_of_pos (inv_pos.mpr hA)]
    have H := (iteratedFDeriv ℝ j f (v • x)).le_opNorm (fun _ => x)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at H
    calc
      _ ≤ A⁻¹ * (‖iteratedFDeriv ℝ j f (v • x)‖ * ‖x‖ ^ j) :=
        mul_le_mul_of_nonneg_left H (by positivity)
      _ ≤ A⁻¹ * ((A * B ^ j * M j) * ‖x‖ ^ j) := by
        gcongr
        exact hb j _ (ht v hv)
      _ = (B * ‖x‖) ^ j * M j := by
        rw [mul_pow]
        field_simp
      _ ≤ M j := by
        calc
          _ ≤ 1 ^ j * M j := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hx2 _) (hM j).le
          _ = _ := by simp
  have H := hw _ (mem_jetBall_of_bounds hg hbound)
  have HH := tendsto_const_nhds (x := A) |>.mul H
  have hc (v : ℝ) : A * (A⁻¹ * v) = v := by rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]
  convert HH using 1
  · funext i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change _ = A * (w i j * iteratedDeriv j g 0)
    rw [hformula j 0 origin.2, zero_smul, mul_left_comm A, hc]
  · change _ = 𝓝 (A * iteratedDeriv 0 g 1)
    rw [iteratedDeriv_zero]
    simp [g, hc]

end OMA.P_mo_145781

theorem OMA.solution : type_of% @OMA.S_mo_145781.main := by
  intro M hM _ hqa
  obtain ⟨w, hw⟩ := OMA.P_mo_145781.universal_weights hM hqa
  exact ⟨w, fun _ _ _ hf => OMA.P_mo_145781.lift_weights M hM w hw hf⟩
