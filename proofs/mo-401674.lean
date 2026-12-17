import OMAStatements.S_mo_401674

namespace OMA.P_mo_401674

open OMA.S_mo_401674
open Set Filter Metric
open scoped Topology RealInnerProductSpace

private theorem boundary_subset : boundary ⊆ exterior :=
  fun _ hx => le_of_eq (show ‖_‖ = 1 from hx).symm

private theorem direction_mem {x : Point} (hx : 0 < ‖x‖) : direction x ∈ boundary := by
  change ‖‖x‖⁻¹ • x‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx), inv_mul_cancel₀ hx.ne']

private theorem direction_smul {x : Point} {r : ℝ} (hr : 0 < r) (hx : 0 < ‖x‖) :
    direction (r • x) = direction x := by
  simp only [direction, norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul]
  congr 1
  field_simp

private theorem isOpen_interior : IsOpen interior :=
  isOpen_lt continuous_const continuous_norm

private theorem second_nonneg {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hm : IsLocalMin f 0) : 0 ≤ deriv (deriv f) 0 := by
  by_contra! hneg
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_neg hneg hm.deriv_eq_zero
  have hm' : ∀ᶠ t : ℝ in 𝓝 0, f 0 ≤ f t := hm
  have hc : ∀ᶠ t : ℝ in 𝓝 0, ContinuousAt f t :=
    (hf.eventually (by simp)).mono fun _ ht => ht.continuousAt
  obtain ⟨δ, hδ, hall⟩ := Metric.eventually_nhds_iff.mp (hs.and (hm'.and hc))
  let b : ℝ := δ / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hnear : ∀ t ∈ Icc 0 b, dist t 0 < δ := by
    intro t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 (by dsimp [b]; linarith)
  have hneg' : ∀ t ∈ Ioo 0 b, deriv f t < 0 := by
    intro t ht
    have hsign := (hall (hnear t ⟨ht.1.le, ht.2.le⟩)).1
    rw [zero_sub, sign_neg (neg_neg_of_pos ht.1)] at hsign
    exact sign_eq_neg_one_iff.mp hsign
  obtain ⟨t, ht, heq⟩ := exists_deriv_eq_slope f hb
    (fun t ht => ((hall (hnear t ht)).2.2).continuousWithinAt)
    (fun t ht => (differentiableAt_of_deriv_ne_zero (hneg' t ht).ne).differentiableWithinAt)
  apply (hneg' t ht).not_ge
  rw [heq]
  exact div_nonneg (sub_nonneg.mpr (hall (hnear b ⟨hb.le, le_rfl⟩)).2.1)
    (sub_nonneg.mpr hb.le)

private theorem iteratedDeriv_two_eq (f : ℝ → ℝ) :
    iteratedDeriv 2 f = deriv (deriv f) := by
  change iteratedDeriv (1 + 1) f = _
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private theorem penalty_second (a x e : Point) (k : ℝ) (he : ‖e‖ = 1) :
    iteratedDeriv 2 (fun t : ℝ => k * ‖x + t • e - a‖ ^ 2) 0 = 2 * k := by
  have hpoly : (fun t : ℝ => k * ‖x + t • e - a‖ ^ 2) =
      fun t : ℝ => k * ‖x - a‖ ^ 2 + ((2 * k * ⟪x - a, e⟫) * t + k * t ^ 2) := by
    funext t
    rw [show x + t • e - a = (x - a) + t • e by abel, norm_add_sq_real,
      real_inner_smul_right, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [hpoly, iteratedDeriv_const_add (by decide)]
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  simp only [iteratedDeriv_const_mul_field]
  have hid : iteratedDeriv 2 (fun t : ℝ => t) 0 = 0 := by
    simp [iteratedDeriv_two_eq, deriv_id'']
  have hlin : iteratedDeriv 2 ((2 * k * ⟪x - a, e⟫) * ·) 0 = 0 := by
    rw [iteratedDeriv_const_mul_field (2 * k * ⟪x - a, e⟫) (fun t : ℝ => t), hid, mul_zero]
  rw [hlin]
  norm_num [iteratedDeriv_pow, Nat.descFactorial]
  ring

private theorem lap_lower_at_min {u : Point → ℝ} {a x : Point} {k : ℝ}
    (hu : ContDiffAt ℝ 2 u x)
    (hm : IsLocalMin (fun y => u y + k * ‖y - a‖ ^ 2) x) :
    -(6 * k) ≤ lap u x := by
  have hterm (i : Fin 3) :
      -(2 * k) ≤ deriv (deriv (fun t : ℝ =>
        u (x + t • EuclideanSpace.basisFun (Fin 3) ℝ i))) 0 := by
    let e := EuclideanSpace.basisFun (Fin 3) ℝ i
    let l := fun t : ℝ => x + t • e
    let f := fun t : ℝ => u (l t)
    let q := fun t : ℝ => k * ‖l t - a‖ ^ 2
    have hl : ContDiff ℝ 2 l := by dsimp [l]; fun_prop
    have hl0 : l 0 = x := by simp [l]
    have hf : ContDiffAt ℝ 2 f 0 := by
      apply ContDiffAt.comp 0 _ hl.contDiffAt
      rwa [hl0]
    have hq : ContDiffAt ℝ 2 q 0 := by
      have hqn : q = fun t => k * ⟪l t - a, l t - a⟫ := by
        funext t
        rw [real_inner_self_eq_norm_sq]
      rw [hqn]
      have hs : ContDiffAt ℝ 2 (fun t => l t - a) 0 := hl.contDiffAt.sub contDiffAt_const
      exact contDiffAt_const.mul (hs.inner ℝ hs)
    have hmin : IsLocalMin (fun t => f t + q t) 0 := by
      rw [← hl0] at hm
      exact hm.comp_continuous hl.contDiffAt.continuousAt
    have hsecond := second_nonneg (hf.add hq) hmin
    rw [← iteratedDeriv_two_eq, iteratedDeriv_fun_add hf hq,
      show iteratedDeriv 2 q 0 = 2 * k from
        penalty_second a x e k ((EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one i),
      iteratedDeriv_two_eq] at hsecond
    change -(2 * k) ≤ deriv (deriv f) 0
    linarith
  unfold lap
  calc
    -(6 * k) = ∑ _i : Fin 3, -(2 * k) := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i

private theorem lap_neg (u : Point → ℝ) (x : Point) :
    lap (-u) x = -lap u x := by
  simp only [lap, Pi.neg_apply, deriv.fun_neg', ← Finset.sum_neg_distrib]

/-- Positive forcing along a cone is incompatible with decay. -/
private theorem trace_nonpos {u g : Point → ℝ} (hu : ContDiffOn ℝ 2 u interior)
    (hd : Decays u) (hg : ContinuousOn g boundary)
    (heq : ∀ x ∈ interior, -lap u x + u x / ‖x‖ ^ 2 = g (direction x))
    (p : Point) (hp : p ∈ boundary) : g p ≤ 0 := by
  by_contra! hgp
  have hp' : ‖p‖ = 1 := hp
  let k := g p / 32
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨R, hR⟩ := hd (k / 4) (by positivity)
  obtain ⟨η, hη, hclose⟩ := Metric.continuousWithinAt_iff.mp (hg p hp) (g p / 2)
    (by positivity)
  have hdir : ContinuousAt direction p :=
    (continuous_norm.continuousAt.inv₀ (by rw [hp']; norm_num)).smul continuousAt_id
  have hdp : direction p = p := by simp [direction, hp']
  obtain ⟨δ, hδ, hdirclose⟩ := Metric.continuousAt_iff.mp hdir η hη
  let T := |R| + δ⁻¹ + 3
  have hT : 0 < T := by dsimp [T]; positivity
  have hTδ : T⁻¹ < δ := by
    apply (inv_lt_comm₀ hT hδ).2
    dsimp [T]
    linarith [abs_nonneg R]
  let a : Point := T • p
  have ha : ‖a‖ = T := by simp [a, norm_smul, hp', abs_of_pos hT]
  have hball (x : Point) (hx : x ∈ closedBall a 1) :
      x ∈ interior ∧ R ≤ ‖x‖ ∧ g p / 2 < g (direction x) := by
    have hx' : ‖x - a‖ ≤ 1 := by simpa [dist_eq_norm] using hx
    have hxa : T - ‖x‖ ≤ 1 := by
      simpa only [ha, norm_sub_rev a x] using le_trans (norm_sub_norm_le a x)
        (by simpa only [norm_sub_rev a x] using hx')
    have hxi : x ∈ interior := by
      change 1 < ‖x‖
      dsimp [T] at hxa
      linarith [abs_nonneg R, inv_pos.mpr hδ]
    have hxpos : 0 < ‖x‖ := lt_trans zero_lt_one hxi
    have hrx : R ≤ ‖x‖ := by
      dsimp [T] at hxa
      linarith [le_abs_self R, inv_pos.mpr hδ]
    have hscale : (T⁻¹ : ℝ) • a = p := by
      simp [a, smul_smul, inv_mul_cancel₀ hT.ne']
    have hxnear : dist ((T⁻¹ : ℝ) • x) p < δ := by
      rw [dist_eq_norm, ← hscale, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hT)]
      exact lt_of_le_of_lt
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx' (inv_pos.mpr hT).le) hTδ
    have hdirnear := hdirclose hxnear
    rw [direction_smul (inv_pos.mpr hT) hxpos, hdp] at hdirnear
    have hval := hclose (direction_mem hxpos) hdirnear
    rw [Real.dist_eq] at hval
    exact ⟨hxi, hrx, by linarith [(abs_lt.mp hval).1]⟩
  let F : Point → ℝ := fun x => u x + k * ‖x - a‖ ^ 2
  have hF : ContinuousOn F (closedBall a 1) := by
    apply (hu.continuousOn.mono fun x hx => (hball x hx).1).add
    exact (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn
  have haBall : a ∈ closedBall a 1 := mem_closedBall_self zero_le_one
  obtain ⟨x, hx, hm⟩ := (isCompact_closedBall a 1).exists_isMinOn ⟨a, haBall⟩ hF
  have hua := abs_lt.mp (hR a (hball a haBall).2.1)
  have hux := abs_lt.mp (hR x (hball x hx).2.1)
  have hxOpen : x ∈ ball a 1 := by
    rw [mem_ball, dist_eq_norm]
    by_contra! hb
    have hd1 : ‖x - a‖ = 1 := le_antisymm (by simpa [dist_eq_norm] using hx) hb
    have hcmp : F x ≤ F a := hm haBall
    simp [F, hd1] at hcmp
    linarith [hux.1, hua.2]
  have hlmin : IsLocalMin F x :=
    hm.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds hxOpen) ball_subset_closedBall)
  have hlow := lap_lower_at_min
    ((hu x (hball x hx).1).contDiffAt (isOpen_interior.mem_nhds (hball x hx).1)) hlmin
  have hnorm : 1 < ‖x‖ := (hball x hx).1
  have hpot : u x / ‖x‖ ^ 2 < k / 4 := by
    apply (div_lt_iff₀ (by positivity)).2
    exact lt_of_lt_of_le hux.2
      (le_mul_of_one_le_right (by positivity) (by nlinarith))
  have hforce := (hball x hx).2.2
  have heqx := heq x (hball x hx).1
  dsimp [k] at hlow hpot
  linarith

private theorem trace_zero {u g : Point → ℝ} (hu : ContDiffOn ℝ 2 u interior)
    (hd : Decays u) (hg : ContinuousOn g boundary)
    (heq : ∀ x ∈ interior, -lap u x + u x / ‖x‖ ^ 2 = g (direction x)) :
    EqOn g 0 boundary := by
  intro p hp
  have hle := trace_nonpos hu hd hg heq p hp
  have hd' : Decays (-u) := by
    intro ε hε
    obtain ⟨R, hR⟩ := hd ε hε
    exact ⟨R, fun x hx => by simpa using hR x hx⟩
  have hge := trace_nonpos (u := -u) (g := -g) hu.neg hd' hg.neg
    (fun x hx => by rw [lap_neg]; simp only [Pi.neg_apply, neg_div]; linarith [heq x hx]) p hp
  change -g p ≤ 0 at hge
  exact le_antisymm hle (neg_nonpos.mp hge)

private theorem forcing_cont {h : Point → ℝ} {u : ℕ → Point → ℝ} {C : ℝ}
    (hu : ∀ n, Solves h (forcing u C n) (u n)) (n : ℕ) :
    ContinuousOn (forcing u C n) boundary := by
  rcases n with _ | _ | n
  · exact continuousOn_const
  · exact ((hu 0).2.1.mono boundary_subset).sub continuousOn_const
  · exact (hu (n + 1)).2.1.mono boundary_subset

end OMA.P_mo_401674

open OMA.S_mo_401674 OMA.P_mo_401674 in
theorem OMA.solution : type_of% @OMA.S_mo_401674.main := by
  intro h _ u C hC hu huniq
  have hz (n : ℕ) : Set.EqOn (forcing u C n) 0 boundary :=
    trace_zero (hu n).1 (hu n).2.2.1 (forcing_cont hu n) (hu n).2.2.2.1
  have hsame (n : ℕ) : Set.EqOn (u n) (u 0) exterior := by
    obtain ⟨h2, hc, hd, heq, hbd⟩ := hu n
    exact huniq (u n) ⟨h2, hc, hd, fun x hx => (heq x hx).trans
      (hz n (direction_mem (lt_trans zero_lt_one hx))), hbd⟩
  let p : Point := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hp : p ∈ boundary := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0
  have hC0 : C = 0 := by
    have h1 : u 0 p - C = 0 := hz 1 hp
    have h2 : u 1 p = 0 := hz 2 hp
    have h3 : u 1 p = u 0 p := hsame 1 (boundary_subset hp)
    linarith
  have hu0 : Set.EqOn (u 0) 0 exterior := by
    intro x hx
    have hb : |u 0 x| ≤ C := hC.1 (Set.mem_image_of_mem _ hx)
    rw [hC0] at hb
    exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
  refine ⟨?_, fun n x hx => (hsame n hx).trans (hu0 hx)⟩
  intro x hx
  have hb : ‖x‖ = 1 := hx
  have hval : u 0 x = 0 := hu0 (boundary_subset hx)
  have hrad : Set.EqOn (fun r : ℝ => u 0 (r • x)) 0 (Set.Ici 1) := by
    intro r hr
    apply hu0
    have hr' : 1 ≤ r := hr
    change 1 ≤ ‖r • x‖
    simpa [norm_smul, hb, abs_of_nonneg (zero_le_one.trans hr')] using hr'
  have hder := derivWithin_congr hrad (hrad Set.self_mem_Ici)
  have heq := (hu 0).2.2.2.2 x hx
  have hrobin : robin (u 0) x = 0 := by
    unfold robin
    rw [hval, hder]
    simp
  exact heq.2.symm.trans hrobin
