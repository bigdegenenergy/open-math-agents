import OMAStatements.S_mo_364162

open OMA.S_mo_364162
open Set Filter Metric Topology
open scoped ENNReal

namespace OMA.P_mo_364162

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma lower (f : X → E) (g : X → E) (hg : Continuous g) :
    (⨆ x, localRadius f x) ≤ uniformError f g := by
  apply iSup_le
  intro x
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have he : (0 : ℝ) < ε := by exact_mod_cast hε
  let U := g ⁻¹' ball (g x) (ε : ℝ)
  have ho : IsOpen U := isOpen_ball.preimage hg
  have hx : x ∈ U := mem_ball_self he
  unfold localRadius
  refine (iInf_le_of_le U (iInf_le_of_le ho (iInf_le_of_le hx
    (iInf_le_of_le (g x) (iSup_le fun y => ?_)))))
  have hy : dist (g y) (g x) < (ε : ℝ) := y.property
  refine (edist_triangle (f y) (g y) (g x)).trans (add_le_add ?_ ?_)
  · exact le_iSup (fun z => edist (f z) (g z)) y
  · rw [edist_dist]
    exact ENNReal.ofReal_le_coe.mpr hy.le

lemma localCenters (f : X → E) {r : ℝ} (hr : 0 ≤ r)
    (hR : (⨆ x, localRadius f x) = ENNReal.ofReal r) {e : ℝ} (he : 0 < e)
    (x : X) : ∃ b : E, ∀ᶠ y in 𝓝 x, dist (f y) b ≤ r + e := by
  have h : localRadius f x < ENNReal.ofReal (r + e) :=
    (le_iSup (localRadius f) x).trans_lt
      (hR ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  unfold localRadius at h
  simp only [iInf_lt_iff] at h
  obtain ⟨U, ho, hx, b, hb⟩ := h
  refine ⟨b, (show ∀ᶠ y in 𝓝 x, y ∈ U from ho.mem_nhds hx).mono fun y hy => ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp
  rw [← edist_dist]
  exact (le_iSup (fun z : U => edist (f z) b) ⟨y, hy⟩).trans hb.le

lemma normMix (a b z : E) (t : ℝ) (ht : 0 ≤ t) (h1 : t ≤ 1) :
    dist z ((1 - t) • a + t • b) ≤ (1 - t) * dist z a + t * dist z b := by
  simp only [dist_eq_norm]
  rw [show z - ((1 - t) • a + t • b) =
      (1 - t) • (z - a) + t • (z - b) by module]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul_of_nonneg (by linarith), norm_smul_of_nonneg ht])

lemma improve [UniformConvexSpace E] {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) :
    ∃ e : ℝ, 0 < e ∧ ∀ {s : Set E} {a b : E}, s.Nonempty →
      (∀ z ∈ s, dist z a ≤ r + 2 * e ∧ dist z b ≤ r + 2 * e) →
      ∃ c : E, dist a c < d ∧
        ∀ z ∈ s, dist z c ≤ r ∨ (dist a b < d / 2 ∧ c = b) := by
  obtain ⟨δ, hδ, hm⟩ := exists_forall_closed_ball_dist_add_le_two_sub E (show 0 < d / 2 / (r+1) by positivity)
  let t := min 1 (d / (4 * (r + 1)))
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t * (r + 1) ≤ d / 4 := by
    have h := (le_div_iff₀ (show 0 < 4 * (r + 1) by positivity)).mp (min_le_right 1 (d / (4 * (r + 1))))
    linarith
  let e := min (1 / 2) (t * δ * r / 4 + (if r = 0 then d / 16 else 0))
  have he1 : e ≤ 1 / 2 := min_le_left _ _
  have he2 : e ≤ t * δ * r / 4 + (if r = 0 then d / 16 else 0) := min_le_right _ _
  have he : 0 < e := by
    by_cases h : r = 0
    · simp [e, h, lt_min_iff, hd]
    · simp only [e, h, if_false, add_zero]
      exact lt_min (by norm_num) (by positivity)
  refine ⟨e, he, ?_⟩
  intro s a b hs H
  by_cases hab : dist a b < d / 2
  · exact ⟨b, by linarith, fun z hz => Or.inr ⟨hab, rfl⟩⟩
  let R := r + 2 * e
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : R ≤ r + 1 := by dsimp [R]; linarith
  obtain ⟨z, hz⟩ := hs
  have habR : dist a b ≤ 2 * R := by
    have hh := dist_triangle a z b
    rw [dist_comm a z] at hh
    exact hh.trans (by linarith [(H z hz).1, (H z hz).2])
  have hr' : r ≠ 0 := by
    intro hh
    rw [hh, if_pos rfl] at he2
    simp only [mul_zero, zero_div, zero_add] at he2
    dsimp [R] at habR
    push_neg at hab
    linarith
  let m : E := (1 / 2 : ℝ) • (a + b)
  let c : E := (1 - t) • a + t • m
  have ham : dist a m = (1 / 2) * dist a b := by
    simp only [dist_eq_norm]
    rw [show a - m = (1 / 2 : ℝ) • (a - b) by dsimp [m]; module, norm_smul_of_nonneg (by norm_num)]
  refine ⟨c, ?_, fun z hz => Or.inl ?_⟩
  · exact (normMix a m a t ht.le ht1).trans_lt (by
      rw [dist_self, ham, mul_zero, zero_add]
      nlinarith [mul_le_mul_of_nonneg_left habR ht.le, mul_le_mul_of_nonneg_left hR1 ht.le])
  have scale (v : E) : ‖R⁻¹ • v‖ = ‖v‖ / R := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hR.le), div_eq_inv_mul]
  have hmid := hm (x := R⁻¹ • (z - a)) (y := R⁻¹ • (z - b))
      (by rw [scale, div_le_iff₀ hR, one_mul]; simpa only [dist_eq_norm] using (H z hz).1)
      (by rw [scale, div_le_iff₀ hR, one_mul]; simpa only [dist_eq_norm] using (H z hz).2)
      (by
        rw [← smul_sub, scale, show z - a - (z - b) = b - a by abel, ← dist_eq_norm, dist_comm b a]
        exact (div_le_div_of_nonneg_left (by positivity) hR hR1).trans
          (div_le_div_of_nonneg_right (le_of_not_gt hab) hR.le))
  rw [← smul_add, scale, div_le_iff₀ hR] at hmid
  have hmz : dist z m ≤ R - δ * R / 2 := by
    rw [dist_eq_norm, show z - m = (1 / 2 : ℝ) • ((z - a) + (z - b)) by dsimp [m]; module,
      norm_smul_of_nonneg (by norm_num)]
    linarith
  have hza : dist z a ≤ R := (H z hz).1
  calc
    dist z c ≤ (1 - t) * dist z a + t * dist z m := normMix a m z t ht.le ht1
    _ ≤ (1 - t) * R + t * (R - δ * R / 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hza (by linarith)) (mul_le_mul_of_nonneg_left hmz ht.le)
    _ ≤ r := by
      rw [if_neg hr', add_zero] at he2
      have h := mul_nonneg (mul_nonneg ht.le hδ.le) (show 0 ≤ R - r by dsimp [R]; linarith)
      dsimp [R] at *
      nlinarith

lemma attain [CompleteSpace E] [UniformConvexSpace E] (f : X → E)
    {r K : ℝ} (hr : 0 ≤ r) (hR : (⨆ x, localRadius f x) = ENNReal.ofReal r)
    (hK : ∀ x, ‖f x‖ ≤ K) :
    ∃ g : BoundedContinuousFunction X E, ∀ x, dist (f x) (g x) ≤ r := by
  classical
  let B := BoundedContinuousFunction X E
  let good (e : ℝ) : Set B := {g | ∀ x, dist (f x) (g x) ≤ r + e}
  have pack (e : ℝ) (g : C(X,E)) (hg : ∀ x, dist (f x) (g x) ≤ r + e) :
      ∃ h : B, h ∈ good e ∧ ∀ x, h x = g x := by
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup g g.continuous (r + e + K) ?_, hg, fun _ => rfl⟩
    intro x
    have hh := dist_triangle (g x) (f x) 0
    rw [dist_comm (g x) (f x), dist_zero_right, dist_zero_right] at hh
    linarith [hg x, hK x]
  have start (e : ℝ) (he : 0 < e) : ∃ g : B, g ∈ good e := by
    obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const
      (fun x => convex_closedBall (f x) (r + e)) (fun x => by
        obtain ⟨b, hb⟩ := localCenters f hr hR he x
        exact ⟨b, hb.mono fun y hy => mem_closedBall.mpr ((dist_comm b (f y)).le.trans hy)⟩)
    obtain ⟨h, hh, _⟩ := pack e g fun x => (dist_comm (f x) (g x)).le.trans (mem_closedBall.mp (hg x))
    exact ⟨h, hh⟩
  have step (d : ℝ) (hd : 0 < d) :
      ∃ e : ℝ, 0 < e ∧ ∀ (g : B), g ∈ good e →
        ∀ η : ℝ, 0 < η → ∃ h : B, h ∈ good η ∧ dist g h ≤ d := by
    obtain ⟨e, he, H⟩ := improve (E := E) hr hd
    refine ⟨e, he, fun g hg η hη => ?_⟩
    let T (x : X) := closedBall (f x) (r + η) ∩ closedBall (g x) d
    have Hlocal (x : X) : ∃ c : E, ∀ᶠ y in 𝓝 x, c ∈ T y := by
      obtain ⟨b, hb⟩ := localCenters f hr hR (lt_min he hη) x
      have near (u : ℝ) (hu : 0 < u) : ∀ᶠ y in 𝓝 x, dist (g y) (g x) < u :=
        (isOpen_ball.preimage g.continuous).mem_nhds (show g x ∈ ball (g x) u from mem_ball_self hu)
      let S : Set E := {z | dist z (g x) ≤ r + 2 * e ∧ dist z b ≤ r + 2 * e}
      have hN : ∀ᶠ y in 𝓝 x, f y ∈ S := by
        filter_upwards [hb, near e he] with y hy hy'
        have hgy : dist (f y) (g y) ≤ r + e := hg y
        exact ⟨(dist_triangle (f y) (g y) (g x)).trans (by linarith),
          hy.trans (by linarith [min_le_left e η])⟩
      obtain ⟨c, hc, hc'⟩ := H (s := S) (a := g x) (b := b) ⟨f x, hN.self_of_nhds⟩
        (fun _ hz => hz)
      refine ⟨c, ?_⟩
      filter_upwards [hN, hb, near (d - dist (g x) c) (sub_pos.mpr hc)] with y hy hby hy'
      change c ∈ closedBall (f y) (r + η) ∩ closedBall (g y) d
      refine ⟨mem_closedBall.mpr ?_, mem_closedBall.mpr ?_⟩
      · rw [dist_comm c (f y)]
        rcases hc' (f y) hy with hr' | ⟨_, rfl⟩
        · linarith
        · exact hby.trans (by linarith [min_le_right e η])
      · rw [dist_comm c (g y)]
        exact (dist_triangle (g y) (g x) c).trans (by linarith)
    obtain ⟨h, hh⟩ := exists_continuous_forall_mem_convex_of_local_const
      (t := T) (fun x => (convex_closedBall (f x) (r + η)).inter (convex_closedBall (g x) d)) Hlocal
    obtain ⟨k, hk, hkh⟩ := pack η h fun x =>
      (dist_comm (f x) (h x)).le.trans (mem_closedBall.mp (hh x).1)
    refine ⟨k, hk, (BoundedContinuousFunction.dist_le hd.le).mpr fun x => ?_⟩
    rw [hkh, dist_comm (g x) (h x)]
    exact mem_closedBall.mp (hh x).2
  let d (n : ℕ) : ℝ := (1 / 2) ^ n
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  choose e he H using fun n => step (d n) (hd n)
  let a (n : ℕ) := min (e n) (d n)
  have ha n : 0 < a n := lt_min (he n) (hd n)
  let F (n : ℕ) := {g : B // g ∈ good (a n)}
  have next (n : ℕ) (g : F n) : ∃ h : F (n+1), dist g.val h.val ≤ d n := by
    have hg : g.val ∈ good (e n) :=
      fun x => (g.property x).trans (add_le_add_right (min_le_left (e n) (d n)) r)
    obtain ⟨h, hh, hdist⟩ := H n g.val hg (a (n+1)) (ha (n+1))
    exact ⟨⟨h, hh⟩, hdist⟩
  obtain ⟨g₀, hg₀⟩ := start (a 0) (ha 0)
  let G : (n : ℕ) → F n := Nat.rec ⟨g₀, hg₀⟩ (fun n g => (next n g).choose)
  let g (n : ℕ) : B := (G n).val
  have hc : CauchySeq g := cauchySeq_of_le_geometric (1/2) 1 (by norm_num) fun n => by
    simpa only [one_mul] using (next n (G n)).choose_spec
  obtain ⟨h, hlim⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨h, fun x => ?_⟩
  have hv : Tendsto (fun n => g n x) atTop (𝓝 (h x)) :=
    (continuous_eval_const x).continuousAt.tendsto.comp hlim
  have hpow : Tendsto d atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsum : Tendsto (fun n => r + d n) atTop (𝓝 r) := by
    simpa only [add_zero] using tendsto_const_nhds.add hpow
  exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist hv) hsum fun n =>
    ((G n).property x).trans (add_le_add_right (min_le_right (e n) (d n)) r)

end OMA.P_mo_364162

open OMA.P_mo_364162

theorem OMA.solution : type_of% @OMA.S_mo_364162.main := by
  intro X E _ _ _ _ _ _ _ f hf
  obtain ⟨K, hK⟩ := hf.exists_norm_le
  let R := ⨆ x, localRadius f x
  have hfin : R ≠ ∞ := ne_of_lt <| lt_of_le_of_lt
    ((lower f (fun _ => (0 : E)) continuous_const).trans (iSup_le fun x => by
      rw [edist_dist, dist_zero_right]
      exact ENNReal.ofReal_le_ofReal (hK _ (mem_range_self x)))) ENNReal.ofReal_lt_top
  have hR : R = ENNReal.ofReal R.toReal := (ENNReal.ofReal_toReal hfin).symm
  obtain ⟨g, hg⟩ := attain f ENNReal.toReal_nonneg hR (fun x => hK _ (mem_range_self x))
  have hupper : uniformError f g ≤ R := by
    rw [hR]
    exact iSup_le fun x => by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hg x)
  have heq := le_antisymm hupper (lower f g g.continuous)
  exact ⟨g, heq, fun h => heq.trans_le (lower f h h.continuous)⟩
