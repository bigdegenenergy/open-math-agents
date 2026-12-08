import OMAStatements.S_mo_317277

open OMA.S_mo_317277

namespace OMA.P_mo_317277

open MeasureTheory
open scoped Pointwise

abbrev E2 := Fin 2 → ℝ

def e0 : E2 := ![1, 0]
def e1 : E2 := ![0, 1]

lemma e2_decomp (x : E2) : x = x 0 • e0 + x 1 • e1 := by
  ext i
  fin_cases i <;> simp [e0, e1]

def mkQuad (a b d : ℝ) : QuadraticForm ℝ E2 :=
  QuadraticMap.ofPolar
    (fun x => a * (x 0) ^ 2 + 2 * b * (x 0) * (x 1) + d * (x 1) ^ 2)
    (fun r x => by simp [smul_eq_mul]; ring)
    (fun x x' y => by simp [QuadraticMap.polar]; ring)
    (fun r x y => by simp [QuadraticMap.polar, smul_eq_mul]; ring)

lemma mkQuad_apply (a b d : ℝ) (x : E2) :
    mkQuad a b d x = a * (x 0) ^ 2 + 2 * b * (x 0) * (x 1) + d * (x 1) ^ 2 := rfl

lemma quad_eq_mkQuad (Q : QuadraticForm ℝ E2) :
    Q = mkQuad (Q e0) (QuadraticMap.polar Q e0 e1 / 2) (Q e1) := by
  ext x
  conv_lhs => rw [e2_decomp x]
  rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]
  simp only [mkQuad_apply, smul_eq_mul]
  ring

lemma quad_posDef_iff (a b d : ℝ) :
    QuadraticMap.PosDef (mkQuad a b d) ↔ 0 < a ∧ 0 < a * d - b ^ 2 := by
  constructor
  · intro h
    have ha : 0 < a := by
      have h0 : e0 ≠ 0 := by
        intro he
        have := congr_fun he 0
        simp [e0] at this
      have := h e0 h0
      simpa [mkQuad_apply, e0] using this
    have hdet : 0 < a * d - b ^ 2 := by
      let v : E2 := ![-b, a]
      have hv : v ≠ 0 := by
        intro he
        have := congr_fun he 1
        simp [v] at this
        linarith
      have hQv := h v hv
      have hcalc : mkQuad a b d v = a * (a * d - b ^ 2) := by
        simp [mkQuad_apply, v]
        ring
      rw [hcalc] at hQv
      nlinarith
    exact ⟨ha, hdet⟩
  · rintro ⟨ha, hdet⟩ x hx
    rw [mkQuad_apply]
    have hsq : a * (a * (x 0) ^ 2 + 2 * b * (x 0) * (x 1) + d * (x 1) ^ 2) =
        (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * (x 1) ^ 2 := by ring
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i <;> assumption
      have h0pos : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx0
      rw [hx1]
      nlinarith
    · have h1pos : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero hx1
      have hpos : 0 < (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * (x 1) ^ 2 := by
        nlinarith [sq_nonneg (a * x 0 + b * x 1)]
      nlinarith

noncomputable def quadNorm (a b d : ℝ) (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) : VectorNorm E2 :=
  let Q := mkQuad a b d
  let hpos : QuadraticMap.PosDef Q := (quad_posDef_iff a b d).2 ⟨ha, hdet⟩
  let sn : Seminorm ℝ E2 :=
    { toFun := fun x => Real.sqrt (Q x)
      map_zero' := by simp [Q, mkQuad_apply]
      add_le' := fun x y => by
        have hQx : 0 ≤ Q x := hpos.nonneg x
        have hQy : 0 ≤ Q y := hpos.nonneg y
        rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        apply Real.sqrt_le_sqrt
        have hcs : (a * x 0 * y 0 + b * (x 0 * y 1 + x 1 * y 0) + d * x 1 * y 1) ^ 2 ≤
            Q x * Q y := by
          have hid : Q x * Q y - (a * x 0 * y 0 + b * (x 0 * y 1 + x 1 * y 0) + d * x 1 * y 1) ^ 2 =
              (a * d - b ^ 2) * (x 0 * y 1 - x 1 * y 0) ^ 2 := by
            simp only [Q, mkQuad_apply]
            ring
          nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0)]
        have hcs2 : a * x 0 * y 0 + b * (x 0 * y 1 + x 1 * y 0) + d * x 1 * y 1 ≤
            Real.sqrt (Q x) * Real.sqrt (Q y) := by
          rw [← Real.sqrt_mul hQx]
          exact Real.le_sqrt_of_sq_le hcs
        have hexp : Q (x + y) = Q x + Q y +
            2 * (a * x 0 * y 0 + b * (x 0 * y 1 + x 1 * y 0) + d * x 1 * y 1) := by
          simp only [Q, mkQuad_apply, Pi.add_apply]
          ring
        have hsqadd : (Real.sqrt (Q x) + Real.sqrt (Q y)) ^ 2 =
            Q x + Q y + 2 * (Real.sqrt (Q x) * Real.sqrt (Q y)) := by
          nlinarith [Real.sq_sqrt hQx, Real.sq_sqrt hQy]
        linarith
      neg' := fun x => by
        congr 1
        simp only [Q, mkQuad_apply, Pi.neg_apply]
        ring
      smul' := fun r x => by
        have hsm : Q (r • x) = r ^ 2 * Q x := by
          simp only [Q, mkQuad_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hsm, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, Real.norm_eq_abs] }
  ⟨sn, fun x hx => by
    by_contra hne
    have h1 : 0 < Q x := hpos x hne
    have h2 : 0 < Real.sqrt (Q x) := Real.sqrt_pos.2 h1
    exact ne_of_gt h2 hx⟩

lemma unitBall_quadNorm (a b d : ℝ) (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    unitBall (quadNorm a b d ha hdet) = ellipsoid 0 (mkQuad a b d) := by
  ext x
  simp only [unitBall, ellipsoid, Set.mem_ofPred_eq, sub_zero, quadNorm]
  change Real.sqrt (mkQuad a b d x) ≤ 1 ↔ mkQuad a b d x ≤ 1
  have hnn : 0 ≤ mkQuad a b d x := ((quad_posDef_iff a b d).2 ⟨ha, hdet⟩).nonneg x
  constructor
  · intro h
    have := sq_le_sq' (by linarith [Real.sqrt_nonneg (mkQuad a b d x)]) h
    rw [Real.sq_sqrt hnn, one_pow] at this
    exact this
  · intro h
    exact Real.sqrt_le_one.2 h

def unitDisk : Set E2 := {x : E2 | (x 0) ^ 2 + (x 1) ^ 2 ≤ 1}

lemma unitDisk_volume_pos : 0 < volume unitDisk := by
  have hsub : Metric.ball (0 : E2) (1 / 2) ⊆ unitDisk := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h0 : |x 0| < 1 / 2 := by
      have hlt : ‖x 0‖ < 1 / 2 := lt_of_le_of_lt (norm_le_pi_norm x 0) hx
      simpa [Real.norm_eq_abs] using hlt
    have h1 : |x 1| < 1 / 2 := by
      have hlt : ‖x 1‖ < 1 / 2 := lt_of_le_of_lt (norm_le_pi_norm x 1) hx
      simpa [Real.norm_eq_abs] using hlt
    have h0' : (x 0) ^ 2 ≤ 1 / 4 := by
      nlinarith [(abs_lt.1 h0).1, (abs_lt.1 h0).2]
    have h1' : (x 1) ^ 2 ≤ 1 / 4 := by
      nlinarith [(abs_lt.1 h1).1, (abs_lt.1 h1).2]
    show (x 0) ^ 2 + (x 1) ^ 2 ≤ 1
    linarith
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 (by norm_num)) (measure_mono hsub)

lemma unitDisk_volume_lt_top : volume unitDisk < ⊤ := by
  have hsub : unitDisk ⊆ Metric.closedBall (0 : E2) 1 := by
    intro x hx
    simp only [unitDisk, Set.mem_ofPred_eq] at hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · have h0 : (x 0) ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 1)]
      exact abs_le.2 (abs_le_of_sq_le_sq' h0 zero_le_one)
    · have h1 : (x 1) ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0)]
      exact abs_le.2 (abs_le_of_sq_le_sq' h1 zero_le_one)
  exact lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top

lemma volume_ellipsoid (c : E2) (a b d : ℝ) (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    volume (ellipsoid c (mkQuad a b d)) =
      ENNReal.ofReal (1 / Real.sqrt (a * d - b ^ 2)) * volume unitDisk := by
  have htr : ellipsoid c (mkQuad a b d) = (fun x => -c + x) ⁻¹' ellipsoid 0 (mkQuad a b d) := by
    ext x
    simp only [ellipsoid, Set.mem_preimage, Set.mem_ofPred_eq, sub_zero, neg_add_eq_sub]
  rw [htr, measure_preimage_add]
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    !![Real.sqrt a, b / Real.sqrt a; 0, Real.sqrt (a * d - b ^ 2) / Real.sqrt a]
  let f : E2 →ₗ[ℝ] E2 := Matrix.toLin' M
  have hdetf : LinearMap.det f = Real.sqrt (a * d - b ^ 2) := by
    rw [LinearMap.det_toLin', Matrix.det_fin_two]
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.head_fin_const]
    have hsqa : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ha)
    field_simp [hsqa]
    ring
  have hf_ne : LinearMap.det f ≠ 0 := by
    rw [hdetf]
    exact ne_of_gt (Real.sqrt_pos.2 hdet)
  have hpre : ellipsoid 0 (mkQuad a b d) = f ⁻¹' unitDisk := by
    ext x
    simp only [ellipsoid, Set.mem_ofPred_eq, sub_zero, Set.mem_preimage, unitDisk, mkQuad_apply]
    have hf0 : f x 0 = Real.sqrt a * x 0 + (b / Real.sqrt a) * x 1 := by
      simp [f, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hf1 : f x 1 = (Real.sqrt (a * d - b ^ 2) / Real.sqrt a) * x 1 := by
      simp [f, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hf0, hf1]
    have hsqa : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
    have hsqd : (Real.sqrt (a * d - b ^ 2)) ^ 2 = a * d - b ^ 2 := Real.sq_sqrt hdet.le
    have hsqa_ne : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ha)
    have hid : (Real.sqrt a * x 0 + b / Real.sqrt a * x 1) ^ 2 +
        (Real.sqrt (a * d - b ^ 2) / Real.sqrt a * x 1) ^ 2 =
        a * (x 0) ^ 2 + 2 * b * x 0 * x 1 + d * (x 1) ^ 2 := by
      field_simp [hsqa_ne]
      rw [hsqa, hsqd]
      ring
    rw [hid]
  rw [hpre, Measure.addHaar_preimage_linearMap volume hf_ne unitDisk, hdetf]
  have hpos : 0 < (Real.sqrt (a * d - b ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hdet)
  rw [abs_of_pos hpos, one_div]

lemma volume_ellipsoid_le_iff (c1 c2 : E2) (a1 b1 d1 a2 b2 d2 : ℝ)
    (ha1 : 0 < a1) (hdet1 : 0 < a1 * d1 - b1 ^ 2)
    (ha2 : 0 < a2) (hdet2 : 0 < a2 * d2 - b2 ^ 2) :
    volume (ellipsoid c1 (mkQuad a1 b1 d1)) ≤ volume (ellipsoid c2 (mkQuad a2 b2 d2)) ↔
      a2 * d2 - b2 ^ 2 ≤ a1 * d1 - b1 ^ 2 := by
  rw [volume_ellipsoid c1 a1 b1 d1 ha1 hdet1, volume_ellipsoid c2 a2 b2 d2 ha2 hdet2]
  have hvd_ne0 : volume unitDisk ≠ 0 := ne_of_gt unitDisk_volume_pos
  have hvd_netop : volume unitDisk ≠ ⊤ := ne_of_lt unitDisk_volume_lt_top
  rw [ENNReal.mul_le_mul_iff_left hvd_ne0 hvd_netop]
  have h2 : 0 ≤ 1 / Real.sqrt (a2 * d2 - b2 ^ 2) := by positivity
  rw [ENNReal.ofReal_le_ofReal_iff h2]
  have hp1 : 0 < Real.sqrt (a1 * d1 - b1 ^ 2) := Real.sqrt_pos.2 hdet1
  have hp2 : 0 < Real.sqrt (a2 * d2 - b2 ^ 2) := Real.sqrt_pos.2 hdet2
  constructor
  · intro h
    exact (Real.sqrt_le_sqrt_iff hdet1.le).1 ((one_div_le_one_div hp1 hp2).1 h)
  · intro h
    exact (one_div_le_one_div hp1 hp2).2 (Real.sqrt_le_sqrt h)

lemma ellipsoid_center_zero {p : VectorNorm E2} {c : E2} {Q : QuadraticForm ℝ E2}
    (hsub : ellipsoid c Q ⊆ unitBall p) : ellipsoid 0 Q ⊆ unitBall p := by
  intro v hv
  simp only [ellipsoid, Set.mem_ofPred_eq, sub_zero] at hv
  have h1 : c + v ∈ unitBall p := hsub (by simp [ellipsoid, hv])
  have h2 : c - v ∈ unitBall p := hsub (by
    simp only [ellipsoid, Set.mem_ofPred_eq, sub_sub_cancel_left]
    rw [QuadraticMap.map_neg]
    exact hv)
  have h3 : v - c ∈ unitBall p := by
    have : -(c - v) = v - c := by abel
    rw [unitBall, Set.mem_ofPred_eq, ← this, map_neg_eq_map]
    exact h2
  have hv_eq : v = (1 / 2 : ℝ) • (c + v) + (1 / 2 : ℝ) • (v - c) := by
    ext i
    simp
    ring
  rw [unitBall, Set.mem_ofPred_eq, hv_eq]
  calc p.val ((1 / 2 : ℝ) • (c + v) + (1 / 2 : ℝ) • (v - c))
      ≤ p.val ((1 / 2 : ℝ) • (c + v)) + p.val ((1 / 2 : ℝ) • (v - c)) := map_add_le_add p.val _ _
    _ = (1 / 2 : ℝ) * p.val (c + v) + (1 / 2 : ℝ) * p.val (v - c) := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 := by
        have hp1 : p.val (c + v) ≤ 1 := h1
        have hp3 : p.val (v - c) ≤ 1 := h3
        linarith
    _ = 1 := by norm_num

lemma ellipsoid_eq_unitBall_center_zero {q : VectorNorm E2} {c : E2} {Q : QuadraticForm ℝ E2}
    (hQ : QuadraticMap.PosDef Q) (heq : unitBall q = ellipsoid c Q) : c = 0 := by
  by_contra hc
  have hQc : 0 < Q c := hQ c hc
  have hqc : 0 < q.val c := lt_of_le_of_ne (apply_nonneg q.val c) (fun h => hc (q.property c h.symm))
  let t : ℝ := 1 + 1 / Real.sqrt (Q c)
  have ht_mem : t • c ∈ ellipsoid c Q := by
    simp only [ellipsoid, Set.mem_ofPred_eq]
    have hsub : t • c - c = (1 / Real.sqrt (Q c)) • c := by
      ext i; simp [t]; ring
    rw [hsub, QuadraticMap.map_smul, smul_eq_mul]
    have hsq : (1 / Real.sqrt (Q c)) * (1 / Real.sqrt (Q c)) = (Q c)⁻¹ := by
      rw [one_div, ← mul_inv, Real.mul_self_sqrt hQc.le]
    rw [hsq, inv_mul_cancel₀ hQc.ne']
  have hnt_mem : (-t) • c ∈ ellipsoid c Q := by
    rw [← heq] at ht_mem ⊢
    rw [unitBall, Set.mem_ofPred_eq, neg_smul, map_neg_eq_map]
    exact ht_mem
  simp only [ellipsoid, Set.mem_ofPred_eq] at hnt_mem
  have hsub2 : (-t) • c - c = (-(t + 1)) • c := by
    ext i; simp; ring
  rw [hsub2, QuadraticMap.map_smul, smul_eq_mul] at hnt_mem
  have hcalc : -(t + 1) * -(t + 1) * Q c = (2 + 1 / Real.sqrt (Q c)) ^ 2 * Q c := by
    simp only [t]; ring
  rw [hcalc] at hnt_mem
  have hge : (2 + 1 / Real.sqrt (Q c)) ^ 2 * Q c =
      4 * Q c + 4 * Real.sqrt (Q c) + 1 := by
    have hsq_ne : Real.sqrt (Q c) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hQc)
    have hsq : (Real.sqrt (Q c)) ^ 2 = Q c := Real.sq_sqrt hQc.le
    calc (2 + 1 / Real.sqrt (Q c)) ^ 2 * Q c
        = (2 + 1 / Real.sqrt (Q c)) ^ 2 * (Real.sqrt (Q c)) ^ 2 := by rw [hsq]
      _ = ((2 + 1 / Real.sqrt (Q c)) * Real.sqrt (Q c)) ^ 2 := by ring
      _ = (2 * Real.sqrt (Q c) + 1) ^ 2 := by congr 1; field_simp [hsq_ne]
      _ = 4 * (Real.sqrt (Q c)) ^ 2 + 4 * Real.sqrt (Q c) + 1 := by ring
      _ = 4 * Q c + 4 * Real.sqrt (Q c) + 1 := by rw [hsq]
  rw [hge] at hnt_mem
  have hsqpos : 0 < Real.sqrt (Q c) := Real.sqrt_pos.2 hQc
  linarith

lemma ellipsoid_sub_unitBall_iff {p : VectorNorm E2} {Q : QuadraticForm ℝ E2}
    (hQ : QuadraticMap.PosDef Q) :
    ellipsoid 0 Q ⊆ unitBall p ↔ ∀ x : E2, (p.val x) ^ 2 ≤ Q x := by
  constructor
  · intro hsub x
    by_cases hx : x = 0
    · subst hx; simp
    · have hQx : 0 < Q x := hQ x hx
      let t : ℝ := 1 / Real.sqrt (Q x)
      have ht : 0 < t := by positivity
      have hmem : t • x ∈ ellipsoid 0 Q := by
        simp only [ellipsoid, Set.mem_ofPred_eq, sub_zero, QuadraticMap.map_smul, smul_eq_mul]
        have : t * t = (Q x)⁻¹ := by
          simp only [t]
          rw [one_div, ← mul_inv, Real.mul_self_sqrt hQx.le]
        rw [this, inv_mul_cancel₀ hQx.ne']
      have hp : p.val (t • x) ≤ 1 := hsub hmem
      rw [map_smul_eq_mul, Real.norm_of_nonneg ht.le] at hp
      have hpx : p.val x ≤ Real.sqrt (Q x) := by
        simp only [t, one_div] at hp
        exact (inv_mul_le_iff₀ (Real.sqrt_pos.2 hQx)).1 hp |>.trans_eq (mul_one _)
      have hsq := sq_le_sq' (by linarith [apply_nonneg p.val x, Real.sqrt_nonneg (Q x)]) hpx
      rwa [Real.sq_sqrt hQx.le] at hsq
  · intro h x hx
    simp only [ellipsoid, Set.mem_ofPred_eq, sub_zero] at hx
    show p.val x ≤ 1
    have hsq : (p.val x) ^ 2 ≤ 1 := (h x).trans hx
    nlinarith [apply_nonneg p.val x]

lemma norm_equiv_euclid (p : VectorNorm E2) :
    ∃ r R : ℝ, 0 < r ∧ 0 < R ∧
      ∀ x : E2, r * Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) ≤ p.val x ∧
        p.val x ≤ R * Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) := by
  let R : ℝ := p.val e0 + p.val e1 + 1
  have hR : 0 < R := by
    have h0 := apply_nonneg p.val e0
    have h1 := apply_nonneg p.val e1
    linarith
  have hupper : ∀ x : E2, p.val x ≤ R * Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) := by
    intro x
    have h1 : p.val x ≤ |x 0| * p.val e0 + |x 1| * p.val e1 := by
      conv_lhs => rw [e2_decomp x]
      calc p.val (x 0 • e0 + x 1 • e1)
          ≤ p.val (x 0 • e0) + p.val (x 1 • e1) := map_add_le_add p.val _ _
        _ = |x 0| * p.val e0 + |x 1| * p.val e1 := by
            rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have ha0 : |x 0| ≤ Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x 1)])
    have ha1 : |x 1| ≤ Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x 0)])
    have hnn0 := apply_nonneg p.val e0
    have hnn1 := apply_nonneg p.val e1
    have hsqnn := Real.sqrt_nonneg ((x 0) ^ 2 + (x 1) ^ 2)
    nlinarith
  have hcont : Continuous (fun x : E2 => p.val x) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (2 * R), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq]
    have hdiff : |p.val y - p.val x| ≤ p.val (y - x) := by
      rw [abs_le]
      constructor
      · have := map_add_le_add p.val y (x - y)
        have hsub : y + (x - y) = x := by abel
        rw [hsub] at this
        have hneg : p.val (x - y) = p.val (y - x) := by
          have : -(y - x) = x - y := by abel
          rw [← this, map_neg_eq_map]
        linarith
      · have := map_add_le_add p.val x (y - x)
        have hsub : x + (y - x) = y := by abel
        rw [hsub] at this
        linarith
    have hxy0 : |(y - x) 0| < ε / (2 * R) := by
      have := lt_of_le_of_lt (norm_le_pi_norm (y - x) 0) (by simpa [dist_eq_norm] using hy)
      simpa [Real.norm_eq_abs] using this
    have hxy1 : |(y - x) 1| < ε / (2 * R) := by
      have := lt_of_le_of_lt (norm_le_pi_norm (y - x) 1) (by simpa [dist_eq_norm] using hy)
      simpa [Real.norm_eq_abs] using this
    have hsq : Real.sqrt (((y - x) 0) ^ 2 + ((y - x) 1) ^ 2) < 2 * (ε / (2 * R)) := by
      have h0 : ((y - x) 0) ^ 2 < (ε / (2 * R)) ^ 2 := by
        nlinarith [(abs_lt.1 hxy0).1, (abs_lt.1 hxy0).2]
      have h1 : ((y - x) 1) ^ 2 < (ε / (2 * R)) ^ 2 := by
        nlinarith [(abs_lt.1 hxy1).1, (abs_lt.1 hxy1).2]
      have hlt : ((y - x) 0) ^ 2 + ((y - x) 1) ^ 2 < (2 * (ε / (2 * R))) ^ 2 := by nlinarith
      calc Real.sqrt (((y - x) 0) ^ 2 + ((y - x) 1) ^ 2)
          < Real.sqrt ((2 * (ε / (2 * R))) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt
        _ = 2 * (ε / (2 * R)) := Real.sqrt_sq (by positivity)
    calc |p.val y - p.val x| ≤ p.val (y - x) := hdiff
      _ ≤ R * Real.sqrt (((y - x) 0) ^ 2 + ((y - x) 1) ^ 2) := hupper (y - x)
      _ < R * (2 * (ε / (2 * R))) := by nlinarith
      _ = ε := by field_simp [hR.ne']
  let S : Set E2 := {x : E2 | (x 0) ^ 2 + (x 1) ^ 2 = 1}
  have hS_closed : IsClosed S := by
    have hc : Continuous (fun x : E2 => (x 0) ^ 2 + (x 1) ^ 2) := by fun_prop
    exact isClosed_eq hc continuous_const
  have hS_sub : S ⊆ Metric.closedBall (0 : E2) 1 := by
    intro x hx
    simp only [S, Set.mem_ofPred_eq] at hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · have h0 : (x 0) ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 1)]
      exact abs_le.2 (abs_le_of_sq_le_sq' h0 zero_le_one)
    · have h1 : (x 1) ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0)]
      exact abs_le.2 (abs_le_of_sq_le_sq' h1 zero_le_one)
  have hS_compact : IsCompact S := (isCompact_closedBall (0 : E2) 1).of_isClosed_subset hS_closed hS_sub
  have hS_nonempty : S.Nonempty := ⟨e0, by simp [S, e0]⟩
  obtain ⟨x0, hx0S, hx0min⟩ := hS_compact.exists_isMinOn hS_nonempty hcont.continuousOn
  have hx0_ne : x0 ≠ 0 := by
    intro h0
    rw [h0] at hx0S
    simp [S] at hx0S
  have hr : 0 < p.val x0 := by
    have hnn := apply_nonneg p.val x0
    have hne : p.val x0 ≠ 0 := fun h => hx0_ne (p.property x0 h)
    exact lt_of_le_of_ne hnn hne.symm
  refine ⟨p.val x0, R, hr, hR, fun x => ⟨?_, hupper x⟩⟩
  by_cases hx : x = 0
  · subst hx; simp
  · have hn_pos : 0 < (x 0) ^ 2 + (x 1) ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      apply hx
      ext i
      fin_cases i <;> assumption
    let s := Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.2 hn_pos
    have hu_mem : s⁻¹ • x ∈ S := by
      simp only [S, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
      have : (s⁻¹ * x 0) ^ 2 + (s⁻¹ * x 1) ^ 2 = (s ^ 2)⁻¹ * ((x 0) ^ 2 + (x 1) ^ 2) := by ring
      rw [this, Real.sq_sqrt hn_pos.le, inv_mul_cancel₀ hn_pos.ne']
    have hmin : p.val x0 ≤ p.val (s⁻¹ • x) := hx0min hu_mem
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hs_pos.le)] at hmin
    have := mul_le_mul_of_nonneg_right hmin hs_pos.le
    calc p.val x0 * s ≤ s⁻¹ * p.val x * s := this
      _ = p.val x := by field_simp [hs_pos.ne']

lemma exists_john_ellipsoid (p : VectorNorm E2) :
    ∃ q : VectorNorm E2, IsJohnEllipsoid volume (unitBall p) (unitBall q) := by
  obtain ⟨r, R, hr, hR, heq⟩ := norm_equiv_euclid p
  have hrleR : r ≤ R := by
    have h1 := (heq e0).1
    have h2 := (heq e0).2
    have he0 : Real.sqrt ((e0 0) ^ 2 + (e0 1) ^ 2) = 1 := by simp [e0]
    rw [he0, mul_one] at h1 h2
    linarith
  let M : ℝ := (R ^ 4 + r ^ 4) / r ^ 2
  let S : Set (ℝ × ℝ × ℝ) :=
    {t | r ^ 2 ≤ t.1 ∧ r ^ 2 ≤ t.2.2 ∧
      r ^ 4 ≤ t.1 * t.2.2 - t.2.1 ^ 2 ∧
      t.1 * t.2.2 - t.2.1 ^ 2 ≤ R ^ 4 ∧
      t.1 + t.2.2 ≤ M ∧
      ∀ x : E2, (p.val x) ^ 2 ≤ mkQuad t.1 t.2.1 t.2.2 x}
  have hS_ne : S.Nonempty := by
    refine ⟨(R ^ 2, 0, R ^ 2), ?_⟩
    refine ⟨by nlinarith, by nlinarith, ?_, ?_, ?_, ?_⟩
    · have : R ^ 2 * R ^ 2 - 0 ^ 2 = R ^ 4 := by ring
      rw [this]
      exact pow_le_pow_left₀ hr.le hrleR 4
    · linarith [show R ^ 2 * R ^ 2 - 0 ^ 2 = R ^ 4 by ring]
    · simp only [M]
      rw [le_div_iff₀ (sq_pos_of_pos hr)]
      nlinarith [sq_nonneg (R ^ 2 - r ^ 2)]
    · intro x
      have hle : p.val x ≤ R * Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) := (heq x).2
      have hsq := sq_le_sq' (by linarith [apply_nonneg p.val x, Real.sqrt_nonneg ((x 0) ^ 2 + (x 1) ^ 2)]) hle
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      simp only [mkQuad_apply]
      nlinarith
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {t : ℝ × ℝ × ℝ | r ^ 2 ≤ t.1} :=
      isClosed_le continuous_const continuous_fst
    have h2 : IsClosed {t : ℝ × ℝ × ℝ | r ^ 2 ≤ t.2.2} :=
      isClosed_le continuous_const (continuous_snd.comp continuous_snd)
    have h3 : IsClosed {t : ℝ × ℝ × ℝ | r ^ 4 ≤ t.1 * t.2.2 - t.2.1 ^ 2} :=
      isClosed_le continuous_const (by fun_prop)
    have h4 : IsClosed {t : ℝ × ℝ × ℝ | t.1 * t.2.2 - t.2.1 ^ 2 ≤ R ^ 4} :=
      isClosed_le (by fun_prop) continuous_const
    have h5 : IsClosed {t : ℝ × ℝ × ℝ | t.1 + t.2.2 ≤ M} :=
      isClosed_le (by fun_prop) continuous_const
    have h6 : IsClosed {t : ℝ × ℝ × ℝ | ∀ x : E2, (p.val x) ^ 2 ≤ mkQuad t.1 t.2.1 t.2.2 x} := by
      have : {t : ℝ × ℝ × ℝ | ∀ x : E2, (p.val x) ^ 2 ≤ mkQuad t.1 t.2.1 t.2.2 x} =
          ⋂ x : E2, {t : ℝ × ℝ × ℝ | (p.val x) ^ 2 ≤ mkQuad t.1 t.2.1 t.2.2 x} := by
        ext t; simp
      rw [this]
      refine isClosed_iInter fun x => ?_
      simp only [mkQuad_apply]
      exact isClosed_le continuous_const (by fun_prop)
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
  have hS_sub : S ⊆ Set.Icc 0 M ×ˢ (Set.Icc (-M) M ×ˢ Set.Icc 0 M) := by
    rintro ⟨a, b, d⟩ ⟨ha, hd, hdet_lo, _, hsum, _⟩
    have ha0 : 0 ≤ a := by nlinarith
    have hd0 : 0 ≤ d := by nlinarith
    have haM : a ≤ M := by linarith
    have hdM : d ≤ M := by linarith
    have hb2 : b ^ 2 ≤ M ^ 2 := by nlinarith
    have hb : b ∈ Set.Icc (-M) M := by
      constructor <;> nlinarith
    exact ⟨⟨ha0, haM⟩, hb, ⟨hd0, hdM⟩⟩
  have hS_compact : IsCompact S :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hS_closed hS_sub
  obtain ⟨⟨a0, b0, d0⟩, hmem0, hmin0⟩ :=
    hS_compact.exists_isMinOn hS_ne (show Continuous (fun t : ℝ × ℝ × ℝ => t.1 * t.2.2 - t.2.1 ^ 2) by fun_prop).continuousOn
  rcases hmem0 with ⟨ha0, hd0, hdet0_lo, hdet0_hi, hsum0, hdom0⟩
  have ha0_pos : 0 < a0 := by nlinarith
  have hdet0_pos : 0 < a0 * d0 - b0 ^ 2 := by nlinarith [pow_pos hr 4]
  let q0 := quadNorm a0 b0 d0 ha0_pos hdet0_pos
  refine ⟨q0, ?_, ?_, ?_⟩
  · refine ⟨0, mkQuad a0 b0 d0, (quad_posDef_iff a0 b0 d0).2 ⟨ha0_pos, hdet0_pos⟩, ?_⟩
    exact unitBall_quadNorm a0 b0 d0 ha0_pos hdet0_pos
  · rw [unitBall_quadNorm]
    exact (ellipsoid_sub_unitBall_iff ((quad_posDef_iff a0 b0 d0).2 ⟨ha0_pos, hdet0_pos⟩)).2 hdom0
  · intro c Q hQ hsub
    rw [quad_eq_mkQuad Q] at hQ hsub ⊢
    set a := Q e0
    set b := QuadraticMap.polar Q e0 e1 / 2
    set d := Q e1
    obtain ⟨ha_pos, hdet_pos⟩ := (quad_posDef_iff a b d).1 hQ
    rw [unitBall_quadNorm, volume_ellipsoid_le_iff c 0 a b d a0 b0 d0 ha_pos hdet_pos ha0_pos hdet0_pos]
    by_cases hbig : R ^ 4 < a * d - b ^ 2
    · linarith
    · push Not at hbig
      have hsub0 : ellipsoid 0 (mkQuad a b d) ⊆ unitBall p := ellipsoid_center_zero hsub
      have hdom : ∀ x : E2, (p.val x) ^ 2 ≤ mkQuad a b d x :=
        (ellipsoid_sub_unitBall_iff hQ).1 hsub0
      have hpsd : ∀ x : E2, r ^ 2 * ((x 0) ^ 2 + (x 1) ^ 2) ≤ mkQuad a b d x := by
        intro x
        have h1 := (heq x).1
        have hsq := pow_le_pow_left₀ (by positivity) h1 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
        exact hsq.trans (hdom x)
      have ha_lo : r ^ 2 ≤ a := by
        have := hpsd e0
        simpa [mkQuad_apply, e0] using this
      have hd_lo : r ^ 2 ≤ d := by
        have := hpsd e1
        simpa [mkQuad_apply, e1] using this
      have hdiff_psd : 0 ≤ (a - r ^ 2) * (d - r ^ 2) - b ^ 2 := by
        by_cases ha_eq : a = r ^ 2
        · have hb0 : b = 0 := by
            by_contra hb_ne
            let v : E2 := ![-b, 1]
            have := hpsd v
            simp only [mkQuad_apply, v, ha_eq] at this
            have h1 : ∀ t : ℝ, 0 ≤ 2 * b * t + (d - r ^ 2) := by
              intro t
              have := hpsd ![t, 1]
              simp only [mkQuad_apply, ha_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at this
              nlinarith
            have h2 := h1 (-(d - r ^ 2 + 1) / (2 * b))
            have h3 : 2 * b * (-(d - r ^ 2 + 1) / (2 * b)) + (d - r ^ 2) = -1 := by
              field_simp [hb_ne]
              ring
            linarith
          rw [ha_eq, hb0]; norm_num
        · have hapos' : 0 < a - r ^ 2 := sub_pos.2 (lt_of_le_of_ne ha_lo (Ne.symm ha_eq))
          let v : E2 := ![-b, a - r ^ 2]
          have hv := hpsd v
          simp only [mkQuad_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
          have hcalc : (a - r ^ 2) * ((a - r ^ 2) * (d - r ^ 2) - b ^ 2) =
              a * (-b) ^ 2 + 2 * b * (-b) * (a - r ^ 2) + d * (a - r ^ 2) ^ 2 -
                r ^ 2 * ((-b) ^ 2 + (a - r ^ 2) ^ 2) := by ring
          nlinarith
      have hdet_lo : r ^ 4 ≤ a * d - b ^ 2 := by nlinarith
      have hsum_hi : a + d ≤ M := by
        simp only [M]
        rw [le_div_iff₀ (sq_pos_of_pos hr)]
        nlinarith
      have hmem : (a, b, d) ∈ S := ⟨ha_lo, hd_lo, hdet_lo, hbig, hsum_hi, hdom⟩
      exact hmin0 hmem

-- Linear functional seminorm on E2
def linSeminorm (u v : ℝ) : Seminorm ℝ E2 where
  toFun x := |u * x 0 + v * x 1|
  map_zero' := by simp
  add_le' x y := by
    have : u * (x + y) 0 + v * (x + y) 1 = (u * x 0 + v * x 1) + (u * y 0 + v * y 1) := by
      simp; ring
    rw [this]
    exact abs_add_le _ _
  neg' x := by
    have : u * (-x) 0 + v * (-x) 1 = -(u * x 0 + v * x 1) := by simp; ring
    rw [this, abs_neg]
  smul' r x := by
    have : u * (r • x) 0 + v * (r • x) 1 = r * (u * x 0 + v * x 1) := by
      simp [smul_eq_mul]; ring
    rw [this, abs_mul, Real.norm_eq_abs]

lemma linSeminorm_apply (u v : ℝ) (x : E2) : linSeminorm u v x = |u * x 0 + v * x 1| := rfl

-- Counterexample norms for 0 < δ ≤ 1/8
noncomputable def octNorm0 (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8) : VectorNorm E2 :=
  let u1 := Real.sqrt (1 / 2 - δ)
  let v1 := Real.sqrt (1 / 2 + δ)
  let sn : Seminorm ℝ E2 :=
    (linSeminorm u1 v1 ⊔ linSeminorm u1 (-v1)) ⊔ (linSeminorm v1 u1 ⊔ linSeminorm v1 (-u1))
  ⟨sn, fun x hx => by
    have h1 : |u1 * x 0 + v1 * x 1| = 0 := by
      have hle : linSeminorm u1 v1 x ≤ sn x :=
        le_trans le_sup_left le_sup_left
      rw [hx] at hle
      exact le_antisymm hle (abs_nonneg _)
    have h2 : |u1 * x 0 - v1 * x 1| = 0 := by
      have hle : linSeminorm u1 (-v1) x ≤ sn x :=
        le_trans le_sup_right le_sup_left
      rw [hx] at hle
      have : linSeminorm u1 (-v1) x = |u1 * x 0 - v1 * x 1| := by
        simp [linSeminorm_apply]; ring_nf
      rw [this] at hle
      exact le_antisymm hle (abs_nonneg _)
    have hu : 0 < u1 := Real.sqrt_pos.2 (by linarith)
    have hv : 0 < v1 := Real.sqrt_pos.2 (by linarith)
    rw [abs_eq_zero] at h1 h2
    have hx0 : x 0 = 0 := by nlinarith
    have hx1 : x 1 = 0 := by nlinarith
    ext i
    fin_cases i <;> assumption⟩

noncomputable def octNorm1 (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8) : VectorNorm E2 :=
  let u1 := Real.sqrt (1 / 2 - δ)
  let v1 := Real.sqrt (1 / 2 + δ)
  let s := 1 / Real.sqrt (1 - 4 * δ ^ 2)
  let sn : Seminorm ℝ E2 :=
    (linSeminorm (s * u1) (s * v1) ⊔ linSeminorm (s * u1) (-(s * v1))) ⊔
      (linSeminorm v1 u1 ⊔ linSeminorm v1 (-u1))
  ⟨sn, fun x hx => by
    have h1 : |v1 * x 0 + u1 * x 1| = 0 := by
      have hle : linSeminorm v1 u1 x ≤ sn x :=
        le_trans le_sup_left le_sup_right
      rw [hx] at hle
      exact le_antisymm hle (abs_nonneg _)
    have h2 : |v1 * x 0 - u1 * x 1| = 0 := by
      have hle : linSeminorm v1 (-u1) x ≤ sn x :=
        le_trans le_sup_right le_sup_right
      rw [hx] at hle
      have : linSeminorm v1 (-u1) x = |v1 * x 0 - u1 * x 1| := by
        simp [linSeminorm_apply]; ring_nf
      rw [this] at hle
      exact le_antisymm hle (abs_nonneg _)
    have hu : 0 < u1 := Real.sqrt_pos.2 (by linarith)
    have hv : 0 < v1 := Real.sqrt_pos.2 (by linarith)
    rw [abs_eq_zero] at h1 h2
    have hx0 : x 0 = 0 := by nlinarith
    have hx1 : x 1 = 0 := by nlinarith
    ext i
    fin_cases i <;> assumption⟩

-- Key algebraic lemma: if ellipsoid 0 (mkQuad a b d) ⊆ {|u x + v y| ≤ C} and {|u x - v y| ≤ C},
-- then (d / Δ) * u^2 + (a / Δ) * v^2 ≤ C^2.
lemma ellipsoid_strip_bound {a b d u v C : ℝ}
    (_ha : 0 < a) (hdet : 0 < a * d - b ^ 2) (_hC : 0 ≤ C)
    (hplus : ∀ x : E2, mkQuad a b d x ≤ 1 → |u * x 0 + v * x 1| ≤ C)
    (hminus : ∀ x : E2, mkQuad a b d x ≤ 1 → |u * x 0 - v * x 1| ≤ C) :
    (d / (a * d - b ^ 2)) * u ^ 2 + (a / (a * d - b ^ 2)) * v ^ 2 ≤ C ^ 2 := by
  set Δ := a * d - b ^ 2
  have hsingle : ∀ (u' v' : ℝ),
      (∀ x : E2, mkQuad a b d x ≤ 1 → |u' * x 0 + v' * x 1| ≤ C) →
      (d * u' ^ 2 - 2 * b * u' * v' + a * v' ^ 2) / Δ ≤ C ^ 2 := by
    intro u' v' hbd
    set S := d * u' ^ 2 - 2 * b * u' * v' + a * v' ^ 2
    by_cases hS : S ≤ 0
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg hS hdet.le) (sq_nonneg C)
    · push Not at hS
      let t := 1 / Real.sqrt (Δ * S)
      have ht_pos : 0 < t := by positivity
      let x : E2 := ![t * (d * u' - b * v'), t * (-b * u' + a * v')]
      have hQx : mkQuad a b d x = 1 := by
        simp only [mkQuad_apply, x, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hid : a * (t * (d * u' - b * v')) ^ 2 +
            2 * b * (t * (d * u' - b * v')) * (t * (-b * u' + a * v')) +
            d * (t * (-b * u' + a * v')) ^ 2 = t ^ 2 * (Δ * S) := by
          simp only [Δ, S]; ring
        rw [hid]
        have ht2 : t ^ 2 = (Δ * S)⁻¹ := by
          simp only [t]
          rw [one_div, inv_pow, Real.sq_sqrt (mul_pos hdet hS).le]
        rw [ht2, inv_mul_cancel₀ (mul_pos hdet hS).ne']
      have hle := hbd x hQx.le
      have hlin : u' * x 0 + v' * x 1 = t * S := by
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, S]
        ring
      rw [hlin] at hle
      have hsq : (t * S) ^ 2 ≤ C ^ 2 := by
        have := sq_le_sq' (by linarith [(abs_le.1 hle).1]) (abs_le.1 hle).2
        exact this
      have ht2 : t ^ 2 = (Δ * S)⁻¹ := by
        simp only [t]
        rw [one_div, inv_pow, Real.sq_sqrt (mul_pos hdet hS).le]
      have hcalc : (t * S) ^ 2 = S / Δ := by
        rw [mul_pow, ht2]
        field_simp [hdet.ne', hS.ne']
      rwa [hcalc] at hsq
  have hp := hsingle u v hplus
  have hm := hsingle u (-v) (fun x hx => by
    have := hminus x hx
    simpa [sub_eq_add_neg, neg_mul] using this)
  have havg : (d / Δ) * u ^ 2 + (a / Δ) * v ^ 2 =
      ((d * u ^ 2 - 2 * b * u * v + a * v ^ 2) / Δ +
        (d * u ^ 2 - 2 * b * u * (-v) + a * (-v) ^ 2) / Δ) / 2 := by
    field_simp [hdet.ne']
    ring
  rw [havg]
  linarith

-- Exact John ellipsoid of octNorm0 δ is the unit disk
lemma john_octNorm0 (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8)
    (q : VectorNorm E2) (hq : IsJohnEllipsoid volume (unitBall (octNorm0 δ hδ0 hδ1)) (unitBall q)) :
    unitBall q = unitDisk := by
  rcases hq with ⟨⟨c, Q, hQpos, hqeq⟩, hqsub, hqmax⟩
  have hc0 : c = 0 := ellipsoid_eq_unitBall_center_zero hQpos hqeq
  subst hc0
  rw [quad_eq_mkQuad Q] at hQpos hqeq
  set a := Q e0
  set b := QuadraticMap.polar Q e0 e1 / 2
  set d := Q e1
  obtain ⟨ha_pos, hdet_pos⟩ := (quad_posDef_iff a b d).1 hQpos
  set u1 := Real.sqrt (1 / 2 - δ)
  set v1 := Real.sqrt (1 / 2 + δ)
  have hu1_sq : u1 ^ 2 = 1 / 2 - δ := Real.sq_sqrt (by linarith)
  have hv1_sq : v1 ^ 2 = 1 / 2 + δ := Real.sq_sqrt (by linarith)
  have hdisk_sub : ellipsoid 0 (mkQuad 1 0 1) ⊆ unitBall (octNorm0 δ hδ0 hδ1) := by
    intro x hx
    simp only [ellipsoid, Set.mem_ofPred_eq, sub_zero, mkQuad_apply] at hx
    have hnorm : (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 := by linarith
    have hlin : ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 → |u * x 0 + v * x 1| ≤ 1 := by
      intro u v huv
      have hcs : (u * x 0 + v * x 1) ^ 2 ≤ (u ^ 2 + v ^ 2) * ((x 0) ^ 2 + (x 1) ^ 2) := by
        nlinarith [sq_nonneg (u * x 1 - v * x 0)]
      rw [huv, one_mul] at hcs
      have hcs' : (u * x 0 + v * x 1) ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith
      exact abs_le.2 (abs_le_of_sq_le_sq' hcs' zero_le_one)
    show (octNorm0 δ hδ0 hδ1).val x ≤ 1
    simp only [octNorm0, Seminorm.sup_apply, linSeminorm_apply]
    refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
    · exact hlin u1 v1 (by rw [hu1_sq, hv1_sq]; ring)
    · exact hlin u1 (-v1) (by rw [neg_sq, hu1_sq, hv1_sq]; ring)
    · exact hlin v1 u1 (by rw [hu1_sq, hv1_sq]; ring)
    · exact hlin v1 (-u1) (by rw [neg_sq, hu1_sq, hv1_sq]; ring)
  have hvol := hqmax 0 (mkQuad 1 0 1) ((quad_posDef_iff 1 0 1).2 (by norm_num)) hdisk_sub
  rw [hqeq, volume_ellipsoid_le_iff 0 0 1 0 1 a b d (by norm_num) (by norm_num) ha_pos hdet_pos] at hvol
  have hdet_le1 : a * d - b ^ 2 ≤ 1 := by linarith
  have hsub' : ellipsoid 0 (mkQuad a b d) ⊆ unitBall (octNorm0 δ hδ0 hδ1) := hqeq ▸ hqsub
  have hb1 : (d / (a * d - b ^ 2)) * u1 ^ 2 + (a / (a * d - b ^ 2)) * v1 ^ 2 ≤ 1 ^ 2 := by
    apply ellipsoid_strip_bound ha_pos hdet_pos zero_le_one
    · intro x hx
      have hmem : (octNorm0 δ hδ0 hδ1).val x ≤ 1 := hsub' (by simpa [ellipsoid] using hx)
      exact le_trans (le_trans le_sup_left le_sup_left) hmem
    · intro x hx
      have hmem : (octNorm0 δ hδ0 hδ1).val x ≤ 1 := hsub' (by simpa [ellipsoid] using hx)
      have hle : linSeminorm u1 (-v1) x ≤ 1 := le_trans (le_trans le_sup_right le_sup_left) hmem
      simpa [linSeminorm_apply, sub_eq_add_neg, neg_mul] using hle
  have hb2 : (d / (a * d - b ^ 2)) * v1 ^ 2 + (a / (a * d - b ^ 2)) * u1 ^ 2 ≤ 1 ^ 2 := by
    apply ellipsoid_strip_bound ha_pos hdet_pos zero_le_one
    · intro x hx
      have hmem : (octNorm0 δ hδ0 hδ1).val x ≤ 1 := hsub' (by simpa [ellipsoid] using hx)
      exact le_trans (le_trans le_sup_left le_sup_right) hmem
    · intro x hx
      have hmem : (octNorm0 δ hδ0 hδ1).val x ≤ 1 := hsub' (by simpa [ellipsoid] using hx)
      have hle : linSeminorm v1 (-u1) x ≤ 1 := le_trans (le_trans le_sup_right le_sup_right) hmem
      simpa [linSeminorm_apply, sub_eq_add_neg, neg_mul] using hle
  set Δ := a * d - b ^ 2
  set C := d / Δ
  set D := a / Δ
  have hD_pos : 0 < D := div_pos ha_pos hdet_pos
  have hC_pos : 0 < C := by
    have hd_pos : 0 < d := by nlinarith [sq_nonneg b]
    exact div_pos hd_pos hdet_pos
  have hCD_sum : C + D ≤ 2 := by
    have : C * (u1 ^ 2 + v1 ^ 2) + D * (v1 ^ 2 + u1 ^ 2) ≤ 2 := by linarith
    rw [hu1_sq, hv1_sq] at this
    linarith
  have hCD_prod : C * D ≤ 1 := by
    have hsq : (C + D) ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg (C - D)]
  have hinv_le : 1 / Δ ≤ C * D := by
    have hid : C * D - 1 / Δ = b ^ 2 / Δ ^ 2 := by
      simp only [C, D, Δ]
      field_simp [hdet_pos.ne']
      ring
    have hnn : 0 ≤ b ^ 2 / Δ ^ 2 := by positivity
    linarith
  have hΔ_ge1 : 1 ≤ Δ := by
    have : 1 / Δ ≤ 1 := hinv_le.trans hCD_prod
    exact (div_le_one hdet_pos).1 this
  have hΔ_eq1 : Δ = 1 := le_antisymm hdet_le1 hΔ_ge1
  have hinv1 : 1 / Δ = 1 := by rw [hΔ_eq1]; norm_num
  have hb_zero : b = 0 := by
    have hid : C * D - 1 / Δ = b ^ 2 / Δ ^ 2 := by
      simp only [C, D, Δ]
      field_simp [hdet_pos.ne']
      ring
    have hb2_le : b ^ 2 / Δ ^ 2 ≤ 0 := by linarith
    rw [hΔ_eq1] at hb2_le
    nlinarith [sq_nonneg b]
  have hCD_eq1 : C * D = 1 := by linarith
  have hC_eq_D : C = D := by
    have hsq : (C + D) ^ 2 ≤ 4 := by nlinarith
    have hle0 : (C - D) ^ 2 ≤ 0 := by nlinarith
    have h0 : C - D = 0 := sq_eq_zero_iff.1 (le_antisymm hle0 (sq_nonneg _))
    linarith
  have hC_eq1 : C = 1 := by
    have h2 : C ^ 2 = 1 := by rw [← hC_eq_D] at hCD_eq1; linarith [show C * C = C ^ 2 by ring]
    have hsub : (C - 1) * (C + 1) = 0 := by linarith [show (C - 1) * (C + 1) = C ^ 2 - 1 by ring]
    exact (mul_eq_zero.1 hsub).elim (fun h => sub_eq_zero.1 h) (fun h => by linarith)
  have ha_eq1 : a = 1 := by
    have : a / Δ = 1 := by linarith
    rw [hΔ_eq1, div_one] at this
    exact this
  have hd_eq1 : d = 1 := by
    have : d / Δ = 1 := by linarith
    rw [hΔ_eq1, div_one] at this
    exact this
  rw [hqeq, ha_eq1, hb_zero, hd_eq1]
  ext x
  simp only [ellipsoid, unitDisk, Set.mem_ofPred_eq, sub_zero, mkQuad_apply]
  constructor <;> intro h <;> linarith

-- Pure algebraic helper for octNorm1 optimality (fast, no tactic clutter)
lemma octNorm1_alg {δ a b d : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8)
    (ha_pos : 0 < a) (hdet_pos : 0 < a * d - b ^ 2)
    (hdet_le : a * d - b ^ 2 ≤ 1 / ((1 + δ - 2 * δ ^ 2) * (1 - δ - 2 * δ ^ 2)))
    (hb1 : (d / (a * d - b ^ 2)) * (1 / 2 - δ) + (a / (a * d - b ^ 2)) * (1 / 2 + δ) ≤ 1 - 4 * δ ^ 2)
    (hb2 : (d / (a * d - b ^ 2)) * (1 / 2 + δ) + (a / (a * d - b ^ 2)) * (1 / 2 - δ) ≤ 1) :
    a = 1 / (1 + δ - 2 * δ ^ 2) ∧ b = 0 := by
  generalize hr_eq : 1 - 4 * δ ^ 2 = r at hb1
  generalize hc0_eq : 1 + δ - 2 * δ ^ 2 = c0sq at hdet_le ⊢
  generalize hd0_eq : 1 - δ - 2 * δ ^ 2 = d0sq at hdet_le
  generalize hΔ_eq0 : a * d - b ^ 2 = Δ at hdet_pos hdet_le hb1 hb2
  generalize hC_eq0 : d / Δ = C at hb1 hb2
  generalize hD_eq0 : a / Δ = D at hb1 hb2
  have hc0sq_pos : 0 < c0sq := by nlinarith
  have hd0sq_pos : 0 < d0sq := by nlinarith
  have hd_pos : 0 < d := by nlinarith [sq_nonneg b]
  have hC_pos : 0 < C := hC_eq0 ▸ div_pos hd_pos hdet_pos
  have hD_pos : 0 < D := hD_eq0 ▸ div_pos ha_pos hdet_pos
  have hlam1 : 0 < 3 / 2 - 2 * δ ^ 2 := by nlinarith
  have hlam2 : 0 < 1 / 2 - 2 * δ ^ 2 := by nlinarith
  have hcomb : d0sq * C + c0sq * D ≤ 2 * c0sq * d0sq := by
    have h1 := mul_le_mul_of_nonneg_left hb1 hlam1.le
    have h2 := mul_le_mul_of_nonneg_left hb2 hlam2.le
    have hlhs : (3 / 2 - 2 * δ ^ 2) * (C * (1 / 2 - δ) + D * (1 / 2 + δ)) +
        (1 / 2 - 2 * δ ^ 2) * (C * (1 / 2 + δ) + D * (1 / 2 - δ)) = d0sq * C + c0sq * D := by
      rw [← hc0_eq, ← hd0_eq]; ring
    have hrhs : (3 / 2 - 2 * δ ^ 2) * r + (1 / 2 - 2 * δ ^ 2) * 1 = 2 * c0sq * d0sq := by
      rw [← hr_eq, ← hc0_eq, ← hd0_eq]; ring
    linarith
  have hsum_nn : 0 ≤ d0sq * C + c0sq * D := by positivity
  have hCD_le : C * D ≤ c0sq * d0sq := by
    have h4 : 4 * (d0sq * C) * (c0sq * D) ≤ (d0sq * C + c0sq * D) ^ 2 := by
      nlinarith [sq_nonneg (d0sq * C - c0sq * D)]
    have hsq : (d0sq * C + c0sq * D) ^ 2 ≤ (2 * c0sq * d0sq) ^ 2 :=
      pow_le_pow_left₀ hsum_nn hcomb 2
    have h5 : 4 * c0sq * d0sq * (C * D) ≤ 4 * c0sq * d0sq * (c0sq * d0sq) := by linarith
    exact le_of_mul_le_mul_left h5 (by positivity)
  have hinv_id : C * D - 1 / Δ = b ^ 2 / Δ ^ 2 := by
    rw [← hC_eq0, ← hD_eq0]
    field_simp [hdet_pos.ne']
    rw [← hΔ_eq0]
    ring
  have hinv_le : 1 / Δ ≤ C * D := by
    have hnn : 0 ≤ b ^ 2 / Δ ^ 2 := by positivity
    linarith
  have hΔ_ge : 1 / (c0sq * d0sq) ≤ Δ := by
    have h1 : 1 / Δ ≤ c0sq * d0sq := hinv_le.trans hCD_le
    rw [div_le_iff₀ hdet_pos] at h1
    rw [div_le_iff₀ (mul_pos hc0sq_pos hd0sq_pos)]
    linarith
  have hΔ_eq : Δ = 1 / (c0sq * d0sq) := le_antisymm hdet_le hΔ_ge
  have hinv_eq : 1 / Δ = c0sq * d0sq := by rw [hΔ_eq, one_div_one_div]
  have hb_zero : b = 0 := by
    have hb2_le : b ^ 2 / Δ ^ 2 ≤ 0 := by linarith
    have hΔ2_pos : 0 < Δ ^ 2 := sq_pos_of_pos hdet_pos
    have hb2_le0 : b ^ 2 ≤ 0 :=
      (div_nonpos_iff.1 hb2_le).elim (fun h => by linarith) (fun h => h.1)
    exact sq_eq_zero_iff.1 (le_antisymm hb2_le0 (sq_nonneg b))
  have hCD_eq : C * D = c0sq * d0sq := le_antisymm hCD_le (by linarith)
  have hdiff_zero : d0sq * C = c0sq * D := by
    have hsq : (d0sq * C + c0sq * D) ^ 2 ≤ (2 * c0sq * d0sq) ^ 2 :=
      pow_le_pow_left₀ hsum_nn hcomb 2
    have hid : (d0sq * C - c0sq * D) ^ 2 = (d0sq * C + c0sq * D) ^ 2 - 4 * c0sq * d0sq * (C * D) := by
      ring
    have hle0 : (d0sq * C - c0sq * D) ^ 2 ≤ 0 := by rw [hid, hCD_eq]; linarith
    have h0 : d0sq * C - c0sq * D = 0 := sq_eq_zero_iff.1 (le_antisymm hle0 (sq_nonneg _))
    linarith
  have hD_eq : D = d0sq := by
    have h1 : c0sq * D ^ 2 = d0sq * (C * D) := by
      calc c0sq * D ^ 2 = (c0sq * D) * D := by ring
        _ = (d0sq * C) * D := by rw [hdiff_zero]
        _ = d0sq * (C * D) := by ring
    rw [hCD_eq] at h1
    have h2 : c0sq * D ^ 2 = c0sq * d0sq ^ 2 := by linarith
    have h3 : D ^ 2 = d0sq ^ 2 := mul_left_cancel₀ hc0sq_pos.ne' h2
    have hsub : (D - d0sq) * (D + d0sq) = 0 := by
      have hid : (D - d0sq) * (D + d0sq) = D ^ 2 - d0sq ^ 2 := by ring
      linarith
    exact (mul_eq_zero.1 hsub).elim (fun h => sub_eq_zero.1 h) (fun h => by linarith)
  have ha_eq : a = 1 / c0sq := by
    have h1 : a = D * Δ := by rw [← hD_eq0]; field_simp [hdet_pos.ne']
    rw [h1, hD_eq, hΔ_eq]
    field_simp [hc0sq_pos.ne', hd0sq_pos.ne']
  exact ⟨ha_eq, hb_zero⟩

-- Exact John ellipsoid of octNorm1 δ
lemma john_octNorm1 (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8)
    (q : VectorNorm E2) (hq : IsJohnEllipsoid volume (unitBall (octNorm1 δ hδ0 hδ1)) (unitBall q)) :
    ∃ c0 : ℝ, c0 ^ 2 = 1 + δ - 2 * δ ^ 2 ∧ 0 < c0 ∧ ![c0, 0] ∈ unitBall q := by
  rcases hq with ⟨⟨c, Q, hQpos, hqeq⟩, hqsub, hqmax⟩
  have hc0 : c = 0 := ellipsoid_eq_unitBall_center_zero hQpos hqeq
  subst hc0
  rw [quad_eq_mkQuad Q] at hQpos hqeq
  set a := Q e0
  set b := QuadraticMap.polar Q e0 e1 / 2
  set d := Q e1
  obtain ⟨ha_pos, hdet_pos⟩ := (quad_posDef_iff a b d).1 hQpos
  set u1 := Real.sqrt (1 / 2 - δ)
  set v1 := Real.sqrt (1 / 2 + δ)
  set r := 1 - 4 * δ ^ 2
  set s := 1 / Real.sqrt r
  have hr_pos : 0 < r := by show 0 < 1 - 4 * δ ^ 2; nlinarith
  have hu1_sq : u1 ^ 2 = 1 / 2 - δ := Real.sq_sqrt (by linarith)
  have hv1_sq : v1 ^ 2 = 1 / 2 + δ := Real.sq_sqrt (by linarith)
  have hs_sq : s ^ 2 = 1 / r := by
    simp only [s, one_div, inv_pow, Real.sq_sqrt hr_pos.le]
  set c0sq := 1 + δ - 2 * δ ^ 2
  set d0sq := 1 - δ - 2 * δ ^ 2
  have hc0sq_pos : 0 < c0sq := by show 0 < 1 + δ - 2 * δ ^ 2; nlinarith
  have hd0sq_pos : 0 < d0sq := by show 0 < 1 - δ - 2 * δ ^ 2; nlinarith
  have ha_ref : 0 < 1 / c0sq := by positivity
  have hdet_ref : 0 < (1 / c0sq) * (1 / d0sq) - 0 ^ 2 := by
    have : (1 / c0sq) * (1 / d0sq) - 0 ^ 2 = (1 / c0sq) * (1 / d0sq) := by ring
    rw [this]; positivity
  have href_sub : ellipsoid 0 (mkQuad (1 / c0sq) 0 (1 / d0sq)) ⊆ unitBall (octNorm1 δ hδ0 hδ1) := by
    intro x hx
    simp only [ellipsoid, Set.mem_ofPred_eq, sub_zero, mkQuad_apply] at hx
    have hnorm : (x 0) ^ 2 / c0sq + (x 1) ^ 2 / d0sq ≤ 1 := by
      have : 1 / c0sq * (x 0) ^ 2 + 2 * 0 * x 0 * x 1 + 1 / d0sq * (x 1) ^ 2 =
          (x 0) ^ 2 / c0sq + (x 1) ^ 2 / d0sq := by ring
      linarith
    have hlin : ∀ u v : ℝ, c0sq * u ^ 2 + d0sq * v ^ 2 ≤ 1 → |u * x 0 + v * x 1| ≤ 1 := by
      intro u v huv
      have hcs : (u * x 0 + v * x 1) ^ 2 ≤
          (c0sq * u ^ 2 + d0sq * v ^ 2) * ((x 0) ^ 2 / c0sq + (x 1) ^ 2 / d0sq) := by
        have hid : (c0sq * u ^ 2 + d0sq * v ^ 2) * ((x 0) ^ 2 / c0sq + (x 1) ^ 2 / d0sq) -
            (u * x 0 + v * x 1) ^ 2 =
            (c0sq * d0sq)⁻¹ * (c0sq * u * x 1 - d0sq * v * x 0) ^ 2 := by
          field_simp [hc0sq_pos.ne', hd0sq_pos.ne']
          ring
        have hnn : 0 ≤ (c0sq * d0sq)⁻¹ * (c0sq * u * x 1 - d0sq * v * x 0) ^ 2 := by positivity
        linarith
      have hle1 : (u * x 0 + v * x 1) ^ 2 ≤ 1 := by
        nlinarith [show 0 ≤ (x 0) ^ 2 / c0sq + (x 1) ^ 2 / d0sq by positivity]
      have hle1' : (u * x 0 + v * x 1) ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa using hle1
      exact abs_le.2 (abs_le_of_sq_le_sq' hle1' zero_le_one)
    show (octNorm1 δ hδ0 hδ1).val x ≤ 1
    simp only [octNorm1, Seminorm.sup_apply, linSeminorm_apply]
    have h1eq : c0sq * u1 ^ 2 + d0sq * v1 ^ 2 = r := by
      rw [hu1_sq, hv1_sq]; simp only [c0sq, d0sq, r]; ring
    have h2eq : c0sq * v1 ^ 2 + d0sq * u1 ^ 2 = 1 := by
      rw [hu1_sq, hv1_sq]; simp only [c0sq, d0sq]; ring
    have hs1 : c0sq * (s * u1) ^ 2 + d0sq * (s * v1) ^ 2 = 1 := by
      have : c0sq * (s * u1) ^ 2 + d0sq * (s * v1) ^ 2 = s ^ 2 * (c0sq * u1 ^ 2 + d0sq * v1 ^ 2) := by
        ring
      rw [this, hs_sq, h1eq, one_div, inv_mul_cancel₀ hr_pos.ne']
    refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
    · exact hlin (s * u1) (s * v1) hs1.le
    · exact hlin (s * u1) (-(s * v1)) (by rw [neg_sq]; exact hs1.le)
    · exact hlin v1 u1 h2eq.le
    · exact hlin v1 (-u1) (by rw [neg_sq]; exact h2eq.le)
  have hvol := hqmax 0 (mkQuad (1 / c0sq) 0 (1 / d0sq))
    ((quad_posDef_iff _ _ _).2 ⟨ha_ref, hdet_ref⟩) href_sub
  rw [hqeq, volume_ellipsoid_le_iff 0 0 (1 / c0sq) 0 (1 / d0sq) a b d ha_ref hdet_ref ha_pos hdet_pos] at hvol
  have hdet_le : a * d - b ^ 2 ≤ 1 / (c0sq * d0sq) := by
    have : (1 / c0sq) * (1 / d0sq) - 0 ^ 2 = 1 / (c0sq * d0sq) := by ring
    linarith
  have hsub' : ellipsoid 0 (mkQuad a b d) ⊆ unitBall (octNorm1 δ hδ0 hδ1) := hqeq ▸ hqsub
  have hs_pos : 0 < s := by positivity
  have hb1 : (d / (a * d - b ^ 2)) * (1 / 2 - δ) + (a / (a * d - b ^ 2)) * (1 / 2 + δ) ≤ r := by
    have hbd := ellipsoid_strip_bound ha_pos hdet_pos (show 0 ≤ Real.sqrt r by positivity)
      (u := u1) (v := v1)
      (fun x hx => by
        have hmem : (octNorm1 δ hδ0 hδ1).val x ≤ 1 := hsub' (by simpa [ellipsoid] using hx)
        have hle : linSeminorm (s * u1) (s * v1) x ≤ 1 := le_trans (le_trans le_sup_left le_sup_left) hmem
        simp only [linSeminorm_apply] at hle
        have hf : s * u1 * x 0 + s * v1 * x 1 = s * (u1 * x 0 + v1 * x 1) := by ring
        rw [hf, abs_mul, abs_of_pos hs_pos] at hle
        simp only [s, one_div] at hle
        exact (inv_mul_le_iff₀ (Real.sqrt_pos.2 hr_pos)).1 hle |>.trans_eq (mul_one _))
      (fun x hx => by
        have hmem : (octNorm1 δ hδ0 hδ1).val x ≤ 1 := hsub' (by simpa [ellipsoid] using hx)
        have hle : linSeminorm (s * u1) (-(s * v1)) x ≤ 1 := le_trans (le_trans le_sup_right le_sup_left) hmem
        simp only [linSeminorm_apply] at hle
        have hf : s * u1 * x 0 + -(s * v1) * x 1 = s * (u1 * x 0 - v1 * x 1) := by ring
        rw [hf, abs_mul, abs_of_pos hs_pos] at hle
        simp only [s, one_div] at hle
        exact (inv_mul_le_iff₀ (Real.sqrt_pos.2 hr_pos)).1 hle |>.trans_eq (mul_one _))
    rw [Real.sq_sqrt hr_pos.le, hu1_sq, hv1_sq] at hbd
    exact hbd
  have hb2 : (d / (a * d - b ^ 2)) * (1 / 2 + δ) + (a / (a * d - b ^ 2)) * (1 / 2 - δ) ≤ 1 := by
    have hbd := ellipsoid_strip_bound ha_pos hdet_pos zero_le_one (u := v1) (v := u1)
      (fun x hx => by
        have hmem : (octNorm1 δ hδ0 hδ1).val x ≤ 1 := hsub' (by simpa [ellipsoid] using hx)
        exact le_trans (le_trans le_sup_left le_sup_right) hmem)
      (fun x hx => by
        have hmem : (octNorm1 δ hδ0 hδ1).val x ≤ 1 := hsub' (by simpa [ellipsoid] using hx)
        have hle : linSeminorm v1 (-u1) x ≤ 1 := le_trans (le_trans le_sup_right le_sup_right) hmem
        simpa [linSeminorm_apply, sub_eq_add_neg, neg_mul] using hle)
    rw [hu1_sq, hv1_sq, one_pow] at hbd
    exact hbd
  obtain ⟨ha_eq, hb_zero⟩ := octNorm1_alg hδ0 hδ1 ha_pos hdet_pos hdet_le hb1 hb2
  refine ⟨Real.sqrt c0sq, Real.sq_sqrt hc0sq_pos.le, Real.sqrt_pos.2 hc0sq_pos, ?_⟩
  rw [hqeq]
  simp only [ellipsoid, Set.mem_ofPred_eq, sub_zero, mkQuad_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, ha_eq, hb_zero]
  rw [Real.sq_sqrt hc0sq_pos.le]
  have : 1 / c0sq * c0sq + 2 * 0 * Real.sqrt c0sq * 0 + d * 0 ^ 2 = 1 := by
    field_simp [hc0sq_pos.ne']
    ring
  linarith

lemma normDistance_oct_le (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8) :
    normDistance (octNorm0 δ hδ0 hδ1) (octNorm1 δ hδ0 hδ1) ≤ 4 * δ ^ 2 := by
  set r := 1 - 4 * δ ^ 2
  set s := 1 / Real.sqrt r
  have hr_pos : 0 < r := by nlinarith
  have hs_ge1 : 1 ≤ s := by
    simp only [s]
    rw [le_div_iff₀ (Real.sqrt_pos.2 hr_pos), one_mul]
    exact Real.sqrt_le_one.2 (by nlinarith)
  have hp0_le_p1 : ∀ x : E2, (octNorm0 δ hδ0 hδ1).val x ≤ (octNorm1 δ hδ0 hδ1).val x := by
    intro x
    simp only [octNorm0, octNorm1, Seminorm.sup_apply, linSeminorm_apply]
    have hs_pos : 0 < s := by linarith
    apply sup_le_sup_right
    apply sup_le_sup
    · have hf : s * Real.sqrt (1 / 2 - δ) * x 0 + s * Real.sqrt (1 / 2 + δ) * x 1 =
          s * (Real.sqrt (1 / 2 - δ) * x 0 + Real.sqrt (1 / 2 + δ) * x 1) := by ring
      rw [hf, abs_mul, abs_of_pos hs_pos]
      exact le_mul_of_one_le_left (abs_nonneg _) hs_ge1
    · have hf : s * Real.sqrt (1 / 2 - δ) * x 0 + -(s * Real.sqrt (1 / 2 + δ)) * x 1 =
          s * (Real.sqrt (1 / 2 - δ) * x 0 + -Real.sqrt (1 / 2 + δ) * x 1) := by ring
      rw [hf, abs_mul, abs_of_pos hs_pos]
      exact le_mul_of_one_le_left (abs_nonneg _) hs_ge1
  have hp1_le_sp0 : ∀ x : E2, (octNorm1 δ hδ0 hδ1).val x ≤ s * (octNorm0 δ hδ0 hδ1).val x := by
    intro x
    simp only [octNorm0, octNorm1, Seminorm.sup_apply, linSeminorm_apply]
    have hs_pos : 0 < s := by linarith
    refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
    · have hf : s * Real.sqrt (1 / 2 - δ) * x 0 + s * Real.sqrt (1 / 2 + δ) * x 1 =
          s * (Real.sqrt (1 / 2 - δ) * x 0 + Real.sqrt (1 / 2 + δ) * x 1) := by ring
      rw [hf, abs_mul, abs_of_pos hs_pos]
      exact mul_le_mul_of_nonneg_left (le_trans le_sup_left le_sup_left) hs_pos.le
    · have hf : s * Real.sqrt (1 / 2 - δ) * x 0 + -(s * Real.sqrt (1 / 2 + δ)) * x 1 =
          s * (Real.sqrt (1 / 2 - δ) * x 0 + -Real.sqrt (1 / 2 + δ) * x 1) := by ring
      rw [hf, abs_mul, abs_of_pos hs_pos]
      exact mul_le_mul_of_nonneg_left (le_trans le_sup_right le_sup_left) hs_pos.le
    · exact le_trans (le_trans le_sup_left le_sup_right)
        (le_mul_of_one_le_left (le_trans (abs_nonneg _) (le_trans le_sup_left le_sup_right)) hs_ge1)
    · exact le_trans (le_trans le_sup_right le_sup_right)
        (le_mul_of_one_le_left (le_trans (abs_nonneg _) (le_trans le_sup_right le_sup_right)) hs_ge1)
  let T : Set ℝ := {t : ℝ | 1 ≤ t ∧
    unitBall (octNorm0 δ hδ0 hδ1) ⊆ t • unitBall (octNorm1 δ hδ0 hδ1) ∧
    unitBall (octNorm1 δ hδ0 hδ1) ⊆ t • unitBall (octNorm0 δ hδ0 hδ1)}
  have hs_mem : s ∈ T := by
    refine ⟨hs_ge1, ?_, ?_⟩
    · intro x hx
      refine ⟨s⁻¹ • x, ?_, smul_inv_smul₀ (by linarith) x⟩
      show (octNorm1 δ hδ0 hδ1).val (s⁻¹ • x) ≤ 1
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
      have h1 : (octNorm1 δ hδ0 hδ1).val x ≤ s * (octNorm0 δ hδ0 hδ1).val x := hp1_le_sp0 x
      have h2 : (octNorm0 δ hδ0 hδ1).val x ≤ 1 := hx
      have h3 : (octNorm1 δ hδ0 hδ1).val x ≤ s := by nlinarith
      exact (inv_mul_le_iff₀ (by linarith)).2 (by linarith)
    · intro x hx
      refine ⟨s⁻¹ • x, ?_, smul_inv_smul₀ (by linarith) x⟩
      show (octNorm0 δ hδ0 hδ1).val (s⁻¹ • x) ≤ 1
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
      have h1 : (octNorm0 δ hδ0 hδ1).val x ≤ (octNorm1 δ hδ0 hδ1).val x := hp0_le_p1 x
      have h2 : (octNorm1 δ hδ0 hδ1).val x ≤ 1 := hx
      have h3 : (octNorm0 δ hδ0 hδ1).val x ≤ s := by linarith
      exact (inv_mul_le_iff₀ (by linarith)).2 (by linarith)
  have hT_bdd : BddBelow T := ⟨1, fun t ht => ht.1⟩
  have hinf_ge1 : 1 ≤ sInf T := le_csInf ⟨s, hs_mem⟩ (fun t ht => ht.1)
  have hinf_le_s : sInf T ≤ s := csInf_le hT_bdd hs_mem
  have hlog_le : Real.log (sInf T) ≤ Real.log s :=
    Real.log_le_log (by linarith) hinf_le_s
  have hlog_s : Real.log s ≤ 4 * δ ^ 2 := by
    have hs_eq : Real.log s = (1 / 2) * Real.log (1 / r) := by
      simp only [s, one_div, Real.log_inv, Real.log_sqrt hr_pos.le]
      ring
    rw [hs_eq]
    have h1 : Real.log (1 / r) ≤ 1 / r - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : 1 / r - 1 ≤ 8 * δ ^ 2 := by
      have hr_ne : r ≠ 0 := hr_pos.ne'
      have hcalc : 1 / r - 1 = 4 * δ ^ 2 / r := by
        field_simp [hr_ne]
        simp only [r]
        ring
      rw [hcalc, div_le_iff₀ hr_pos]
      have hr_ge : 1 / 2 ≤ r := by nlinarith
      nlinarith [sq_nonneg δ]
    linarith
  exact hlog_le.trans hlog_s

lemma normDistance_john_ge (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8)
    (q0 q1 : VectorNorm E2)
    (hq0 : unitBall q0 = unitDisk)
    (hq1 : ∃ c0 : ℝ, c0 ^ 2 = 1 + δ - 2 * δ ^ 2 ∧ 0 < c0 ∧ ![c0, 0] ∈ unitBall q1) :
    δ / 8 ≤ normDistance q0 q1 := by
  obtain ⟨c0, hc0sq, hc0pos, hc0mem⟩ := hq1
  let T : Set ℝ := {t : ℝ | 1 ≤ t ∧
    unitBall q0 ⊆ t • unitBall q1 ∧ unitBall q1 ⊆ t • unitBall q0}
  -- Show T is nonempty using norm equivalence
  obtain ⟨r0, R0, hr0, hR0, heq0⟩ := norm_equiv_euclid q0
  obtain ⟨r1, R1, hr1, hR1, heq1⟩ := norm_equiv_euclid q1
  have hT_ne : T.Nonempty := by
    let t0 := max 1 (max (R1 / r0) (R0 / r1))
    have ht0_ge1 : 1 ≤ t0 := le_max_left _ _
    have ht0_pos : 0 < t0 := by linarith
    refine ⟨t0, ht0_ge1, ?_, ?_⟩
    · intro x hx
      refine ⟨t0⁻¹ • x, ?_, smul_inv_smul₀ ht0_pos.ne' x⟩
      show q1.val (t0⁻¹ • x) ≤ 1
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 ht0_pos.le)]
      have h1 : q1.val x ≤ R1 * Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) := (heq1 x).2
      have h2 : r0 * Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) ≤ q0.val x := (heq0 x).1
      have h3 : q0.val x ≤ 1 := hx
      have h4 : R1 / r0 ≤ t0 := le_trans (le_max_left _ _) (le_max_right _ _)
      have h5 : R1 ≤ t0 * r0 := (div_le_iff₀ hr0).1 h4
      have h6 : q1.val x ≤ t0 := by
        have hsq_le : Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) ≤ 1 / r0 := by
          rw [le_div_iff₀ hr0]; linarith
        calc q1.val x ≤ R1 * Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) := h1
          _ ≤ R1 * (1 / r0) := mul_le_mul_of_nonneg_left hsq_le hR1.le
          _ = R1 / r0 := by ring
          _ ≤ t0 := h4
      exact (inv_mul_le_iff₀ ht0_pos).2 (by linarith)
    · intro x hx
      refine ⟨t0⁻¹ • x, ?_, smul_inv_smul₀ ht0_pos.ne' x⟩
      show q0.val (t0⁻¹ • x) ≤ 1
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 ht0_pos.le)]
      have h1 : q0.val x ≤ R0 * Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) := (heq0 x).2
      have h2 : r1 * Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) ≤ q1.val x := (heq1 x).1
      have h3 : q1.val x ≤ 1 := hx
      have h4 : R0 / r1 ≤ t0 := le_trans (le_max_right _ _) (le_max_right _ _)
      have h6 : q0.val x ≤ t0 := by
        have hsq_le : Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) ≤ 1 / r1 := by
          rw [le_div_iff₀ hr1]; linarith
        calc q0.val x ≤ R0 * Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) := h1
          _ ≤ R0 * (1 / r1) := mul_le_mul_of_nonneg_left hsq_le hR0.le
          _ = R0 / r1 := by ring
          _ ≤ t0 := h4
      exact (inv_mul_le_iff₀ ht0_pos).2 (by linarith)
  have hlb : ∀ t ∈ T, c0 ≤ t := by
    intro t ht
    have hmem : ![c0, 0] ∈ t • unitBall q0 := ht.2.2 hc0mem
    rcases hmem with ⟨y, hy, hy_eq⟩
    rw [hq0] at hy
    simp only [unitDisk, Set.mem_ofPred_eq] at hy
    have hy0 : (y 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y 1), hy]
    have ht_pos : 0 < t := by linarith [ht.1]
    have heq0' : t * y 0 = c0 := by
      have := congr_fun hy_eq 0
      simpa [smul_eq_mul] using this
    have hc0_le : c0 ^ 2 ≤ t ^ 2 := by
      rw [← heq0', mul_pow]
      nlinarith [sq_nonneg t]
    nlinarith
  have hc0_le_inf : c0 ≤ sInf T := le_csInf hT_ne hlb
  have hlog_ge : Real.log c0 ≤ Real.log (sInf T) := Real.log_le_log hc0pos hc0_le_inf
  have hlog_c0 : δ / 8 ≤ Real.log c0 := by
    have h1 : Real.log (c0 ^ 2) = 2 * Real.log c0 := by rw [Real.log_pow]; ring
    have h2 : 1 + δ / 2 ≤ c0 ^ 2 := by rw [hc0sq]; nlinarith
    have h3 : Real.log (1 + δ / 2) ≤ Real.log (c0 ^ 2) :=
      Real.log_le_log (by linarith) h2
    -- Use log(1 + u) ≥ u / (1 + u) from log(1 / (1 + u)) ≤ 1 / (1 + u) - 1
    have h4 : (δ / 2) / (1 + δ / 2) ≤ Real.log (1 + δ / 2) := by
      have hpos : 0 < 1 + δ / 2 := by linarith
      have := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
      rw [Real.log_inv] at this
      have hid : 1 - (1 + δ / 2)⁻¹ = (δ / 2) / (1 + δ / 2) := by
        field_simp [hpos.ne']
        ring
      linarith
    have h5 : δ / 4 ≤ (δ / 2) / (1 + δ / 2) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    linarith
  exact hlog_c0.trans hlog_ge

-- Universe-lifting transport from E2 to ULift.{u} E2
def uliftEquiv : E2 ≃ₗ[ℝ] ULift.{u} E2 := ULift.moduleEquiv.symm

def liftNorm (p : VectorNorm E2) : VectorNorm (ULift.{u} E2) :=
  ⟨p.val.comp ULift.moduleEquiv.toLinearMap, fun x hx => by
    have h0 : x.down = 0 := p.property x.down hx
    exact ULift.ext _ _ h0⟩

def unliftNorm (p : VectorNorm (ULift.{u} E2)) : VectorNorm E2 :=
  ⟨p.val.comp uliftEquiv.toLinearMap, fun x hx => by
    have h0 : uliftEquiv x = 0 := p.property (uliftEquiv x) hx
    exact congr_arg ULift.down h0⟩

lemma liftNorm_unliftNorm (p : VectorNorm (ULift.{u} E2)) : liftNorm (unliftNorm p) = p := by
  apply Subtype.ext
  ext x
  rfl

lemma unliftNorm_liftNorm (p : VectorNorm E2) : unliftNorm (liftNorm p) = p := by
  apply Subtype.ext
  ext x
  rfl

lemma preimage_unitBall_liftNorm (p : VectorNorm E2) :
    ULift.up ⁻¹' unitBall (liftNorm.{u} p) = unitBall p := by
  ext x; rfl

lemma normDistance_liftNorm (p q : VectorNorm E2) :
    normDistance (liftNorm.{u} p) (liftNorm.{u} q) = normDistance p q := by
  unfold normDistance
  congr 2
  ext t
  constructor
  · rintro ⟨ht, h1, h2⟩
    refine ⟨ht, ?_, ?_⟩
    · intro x hx
      have hmem : ULift.up x ∈ t • unitBall (liftNorm.{u} q) := h1 hx
      rcases hmem with ⟨y, hy, hy_eq⟩
      refine ⟨y.down, hy, ?_⟩
      exact congr_arg ULift.down hy_eq
    · intro x hx
      have hmem : ULift.up x ∈ t • unitBall (liftNorm.{u} p) := h2 hx
      rcases hmem with ⟨y, hy, hy_eq⟩
      refine ⟨y.down, hy, ?_⟩
      exact congr_arg ULift.down hy_eq
  · rintro ⟨ht, h1, h2⟩
    refine ⟨ht, ?_, ?_⟩
    · intro x hx
      have hmem : x.down ∈ t • unitBall q := h1 hx
      rcases hmem with ⟨y, hy, hy_eq⟩
      refine ⟨ULift.up y, hy, ?_⟩
      exact ULift.ext _ _ hy_eq
    · intro x hx
      have hmem : x.down ∈ t • unitBall p := h2 hx
      rcases hmem with ⟨y, hy, hy_eq⟩
      refine ⟨ULift.up y, hy, ?_⟩
      exact ULift.ext _ _ hy_eq

lemma isJohnEllipsoid_liftNorm {p q : VectorNorm E2}
    (h : IsJohnEllipsoid volume (unitBall p) (unitBall q)) :
    IsJohnEllipsoid (Measure.map uliftEquiv volume)
      (unitBall (liftNorm.{u} p)) (unitBall (liftNorm.{u} q)) := by
  have hmap : ∀ s : Set (ULift.{u} E2),
      Measure.map uliftEquiv volume s = volume (ULift.up ⁻¹' s) := by
    intro s
    exact MeasurableEquiv.ulift.symm.map_apply s
  rcases h with ⟨⟨c, Q, hQpos, hqeq⟩, hqsub, hqmax⟩
  refine ⟨?_, ?_, ?_⟩
  · let Q' : QuadraticForm ℝ (ULift.{u} E2) := Q.comp ULift.moduleEquiv.toLinearMap
    refine ⟨ULift.up c, Q', ?_, ?_⟩
    · intro x hx
      have hxd : x.down ≠ 0 := fun h0 => hx (ULift.ext _ _ h0)
      exact hQpos x.down hxd
    · ext x
      have hx : x.down ∈ unitBall q ↔ x.down ∈ ellipsoid c Q := by rw [hqeq]
      exact hx
  · intro x hx
    exact hqsub hx
  · intro c' Q' hQ'pos hsub'
    rw [hmap, hmap, preimage_unitBall_liftNorm]
    let Q0 : QuadraticForm ℝ E2 := Q'.comp uliftEquiv.toLinearMap
    have hQ0pos : QuadraticMap.PosDef Q0 := by
      intro x hx
      have hxu : uliftEquiv x ≠ 0 := fun h0 => hx (congr_arg ULift.down h0)
      exact hQ'pos (uliftEquiv x) hxu
    have hpre_eq : ULift.up ⁻¹' ellipsoid c' Q' = ellipsoid c'.down Q0 := by
      ext x
      simp only [Set.mem_preimage, ellipsoid, Set.mem_ofPred_eq, Q0, QuadraticMap.comp_apply]
      rfl
    rw [hpre_eq]
    have hsub0 : ellipsoid c'.down Q0 ⊆ unitBall p := by
      intro x hx
      have : ULift.up x ∈ ellipsoid c' Q' := by
        rw [← hpre_eq] at hx; exact hx
      exact hsub' this
    exact hqmax c'.down Q0 hQ0pos hsub0

end OMA.P_mo_317277

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_317277.main) := by
  intro hmain
  let _ : FiniteDimensional ℝ (ULift OMA.P_mo_317277.E2) :=
    LinearEquiv.finiteDimensional OMA.P_mo_317277.uliftEquiv
  let μ : MeasureTheory.Measure (ULift OMA.P_mo_317277.E2) :=
    MeasureTheory.Measure.map OMA.P_mo_317277.uliftEquiv MeasureTheory.volume
  have _ : μ.IsAddHaarMeasure :=
    OMA.P_mo_317277.uliftEquiv.toContinuousLinearEquiv.isAddHaarMeasure_map MeasureTheory.volume
  let J0 : VectorNorm OMA.P_mo_317277.E2 → VectorNorm OMA.P_mo_317277.E2 :=
    fun p => Classical.choose (OMA.P_mo_317277.exists_john_ellipsoid p)
  have hJ0 : ∀ p, IsJohnEllipsoid MeasureTheory.volume (unitBall p) (unitBall (J0 p)) :=
    fun p => Classical.choose_spec (OMA.P_mo_317277.exists_john_ellipsoid p)
  let J : VectorNorm (ULift OMA.P_mo_317277.E2) → VectorNorm (ULift OMA.P_mo_317277.E2) :=
    fun p => OMA.P_mo_317277.liftNorm (J0 (OMA.P_mo_317277.unliftNorm p))
  have hJ : ∀ p, IsJohnEllipsoid μ (unitBall p) (unitBall (J p)) := by
    intro p
    have h := OMA.P_mo_317277.isJohnEllipsoid_liftNorm (hJ0 (OMA.P_mo_317277.unliftNorm p))
    rwa [OMA.P_mo_317277.liftNorm_unliftNorm] at h
  obtain ⟨L, hL0, hLip⟩ := hmain (ULift OMA.P_mo_317277.E2) μ J hJ
  let δ : ℝ := min (1 / 8) (1 / (64 * (L + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 8 := min_le_left _ _
  have hδL : δ ≤ 1 / (64 * (L + 1)) := min_le_right _ _
  let p0 := OMA.P_mo_317277.octNorm0 δ hδ0 hδ1
  let p1 := OMA.P_mo_317277.octNorm1 δ hδ0 hδ1
  have hdist_le : normDistance p0 p1 ≤ 4 * δ ^ 2 :=
    OMA.P_mo_317277.normDistance_oct_le δ hδ0 hδ1
  have hJ0_p0 : unitBall (J0 p0) = OMA.P_mo_317277.unitDisk :=
    OMA.P_mo_317277.john_octNorm0 δ hδ0 hδ1 (J0 p0) (hJ0 p0)
  have hJ0_p1 : ∃ c0 : ℝ, c0 ^ 2 = 1 + δ - 2 * δ ^ 2 ∧ 0 < c0 ∧ ![c0, 0] ∈ unitBall (J0 p1) :=
    OMA.P_mo_317277.john_octNorm1 δ hδ0 hδ1 (J0 p1) (hJ0 p1)
  have hdist_ge : δ / 8 ≤ normDistance (J0 p0) (J0 p1) :=
    OMA.P_mo_317277.normDistance_john_ge δ hδ0 hδ1 (J0 p0) (J0 p1) hJ0_p0 hJ0_p1
  have hLip01 : normDistance (J (OMA.P_mo_317277.liftNorm p0)) (J (OMA.P_mo_317277.liftNorm p1)) ≤
      L * normDistance (OMA.P_mo_317277.liftNorm p0) (OMA.P_mo_317277.liftNorm p1) :=
    hLip (OMA.P_mo_317277.liftNorm p0) (OMA.P_mo_317277.liftNorm p1)
  simp only [J, OMA.P_mo_317277.unliftNorm_liftNorm, OMA.P_mo_317277.normDistance_liftNorm] at hLip01
  have hcontra : δ / 8 ≤ L * (4 * δ ^ 2) :=
    le_trans hdist_ge (le_trans hLip01 (mul_le_mul_of_nonneg_left hdist_le hL0))
  have h1 : 4 * L * δ ≤ 1 / 16 := by
    have hL1 : L < L + 1 := by linarith
    have hmul : δ * (64 * (L + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 hδL
    nlinarith
  nlinarith
