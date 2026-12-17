import OMAStatements.S_mo_444232
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.NumberTheory.Real.Irrational

open OMA.S_mo_444232

namespace OMA.P_mo_444232

open Real Set Filter Topology

lemma rot_sq (a b t : ℝ) :
    (a * cos t - b * sin t) ^ 2 + (a * sin t + b * cos t) ^ 2 = a ^ 2 + b ^ 2 := by
  have := sin_sq_add_cos_sq t
  linear_combination (a ^ 2 + b ^ 2) * this

lemma rot_inv (p3 p4 b X Y : ℝ) (h : p3 ^ 2 + p4 ^ 2 = 1)
    (h1 : p3 * cos b - p4 * sin b = X) (h2 : p3 * sin b + p4 * cos b = Y) :
    cos b = p3 * X + p4 * Y ∧ sin b = p3 * Y - p4 * X := by
  constructor
  · linear_combination p3 * h1 + p4 * h2 - cos b * h
  · linear_combination (-p4) * h1 + p3 * h2 - sin b * h

lemma angle_of (z : ℂ) (h : z.re ^ 2 + z.im ^ 2 = 1) :
    cos (Complex.arg z) = z.re ∧ sin (Complex.arg z) = z.im := by
  have hn : ‖z‖ = 1 := by
    have h2 : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    have := norm_nonneg z
    nlinarith
  have h1 := Complex.norm_mul_cos_arg z
  have h2 := Complex.norm_mul_sin_arg z
  rw [hn, one_mul] at h1 h2
  exact ⟨h1, h2⟩

lemma trig_inj {b b' : ℝ} (hb : b ∈ Ioo (-π) π) (hb' : b' ∈ Ioo (-π) π)
    (hc : cos b = cos b') (hs : sin b = sin b') : b = b' := by
  have h1 : cos (b - b') = 1 := by
    rw [cos_sub, ← hc, ← hs]; nlinarith [sin_sq_add_cos_sq b]
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 h1
  have hpi := pi_pos
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hb1', hb2'⟩ := hb'
  have h2 : (n : ℝ) < 1 := by
    by_contra h; rw [not_lt] at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) hpi.le]
  have h3 : (-1 : ℝ) < n := by
    by_contra h; rw [not_lt] at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) hpi.le]
  have : n = 0 := by
    have : n < 1 := by exact_mod_cast h2
    have : -1 < n := by exact_mod_cast h3
    omega
  subst this; simp at hn; linarith

lemma fiber_countable (c d : ℝ) : {t : ℝ | cos t = c ∧ sin t = d}.Countable := by
  rcases Set.eq_empty_or_nonempty {t : ℝ | cos t = c ∧ sin t = d} with h | ⟨t0, ht0⟩
  · rw [h]; exact Set.countable_empty
  · apply (Set.countable_range (fun n : ℤ => t0 + n * (2 * π))).mono
    intro t ht
    have h1 : cos (t - t0) = 1 := by
      rw [cos_sub, ht.1, ht.2, ← ht0.1, ← ht0.2]; nlinarith [sin_sq_add_cos_sq t0]
    obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 h1
    exact ⟨n, by simp only; linarith⟩

lemma Ioo_not_countable {a b : ℝ} (h : a < b) : ¬ (Ioo a b).Countable := by
  intro hc
  have h1 := Cardinal.le_aleph0_iff_set_countable.2 hc
  rw [Cardinal.mk_Ioo_real h] at h1
  exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)

lemma interval_not_cover {E : Type*} {a b : ℝ} (hab : a < b) (S : Set E) (hS : S.Countable)
    (P : E → ℝ → Prop) (hP : ∀ q ∈ S, {s | s ∈ Ioo a b ∧ P q s}.Countable)
    (hcov : ∀ s ∈ Ioo a b, ∃ q ∈ S, P q s) : False := by
  apply Ioo_not_countable hab
  apply (hS.biUnion hP).mono
  intro s hs
  obtain ⟨q, hq, hPq⟩ := hcov s hs
  exact Set.mem_biUnion hq ⟨hs, hPq⟩

lemma cover0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (act : ℝ → E → E)
    (X U : Set E) (h : CoveredBySmoothFamilies act X U 0) :
    ∃ S : Set E, S.Countable ∧ S ⊆ X ∧ ∀ x ∈ U ∩ X, ∃ q ∈ S, x ∈ Orbit act q := by
  obtain ⟨N, dims, fs, hd, hf, hc⟩ := h
  refine ⟨⋃ i, fs i '' OpenDisk (dims i), ?_, ?_, ?_⟩
  · apply Set.countable_iUnion
    intro i
    apply Set.Subsingleton.countable
    apply Set.Subsingleton.image
    intro v _ w _
    funext j
    exact absurd j.2 (by have := hd i; omega)
  · intro q hq
    rw [Set.mem_iUnion] at hq
    obtain ⟨i, v, hv, rfl⟩ := hq
    exact (hf i).2 v hv
  · intro x hx
    obtain ⟨i, v, hv, hxo⟩ := hc x hx
    exact ⟨fs i v, Set.mem_iUnion.2 ⟨i, v, hv, rfl⟩, hxo⟩

lemma restr_to_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (act : ℝ → E → E)
    (X U : Set E) (m : ℕ) (h : CoveredByRestrictedEmbeddings act X U m) :
    CoveredBySmoothFamilies act X U m := by
  obtain ⟨N, dims, fs, hd, hf, hc⟩ := h
  exact ⟨N, dims, fs, hd, fun i => (hf i).1, hc⟩

lemma kron_zero (p : ℝ × ℝ × ℝ × ℝ) : kroneckerAct 0 p = p := by
  simp [kroneckerAct]

lemma kron_add (s t : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    kroneckerAct (s + t) p = kroneckerAct s (kroneckerAct t p) := by
  simp only [kroneckerAct, mul_add, cos_add, sin_add]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> ring

lemma kron_torus (t : ℝ) (p : ℝ × ℝ × ℝ × ℝ) (hp : p ∈ Torus2) : kroneckerAct t p ∈ Torus2 := by
  constructor
  · show (p.1 * cos t - p.2.1 * sin t) ^ 2 + (p.1 * sin t + p.2.1 * cos t) ^ 2 = 1
    rw [rot_sq]; exact hp.1
  · show (p.2.2.1 * cos (√2 * t) - p.2.2.2 * sin (√2 * t)) ^ 2 +
      (p.2.2.1 * sin (√2 * t) + p.2.2.2 * cos (√2 * t)) ^ 2 = 1
    rw [rot_sq]; exact hp.2

lemma torus_no0 (p : ℝ × ℝ × ℝ × ℝ) (hp : p ∈ Torus2) (U : Set (ℝ × ℝ × ℝ × ℝ))
    (hU : IsOpen U) (hpU : p ∈ U) : ¬ CoveredBySmoothFamilies kroneckerAct Torus2 U 0 := by
  intro h
  obtain ⟨S, hS, hSX, hcov⟩ := cover0 _ _ _ h
  obtain ⟨p1, p2, p3, p4⟩ := p
  have hp1 : p1 ^ 2 + p2 ^ 2 = 1 := hp.1
  have hp2 : p3 ^ 2 + p4 ^ 2 = 1 := hp.2
  let g : ℝ → ℝ × ℝ × ℝ × ℝ := fun b =>
    (p1, p2, p3 * cos b - p4 * sin b, p3 * sin b + p4 * cos b)
  have hg : Continuous g := by fun_prop
  have hg0 : g 0 = (p1, p2, p3, p4) := by simp [g]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hg) 0
    (by rw [Set.mem_preimage, hg0]; exact hpU)
  have hgT : ∀ b, g b ∈ Torus2 := fun b => ⟨hp1, by
    show (p3 * cos b - p4 * sin b) ^ 2 + (p3 * sin b + p4 * cos b) ^ 2 = 1
    rw [rot_sq]; exact hp2⟩
  have hm : 0 < min ε π := lt_min hε pi_pos
  apply interval_not_cover (a := -min ε π) (b := min ε π) (by linarith) S hS
    (fun q s => g s ∈ Orbit kroneckerAct q)
  · intro q hq
    have hqT := hSX hq
    obtain ⟨q1, q2, q3, q4⟩ := q
    have hq1 : q1 ^ 2 + q2 ^ 2 = 1 := hqT.1
    apply ((fiber_countable (q1 * p1 + q2 * p2) (q1 * p2 - q2 * p1)).biUnion
      (t := fun t _ => {s | s ∈ Ioo (-π) π ∧ kroneckerAct t (q1, q2, q3, q4) = g s})
      (fun t _ => ?_)).mono
    · intro s ⟨hs, t, ht⟩
      have ht1 : q1 * cos t - q2 * sin t = p1 := congrArg Prod.fst ht
      have ht2 : q1 * sin t + q2 * cos t = p2 := congrArg (fun x => x.2.1) ht
      have := rot_inv q1 q2 t p1 p2 hq1 ht1 ht2
      have hsπ : s ∈ Ioo (-π) π := ⟨by linarith [hs.1, min_le_right ε π],
        by linarith [hs.2, min_le_right ε π]⟩
      exact Set.mem_iUnion₂.2 ⟨t, this, hsπ, ht⟩
    · apply Set.Subsingleton.countable
      intro s ⟨hs, hts⟩ s' ⟨hs', hts'⟩
      have e := hts.symm.trans hts'
      have e3 : p3 * cos s - p4 * sin s = p3 * cos s' - p4 * sin s' :=
        congrArg (fun x => x.2.2.1) e
      have e4 : p3 * sin s + p4 * cos s = p3 * sin s' + p4 * cos s' :=
        congrArg (fun x => x.2.2.2) e
      have r1 := rot_inv p3 p4 s _ _ hp2 e3 e4
      have r2 := rot_inv p3 p4 s' _ _ hp2 rfl rfl
      apply trig_inj hs hs'
      · exact r1.1.trans r2.1.symm
      · exact r1.2.trans r2.2.symm
  · intro s hs
    have hgs : g s ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hs.1, hs.2, min_le_left ε π])
    obtain ⟨q, hq, hx⟩ := hcov (g s) ⟨hgs, hgT s⟩
    exact ⟨q, hq, hx⟩

lemma torus_cover (p : ℝ × ℝ × ℝ × ℝ) :
    ∃ U : Set (ℝ × ℝ × ℝ × ℝ), IsOpen U ∧ p ∈ U ∧
      CoveredBySmoothFamilies kroneckerAct Torus2 U 1 := by
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, 1, fun _ => 1,
    fun _ v => (1, 0, cos (8 * v 0), sin (8 * v 0)), fun _ => le_rfl, fun _ => ⟨?_, ?_⟩, ?_⟩
  · apply ContDiff.contDiffOn
    fun_prop
  · intro v _
    constructor
    · show (1 : ℝ) ^ 2 + 0 ^ 2 = 1; norm_num
    · show cos (8 * v 0) ^ 2 + sin (8 * v 0) ^ 2 = 1; rw [add_comm]; exact sin_sq_add_cos_sq _
  · rintro ⟨x1, x2, x3, x4⟩ ⟨-, hx⟩
    have hx1 : x1 ^ 2 + x2 ^ 2 = 1 := hx.1
    have hx2 : x3 ^ 2 + x4 ^ 2 = 1 := hx.2
    obtain ⟨ha1, ha2⟩ := angle_of ⟨x1, x2⟩ hx1
    obtain ⟨hb1, hb2⟩ := angle_of ⟨x3, x4⟩ hx2
    set a := Complex.arg ⟨x1, x2⟩
    set b := Complex.arg ⟨x3, x4⟩
    set c := b - √2 * a
    set k := round (c / (2 * π))
    have hk := abs_sub_round (c / (2 * π))
    have hpi := pi_pos
    set c' := c - k * (2 * π)
    have hc' : |c'| ≤ π := by
      have : c' = (2 * π) * (c / (2 * π) - k) := by
        simp only [c']; field_simp
      rw [this, abs_mul, abs_of_pos (by positivity)]
      nlinarith
    refine ⟨0, fun _ => c' / 8, ?_, a, ?_⟩
    · show ∑ i : Fin 1, (c' / 8) ^ 2 < 1
      simp only [Finset.univ_unique, Finset.sum_singleton]
      have := abs_le.1 hc'
      nlinarith [pi_le_four]
    · have h8 : 8 * (c' / 8) = c' := by ring
      have hcb : c' + √2 * a = b - k * (2 * π) := by simp only [c', c]; ring
      simp only [kroneckerAct, h8]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · simp only [one_mul, zero_mul, sub_zero]; exact ha1
      · simp only [one_mul, zero_mul, add_zero]; exact ha2
      · show cos c' * cos (√2 * a) - sin c' * sin (√2 * a) = x3
        rw [← cos_add, hcb, cos_sub_int_mul_two_pi]; exact hb1
      · show cos c' * sin (√2 * a) + sin c' * cos (√2 * a) = x4
        rw [show cos c' * sin (√2 * a) + sin c' * cos (√2 * a) = sin (c' + √2 * a) by
          rw [sin_add]; ring, hcb, sin_sub_int_mul_two_pi]; exact hb2

lemma kron_hit (P Q : ℝ × ℝ × ℝ × ℝ) (hP : P ∈ Torus2) (a b : ℝ)
    (ha1 : cos a = Q.1 * P.1 + Q.2.1 * P.2.1) (ha2 : sin a = Q.2.1 * P.1 - Q.1 * P.2.1)
    (hb1 : cos b = Q.2.2.1 * P.2.2.1 + Q.2.2.2 * P.2.2.2)
    (hb2 : sin b = Q.2.2.2 * P.2.2.1 - Q.2.2.1 * P.2.2.2)
    (k l : ℤ) (hφ : b - √2 * a = k * (2 * π) * √2 + l * (2 * π)) :
    kroneckerAct (a + k * (2 * π)) P = Q := by
  obtain ⟨c1, s1, c2, s2⟩ := P
  obtain ⟨x1, x2, x3, x4⟩ := Q
  have hP1 : c1 ^ 2 + s1 ^ 2 = 1 := hP.1
  have hP2 : c2 ^ 2 + s2 ^ 2 = 1 := hP.2
  simp only at ha1 ha2 hb1 hb2
  have hs : √2 * (a + k * (2 * π)) = b - l * (2 * π) := by linear_combination -hφ
  simp only [kroneckerAct, hs, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi,
    cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only
  · linear_combination c1 * ha1 - s1 * ha2 + x1 * hP1
  · linear_combination c1 * ha2 + s1 * ha1 + x2 * hP1
  · linear_combination c2 * hb1 - s2 * hb2 + x3 * hP2
  · linear_combination c2 * hb2 + s2 * hb1 + x4 * hP2

lemma small_pos (η : ℝ) (hη : 0 < η) :
    ∃ k l : ℤ, 0 < (k * (2 * π) * √2 + l * (2 * π) : ℝ) ∧
      (k * (2 * π) * √2 + l * (2 * π) : ℝ) < η := by
  have hpi := pi_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * π / η)
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := lt_trans (by positivity) hn
    exact_mod_cast this
  obtain ⟨j, k, hk, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le √2 hn0
  have hne : (k : ℝ) * √2 - j ≠ 0 := by
    intro h
    have hirr := irrational_sqrt_two.intCast_mul (m := k) (by omega)
    exact hirr.ne_int j (by linarith)
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hsmall : 2 * π * |(k : ℝ) * √2 - j| < η := by
    have h1 : 2 * π * |(k : ℝ) * √2 - j| ≤ 2 * π * (1 / (n + 1)) :=
      mul_le_mul_of_nonneg_left hjk (by positivity)
    have h2 : 2 * π * (1 / ((n : ℝ) + 1)) < η := by
      rw [div_lt_iff₀ hη] at hn
      rw [mul_one_div, div_lt_iff₀ hn1]
      nlinarith
    linarith
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨-k, j, ?_, ?_⟩
    · push_cast; nlinarith
    · rw [abs_of_neg h] at hsmall; push_cast; nlinarith
  · refine ⟨k, -j, ?_, ?_⟩
    · push_cast; nlinarith
    · rw [abs_of_pos h] at hsmall; push_cast; nlinarith

lemma between (y : ℝ) (hy : y ≠ 0) :
    ∃ k l : ℤ, (k * (2 * π) * √2 + l * (2 * π) : ℝ) ≠ 0 ∧
      (k * (2 * π) * √2 + l * (2 * π) : ℝ) ∈ uIcc 0 y := by
  rcases lt_or_gt_of_ne hy with h | h
  · obtain ⟨k, l, h1, h2⟩ := small_pos (-y) (by linarith)
    refine ⟨-k, -l, ?_, ?_⟩
    · push_cast; intro h3; linarith
    · rw [Set.mem_uIcc]; right; push_cast; constructor <;> linarith
  · obtain ⟨k, l, h1, h2⟩ := small_pos y h
    refine ⟨k, l, h1.ne', ?_⟩
    rw [Set.mem_uIcc]; left; constructor <;> linarith

lemma curve_hit (γ : ℝ → ℝ × ℝ × ℝ × ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hT : ∀ s ∈ Icc 0 δ, γ s ∈ Torus2) (hc : ContinuousOn γ (Icc 0 δ))
    (hpos : ∀ s ∈ Icc 0 δ, 0 < (γ s).1 * (γ 0).1 + (γ s).2.1 * (γ 0).2.1 ∧
      0 < (γ s).2.2.1 * (γ 0).2.2.1 + (γ s).2.2.2 * (γ 0).2.2.2) :
    ∃ s ∈ Ioc 0 δ, γ s ∈ Orbit kroneckerAct (γ 0) := by
  set P := γ 0 with hPdef
  have hP := hT 0 ⟨le_rfl, hδ.le⟩
  rw [← hPdef] at hP
  let F : ℝ × ℝ × ℝ × ℝ → ℂ := fun x =>
    ((x.1 * P.1 + x.2.1 * P.2.1 : ℝ) : ℂ) + ((x.2.1 * P.1 - x.1 * P.2.1 : ℝ) : ℂ) * Complex.I
  let G : ℝ × ℝ × ℝ × ℝ → ℂ := fun x =>
    ((x.2.2.1 * P.2.2.1 + x.2.2.2 * P.2.2.2 : ℝ) : ℂ) +
      ((x.2.2.2 * P.2.2.1 - x.2.2.1 * P.2.2.2 : ℝ) : ℂ) * Complex.I
  have hFc : Continuous F := by fun_prop
  have hGc : Continuous G := by fun_prop
  have hFre : ∀ x, (F x).re = x.1 * P.1 + x.2.1 * P.2.1 := by intro x; simp [F]
  have hFim : ∀ x, (F x).im = x.2.1 * P.1 - x.1 * P.2.1 := by intro x; simp [F]
  have hGre : ∀ x, (G x).re = x.2.2.1 * P.2.2.1 + x.2.2.2 * P.2.2.2 := by intro x; simp [G]
  have hGim : ∀ x, (G x).im = x.2.2.2 * P.2.2.1 - x.2.2.1 * P.2.2.2 := by intro x; simp [G]
  let φ : ℝ → ℝ := fun s => Complex.arg (G (γ s)) - √2 * Complex.arg (F (γ s))
  have hφc : ContinuousOn φ (Icc 0 δ) := by
    intro s hs
    have hγ := hc s hs
    have hFs : F (γ s) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inl (by rw [hFre]; exact (hpos s hs).1))
    have hGs : G (γ s) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inl (by rw [hGre]; exact (hpos s hs).2))
    have h1 : ContinuousWithinAt (fun s => Complex.arg (F (γ s))) (Icc 0 δ) s :=
      ((Complex.continuousAt_arg hFs).comp hFc.continuousAt).comp_continuousWithinAt hγ
    have h2 : ContinuousWithinAt (fun s => Complex.arg (G (γ s))) (Icc 0 δ) s :=
      ((Complex.continuousAt_arg hGs).comp hGc.continuousAt).comp_continuousWithinAt hγ
    exact h2.sub (continuousWithinAt_const.mul h1)
  have hP1 : P.1 ^ 2 + P.2.1 ^ 2 = 1 := hP.1
  have hP2 : P.2.2.1 ^ 2 + P.2.2.2 ^ 2 = 1 := hP.2
  have hφ0 : φ 0 = 0 := by
    have hF1 : F P = 1 := by
      apply Complex.ext
      · rw [hFre]; simp only [Complex.one_re]; linear_combination hP1
      · rw [hFim]; simp only [Complex.one_im]; ring
    have hG1 : G P = 1 := by
      apply Complex.ext
      · rw [hGre]; simp only [Complex.one_re]; linear_combination hP2
      · rw [hGim]; simp only [Complex.one_im]; ring
    show Complex.arg (G P) - √2 * Complex.arg (F P) = 0
    rw [hF1, hG1, Complex.arg_one]; ring
  -- find s with φ s in the group
  have key : ∃ s ∈ Ioc 0 δ, ∃ k l : ℤ, φ s = k * (2 * π) * √2 + l * (2 * π) := by
    by_cases hδ0 : φ δ = 0
    · exact ⟨δ, ⟨hδ, le_rfl⟩, 0, 0, by rw [hδ0]; simp⟩
    · obtain ⟨k, l, hne, hmem⟩ := between (φ δ) hδ0
      have hivt := intermediate_value_uIcc (a := 0) (b := δ) (f := φ)
        (by rw [Set.uIcc_of_le hδ.le]; exact hφc)
      rw [hφ0] at hivt
      obtain ⟨s, hs, hφs⟩ := hivt hmem
      rw [Set.uIcc_of_le hδ.le] at hs
      refine ⟨s, ⟨?_, hs.2⟩, k, l, hφs⟩
      rcases eq_or_lt_of_le hs.1 with h | h
      · exfalso; apply hne; rw [← hφs, ← h, hφ0]
      · exact h
  obtain ⟨s, hs, k, l, hφs⟩ := key
  have hsI : s ∈ Icc 0 δ := ⟨hs.1.le, hs.2⟩
  have hQ := hT s hsI
  have hQ1 : (γ s).1 ^ 2 + (γ s).2.1 ^ 2 = 1 := hQ.1
  have hQ2 : (γ s).2.2.1 ^ 2 + (γ s).2.2.2 ^ 2 = 1 := hQ.2
  obtain ⟨ha1, ha2⟩ := angle_of (F (γ s)) (by
    rw [hFre, hFim]; linear_combination (P.1 ^ 2 + P.2.1 ^ 2) * hQ1 + hP1)
  obtain ⟨hb1, hb2⟩ := angle_of (G (γ s)) (by
    rw [hGre, hGim]; linear_combination (P.2.2.1 ^ 2 + P.2.2.2 ^ 2) * hQ2 + hP2)
  rw [hFre] at ha1; rw [hFim] at ha2; rw [hGre] at hb1; rw [hGim] at hb2
  exact ⟨s, hs, _, kron_hit P (γ s) hP _ _ ha1 ha2 hb1 hb2 k l hφs⟩

lemma isOpen_disk (m : ℕ) : IsOpen (OpenDisk m) :=
  isOpen_lt (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const

lemma part3 (m : ℕ) (hm : 1 ≤ m) (f : (Fin m → ℝ) → ℝ × ℝ × ℝ × ℝ)
    (hf : ContinuousOn f (OpenDisk m)) (hT : ∀ v ∈ OpenDisk m, f v ∈ Torus2)
    (hinj : Set.InjOn f (OpenDisk m)) :
    ∃ v₁ ∈ OpenDisk m, ∃ v₂ ∈ OpenDisk m, f v₁ ≠ f v₂ ∧ f v₂ ∈ Orbit kroneckerAct (f v₁) := by
  let j0 : Fin m := ⟨0, hm⟩
  let e : ℝ → (Fin m → ℝ) := fun s j => s * (if j = j0 then 1 else 0)
  have hec : Continuous e := continuous_pi fun j => continuous_id.mul continuous_const
  have he : ∀ s, s ∈ Ioo (-1 : ℝ) 1 → e s ∈ OpenDisk m := by
    intro s hs
    show ∑ i, (e s i) ^ 2 < 1
    rw [Fintype.sum_eq_single j0 (fun i hi => by simp [e, hi])]
    show (s * (if j0 = j0 then (1:ℝ) else 0)) ^ 2 < 1
    rw [if_pos rfl, mul_one]
    nlinarith [hs.1, hs.2]
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hγ0 : ContinuousAt (fun s => f (e s)) 0 :=
    (hf.continuousAt ((isOpen_disk m).mem_nhds (he 0 h0))).comp hec.continuousAt
  set P := f (e 0) with hPdef
  have hP := hT _ (he 0 h0)
  rw [← hPdef] at hP
  have hP1 : P.1 ^ 2 + P.2.1 ^ 2 = 1 := hP.1
  have hP2 : P.2.2.1 ^ 2 + P.2.2.2 ^ 2 = 1 := hP.2
  have hA : ContinuousAt (fun s => (f (e s)).1 * P.1 + (f (e s)).2.1 * P.2.1) 0 :=
    ContinuousAt.comp (x := (0:ℝ)) (f := fun s => f (e s))
      (g := fun x : ℝ × ℝ × ℝ × ℝ => x.1 * P.1 + x.2.1 * P.2.1)
      (Continuous.continuousAt (by fun_prop)) hγ0
  have hC : ContinuousAt (fun s => (f (e s)).2.2.1 * P.2.2.1 + (f (e s)).2.2.2 * P.2.2.2) 0 :=
    ContinuousAt.comp (x := (0:ℝ)) (f := fun s => f (e s))
      (g := fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.1 * P.2.2.1 + x.2.2.2 * P.2.2.2)
      (Continuous.continuousAt (by fun_prop)) hγ0
  have hA0 : (0 : ℝ) < (f (e 0)).1 * P.1 + (f (e 0)).2.1 * P.2.1 := by
    rw [← hPdef]; nlinarith
  have hC0 : (0 : ℝ) < (f (e 0)).2.2.1 * P.2.2.1 + (f (e 0)).2.2.2 * P.2.2.2 := by
    rw [← hPdef]; nlinarith
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Ioo (-1 : ℝ) 1 ∧
      (0 < (f (e s)).1 * P.1 + (f (e s)).2.1 * P.2.1 ∧
       0 < (f (e s)).2.2.1 * P.2.2.1 + (f (e s)).2.2.2 * P.2.2.2) :=
    (show ∀ᶠ s in 𝓝 (0:ℝ), s ∈ Ioo (-1:ℝ) 1 from Ioo_mem_nhds h0.1 h0.2).and ((hA.eventually (lt_mem_nhds hA0)).and
      (hC.eventually (lt_mem_nhds hC0)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hI : ∀ s ∈ Icc 0 (ε / 2), s ∈ Ioo (-1 : ℝ) 1 ∧
      (0 < (f (e s)).1 * P.1 + (f (e s)).2.1 * P.2.1 ∧
       0 < (f (e s)).2.2.1 * P.2.2.1 + (f (e s)).2.2.2 * P.2.2.2) := by
    intro s hs
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2]
  obtain ⟨s, hs, hor⟩ := curve_hit (fun s => f (e s)) (ε / 2) (by linarith)
    (fun s hs => hT _ (he s (hI s hs).1))
    (hf.comp hec.continuousOn (fun s hs => he s (hI s hs).1))
    (fun s hs => (hI s hs).2)
  have hsI : s ∈ Icc 0 (ε / 2) := ⟨hs.1.le, hs.2⟩
  refine ⟨e 0, he 0 h0, e s, he s (hI s hsI).1, ?_, hor⟩
  intro heq
  have := hinj (he 0 h0) (he s (hI s hsI).1) heq
  have h2 := congrFun this j0
  simp [e] at h2
  linarith [hs.1]

lemma rot_zero (p : ℝ × ℝ) : rotAct 0 p = p := by simp [rotAct]

lemma rot_add (s t : ℝ) (p : ℝ × ℝ) : rotAct (s + t) p = rotAct s (rotAct t p) := by
  simp only [rotAct, cos_add, sin_add]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

lemma rot_no0 (p : ℝ × ℝ) (U : Set (ℝ × ℝ)) (hU : IsOpen U) (hpU : p ∈ U) :
    ¬ CoveredBySmoothFamilies rotAct Set.univ U 0 := by
  intro h
  obtain ⟨S, hS, -, hcov⟩ := cover0 _ _ _ h
  obtain ⟨p1, p2⟩ := p
  obtain ⟨σ, hσ1, hσ2⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 ≤ σ * p1 := by
    rcases le_total 0 p1 with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  let g : ℝ → ℝ × ℝ := fun s => (p1 + σ * s, p2)
  have hg : Continuous g := by fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hg) 0
    (by rw [Set.mem_preimage]; simpa [g] using hpU)
  apply interval_not_cover hε S hS (fun q s => g s ∈ Orbit rotAct q)
  · intro q _
    apply Set.Subsingleton.countable
    intro s ⟨hs, t, ht⟩ s' ⟨hs', t', ht'⟩
    have a1 : q.1 * cos t - q.2 * sin t = p1 + σ * s := congrArg Prod.fst ht
    have a2 : q.1 * sin t + q.2 * cos t = p2 := congrArg Prod.snd ht
    have b1 : q.1 * cos t' - q.2 * sin t' = p1 + σ * s' := congrArg Prod.fst ht'
    have b2 : q.1 * sin t' + q.2 * cos t' = p2 := congrArg Prod.snd ht'
    have r1 := rot_sq q.1 q.2 t
    have r2 := rot_sq q.1 q.2 t'
    rw [a1, a2] at r1
    rw [b1, b2] at r2
    have E : (p1 + σ * s) ^ 2 + p2 ^ 2 = (p1 + σ * s') ^ 2 + p2 ^ 2 := by rw [r1, r2]
    have key : (s - s') * (2 * σ * p1 + s + s') = 0 := by
      linear_combination E + (s' ^ 2 - s ^ 2) * hσ1
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · exfalso; linarith [hs.1, hs'.1]
  · intro s hs
    have hgs : g s ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hs.1, hs.2])
    obtain ⟨q, hq, hx⟩ := hcov (g s) ⟨hgs, Set.mem_univ _⟩
    exact ⟨q, hq, hx⟩

lemma rot_emb (R : ℝ) (hR : 0 < R) (n : ℕ) (hn : n ≤ 1) :
    IsRestrictedOrbitEmbedding rotAct Set.univ n
      (fun v => ((R / 2) * ∑ j, (v j + 1), (0 : ℝ))) := by
  have hF : Continuous (fun v : Fin n → ℝ => ((R / 2) * ∑ j, (v j + 1), (0 : ℝ))) := by
    fun_prop
  have hpos : ∀ v ∈ OpenDisk n, 0 ≤ (R / 2) * ∑ j, (v j + 1) := by
    intro v hv
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro j _
    have h1 : (v j) ^ 2 ≤ ∑ i, (v i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (v i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ i, (v i) ^ 2 < 1 := hv
    nlinarith
  refine ⟨⟨?_, fun _ _ => Set.mem_univ _⟩, ?_, ?_⟩
  · apply ContDiff.contDiffOn
    fun_prop
  · have hG : Continuous (fun x : ℝ × ℝ => fun _ : Fin n => 2 * x.1 / R - 1) := by fun_prop
    have hinv : Function.LeftInverse (fun x : ℝ × ℝ => fun _ : Fin n => 2 * x.1 / R - 1)
        (fun v : Fin n → ℝ => ((R / 2) * ∑ j, (v j + 1), (0 : ℝ))) := by
      intro v
      funext j
      have : n = 1 := by have := j.2; omega
      subst this
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp only [Fin.sum_univ_one]
      field_simp
      ring
    exact (Topology.IsEmbedding.of_leftInverse hinv hG hF).comp
      Topology.IsEmbedding.subtypeVal
  · intro x _ v₁ hv₁ v₂ hv₂ ⟨t₁, h₁⟩ ⟨t₂, h₂⟩
    have r1 := rot_sq x.1 x.2 t₁
    have r2 := rot_sq x.1 x.2 t₂
    have a1 : x.1 * cos t₁ - x.2 * sin t₁ = (R / 2) * ∑ j, (v₁ j + 1) := congrArg Prod.fst h₁
    have a2 : x.1 * sin t₁ + x.2 * cos t₁ = 0 := congrArg Prod.snd h₁
    have b1 : x.1 * cos t₂ - x.2 * sin t₂ = (R / 2) * ∑ j, (v₂ j + 1) := congrArg Prod.fst h₂
    have b2 : x.1 * sin t₂ + x.2 * cos t₂ = 0 := congrArg Prod.snd h₂
    rw [a1, a2] at r1
    rw [b1, b2] at r2
    have E : ((R / 2) * ∑ j, (v₁ j + 1)) ^ 2 = ((R / 2) * ∑ j, (v₂ j + 1)) ^ 2 := by
      nlinarith
    have p1 := hpos v₁ hv₁
    have p2 := hpos v₂ hv₂
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 E with h | h
    · exact Prod.ext h rfl
    · have : (R / 2) * ∑ j, (v₁ j + 1) = (R / 2) * ∑ j, (v₂ j + 1) := by linarith
      exact Prod.ext this rfl

lemma rot_cover (p : ℝ × ℝ) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p ∈ U ∧
      CoveredByRestrictedEmbeddings rotAct Set.univ U 1 := by
  set R := p.1 ^ 2 + p.2 ^ 2 + 1 with hRdef
  have hR : 0 < R := by positivity
  refine ⟨{x | x.1 ^ 2 + x.2 ^ 2 < R ^ 2}, isOpen_lt (by fun_prop) continuous_const, ?_,
    2, fun i => i.val, fun i v => ((R / 2) * ∑ j, (v j + 1), (0 : ℝ)),
    fun i => by show i.val ≤ 1; have := i.2; omega, fun i => rot_emb R hR i.val (by have := i.2; omega), ?_⟩
  · show p.1 ^ 2 + p.2 ^ 2 < R ^ 2
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  · rintro ⟨x1, x2⟩ ⟨hx, -⟩
    have hx' : x1 ^ 2 + x2 ^ 2 < R ^ 2 := hx
    set z : ℂ := ⟨x1, x2⟩
    have hz2 : ‖z‖ ^ 2 = x1 ^ 2 + x2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hzn := norm_nonneg z
    rcases eq_or_lt_of_le hzn with h0 | hpos
    · have h1 : x1 = 0 := by nlinarith
      have h2 : x2 = 0 := by nlinarith
      refine ⟨0, fun _ => 0, ?_, 0, ?_⟩
      · show ∑ i : Fin 0, (0 : ℝ) ^ 2 < 1
        simp
      · rw [rot_zero, h1, h2]
        simp
    · have hlt : ‖z‖ < R := by nlinarith
      refine ⟨1, fun _ => 2 * ‖z‖ / R - 1, ?_, Complex.arg z, ?_⟩
      · show ∑ i : Fin 1, (2 * ‖z‖ / R - 1) ^ 2 < 1
        simp only [Finset.univ_unique, Finset.sum_singleton]
        have h1 : 0 < 2 * ‖z‖ / R := by positivity
        have h2 : 2 * ‖z‖ / R < 2 := by rw [div_lt_iff₀ hR]; linarith
        nlinarith
      · have hc := Complex.norm_mul_cos_arg z
        have hs := Complex.norm_mul_sin_arg z
        have hval : (R / 2) * ∑ j : Fin 1, ((fun _ => 2 * ‖z‖ / R - 1) j + 1) = ‖z‖ := by
          simp only [Finset.univ_unique, Finset.sum_singleton]
          field_simp
          ring
        show rotAct (Complex.arg z)
          ((R / 2) * ∑ j : Fin 1, ((fun _ => 2 * ‖z‖ / R - 1) j + 1), (0 : ℝ)) = (x1, x2)
        rw [hval]
        simp only [rotAct, zero_mul, sub_zero, add_zero]
        rw [hc, hs]

end OMA.P_mo_444232

open OMA.P_mo_444232

theorem OMA.solution : type_of% @OMA.S_mo_444232.main := by
  refine ⟨⟨?_, kron_zero, kron_add, kron_torus⟩, ?_, part3, ?_, ⟨?_, rot_zero, rot_add, ?_⟩⟩
  · simp only [kroneckerAct]
    fun_prop
  · intro p hp
    obtain ⟨U, hU, hpU, hc⟩ := torus_cover p
    refine ⟨⟨U, hU, hpU, hc⟩, fun m' hm' U hU hpU => ?_⟩
    obtain rfl : m' = 0 := by omega
    exact torus_no0 p hp U hU hpU
  · intro p hp m ⟨⟨U, hU, hpU, hcov⟩, _⟩
    obtain ⟨N, dims, fs, hd, hf, hc⟩ := hcov
    have h0 : ∀ i, dims i = 0 := by
      intro i
      by_contra hne
      have h1 : 1 ≤ dims i := by omega
      have hcont : ContinuousOn (fs i) (OpenDisk (dims i)) := (hf i).1.1.continuousOn
      have hinj : Set.InjOn (fs i) (OpenDisk (dims i)) := by
        intro v₁ hv₁ v₂ hv₂ heq
        have := (hf i).2.1.injective (a₁ := ⟨v₁, hv₁⟩) (a₂ := ⟨v₂, hv₂⟩) heq
        exact congrArg Subtype.val this
      obtain ⟨v₁, hv₁, v₂, hv₂, hne', hor⟩ :=
        part3 (dims i) h1 (fs i) hcont (hf i).1.2 hinj
      exact hne' ((hf i).2.2 (fs i v₁) ((hf i).1.2 v₁ hv₁) v₁ hv₁ v₂ hv₂
        ⟨0, kron_zero _⟩ hor)
    exact torus_no0 p hp U hU hpU ⟨N, dims, fs, fun i => (h0 i).le, fun i => (hf i).1, hc⟩
  · simp only [rotAct]
    fun_prop
  · intro p
    obtain ⟨U, hU, hpU, hc⟩ := rot_cover p
    refine ⟨⟨⟨U, hU, hpU, restr_to_smooth _ _ _ _ hc⟩, fun m' hm' U hU hpU => ?_⟩,
      ⟨⟨U, hU, hpU, hc⟩, fun m' hm' U hU hpU hc' => ?_⟩⟩
    · obtain rfl : m' = 0 := by omega
      exact rot_no0 p U hU hpU
    · obtain rfl : m' = 0 := by omega
      exact rot_no0 p U hU hpU (restr_to_smooth _ _ _ _ hc')
