import OMAStatements.S_mo_163495
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open OMA.S_mo_163495
open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_163495.main := by
  intro n a u c d ha hua hu hc hu0 hu1 htest hd
  let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  let D₀ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)
  have memD (x) : x ∈ D ↔ ‖x‖ ≤ 1 := by simp [D, Metric.mem_closedBall, dist_zero_right]
  have memD₀ (x) : x ∈ D₀ ↔ ‖x‖ ≤ 1 / 2 := by
    simp [D₀, Metric.mem_closedBall, dist_zero_right]
  have zeroD : (0 : EuclideanSpace ℝ (Fin n)) ∈ D := (memD _).2 (by simp)
  have zeroD₀ : (0 : EuclideanSpace ℝ (Fin n)) ∈ D₀ := (memD₀ _).2 (by simp)
  have hDset : D = {x | ‖x‖ ≤ 1} := Set.ext memD
  have huD : ContinuousOn u D := hDset ▸ hu
  have hcD : ContinuousOn c D := hDset ▸ hc
  have hsub : D₀ ⊆ D := fun x hx => (memD x).2 (by linarith [(memD₀ x).1 hx])
  obtain ⟨p, hp, hpmax⟩ := (isCompact_closedBall _ _ : IsCompact D).exists_isMaxOn
    ⟨0, zeroD⟩ hcD.abs
  obtain ⟨q, hq, hqmin⟩ := (isCompact_closedBall _ _ : IsCompact D₀).exists_isMinOn
    ⟨0, zeroD₀⟩ (huD.mono hsub)
  let M := |c p|
  let K : ℝ := 2 * n + M + 1
  have hM : 0 ≤ M := abs_nonneg _
  have hK : 1 ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hK0 : 0 < K := by linarith
  have hq0 : 0 < u q := hu1 q (by linarith [(memD₀ q).1 hq])
  let k := u q / Real.exp K
  have hk : 0 < k := div_pos hq0 (Real.exp_pos _)
  have hkq : k * Real.exp K = u q := div_mul_cancel₀ _ (Real.exp_ne_zero _)
  let E (s : ℝ) := Real.exp (K * (1 - s))
  let B (s : ℝ) := k * (E s - 1)
  have hB : Continuous B := by dsimp [B, E]; fun_prop
  have hB1 : B 1 = 0 := by simp [B, E]
  have hinner (x) (hx : x ∈ D₀) : B (‖x‖^2) ≤ u x := by
    have he : E (‖x‖^2) ≤ Real.exp K := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hK0.le (sq_nonneg ‖x‖)]
    have h := mul_le_mul_of_nonneg_left he hk.le
    rw [hkq] at h
    have hm : u q ≤ u x := hqmin hx
    dsimp [B]
    linarith
  have hcompare (y) (hy : ‖y‖ ≤ 1) : B (‖y‖^2) ≤ u y := by
    by_contra! hybad
    let w (x : EuclideanSpace ℝ (Fin n)) := u x - B (‖x‖^2)
    have hw : ContinuousOn w D :=
      huD.sub (hB.comp (continuous_norm.pow 2)).continuousOn
    obtain ⟨x, hx, hxmin⟩ := (isCompact_closedBall _ _ : IsCompact D).exists_isMinOn
      ⟨0, zeroD⟩ hw
    have hxy : w x ≤ w y := hxmin ((memD y).2 hy)
    have hneg : w x < 0 := by dsimp [w] at hxy ⊢; linarith
    have hx1 : ‖x‖ < 1 := by
      refine lt_of_le_of_ne ((memD x).1 hx) ?_
      intro he
      have hn := hu0 x ((memD x).1 hx)
      simpa [w, he, hB1, not_lt.mpr hn] using hneg
    have hx₀ : 1 / 2 < ‖x‖ := by
      by_contra! he
      have h := hinner x ((memD₀ x).2 he)
      dsimp [w] at hneg
      linarith
    let f (s : ℝ) := B s + w x
    let g (s : ℝ) := k * (-K * E s)
    let h (s : ℝ) := k * (K^2 * E s)
    have hD (s : ℝ) : HasDerivAt E (-K * E s) s := by
      have hlin : HasDerivAt (fun t : ℝ => K * (1 - t)) (-K) s := by
        simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).const_mul K
      simpa [E, mul_comm] using hlin.exp
    have hf (s : ℝ) : HasDerivAt f (g s) s := by
      simpa only [f, B, g] using (((hD s).sub_const 1).const_mul k).add_const (w x)
    have hg (s : ℝ) : HasDerivAt g (h s) s := by
      have he : k * (-K * (-K * E s)) = k * (K^2 * E s) := by ring
      simpa only [g, h, he] using ((hD s).const_mul (-K)).const_mul k
    have hh : Continuous h := by dsimp [h, E]; fun_prop
    have hbelow (z) (hz : ‖z‖ ≤ 1) : f (‖z‖^2) ≤ u z := by
      have hm : w x ≤ w z := hxmin ((memD z).2 hz)
      dsimp [w] at hm
      dsimp [f, w]
      linarith
    have htouch : f (‖x‖^2) = u x := by dsimp [f, w]; ring
    have htestx := htest x hx1 f g h hf hg hh hbelow htouch
    have hcM : -c x ≤ M := (neg_le_abs _).trans (hpmax hx)
    have huM : u x ≤ k * E (‖x‖^2) := by
      dsimp [w, B] at hneg
      linarith
    have hbound := (mul_le_mul_of_nonneg_right hcM (hu0 x ((memD x).1 hx))).trans
      (mul_le_mul_of_nonneg_left huM hM)
    have hs : 1 ≤ 4 * ‖x‖^2 := by nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
    have hcoef : M < 4 * ‖x‖^2 * K^2 - 2 * (n : ℝ) * K := by
      have hsq := mul_le_mul_of_nonneg_right hs (sq_nonneg K)
      have hkm : 0 ≤ (K - 1) * M := mul_nonneg (by linarith) hM
      have hstep : M < K^2 - 2 * (n : ℝ) * K := by
        have he : K - 2 * (n : ℝ) = M + 1 := by dsimp [K]; ring
        calc
          M < K * (M + 1) := by nlinarith
          _ = K^2 - 2 * (n : ℝ) * K := by rw [← he]; ring
      nlinarith
    have hstrict := mul_lt_mul_of_pos_right hcoef (mul_pos hk (Real.exp_pos (K * (1 - ‖x‖^2))))
    change M * (k * E (‖x‖^2)) < _ at hstrict
    dsimp only [g, h] at htestx
    linarith
  have hlimit : k * K ≤ d := by
    apply ge_of_tendsto hd
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hs : ‖(1 - t) • a‖ = 1 - t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2]), ha, mul_one]
    have ht' : 0 < t := ht.1
    have ht'' : t < 1 := ht.2
    have hcomp := hcompare ((1 - t) • a) (by rw [hs]; linarith)
    rw [hs] at hcomp
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (K * (1 - (1 - t)^2))) hk.le
    have hpow : t ≤ 1 - (1 - t)^2 := by nlinarith [mul_nonneg ht'.le (sub_nonneg.mpr ht''.le)]
    have hprod := mul_le_mul_of_nonneg_left hpow (mul_nonneg hk.le hK0.le)
    rw [hua, sub_zero]
    apply (le_div_iff₀ ht').2
    dsimp [B, E] at hcomp
    linarith [show (k * K) * (1 - (1 - t)^2) =
      k * (K * (1 - (1 - t)^2)) by ring]
  exact (mul_pos hk hK0).trans_le hlimit
