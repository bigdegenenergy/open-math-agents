import OMAStatements.S_mo_480636

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_480636_R1

open S_mo_480636 Set Filter
open scoped Topology

/-- The classical, drift-free, source-free gap problem, with the derivative
inequalities in the inward direction. -/
def H1 : Prop :=
  ∀ (f g : ℝ → ℝ), ContDiff ℝ 2 f → ContDiff ℝ 2 g →
    (∃ C : ℝ, ∀ s ≥ 0, |f s| ≤ C ∧ |g s| ≤ C) →
    (∀ s > 0, 2 * f s ≤ deriv (deriv f) s) →
    (∀ s > 0, deriv (deriv g) s ≤ 2 * g s) →
    -1 ≤ deriv f 0 → deriv g 0 ≤ -1 → ∀ s ≥ 0, f s ≤ g s

/-- Difference lemma for two semicontinuous solutions: the source and the
constant boundary flux cancel, including at relaxed boundary contacts. -/
def H2 : Prop :=
  ∀ (b : HorizontalPoint → HorizontalPoint) (L : HorizontalPoint → ℝ)
    (u v : Point → ℝ),
    (∃ K, LipschitzWith K b) → (∃ K, LipschitzWith K L) →
    (∃ C : ℝ, ∀ z ∈ closedDomain, |u z| ≤ C ∧ |v z| ≤ C) →
    IsSubsolution b L u → IsSupersolution b L v →
    UpperSemicontinuousOn (fun z => u z - v z) closedDomain ∧
    ∀ z ∈ closedDomain, ∀ φ : Point → ℝ, ContDiffAt ℝ 2 φ z →
      IsLocalMaxOn (fun w => (u w - v w) - φ w) closedDomain z →
      if z 0 < z 2 then interiorResidual b 0 (u z - v z) φ z ≤ 0
      else min (interiorResidual b 0 (u z - v z) φ z)
        (-coordinateDerivative 2 φ z) ≤ 0

/-- Lyapunov estimate: the log radius in gap coordinates makes sublevels
compact, and the damped gap profile tilts the boundary derivative. The
estimate is for the differential part only, not the zeroth-order term. -/
def H3 : Prop :=
  ∀ (b : HorizontalPoint → HorizontalPoint) (q : ℝ → ℝ),
    (∃ K, LipschitzWith K b) → ContDiff ℝ 2 q →
    (∃ C : ℝ, ∀ s ≥ 0, 0 ≤ q s ∧ q s ≤ C ∧ |deriv q s| ≤ C ∧
      |deriv (deriv q) s| ≤ C) → deriv q 0 = -1 →
    ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t ≤ ε ∧
      let ψ : Point → ℝ := fun z => t *
        (Real.log (1 + (z 0)^2 + (z 1)^2 + (z 2 - z 0)^2) +
          q (z 2 - z 0) / (1 + (z 0)^2 + (z 1)^2))
      ContDiff ℝ 2 ψ ∧
      (∀ R : ℝ, IsCompact {z ∈ closedDomain | ψ z ≤ R}) ∧
      (∀ z ∈ closedDomain, -ε ≤ interiorResidual b 0 0 ψ z) ∧
      (∀ z : Point, z 0 = z 2 → coordinateDerivative 2 ψ z < 0)

theorem right_increase {f : ℝ → ℝ} {a : ℝ}
    (h : 0 < deriv f a) :
    ∀ᶠ x in 𝓝[Set.Ioi a] a, f a < f x := by
  have hd : deriv (fun x => f x - f a) a > 0 := by
    simpa [deriv_sub_const] using h
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos hd (sub_self (f a))
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx (hxa : a < x)
  have hp : 0 < SignType.sign (f x - f a) := by
    rw [hx, sign_pos (sub_pos.mpr hxa)]
    decide
  exact sub_pos.mp (sign_eq_one_iff.mp (SignType.pos_iff.mp hp))

private theorem second_nonpos {f : ℝ → ℝ} {a : ℝ}
    (hf : ContDiff ℝ 2 f) (hm : IsLocalMax f a) : deriv (deriv f) a ≤ 0 := by
  by_contra! hh
  have hmin : IsLocalMin f a := isLocalMin_of_deriv_deriv_pos hh
    (hm.hasDerivAt_eq_zero (hf.differentiable (by norm_num) a).hasDerivAt)
    hf.continuous.continuousAt
  have hc : f =ᶠ[𝓝 a] fun _ => f a := by
    filter_upwards [hm, hmin] with x hx hy using le_antisymm hx hy
  have he : deriv f =ᶠ[𝓝 a] deriv (fun _ => f a) := hc.deriv
  have he' := he.deriv.eq_of_nhds
  simp at he'
  linarith

theorem classical_gap : H1 := by
  intro f g hf hg hb hfi hgi hf0 hg0 s hs
  by_contra! hn
  obtain ⟨C, hC⟩ := hb
  let w : ℝ → ℝ := fun x => f x - g x
  let p : ℝ → ℝ := fun x => x^2 - x + 2
  have hw : ContDiff ℝ 2 w := hf.sub hg
  have hp : ContDiff ℝ 2 p := by dsimp [p]; fun_prop
  have wd : ∀ x, deriv w x = deriv f x - deriv g x := fun x =>
    ((hf.differentiable (by norm_num) x).hasDerivAt.sub
      (hg.differentiable (by norm_num) x).hasDerivAt).deriv
  have wd2 (x : ℝ) : deriv (deriv w) x = deriv (deriv f) x - deriv (deriv g) x := by
    rw [funext wd]
    exact ((hf.differentiable_deriv_two x).hasDerivAt.sub
      (hg.differentiable_deriv_two x).hasDerivAt).deriv
  have pd (x : ℝ) : deriv p x = 2 * x - 1 := by
    have h := (((hasDerivAt_id x).pow 2).sub (hasDerivAt_id x)).add_const 2
    convert h.deriv using 1 <;> simp [p, id] <;> ring
  have pd2 (x : ℝ) : deriv (deriv p) x = 2 := by
    rw [funext pd]
    simpa using (((hasDerivAt_id x).const_mul 2).sub_const 1).deriv
  let ε : ℝ := w s / (2 * p s)
  have ppos (x : ℝ) : 0 < p x := by dsimp [p]; nlinarith [sq_nonneg (x - 1 / 2)]
  have he : 0 < ε := div_pos (sub_pos.mpr hn) (mul_pos (by norm_num) (ppos s))
  let F : ℝ → ℝ := fun x => w x - ε * p x
  have hF : ContDiff ℝ 2 F := hw.sub (contDiff_const.mul hp)
  have hFs : 0 < F s := by
    dsimp [F, ε]
    have hs' : p s ≠ 0 := ne_of_gt (ppos s)
    field_simp
    nlinarith [show 0 < w s from sub_pos.mpr hn, ppos s]
  have Fd (x : ℝ) : deriv F x = deriv w x - ε * deriv p x :=
    ((hw.differentiable (by norm_num) x).hasDerivAt.sub
      ((hp.differentiable (by norm_num) x).hasDerivAt.const_mul ε)).deriv
  have Fd2 (x : ℝ) : deriv (deriv F) x = deriv (deriv w) x - ε * 2 := by
    rw [funext Fd, ← pd2 x]
    exact ((hw.differentiable_deriv_two x).hasDerivAt.sub
      ((hp.differentiable_deriv_two x).hasDerivAt.const_mul ε)).deriv
  obtain ⟨R, hR⟩ := exists_gt (max (max s 2) (2 * C / ε))
  have hsR : s < R := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have h2R : 2 < R := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hCR : 2 * C < R * ε := (div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_right _ _) hR)
  have htail (x : ℝ) (hx : R ≤ x) : F x < 0 := by
    obtain ⟨hfx, hgx⟩ := hC x (by linarith)
    have hwx : w x ≤ 2 * C := by
      dsimp [w]
      linarith [le_trans (le_abs_self (f x)) hfx, le_trans (neg_le_abs (g x)) hgx]
    have hpx : R ≤ p x := by
      have hxx : 0 ≤ x - 2 := by linarith
      have hx' : 0 ≤ x := by linarith
      dsimp [p]
      nlinarith [mul_nonneg hxx hx']
    dsimp [F]
    nlinarith [mul_le_mul_of_nonneg_left hpx he.le]
  obtain ⟨a, ha, hm⟩ := isCompact_Icc.exists_isMaxOn
    ⟨s, hs, hsR.le⟩ hF.continuous.continuousOn
  have hFa : 0 < F a := hFs.trans_le (hm (show s ∈ Icc 0 R from ⟨hs, hsR.le⟩))
  have hglob : IsMaxOn F (Ici 0) a := by
    intro x hx
    by_cases hxR : x ≤ R
    · exact hm (show x ∈ Icc 0 R from ⟨hx, hxR⟩)
    · exact ((htail x (le_of_not_ge hxR)).trans hFa).le
  have ha0 : 0 < a := by
    by_contra! h
    have haeq : a = 0 := le_antisymm h ha.1
    subst a
    have hFd : 0 < deriv F 0 := by
      rw [Fd, wd, pd]
      nlinarith
    have hinc := right_increase hFd
    have hex := (hinc.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    obtain ⟨x, hlt, hx⟩ := hex
    exact (not_lt_of_ge (hglob (show x ∈ Ici 0 from (show 0 < x from hx).le))) hlt
  have hml : IsLocalMax F a := hglob.localize.isLocalMax (Ici_mem_nhds ha0)
  have hneg := second_nonpos hF hml
  rw [Fd2, wd2] at hneg
  have hpa : 1 < p a := by dsimp [p]; nlinarith [sq_nonneg (a - 1 / 2)]
  have hwa : ε * p a < w a := sub_pos.mp hFa
  have hmul : ε < ε * p a := by nlinarith [mul_pos he (sub_pos.mpr hpa)]
  have hi := hfi a ha0
  have hj := hgi a ha0
  dsimp [w] at hwa
  linarith

private theorem gap_profile (h : H1) :
    ∃ q : ℝ → ℝ, ContDiff ℝ 2 q ∧
      (∃ C : ℝ, ∀ s ≥ 0, 0 ≤ q s ∧ q s ≤ C ∧ |deriv q s| ≤ C ∧
        |deriv (deriv q) s| ≤ C) ∧ deriv q 0 = -1 := by
  let q : ℝ → ℝ := fun s => Real.exp (-s)
  have hq : ContDiff ℝ 2 q := by dsimp [q]; fun_prop
  have hd (s : ℝ) : deriv q s = -q s := by
    simpa [q] using ((hasDerivAt_id s).neg.exp).deriv
  have hdd (s : ℝ) : deriv (deriv q) s = q s := by
    rw [funext hd, deriv.fun_neg, hd, neg_neg]
  have h0 : deriv q 0 = -1 := by simp [hd, q]
  have hle (s : ℝ) (hs : 0 ≤ s) : q s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have hn (s : ℝ) : 0 ≤ q s := (Real.exp_pos _).le
  have hpos : ∀ s ≥ 0, 0 ≤ q s := by
    have hh := h (fun _ => 0) q contDiff_const hq
      ⟨1, fun s hs => ⟨by norm_num, by simpa only [abs_of_nonneg (hn s)] using hle s hs⟩⟩
      (by simp) (by intro s hs; rw [hdd]; linarith [hn s])
      (by simp) h0.le
    exact hh
  refine ⟨q, hq, ⟨1, ?_⟩, h0⟩
  intro s hs
  simpa [hd, hdd, abs_of_nonneg (hpos s hs)] using
    (show 0 ≤ q s ∧ q s ≤ 1 ∧ q s ≤ 1 ∧ q s ≤ 1 from
      ⟨hpos s hs, hle s hs, hle s hs, hle s hs⟩)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_480636.main := by
  intro h1 h2 h3 b L u v hb hL hbd hu hv z hz
  by_contra! hrev
  obtain ⟨husc, htest⟩ := h2 b L u v hb hL hbd hu hv
  obtain ⟨q, hq, hqb, hq0⟩ := gap_profile h1
  let P : Point → ℝ := fun w =>
    Real.log (1 + (w 0)^2 + (w 1)^2 + (w 2 - w 0)^2) +
      q (w 2 - w 0) / (1 + (w 0)^2 + (w 1)^2)
  let d : ℝ := u z - v z
  have hd : 0 < d := sub_pos.mpr hrev
  let ε : ℝ := d / (2 * (|P z| + 1))
  have he : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨t, ht, hte, hψ, hcompact, hdiff, hflux⟩ := h3 b q hb hq hqb hq0 ε he
  let ψ : Point → ℝ := fun w => t * P w
  change ContDiff ℝ 2 ψ at hψ
  change ∀ R : ℝ, IsCompact {w ∈ closedDomain | ψ w ≤ R} at hcompact
  change ∀ w ∈ closedDomain, -ε ≤ interiorResidual b 0 0 ψ w at hdiff
  change ∀ w : Point, w 0 = w 2 → coordinateDerivative 2 ψ w < 0 at hflux
  have hsmall : ε + ψ z < d := by
    have hmul : t * P z ≤ ε * |P z| :=
      (mul_le_mul_of_nonneg_left (le_abs_self (P z)) ht.le).trans
        (mul_le_mul_of_nonneg_right hte (abs_nonneg (P z)))
    have heq : ε * (2 * (|P z| + 1)) = d := div_mul_cancel₀ _ (by positivity)
    change ε + t * P z < d
    nlinarith
  obtain ⟨C, hC⟩ := hbd
  let S : Set Point := {w ∈ closedDomain | ψ w ≤ max (2 * C) (ψ z)}
  let W : Point → ℝ := fun w => (u w - v w) - ψ w
  have hneg : Continuous (fun w => -ψ w) := hψ.continuous.neg
  have hW : UpperSemicontinuousOn W closedDomain :=
    husc.add (hneg.continuousOn.upperSemicontinuousOn)
  have hzS : z ∈ S := ⟨hz, le_max_right _ _⟩
  have hSD : S ⊆ closedDomain := fun _ hw => hw.1
  obtain ⟨a, ha, ham⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨z, hzS⟩
    (hcompact _) (hW.mono hSD)
  have haD := hSD ha
  have hapos : ε < W a := by
    have hle := ham hzS
    change d - ψ z ≤ W a at hle
    linarith
  have hmax : IsMaxOn W closedDomain a := by
    intro w hw
    by_cases hwS : w ∈ S
    · exact ham hwS
    · obtain ⟨huC, hvC⟩ := hC w hw
      have hlt : 2 * C < ψ w := by
        apply lt_of_le_of_lt (le_max_left _ _)
        exact lt_of_not_ge (fun he => hwS ⟨hw, he⟩)
      change (u w - v w) - ψ w ≤ W a
      linarith [le_trans (le_abs_self (u w)) huC, le_trans (neg_le_abs (v w)) hvC]
  have hsub := htest a haD ψ hψ.contDiffAt hmax.localize
  have hF : 0 < interiorResidual b 0 (u a - v a) ψ a := by
    have hlin : interiorResidual b 0 (u a - v a) ψ a =
        W a + ψ a + interiorResidual b 0 0 ψ a := by
      unfold interiorResidual W
      ring
    have hψnonneg : 0 ≤ ψ a := by
      have hs : 0 ≤ a 2 - a 0 := sub_nonneg.mpr haD
      obtain ⟨B, hB⟩ := hqb
      have hlog : 0 ≤ Real.log (1 + (a 0)^2 + (a 1)^2 + (a 2 - a 0)^2) :=
        Real.log_nonneg (by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2 - a 0)])
      exact mul_nonneg ht.le (add_nonneg hlog (div_nonneg (hB _ hs).1 (by positivity)))
    linarith [hdiff a haD]
  split at hsub
  · exact (not_le_of_gt hF) hsub
  · rename_i hnot
    have heq : a 0 = a 2 := le_antisymm haD (le_of_not_gt hnot)
    have hB : 0 < -coordinateDerivative 2 ψ a := neg_pos.mpr (hflux a heq)
    exact (not_le_of_gt (lt_min hF hB)) hsub

end OMA.R_mo_480636_R1
