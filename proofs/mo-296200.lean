import OMAStatements.S_mo_296200
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Convex.Deriv

open Real Set OMA.S_mo_296200

namespace OMA.P_mo_296200

noncomputable def cut (g : ℝ → ℝ) (x : ℝ) : ℝ := if 0 < x then g x else 0

lemma cut_deriv {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (h0 : g 0 = 0) (h0' : g' 0 = 0) (x : ℝ) :
    HasDerivAt (cut g) (cut g' x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [cut, if_neg hx.not_gt]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact if_neg (not_lt.mpr (mem_Iio.mp hy).le)
  · have hl : HasDerivWithinAt (cut g) 0 (Iic 0) 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr_of_mem
        (fun y hy => if_neg (not_lt.mpr hy)) self_mem_Iic
    have hr : HasDerivWithinAt (cut g) 0 (Ici 0) 0 := by
      refine ((hg 0).congr_deriv h0').hasDerivWithinAt.congr_of_mem ?_ self_mem_Ici
      intro y hy
      rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | h
      · simp [cut, h0]
      · simp [cut, h]
    simpa [Iic_union_Ici, hasDerivWithinAt_univ, cut] using hl.union hr
  · rw [cut, if_pos hx]
    refine (hg x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact if_pos (mem_Ioi.mp hy)

noncomputable def H := cut (fun x => sinh x - x)
noncomputable def J := cut (fun x => cosh x - 1)
noncomputable def K := cut sinh

lemma hH (x : ℝ) : HasDerivAt H (J x) x :=
  cut_deriv (fun y => (hasDerivAt_sinh y).sub (hasDerivAt_id y)) (by simp) (by simp) x

lemma hJ (x : ℝ) : HasDerivAt J (K x) x :=
  cut_deriv (fun y => (hasDerivAt_cosh y).sub_const 1) (by simp) (by simp) x

lemma hK : Continuous K := by
  have heq : K = fun x => sinh (max x 0) := by
    funext x
    by_cases hx : 0 < x
    · simp [K, cut, hx, max_eq_left hx.le]
    · simp [K, cut, hx, max_eq_right (le_of_not_gt hx)]
  rw [heq]
  exact continuous_sinh.comp (continuous_id.max continuous_const)

lemma Kh (x : ℝ) : K x - H x = max x 0 := by
  by_cases hx : 0 < x
  · simp [K, H, cut, hx, max_eq_left hx.le]
  · simp [K, H, cut, hx, max_eq_right (le_of_not_gt hx)]

lemma Hconvex : ConvexOn ℝ univ H := by
  refine convexOn_of_deriv2_nonneg' convex_univ
    (fun x _ => (hH x).differentiableAt.differentiableWithinAt) ?_ ?_
  · rw [deriv_eq hH]
    exact fun x _ => (hJ x).differentiableAt.differentiableWithinAt
  · intro x _
    change 0 ≤ deriv (deriv H) x
    rw [deriv_eq hH, (hJ x).deriv]
    by_cases hx : 0 < x
    · simpa [K, cut, hx] using sinh_nonneg_iff.mpr hx.le
    · simp [K, cut, hx]

def diff (g : ℝ → ℝ) (b x : ℝ) := g x - 2 * g (x - b) + g (x - 2 * b)

lemma diff_deriv {g g' : ℝ → ℝ} (h : ∀ x, HasDerivAt g (g' x) x) (b x : ℝ) :
    HasDerivAt (diff g b) (diff g' b x) x := by
  have hs (t : ℝ) : HasDerivAt (fun y => g (y - t)) (g' (x - t)) x := by
    have ht : HasDerivAt (fun y : ℝ => y - t) 1 x := (hasDerivAt_id x).sub_const t
    exact ((h (x - t)).comp x ht).congr_deriv (mul_one _)
  exact ((h x).sub ((hs b).const_mul 2)).add (hs (2 * b))

lemma H_eq {x : ℝ} (hx : 0 ≤ x) : H x = sinh x - x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [H, cut]
  · simp [H, cut, hx]

lemma shift (a e : ℝ) (ha : 1 < a) (he : 0 < e) :
    ∃ (c : ℝ) (f f' f'' : ℝ → ℝ), 0 < c ∧ c < e ∧
      (∀ r, HasDerivAt f (f' r) r) ∧ (∀ r, HasDerivAt f' (f'' r) r) ∧
      Continuous f'' ∧ f 0 = 0 ∧ f' 0 = 1 ∧
      (∀ r, e ≤ r → f r = a * sinh (r - c)) ∧
      (∀ r, 0 < r → 0 < f r ∧ -f'' r / f r ≤ -1) := by
  let b := e / 2
  have hb : 0 < b := by dsimp [b]; linarith
  have hbe : 2 * b = e := by dsimp [b]; ring
  have ha0 : 0 < a := by linarith
  let d := arsinh (sinh b / a)
  have hs : a * sinh d = sinh b := by
    rw [show sinh d = sinh b / a by exact sinh_arsinh _, mul_comm a, div_mul_cancel₀ _ ha0.ne']
  have hd : 0 < d := arsinh_pos_iff.mpr (div_pos (sinh_pos_iff.mpr hb) ha0)
  have hdb : d < b := sinh_lt_sinh.mp (by
    change sinh d < sinh b
    rw [show sinh d = sinh b / a by exact sinh_arsinh _, div_lt_iff₀ ha0]
    nlinarith [mul_pos (sub_pos.mpr ha) (sinh_pos_iff.mpr hb)])
  let m := a * cosh d - cosh b
  have hm : 0 < m := by
    have hs' : (a * cosh d)^2 - (sinh b)^2 = a^2 := by
      rw [← hs]
      linear_combination a^2 * cosh_sq_sub_sinh_sq d
    have hm' := (sq_lt_sq₀ (cosh_pos b).le (mul_pos ha0 (cosh_pos d)).le).mp
      (show cosh b ^ 2 < (a * cosh d)^2 by
        nlinarith [cosh_sq_sub_sinh_sq b, mul_pos (sub_pos.mpr ha) (show 0 < a + 1 by linarith)])
    exact sub_pos.mpr hm'
  let q := 2 * (cosh b - 1)
  have hq : 0 < q := mul_pos (by norm_num) (sub_pos.mpr (one_lt_cosh.mpr hb.ne'))
  let k := m / q
  have hk : 0 < k := div_pos hm hq
  have hkq : k * q = m := div_mul_cancel₀ _ hq.ne'
  let f r := sinh r + k * diff H b r
  let f' r := cosh r + k * diff J b r
  let f'' r := sinh r + k * diff K b r
  refine ⟨b - d, f, f', f'', by linarith, by linarith,
    fun r => (hasDerivAt_sinh r).add ((diff_deriv hH b r).const_mul k),
    fun r => (hasDerivAt_cosh r).add ((diff_deriv hJ b r).const_mul k),
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold f'' diff
    exact continuous_sinh.add (continuous_const.mul
      ((hK.sub (continuous_const.mul (hK.comp (continuous_id.sub continuous_const)))).add
        (hK.comp (continuous_id.sub continuous_const))))
  · simp [f, diff, H, cut, hb.not_gt, show ¬ 2 * b < 0 by linarith]
  · simp [f', diff, J, cut, hb.not_gt, show ¬ 2 * b < 0 by linarith]
  · intro r hr
    have hr' : 2 * b ≤ r := hbe ▸ hr
    have hg : diff H b r = q * sinh (r - b) := by
      unfold diff q
      rw [H_eq (show 0 ≤ r by linarith), H_eq (show 0 ≤ r - b by linarith),
        H_eq (show 0 ≤ r - 2 * b by linarith)]
      have hp : sinh r = sinh ((r - b) + b) := congrArg sinh (by ring)
      have hn : sinh (r - 2 * b) = sinh ((r - b) - b) := congrArg sinh (by ring)
      rw [hp, hn, sinh_add (x := r - b) (y := b), sinh_sub (x := r - b) (y := b)]
      ring
    simp only [f, hg, ← mul_assoc, hkq]
    have hr₁ : r = (r - b) + b := by ring
    have hr₂ : r - (b - d) = (r - b) + d := by ring
    conv_lhs => lhs; rw [hr₁, sinh_add]
    rw [hr₂, sinh_add]
    unfold m
    linear_combination cosh (r - b) * (-hs)
  · intro r hr
    have hg : 0 ≤ diff H b r := by
      have hc := Hconvex.2 (mem_univ r) (mem_univ (r - 2 * b))
        (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)
      simp only [smul_eq_mul] at hc
      rw [show 1 / 2 * r + 1 / 2 * (r - 2 * b) = r - b by ring] at hc
      unfold diff
      linarith
    have hp : 0 < f r := add_pos_of_pos_of_nonneg (sinh_pos_iff.mpr hr) (mul_nonneg hk.le hg)
    refine ⟨hp, (div_le_iff₀ hp).mpr ?_⟩
    have hdiff : 0 ≤ diff K b r - diff H b r := by
      unfold diff
      have heq : K r - 2 * K (r - b) + K (r - 2 * b) -
          (H r - 2 * H (r - b) + H (r - 2 * b)) =
          (K r - H r) - 2 * (K (r - b) - H (r - b)) + (K (r - 2 * b) - H (r - 2 * b)) := by ring
      rw [heq, Kh, Kh, Kh, max_eq_left hr.le]
      rcases le_total (r - b) 0 with ht | ht
      · rw [max_eq_right ht]; linarith [le_max_right (r - 2 * b) 0]
      · rw [max_eq_left ht]; linarith [le_max_left (r - 2 * b) 0]
    dsimp [f, f'']
    nlinarith [mul_nonneg hk.le hdiff]

lemma noShift (a e : ℝ) (ha : 1 < a) (he : 0 < e)
    (f f' f'' : ℝ → ℝ) (hf : ∀ r, HasDerivAt f (f' r) r)
    (hf' : ∀ r, HasDerivAt f' (f'' r) r)
    (h0 : f 0 = 0) (h0' : f' 0 = 1) (heq : ∀ r, e ≤ r → f r = a * sinh r)
    (hge : ∀ r ∈ Ioo 0 e, f r ≤ f'' r) : False := by
  have he' : f' e = a * cosh e := by
    have h := ((hasDerivAt_sinh e).const_mul a).hasDerivWithinAt.congr_of_mem
      (s := Ici e) heq self_mem_Ici
    exact ((hf e).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici e)).symm.trans
      (h.derivWithin (uniqueDiffWithinAt_Ici e))
  let W r := f' r * sinh r - f r * cosh r
  have hW (r : ℝ) : HasDerivAt W ((f'' r - f r) * sinh r) r := by
    exact (((hf' r).mul (hasDerivAt_sinh r)).sub ((hf r).mul (hasDerivAt_cosh r))).congr_deriv (by ring)
  have hW0 : W 0 = 0 := by simp [W, h0]
  have hWe : W e = 0 := by simp only [W, he', heq e le_rfl]; ring
  have hmono : MonotoneOn W (Icc 0 e) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (fun r _ => (hW r).continuousAt.continuousWithinAt)
      (fun r _ => (hW r).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    rw [interior_Icc] at hr
    exact (hW r).deriv.symm ▸ mul_nonneg (sub_nonneg.mpr (hge r hr)) (sinh_nonneg_iff.mpr hr.1.le)
  have hzero (r : ℝ) (hr : r ∈ Icc 0 e) : W r = 0 := by
    have hl := hmono (left_mem_Icc.mpr he.le) hr hr.1
    have hu := hmono hr (right_mem_Icc.mpr he.le) hr.2
    linarith
  have hODE (r : ℝ) (hr : r ∈ Ioo 0 e) : f'' r = f r := by
    have hd : HasDerivAt W 0 r := (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with y hy
      exact hzero y ⟨(mem_Ioo.mp hy).1.le, (mem_Ioo.mp hy).2.le⟩)
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((hW r).unique hd)).resolve_right (sinh_pos_iff.mpr hr.1).ne')
  let V r := f' r * cosh r - f r * sinh r
  have hV (r : ℝ) : HasDerivAt V ((f'' r - f r) * cosh r) r := by
    exact (((hf' r).mul (hasDerivAt_cosh r)).sub ((hf r).mul (hasDerivAt_sinh r))).congr_deriv (by ring)
  obtain ⟨r, hr, hm⟩ := exists_hasDerivAt_eq_slope V (fun r => (f'' r - f r) * cosh r)
    he (fun x _ => (hV x).continuousAt.continuousWithinAt) (fun x _ => hV x)
  rw [hODE r hr, sub_self, zero_mul, sub_zero, eq_comm, div_eq_zero_iff] at hm
  have hVe : V e = V 0 := sub_eq_zero.mp (hm.resolve_right he.ne')
  have hV0 : V 0 = 1 := by simp [V, h0']
  have hVa : V e = a := by
    simp only [V, he', heq e le_rfl]
    linear_combination a * cosh_sq_sub_sinh_sq e
  linarith

end OMA.P_mo_296200

open OMA.P_mo_296200

theorem OMA.solution : type_of% @OMA.S_mo_296200.main := by
  exact ⟨fun a e ha he _ => shift a e ha he, noShift⟩
