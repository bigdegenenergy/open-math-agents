import OMAStatements.S_mo_380895
import Mathlib.Tactic

open OMA.S_mo_380895

namespace OMA.P_mo_380895

lemma inverse_step {D : Type*} [DivisionRing D] (a b q : D)
    (hc : b * a = a * b) (hq : Commute q (1 - a * b))
    (hd : 1 - b * q ≠ 0) (hk : 1 - a * b ≠ 0) :
    let w := (q - a) * (1 - b * q)⁻¹
    (w + a) * (1 + b * w)⁻¹ = q := by
  let d := 1 - b * q
  let w := (q - a) * d⁻¹
  change (w + a) * (1 + b * w)⁻¹ = q
  have hw : w * d = q - a := inv_mul_cancel_right₀ hd _
  have h₁ : (1 + b * w) * d = 1 - a * b := by
    rw [add_mul, one_mul, mul_assoc, hw, ← hc]
    dsimp [d]
    noncomm_ring
  have h₂ : (w + a) * d = q * (1 - a * b) := by
    rw [add_mul, hw, hq.eq]
    dsimp [d]
    noncomm_ring
  have hne : 1 + b * w ≠ 0 := by
    intro h
    rw [h, zero_mul] at h₁
    exact hk h₁.symm
  apply mul_right_cancel₀ hne
  rw [inv_mul_cancel_right₀ hne]
  apply mul_right_cancel₀ hd
  rwa [mul_assoc, h₁]

lemma product_lt (x y : ℝ) (hx : x < 1) (hy : y ≤ 1) (hx₀ : 0 ≤ x) :
    x * y < 1 := (mul_le_of_le_one_right hx₀ hy).trans_lt hx

lemma complex_step (a z : ℂ) (ha : Complex.normSq a < 1) (hz : Complex.normSq z ≤ 1) :
    1 - star a * z ≠ 0 ∧
    1 - Complex.normSq (complexMobius a z) =
      (1 - Complex.normSq a) * (1 - Complex.normSq z) / Complex.normSq (1 - star a * z) ∧
    complexMobius (-a) (complexMobius a z) = z := by
  have hd : 1 - star a * z ≠ 0 := by
    intro h
    have h' := congrArg Complex.normSq (sub_eq_zero.mp h)
    rw [Complex.normSq_one, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj] at h'
    exact (product_lt _ _ ha hz (Complex.normSq_nonneg a)).ne h'.symm
  refine ⟨hd, ?_, ?_⟩
  · rw [complexMobius, Complex.normSq_div]
    have hn : Complex.normSq (1 - star a * z) ≠ 0 := Complex.normSq_eq_zero.not.mpr hd
    apply mul_right_cancel₀ hn
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hn, div_mul_cancel₀ _ hn]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.one_im]
    ring
  · have hk : 1 - a * star a ≠ 0 := by
      rw [Complex.star_def, Complex.mul_conj]
      exact sub_ne_zero.mpr (by exact_mod_cast ha.ne.symm)
    simpa [complexMobius, div_eq_mul_inv, sub_neg_eq_add, star_neg, neg_mul, sub_neg_eq_add]
      using inverse_step a (star a) z (mul_comm _ _) (mul_comm _ _) hd hk

lemma szego_step (a x y : ℂ) :
    Complex.normSq (x - star a * y) - Complex.normSq (y - a * x) =
      (1 - Complex.normSq a) * (Complex.normSq x - Complex.normSq y) := by
  simp only [Complex.normSq_apply, Complex.star_def, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

open Quaternion

lemma quat_step (a q : Quaternion ℝ) (ha : a ∈ quatBall4) (hq : normSq q ≤ 1) :
    1 - star a * q ≠ 0 ∧
    1 - normSq (quatMobius a q) = (1 - normSq a) * (1 - normSq q) / normSq (1 - star a * q) ∧
    quatMobius (-a) (quatMobius a q) = q := by
  have hd : 1 - star a * q ≠ 0 := by
    intro h
    have h' := congrArg normSq (sub_eq_zero.mp h)
    rw [map_one, map_mul, normSq_star] at h'
    exact (product_lt _ _ ha hq normSq_nonneg).ne h'.symm
  refine ⟨hd, ?_, ?_⟩
  · rw [quatMobius, map_mul, normSq_inv, ← div_eq_mul_inv]
    field_simp [normSq_ne_zero.mpr hd]
    simp only [normSq_def', re_sub, imI_sub, imJ_sub, imK_sub, re_mul, imI_mul, imJ_mul,
      imK_mul, re_star, imI_star, imJ_star, imK_star, re_one, imI_one, imJ_one, imK_one]
    ring
  · have hk : 1 - a * star a ≠ 0 := by
      rw [self_mul_star, ← coe_one, sub_ne_zero, ne_eq, coe_inj]
      exact (show normSq a < 1 from ha).ne.symm
    have hc : Commute q (1 - a * star a) := by
      rw [self_mul_star, ← coe_one, ← coe_sub]
      change Commute q (algebraMap ℝ (Quaternion ℝ) (1 - normSq a))
      exact (Algebra.commutes (1 - normSq a) q).symm
    have hs : star (-a) = -star a := star_neg a
    have hm := neg_mul (star a) ((q - a) * (1 - star a * q)⁻¹)
    have hn (x t : Quaternion ℝ) : x - -t = x + t := sub_neg_eq_add x t
    simpa only [quatMobius, hs, hm, hn] using
      inverse_step a (star a) q (by rw [star_mul_self, self_mul_star]) hc hd hk

lemma quat_ball (a q : Quaternion ℝ) (ha : a ∈ quatBall4) :
    (q ∈ quatBall4 → quatMobius a q ∈ quatBall4) ∧
    (q ∈ quatSphere3 → quatMobius a q ∈ quatSphere3) := by
  change normSq a < 1 at ha
  constructor
  · intro (hq : normSq q < 1)
    obtain ⟨hd, he, _⟩ := quat_step a q ha hq.le
    have hp := div_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hq))
      (lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.mpr hd).symm)
    exact sub_pos.mp (he ▸ hp)
  · intro (hq : normSq q = 1)
    have he := (quat_step a q ha hq.le).2.1
    rw [hq, sub_self, mul_zero, zero_div] at he
    exact (sub_eq_zero.mp he).symm

lemma plane (a q : Quaternion ℝ) (ha : a.imK = 0) (hq : q.imK = 0) :
    (quatMobius a q).imK = 0 := by
  simp [quatMobius, Quaternion.inv_def, Algebra.mul_smul_comm, imK_mul, imI_mul,
    imJ_mul, re_mul, ha, hq, imI_one, imJ_one, imK_one, re_one, star_sub, star_mul]
  ring

noncomputable def pairProb {S : Set (Quaternion ℝ)} (u : Quaternion ℝ) (hu : u ∈ S) (hv : -u ∈ S) :
    DiscreteProbOn S :=
  ⟨2, fun k => if k = 0 then u else -u, fun _ => 1 / 2,
    by intro k; split <;> assumption, by intro k; norm_num, by norm_num [Fin.sum_univ_two]⟩

lemma expect_pair {A : Type*} [AddCommMonoid A] [Module ℝ A] {S : Set (Quaternion ℝ)}
    (u : Quaternion ℝ) (hu : u ∈ S) (hv : -u ∈ S) (f : Quaternion ℝ → A) :
    expect (pairProb u hu hv) f = (1 / 2 : ℝ) • f u + (1 / 2 : ℝ) • f (-u) := by
  change (∑ k : Fin 2, (1 / 2 : ℝ) • f (if k = 0 then u else -u)) = _
  simp [Fin.sum_univ_two]

lemma moments (u v : Quaternion ℝ) (hu : u ^ 2 = -1) (hv : v ^ 2 = -1) (n : ℕ) :
    (1 / 2 : ℝ) • u ^ n + (1 / 2 : ℝ) • (-u) ^ n =
      (1 / 2 : ℝ) • v ^ n + (1 / 2 : ℝ) • (-v) ^ n := by
  have eu : (-u)^2 = -1 := by rw [pow_two, neg_mul_neg u u, ← pow_two, hu]
  have ev : (-v)^2 = -1 := by rw [pow_two, neg_mul_neg v v, ← pow_two, hv]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp only [← two_mul, pow_mul, hu, hv, eu, ev]
  · simp only [← two_mul, pow_succ, pow_mul, hu, hv, eu, ev]
    have cancel (x : Quaternion ℝ) :
        (1 / 2 : ℝ) • ((-1)^k * x) + (1 / 2 : ℝ) • ((-1)^k * -x) = 0 := by
      rw [mul_neg ((-1 : Quaternion ℝ)^k) x, smul_neg (1 / 2 : ℝ) (((-1 : Quaternion ℝ)^k) * x)]
      exact add_neg_cancel _
    rw [cancel u, cancel v]

def qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
def qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩

lemma qi_norm : normSq qi = 1 := (normSq_def' qi).trans (by norm_num [qi])
lemma qj_norm : normSq qj = 1 := (normSq_def' qj).trans (by norm_num [qj])

lemma measures {S : Set (Quaternion ℝ)}
    (hi : qi ∈ S) (hi' : -qi ∈ S)
    (hj : qj ∈ S) (hj' : -qj ∈ S) :
    ∃ μ ν : DiscreteProbOn S, (∀ n : ℕ, expect μ (· ^ n) = expect ν (· ^ n)) ∧
      (∀ n : ℕ, expect μ (fun q => (star q) ^ n) = expect ν (fun q => (star q) ^ n)) ∧
      expect μ (·.imI ^ 2) ≠ expect ν (·.imI ^ 2) := by
  have ei : qi ^ 2 = -1 := by rw [sq_eq_neg_normSq.mpr rfl, qi_norm, coe_one]
  have ej : qj ^ 2 = -1 := by rw [sq_eq_neg_normSq.mpr rfl, qj_norm, coe_one]
  have si : star qi = -qi := star_eq_neg.mpr rfl
  have sj : star qj = -qj := star_eq_neg.mpr rfl
  refine ⟨pairProb qi hi hi', pairProb qj hj hj', ?_, ?_, ?_⟩
  · intro n
    rw [expect_pair qi hi hi', expect_pair qj hj hj']
    exact moments qi qj ei ej n
  · intro n
    rw [expect_pair qi hi hi', expect_pair qj hj hj']
    have si' : star (-qi) = qi := (star_neg qi).trans (by rw [si, neg_neg])
    have sj' : star (-qj) = qj := (star_neg qj).trans (by rw [sj, neg_neg])
    simpa only [si, sj, si', sj', add_comm] using moments qi qj ei ej n
  · rw [expect_pair qi hi hi', expect_pair qj hj hj']
    have e : (-qi).imI = -1 := rfl
    have f : (-qj).imI = -0 := rfl
    rw [e, f]
    norm_num [qi, qj]

lemma cauchy2 (a z : Fin 2 → ℂ) :
    Complex.normSq (c2Inner z a) ≤ c2NormSq a * c2NormSq z := by
  have h := Complex.normSq_nonneg (z 0 * a 1 - z 1 * a 0)
  simp only [c2Inner, c2NormSq, Complex.normSq_apply, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im] at h ⊢
  nlinarith only [h]

lemma norm_linear (a z : Fin 2 → ℂ) (m l : ℂ) :
    c2NormSq (fun j => m * a j + l * z j) =
      Complex.normSq m * c2NormSq a + Complex.normSq l * c2NormSq z +
        2 * (l * star m * c2Inner z a).re := by
  simp only [c2Inner, c2NormSq, Complex.normSq_apply, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

lemma bergman_step (a z : Fin 2 → ℂ) (ha : a ∈ complexBall2) (hz : c2NormSq z ≤ 1) :
    (1 : ℂ) - c2Inner z a ≠ 0 ∧
      1 - c2NormSq (bergmanAut a z) =
        (1 - c2NormSq a) * (1 - c2NormSq z) / Complex.normSq (1 - c2Inner z a) ∧
      (z ∈ complexBall2 → bergmanAut a z ∈ complexBall2) ∧
      (z ∈ complexSphere3 → bergmanAut a z ∈ complexSphere3) ∧
      bergmanAut a (bergmanAut a z) = z := by
  change c2NormSq a < 1 at ha
  let s := Real.sqrt (1 - c2NormSq a)
  let g : ℂ := (1 : ℂ) + (s : ℂ)
  let h := c2Inner z a
  let d := 1 - h
  let b := bergmanAut a z
  have hs : s ^ 2 = 1 - c2NormSq a := Real.sq_sqrt (by linarith)
  have hp : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hg : g ≠ 0 := by
    intro he
    have he' := congrArg Complex.re he
    simp [g] at he'
    linarith
  have hd : d ≠ 0 := by
    intro he
    have he' : h = 1 := (sub_eq_zero.mp he).symm
    have hc := cauchy2 a z
    change Complex.normSq h ≤ _ at hc
    rw [he', Complex.normSq_one] at hc
    exact (not_lt_of_ge hc) (product_lt _ _ ha hz (add_nonneg
      (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))
  have hform (w : Fin 2 → ℂ) (j : Fin 2) (hw : 1 - c2Inner w a ≠ 0) :
      bergmanAut a w j = a j / g + (s : ℂ) * (a j / g - w j) / (1 - c2Inner w a) := by
    unfold bergmanAut
    rw [Complex.ofReal_add, Complex.ofReal_one]
    change ((1 - c2Inner w a / g) * a j - (s : ℂ) * w j) / _ = _
    field_simp [hg, hw]
    dsimp [g]
    ring
  have hb (j : Fin 2) : b j = ((g - h) * a j + (-(s : ℂ) * g) * z j) / (g * d) := by
    change bergmanAut a z j = _
    rw [hform z j hd]
    change a j / g + (s : ℂ) * (a j / g - z j) / d = _
    field_simp [hg, hd]
    dsimp [g, d]
    ring
  have hn : 1 - c2NormSq b = (1 - c2NormSq a) * (1 - c2NormSq z) / Complex.normSq d := by
    have he : c2NormSq b = c2NormSq (fun j => (g - h) * a j + (-(s : ℂ) * g) * z j) /
        Complex.normSq (g * d) := by
      simp only [c2NormSq, hb, Complex.normSq_div]
      rw [add_div]
    simp only [he, norm_linear, Complex.normSq_mul]
    have hgn : Complex.normSq g ≠ 0 := Complex.normSq_eq_zero.not.mpr hg
    have hdn : Complex.normSq d ≠ 0 := Complex.normSq_eq_zero.not.mpr hd
    apply mul_right_cancel₀ (mul_ne_zero hgn hdn)
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (mul_ne_zero hgn hdn)]
    conv_rhs => rw [mul_comm (Complex.normSq g), ← mul_assoc, div_mul_cancel₀ _ hdn]
    change _ = _
    simp only [g, d, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    linear_combination
      (((1 + s)^2 * (1 - c2NormSq z)) - ((1 + s - h.re)^2 + h.im^2)) * hs
  have hA : (c2NormSq a : ℂ) = 1 - (s : ℂ)^2 := by exact_mod_cast (show c2NormSq a = 1 - s^2 by linarith)
  have hh : 1 - c2Inner b a = (s : ℂ)^2 / d := by
    have hin : c2Inner b a = ((g - h) * (c2NormSq a : ℂ) - (s : ℂ) * g * h) / (g * d) := by
      simp only [c2Inner, hb, c2NormSq, Complex.ofReal_add, ← Complex.mul_conj,
        ← Complex.star_def, div_eq_mul_inv]
      dsimp only [h, c2Inner]
      ring
    rw [hin, hA]
    field_simp [hd, hg]
    dsimp [d, g]
    ring
  refine ⟨hd, hn, ?_, ?_, ?_⟩
  · intro (hw : c2NormSq z < 1)
    have ht := div_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hw)) (Complex.normSq_pos.2 hd)
    exact sub_pos.mp (hn ▸ ht)
  · intro (hw : c2NormSq z = 1)
    rw [hw, sub_self, mul_zero, zero_div] at hn
    exact (sub_eq_zero.mp hn).symm
  · have hs₀ : (s : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hd' : 1 - c2Inner b a ≠ 0 := by rw [hh]; exact div_ne_zero (pow_ne_zero _ hs₀) hd
    funext j
    rw [hform b j hd', hh]
    change a j / g + (s : ℂ) * (a j / g - b j) / ((s : ℂ)^2 / d) = z j
    rw [show b j = _ from hform z j hd]
    change a j / g + (s : ℂ) * (a j / g - (a j / g + (s : ℂ) * (a j / g - z j) / d)) /
      ((s : ℂ)^2 / d) = z j
    field_simp [hs₀, hg, hd]
    <;> ring

end OMA.P_mo_380895

open OMA.P_mo_380895

theorem OMA.solution : type_of% @OMA.S_mo_380895.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro a z ha hz
    have h := complex_step a z ha hz
    exact ⟨h.1, h.2.1, h.2.2, by simpa using (complex_step (-a) z (by simpa using ha) hz).2.2⟩
  · intro a n z
    rw [szegoPhi, szegoPhi.szegoPhiStar]
    convert szego_step (a n) (z * szegoPhi a n z) (szegoPhi.szegoPhiStar a n z) using 2 <;> ring
  · intro a n z hz
    induction n with
    | zero => rfl
    | succ n ih =>
      apply sub_eq_zero.mp
      rw [szegoPhi, szegoPhi.szegoPhiStar, mul_assoc, szego_step, Complex.normSq_mul, hz, one_mul,
        ih, sub_self, mul_zero]
  · intro a q ha hq
    have h := quat_step a q ha hq
    exact ⟨h.1, h.2.1, h.2.2, by simpa using
      (quat_step (-a) q (by simpa [quatBall4, Quaternion.normSq_neg] using ha) hq).2.2⟩
  · intro a ha n q
    induction n with
    | zero => exact ⟨id, id⟩
    | succ n ih =>
      exact ⟨fun h => (quat_ball _ _ (ha n)).1 (ih.1 h), fun h => (quat_ball _ _ (ha n)).2 (ih.2 h)⟩
  · exact measures qi_norm (by exact (Quaternion.normSq_neg qi).trans qi_norm)
      qj_norm (by exact (Quaternion.normSq_neg qj).trans qj_norm)
  · exact bergman_step
  · intro a q ha
    exact ⟨fun h => ⟨plane a q ha.1 h.1, (quat_ball a q ha.2).1 h.2⟩,
      fun h => ⟨plane a q ha.1 h.1, (quat_ball a q ha.2).2 h.2⟩⟩
  · exact measures ⟨rfl, qi_norm⟩
      ⟨by change -(0 : ℝ) = 0; exact neg_zero, by exact (Quaternion.normSq_neg qi).trans qi_norm⟩
      ⟨rfl, qj_norm⟩
      ⟨by change -(0 : ℝ) = 0; exact neg_zero, by exact (Quaternion.normSq_neg qj).trans qj_norm⟩
