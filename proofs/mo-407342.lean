import OMAStatements.S_mo_407342
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-! Analytic discs for overlapping balls and the logarithmic hull of overlapping bidiscs. -/

noncomputable section
open scoped BigOperators
open OMA.S_mo_407342


private theorem normSqVec_nonneg {m : ℕ} (z : Fin m → ℂ) :
    0 ≤ normSqVec z :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem radius_exp (a : ℂ) (r : ℝ) (z : ℂ)
    (h : Complex.normSq (z - a) < r ^ 2) :
    Real.exp (-2 * ballPotential a r z) = r ^ 2 - Complex.normSq (z - a) := by
  unfold ballPotential
  rw [show -2 * (-(1 / 2 : ℝ) * Real.log (r ^ 2 - Complex.normSq (z - a))) =
    Real.log (r ^ 2 - Complex.normSq (z - a)) by ring, Real.exp_log (sub_pos.mpr h)]

private theorem hartogs (m : ℕ) (a₁ a₂ : ℂ) (r₁ r₂ : ℝ) :
    twoBallsUnion m a₁ r₁ a₂ r₂ =
      hartogsDomain m (openDisc a₁ r₁ ∪ openDisc a₂ r₂) (twoBallsPotential a₁ r₁ a₂ r₂) := by
  ext z
  have hz := normSqVec_nonneg z.2
  change (Complex.normSq (z.1 - a₁) + normSqVec (fun i => z.2 i - 0) < r₁ ^ 2 ∨
    Complex.normSq (z.1 - a₂) + normSqVec (fun i => z.2 i - 0) < r₂ ^ 2) ↔
    (Complex.normSq (z.1 - a₁) < r₁ ^ 2 ∨ Complex.normSq (z.1 - a₂) < r₂ ^ 2) ∧
      normSqVec z.2 < Real.exp (-2 * twoBallsPotential a₁ r₁ a₂ r₂ z.1)
  simp only [sub_zero, twoBallsPotential]
  by_cases h₁ : Complex.normSq (z.1 - a₁) < r₁ ^ 2
  · by_cases h₂ : Complex.normSq (z.1 - a₂) < r₂ ^ 2
    · simp only [h₁, h₂, if_true, true_or, true_and]
      by_cases h : ballPotential a₁ r₁ z.1 ≤ ballPotential a₂ r₂ z.1
      · rw [min_eq_left h, radius_exp _ _ _ h₁]
        have hc := Real.exp_le_exp.mpr (show -2 * ballPotential a₂ r₂ z.1 ≤
            -2 * ballPotential a₁ r₁ z.1 by linarith)
        rw [radius_exp _ _ _ h₁, radius_exp _ _ _ h₂] at hc
        constructor <;> intro h'
        · rcases h' with h' | h' <;> linarith
        · exact Or.inl (by linarith)
      · rw [min_eq_right (le_of_not_ge h), radius_exp _ _ _ h₂]
        have hc := Real.exp_le_exp.mpr (show -2 * ballPotential a₁ r₁ z.1 ≤
            -2 * ballPotential a₂ r₂ z.1 by linarith)
        rw [radius_exp _ _ _ h₁, radius_exp _ _ _ h₂] at hc
        constructor <;> intro h'
        · rcases h' with h' | h' <;> linarith
        · exact Or.inr (by linarith)
    · simp only [h₁, h₂, if_true, if_false, true_or, true_and, radius_exp _ _ _ h₁]
      have hn : ¬ Complex.normSq (z.1 - a₂) + normSqVec z.2 < r₂ ^ 2 := by linarith
      simp only [hn, or_false, lt_sub_iff_add_lt']
  · by_cases h₂ : Complex.normSq (z.1 - a₂) < r₂ ^ 2
    · simp only [h₁, h₂, if_false, false_or, true_and, radius_exp _ _ _ h₂]
      have hn : ¬ Complex.normSq (z.1 - a₁) + normSqVec z.2 < r₁ ^ 2 := by linarith
      simp only [hn, false_or, lt_sub_iff_add_lt']
    · simp only [h₁, h₂, false_or, false_and, iff_false]
      push Not
      constructor <;> linarith

private theorem eval_center {d : ℕ} (c : Fin (d + 1) → ℂ) : evalPoly c 0 = c 0 := by
  classical
  unfold evalPoly
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    have hkn : k.val ≠ 0 := fun h => hk (Fin.ext h)
    simp [zero_pow hkn]
  · simp

-- A discrete average over roots of unity extracts the constant coefficient.
private theorem average_eval {d : ℕ} (c : Fin (d + 1) → ℂ) (ω : ℂ)
    (hω : IsPrimitiveRoot ω (d + 1)) :
    ∑ j ∈ Finset.range (d + 1), ((d + 1 : ℕ) : ℝ)⁻¹ • evalPoly c (ω ^ j) =
      evalPoly c 0 := by
  classical
  rw [eval_center]
  simp only [Complex.real_smul, ← Finset.mul_sum, evalPoly]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← pow_mul]
  rw [Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, mul_zero, pow_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, Complex.ofReal_inv, Complex.ofReal_natCast]
    have hn : ((↑(d + 1) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  · intro k _ hk
    have hkn : k.val ≠ 0 := fun h => hk (Fin.ext h)
    have hn : ω ^ k.val ≠ 1 := fun he =>
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hkn) k.isLt)
        ((hω.pow_eq_one_iff_dvd _).mp he)
    have hsum : ∑ j ∈ Finset.range (d + 1), ω ^ (j * k.val) = 0 := by
      simp_rw [Nat.mul_comm _ k.val, pow_mul ω k.val]
      rw [geom_sum_eq hn, ← pow_mul, Nat.mul_comm k.val (d + 1), pow_mul ω (d + 1),
        hω.pow_eq_one, one_pow, sub_self, zero_div]
    rw [hsum, mul_zero]
  · simp

private theorem discClosed_of_convex {m : ℕ} {U : Set (ℂ × (Fin m → ℂ))}
    (hU : Convex ℝ U) : PolyDiscClosed U := by
  intro d c₁ c' h
  let ω := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((d + 1 : ℕ) : ℂ))
  have hω : IsPrimitiveRoot ω (d + 1) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hn : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hweights : ∑ _j ∈ Finset.range (d + 1), ((d + 1 : ℕ) : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  have hb (j : ℕ) : Complex.normSq (ω ^ j) = 1 := by
    have h1 : Complex.normSq ω ^ (d + 1) = 1 := by
      rw [← map_pow, hω.pow_eq_one, map_one]
    have he : Complex.normSq ω = 1 := by
      exact (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _) (by omega)).mp h1
    rw [map_pow, he, one_pow]
  have H := hU.sum_mem (fun _ _ => inv_nonneg.mpr hn.le) hweights
    (fun j _ => h (ω ^ j) (hb j))
  convert H using 1
  ext
  · rw [Prod.fst_sum]
    exact (average_eval c₁ ω hω).symm
  · rename_i i
    rw [Prod.snd_sum, Finset.sum_apply]
    exact (average_eval (c' i) ω hω).symm

private theorem norm_combo (x y : ℂ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v = 1) :
    Complex.normSq (u • x + v • y) ≤ u * Complex.normSq x + v * Complex.normSq y := by
  simp only [Complex.normSq_apply, Complex.real_smul, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have hp := mul_nonneg (mul_nonneg hu hv)
    (add_nonneg (sq_nonneg (x.re - y.re)) (sq_nonneg (x.im - y.im)))
  linear_combination hp + (u * (x.re ^ 2 + x.im ^ 2) + v * (y.re ^ 2 + y.im ^ 2)) * huv

private theorem dist_combo {m : ℕ} (x y c f : ℂ × (Fin m → ℂ)) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    distSqCn (u • x + v • y) (u • c + v • f)
      ≤ u * distSqCn x c + v * distSqCn y f := by
  have rearrange (a b c d : ℂ) : (u • a + v • b) - (u • c + v • d) =
      u • (a - c) + v • (b - d) := by simp only [smul_sub]; abel
  change Complex.normSq (u • x.1 + v • y.1 - (u • c.1 + v • f.1)) +
      ∑ i, Complex.normSq (u • x.2 i + v • y.2 i - (u • c.2 i + v • f.2 i)) ≤ _
  simp only [rearrange, distSqCn, normSqVec, mul_add, Finset.mul_sum]
  have h := add_le_add (norm_combo (x.1 - c.1) (y.1 - f.1) _ _ hu hv huv)
    (Finset.sum_le_sum (s := Finset.univ) fun (i : Fin m) _ =>
      norm_combo (x.2 i - c.2 i) (y.2 i - f.2 i) _ _ hu hv huv)
  rw [Finset.sum_add_distrib] at h
  linarith

private theorem convex_ballCn {m : ℕ} (c : ℂ × (Fin m → ℂ)) (R : ℝ) :
    Convex ℝ (openBallCn c R) := by
  intro x hx y hy u v hu hv huv
  change distSqCn x c < R ^ 2 at hx
  change distSqCn y c < R ^ 2 at hy
  change distSqCn (u • x + v • y) c < R ^ 2
  have hd := dist_combo x y c c u v hu hv huv
  rw [← add_smul, huv, one_smul] at hd
  rcases hu.eq_or_lt with rfl | hu
  · simp at huv
    simpa [huv] using hy
  · nlinarith [mul_pos hu (sub_pos.mpr hx), mul_nonneg hv (sub_nonneg.mpr hy.le),
      congrArg (fun x : ℝ => x * R ^ 2) huv]

private theorem convex_capsule (m : ℕ) (a R : ℝ) :
    Convex ℝ (symmetricCapsule m a R) := by
  intro x hx y hy u v hu hv huv
  obtain ⟨t, ht₁, ht₂, ht⟩ := hx
  obtain ⟨s, hs₁, hs₂, hs⟩ := hy
  refine ⟨u * t + v * s, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hu (sub_nonneg.mpr ht₁), mul_nonneg hv (sub_nonneg.mpr hs₁),
      congrArg (fun x : ℝ => x * a) huv]
  · nlinarith [mul_nonneg hu (sub_nonneg.mpr ht₂), mul_nonneg hv (sub_nonneg.mpr hs₂),
      congrArg (fun x : ℝ => x * a) huv]
  · have hd := dist_combo x y ((t : ℂ), fun _ => 0) ((s : ℂ), fun _ => 0) u v hu hv huv
    have hc : u • ((t : ℂ), fun _ : Fin m => (0 : ℂ)) + v • ((s : ℂ), fun _ => 0) =
        (((u * t + v * s : ℝ) : ℂ), fun _ => 0) := by
      ext i <;> simp [Complex.real_smul]
    rw [hc] at hd
    rcases hu.eq_or_lt with rfl | hu
    · simp at huv
      simpa [huv] using hs
    · nlinarith [mul_pos hu (sub_pos.mpr ht), mul_nonneg hv (sub_nonneg.mpr hs.le),
        congrArg (fun x : ℝ => x * R ^ 2) huv]

private theorem capsule (m : ℕ) (a R : ℝ) (ha : 0 < a) (haR : a < R) :
    twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R ⊆ symmetricCapsule m a R ∧
      PolyDiscClosed (symmetricCapsule m a R) ∧
      ∃ q : ℂ, (q, fun _ : Fin m => (0 : ℂ)) ∈ symmetricCapsule m a R ∧
        q ∉ openDisc (-(a : ℂ)) R ∪ openDisc (a : ℂ) R ∧
        (∀ z ∈ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R, z.1 - q ≠ 0) := by
  refine ⟨?_, discClosed_of_convex (convex_capsule m a R), ?_⟩
  · intro z hz
    rcases hz with hz | hz
    · exact ⟨-a, le_rfl, by linarith, by rw [Complex.ofReal_neg]; exact hz⟩
    · exact ⟨a, by linarith, le_rfl, hz⟩
  · let b := Real.sqrt (R ^ 2 - a ^ 2)
    have hb : b ^ 2 = R ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
    let q : ℂ := (b : ℂ) * Complex.I
    have hqre : q.re = 0 := by simp [q, Complex.mul_re]
    have hqim : q.im = b := by simp [q, Complex.mul_im]
    have hout : q ∉ openDisc (-(a : ℂ)) R ∪ openDisc (a : ℂ) R := by
      rintro (h | h) <;>
        simp [openDisc, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hqre, hqim] at h <;>
        nlinarith
    refine ⟨q, ⟨0, by linarith, ha.le, ?_⟩, hout, ?_⟩
    · simp [distSqCn, normSqVec, Complex.normSq_apply, hqre, hqim]
      nlinarith [sq_pos_of_pos ha]
    · intro z hz h
      have he := sub_eq_zero.mp h
      have hn := normSqVec_nonneg (m := m) z.2
      apply hout
      rw [← he]
      rcases hz with hz | hz
      · left
        change Complex.normSq (z.1 - -(a : ℂ)) < R ^ 2
        simpa [openBallCn, distSqCn] using
          (lt_of_le_of_lt (le_add_of_nonneg_right hn)
            (show Complex.normSq (z.1 - -(a : ℂ)) + normSqVec z.2 < R ^ 2 from by
              simpa [openBallCn, distSqCn] using hz))
      · right
        change Complex.normSq (z.1 - (a : ℂ)) < R ^ 2
        exact lt_of_le_of_lt (le_add_of_nonneg_right hn) (by
          simpa [openBallCn, distSqCn] using hz)

private theorem norm_sub_real (z : ℂ) (a : ℝ) :
    Complex.normSq (z - (a : ℂ)) = Complex.normSq z + a ^ 2 - 2 * a * z.re := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero]
  ring

private theorem union_mem {m : ℕ} {a R : ℝ} (ha : 0 ≤ a) (z : ℂ × (Fin m → ℂ)) :
    z ∈ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R ↔
      Complex.normSq z.1 + a ^ 2 - 2 * a * |z.1.re| + normSqVec z.2 < R ^ 2 := by
  change (Complex.normSq (z.1 - -(a : ℂ)) + normSqVec (fun i => z.2 i - 0) < R ^ 2 ∨
    Complex.normSq (z.1 - (a : ℂ)) + normSqVec (fun i => z.2 i - 0) < R ^ 2) ↔ _
  rw [← Complex.ofReal_neg, norm_sub_real, norm_sub_real]
  simp only [sub_zero, neg_sq]
  rcases le_total 0 z.1.re with h | h
  · rw [abs_of_nonneg h]
    have hp := mul_nonneg ha h
    constructor
    · rintro (h' | h') <;> linarith
    · exact Or.inr
  · rw [abs_of_nonpos h]
    have hp := mul_nonpos_of_nonneg_of_nonpos ha h
    constructor
    · rintro (h' | h') <;> linarith
    · intro h'
      exact Or.inl (by linarith)

private theorem re_sq (z : ℂ) :
    (z ^ 2).re = 2 * z.re ^ 2 - Complex.normSq z := by
  simp only [pow_two, Complex.mul_re, Complex.normSq_apply]
  ring

private theorem norm_real_add (a b : ℝ) (z : ℂ) :
    Complex.normSq ((a : ℂ) + (b : ℂ) * z) =
      a ^ 2 + 2 * a * b * z.re + b ^ 2 * Complex.normSq z := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem disc_enlargement (m : ℕ) (hm : 0 < m) (a R : ℝ) (ha : 0 < a) (haR : a < R) :
    ∃ (d : ℕ) (c₁ : Fin (d + 1) → ℂ) (c' : ℝ → Fin m → Fin (d + 1) → ℂ),
      (∀ ζ : ℂ, Complex.normSq ζ ≤ 1 →
        evalPolyDisc c₁ (c' 0) ζ ∈ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ ζ : ℂ, Complex.normSq ζ = 1 →
        evalPolyDisc c₁ (c' t) ζ ∈ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R) ∧
      evalPolyDisc c₁ (c' 1) 0 ∉ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R := by
  let b := Real.sqrt (R ^ 2 - a ^ 2)
  have hpos : 0 < R ^ 2 - a ^ 2 := by nlinarith
  have hb : 0 < b := Real.sqrt_pos.mpr hpos
  have hb₂ : b ^ 2 = R ^ 2 - a ^ 2 := Real.sq_sqrt hpos.le
  let r := min (a / 2) (b / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hra : r ≤ a / 2 := min_le_left ..
  have hrb : r < b := (min_le_right ..).trans_lt (by linarith)
  -- The quadratic term pushes the imaginary-axis boundary points inward.
  let k := r ^ 2 / b
  have hbk : b * k = r ^ 2 := by dsimp [k]; field_simp
  have hk : 0 ≤ k := by positivity
  have hkr : k < r := (div_lt_iff₀ hb).mpr (by nlinarith [mul_pos hr (sub_pos.mpr hrb)])
  let i₀ : Fin m := ⟨0, hm⟩
  let c₁ : Fin 3 → ℂ := ![0, (r : ℂ), 0]
  let c' (t : ℝ) (i : Fin m) : Fin 3 → ℂ :=
    if i = i₀ then ![(t : ℂ) * (b : ℂ), 0, (t : ℂ) * (k : ℂ)] else 0
  refine ⟨2, c₁, c', ?_⟩
  have he (t : ℝ) (ζ : ℂ) :
      evalPolyDisc c₁ (c' t) ζ =
        ((r : ℂ) * ζ, fun i => if i = i₀ then
          (t : ℂ) * ((b : ℂ) + (k : ℂ) * ζ ^ 2) else 0) := by
    ext i
    · simp [evalPolyDisc, evalPoly, c₁, Fin.sum_univ_three]
    · by_cases hi : i = i₀ <;>
        simp [evalPolyDisc, evalPoly, c', hi, Fin.sum_univ_three, mul_add, mul_assoc]
  have hl (t : ℝ) (ζ : ℂ) :
      evalPolyDisc c₁ (c' t) ζ ∈ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R ↔
      r ^ 2 * Complex.normSq ζ + a ^ 2 - 2 * a * (r * |ζ.re|) +
        t ^ 2 * Complex.normSq ((b : ℂ) + (k : ℂ) * ζ ^ 2) < R ^ 2 := by
    rw [he, union_mem ha.le]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      abs_mul, abs_of_nonneg hr.le, map_mul, Complex.normSq_ofReal, normSqVec,
      apply_ite Complex.normSq, map_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, pow_two]
  refine ⟨?_, ?_, ?_⟩
  · intro ζ hζ
    rw [hl]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hζ),
      mul_pos (add_pos hb hr) (sub_pos.mpr hrb),
      mul_nonneg ha.le (mul_nonneg hr.le (abs_nonneg ζ.re))]
  · intro t ht ht₁ ζ hζ
    rw [hl, norm_real_add, re_sq, map_pow, hζ, one_pow, mul_one]
    have habs : |ζ.re| ≤ 1 := by
      have hζ' := hζ
      rw [Complex.normSq_apply] at hζ'
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg ζ.im], by nlinarith [sq_nonneg ζ.im]⟩
    have hxs : ζ.re ^ 2 ≤ |ζ.re| := by
      have h := mul_nonneg (abs_nonneg ζ.re) (sub_nonneg.mpr habs)
      rw [show |ζ.re| * (1 - |ζ.re|) = |ζ.re| - |ζ.re| ^ 2 by ring, sq_abs] at h
      linarith
    have htail : t ^ 2 * (b ^ 2 + 2 * b * k * (2 * ζ.re ^ 2 - 1) + k ^ 2) ≤
        b ^ 2 + 2 * b * k * (2 * ζ.re ^ 2 - 1) + k ^ 2 := by
      have hnn : 0 ≤ b ^ 2 + 2 * b * k * (2 * ζ.re ^ 2 - 1) + k ^ 2 := by
        have H := Complex.normSq_nonneg ((b : ℂ) + (k : ℂ) * ζ ^ 2)
        have hζ₂ : Complex.normSq (ζ ^ 2) = 1 := by
          rw [map_pow, hζ, one_pow]
        rwa [norm_real_add, re_sq, hζ, hζ₂, mul_one] at H
      have ht₂ : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht₁)]
      simpa using mul_le_mul_of_nonneg_right ht₂ hnn
    have hbal : 4 * r ^ 2 * ζ.re ^ 2 ≤ 2 * a * (r * |ζ.re|) :=
      (mul_le_mul_of_nonneg_left hxs (by positivity)).trans (by
        nlinarith [mul_nonneg (mul_nonneg hr.le (abs_nonneg ζ.re)) (show 0 ≤ a - 2 * r by linarith)])
    have hkr₂ : k ^ 2 < r ^ 2 := by nlinarith [mul_pos (add_pos_of_nonneg_of_pos hk hr) (sub_pos.mpr hkr)]
    have hbk' : 2 * b * k * (2 * ζ.re ^ 2 - 1) = 4 * r ^ 2 * ζ.re ^ 2 - 2 * r ^ 2 := by
      linear_combination (4 * ζ.re ^ 2 - 2) * hbk
    rw [hbk'] at htail ⊢
    linarith
  · rw [hl]
    simp [hb₂, Complex.normSq_ofReal, ← pow_two]

private theorem seam_potential (a R : ℝ) (ha : 0 ≤ a) (z : ℂ)
    (h₁ : Complex.normSq (z - -(a : ℂ)) < R ^ 2)
    (h₂ : Complex.normSq (z - (a : ℂ)) < R ^ 2) :
    twoBallsPotential (-(a : ℂ)) R (a : ℂ) R z =
      -(1 / 2 : ℝ) * Real.log (R ^ 2 - a ^ 2 - Complex.normSq z + 2 * a * |z.re|) := by
  rw [twoBallsPotential, if_pos h₁, if_pos h₂, ballPotential, ballPotential]
  rw [← Complex.ofReal_neg] at h₁ ⊢
  simp only [norm_sub_real, neg_sq] at h₁ h₂ ⊢
  rcases le_total 0 z.re with h | h
  · rw [abs_of_nonneg h]
    have hmul := mul_nonneg ha h
    have hl := Real.log_le_log (sub_pos.mpr h₁) (show
      R ^ 2 - (Complex.normSq z + a ^ 2 - 2 * -a * z.re) ≤
        R ^ 2 - (Complex.normSq z + a ^ 2 - 2 * a * z.re) by linarith)
    rw [min_eq_right (by linarith)]
    congr 2
    ring
  · rw [abs_of_nonpos h]
    have hmul := mul_nonpos_of_nonneg_of_nonpos ha h
    have hl := Real.log_le_log (sub_pos.mpr h₂) (show
      R ^ 2 - (Complex.normSq z + a ^ 2 - 2 * a * z.re) ≤
        R ^ 2 - (Complex.normSq z + a ^ 2 - 2 * -a * z.re) by linarith)
    rw [min_eq_left (by linarith)]
    congr 2
    ring

private theorem log_delta (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (u - v) / u ≤ Real.log u - Real.log v := by
  have H := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne'] at H
  rw [sub_div, div_self hu.ne']
  linarith

private theorem seam (a R : ℝ) (ha : 0 < a) (haR : a < R) :
    ∃ (r C lam : ℝ), 0 < r ∧ 0 < lam ∧
      (∀ z₁ : ℂ, Complex.normSq z₁ = r ^ 2 →
        z₁ ∈ openDisc (-(a : ℂ)) R ∪ openDisc (a : ℂ) R ∧
        twoBallsPotential (-(a : ℂ)) R (a : ℂ) R z₁ < C - lam * (z₁ ^ 2).re) ∧
      C < twoBallsPotential (-(a : ℂ)) R (a : ℂ) R 0 := by
  let s := R ^ 2 - a ^ 2
  have hs : 0 < s := by dsimp [s]; nlinarith
  let r := min (a / 8) (s / (8 * a))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hra : 8 * r ≤ a := by linarith [min_le_left (a / 8) (s / (8 * a))]
  have hrs : 8 * a * r ≤ s := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 8 * a)).mp (min_le_right ..)
  have hrs₂ : r ^ 2 ≤ s / 8 := by
    nlinarith [mul_nonneg hr.le (show 0 ≤ a - r by linarith)]
  have hmid : 0 < s - r ^ 2 := by linarith
  let f₀ := -(1 / 2 : ℝ) * Real.log s
  refine ⟨r, f₀ - r ^ 2 / (2 * s), 2 / s, hr, by positivity, ?_, ?_⟩
  · intro z hz
    have hnorm := hz
    rw [Complex.normSq_apply] at hnorm
    have hx : |z.re| ≤ r := abs_le.mpr
      ⟨by nlinarith [sq_nonneg z.im], by nlinarith [sq_nonneg z.im]⟩
    have hmul := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2 * a by positivity)
    have hleft := neg_abs_le z.re
    have hright := le_abs_self z.re
    have hmul₁ := mul_le_mul_of_nonneg_left hleft (show 0 ≤ 2 * a by positivity)
    have hmul₂ := mul_le_mul_of_nonneg_left hright (show 0 ≤ 2 * a by positivity)
    have h₁ : Complex.normSq (z - -(a : ℂ)) < R ^ 2 := by
      rw [← Complex.ofReal_neg, norm_sub_real, hz, neg_sq]
      dsimp [s] at hrs hrs₂
      linarith
    have h₂ : Complex.normSq (z - (a : ℂ)) < R ^ 2 := by
      rw [norm_sub_real, hz]
      dsimp [s] at hrs hrs₂
      linarith
    refine ⟨Or.inl h₁, ?_⟩
    rw [seam_potential a R ha.le z h₁ h₂, hz, re_sq, hz]
    change -(1 / 2 : ℝ) * Real.log (s - r ^ 2 + 2 * a * |z.re|) <
      f₀ - r ^ 2 / (2 * s) - 2 / s * (2 * z.re ^ 2 - r ^ 2)
    let w := s - r ^ 2 + 2 * a * |z.re|
    have hw : 0 < w := by dsimp [w]; positivity
    have hw_le : w ≤ 2 * s := by dsimp [w]; linarith [sq_nonneg r]
    have hg₁ := log_delta (s - r ^ 2) s hmid hs
    have hb₁ : - (2 * r ^ 2 / s) ≤ Real.log (s - r ^ 2) - Real.log s := by
      apply le_trans _ hg₁
      rw [show s - r ^ 2 - s = -(r ^ 2) by ring, neg_div, neg_le_neg_iff]
      calc
        r ^ 2 / (s - r ^ 2) ≤ r ^ 2 / (s / 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        _ = 2 * r ^ 2 / s := by ring
    have hb₂ : a * |z.re| / s ≤ Real.log w - Real.log (s - r ^ 2) := by
      apply le_trans _ (log_delta w (s - r ^ 2) hw hmid)
      rw [show w - (s - r ^ 2) = 2 * a * |z.re| by dsimp [w]; ring]
      calc
        a * |z.re| / s = (2 * a * |z.re|) / (2 * s) := by ring
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hw hw_le
    have hk : 4 * z.re ^ 2 ≤ a * |z.re| / 2 := by
      have H := mul_le_mul_of_nonneg_left hx (abs_nonneg z.re)
      rw [← pow_two, sq_abs] at H
      nlinarith [mul_nonneg (abs_nonneg z.re) (show 0 ≤ a - 8 * r by linarith)]
    have hgap := div_le_div_of_nonneg_right hk hs.le
    have hr₂ : 0 < r ^ 2 / s := by positivity
    have hterm : 2 / s * (2 * z.re ^ 2 - r ^ 2) =
        4 * z.re ^ 2 / s - 2 * (r ^ 2 / s) := by ring
    rw [hterm]
    dsimp [f₀]
    change -(1 / 2 : ℝ) * Real.log w < _
    rw [show a * |z.re| / 2 / s = (a * |z.re| / s) / 2 by ring] at hgap
    rw [show 2 * r ^ 2 / s = 2 * (r ^ 2 / s) by ring] at hb₁
    rw [show r ^ 2 / (2 * s) = (r ^ 2 / s) / 2 by ring]
    linarith
  · have h₁ : Complex.normSq ((0 : ℂ) - -(a : ℂ)) < R ^ 2 := by
      simpa [Complex.normSq_ofReal, ← pow_two] using (show a ^ 2 < R ^ 2 from by nlinarith)
    have h₂ : Complex.normSq ((0 : ℂ) - (a : ℂ)) < R ^ 2 := by
      simpa [Complex.normSq_ofReal, ← pow_two] using (show a ^ 2 < R ^ 2 from by nlinarith)
    rw [seam_potential a R ha.le 0 h₁ h₂]
    simp only [map_zero, sub_zero, Complex.zero_re, abs_zero, mul_zero, add_zero]
    change f₀ - r ^ 2 / (2 * s) < f₀
    exact sub_lt_self _ (by positivity)

private theorem linear_monomial (α β A B : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hA : A ≤ α) (hB : B ≤ β) :
    A / α + B / β ≤ 1 ↔
      ∀ p q : ℕ, (p : ℝ) * A + (q : ℝ) * B ≤ max ((p : ℝ) * α) ((q : ℝ) * β) := by
  let U := A / α
  let V := B / β
  have hU : U ≤ 1 := (div_le_one hα).mpr hA
  have hV : V ≤ 1 := (div_le_one hβ).mpr hB
  have hu : U * α = A := div_mul_cancel₀ _ hα.ne'
  have hv : V * β = B := div_mul_cancel₀ _ hβ.ne'
  change U + V ≤ 1 ↔ _
  constructor
  · intro h p q
    let P := (p : ℝ) * α
    let Q := (q : ℝ) * β
    have hP : 0 ≤ P := by dsimp [P]; positivity
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have he : (p : ℝ) * A + (q : ℝ) * B = P * U + Q * V := by
      dsimp [P, Q]
      linear_combination -(p : ℝ) * hu - (q : ℝ) * hv
    rw [he]
    change P * U + Q * V ≤ max P Q
    by_cases hU₀ : 0 ≤ U
    · by_cases hV₀ : 0 ≤ V
      · calc
          P * U + Q * V ≤ max P Q * U + max P Q * V := add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left ..) hU₀)
            (mul_le_mul_of_nonneg_right (le_max_right ..) hV₀)
          _ = max P Q * (U + V) := by ring
          _ ≤ _ := by
            simpa using mul_le_mul_of_nonneg_left h (hP.trans (le_max_left P Q))
      · exact (show P * U + Q * V ≤ P by
          nlinarith [mul_nonneg hP (sub_nonneg.mpr hU),
            mul_nonpos_of_nonneg_of_nonpos hQ (le_of_not_ge hV₀)]).trans (le_max_left ..)
    · exact (show P * U + Q * V ≤ Q by
        nlinarith [mul_nonneg hQ (sub_nonneg.mpr hV),
          mul_nonpos_of_nonneg_of_nonpos hP (le_of_not_ge hU₀)]).trans (le_max_right ..)
  · intro h
    by_contra! hn
    have hU₀ : 0 < U := by linarith
    have hA₀ : 0 < A := hu ▸ mul_pos hU₀ hα
    -- Choose a rational exponent ratio close to the supporting slope.
    let T := β / α
    have hT : 0 < T := div_pos hβ hα
    have ht : T * α = β := div_mul_cancel₀ _ hα.ne'
    let G := β * (U + V - 1)
    have hG : 0 < G := mul_pos hβ (by linarith)
    have hg : G = T * A + B - β := by
      dsimp only [G]
      linear_combination -U * ht + T * hu + hv
    obtain ⟨t, hlt, hrt⟩ := exists_rat_btwn (show T < T + G / α from lt_add_of_pos_right _ (div_pos hG hα))
    have ht₀ : 0 < (t : ℝ) := hT.trans hlt
    have hnum : 0 ≤ t.num := by
      have htq : (0 : ℚ) < t := by exact_mod_cast ht₀
      exact (Rat.num_pos.mpr htq).le
    let p := t.num.toNat
    let q := t.den
    have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr t.den_pos
    have ht' : (t : ℝ) = (p : ℝ) / (q : ℝ) := by
      rw [Rat.cast_def]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg hnum).symm
    have hpq : (t : ℝ) * (q : ℝ) = (p : ℝ) := by rw [ht', div_mul_cancel₀ _ hq.ne']
    have hgt : β < (t : ℝ) * α := by
      nlinarith [mul_pos (sub_pos.mpr hlt) hα]
    have htG : ((t : ℝ) - T) * α < G := by
      have H : (t : ℝ) - T < G / α := by linarith
      exact (lt_div_iff₀ hα).mp H
    have hlin : (t : ℝ) * α < (t : ℝ) * A + B := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlt.le) hA₀.le]
    have hineq := h p q
    rw [← hpq, max_eq_left (by nlinarith [mul_pos hq (sub_pos.mpr hgt)])] at hineq
    nlinarith [mul_pos hq (sub_pos.mpr hlin)]

private theorem product_log {x y r s : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hr : 0 < r) (hs : 0 < s) (p q : ℕ) :
    x ^ p * y ^ q ≤ r ^ p * s ^ q ↔
      (p : ℝ) * Real.log x + (q : ℝ) * Real.log y ≤
        (p : ℝ) * Real.log r + (q : ℝ) * Real.log s := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]

private theorem pos_log_ratio {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    0 < Real.log (y / x) := by
  rw [Real.log_div (hx.trans hxy).ne' hx.ne']
  exact sub_pos.mpr (Real.log_lt_log hx hxy)

private theorem bg_equiv (r₁ s₁ r₂ s₂ : ℝ) (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hs₂ : 0 < s₂) (hs : s₂ < s₁) (z : ℂ × ℂ) (hz₁ : z.1 ≠ 0) (hz₂ : z.2 ≠ 0) :
    brosGlaserClosedLogHull r₁ s₁ r₂ s₂ z ↔ bidiscMonomialHull r₁ s₁ r₂ s₂ z := by
  let x := Real.sqrt (Complex.normSq z.1)
  let y := Real.sqrt (Complex.normSq z.2)
  have hx : 0 < x := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hz₁)
  have hy : 0 < y := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hz₂)
  have hr₂ := hr₁.trans hr
  have hs₁ := hs₂.trans hs
  have hx₂ : x ^ 2 = Complex.normSq z.1 := Real.sq_sqrt (Complex.normSq_nonneg _)
  have hy₂ : y ^ 2 = Complex.normSq z.2 := Real.sq_sqrt (Complex.normSq_nonneg _)
  let α := Real.log (r₂ / r₁)
  let β := Real.log (s₁ / s₂)
  let A := Real.log (x / r₁)
  let B := Real.log (y / s₂)
  have hα := pos_log_ratio hr₁ hr
  have hβ := pos_log_ratio hs₂ hs
  have ha : A ≤ α ↔ x ≤ r₂ := by
    dsimp [A, α]
    rw [Real.log_le_log_iff (div_pos hx hr₁) (div_pos hr₂ hr₁), div_le_div_iff_of_pos_right hr₁]
  have hb : B ≤ β ↔ y ≤ s₁ := by
    dsimp [B, β]
    rw [Real.log_le_log_iff (div_pos hy hs₂) (div_pos hs₁ hs₂), div_le_div_iff_of_pos_right hs₂]
  have hbx : Complex.normSq z.1 ≤ r₂ ^ 2 ↔ x ≤ r₂ := by
    rw [← hx₂, pow_le_pow_iff_left₀ hx.le hr₂.le (by decide)]
  have hby : Complex.normSq z.2 ≤ s₁ ^ 2 ↔ y ≤ s₁ := by
    rw [← hy₂, pow_le_pow_iff_left₀ hy.le hs₁.le (by decide)]
  have hlogs (p q : ℕ) :
      x ^ p * y ^ q ≤ max (r₁ ^ p * s₁ ^ q) (r₂ ^ p * s₂ ^ q) ↔
        (p : ℝ) * A + (q : ℝ) * B ≤ max ((p : ℝ) * α) ((q : ℝ) * β) := by
    rw [le_max_iff, le_max_iff, product_log hx hy hr₁ hs₁, product_log hx hy hr₂ hs₂, or_comm]
    simp only [A, B, α, β, Real.log_div hx.ne' hr₁.ne', Real.log_div hy.ne' hs₂.ne',
      Real.log_div hr₂.ne' hr₁.ne', Real.log_div hs₁.ne' hs₂.ne']
    exact or_congr (by constructor <;> intro h <;> linarith) (by constructor <;> intro h <;> linarith)
  change (Complex.normSq z.1 ≤ r₂ ^ 2 ∧ Complex.normSq z.2 ≤ s₁ ^ 2 ∧
    A / α + B / β ≤ 1) ↔ _
  rw [hbx, hby, ← ha, ← hb]
  constructor
  · rintro ⟨ha', hb', h⟩ p q
    exact (hlogs p q).mpr ((linear_monomial α β A B hα hβ ha' hb').mp h p q)
  · intro h
    have ha' : A ≤ α := ha.mpr (by simpa [x, max_eq_right hr.le] using h 1 0)
    have hb' : B ≤ β := hb.mpr (by simpa [y, max_eq_left hs.le] using h 0 1)
    exact ⟨ha', hb', (linear_monomial α β A B hα hβ ha' hb').mpr
      (fun p q => (hlogs p q).mp (h p q))⟩

private theorem bg_strict (r₁ s₁ r₂ s₂ : ℝ) (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hs₂ : 0 < s₂) (hs : s₂ < s₁) :
    openBidisc r₁ s₁ ∪ openBidisc r₂ s₂ ⊆ brosGlaserOpenLogHull r₁ s₁ r₂ s₂ ∧
      ∃ z : ℂ × ℂ, z ∈ brosGlaserOpenLogHull r₁ s₁ r₂ s₂ ∧
        z ∉ openBidisc r₁ s₁ ∪ openBidisc r₂ s₂ := by
  have hr₂ := hr₁.trans hr
  have hs₁ := hs₂.trans hs
  let α := Real.log (r₂ / r₁)
  let β := Real.log (s₁ / s₂)
  have hα : 0 < α := pos_log_ratio hr₁ hr
  have hβ : 0 < β := pos_log_ratio hs₂ hs
  have logr {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (h : x < y) :
      Real.log (x / c) < Real.log (y / c) :=
    Real.log_lt_log (div_pos hx hc) (div_lt_div_of_pos_right h hc)
  have sqb {z : ℂ} {r : ℝ} (hr' : 0 < r) :
      Complex.normSq z < r ^ 2 ↔ Real.sqrt (Complex.normSq z) < r := by
    exact (Real.sqrt_lt' hr').symm
  constructor
  · intro z hz
    change (Complex.normSq z.1 < r₁ ^ 2 ∧ Complex.normSq z.2 < s₁ ^ 2) ∨
      (Complex.normSq z.1 < r₂ ^ 2 ∧ Complex.normSq z.2 < s₂ ^ 2) at hz
    change Complex.normSq z.1 < r₂ ^ 2 ∧ Complex.normSq z.2 < s₁ ^ 2 ∧ _
    have hx : Complex.normSq z.1 < r₂ ^ 2 := hz.elim
        (fun h => (sqb hr₂).mpr (((sqb hr₁).mp h.1).trans hr)) And.left
    have hy : Complex.normSq z.2 < s₁ ^ 2 := hz.elim And.right
      (fun h => (sqb hs₁).mpr (((sqb hs₂).mp h.2).trans hs))
    refine ⟨hx, hy, ?_⟩
    by_cases hx₀ : z.1 = 0
    · exact Or.inl hx₀
    by_cases hy₀ : z.2 = 0
    · exact Or.inr (Or.inl hy₀)
    right; right
    let x := Real.sqrt (Complex.normSq z.1)
    let y := Real.sqrt (Complex.normSq z.2)
    have hx' : 0 < x := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hx₀)
    have hy' : 0 < y := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hy₀)
    change Real.log (x / r₁) / α + Real.log (y / s₂) / β < 1
    rcases hz with h | h
    · have hxl := logr hx' hr₁ hr₁ ((sqb hr₁).mp h.1)
      rw [div_self hr₁.ne', Real.log_one] at hxl
      have hyl : Real.log (y / s₂) < β := logr hy' hs₁ hs₂ ((sqb hs₁).mp h.2)
      linarith [div_neg_of_neg_of_pos hxl hα, (div_lt_one hβ).mpr hyl]
    · have hxl : Real.log (x / r₁) < α := logr hx' hr₂ hr₁ ((sqb hr₂).mp h.1)
      have hyl := logr hy' hs₂ hs₂ ((sqb hs₂).mp h.2)
      rw [div_self hs₂.ne', Real.log_one] at hyl
      linarith [(div_lt_one hα).mpr hxl, div_neg_of_neg_of_pos hyl hβ]
  · let x := r₁ * Real.exp (α / 4)
    let y := s₂ * Real.exp (β / 4)
    have hx₀ : 0 < x := by dsimp [x]; positivity
    have hy₀ : 0 < y := by dsimp [y]; positivity
    have hx : Real.log (x / r₁) = α / 4 := by
      rw [show x / r₁ = Real.exp (α / 4) by dsimp [x]; field_simp, Real.log_exp]
    have hy : Real.log (y / s₂) = β / 4 := by
      rw [show y / s₂ = Real.exp (β / 4) by dsimp [y]; field_simp, Real.log_exp]
    have h₁ : r₁ < x := (div_lt_div_iff_of_pos_right hr₁).mp (Real.log_lt_log_iff
      (div_pos hr₁ hr₁) (div_pos hx₀ hr₁) |>.mp (by rw [hx, div_self hr₁.ne', Real.log_one]; positivity))
    have h₂ : x < r₂ := (div_lt_div_iff_of_pos_right hr₁).mp (Real.log_lt_log_iff
      (div_pos hx₀ hr₁) (div_pos hr₂ hr₁) |>.mp (show Real.log (x / r₁) < α by rw [hx]; linarith))
    have h₃ : s₂ < y := (div_lt_div_iff_of_pos_right hs₂).mp (Real.log_lt_log_iff
      (div_pos hs₂ hs₂) (div_pos hy₀ hs₂) |>.mp (by rw [hy, div_self hs₂.ne', Real.log_one]; positivity))
    have h₄ : y < s₁ := (div_lt_div_iff_of_pos_right hs₂).mp (Real.log_lt_log_iff
      (div_pos hy₀ hs₂) (div_pos hs₁ hs₂) |>.mp (show Real.log (y / s₂) < β by rw [hy]; linarith))
    have ex : Real.sqrt (Complex.normSq (x : ℂ)) = x := by
      rw [Complex.normSq_ofReal, ← sq, Real.sqrt_sq hx₀.le]
    have ey : Real.sqrt (Complex.normSq (y : ℂ)) = y := by
      rw [Complex.normSq_ofReal, ← sq, Real.sqrt_sq hy₀.le]
    refine ⟨((x : ℂ), (y : ℂ)), ⟨(sqb hr₂).mpr (ex.symm ▸ h₂),
      (sqb hs₁).mpr (ey.symm ▸ h₄), Or.inr (Or.inr ?_)⟩, ?_⟩
    · change Real.log (Real.sqrt (Complex.normSq (x : ℂ)) / r₁) / α +
        Real.log (Real.sqrt (Complex.normSq (y : ℂ)) / s₂) / β < 1
      rw [ex, ey, hx, hy]
      field_simp
      nlinarith [mul_pos hα hβ]
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact (not_lt_of_ge h₁.le) (ex ▸ (sqb hr₁).mp h)
      · exact (not_lt_of_ge h₃.le) (ey ▸ (sqb hs₂).mp h)

theorem OMA.solution : type_of% @OMA.S_mo_407342.main := by
  refine ⟨hartogs, fun m c R => discClosed_of_convex (convex_ballCn c R),
    disc_enlargement, seam, capsule, ?_⟩
  intro r₁ s₁ r₂ s₂ hr₁ hr hs₂ hs
  exact ⟨bg_equiv r₁ s₁ r₂ s₂ hr₁ hr hs₂ hs, bg_strict r₁ s₁ r₂ s₂ hr₁ hr hs₂ hs⟩
