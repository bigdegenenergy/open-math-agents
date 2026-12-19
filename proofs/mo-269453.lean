import OMAStatements.S_mo_269453
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

-- Credit: @bigdegenenergy

namespace OMA.S_mo_269453.Pf
open OMA.S_mo_269453

lemma rbound (c ρ : ℝ) (hc : 0 ≤ c) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (m d : ℕ) :
    (c * ρ ^ m) ^ d / d ≤ d * c ^ d * ρ ^ m := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have h1 : (c * ρ ^ m) ^ d / d ≤ (c * ρ ^ m) ^ d := by
      apply div_le_self (by positivity)
      exact_mod_cast hd
    have h2 : (c * ρ ^ m) ^ d ≤ c ^ d * ρ ^ m := by
      rw [mul_pow, ← pow_mul]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc _)
      exact pow_le_pow_of_le_one hρ0 hρ1 (Nat.le_mul_of_pos_right m hd)
    have h3 : c ^ d * ρ ^ m ≤ d * c ^ d * ρ ^ m := by
      have : (1:ℝ) ≤ d := by exact_mod_cast hd
      have : 0 ≤ c ^ d * ρ ^ m := by positivity
      nlinarith
    linarith

lemma bsum (c ρ : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (j : ℕ) :
    Summable (fun v : ℕ × ℕ => ρ ^ v.1 * ((v.2 : ℝ) ^ j * c ^ v.2)) :=
  Summable.mul_of_nonneg (summable_geometric_of_lt_one hρ0 hρ1)
    (summable_pow_mul_geometric_of_norm_lt_one j
      (by rw [Real.norm_eq_abs, abs_of_nonneg hc0]; exact hc1))
    (fun _ => by positivity) (fun _ => by positivity)

lemma term_summable (q ξ : ℂ) (hq : ‖q‖ < 1) (hξ : ‖ξ‖ = 1) (k : ℕ) :
    Summable (term q ξ k) := by
  refine Summable.of_norm_bounded
    (bsum ‖q‖ ‖q‖ (norm_nonneg _) hq (norm_nonneg _) hq (k + 1)) (fun v => ?_)
  have e : ‖term q ξ k v‖ = (‖q‖ * ‖q‖ ^ v.1) ^ v.2 / v.2 * ((v.2 : ℝ) ^ k / k.factorial) := by
    simp only [term, norm_mul, norm_div, norm_pow, hξ, Complex.norm_natCast, pow_succ]
    ring
  rw [e]
  have b1 := rbound ‖q‖ ‖q‖ (norm_nonneg _) (norm_nonneg _) hq.le v.1 v.2
  have b2 : (v.2 : ℝ) ^ k / k.factorial ≤ (v.2 : ℝ) ^ k := by
    apply div_le_self (by positivity)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  have : (‖q‖ * ‖q‖ ^ v.1) ^ v.2 / v.2 * ((v.2 : ℝ) ^ k / k.factorial)
      ≤ (v.2 * ‖q‖ ^ v.2 * ‖q‖ ^ v.1) * (v.2 : ℝ) ^ k :=
    mul_le_mul b1 b2 (by positivity) (by positivity)
  calc _ ≤ _ := this
    _ = _ := by ring

lemma core (q ξ w : ℂ) (hξ : ‖ξ‖ = 1) (h : ‖q‖ * Real.exp ‖w‖ < 1) :
    HasSum (fun k => coeff q ξ k * w ^ k)
      (∑' v : ℕ × ℕ, (ξ * Complex.exp w * q ^ (v.1 + 1)) ^ v.2 / v.2) := by
  have hρ0 : 0 ≤ ‖q‖ := norm_nonneg _
  have hρ1 : ‖q‖ < 1 :=
    lt_of_le_of_lt (le_mul_of_one_le_right hρ0 (Real.one_le_exp (norm_nonneg _))) h
  set G : (ℕ × ℕ) × ℕ → ℂ := fun p => term q ξ p.2 p.1 * w ^ p.2 with hG
  have hnorm : ∀ p : (ℕ × ℕ) × ℕ, ‖G p‖ = (‖q‖ * ‖q‖ ^ p.1.1) ^ p.1.2 / p.1.2 *
      (((p.1.2 : ℝ) * ‖w‖) ^ p.2 / p.2.factorial) := by
    intro p
    simp only [G, term, norm_mul, norm_div, norm_pow, hξ, Complex.norm_natCast, pow_succ]
    ring
  have hH : Summable (fun p : (ℕ × ℕ) × ℕ => (‖q‖ * ‖q‖ ^ p.1.1) ^ p.1.2 / p.1.2 *
      (((p.1.2 : ℝ) * ‖w‖) ^ p.2 / p.2.factorial)) := by
    have hnn : ∀ p : (ℕ × ℕ) × ℕ, 0 ≤ (‖q‖ * ‖q‖ ^ p.1.1) ^ p.1.2 / p.1.2 *
        (((p.1.2 : ℝ) * ‖w‖) ^ p.2 / p.2.factorial) := fun p => by positivity
    rw [summable_prod_of_nonneg hnn]
    refine ⟨fun v => ?_, ?_⟩
    · exact (Real.summable_pow_div_factorial ((v.2 : ℝ) * ‖w‖)).mul_left
        ((‖q‖ * ‖q‖ ^ v.1) ^ v.2 / v.2)
    have ex : ∀ v : ℕ × ℕ, ∑' k : ℕ, (‖q‖ * ‖q‖ ^ v.1) ^ v.2 / v.2 *
        (((v.2 : ℝ) * ‖w‖) ^ k / k.factorial) =
        ((‖q‖ * Real.exp ‖w‖) * ‖q‖ ^ v.1) ^ v.2 / v.2 := by
      intro v
      rw [tsum_mul_left]
      have := NormedSpace.expSeries_div_hasSum_exp ((v.2 : ℝ) * ‖w‖)
      rw [← Real.exp_eq_exp_ℝ] at this
      rw [this.tsum_eq, Real.exp_nat_mul]
      ring
    simp_rw [ex]
    refine Summable.of_nonneg_of_le (fun v => by positivity)
      (fun v => rbound _ _ (by positivity) hρ0 hρ1.le v.1 v.2) ?_
    exact (bsum _ _ (by positivity) h hρ0 hρ1 1).congr (fun v => by ring)
  have hGs : Summable G := Summable.of_norm (hH.congr (fun p => (hnorm p).symm))
  have fib1 : ∀ v : ℕ × ℕ, HasSum (fun k => G (v, k))
      ((ξ * Complex.exp w * q ^ (v.1 + 1)) ^ v.2 / v.2) := by
    intro v
    have := NormedSpace.expSeries_div_hasSum_exp ((v.2 : ℂ) * w)
    rw [← Complex.exp_eq_exp_ℂ] at this
    have := this.mul_left ((ξ * q ^ (v.1 + 1)) ^ v.2 / v.2)
    have hf : (fun k => G (v, k)) =
        fun i => (ξ * q ^ (v.1 + 1)) ^ v.2 / (v.2 : ℂ) * (((v.2 : ℂ) * w) ^ i / (i.factorial : ℂ)) := by
      funext k
      simp only [G, term]
      ring
    have hv : (ξ * Complex.exp w * q ^ (v.1 + 1)) ^ v.2 / (v.2 : ℂ) =
        (ξ * q ^ (v.1 + 1)) ^ v.2 / (v.2 : ℂ) * Complex.exp ((v.2 : ℂ) * w) := by
      rw [Complex.exp_nat_mul]
      ring
    rw [hf, hv]
    exact this
  have T1 := hGs.hasSum.prod_fiberwise fib1
  have hGs' := hGs.prod_symm
  have fib2 : ∀ k, HasSum (fun v => G (v, k)) (coeff q ξ k * w ^ k) := by
    intro k
    have hs : Summable (fun v => G (v, k)) := hGs'.prod_factor k
    convert hs.hasSum using 1
    simp only [G, coeff]
    rw [tsum_mul_right]
  have T2 := hGs'.hasSum.prod_fiberwise fib2
  have e : ∑' p : ℕ × (ℕ × ℕ), G p.swap = ∑' p, G p := by
    exact (Equiv.prodComm _ _).tsum_eq G
  rw [e, ← T1.tsum_eq] at T2
  exact T2

lemma small_norm (x q : ℂ) (h : ‖x‖ * ‖q‖ < 1) (hq : ‖q‖ < 1) (m : ℕ) :
    ‖x * q ^ (m + 1)‖ < 1 := by
  rw [norm_mul, norm_pow]
  calc ‖x‖ * ‖q‖ ^ (m + 1) ≤ ‖x‖ * ‖q‖ :=
        mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) hq.le (by omega))
          (norm_nonneg _)
    _ < 1 := h

lemma one_sub_ne (u : ℂ) (hu : ‖u‖ < 1) : 1 - u ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  rw [← h, norm_one] at hu
  exact lt_irrefl _ hu

lemma logsum (q x : ℂ) (h : ‖x‖ * ‖q‖ < 1) (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ => -Complex.log (1 - x * q ^ (m + 1)))
      (∑' v : ℕ × ℕ, (x * q ^ (v.1 + 1)) ^ v.2 / v.2) := by
  have hb0 : Summable (fun v : ℕ × ℕ => ‖q‖ ^ v.1 * ((v.2 : ℝ) ^ 1 * (‖x‖ * ‖q‖) ^ v.2)) :=
    bsum (‖x‖ * ‖q‖) ‖q‖ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h (norm_nonneg _) hq 1
  have hb : Summable (fun v : ℕ × ℕ => (v.2 : ℝ) * (‖x‖ * ‖q‖) ^ v.2 * ‖q‖ ^ v.1) := by
    refine hb0.congr (fun v => ?_)
    ring
  have hs : Summable (fun v : ℕ × ℕ => (x * q ^ (v.1 + 1)) ^ v.2 / (v.2 : ℂ)) := by
    refine Summable.of_norm_bounded hb (fun v => ?_)
    have e : ‖(x * q ^ (v.1 + 1)) ^ v.2 / (v.2 : ℂ)‖ =
        ((‖x‖ * ‖q‖) * ‖q‖ ^ v.1) ^ v.2 / v.2 := by
      simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, pow_succ]
      ring
    rw [e]
    exact rbound _ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _) hq.le v.1 v.2
  have fib : ∀ m : ℕ, HasSum (fun d : ℕ => (x * q ^ (m + 1)) ^ d / (d : ℂ))
      (-Complex.log (1 - x * q ^ (m + 1))) :=
    fun m => Complex.hasSum_taylorSeries_neg_log (small_norm x q h hq m)
  exact HasSum.prod_fiberwise (f := fun v : ℕ × ℕ => (x * q ^ (v.1 + 1)) ^ v.2 / (v.2 : ℂ))
    hs.hasSum fib

lemma expfac (A B C : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    Complex.exp (2 * -Complex.log A - -Complex.log B - -Complex.log C) = B * C / A ^ 2 := by
  rw [show 2 * -Complex.log A - -Complex.log B - -Complex.log C
      = (Complex.log B + Complex.log C) - (Complex.log A + Complex.log A) by ring,
    Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_log hA,
    Complex.exp_log hB, Complex.exp_log hC]
  ring

end OMA.S_mo_269453.Pf

open OMA.S_mo_269453 OMA.S_mo_269453.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_269453.main := by
  intro q hq
  refine ⟨fun ξ hξ k => term_summable q ξ hq hξ k, ?_⟩
  intro a z ha hz
  have hea : ‖Complex.exp a‖ = 1 := by rw [Complex.norm_exp, ha, Real.exp_zero]
  have hena : ‖Complex.exp (-a)‖ = 1 := by
    rw [Complex.norm_exp, Complex.neg_re, ha, neg_zero, Real.exp_zero]
  have hz' : ‖q‖ * Real.exp ‖-z‖ < 1 := by rwa [norm_neg]
  have C1 := core q _ z hea hz
  have C2 := core q _ (-z) hena hz'
  refine ⟨C1.summable, C2.summable, ?_⟩
  set x := Complex.exp a * Complex.exp z with hxdef
  set y := Complex.exp (-a) * Complex.exp (-z) with hydef
  have hx : ‖x‖ * ‖q‖ < 1 := by
    simp only [x, norm_mul, hea, one_mul, Complex.norm_exp]
    have : Real.exp z.re * ‖q‖ ≤ Real.exp ‖z‖ * ‖q‖ :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (Complex.re_le_norm z)) (norm_nonneg _)
    linarith [mul_comm (Real.exp ‖z‖) ‖q‖]
  have hy : ‖y‖ * ‖q‖ < 1 := by
    simp only [y, norm_mul, hena, one_mul, Complex.norm_exp]
    have : Real.exp (-z).re * ‖q‖ ≤ Real.exp ‖-z‖ * ‖q‖ :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (Complex.re_le_norm (-z))) (norm_nonneg _)
    linarith [mul_comm (Real.exp ‖-z‖) ‖q‖]
  have h1 : ‖(1 : ℂ)‖ * ‖q‖ < 1 := by simpa using hq
  have L1 := logsum q 1 h1 hq
  have Lx := logsum q x hx hq
  have Ly := logsum q y hy hq
  have hcoeff : coeff q 1 0 = ∑' v : ℕ × ℕ, (1 * q ^ (v.1 + 1)) ^ v.2 / v.2 := by
    simp [coeff, term]
  have hser1 : series q (Complex.exp a) z = ∑' v : ℕ × ℕ, (x * q ^ (v.1 + 1)) ^ v.2 / v.2 :=
    C1.tsum_eq
  have hser2 : series q (Complex.exp (-a)) (-z) =
      ∑' v : ℕ × ℕ, (y * q ^ (v.1 + 1)) ^ v.2 / v.2 := C2.tsum_eq
  have HS := ((L1.mul_left 2).sub Lx).sub Ly
  have HP := HS.cexp
  have HP' : HasProd (factor q (a + z))
      (Complex.exp (2 * coeff q 1 0 - series q (Complex.exp a) z -
        series q (Complex.exp (-a)) (-z))) := by
    rw [hcoeff, hser1, hser2]
    convert HP using 1
    funext m
    simp only [Function.comp]
    rw [expfac _ _ _ (one_sub_ne _ (small_norm 1 q h1 hq m))
      (one_sub_ne _ (small_norm x q hx hq m)) (one_sub_ne _ (small_norm y q hy hq m))]
    simp only [factor, x, y, Complex.exp_add, Complex.exp_neg, one_mul, neg_add]
  refine ⟨HP'.multipliable, ?_⟩
  unfold theta
  rw [HP'.tprod_eq]
