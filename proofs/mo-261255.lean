import OMAStatements.S_mo_261255

open OMA.S_mo_261255

namespace OMA.P_mo_261255

open scoped BigOperators
open intervalIntegral

noncomputable def avg (f : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, f x

lemma avg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x + g x) = avg f + avg g :=
  integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

lemma avg_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x - g x) = avg f - avg g :=
  integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

lemma avg_mul (a : ℝ) (f : ℝ → ℝ) : avg (fun x => a * f x) = a * avg f :=
  integral_const_mul a f

lemma avg_const (a : ℝ) : avg (fun _ => a) = a := by simp [avg]

noncomputable def wave (n : ℤ) (x : ℝ) := Real.cos (2 * Real.pi * (n : ℝ) * x)

lemma wave_cont (n : ℤ) : Continuous (wave n) := by unfold wave; fun_prop

lemma wave_zero (x : ℝ) : wave 0 x = 1 := by simp [wave]

lemma avg_wave (n : ℤ) (hn : n ≠ 0) : avg (wave n) = 0 := by
  have hs : Real.sin (2 * Real.pi * (n : ℝ)) = 0 := by
    convert Real.sin_int_mul_pi (2 * n) using 2
    push_cast
    ring
  unfold avg wave
  rw [integral_comp_mul_left Real.cos (by exact mul_ne_zero (by positivity) (by exact_mod_cast hn)),
    integral_cos]
  simp [hs]

lemma product_cont (s : Finset ℕ) : Continuous (fourierProduct s) := by
  unfold fourierProduct
  exact continuous_finsetProd _ fun j _ => by fun_prop

lemma factor_sq (j : ℕ) (x : ℝ) :
    ‖1 + Complex.exp (((2 * Real.pi * (j : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      2 + 2 * wave (j : ℤ) x := by
  rw [add_comm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I]
  have hex := Complex.exp_ofReal_mul_I_re (2 * Real.pi * (j : ℝ) * x)
  push_cast at hex
  simp [wave, hex]
  ring

noncomputable def coeff (s : Finset ℕ) (n : ℤ) :=
  avg (fun x => fourierProduct s x ^ 2 * wave n x)

lemma coeff_insert {s : Finset ℕ} {j : ℕ} (hj : j ∉ s) (n : ℤ) :
    coeff (insert j s) n = 2 * coeff s n + coeff s ((j : ℤ) - n) + coeff s ((j : ℤ) + n) := by
  have hp := product_cont s
  have hpoint (x : ℝ) : fourierProduct (insert j s) x ^ 2 * wave n x =
      (2 * (fourierProduct s x ^ 2 * wave n x) +
        fourierProduct s x ^ 2 * wave ((j : ℤ) - n) x) +
        fourierProduct s x ^ 2 * wave ((j : ℤ) + n) x := by
    have hw : 2 * wave (j : ℤ) x * wave n x =
        wave ((j : ℤ) - n) x + wave ((j : ℤ) + n) x := by
      unfold wave
      rw [Real.two_mul_cos_mul_cos]
      push_cast
      congr 2 <;> ring
    simp only [fourierProduct, Finset.prod_insert hj] at *
    rw [mul_pow, factor_sq]
    linear_combination (∏ k ∈ s, ‖1 + Complex.exp
      (((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I)‖) ^ 2 * hw
  unfold coeff
  rw [show (fun x => fourierProduct (insert j s) x ^ 2 * wave n x) = _ from funext hpoint]
  have hc (k : ℤ) : Continuous (fun x => fourierProduct s x ^ 2 * wave k x) :=
    (hp.pow 2).mul (wave_cont k)
  have hscaled : Continuous (fun x => 2 * (fourierProduct s x ^ 2 * wave n x)) :=
    continuous_const.mul (hc n)
  have hleft : Continuous (fun x => 2 * (fourierProduct s x ^ 2 * wave n x) +
      fourierProduct s x ^ 2 * wave ((j : ℤ) - n) x) :=
    hscaled.add (hc _)
  rw [avg_add hleft (hc ((j : ℤ) + n)), avg_add hscaled (hc ((j : ℤ) - n)), avg_mul]

lemma coeff_nonneg (s : Finset ℕ) (n : ℤ) : 0 ≤ coeff s n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
      have he : coeff ∅ n = avg (wave n) := by simp [coeff, fourierProduct]
      rw [he]
      by_cases hn : n = 0
      · subst n
        rw [show wave 0 = fun _ => 1 from funext wave_zero, avg_const]
        norm_num
      · rw [avg_wave n hn]
  | @insert j t hj ih =>
      rw [coeff_insert hj]
      linarith [ih n, ih ((j : ℤ) - n), ih ((j : ℤ) + n)]

lemma moment {s : Finset ℕ} {j : ℕ} (hj : j ∈ s) :
    avg (fun x => fourierProduct s x ^ 2) ≤ 2 * coeff s (j : ℤ) := by
  classical
  rw [← Finset.insert_erase hj]
  have he : j ∉ s.erase j := Finset.notMem_erase j s
  have hz : avg (fun x => fourierProduct (insert j (s.erase j)) x ^ 2) =
      coeff (insert j (s.erase j)) 0 := by simp [coeff, wave_zero]
  rw [hz, coeff_insert he, coeff_insert he, sub_zero, add_zero, sub_self]
  linarith [coeff_nonneg (s.erase j) (↑j + ↑j), coeff_nonneg (s.erase j) j]

lemma gap {s : Finset ℕ} {j : ℕ} (hj : j ∈ s) (hj0 : 0 < j)
    (a : ℝ) (ha : 0 < a)
    (h₂ : avg (fun x => fourierProduct s x ^ 2) ≤ a ^ 2)
    (h₁ : (1 - 1 / 100 : ℝ) * a ≤ avg (fourierProduct s)) : False := by
  let f := fourierProduct s
  let c := wave (j : ℤ)
  let q := fun u : ℝ => u ^ 2 - (2 * a) * u + a ^ 2
  have hf : Continuous f := product_cont s
  have hc : Continuous c := wave_cont _
  have hc0 : avg c = 0 := avg_wave _ (by exact_mod_cast (Nat.ne_of_gt hj0))
  have hq : Continuous (fun x => q (f x)) := by dsimp [q]; fun_prop
  have hqavg : avg (fun x => q (f x)) =
      avg (fun x => f x ^ 2) - (2 * a) * avg f + a ^ 2 := by
    unfold q
    rw [avg_add, avg_sub, avg_mul, avg_const] <;> fun_prop
  have hv : 0 ≤ avg (fun x => q (f x)) :=
    integral_nonneg_of_forall (by norm_num) (fun x => by
      dsimp [q]
      nlinarith [sq_nonneg (f x - a)])
  have hb := integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (0 : ℝ) ≤ 1)
    ((((hf.pow 2).sub continuous_const).mul hc).intervalIntegrable _ _)
    (((continuous_const.mul hq).add (continuous_const.mul ((hf.pow 2).add continuous_const))).intervalIntegrable _ _)
    (f := fun x => (f x ^ 2 - a ^ 2) * c x)
    (g := fun x => 8 * q (f x) + (1 / 16) * (f x ^ 2 + a ^ 2)) (by
      intro x _
      have hw : |c x| ≤ 1 := Real.abs_cos_le_one _
      have hm := mul_le_mul_of_nonneg_left hw (abs_nonneg (f x ^ 2 - a ^ 2))
      calc
        (f x ^ 2 - a ^ 2) * c x ≤ |f x ^ 2 - a ^ 2| := by
          exact (le_abs_self _).trans (by simpa [abs_mul] using hm)
        _ ≤ _ := by
          rw [abs_le]
          dsimp [q]
          constructor <;> nlinarith [sq_nonneg (16 * (f x - a) - (f x + a)),
            sq_nonneg (16 * (f x - a) + (f x + a)), sq_nonneg (f x - a)])
  change avg (fun x => (f x ^ 2 - a ^ 2) * c x) ≤
    avg (fun x => 8 * q (f x) + (1 / 16) * (f x ^ 2 + a ^ 2)) at hb
  have hfc : Continuous (fun x => f x ^ 2 * c x) := (hf.pow 2).mul hc
  have hac : Continuous (fun x => a ^ 2 * c x) := continuous_const.mul hc
  have hq' : Continuous (fun x => 8 * q (f x)) := continuous_const.mul hq
  have hfa : Continuous (fun x => f x ^ 2 + a ^ 2) := (hf.pow 2).add continuous_const
  have hfa' : Continuous (fun x => (1 / 16) * (f x ^ 2 + a ^ 2)) := continuous_const.mul hfa
  have hf₂ : Continuous (fun x => f x ^ 2) := hf.pow 2
  rw [show (fun x => (f x ^ 2 - a ^ 2) * c x) =
    (fun x => f x ^ 2 * c x - a ^ 2 * c x) from funext fun x => sub_mul ..,
    avg_sub hfc hac, avg_mul, hc0, mul_zero, sub_zero, avg_add hq' hfa', avg_mul, avg_mul,
    avg_add hf₂ (continuous_const (y := a ^ 2)), avg_const, hqavg] at hb
  change coeff s (j : ℤ) ≤ _ at hb
  have hm := moment hj
  change avg (fun x => f x ^ 2) ≤ 2 * coeff s (j : ℤ) at hm
  change avg (fun x => f x ^ 2) ≤ a ^ 2 at h₂
  change (1 - 1 / 100 : ℝ) * a ≤ avg f at h₁
  rw [hqavg] at hv
  have hmul := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 * a by positivity)
  nlinarith [sq_pos_of_pos ha]

end OMA.P_mo_261255

open OMA.P_mo_261255

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261255.main) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨δ, _, hδ, h⟩ := h 1 (by norm_num)
  obtain ⟨N, s, hN, hj, hs, h₂, h₁⟩ := h (1 / 100) (by norm_num) 4
  have hδ' : δ < 1 / 2 := hδ.trans_le (min_le_right _ _)
  have hn : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 4 ≤ N by omega)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hn
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at hlog
  have hd : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : 2 ≤ Real.log (N : ℝ) / Real.log 2 :=
    (le_div_iff₀ hd).2 (by simpa using hlog)
  have hcard : 1 ≤ s.card := by
    rw [hs]
    apply Nat.le_floor
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ 1 - δ by linarith) (show 0 ≤ _ from sub_nonneg.mpr hr)]
  obtain ⟨j, hjs⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have hpos : 0 < C * (2 : ℝ) ^ s.card := by positivity
  exact gap hjs (hj j hjs).1 _ (Real.sqrt_pos.2 hpos)
    (by rw [Real.sq_sqrt hpos.le]; exact h₂) h₁
