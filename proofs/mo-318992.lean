import OMAStatements.S_mo_318992

open OMA.S_mo_318992
open Finset ArithmeticFunction

namespace OMA.P_mo_318992

noncomputable def g : ArithmeticFunction ℝ :=
  ⟨fun n => (Real.sqrt (n : ℝ))⁻¹, by simp⟩

lemma g_mul (a b : ℕ) : g (a*b) = g a * g b := by
  change (Real.sqrt (↑(a*b) : ℝ))⁻¹ = _ 
  simp [g, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a), mul_inv, mul_comm]

lemma gm : g.IsMultiplicative := ⟨by simp [g], fun _ => g_mul _ _⟩

noncomputable def f : ArithmeticFunction ℝ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * (ArithmeticFunction.moebius : ArithmeticFunction ℝ).pmul g

lemma fm : f.IsMultiplicative :=
  isMultiplicative_zeta.natCast.mul (isMultiplicative_moebius.intCast.pmul gm)

lemma f_nonneg (n : ℕ) : 0 ≤ f n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [fm.map_one]
  | prime_pow p k hp hk =>
    cases k with
    | zero => simp [fm.map_one]
    | succ k =>
      rw [f, coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [pmul_apply, intCoe_apply, pow_zero, moebius_apply_one, Int.cast_one, gm.map_one, mul_one, pow_one]
      simp only [zero_add, pow_one]
      rw [moebius_apply_prime hp]
      simp only [Int.cast_neg, Int.cast_one, neg_one_mul]
      have hz : (∑ x ∈ range k, (ArithmeticFunction.moebius (p ^ (x + 1 + 1)) : ℝ) * g (p ^ (x + 1 + 1))) = 0 := by
        apply sum_eq_zero
        intro x hx
        rw [moebius_apply_prime_pow hp (by omega)]
        have hh : x + 1 + 1 ≠ 1 := by omega
        simp [hh]
      rw [hz]
      have h : 1 ≤ Real.sqrt (p : ℝ) := by
        simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ p by exact_mod_cast hp.one_lt.le)
      have hh : g p ≤ 1 := by
        change (Real.sqrt (p : ℝ))⁻¹ ≤ 1
        exact inv_le_one_of_one_le₀ h
      linarith
  | coprime a b ha hb hab ih₁ ih₂ =>
    rw [fm.map_mul_of_coprime hab]
    exact mul_nonneg ih₁ ih₂

lemma twist (a b : ArithmeticFunction ℝ) : (a*b).pmul g = a.pmul g * b.pmul g := by
  ext n
  simp only [pmul_apply, mul_apply, sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, g_mul]
  ring

lemma fg : f * g = (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
  have h : (ArithmeticFunction.moebius : ArithmeticFunction ℝ).pmul g * g = 1 := by
    conv_lhs => rhs; rw [← zeta_pmul g]
    rw [← twist, coe_moebius_mul_coe_zeta]
    ext n
    rcases eq_or_ne n 1 with rfl | hn
    · simp [gm.map_one]
    · simp [ArithmeticFunction.one_apply, hn]
  rw [f, mul_assoc, h, mul_one]

lemma gs (N : ℕ) : ∑ n ∈ Icc 1 N, g n ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show Icc 1 (n+1) = insert (n+1) (Icc 1 n) by ext i; simp; omega,
      sum_insert (by simp)]
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
    have ht := Real.sq_sqrt (show (0:ℝ) ≤ (n:ℝ)+1 by positivity)
    have hl := Real.sqrt_le_sqrt (show (n:ℝ) ≤ (n:ℝ)+1 by linarith)
    have hp : 0 < Real.sqrt ((n:ℝ)+1) := by positivity
    have hh : g (n+1) ≤ 2*(Real.sqrt ((n:ℝ)+1)-Real.sqrt n) := by
      change (Real.sqrt (↑(n+1):ℝ))⁻¹ ≤ _
      rw [Nat.cast_add, Nat.cast_one, inv_le_iff_one_le_mul₀ hp]
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hl)]
    push_cast at *
    linarith

lemma lower (N : ℕ) : (N:ℝ) ≤ 2 * Real.sqrt N * S N := by
  have hsum : (N:ℝ) = ∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2 := by
    simp only [← mul_apply, fg]
    have h : ∀ n ∈ Icc 1 N, (ArithmeticFunction.zeta : ArithmeticFunction ℝ) n = 1 := by
      intro n hn
      simp [zeta_apply_ne (by have := mem_Icc.mp hn; omega : n ≠ 0)]
    rw [sum_congr rfl h]
    simp
  nth_rw 1 [hsum]
  rw [sum_sigma']
  have hr : (∑ x ∈ (Icc 1 N).sigma (fun n => n.divisorsAntidiagonal), f x.2.1 * g x.2.2) =
      ∑ x ∈ (Icc 1 N).sigma (fun d => Icc 1 (N/d)), f x.1 * g x.2 := by
    apply sum_nbij (fun x : Σ _ : ℕ, ℕ × ℕ => (⟨x.2.1, x.2.2⟩ : Σ _ : ℕ, ℕ))
    · rintro ⟨n,a,b⟩ hx
      simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hx ⊢
      obtain ⟨⟨hn,hn'⟩,rfl,hne⟩ := hx
      have ha : 0 < a := Nat.pos_of_ne_zero (fun h => hne (by simp [h]))
      have hb : 0 < b := Nat.pos_of_ne_zero (fun h => hne (by simp [h]))
      exact ⟨⟨ha, le_trans (Nat.le_mul_of_pos_right _ hb) hn'⟩,hb,(Nat.le_div_iff_mul_le ha).2 (by simpa [mul_comm] using hn')⟩
    · rintro ⟨n,a,b⟩ hx ⟨m,c,d⟩ hy he
      simp only [mem_coe, mem_sigma, Nat.mem_divisorsAntidiagonal] at hx hy
      have he' : a = c ∧ b = d := by simpa using he
      obtain ⟨rfl,rfl⟩ := he'
      have : n = m := hx.2.1.symm.trans hy.2.1
      subst m
      rfl
    · rintro ⟨a,b⟩ hx
      simp only [mem_coe, mem_sigma, mem_Icc] at hx
      refine ⟨⟨a*b,a,b⟩, ?_, rfl⟩
      simp only [mem_coe, mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal]
      have hab : 0 < a*b := Nat.mul_pos hx.1.1 hx.2.1
      exact ⟨⟨hab, (by simpa [mul_comm] using (Nat.le_div_iff_mul_le hx.1.1).1 hx.2.2)⟩,True.intro,hab.ne'⟩
    · intros; rfl
  rw [hr, sum_sigma]
  simp_rw [← mul_sum]
  unfold S
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have hn : (↑(N/d):ℝ) * d ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
  have hb : Real.sqrt (N/d : ℕ) ≤ Real.sqrt N * g d := by
    change Real.sqrt (↑(N/d):ℝ) ≤ Real.sqrt N * (Real.sqrt (d:ℝ))⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hn
  have hf := f_nonneg d
  have hh : (∑ m ∈ d.divisors, (ArithmeticFunction.moebius m : ℝ) * (Real.sqrt ((d:ℝ)*m))⁻¹) = f d * g d := by
    rw [f, coe_zeta_mul_apply, sum_mul]
    apply sum_congr rfl
    intro m hm
    rw [pmul_apply, intCoe_apply]
    simp [g, Real.sqrt_mul (Nat.cast_nonneg d), mul_inv]
    ring
  rw [hh]
  calc
    _ ≤ f d * (2*Real.sqrt (N/d : ℕ)) := mul_le_mul_of_nonneg_left (gs _) hf
    _ ≤ f d * (2*(Real.sqrt N * g d)) := by gcongr
    _ = _ := by ring

end OMA.P_mo_318992

open OMA.P_mo_318992
open Filter Asymptotics

theorem OMA.solution : type_of% @OMA.S_mo_318992.main := by
  have h (N : ℕ) (hN : 1 ≤ N) : (1/2:ℝ) * Real.sqrt N ≤ S N := by
    have hp : 0 < Real.sqrt (N:ℝ) := by positivity
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ N by positivity)
    have h' := lower N
    apply (le_of_mul_le_mul_left _ hp)
    nlinarith
  refine ⟨⟨1/2, by norm_num, 1, h⟩, ?_⟩
  intro C
  have ho := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).comp_tendsto tendsto_natCast_atTop_atTop
  have he := ho.bound (show (0:ℝ) < 1/(4*(|C|+1)) by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.1 he
  refine ⟨max M 1, fun N hN => ?_⟩
  have h1 := h N (le_trans (le_max_right _ _) hN)
  have h2 := hM N (le_trans (le_max_left _ _) hN)
  simp only [Function.comp_apply, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h2
  have hp : 0 < Real.sqrt (N:ℝ) := by have := le_trans (le_max_right M 1) hN; positivity
  have hc : C * Real.log N ≤ |C| * |Real.log N| := le_trans (le_abs_self _) (by rw [abs_mul])
  have hz : 0 < 4*(|C|+1) := by positivity
  have h3 := (le_div_iff₀ hz).mp (by simpa [div_eq_mul_inv, one_mul, mul_comm] using h2 : |Real.log N| ≤ Real.sqrt N / (4*(|C|+1)))
  nlinarith [abs_nonneg (Real.log N)]
