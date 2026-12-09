import OMAStatements.S_mo_332387

open OMA.S_mo_332387
open Polynomial Finset MeasureTheory Set Filter
open scoped BigOperators Topology

namespace OMA.P_mo_332387

def RD (D : ℂ → Prop) (f : ℂ → ℂ) : Prop :=
  ∃ p s : Polynomial ℂ, s ≠ 0 ∧ ∀ x, D x → s.eval x ≠ 0 →
    HasDerivAt (fun z => p.eval z / s.eval z) (f x) x

lemma rd_add {D : ℂ → Prop} {f g : ℂ → ℂ} (hf : RD D f) (hg : RD D g) :
    RD D (fun x => f x + g x) := by
  obtain ⟨p,s,hs,hp⟩ := hf
  obtain ⟨q,t,ht,hq⟩ := hg
  refine ⟨p*t+q*s,s*t,mul_ne_zero hs ht,fun x hx hst => ?_⟩
  rw [eval_mul] at hst
  have hsx := left_ne_zero_of_mul hst
  have htx := right_ne_zero_of_mul hst
  apply ((hp x hx hsx).add (hq x hx htx)).congr_of_eventuallyEq
  filter_upwards [((s.hasDerivAt x).continuousAt.eventually_ne hsx),
    ((t.hasDerivAt x).continuousAt.eventually_ne htx)] with z hz hw
  simp only [eval_add, eval_mul, Pi.add_apply]
  field_simp

lemma rd_sum {D : ℂ → Prop} {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i ∈ S, RD D (f i)) : RD D (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,1,by simp,by simp [hasDerivAt_const]⟩
  | insert i S hi ih =>
    simp only [sum_insert hi]
    exact rd_add (h i (by simp)) (ih fun j hj => h j (mem_insert_of_mem hj))

lemma rd_poly (D : ℂ → Prop) (q : Polynomial ℂ) : RD D q.eval := by
  have h : ∃ p : Polynomial ℂ, p.derivative = q := by
    induction q using Polynomial.induction_on' with
    | add a b ha hb =>
      obtain ⟨p,hp⟩ := ha
      obtain ⟨q,hq⟩ := hb
      exact ⟨p+q,by simp [hp,hq]⟩
    | monomial n a =>
      refine ⟨monomial (n+1) (a / ((n:ℂ)+1)), ?_⟩
      rw [derivative_monomial_succ, div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]
  obtain ⟨p,hp⟩ := h
  exact ⟨p,1,by simp,fun x _ _ => by simpa [hp] using p.hasDerivAt x⟩

lemma rd_pole (D : ℂ → Prop) (a c : ℂ) (n : ℕ) (h : ∀ x, D x → x ≠ a) :
    RD D (fun x => c * (x-a)⁻¹ ^ (n+2)) := by
  let k : ℂ := -c / ((n:ℂ)+1)
  refine ⟨C k,(X-C a)^(n+1),pow_ne_zero _ (X_sub_C_ne_zero a),fun x hx _ => ?_⟩
  have hx' := sub_ne_zero.mpr (h x hx)
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have HD := (hasDerivAt_const x k).div (((hasDerivAt_id x).sub_const a).pow (n+1))
    (pow_ne_zero _ hx')
  simp only [eval_C, eval_pow, eval_sub, eval_X]
  convert HD using 1
  all_goals try rfl
  all_goals simp [Nat.cast_add, Nat.add_sub_cancel, k, inv_pow, pow_succ] <;> field_simp <;> ring

set_option maxHeartbeats 1000000 in
lemma rational (P Q : Polynomial ℂ) (hQ : Q ≠ 0) :
    ∃ (p s : Polynomial ℂ) (n : ℕ) (c r : Fin n → ℂ), s ≠ 0 ∧
      (∀ i j : Fin n, i ≠ j → r i ≠ r j) ∧
      ∀ x : ℂ, Q.eval x ≠ 0 → s.eval x ≠ 0 → (∀ i : Fin n, x ≠ r i) →
        HasDerivAt (fun z : ℂ => p.eval z / s.eval z)
          (P.eval x / Q.eval x - ∑ i, c i / (x - r i)) x := by
  classical
  let S := Q.roots.toFinset
  let e := S.equivFin.symm
  let r : Fin S.card → ℂ := fun i => (e i).val
  have hr : Function.Injective r := fun i j hij => e.injective (Subtype.ext hij)
  let m : Fin S.card → ℕ := fun i => rootMultiplicity (r i) Q - 1
  have hm (i) : m i + 1 = rootMultiplicity (r i) Q := by
    apply Nat.sub_add_cancel
    apply Nat.one_le_of_lt
    apply (rootMultiplicity_pos hQ).2
    exact (mem_roots hQ).1 (Multiset.mem_toFinset.1 (e i).property)
  have hfac : Q = C Q.leadingCoeff * ∏ i, (X-C (r i))^(m i+1) := by
    simp_rw [hm]
    calc
      Q = C Q.leadingCoeff * ∏ a ∈ S, (X-C a)^rootMultiplicity a Q := by
        exact ((IsAlgClosed.splits Q).eq_prod_roots).trans (by rw [prod_multiset_root_eq_finset_root])
      _ = _ := by
        apply congrArg (C Q.leadingCoeff * ·)
        rw [← Finset.prod_coe_sort S]
        exact (e.prod_comp (fun a : S => (X-C a.val)^rootMultiplicity a.val Q)).symm
  let D := {x : ℂ // ∀ i, x ≠ r i}
  let K := D → ℂ
  letI : Algebra (Polynomial ℂ) K := (RingHom.pi fun x : D => evalRingHom x.val).toAlgebra
  let g : Fin S.card → Polynomial ℂ := fun i => X-C (r i)
  let gi : Fin S.card → K := fun i x => (x.val-r i)⁻¹
  have hgi : ∀ i ∈ (univ : Finset (Fin S.card)), gi i * algebraMap (Polynomial ℂ) K (g i) = 1 := by
    intro i _
    funext x
    change (x.val-r i)⁻¹ * (g i).eval x.val = 1
    simp [g, inv_mul_cancel₀ (sub_ne_zero.mpr (x.property i))]
  obtain ⟨q,b,hb,he⟩ := mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse
    (K := K) (s := univ) (P * C Q.leadingCoeff⁻¹)
    (g := g) (fun i _ => monic_X_sub_C (r i))
    (fun i _ j _ hij => pairwise_coprime_X_sub_C hr hij) (fun i => m i+1) hgi
  let c (i : Fin S.card) (j : Fin (m i+1)) := (b i j).coeff 0
  have hbC (i) (j) : b i j = C (c i j) := by
    apply degree_le_zero_iff.mp
    have hh := hb i (mem_univ i) j
    change (b i j).degree < (X-C (r i)).degree at hh
    rw [degree_X_sub_C] at hh
    exact Nat.WithBot.lt_one_iff_le_zero.mp hh
  have H (x : ℂ) (hx : ∀ i, x ≠ r i) :
      P.eval x / Q.eval x = q.eval x + ∑ i, ∑ j : Fin (m i+1), c i j * (x-r i)⁻¹ ^ (j.val+1) := by
    have hh := congrArg (Pi.evalRingHom (fun _ : D => ℂ) (⟨x,hx⟩ : D)) he
    simp only [map_mul, map_prod, map_pow, map_sum, map_add] at hh
    change P.eval x * (C Q.leadingCoeff⁻¹).eval x * (∏ i, (x-r i)⁻¹ ^ (m i+1)) =
      q.eval x + ∑ i, ∑ j : Fin (m i+1), (b i j).eval x * (x-r i)⁻¹ ^ (j.val+1) at hh
    simp_rw [hbC,eval_C] at hh
    rw [hfac,eval_mul,eval_C,eval_prod]
    simp only [eval_pow,eval_sub,eval_X,eval_C]
    rw [div_eq_mul_inv, mul_inv, ← Finset.prod_inv_distrib]
    simpa only [eval_mul,eval_C,inv_pow,mul_assoc] using hh
  have hrd : RD (fun x => ∀ i, x ≠ r i)
      (fun x => q.eval x + ∑ i, ∑ j : Fin (m i), c i j.succ * (x-r i)⁻¹ ^ (j.val+2)) :=
    rd_add (rd_poly _ q) (rd_sum _ _ fun i _ => rd_sum _ _ fun j _ =>
      rd_pole _ _ _ _ fun x hx => hx i)
  obtain ⟨p,s,hs,hps⟩ := hrd
  refine ⟨p,s,S.card,fun i => c i 0,r,hs,fun i j hij => hr.ne hij,fun x _ hsx hx => ?_⟩
  convert hps x hx hsx using 1
  rw [H x hx]
  simp_rw [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, zero_add, pow_one]
  rw [Finset.sum_add_distrib]
  simp_rw [div_eq_mul_inv]
  ring

lemma zsum : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

lemma inner (y : ℝ) (hy : y < 1) : mzvInner y = -Real.log (1-y) := by
  unfold mzvInner
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹) 1,
    sub_zero, integral_inv_of_pos (by linarith) (by norm_num)]
  simp [Real.log_inv, one_div]

lemma series (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
    (∑' n : ℕ, y ^ n / ((n:ℝ)+1)) = mzvInner y / y := by
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos hy.1]; exact hy.2)).div_const y
  rw [inner y hy.2, ← h.tsum_eq]
  apply tsum_congr
  intro n
  rw [pow_succ]
  field_simp [ne_of_gt hy.1]

lemma slice (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ y in a..b, mzvInner y / y) =
      ∑' n : ℕ, (b^(n+1)-a^(n+1)) / ((n:ℝ)+1)^2 := by
  let f (n : ℕ) (y : ℝ) := y^n / ((n:ℝ)+1)
  have hi (n : ℕ) : IntegrableOn (f n) (Ioo a b) := by
    exact (Continuous.continuousOn (by fun_prop : Continuous (f n))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hval (n : ℕ) : (∫ y in Ioo a b, f n y) =
      (b^(n+1)-a^(n+1)) / ((n:ℝ)+1)^2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
    dsimp [f]
    rw [intervalIntegral.integral_div, integral_pow]
    rw [div_div, pow_two]
  have hn (n : ℕ) : (∫ y in Ioo a b, ‖f n y‖) = (∫ y in Ioo a b, f n y) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    have hy0 := ha.trans hy.1.le
    exact Real.norm_of_nonneg (by dsimp [f]; positivity)
  have hs : Summable (fun n : ℕ => ∫ y in Ioo a b, ‖f n y‖) := by
    simp_rw [hn,hval]
    apply Summable.of_nonneg_of_le (fun n => div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hab _)) (by positivity)) _ zsum
    intro n
    gcongr
    have h₁ : b^(n+1) ≤ 1 := pow_le_one₀ (ha.trans hab) hb
    have h₂ : 0 ≤ a^(n+1) := by positivity
    linarith
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ y in Ioo a b, ∑' n, f n y := by
      exact setIntegral_congr_fun measurableSet_Ioo fun y hy => (series y ⟨ha.trans_lt hy.1,hy.2.trans_le hb⟩).symm
    _ = _ := by
      rw [← integral_tsum_of_summable_integral_norm hi hs]
      simp_rw [hval]

lemma mzv : mzvExample = zetaTwo := by
  unfold mzvExample zetaTwo
  rw [slice 0 (1/2) (by norm_num) (by norm_num) (by norm_num),
    slice (1/2) 1 (by norm_num) (by norm_num) (by norm_num)]
  have hs (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      Summable (fun n : ℕ => (b^(n+1)-a^(n+1))/((n:ℝ)+1)^2) := by
    apply Summable.of_nonneg_of_le (fun n => div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hab _)) (by positivity)) _ zsum
    intro n
    gcongr
    have h₁ : b^(n+1) ≤ 1 := pow_le_one₀ (ha.trans hab) hb
    have h₂ : 0 ≤ a^(n+1) := by positivity
    linarith
  rw [← (hs 0 (1/2) (by norm_num) (by norm_num) (by norm_num)).tsum_add
    (hs (1/2) 1 (by norm_num) (by norm_num) (by norm_num))]
  congr 1
  funext n
  simp only [zero_pow (Nat.succ_ne_zero n),one_pow,sub_zero]
  ring

end OMA.P_mo_332387

theorem OMA.solution : type_of% @OMA.S_mo_332387.main := by
  exact ⟨OMA.P_mo_332387.rational, OMA.P_mo_332387.zsum, OMA.P_mo_332387.mzv⟩
