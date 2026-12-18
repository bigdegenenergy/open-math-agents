import OMAStatements.S_mo_140702
import Mathlib

namespace OMA.P_mo_140702

open MeasureTheory ProbabilityTheory Set unitInterval OMA.S_mo_140702
open scoped ENNReal

/-- Beta integral with natural exponents. -/
lemma beta (b : ℕ) : ∀ a : ℕ, ∫ p in (0 : ℝ)..1, p ^ a * (1 - p) ^ b =
    ((a.factorial * b.factorial : ℕ) : ℝ) / ((a + b + 1).factorial : ℕ) := by
  induction b with
  | zero =>
    intro a
    simp only [pow_zero, mul_one, integral_pow, one_pow, Nat.factorial_zero]
    have h : ((a + 0 + 1).factorial : ℝ) = (a + 1) * a.factorial := by
      rw [add_zero, Nat.factorial_succ]; push_cast; ring
    rw [h]
    have ha : (0 : ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
    rw [zero_pow (Nat.succ_ne_zero a)]
    field_simp
    all_goals norm_num
  | succ b ih =>
    intro a
    have e : ∀ p : ℝ, p ^ a * (1 - p) ^ (b + 1) =
        p ^ a * (1 - p) ^ b - p ^ (a + 1) * (1 - p) ^ b := by intro p; ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), ih a, ih (a + 1)]
    rw [show a + 1 + b + 1 = a + b + 1 + 1 by omega, show a + (b + 1) + 1 = a + b + 1 + 1 by omega,
      Nat.factorial_succ (a + b + 1), Nat.factorial_succ a, Nat.factorial_succ b]
    have h1 : (0 : ℝ) < (a + b + 1).factorial := by exact_mod_cast Nat.factorial_pos _
    push_cast
    field_simp
    ring

/-- The cylinder of sequences that first fall below `w` at position `n`. -/
def Cyl (w : ℕ → Bool) (n : ℕ) : Set (ℕ → Bool) :=
  {v | v n = false ∧ w n = true ∧ ∀ j < n, v j = w j}

lemma lex_eq (w : ℕ → Bool) : lexBelow w = ⋃ n, Cyl w n := by
  ext v
  simp only [lexBelow, Cyl, Set.mem_iUnion, Set.mem_ofPred_eq]

lemma cyl_disj (w : ℕ → Bool) : Pairwise (Function.onFun Disjoint (Cyl w)) := by
  intro n m hnm
  rw [Function.onFun, Set.disjoint_left]
  rintro v ⟨hn1, hn2, hn3⟩ ⟨hm1, hm2, hm3⟩
  rcases lt_or_gt_of_ne hnm with h | h
  · have := hm3 n h
    rw [hn1, hn2] at this
    exact Bool.false_ne_true this
  · have := hn3 m h
    rw [hm1, hm2] at this
    exact Bool.false_ne_true this

/-- The coordinate constraints of a cylinder. -/
def T (w : ℕ → Bool) (n : ℕ) (j : ℕ) : Set Bool := if j < n then {w j} else {false}

lemma cyl_pi (w : ℕ → Bool) (n : ℕ) (hw : w n = true) :
    Cyl w n = (↑(Finset.range (n + 1)) : Set ℕ).pi (T w n) := by
  ext v
  simp only [Cyl, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio, T]
  constructor
  · rintro ⟨h1, -, h3⟩ j hj
    split_ifs with h
    · exact Set.mem_singleton_iff.mpr (h3 j h)
    · have hjn : j = n := by omega
      subst hjn
      exact Set.mem_singleton_iff.mpr h1
  · intro h
    refine ⟨?_, hw, fun j hj => ?_⟩
    · have := h n (by omega)
      simpa using this
    · have := h j (by omega)
      simpa [hj] using this

lemma cyl_empty (w : ℕ → Bool) (n : ℕ) (hw : ¬ w n = true) : Cyl w n = ∅ := by
  ext v
  simp only [Cyl, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, h, -⟩
  exact hw h

lemma T_meas (w : ℕ → Bool) (n j : ℕ) : MeasurableSet (T w n j) := by
  unfold T
  split_ifs <;> exact measurableSet_singleton _

lemma cyl_meas (w : ℕ → Bool) (n : ℕ) : MeasurableSet (Cyl w n) := by
  by_cases hw : w n = true
  · rw [cyl_pi w n hw]
    exact MeasurableSet.pi (Finset.countable_toSet _) fun j _ => T_meas w n j
  · rw [cyl_empty w n hw]
    exact MeasurableSet.empty

lemma ber_true (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    bernoulliMeasure true false (projIcc 0 1 zero_le_one p) {true} = ENNReal.ofReal p := by
  have hq : ((projIcc (0 : ℝ) 1 zero_le_one p : unitInterval) : ℝ) = p := by
    rw [projIcc_of_mem _ hp]
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _)
    (Set.mem_singleton _) (by simp), ← ENNReal.ofReal_coe_nnreal, coe_toNNReal, hq]

lemma ber_false (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    bernoulliMeasure true false (projIcc 0 1 zero_le_one p) {false} = ENNReal.ofReal (1 - p) := by
  have hq : ((projIcc (0 : ℝ) 1 zero_le_one p : unitInterval) : ℝ) = p := by
    rw [projIcc_of_mem _ hp]
  rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _)
    (by simp) (Set.mem_singleton _), ← ENNReal.ofReal_coe_nnreal, coe_toNNReal, coe_symm_eq, hq]

lemma earlier_le (w : ℕ → Bool) (n : ℕ) : earlierOnes w n ≤ n :=
  (Finset.card_filter_le _ _).trans (Finset.card_range n).le

lemma cyl_measure (w : ℕ → Bool) (n : ℕ) (hw : w n = true) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    biasedDigits p (Cyl w n) = ENNReal.ofReal
      (p ^ earlierOnes w n * (1 - p) ^ (n - earlierOnes w n + 1)) := by
  unfold biasedDigits
  rw [cyl_pi w n hw, Measure.infinitePi_pi (fun _ : ℕ => bernoulliMeasure true false (projIcc 0 1 zero_le_one p))
    (fun j _ => T_meas w n j), Finset.prod_range_succ]
  have hlast : T w n n = {false} := by simp [T]
  rw [hlast, ber_false p hp]
  have hmid : ∀ j ∈ Finset.range n,
      bernoulliMeasure true false (projIcc 0 1 zero_le_one p) (T w n j) =
        if w j = true then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := by
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    simp only [T, hjn, if_true]
    by_cases hwj : w j = true
    · rw [hwj, if_pos rfl, ber_true p hp]
    · have hf : w j = false := by simpa using hwj
      rw [hf, if_neg (by simp), ber_false p hp]
  rw [Finset.prod_congr rfl hmid, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard := Finset.card_filter_add_card_filter_not
    (s := Finset.range n) (fun j => w j = true)
  rw [Finset.card_range] at hcard
  have hk : (Finset.filter (fun j => w j = true) (Finset.range n)).card = earlierOnes w n := rfl
  have hneg : (Finset.filter (fun j => ¬ w j = true) (Finset.range n)).card =
      n - earlierOnes w n := by omega
  rw [hk, hneg]
  have h0 : 0 ≤ p := hp.1
  have h1 : 0 ≤ 1 - p := by linarith [hp.2]
  rw [ENNReal.ofReal_mul (pow_nonneg h0 _), ENNReal.ofReal_pow h0, ENNReal.ofReal_pow h1, pow_succ]
  ring

/-- The summand as a function of the bias. -/
noncomputable def g (w : ℕ → Bool) (n : ℕ) (p : ℝ) : ℝ≥0∞ :=
  if w n = true then
    ENNReal.ofReal (p ^ earlierOnes w n * (1 - p) ^ (n - earlierOnes w n + 1)) else 0

lemma g_meas (w : ℕ → Bool) (n : ℕ) : Measurable (g w n) := by
  by_cases hw : w n = true
  · have e : g w n = fun p => ENNReal.ofReal
        (p ^ earlierOnes w n * (1 - p) ^ (n - earlierOnes w n + 1)) := funext fun p => if_pos hw
    rw [e]
    exact (by fun_prop : Continuous fun p : ℝ =>
      p ^ earlierOnes w n * (1 - p) ^ (n - earlierOnes w n + 1)).measurable.ennreal_ofReal
  · have e : g w n = fun _ => 0 := funext fun p => if_neg hw
    rw [e]
    exact measurable_const

lemma pointwise (w : ℕ → Bool) (p : ℝ) (hp : p ∈ Ioc (0 : ℝ) 1) :
    biasedDigits p (lexBelow w) = ∑' n, g w n p := by
  rw [lex_eq, measure_iUnion (cyl_disj w) (cyl_meas w)]
  congr 1
  funext n
  by_cases hw : w n = true
  · rw [cyl_measure w n hw p (Ioc_subset_Icc_self hp)]
    simp only [g, hw, if_true]
  · rw [cyl_empty w n hw, measure_empty]
    simp [g, hw]

lemma term (w : ℕ → Bool) (n : ℕ) :
    ∫⁻ p in Ioc (0 : ℝ) 1, ENNReal.ofReal
        (p ^ earlierOnes w n * (1 - p) ^ (n - earlierOnes w n + 1)) =
      ((↑(n + 2) : ℝ≥0∞) * ↑((n + 1).choose (earlierOnes w n)))⁻¹ := by
  set k := earlierOnes w n with hkdef
  have hk : k ≤ n := earlier_le w n
  have hcont : Continuous fun p : ℝ => p ^ k * (1 - p) ^ (n - k + 1) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun p hp => by
        simp only [Pi.zero_apply]
        exact mul_nonneg (pow_nonneg hp.1.le _) (pow_nonneg (by linarith [hp.2]) _))),
    ← intervalIntegral.integral_of_le zero_le_one, beta]
  have e1 : k + (n - k + 1) + 1 = n + 2 := by omega
  have hc := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + 1 by omega)
  have e2 : n + 1 - k = n - k + 1 := by omega
  rw [e2] at hc
  have hch : (0 : ℝ) < ((n + 1).choose k : ℕ) := by
    exact_mod_cast Nat.choose_pos (show k ≤ n + 1 by omega)
  have hreal : ((k.factorial * (n - k + 1).factorial : ℕ) : ℝ) / ((k + (n - k + 1) + 1).factorial : ℕ) =
      (((n + 2 : ℕ) : ℝ) * ((n + 1).choose k : ℕ))⁻¹ := by
    rw [e1, show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ (n + 1), ← hc]
    have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have hmf : (0 : ℝ) < (n - k + 1).factorial := by exact_mod_cast Nat.factorial_pos _
    push_cast
    field_simp
  rw [hreal, ENNReal.ofReal_inv_of_pos (mul_pos (by positivity) hch), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

end OMA.P_mo_140702

open OMA.P_mo_140702 in
theorem OMA.solution : type_of% @OMA.S_mo_140702.main := by
  intro w
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc (fun p hp => pointwise w p hp),
    MeasureTheory.lintegral_tsum (fun n => (g_meas w n).aemeasurable)]
  congr 1
  funext n
  by_cases hw : w n = true
  · simp only [hw, if_true, g]
    exact (term w n).symm
  · simp [hw, g]
