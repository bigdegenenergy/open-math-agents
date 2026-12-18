import OMAStatements.S_mo_504078
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

open OMA.S_mo_504078 Polynomial Finset

namespace OMA.P_mo_504078

variable {A : Type} [CommRing A] [Algebra ℚ A]

lemma sum_range (n : ℕ) (f : ℕ → A) :
    sumFin n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, sum_range_succ, ih]

noncomputable def scale (r : ℚ) (p : A[X]) : A[X] := C (algebraMap ℚ A r) * p

lemma scale_bound (r : ℚ) (p : A[X]) : (scale r p).natDegree ≤ p.natDegree :=
  natDegree_C_mul_le _ _

lemma scale_coeff (r : ℚ) (p : A[X]) (n : ℕ) :
    (scale r p).coeff n = r • p.coeff n := by rw [scale, coeff_C_mul, Algebra.smul_def]

def ev (q : ℚ) : A[X] →+* A := evalRingHom (algebraMap ℚ A q)

@[simp] lemma ev_scale (q r : ℚ) (p : A[X]) : ev q (scale r p) = r • ev q p := by
  change (C (algebraMap ℚ A r) * p).eval (algebraMap ℚ A q) = r • p.eval (algebraMap ℚ A q)
  rw [eval_mul, eval_C, Algebra.smul_def]

@[simp] lemma ev_monomial (q : ℚ) (i : ℕ) (a : A) :
    ev q (monomial i a) = q ^ i • a := by
  simp [ev, eval_monomial, Algebra.smul_def, mul_comm]

noncomputable def character (D : GRRDatum A) (m : ℕ) : A[X] :=
  ∑ i ∈ range (D.relDim + m + 1), monomial i ((1 / (fact i : ℚ)) • D.alpha m i)

lemma character_bound (D : GRRDatum A) (m : ℕ) :
    (character D m).natDegree ≤ D.relDim + m :=
  natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (mem_range.mp hi))

lemma character_top (D : GRRDatum A) (m : ℕ) :
    (character D m).coeff (D.relDim + m) =
      (1 / (fact (D.relDim + m) : ℚ)) • D.alpha m (D.relDim + m) := by
  change coeff (∑ i ∈ range (D.relDim + m + 1),
    monomial i ((1 / (fact i : ℚ)) • D.alpha m i)) _ = _
  rw [finsetSum_coeff, sum_eq_single_of_mem (D.relDim + m) (mem_range.mpr (Nat.lt_succ_self _))]
  · simp
  · intro i _ hi
    exact coeff_monomial_of_ne _ hi.symm

@[simp] lemma ev_character (D : GRRDatum A) (m : ℕ) (q : ℚ) :
    ev q (character D m) = chernChar D m q := by
  simp only [character, map_sum, ev_monomial, chernChar, sum_range, smul_smul, div_eq_mul_inv,
    one_mul]

noncomputable def cls (D : GRRDatum A) : ℕ → A[X]
  | 0 => 1
  | k + 1 => scale (1 / ((k + 1 : ℕ) : ℚ)) <|
    ∑ i ∈ range (k + 1), scale ((-1 : ℚ) ^ i)
      (cls D (k - i) * scale (fact (i + 1) : ℚ) (character D (i + 1)))
termination_by k => k
decreasing_by omega

lemma ev_cls (D : GRRDatum A) (q : ℚ) (k : ℕ) : ev q (cls D k) = chernClass D k q := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [cls, chernClass, map_one]
    | succ k =>
      simp only [cls, chernClass, ev_scale, map_sum, sum_range, map_mul, ev_character, powerSum]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [ih (k - i) (by omega)]

lemma degree_split (d k i : ℕ) (hi : i ≤ k) :
    (k - i) * (d + 1) + (i + 1) * (d + 1) = (k + 1) * (d + 1) := by
  rw [← Nat.add_mul, ← Nat.add_assoc, Nat.sub_add_cancel hi]

lemma cls_bound (D : GRRDatum A) (k : ℕ) : (cls D k).natDegree ≤ k * (D.relDim + 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [cls]
    | succ k =>
      rw [cls]
      refine (scale_bound _ _).trans (natDegree_sum_le_of_forall_le _ _ ?_)
      intro i hi
      have hik := Nat.lt_succ_iff.mp (mem_range.mp hi)
      refine (scale_bound _ _).trans ((natDegree_mul_le_of_le (ih (k - i) (by omega))
        ((scale_bound _ _).trans (character_bound D (i + 1)))).trans ?_)
      rw [← degree_split D.relDim k i hik]
      apply Nat.add_le_add_left
      nlinarith [Nat.zero_le (i * D.relDim)]

lemma fact_ne (n : ℕ) : (fact n : ℚ) ≠ 0 := by
  induction n with
  | zero => norm_num [fact]
  | succ n ih => rw [fact, Nat.cast_mul]; exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) ih

lemma cls_top (D : GRRDatum A) (hd : 0 < D.relDim) (k : ℕ) :
    (cls D k).coeff (k * (D.relDim + 1)) =
      (1 / (fact k : ℚ)) •
        ((1 / (fact (D.relDim + 1) : ℚ)) • D.alpha 1 (D.relDim + 1)) ^ k := by
  induction k with
  | zero => simp [cls, fact]
  | succ k ih =>
    rw [cls, scale_coeff, finsetSum_coeff,
      sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ k))]
    · simp only [pow_zero, one_smul, scale_coeff, Nat.sub_zero, Nat.zero_add, fact,
        Nat.cast_one, one_mul, scale, map_one]
      have hdeg : (k + 1) * (D.relDim + 1) = k * (D.relDim + 1) + (D.relDim + 1) := by
        rw [Nat.add_mul, one_mul]
      rw [hdeg, coeff_mul_add_eq_of_natDegree_le (cls_bound D k) (character_bound D 1),
        ih, character_top, smul_mul_assoc, smul_smul, ← pow_succ]
      congr 1
      push_cast
      field_simp [fact_ne k]
    · intro i hi hne
      apply coeff_eq_zero_of_natDegree_lt
      have hik := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hip := Nat.pos_of_ne_zero hne
      refine (scale_bound _ _).trans_lt ((natDegree_mul_le_of_le (cls_bound D (k - i))
        ((scale_bound _ _).trans (character_bound D (i + 1)))).trans_lt ?_)
      rw [← degree_split D.relDim k i hik]
      apply Nat.add_lt_add_left
      nlinarith [Nat.mul_pos hip hd]

lemma expansion (D : GRRDatum A) (k : ℕ) (q : ℚ) :
    chernClass D k q = evalPoly (cls D k).coeff (k * (D.relDim + 1)) q := by
  rw [← ev_cls D q k]
  conv_lhs => rw [as_sum_range' _ _ (Nat.lt_succ_of_le (cls_bound D k))]
  simp [evalPoly, sum_range]

end OMA.P_mo_504078

open OMA.P_mo_504078

theorem OMA.solution : type_of% @OMA.S_mo_504078.main := by
  refine ⟨fun A _ _ D k => ⟨(cls D k).coeff, expansion D k, fun hd => cls_top D hd k⟩, ?_, ?_⟩
  · intro A _ _ D q
    norm_num [chernClass, sumFin, powerSum, fact, smul_smul, smul_add, smul_neg, sub_eq_add_neg]
  · intro d k hd _
    let D : GRRDatum ℚ := ⟨d, fun _ _ => 1⟩
    refine ⟨D, rfl, (cls D k).coeff, expansion D k, ?_⟩
    rw [cls_top D hd]
    simp only [D, smul_eq_mul, mul_one]
    exact mul_ne_zero (div_ne_zero one_ne_zero (fact_ne k))
      (pow_ne_zero _ (div_ne_zero one_ne_zero (fact_ne (d + 1))))
