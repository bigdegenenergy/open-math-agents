import OMAStatements.S_mo_258710

open OMA.S_mo_258710

namespace OMA.P_mo_258710

/-- Witnesses in subtypes supply a selector by projection. -/
def selectWitnesses : ChoiceOperator :=
  fun _ _ h => ⟨fun n => (h n).val, fun n => (h n).property⟩

theorem reciprocal_tail (n : ℕ) : CauchyTail reciprocal n n := by
  have nonneg (j : ℕ) : 0 ≤ reciprocal j := by
    unfold reciprocal
    positivity
  have bound (j : ℕ) (hj : n ≤ j) : reciprocal j ≤ reciprocal n := by
    unfold reciprocal
    apply one_div_le_one_div_of_le (by positivity)
    have hj' : (n : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
    exact add_le_add hj' le_rfl
  intro k m hk hm
  rw [abs_le]
  constructor
  · linarith [nonneg k, bound m hm]
  · linarith [nonneg m, bound k hk]

def reciprocalWitnesses (n : ℕ) : {N : ℕ // CauchyTail reciprocal n N} :=
  ⟨n, reciprocal_tail n⟩

theorem cauchyChoice (u : ℕ → ℚ) (h : ∀ n, ∃ N, CauchyTail u n N) :
    ∃ f : ℕ → ℕ, ∀ n, CauchyTail u n (f n) := by
  let p (n : ℕ) : {N : ℕ // CauchyTail u n N} :=
    ⟨Classical.choose (h n), Classical.choose_spec (h n)⟩
  exact ⟨(selectWitnesses ℕ (CauchyTail u) p).val,
    (selectWitnesses ℕ (CauchyTail u) p).property⟩

/-- The indicator of the halting predicate on codes run with input zero. -/
def HaltingBit (n : ℕ) (b : Bool) : Prop :=
  (b : Prop) ↔ (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom

theorem haltingBit_total (n : ℕ) : ∃ b, HaltingBit n b := by
  classical
  exact ⟨decide ((Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom), by
    simp [HaltingBit]⟩

theorem haltingBit_no_computable_selector (f : ℕ → Bool) (hf : ∀ n, HaltingBit n (f n)) :
    ¬Computable f := by
  intro h
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr ⟨_, h.comp Computable.encode, ?_⟩
  funext c
  exact propext (by simpa [HaltingBit] using (hf (Encodable.encode c)).symm)

/-- Advance through the supplied points until the test certifies positive distance. -/
def bishopIndex (test : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if test (bishopIndex test n) then bishopIndex test n else n + 1

theorem bishopIndex_le (test : ℕ → Bool) (n : ℕ) : bishopIndex test n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    unfold bishopIndex
    split
    · exact ih.trans (Nat.le_succ n)
    · exact Nat.le_refl (n + 1)

theorem bishopIndex_mono (test : ℕ → Bool) : Monotone (bishopIndex test) := by
  apply monotone_nat_of_le_succ
  intro n
  change bishopIndex test n ≤
    (if test (bishopIndex test n) then bishopIndex test n else n + 1)
  split
  · exact le_rfl
  · exact (bishopIndex_le test n).trans (Nat.le_succ n)

theorem bishopIndex_eq_of_false (test : ℕ → Bool) (n : ℕ)
    (h : test (bishopIndex test n) = false) : bishopIndex test n = n := by
  cases n with
  | zero => rfl
  | succ n =>
    cases ht : test (bishopIndex test n) with
    | false => simp [bishopIndex, ht]
    | true => simp [bishopIndex, ht] at h

theorem bishopIndex_stays (test : ℕ → Bool) {n m : ℕ} (hnm : n ≤ m)
    (h : test (bishopIndex test n) = true) : bishopIndex test m = bishopIndex test n := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m _ ih => simp [bishopIndex, ih, h]

def bishopPoints {X : Type} [MetricSpace X] {A : Set X} {x : X} {d : ℝ}
    (p : (n : ℕ) → {a : X // a ∈ A ∧ dist x a < d + scale n})
    (test : ℕ → Bool) (n : ℕ) : X :=
  (p (bishopIndex test n)).val

theorem scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

theorem scale_anti : Antitone scale := by
  intro n m hnm
  unfold scale
  apply one_div_le_one_div_of_le (by positivity)
  have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  exact add_le_add hnm' le_rfl

theorem bishopPoints_close {X : Type} [MetricSpace X] {A : Set X} {x : X} {d : ℝ}
    (p : (n : ℕ) → {a : X // a ∈ A ∧ dist x a < d + scale n})
    (test : ℕ → Bool) {n k : ℕ} (hkn : n ≤ k)
    (ht : test (bishopIndex test n) = false) (hd : d < scale n) :
    dist x (bishopPoints p test k) < 2 * scale n := by
  have hidx : n ≤ bishopIndex test k :=
    (bishopIndex_eq_of_false test n ht).symm.le.trans (bishopIndex_mono test hkn)
  exact ((p _).property.2.trans_le (add_le_add le_rfl (scale_anti hidx))).trans
    (by linarith)

theorem bishop_from_witnesses {X : Type} [MetricSpace X] (A : Set X) (x : X) (d : ℝ)
    (p : (n : ℕ) → {a : X // a ∈ A ∧ dist x a < d + scale n})
    (test : ℕ → Bool)
    (hpos : ∀ n, test n = true → 0 < d) (hsmall : ∀ n, test n = false → d < scale n) :
    BishopSequence A x d (bishopPoints p test) := by
  refine ⟨fun n => (p (bishopIndex test n)).property.1, ?_, ?_⟩
  · intro n k m hk hm
    cases ht : test (bishopIndex test n) with
    | true =>
      change dist (p (bishopIndex test k)).val (p (bishopIndex test m)).val ≤ 4 * scale n
      rw [bishopIndex_stays test hk ht, bishopIndex_stays test hm ht, dist_self]
      exact mul_nonneg (by norm_num) (scale_pos n).le
    | false =>
      have hd : d < scale n := by
        simpa only [bishopIndex_eq_of_false test n ht] using hsmall _ ht
      have hdist := dist_triangle (bishopPoints p test k) x (bishopPoints p test m)
      rw [dist_comm (bishopPoints p test k) x] at hdist
      linarith [bishopPoints_close p test hk ht hd, bishopPoints_close p test hm ht hd]
  · intro a ha hxa
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < dist x a / 4 by positivity)
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp ha (dist x a / 2) (by positivity)
    let N := max n m
    have hscale : scale N < dist x a / 4 :=
      (scale_anti (le_max_left n m)).trans_lt hn
    have hnear := hm N (le_max_right n m)
    cases ht : test (bishopIndex test N) with
    | true => exact hpos _ ht
    | false =>
      have hd : d < scale N := by
        simpa only [bishopIndex_eq_of_false test N ht] using hsmall _ ht
      have hdist := dist_triangle x (bishopPoints p test N) a
      linarith [bishopPoints_close p test (le_refl N) ht hd]

theorem bishop {X : Type} [MetricSpace X] (A : Set X) (x : X) (d : ℝ)
    (hc : IsComplete A) (h : LocatedDistance A x d) :
    ∃ a ∈ A, 0 < dist x a → 0 < d := by
  classical
  let p (n : ℕ) : {a : X // a ∈ A ∧ dist x a < d + scale n} :=
    ⟨Classical.choose (h.2 _ (scale_pos n)), Classical.choose_spec (h.2 _ (scale_pos n))⟩
  let test (n : ℕ) := decide (scale n / 2 < d)
  have hpos (n : ℕ) (hn : test n = true) : 0 < d :=
    lt_trans (half_pos (scale_pos n)) (of_decide_eq_true hn)
  have hsmall (n : ℕ) (hn : test n = false) : d < scale n :=
    (le_of_not_gt (of_decide_eq_false hn)).trans_lt (half_lt_self (scale_pos n))
  obtain ⟨hmem, hmod, hlim⟩ := bishop_from_witnesses A x d p test hpos hsmall
  have hs : CauchySeq (bishopPoints p test) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
    change scale n < ε / 4 at hn
    exact ⟨n, fun k hk m hm => (hmod n k m hk hm).trans_lt (by linarith)⟩
  obtain ⟨a, ha, hta⟩ := cauchySeq_tendsto_of_isComplete hc hmem hs
  exact ⟨a, ha, hlim a hta⟩

end OMA.P_mo_258710

open OMA.P_mo_258710 in
theorem OMA.solution : type_of% @OMA.S_mo_258710.main := by
  refine ⟨?_, ?_, ?_, ?_, bishop⟩
  · intro X P h
    exact ⟨fun n => Classical.choose (h n), fun n => Classical.choose_spec (h n)⟩
  · exact ⟨selectWitnesses, fun _ _ _ _ => rfl, cauchyChoice,
      reciprocalWitnesses, fun _ => rfl⟩
  · exact ⟨HaltingBit, haltingBit_total, haltingBit_no_computable_selector⟩
  · intro X inst A x d p test hpos hsmall
    exact ⟨bishopPoints p test, bishop_from_witnesses A x d p test hpos hsmall⟩
