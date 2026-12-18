import OMAStatements.S_mo_218868

open OMA.S_mo_218868

namespace OMA.P_mo_218868

private theorem termCode_injective : Function.Injective Term.code := by
  intro s
  induction s <;> intro t h <;> cases t <;> simp_all [Term.code] <;> aesop

private theorem formulaCode_injective : Function.Injective Formula.code := by
  intro p
  induction p <;> intro q h <;> cases q <;>
    simp_all [Formula.code, termCode_injective.eq_iff] <;> aesop

private theorem retained_pair (p : Formula) (a : ℕ) :
    retained (Nat.pair p.code a) ↔ p.holds a := by
  simp only [retained, Nat.unpair_pair, formulaCode_injective.eq_iff]
  exact ⟨fun ⟨q, h, hq⟩ => h ▸ hq, fun hp => ⟨p, rfl, hp⟩⟩

private def iterate (f g : ℕ → Part ℕ) (a n : ℕ) : Part ℕ :=
  n.rec (f a) fun i previous =>
    previous.bind fun v => g (Nat.pair a (Nat.pair i v))

private theorem extendBeta (c n y : ℕ) :
    ∃ e : ℕ, Nat.beta e (n + 1) = y ∧ ∀ i ≤ n, Nat.beta e i = Nat.beta c i := by
  let values := List.ofFn fun i : Fin (n + 2) =>
    if i.val = n + 1 then y else Nat.beta c i
  refine ⟨Nat.unbeta values, ?_, ?_⟩
  · let j : Fin values.length := ⟨n + 1, by simp [values]⟩
    calc
      Nat.beta (Nat.unbeta values) (n + 1) = values[j] := Nat.beta_unbeta_coe values j
      _ = y := by simp only [values, j, Fin.getElem_fin, List.getElem_ofFn, if_true]
  · intro i hi
    have hne : i ≠ n + 1 := by omega
    let j : Fin values.length := ⟨i, by rw [show values.length = n + 2 by simp [values]]; omega⟩
    calc
      Nat.beta (Nat.unbeta values) i = values[j] := Nat.beta_unbeta_coe values j
      _ = Nat.beta c i := by simp only [values, j, Fin.getElem_fin, List.getElem_ofFn, if_neg hne]

private theorem iterate_iff (f g : ℕ → Part ℕ) (a n b : ℕ) :
    b ∈ iterate f g a n ↔
      ∃ c : ℕ, Nat.beta c n = b ∧ Nat.beta c 0 ∈ f a ∧
        ∀ i < n, Nat.beta c (i + 1) ∈ g (Nat.pair a (Nat.pair i (Nat.beta c i))) := by
  constructor
  · induction n generalizing b with
    | zero =>
      intro hb
      let values := [b]
      have h : Nat.beta (Nat.unbeta values) 0 = b := by
        simpa [values] using Nat.beta_unbeta_coe values ⟨0, by simp [values]⟩
      exact ⟨Nat.unbeta values, h, h.symm ▸ hb, fun i hi => (Nat.not_lt_zero i hi).elim⟩
    | succ n ih =>
      intro hb
      obtain ⟨v, hv, hstep⟩ := Part.mem_bind_iff.mp hb
      obtain ⟨c, hc, hc0, hcs⟩ := ih v hv
      obtain ⟨e, he, heq⟩ := extendBeta c n b
      refine ⟨e, he, ?_, ?_⟩
      · rw [heq 0 (Nat.zero_le n)]
        exact hc0
      · intro i hi
        by_cases hin : i < n
        · rw [heq (i + 1) (by omega), heq i (by omega)]
          exact hcs i hin
        · have hieq : i = n := by omega
          subst i
          rw [he, heq n le_rfl, hc]
          exact hstep
  · rintro ⟨c, rfl, hc0, hcs⟩
    induction n with
    | zero => exact hc0
    | succ n ih =>
      apply Part.mem_bind_iff.mpr
      exact ⟨Nat.beta c n, ih (fun i hi => hcs i (by omega)), hcs n (by omega)⟩

private def Represents (p : Formula) (f : ℕ → Part ℕ) : Prop :=
  ∀ a b, p.holds (Nat.pair a b) ↔ b ∈ f a

private abbrev arg : Term := .input

private theorem arithmeticalGraph {f : ℕ → Part ℕ} (hf : Nat.Partrec f) :
    ∃ p, Represents p f := by
  induction hf with
  | zero =>
    refine ⟨.eq arg.right .zero, ?_⟩
    intro a b
    simp [Formula.holds, Term.value, pure, PFun.pure, Part.mem_some_iff]
  | succ =>
    refine ⟨.eq arg.right arg.left.succ, ?_⟩
    intro a b
    simp [Formula.holds, Term.value, Part.mem_some_iff, PFun.coe_val, Nat.succ_eq_add_one]
  | left =>
    refine ⟨.eq arg.right arg.left.left, ?_⟩
    intro a b
    simp [Formula.holds, Term.value, Part.mem_some_iff, PFun.coe_val]
  | right =>
    refine ⟨.eq arg.right arg.left.right, ?_⟩
    intro a b
    simp [Formula.holds, Term.value, Part.mem_some_iff, PFun.coe_val]
  | pair _ _ ihf ihg =>
    obtain ⟨p, hp⟩ := ihf
    obtain ⟨q, hq⟩ := ihg
    simp only [Represents] at hp hq
    refine ⟨.ex (.ex (.conj (.subst p (arg.left.left.left.pair arg.left.right))
      (.conj (.subst q (arg.left.left.left.pair arg.right))
        (.eq (arg.left.right.pair arg.right) arg.left.left.right)))), ?_⟩
    intro a b
    simp only [Formula.holds, Term.value, Nat.unpair_pair, hp, hq]
    simp only [Seq.seq, Functor.map, Part.mem_bind_iff, Part.mem_map_iff]
    aesop
  | @comp f g _ _ ihf ihg =>
    obtain ⟨p, hp⟩ := ihf
    obtain ⟨q, hq⟩ := ihg
    simp only [Represents] at hp hq
    refine ⟨.ex (.conj (.subst q (arg.left.left.pair arg.right))
      (.subst p (arg.right.pair arg.left.right))), ?_⟩
    intro a b
    change _ ↔ b ∈ (g a).bind f
    simp only [Formula.holds, Term.value, Nat.unpair_pair, hp, hq]
    exact (Part.mem_bind_iff (f := g a) (g := f) (b := b)).symm
  | prec _ _ ihf ihg =>
    obtain ⟨p, hp⟩ := ihf
    obtain ⟨q, hq⟩ := ihg
    simp only [Represents] at hp hq
    let a := arg.left.left.left
    let n := arg.left.left.right
    let b := arg.left.right
    let c := arg.right
    let i := arg.right
    let a' := arg.left.left.left.left
    let n' := arg.left.left.left.right
    let c' := arg.left.right
    let step : Formula := .subst q ((a'.pair (i.pair (c'.beta i))).pair (c'.beta i.succ))
    let steps : Formula := .all (.neg (.conj (.lt i n') (.neg step)))
    let start : Formula := .subst p (a.pair (c.beta .zero))
    refine ⟨.ex (.conj (.eq (c.beta n) b) (.conj start steps)), ?_⟩
    intro input output
    classical
    simpa [Formula.holds, Term.value, hp, hq, a, n, b, c, i, a', n', c', step, steps,
      start, Nat.unpaired, not_and, iterate] using
      (iterate_iff _ _ input.unpair.1 input.unpair.2 output).symm
  | @rfind f _ ih =>
    obtain ⟨p, hp⟩ := ih
    let nonzeroInput := (arg.left.left.left.pair arg.left.right).pair arg.right
    let nonzero : Formula := .ex (.conj (.subst p nonzeroInput) (.neg (.eq arg.right .zero)))
    refine ⟨.conj (.subst p (arg.pair .zero))
      (.all (.neg (.conj (.lt arg.right arg.left.right) (.neg nonzero)))), ?_⟩
    intro a b
    classical
    simp only [Represents] at hp
    let test : ℕ → Part Bool := fun n =>
      Part.map (fun m => decide (m = 0)) (f (Nat.pair a n))
    refine Iff.trans ?_ (Nat.mem_rfind (p := test) (n := b)).symm
    simp [Formula.holds, Term.value, hp, nonzeroInput, nonzero, test, not_and,
      Part.mem_map_iff]

private theorem retained_not_computable : ¬ ComputablePred retained := by
  classical
  intro h
  let evalZero : ℕ → Part ℕ := fun n =>
    Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0
  have hEval : Nat.Partrec evalZero := Partrec.nat_iff.mp <|
    Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) (Computable.const 0)
  obtain ⟨p, hp⟩ := arithmeticalGraph hEval
  simp only [Represents] at hp
  let q : Formula := .ex (.subst p arg)
  let index : Nat.Partrec.Code → ℕ := fun c => Nat.pair q.code (Encodable.encode c)
  have hPair : Computable₂ Nat.pair := Primrec₂.natPair.to_comp
  have hIndex : Computable index :=
    hPair.comp (Computable.const q.code) Computable.encode
  have hDec : Computable (fun c => decide (retained (index c))) := h.decide.comp hIndex
  refine ComputablePred.halting_problem 0 (hDec.computablePred.of_eq fun c => ?_)
  rw [show index c = Nat.pair q.code (Encodable.encode c) by rfl, retained_pair]
  simp [q, Formula.holds, Term.value, hp, evalZero, Part.dom_iff_mem]

private theorem digit_le_one (i : ℕ) : digit i ≤ 1 := by
  classical
  by_cases h : retained i <;> simp [digit, h]

private theorem length_succ (n : ℕ) :
    length (n + 1) = length n + (digit n : ℝ) / 4 ^ (n + 1) := by
  simp only [length, digitsValue, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  field_simp

private noncomputable def upper (n : ℕ) : ℝ :=
  length n + 1 / (3 * 4 ^ n)

private theorem length_mono : Monotone length :=
  monotone_nat_of_le_succ fun n => by
    rw [length_succ]
    exact le_add_of_nonneg_right (by positivity)

private theorem upper_antitone : Antitone upper :=
  antitone_nat_of_succ_le fun n => by
    have hd : (digit n : ℝ) ≤ 1 := by exact_mod_cast digit_le_one n
    have hd' := div_le_div_of_nonneg_right hd (show (0 : ℝ) ≤ 4 ^ (n + 1) by positivity)
    have heq : (1 : ℝ) / 4 ^ (n + 1) + 1 / (3 * 4 ^ (n + 1)) = 1 / (3 * 4 ^ n) := by
      rw [pow_succ]
      field_simp
      ring
    change length (n + 1) + 1 / (3 * 4 ^ (n + 1)) ≤ length n + 1 / (3 * 4 ^ n)
    rw [length_succ, ← heq]
    linarith

private theorem length_le_upper (m n : ℕ) : length m ≤ upper n := by
  have h (i : ℕ) : length i ≤ upper i := by
    unfold upper
    exact le_add_of_nonneg_right (by positivity)
  rcases le_total m n with hmn | hnm
  · exact (length_mono hmn).trans (h n)
  · exact (h m).trans (upper_antitone hnm)

private theorem lengths_bounded : BddAbove (Set.range length) :=
  ⟨upper 0, by rintro _ ⟨m, rfl⟩; exact length_le_upper m 0⟩

private theorem length_total_upper (n : ℕ) :
    length n ≤ totalLength ∧ totalLength ≤ upper n :=
  ⟨le_csSup lengths_bounded ⟨n, rfl⟩,
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨m, rfl⟩; exact length_le_upper m n)⟩

private theorem recover_digit (q : ℕ → ℕ)
    (hq : ∀ k, |(q k : ℝ) - (2 : ℝ) ^ k * totalLength| ≤ 1) (n : ℕ) :
    ((q (2 * (n + 2)) + 1) / 4) % 4 = digit n := by
  let k := 2 * (n + 2)
  let scale : ℝ := 4 ^ (n + 1)
  let p := digitsValue (n + 1)
  have hs : 0 < scale := by dsimp [scale]; positivity
  have hpow : (2 : ℝ) ^ k = 4 * scale := by
    dsimp [k, scale]
    rw [pow_mul, pow_succ (n := n + 1)]
    norm_num [mul_comm]
  obtain ⟨hlo, hhi⟩ := length_total_upper (n + 1)
  have hlo' : (p : ℝ) ≤ totalLength * scale := (div_le_iff₀ hs).mp hlo
  have hhi' : totalLength * scale ≤ (p : ℝ) + 1 / 3 := by
    apply (le_div_iff₀ hs).mp
    refine hhi.trans_eq ?_
    change (p : ℝ) / scale + 1 / (3 * scale) = ((p : ℝ) + 1 / 3) / scale
    field_simp
  have herr := abs_le.mp (hq k)
  rw [hpow] at herr
  have he₁ : 4 * p ≤ q k + 1 := by
    exact_mod_cast (show 4 * (p : ℝ) ≤ (q k : ℝ) + 1 by
      rw [mul_assoc] at herr
      linarith [herr.1])
  have he₂ : q k + 1 < 4 * p + 4 := by
    exact_mod_cast (show (q k : ℝ) + 1 < 4 * (p : ℝ) + 4 by
      rw [mul_assoc] at herr
      linarith [herr.2])
  have hdiv : (q k + 1) / 4 = p := by omega
  change ((q k + 1) / 4) % 4 = digit n
  rw [hdiv]
  have hd : digit n < 4 := (digit_le_one n).trans_lt (by omega)
  simp [p, digitsValue, Nat.add_mod, Nat.mod_eq_of_lt hd]

end OMA.P_mo_218868

open OMA.P_mo_218868

theorem OMA.solution : type_of% @OMA.S_mo_218868.main := by
  refine ⟨isLUB_csSup (Set.range_nonempty _) lengths_bounded, ?_⟩
  rintro ⟨q, hq, herror⟩
  apply retained_not_computable
  let k : ℕ → ℕ := fun n => 2 * (n + 2)
  have hk : Computable k :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
  have hAdd := Primrec.nat_add.to_comp.comp (hq.comp hk) (Computable.const 1)
  have hDiv := Primrec.nat_div.to_comp.comp hAdd (Computable.const 4)
  have hMod := Primrec.nat_mod.to_comp.comp hDiv (Computable.const 4)
  have hTest : ComputablePred (fun n : ℕ => ((q (k n) + 1) / 4) % 4 = 1) :=
    (Primrec.eq.decide.to_comp.comp hMod (Computable.const 1)).computablePred
  apply hTest.of_eq
  intro n
  rw [show k n = 2 * (n + 2) by rfl, recover_digit q herror n]
  classical
  by_cases h : retained n <;> simp [digit, h]
