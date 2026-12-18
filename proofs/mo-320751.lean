import OMAStatements.S_mo_320751
import Mathlib

open OMA.S_mo_320751

namespace OMA.P_mo_320751

variable {A O : Type*} (L : CritLDAlgebra A O)

theorem act_ge (x : A) (a : O) : L.le a (L.act x a) := by
  induction a using L.wf.induction with
  | h a ih =>
    rcases L.lt_trichotomy a (L.act x a) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have hh := L.act_strictMono x _ _ h
      rcases ih _ h with h' | h'
      · exact False.elim (L.lt_irrefl _ (L.lt_trans _ _ _ h' hh))
      · rw [← h'] at hh
        exact False.elim (L.lt_irrefl _ hh)

theorem drop (x y : A) (h : L.lt (L.crit y) (L.crit x)) :
    L.crit (L.op x y) = L.crit y :=
  (L.crit_op x y).trans (L.act_fix_lt x _ h)

theorem shift (x y : A) (h : L.lt (L.crit x) (L.crit y)) :
    L.crit (L.op (L.op y x) x) = L.act y (L.crit (L.op x x)) := by
  rw [L.crit_op (L.op y x) x, L.crit_op x x]
  simpa only [L.act_fix_lt y _ h] using L.act_op y x (L.crit x)

theorem const_eval {r : Nat} (j : Fin r → A) (i : Fin r) (k : Nat) :
    evalSeq L.op j (constSeq i k) = leftPow L.op (j i) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (List.replicate (k + 1) i).foldl (fun a t => L.op a (j t)) (j i) = _
    rw [List.replicate_succ', List.foldl_append]
    exact congrArg (fun a => L.op a (j i)) ih

theorem const_arrival {r : Nat} (j : Fin r → A) (i : Fin r) (k : Nat) :
    ArrivesAt L.op L.crit L.lt j (constSeq i k) (L.crit (leftPow L.op (j i) k)) ↔
      ∀ n < k, L.lt (L.crit (leftPow L.op (j i) n)) (L.crit (leftPow L.op (j i) k)) := by
  simp only [ArrivesAt, const_eval, true_and]
  change (∀ n, n < (List.replicate k i).length →
    L.lt (L.crit (evalSeq L.op j (i, (List.replicate k i).take n))) _) ↔ _
  simp only [List.length_replicate, List.take_replicate]
  constructor
  · intro h n hn
    have ht := h n hn
    rw [Nat.min_eq_left (Nat.le_of_lt hn)] at ht
    change L.lt (L.crit (evalSeq L.op j (constSeq i n))) _ at ht
    rwa [const_eval] at ht
  · intro h n hn
    rw [Nat.min_eq_left (Nat.le_of_lt hn)]
    change L.lt (L.crit (evalSeq L.op j (constSeq i n))) _
    rw [const_eval]
    exact h n hn

theorem ruler {r : Nat} (j : Fin r → A) (i : Fin r) :
    let p := leftPow L.op (j i)
    L.lt (L.crit (p 0)) (L.crit (p 1)) ∧
    L.lt (L.crit (p 1)) (L.crit (p 3)) ∧
    L.lt (L.crit (p 3)) (L.crit (p 7)) ∧
    L.crit (p 2) = L.crit (p 0) ∧
    L.crit (p 4) = L.crit (p 0) ∧
    L.crit (p 5) = L.crit (p 1) ∧
    L.crit (p 6) = L.crit (p 0) ∧
    ArrivesAt L.op L.crit L.lt j (constSeq i 0) (L.crit (p 0)) ∧
    ArrivesAt L.op L.crit L.lt j (constSeq i 1) (L.crit (p 1)) ∧
    ArrivesAt L.op L.crit L.lt j (constSeq i 3) (L.crit (p 3)) ∧
    ArrivesAt L.op L.crit L.lt j (constSeq i 7) (L.crit (p 7)) := by
  intro p
  have e1 : L.crit (p 1) = L.act (p 0) (L.crit (p 0)) := L.crit_op _ _
  have h01 : L.lt (L.crit (p 0)) (L.crit (p 1)) := e1.symm ▸ L.act_crit_gt (p 0)
  have e2 : L.crit (p 2) = L.crit (p 0) := drop L _ _ h01
  have e3 : L.crit (p 3) = L.act (p 1) (L.crit (p 1)) := shift L _ _ h01
  have h13 : L.lt (L.crit (p 1)) (L.crit (p 3)) := e3.symm ▸ L.act_crit_gt (p 1)
  have h03 := L.lt_trans _ _ _ h01 h13
  have e4 : L.crit (p 4) = L.crit (p 0) := drop L _ _ h03
  have a4 : L.act (p 4) (L.crit (p 0)) = L.crit (p 1) :=
    (L.crit_op (p 4) (p 0)).symm.trans ((shift L _ _ h03).trans (L.act_fix_lt _ _ h13))
  have e5 : L.crit (p 5) = L.crit (p 1) := (L.crit_op _ _).trans a4
  have h05 : L.lt (L.crit (p 0)) (L.crit (p 5)) := e5.symm ▸ h01
  have e6 : L.crit (p 6) = L.crit (p 0) := drop L _ _ h05
  have e7 : L.crit (p 7) = L.act (p 3) (L.crit (p 3)) := by
    calc
      _ = L.act (p 5) (L.crit (p 1)) := shift L _ _ h05
      _ = L.act (p 4) (L.crit (p 1)) := by
        have ht : L.act (p 5) (L.act (p 4) (L.crit (p 0))) =
          L.act (p 4) (L.act (p 0) (L.crit (p 0))) := L.act_op (p 4) (p 0) (L.crit (p 0))
        rwa [a4, ← e1] at ht
      _ = L.act (p 3) (L.act (p 0) (L.crit (p 1))) := by
        have ht : L.act (p 4) (L.act (p 3) (L.crit (p 1))) =
          L.act (p 3) (L.act (p 0) (L.crit (p 1))) := L.act_op (p 3) (p 0) (L.crit (p 1))
        rwa [L.act_fix_lt _ _ h13] at ht
      _ = _ := by
        congr 1
        have ht : L.act (p 1) (L.act (p 0) (L.crit (p 0))) =
          L.act (p 0) (L.act (p 0) (L.crit (p 0))) := L.act_op (p 0) (p 0) (L.crit (p 0))
        rw [← e1] at ht
        exact ht.symm.trans e3.symm
  have h37 : L.lt (L.crit (p 3)) (L.crit (p 7)) := e7.symm ▸ L.act_crit_gt (p 3)
  refine ⟨h01, h13, h37, e2, e4, e5, e6, ?_, ?_, ?_, ?_⟩
  all_goals
    apply (const_arrival L j i _).2
    intro n hn
    interval_cases n
    all_goals simp only [p, e2, e4, e5, e6] at *
    all_goals first
      | exact h01
      | exact h03
      | exact h13
      | exact h37
      | exact L.lt_trans _ _ _ h03 h37
      | exact L.lt_trans _ _ _ h13 h37

theorem one_unique (j : Fin 1 → A) : UniqueArrival L.op L.crit L.lt j := by
  have form (w : NonemptySeq 1) : w = constSeq 0 w.2.length := by
    exact Prod.ext (Subsingleton.elim _ _) (List.eq_replicate_length.mpr fun b _ => Subsingleton.elim b 0)
  intro a w v hw hv
  have order (w v : NonemptySeq 1)
      (hw : ArrivesAt L.op L.crit L.lt j w a) (hv : ArrivesAt L.op L.crit L.lt j v a) :
      ¬ w.2.length < v.2.length := by
    intro h
    have hp : prefixSeq v w.2.length = w := by
      conv_lhs => rw [form v]
      change (0, (List.replicate v.2.length (0 : Fin 1)).take w.2.length) = w
      rw [List.take_replicate, Nat.min_eq_left (Nat.le_of_lt h)]
      exact (form w).symm
    exact L.lt_irrefl _ (by simpa only [hp, hw.1] using hv.2 _ h)
  have hlen : w.2.length = v.2.length := by
    have := order w v hw hv
    have := order v w hv hw
    omega
  exact (form w).trans (hlen ▸ (form v).symm)

theorem only_length {r : Nat} (j : Fin r → A) (h : UniqueArrival L.op L.crit L.lt j)
    (i t : Fin r) {a : O} {m n : Nat} (hm : ArrivesAt L.op L.crit L.lt j (constSeq i m) a)
    (hn : ArrivesAt L.op L.crit L.lt j (constSeq t n) a) : m = n := by
  simpa only [constSeq, List.length_replicate] using
    congrArg (fun w : NonemptySeq r => w.2.length) (h a _ _ hm hn)

end OMA.P_mo_320751

open OMA.P_mo_320751

theorem OMA.solution : type_of% @OMA.S_mo_320751.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A O L x y z
    refine ⟨act_ge L x, ?_, drop L x y, ?_, ?_, shift L x y⟩
    · intro h
      rw [L.crit_op, ← h]
      exact L.act_crit_gt x
    · rw [L.crit_op]
      exact act_ge L x _
    · intro h
      rw [L.crit_op x _, L.crit_op y z, L.crit_op (L.op x y) z]
      simpa only [L.act_fix_lt x _ h] using (L.act_op x y (L.crit z)).symm
  · intro A O L j
    refine ⟨one_unique L j, ?_⟩
    obtain ⟨h01, h13, h37, e2, e4, e5, e6, a0, a1, a3, a7⟩ := ruler L j 0
    refine ⟨h01, h13, h37, e2, e4, e5, e6, a0, a1, a3, a7, ?_, ?_, ?_, ?_⟩
    · intro h
      exact (by decide : 2 ≠ 0)
        (only_length L j (one_unique L j) 0 0 (e2 ▸ h) a0)
    · intro h
      exact (by decide : 4 ≠ 0)
        (only_length L j (one_unique L j) 0 0 (e4 ▸ h) a0)
    · intro h
      exact (by decide : 5 ≠ 1)
        (only_length L j (one_unique L j) 0 0 (e5 ▸ h) a1)
    · intro h
      exact (by decide : 6 ≠ 0)
        (only_length L j (one_unique L j) 0 0 (e6 ▸ h) a0)
  · intro A O L r j h
    have single (i : Fin r) : ArrivesAt L.op L.crit L.lt j (i, []) (L.crit (j i)) :=
      ⟨rfl, fun _ hn => (Nat.not_lt_zero _ hn).elim⟩
    have isolate (q : Fin r) (w : NonemptySeq r)
        (hw : ArrivesAt L.op L.crit L.lt j w (L.crit (j q))) : w = (q, []) :=
      h _ _ _ hw (single q)
    refine ⟨?_, isolate, ?_, ?_⟩
    · intro p q hpq
      exact congrArg Prod.fst (isolate q (p, []) (hpq ▸ single p))
    · intro p q _
      obtain ⟨_, _, _, _, _, _, _, _, a1, a3, a7⟩ := ruler L j p
      refine ⟨?_, ?_, ?_⟩
      · intro he
        exact (by decide : 1 ≠ 0) (only_length L j h p q (he ▸ a1) (single q))
      · intro he
        exact (by decide : 3 ≠ 0) (only_length L j h p q (he ▸ a3) (single q))
      · intro he
        exact (by decide : 7 ≠ 0) (only_length L j h p q (he ▸ a7) (single q))
    · intro a mid last α ha
      let x := evalSeq L.op j (a, mid)
      have hx : L.lt (L.crit x) α := by
        simpa only [prefixSeq, List.take_left] using
          ha.2 mid.length (by simp)
      have he : L.crit (L.op x (j last)) = α := by
        simpa only [evalSeq, List.foldl_append, List.foldl_cons, List.foldl_nil, x] using ha.1
      refine ⟨?_, ?_⟩
      · rcases L.lt_trichotomy (L.crit x) (L.crit (j last)) with ht | ht | ht
        · exact Or.inl ht
        · exact Or.inr ht
        · exact False.elim (L.lt_irrefl _ ((he.symm.trans (drop L _ _ ht)) ▸ L.lt_trans _ _ _ ht hx))
      · rcases act_ge L x (L.crit (j last)) with ht | ht
        · simpa only [← L.crit_op, he] using ht
        · rw [← L.crit_op, he] at ht
          have hw := isolate last (a, mid ++ [last]) (ht.symm ▸ ha)
          have hlen := congrArg (fun w : NonemptySeq r => w.2.length) hw
          simp at hlen
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    let j : Fin 2 → Fin 4 := fun i => ⟨i.val, by omega⟩
    refine ⟨j, by decide +kernel, ?_⟩
    intro h
    have ha : ArrivesAt laver2Op laver2Crit (· < ·) j (0, [0]) 1 := by
      refine ⟨by decide +kernel, ?_⟩
      intro n hn
      change n < 1 at hn
      interval_cases n
      decide +kernel
    have hb : ArrivesAt laver2Op laver2Crit (· < ·) j (1, []) 1 :=
      ⟨by decide +kernel, fun _ hn => (Nat.not_lt_zero _ hn).elim⟩
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst (h 1 _ _ ha hb))
