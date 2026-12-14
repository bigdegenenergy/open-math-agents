import OMAStatements.S_mo_472338
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

open OMA.S_mo_472338

namespace OMA.P_mo_472338

variable {P : ForcingPoset} (T : FSForcingTower P)

theorem bitDown {p q : P.Carrier} {n : Nat} (h : P.le q p) (b : Bool) :
    ForcesBit T p n b → ForcesBit T q n b := by
  cases b
  · exact T.down0 h
  · exact T.down1 h

theorem snoc {p q : P.Carrier} {s : List Bool} {b : Bool} (h : P.le q p)
    (hs : ForcesSeq T p s) (hb : ForcesBit T q s.length b) :
    ForcesSeq T q (s ++ [b]) := by
  intro i hi
  change ForcesBit T q i (s ++ [b])[i]
  by_cases hlt : i < s.length
  · rw [List.getElem_append_left hlt]
    exact bitDown T h _ (hs i hlt)
  · have he : i = s.length := by simp at hi; omega
    subst i
    simpa using hb

theorem decidePrefix (k m : Nat) (hm : m ≤ k) {p : P.Carrier} (hp : T.inStage k p) :
    ∃ q s, P.le q p ∧ T.inStage k q ∧ s.length = m ∧ ForcesSeq T q s := by
  induction m with
  | zero => exact ⟨p, [], P.le_refl p, hp, rfl, fun _ h => by simp at h⟩
  | succ m ih =>
    obtain ⟨r, s, hr, hrs, hl, hs⟩ := ih (by omega)
    obtain ⟨q, hq, hqs, hb⟩ := T.decide_in_stage (show m < k by omega) hrs
    rcases hb with h0 | h1
    · exact ⟨q, s ++ [false], P.le_trans hq hr, hqs, by simp [hl],
        snoc T hq hs (b := false) (hl.symm ▸ h0)⟩
    · exact ⟨q, s ++ [true], P.le_trans hq hr, hqs, by simp [hl],
        snoc T hq hs (b := true) (hl.symm ▸ h1)⟩

theorem splitBit {p : P.Carrier} {n : Nat} (hp : T.inStage n p) (b : Bool) :
    ∃ q, P.le q p ∧ T.inStage (n + 1) q ∧ ForcesBit T q n b := by
  cases b
  · exact T.split0 hp
  · exact T.split1 hp

theorem extend (u : List Bool) {s : List Bool} {p : P.Carrier}
    (hp : T.inStage s.length p) (hs : ForcesSeq T p s) :
    ∃ q, P.le q p ∧ ForcesSeq T q (s ++ u) := by
  induction u generalizing p s with
  | nil => exact ⟨p, P.le_refl p, by simpa using hs⟩
  | cons b u ih =>
    obtain ⟨r, hr, hrs, hb⟩ := splitBit T hp b
    obtain ⟨q, hq, hqs⟩ := ih (s := s ++ [b]) (by simpa using hrs) (snoc T hr hs hb)
    exact ⟨q, P.le_trans hq hr, by simpa [List.append_assoc] using hqs⟩

@[simp] theorem initLength (c : Nat → Bool) (n : Nat) : (initSeg c n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [initSeg, ih]

theorem initGet (c : Nat → Bool) (n i : Nat) (hi : i < (initSeg c n).length) :
    (initSeg c n)[i] = c i := by
  induction n with
  | zero => simp at hi
  | succ n ih =>
    simp only [initSeg] at hi ⊢
    by_cases h : i < (initSeg c n).length
    · rw [List.getElem_append_left h]
      exact ih h
    · have he : i = n := by simp at hi h; omega
      subst i
      simp

theorem bitUnique {G : P.Carrier → Prop} (hG : IsFilter P G) {n : Nat}
    {a b : Bool} {p q : P.Carrier} (hp : G p) (hq : G q)
    (ha : ForcesBit T p n a) (hb : ForcesBit T q n b) : a = b := by
  obtain ⟨r, _, hrp, hrq⟩ := hG.directed hp hq
  have ha' := bitDown T hrp a ha
  have hb' := bitDown T hrq b hb
  cases a <;> cases b
  · rfl
  · exact (T.disjoint n r ⟨ha', hb'⟩).elim
  · exact (T.disjoint n r ⟨hb', ha'⟩).elim
  · rfl

variable (Q : Nat → NontrivialForcingPoset)

abbrev ProdQ := fsProdPoset (fun n => (Q n).toForcingPoset)

def stageQ (k : Nat) (p : (ProdQ Q).Carrier) : Prop :=
  ∀ i, k ≤ i → p.val i = (Q i).top

theorem replaceQ {n k : Nat} {p : (ProdQ Q).Carrier} {v : (Q n).Carrier}
    (hn : n < k) (hp : stageQ Q k p) (hv : (Q n).le v (p.val n)) :
    ∃ q : (ProdQ Q).Carrier, (ProdQ Q).le q p ∧ stageQ Q k q ∧ q.val n = v := by
  have hs : ∀ i, k ≤ i → Function.update p.val n v i = (Q i).top := by
    intro i hi
    rw [Function.update_of_ne (show i ≠ n by omega)]
    exact hp i hi
  refine ⟨⟨Function.update p.val n v, ⟨k, hs⟩⟩, ?_, hs, Function.update_self n v p.val⟩
  intro i
  change (Q i).le (Function.update p.val n v i) (p.val i)
  by_cases h : i = n
  · subst i
    simpa using hv
  · rw [Function.update_of_ne h]
    exact (Q i).le_refl _

def productTower : FSForcingTower (ProdQ Q) where
  inStage := stageQ Q
  inStage_mono h hp i hi := hp i (Nat.le_trans h hi)
  finite_support p := p.supp_bound
  F0 n p := (Q n).le (p.val n) (Q n).witness0
  F1 n p := Incompat (Q n).toForcingPoset (p.val n) (Q n).witness0
  disjoint n p h := h.2 ⟨p.val n, (Q n).le_refl _, h.1⟩
  down0 h h0 := (Q _).le_trans (h _) h0
  down1 h h1 := fun ⟨r, hr, hw⟩ => h1 ⟨r, (Q _).le_trans hr (h _), hw⟩
  decide_in_stage := by
    classical
    intro n k p hn hp
    by_cases h : Compat (Q n).toForcingPoset (p.val n) (Q n).witness0
    · obtain ⟨v, hv, hw⟩ := h
      obtain ⟨q, hq, hqs, he⟩ := replaceQ Q hn hp hv
      exact ⟨q, hq, hqs, Or.inl (he.symm ▸ hw)⟩
    · exact ⟨p, (ProdQ Q).le_refl p, hp, Or.inr h⟩
  split0 := by
    intro n p hp
    have hv : (Q n).le (Q n).witness0 (p.val n) := by
      rw [hp n (Nat.le_refl n)]
      exact (Q n).le_top _
    obtain ⟨q, hq, hqs, he⟩ := replaceQ Q (Nat.lt_succ_self n)
      (fun i hi => hp i (by omega)) hv
    exact ⟨q, hq, hqs, he.symm ▸ (Q n).le_refl _⟩
  split1 := by
    intro n p hp
    have hv : (Q n).le (Q n).witness1 (p.val n) := by
      rw [hp n (Nat.le_refl n)]
      exact (Q n).le_top _
    obtain ⟨q, hq, hqs, he⟩ := replaceQ Q (Nat.lt_succ_self n)
      (fun i hi => hp i (by omega)) hv
    refine ⟨q, hq, hqs, fun ⟨r, hr, hw⟩ => (Q n).incompat_witnesses ⟨r, hw, ?_⟩⟩
    simpa only [he] using hr

theorem cofinalLt (S : IndexedFSSystem) {m n : Nat} (h : m < n) :
    S.lt (S.cofinal m) (S.cofinal n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : m = n
    · subst m
      exact S.cofinal_strict n
    · exact S.lt_trans (ih (by omega)) (S.cofinal_strict n)

end OMA.P_mo_472338

open OMA.P_mo_472338

theorem OMA.solution : type_of% @OMA.S_mo_472338.main := by
  classical
  refine ⟨?_, fun Q => ⟨productTower Q, fun _ _ => Iff.rfl⟩, ?_⟩
  · intro P T
    refine ⟨?_, ?_, ?_⟩
    · intro D hD p
      obtain ⟨k, hp⟩ := T.finite_support p
      obtain ⟨r, s, hr, hrs, hl, hs⟩ := decidePrefix T k k (Nat.le_refl k) hp
      obtain ⟨t, ⟨u, rfl⟩, ht⟩ := hD s
      obtain ⟨q, hq, hqs⟩ := extend T u (hl.symm ▸ hrs) hs
      exact ⟨q, P.le_trans hq hr, s ++ u, ht, hqs⟩
    · intro x p
      obtain ⟨n, hp⟩ := T.finite_support p
      obtain ⟨q, hq, _, hb⟩ := splitBit T hp (!x n)
      exact ⟨q, hq, n, hb⟩
    · intro G family hG hmeet hfamily
      have hex (n : Nat) : ∃ b : Bool, ∃ p, G p ∧ ForcesBit T p n b := by
        obtain ⟨p, hp, h0 | h1⟩ := hmeet n
        · exact ⟨false, p, hp, h0⟩
        · exact ⟨true, p, hp, h1⟩
      choose c hc using hex
      refine ⟨c, hc, ?_, ?_⟩
      · intro c' hc'
        funext n
        obtain ⟨p, hp, hb⟩ := hc' n
        obtain ⟨q, hq, ha⟩ := hc n
        exact bitUnique T hG hp hq hb ha
      · intro D hD
        obtain ⟨p, hp, s, hs, hps⟩ := hfamily D hD
        refine ⟨s.length, ?_⟩
        have he : s = initSeg c s.length := by
          apply List.ext_getElem (by simp)
          intro i hi hj
          rw [initGet c s.length i hj]
          obtain ⟨q, hq, hb⟩ := hc i
          exact bitUnique T hG hp hq (hps i hi) hb
        rwa [← he]
  · intro S
    refine ⟨{
      inStage := fun n => S.stage (S.cofinal n)
      inStage_mono := ?_
      finite_support := ?_
      F0 := S.stepF0
      F1 := S.stepF1
      disjoint := S.step_disjoint
      down0 := S.step_down0
      down1 := S.step_down1
      decide_in_stage := fun h => S.step_decide (cofinalLt S h)
      split0 := S.step_split0
      split1 := S.step_split1 }, rfl, rfl⟩
    · intro m n p h hp
      by_cases he : m = n
      · simpa [he] using hp
      · exact S.stage_mono (cofinalLt S (by omega)) hp
    · intro p
      obtain ⟨i, hi⟩ := S.finite_support p
      obtain ⟨n, hn⟩ := S.cofinal_unbounded i
      exact ⟨n, S.stage_mono hn hi⟩
