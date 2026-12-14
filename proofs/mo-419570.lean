import OMAStatements.S_mo_419570
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

open OMA.S_mo_419570 Filter
namespace OMA.P_mo_419570

def bit (X : Nat → Bool) (x : Nat) : Nat := if X x then 1 else 0

inductive Runs (X : Nat → Bool) : Option Nat → OracleProg → Nat → Nat → Prop
  | zero : Runs X none .zero x 0
  | succ : Runs X none .succ x (x + 1)
  | id : Runs X none .id x x
  | pair : Runs X none e x a → Runs X none f x b → Runs X none (.pair e f) x (Nat.pair a b)
  | fst : Runs X none e x p → Runs X none (.fst e) x (Nat.unpair p).1
  | snd : Runs X none e x p → Runs X none (.snd e) x (Nat.unpair p).2
  | condZero : Runs X none e x 0 → Runs X none f x y → Runs X none (.cond e f g) x y
  | condSucc : Runs X none e x (k + 1) → Runs X none g x y → Runs X none (.cond e f g) x y
  | comp : Runs X none f x a → Runs X none e a y → Runs X none (.comp e f) x y
  | recZero : Runs X none g a y → Runs X none (.primrec g h) (Nat.pair a 0) y
  | recSucc : Runs X none (.primrec g h) (Nat.pair a k) r →
      Runs X none h (Nat.pair a (Nat.pair k r)) y → Runs X none (.primrec g h) (Nat.pair a (k + 1)) y
  | query : Runs X none e x q → Runs X none (.query e) x (bit X q)
  | mu : Runs X (some 0) e x y → Runs X none (.mu e) x y
  | hit : Runs X none e (Nat.pair x n) 0 → Runs X (some n) e x n
  | next : Runs X none e (Nat.pair x n) (k + 1) → Runs X (some (n + 1)) e x y → Runs X (some n) e x y

def ev (s : Nat) (X : Nat → Bool) (i : Option Nat) (e : OracleProg) (x : Nat) :=
  match i with
  | none => eval s e X x
  | some n => evalMu s e X x n

theorem sound (X : Nat → Bool) (s : Nat) :
    ∀ i e x y, ev s X i e x = some y → Runs X i e x y := by
  induction s with
  | zero => intro i e x y h; cases i <;> simp [ev, eval, evalMu] at h
  | succ s ih =>
    intro i e x y h
    cases i with
    | some n =>
      simp only [ev, evalMu] at h
      split at h
      · contradiction
      · cases h
        exact .hit (ih none e _ 0 (by assumption))
      · exact .next (ih none e _ _ (by assumption)) (ih (some _) e x y h)
    | none =>
      cases e <;> simp only [ev, eval] at h
      case zero => cases h; exact .zero
      case id => cases h; exact .id
      case succ => cases h; exact .succ
      case pair e f =>
        split at h
        · cases h
          exact .pair (ih none e x _ (by assumption)) (ih none f x _ (by assumption))
        · contradiction
      case fst e =>
        split at h
        · cases h; exact .fst (ih none e x _ (by assumption))
        · contradiction
      case snd e =>
        split at h
        · cases h; exact .snd (ih none e x _ (by assumption))
        · contradiction
      case cond e f g =>
        split at h
        · contradiction
        · exact .condZero (ih none e x 0 (by assumption)) (ih none f x y h)
        · exact .condSucc (ih none e x _ (by assumption)) (ih none g x y h)
      case comp e f =>
        split at h
        · contradiction
        · exact .comp (ih none f x _ (by assumption)) (ih none e _ y h)
      case primrec g f =>
        generalize hp : Nat.unpair x = p at h
        obtain ⟨a, n⟩ := p
        have hx : Nat.pair a n = x := by simpa [hp] using Nat.pair_unpair x
        rw [← hx]
        cases n with
        | zero => exact .recZero (ih none g a y h)
        | succ k =>
          change (match eval s (.primrec g f) X (Nat.pair a k) with
            | none => none
            | some r => eval s f X (Nat.pair a (Nat.pair k r))) = some y at h
          split at h
          · contradiction
          · exact .recSucc (ih none (.primrec g f) _ _ (by assumption)) (ih none f _ y h)
      case query e =>
        split at h
        · contradiction
        · rename_i q hq
          have hy : bit X q = y := Option.some.inj h
          exact hy ▸ Runs.query (ih none e x q hq)
      case mu e => exact .mu (ih (some 0) e x y h)

theorem shift {P : Nat → Prop} (h : ∀ᶠ s in atTop, P (s + 1)) : ∀ᶠ s in atTop, P s := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp h
  apply eventually_atTop.mpr
  refine ⟨s + 1, ?_⟩
  intro t ht
  cases t with
  | zero => omega
  | succ t => exact hs t (by omega)

theorem later {X i e x y} (h : Runs X i e x y) : ∀ᶠ s in atTop, ev s X i e x = some y := by
  induction h <;> simp only [ev] at * <;> apply shift
  case zero | succ | id => exact Eventually.of_forall (by intro t; simp [eval])
  case pair | condZero | condSucc | comp | recSucc | next =>
    rename_i ha hb
    filter_upwards [ha, hb] with t h₁ h₂
    simp [eval, evalMu, Nat.unpair_pair, h₁, h₂]
  all_goals
    rename_i ha
    filter_upwards [ha] with t h₁
    simp [eval, evalMu, Nat.unpair_pair, h₁, bit]

theorem bounded {X i e x y} (h : Runs X i e x y) : ∃ s, ev s X i e x = some y := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp (later h)
  exact ⟨s, hs s le_rfl⟩

theorem unique (h : Runs X i e x y) (h' : Runs X i e x z) : y = z := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp ((later h).and (later h'))
  have ⟨ha, hb⟩ := hs s le_rfl
  exact Option.some.inj (ha.symm.trans hb)

def translate (b : OracleProg) : OracleProg → OracleProg
  | .pair e f => .pair (translate b e) (translate b f)
  | .fst e => .fst (translate b e)
  | .snd e => .snd (translate b e)
  | .cond e f g => .cond (translate b e) (translate b f) (translate b g)
  | .comp e f => .comp (translate b e) (translate b f)
  | .primrec e f => .primrec (translate b e) (translate b f)
  | .query e => .comp b (translate b e)
  | .mu e => .mu (translate b e)
  | .zero => .zero
  | .succ => .succ
  | .id => .id

theorem forward (hb : ∀ q, Runs A none b q (bit B q)) (h : Runs B i e x y) :
    Runs A i (translate b e) x y := by
  induction h <;> try simp only [translate]
  all_goals first
    | solve_by_elim [Runs.zero, Runs.succ, Runs.id, Runs.pair, Runs.fst, Runs.snd,
        Runs.condZero, Runs.condSucc, Runs.comp, Runs.recZero, Runs.recSucc, Runs.mu, Runs.hit, Runs.next]
    | exact Runs.comp (by assumption) (hb _)

theorem backward (hb : ∀ q, Runs A none b q (bit B q)) (h : Runs A i e x y) :
    ∀ p, translate b p = e → Runs B i p x y := by
  induction h
  case hit =>
    intro p hp
    exact .hit (by solve_by_elim)
  case next =>
    intro p hp
    exact .next (by solve_by_elim) (by solve_by_elim)
  all_goals
    intro p hp
    cases p <;> simp [translate] at hp
  case comp.query =>
    rename_i e f x a y hf he ihf ihe p
    obtain ⟨rfl, hf'⟩ := hp
    have hy := unique he (hb _)
    rw [hy]
    exact .query (ihf p hf')
  case recSucc.primrec =>
    rename_i ih₁ ih₂ g' h'
    obtain ⟨hg, hh⟩ := hp
    exact .recSucc (ih₁ (.primrec g' h') (by simp [translate, hg, hh])) (ih₂ h' hh)
  all_goals
    try subst_vars
    first
    | solve_by_elim [Runs.zero, Runs.succ, Runs.id, Runs.pair, Runs.fst, Runs.snd, Runs.condZero,
        Runs.condSucc, Runs.comp, Runs.recZero, Runs.recSucc, Runs.mu]
    | grind [Runs.zero, Runs.succ, Runs.id, Runs.pair, Runs.fst, Runs.snd, Runs.condZero,
        Runs.condSucc, Runs.comp, Runs.recZero, Runs.recSucc, Runs.mu]

theorem redIff : TuringRed B A ↔ ∃ b, ∀ x, Runs A none b x (bit B x) :=
  exists_congr fun _ => forall_congr' fun _ => ⟨fun ⟨s, hs⟩ => sound _ s _ _ _ _ hs, bounded⟩

theorem ceIff : CEIn C A ↔ ∃ e, ∀ x, C x = true ↔ ∃ y, Runs A none e x y := by
  simp only [CEIn]
  exact exists_congr fun e => forall_congr' fun x => iff_congr Iff.rfl
    ⟨fun ⟨s, y, h⟩ => ⟨y, sound _ s _ _ _ _ h⟩, fun ⟨y, h⟩ => let ⟨s, hs⟩ := bounded h; ⟨s, y, hs⟩⟩

theorem redRefl (A) : TuringRed A A := redIff.mpr ⟨.query .id, fun _ => .query .id⟩
theorem redEmpty (A) : TuringRed (fun _ => false) A := redIff.mpr ⟨.zero, fun _ => .zero⟩

theorem redTrans (hc : TuringRed C B) (hb : TuringRed B A) : TuringRed C A := by
  obtain ⟨c, hc⟩ := redIff.mp hc
  obtain ⟨b, hb⟩ := redIff.mp hb
  exact redIff.mpr ⟨translate b c, fun x => forward hb (hc x)⟩

theorem ceTrans (hc : CEIn C B) (hb : TuringRed B A) : CEIn C A := by
  obtain ⟨c, hc⟩ := ceIff.mp hc
  obtain ⟨b, hb⟩ := redIff.mp hb
  exact ceIff.mpr ⟨translate b c, fun x => (hc x).trans
    ⟨fun ⟨y, h⟩ => ⟨y, forward hb h⟩, fun ⟨y, h⟩ => ⟨y, backward hb h c rfl⟩⟩⟩

def joined (B C : Nat → Bool) (x : Nat) : Bool :=
  if (Nat.unpair x).1 = 0 then B (Nat.unpair x).2 else C (Nat.unpair x).2

theorem leftRed (B C) : TuringRed B (joined B C) := redIff.mpr
  ⟨.query (.pair .zero .id), fun x => by simpa [bit, joined, Nat.unpair_pair] using
    (Runs.query (X := joined B C) (Runs.pair Runs.zero (Runs.id (x := x))))⟩

theorem rightRed (B C) : TuringRed C (joined B C) := redIff.mpr
  ⟨.query (.pair (.comp .succ .zero) .id), fun x => by simpa [bit, joined, Nat.unpair_pair] using
    (Runs.query (X := joined B C) (Runs.pair (Runs.comp Runs.zero Runs.succ) (Runs.id (x := x))))⟩

theorem joinRed (hb : TuringRed B A) (hc : TuringRed C A) : TuringRed (joined B C) A := by
  obtain ⟨b, hb⟩ := redIff.mp hb
  obtain ⟨c, hc⟩ := redIff.mp hc
  refine redIff.mpr ⟨.cond (.fst .id) (.comp b (.snd .id)) (.comp c (.snd .id)), fun x => ?_⟩
  cases h : (Nat.unpair x).1 with
  | zero =>
    simpa [bit, joined, h] using
      (Runs.condZero (by simpa [h] using Runs.fst (X := A) (Runs.id (x := x)))
        (Runs.comp (Runs.snd Runs.id) (hb (Nat.unpair x).2)) :
          Runs A none (.cond (.fst .id) (.comp b (.snd .id)) (.comp c (.snd .id))) x (bit B (Nat.unpair x).2))
  | succ n =>
    simpa [bit, joined, h] using
      (Runs.condSucc (by simpa [h] using Runs.fst (X := A) (Runs.id (x := x)))
        (Runs.comp (Runs.snd Runs.id) (hc (Nat.unpair x).2)) :
          Runs A none (.cond (.fst .id) (.comp b (.snd .id)) (.comp c (.snd .id))) x (bit C (Nat.unpair x).2))

theorem diverges (s : Nat) (X) (x n : Nat) : evalMu s .succ X x n = none := by
  induction s generalizing n with
  | zero => simp [evalMu]
  | succ s ih =>
    rw [evalMu]
    split
    · rfl
    · rename_i h
      cases s <;> simp [eval] at h
    · exact ih _

theorem joinCE (h : CEIn C B) : CEIn (joined B C) B := by
  obtain ⟨c, hc⟩ := ceIff.mp h
  let p := OracleProg.cond (.fst .id)
    (.cond (.query (.snd .id)) (.mu .succ) .zero) (.comp c (.snd .id))
  refine ceIff.mpr ⟨p, fun x => ?_⟩
  have hf := Runs.fst (X := B) (Runs.id (x := x))
  have hs := Runs.snd (X := B) (Runs.id (x := x))
  have hq := Runs.query hs
  have hn : ∀ y, ¬ Runs B none (.mu .succ) x y := by
    intro y hy
    obtain ⟨s, hs⟩ := bounded hy
    cases s <;> simp [ev, eval, diverges] at hs
  cases ht : (Nat.unpair x).1 with
  | zero =>
    rw [show joined B C x = B (Nat.unpair x).2 by simp [joined, ht]]
    constructor
    · intro ht'
      exact ⟨0, .condZero (ht ▸ hf) (.condSucc (by simpa [bit, ht'] using hq) .zero)⟩
    · rintro ⟨y, hy⟩
      dsimp [p] at hy
      cases hy with
      | condZero _ h =>
        cases h with
        | condZero _ hd => exact (hn _ hd).elim
        | condSucc h _ =>
          have hu := unique h hq
          by_contra hh
          simp [bit, hh] at hu
      | condSucc h _ => have hu := unique h hf; omega
  | succ k =>
    rw [show joined B C x = C (Nat.unpair x).2 by simp [joined, ht], hc]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, .condSucc (ht ▸ hf) (.comp hs hy)⟩
    · rintro ⟨y, hy⟩
      dsimp [p] at hy
      cases hy with
      | condZero h _ => have hu := unique h hf; omega
      | condSucc _ h =>
        cases h with
        | comp h₁ h₂ => cases unique h₁ hs; exact ⟨y, h₂⟩

end OMA.P_mo_419570

open OMA.P_mo_419570 in
theorem OMA.solution : type_of% @OMA.S_mo_419570.main := by
  refine ⟨redRefl, fun _ _ _ => redTrans, ?_, ?_, ?_, ?_, ?_⟩
  · intro A
    constructor
    · intro h B C hb hc hce
      by_contra hcb
      exact h _ (joinRed hb hc) ⟨B, leftRed B C, fun hj => hcb (redTrans (rightRed B C) hj), joinCE hce⟩
    · intro h D hd ⟨B, hb, hn, he⟩
      exact hn (h B D (redTrans hb hd) hd he)
  · intro A D h hd E he
    exact h E (redTrans he hd)
  · intro A ha D hd ⟨X, _, hn, _⟩
    exact hn (redTrans (redTrans hd ha) (redEmpty X))
  · intro A E he hn hce h
    exact h E he ⟨_, redEmpty E, hn, hce⟩
  · intro A ⟨_, hm⟩ hn D hd ⟨X, hx, hdx, hce⟩
    rcases hm D hd with hc | hda
    · exact hdx (redTrans hc (redEmpty X))
    rcases hm X (redTrans hx hd) with hc | hxa
    · exact hn ⟨D, hda, hd, ceTrans hce hc⟩
    · exact hdx (redTrans hd hxa)
