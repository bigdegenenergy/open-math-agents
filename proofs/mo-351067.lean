import OMAStatements.S_mo_351067
import Mathlib.Tactic

open OMA.S_mo_351067

namespace OMA.P_mo_351067

theorem diff_triangle (a b c : Int) : (c - a).natAbs ≤ (b - a).natAbs + (c - b).natAbs := by
  have h := Int.natAbs_add_le (b - a) (c - b)
  rwa [show b - a + (c - b) = c - a by omega] at h

theorem diag_bounds {ms a b} (h : RSeq ms a b) :
    (b.writhe - a.writhe).natAbs ≤ countR1 ms ∧
    ((b.crossings : Int) - a.crossings).natAbs ≤ countR1 ms + 2 * countR2 ms := by
  induction h with
  | nil => simp [countR1, countR2]
  | @cons m ms a b c step _ ih =>
    have hw := diff_triangle a.writhe b.writhe c.writhe
    have hc := diff_triangle (a.crossings : Int) b.crossings c.crossings
    obtain ⟨hw', hc'⟩ := ih
    cases step <;> simp [DiagState.writhe, DiagState.crossings, countR1, countR2] at * <;> omega

theorem link_bounds {ms a b} (h : LinkSeq ms a b) :
    a.twiceLk = b.twiceLk ∧ a.mixed % 2 = b.mixed % 2 ∧
    ((b.mixed : Int) - a.mixed).natAbs ≤ 2 * countLinkR2 ms := by
  induction h with
  | nil => simp
  | @cons m ms a b c step _ ih =>
    have hc := diff_triangle (a.mixed : Int) b.mixed c.mixed
    obtain ⟨hl, hp, hb⟩ := ih
    cases step <;> simp [LinkState.twiceLk, LinkState.mixed, countLinkR2] at * <;> omega

def inv (a : BraidLetter) : BraidLetter := (a.1, !a.2)

@[simp] theorem inv_inv (a : BraidLetter) : inv (inv a) = a := by
  cases a
  simp [inv]

def push (a : BraidLetter) : BraidWord → BraidWord
  | [] => [a]
  | b :: w => if a = inv b then w else a :: b :: w

theorem red_cons (a : BraidLetter) (w : BraidWord) :
    freeRed (a :: w) = push a (freeRed w) := by
  cases a
  cases h : freeRed w with
  | nil => simp [freeRed, h, push]
  | cons b v => cases b; simp [freeRed, h, push, inv, Prod.mk.injEq]

def reduced : BraidWord → Prop
  | a :: b :: w => a ≠ inv b ∧ reduced (b :: w)
  | _ => True

theorem push_reduced (a : BraidLetter) {w : BraidWord} (h : reduced w) :
    reduced (push a w) := by
  cases w with
  | nil => trivial
  | cons b w =>
    by_cases hab : a = inv b
    · rw [push, if_pos hab]
      cases w with
      | nil => trivial
      | cons c v => exact h.2
    · rw [push, if_neg hab]
      exact ⟨hab, h⟩

theorem red_reduced (w : BraidWord) : reduced (freeRed w) := by
  induction w with
  | nil => trivial
  | cons a w ih => rw [red_cons]; exact push_reduced a ih

theorem push_cancel (a : BraidLetter) {w : BraidWord} (h : reduced w) :
    push a (push (inv a) w) = w := by
  cases w with
  | nil => simp [push]
  | cons b w =>
    by_cases hab : inv a = inv b
    · have e := congrArg inv hab
      simp only [inv_inv] at e
      subst b
      rw [push, if_pos rfl]
      cases w with
      | nil => rfl
      | cons c v => exact if_neg h.1
    · rw [push, if_neg hab]
      simp [push]

theorem red_pair (u v : BraidWord) (i : Nat) (b : Bool) :
    freeRed (u ++ (i, b) :: (i, !b) :: v) = freeRed (u ++ v) := by
  induction u with
  | nil =>
    simp only [List.nil_append, red_cons]
    exact push_cancel (i, b) (red_reduced v)
  | cons a u ih => simp only [List.cons_append, red_cons, ih]

theorem path_append {k a b} (h : R2Path k a b) {l c} (g : R2Path l b c) :
    R2Path (k + l) a c := by
  induction h with
  | nil => simpa using g
  | @cons n a b d s h ih =>
    simpa [Nat.add_right_comm] using R2Path.cons s (ih g)

theorem path_reverse {k a b} (h : R2Path k a b) : R2Path k b a := by
  induction h with
  | nil => exact R2Path.nil _
  | @cons k a b c s h ih =>
    have back : R2Step b a := by cases s with
      | add u v i s => exact R2Step.del u v i s
      | del u v i s => exact R2Step.add u v i s
    exact path_append ih (R2Path.cons back (R2Path.nil _))

theorem path_cons (x : BraidLetter) {k a b} (h : R2Path k a b) :
    R2Path k (x :: a) (x :: b) := by
  induction h with
  | nil => exact R2Path.nil _
  | cons step _ ih =>
    apply R2Path.cons _ ih
    cases step with
    | add u v i s => exact R2Step.add (x :: u) v i s
    | del u v i s => exact R2Step.del (x :: u) v i s

theorem reduce_path (w : BraidWord) :
    ∃ k, R2Path k w (freeRed w) ∧ 2 * k + (freeRed w).length = w.length := by
  induction w with
  | nil => exact ⟨0, R2Path.nil _, rfl⟩
  | cons a w ih =>
    obtain ⟨k, hp, hk⟩ := ih
    have hp' := path_cons a hp
    rw [red_cons]
    cases hr : freeRed w with
    | nil =>
      rw [hr] at hp' hk
      refine ⟨k, hp', ?_⟩
      simp [push] at hk ⊢
      omega
    | cons b v =>
      rw [hr] at hp' hk
      rw [push]
      split
      next hab =>
        subst a
        obtain ⟨i, s⟩ := b
        have step : R2Step (inv (i, s) :: (i, s) :: v) v := by
          simpa [inv] using R2Step.del [] v i (!s)
        refine ⟨k + 1, path_append hp' (R2Path.cons step (R2Path.nil _)), ?_⟩
        simp only [List.length_cons] at hk ⊢
        omega
      next _ =>
        refine ⟨k, hp', ?_⟩
        simp only [List.length_cons] at hk ⊢
        omega

theorem path_bounds {k a b} (h : R2Path k a b) :
    freeRed a = freeRed b ∧ ((b.length : Int) - a.length).natAbs ≤ 2 * k := by
  induction h with
  | nil => simp
  | @cons k a b c step _ ih =>
    have hc := diff_triangle (a.length : Int) b.length c.length
    obtain ⟨hr, hb⟩ := ih
    cases step <;> simp only [red_pair, List.length_append, List.length_cons] at * <;>
      exact ⟨hr, by omega⟩

theorem writhe_append (u v : BraidWord) :
    braidWrithe (u ++ v) = braidWrithe u + braidWrithe v := by
  induction u with
  | nil => simp [braidWrithe]
  | cons a u ih => obtain ⟨i, s⟩ := a; cases s <;> simp [braidWrithe, ih] <;> omega

theorem third_invariants {a b} (h : R3Path a b) :
    a.length = b.length ∧ braidWrithe a = braidWrithe b ∧ (IsPositive a ↔ IsPositive b) := by
  induction h with
  | nil => simp
  | @cons a b c step _ ih =>
    have local_inv : a.length = b.length ∧ braidWrithe a = braidWrithe b ∧
        (IsPositive a ↔ IsPositive b) := by
      cases step with
      | braid u v i s =>
        refine ⟨by simp, ?_, ?_⟩
        · cases s <;> simp [writhe_append, braidWrithe]
        · simp only [IsPositive, List.mem_append, List.mem_cons, or_assoc]
          constructor <;> intro h l hl <;> apply h l <;> tauto
      | comm u v i j s t _ =>
        refine ⟨by simp, ?_, ?_⟩
        · cases s <;> cases t <;> simp [writhe_append, braidWrithe] <;> omega
        · simp only [IsPositive, List.mem_append, List.mem_cons, or_assoc]
          constructor <;> intro h l hl <;> apply h l <;> tauto
    exact ⟨local_inv.1.trans ih.1, local_inv.2.1.trans ih.2.1, local_inv.2.2.trans ih.2.2⟩

end OMA.P_mo_351067

open OMA.P_mo_351067

theorem OMA.solution : type_of% @OMA.S_mo_351067.main := by
  refine ⟨?_, fun _ _ _ h => link_bounds h, ?_, fun _ _ h => third_invariants h⟩
  · intro ms a b h
    obtain ⟨hw, hc⟩ := diag_bounds h
    refine ⟨hw, hc, fun hz => ⟨?_, by simpa [hz] using hc⟩⟩
    omega
  · intro a b
    refine ⟨?_, fun _ h => path_bounds h⟩
    intro e
    obtain ⟨k, hk, lk⟩ := reduce_path a
    obtain ⟨l, hl, ll⟩ := reduce_path b
    rw [← e] at hl ll
    exact ⟨k + l, path_append hk (path_reverse hl), by omega⟩
