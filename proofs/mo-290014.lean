import OMAStatements.S_mo_290014
import Mathlib

open OMA.S_mo_290014

namespace OMA.P_mo_290014

def pad (b : Bool) (x : List Bool) : List Bool :=
  List.replicate (x.length ^ 3) b ++ x

def tag (g : List Bool → Bool) (b : Bool) (x : List Bool) : Bool :=
  if b then !g x else g x

theorem padHead (b : Bool) (x : List Bool) (hx : 1 ≤ x.length) :
    (pad b x).head? = some b := by
  have hp : 0 < x.length ^ 3 := by positivity
  cases hn : x.length ^ 3 with
  | zero => omega
  | succ n => simp [pad, hn, List.replicate_succ]

theorem padTail {a b : Bool} {x y : List Bool} (h : pad a x = pad b y) : x = y := by
  have hl := congrArg List.length h
  simp only [pad, List.length_append, List.length_replicate] at hl
  have hmono (m n : Nat) (hmn : m < n) : m ^ 3 + m < n ^ 3 + n :=
    Nat.add_lt_add_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_of_lt hmn) 3) hmn
  have he : x.length = y.length := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hx | hy
    · exact (Nat.ne_of_lt (hmono _ _ hx)) hl
    · exact (Nat.ne_of_lt (hmono _ _ hy)) hl.symm
  have hd := congrArg (List.drop (x.length ^ 3)) h
  unfold pad at hd
  rwa [List.drop_left' (List.length_replicate ..),
    List.drop_left' (by rw [List.length_replicate, he])] at hd

theorem padImage (g : List Bool → Bool) (b : Bool) (x : List Bool) (hx : 1 ≤ x.length) :
    milovanovF g (pad b x) = [tag g b x, tag g b x] ++ x := by
  classical
  cases b with
  | false =>
    have h : IsCubicPad false (pad false x) := ⟨x, hx, rfl⟩
    have hc : Classical.choose h = x := padTail (Classical.choose_spec h).2.symm
    cases hg : g x <;> simp [milovanovF, h, hc, tag, hg]
  | true =>
    have h : IsCubicPad true (pad true x) := ⟨x, hx, rfl⟩
    have hn : ¬ IsCubicPad false (pad true x) := by
      rintro ⟨y, hy, he⟩
      have hh := congrArg List.head? he
      change (pad true x).head? = (pad false y).head? at hh
      rw [padHead true x hx, padHead false y hy] at hh
      cases hh
    have hc : Classical.choose h = x := padTail (Classical.choose_spec h).2.symm
    cases hg : g x <;> simp [milovanovF, hn, h, hc, tag, hg]

theorem imageCases (g : List Bool → Bool) (z : List Bool) :
    (∃ b x, 1 ≤ x.length ∧ z = pad b x) ∨ milovanovF g z = [false, true] ++ z := by
  classical
  by_cases h0 : IsCubicPad false z
  · obtain ⟨x, hx, he⟩ := h0
    exact Or.inl ⟨false, x, hx, he⟩
  by_cases h1 : IsCubicPad true z
  · obtain ⟨x, hx, he⟩ := h1
    exact Or.inl ⟨true, x, hx, he⟩
  exact Or.inr (by simp [milovanovF, h0, h1])

theorem injective (g : List Bool → Bool) : Function.Injective (milovanovF g) := by
  intro z w h
  rcases imageCases g z with ⟨a, x, hx, rfl⟩ | hz
  · rw [padImage g a x hx] at h
    rcases imageCases g w with ⟨b, y, hy, rfl⟩ | hw
    · rw [padImage g b y hy] at h
      have he : x = y := by
        simpa using congrArg (List.drop 2) h
      subst y
      have ht := congrArg List.head? h
      have hab : a = b := by
        cases a <;> cases b <;> cases hg : g x <;> simp_all [tag]
      rw [hab]
    · rw [hw] at h
      simp at h
      exact Bool.noConfusion (h.1.symm.trans h.2.1)
  · rw [hz] at h
    rcases imageCases g w with ⟨b, y, hy, rfl⟩ | hw
    · rw [padImage g b y hy] at h
      simp at h
      exact Bool.noConfusion (h.1.symm.trans h.2.1)
    · rw [hw] at h
      exact List.append_cancel_left h

end OMA.P_mo_290014

open OMA.P_mo_290014

theorem OMA.solution : type_of% @OMA.S_mo_290014.main := by
  intro g
  refine ⟨injective g, ?_, ?_⟩
  · intro z
    rcases imageCases g z with ⟨b, x, hx, rfl⟩ | hz
    · rw [padImage g b x hx]
      have hl : x.length ≤ ([tag g b x, tag g b x] ++ x).length := by
        simp only [List.cons_append, List.nil_append, List.length_cons]
        omega
      simpa only [pad, List.length_append, List.length_replicate] using
        Nat.add_le_add (Nat.pow_le_pow_left hl 3) hl
    · rw [hz]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  · intro x hx
    have him : milovanovF g (pad (!g x) x) = [true, true] ++ x := by
      rw [padImage g _ x hx]
      cases hg : g x <;> simp [tag, hg]
    refine ⟨pad (!g x) x, ⟨him, padHead _ _ hx⟩, ?_⟩
    intro z hz
    exact injective g (hz.trans him.symm)
