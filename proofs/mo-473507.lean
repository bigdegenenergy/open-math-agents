import OMAStatements.S_mo_473507
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_473507

theorem OMA.solution : type_of% @OMA.S_mo_473507.main := by
  intro M M' C C' P P' _ _ _ _ _ _ u v w u' v' w' m c p
  intro huv hvw hwu huv' hvw' hwu' hu hv hw n hm hmn hc hcn
  have m_surj (k : ℕ) (hk : k ≤ n) : Function.Surjective (m k) := by
    rcases Nat.lt_or_eq_of_le hk with h | rfl
    · exact (hm k h).2
    · exact hmn
  have p_surj (k : ℕ) (hmk : Function.Surjective (m k))
      (hck : Function.Injective (c k))
      (hcs : Function.Surjective (c (k + 1))) : Function.Surjective (p k) := by
    intro y
    obtain ⟨a, ha⟩ := hmk (w' k y)
    have hua : u k a = 1 := by
      apply hck
      rw [map_one, hu, ha]
      exact (hwu' k _).2 ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := (hwu k a).1 hua
    have hy : w' k (y / p k x) = 1 := by
      rw [map_div, ← hw, hx, ha, div_eq_one]
    obtain ⟨b', hb'⟩ := (hvw' k _).1 hy
    obtain ⟨b, hb⟩ := hcs b'
    refine ⟨v k b * x, ?_⟩
    rw [map_mul, hv, hb, hb', div_mul_cancel]
  have p_inj (k : ℕ) (hk : k < n) : Function.Injective (p k) := by
    have kernel (x : P k) (hx : p k x = 1) : x = 1 := by
      have hwx : w k x = 1 := by
        apply (hm k hk).1
        rw [hw, hx, map_one, map_one]
      obtain ⟨b, hb⟩ := (hvw k _).1 hwx
      have hvb : v' k (c (k + 1) b) = 1 := by
        rw [← hv, hb, hx]
      obtain ⟨a', ha'⟩ := (huv' k _).1 hvb
      obtain ⟨a, ha⟩ := m_surj (k + 1) (Nat.succ_le_of_lt hk) a'
      have hub : u (k + 1) a = b := by
        apply (hc (k + 1) (Nat.succ_le_of_lt hk)).1
        rw [hu, ha, ha']
      rw [← hb]
      exact (huv k b).2 ⟨a, hub⟩
    intro x y hxy
    apply div_eq_one.mp
    apply kernel
    rw [map_div, hxy, div_eq_one]
  refine ⟨fun k hk => ⟨p_inj k hk, ?_⟩, p_surj n hmn (hc n (Nat.le_refl n)).1 hcn⟩
  exact p_surj k (hm k hk).2 (hc k (Nat.le_of_lt hk)).1
    (hc (k + 1) (Nat.succ_le_of_lt hk)).2
