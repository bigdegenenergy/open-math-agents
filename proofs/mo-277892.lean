import OMAStatements.S_mo_277892
import Mathlib

open OMA.S_mo_277892

namespace OMA.P_mo_277892

abbrev PX (m : ℤ) (i : ℕ) (k : ℤ) : Prop := i = 1 ∧ k ≤ m - 2

abbrev PXH (m : ℤ) (i : ℕ) (k : ℤ) : Prop := i = 0 ∧ k = m - 1

def ex (m : ℤ) : HyperplaneCohomSeq where
  HX i k := PLift (PX m i k) → ℤ
  HXH i k := PLift (PXH m i k) → ℤ
  addX _ _ := Pi.addCommGroup
  addXH _ _ := Pi.addCommGroup
  mulH i k :=
    { toFun := fun f h => f ⟨⟨h.down.1, by have := h.down.2; omega⟩⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  res i k :=
    { toFun := fun _ => 0
      map_zero' := rfl
      map_add' := fun _ _ => (add_zero _).symm }
  conn i k :=
    { toFun := fun f h => if h' : PXH m i k then f ⟨h'⟩ else 0
      map_zero' := by
        funext h
        split_ifs <;> rfl
      map_add' := by
        intro f g
        funext h
        split_ifs
        · rfl
        · exact (add_zero 0).symm }
  exact_X i k x := by
    constructor
    · intro _
      refine ⟨fun h => if h' : PX m i k then x ⟨h'⟩ else 0, ?_⟩
      funext h
      show (if h' : PX m i k then x ⟨h'⟩ else 0) = x h
      rw [dif_pos h.down]
    · intro _
      rfl
  exact_XH i k y := by
    constructor
    · intro hc
      refine ⟨fun _ => 0, ?_⟩
      funext h
      have h2 := congrFun hc ⟨⟨by have := h.down.1; omega, by have := h.down.2; omega⟩⟩
      have h3 : (if h' : PXH m i k then y ⟨h'⟩ else 0) = 0 := h2
      rw [dif_pos h.down] at h3
      exact h3.symm
    · rintro ⟨x, rfl⟩
      funext h
      show (if h' : PXH m i k then (0 : ℤ) else 0) = 0
      split_ifs <;> rfl
  exact_conn i k z := by
    constructor
    · intro hz
      refine ⟨fun h => z ⟨⟨by have := h.down.1; omega, by have := h.down.2; omega⟩⟩, ?_⟩
      funext h
      show (if h' : PXH m i k then z ⟨_⟩ else 0) = z h
      split_ifs with h'
      · rfl
      · have hk : PX m (i + 1) k := ⟨h.down.1, by
          have := h.down.1; have := h.down.2
          by_contra hc
          exact h' ⟨by omega, by omega⟩⟩
        have h2 := congrFun hz ⟨hk⟩
        exact h2.symm
    · rintro ⟨y, rfl⟩
      funext h
      show (if h' : PXH m i k then y ⟨h'⟩ else 0) = 0
      rw [dif_neg]
      intro h'
      have := h.down.2; have := h'.2
      omega

end OMA.P_mo_277892

open OMA.P_mo_277892 in
theorem OMA.solution : type_of% @OMA.S_mo_277892.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S m hX i hi y
    letI := S.addX
    letI := S.addXH
    have key : ∀ k, k = m - ((i + 1 : ℕ) : ℤ) → ∀ z : S.HX (i + 1) k, z = (S.addX (i + 1) k).zero := by
      intro k hk
      subst hk
      exact hX (i + 1) (by omega)
    have h1 : S.conn i (m - i) y = (S.addX (i + 1) (m - i - 1)).zero :=
      key _ (by push_cast; ring) _
    obtain ⟨x, hx⟩ := (S.exact_XH i (m - i) y).1 h1
    have hx0 : x = (S.addX i (m - i)).zero := hX i hi x
    subst hx0
    rw [← hx]
    exact map_zero (S.res i (m - i))
  · intro S m
    letI := S.addX
    letI := S.addXH
    constructor
    · intro hreg i hi
      refine ⟨?_, ?_⟩
      · intro x
        exact (S.exact_X i (m - 1 - i) x).1 (hreg i hi _)
      · rw [injective_iff_map_eq_zero]
        intro z hz
        obtain ⟨y, hy⟩ := (S.exact_conn i (m - 1 - i) z).1 hz
        rw [← hy, hreg i hi y]
        exact map_zero (S.conn i (m - 1 - i))
    · intro h i hi y
      obtain ⟨hs, hinj⟩ := h i hi
      have hc : S.conn i (m - 1 - i) y = 0 := by
        apply hinj
        rw [map_zero]
        exact (S.exact_conn i (m - 1 - i) _).2 ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := (S.exact_XH i (m - 1 - i) y).1 hc
      obtain ⟨w, rfl⟩ := hs x
      exact (S.exact_X i (m - 1 - i) _).2 ⟨w, rfl⟩
  · intro m
    refine ⟨ex m, ?_, ?_, ?_⟩
    · intro i hi x
      funext h
      exact absurd h.down (by omega)
    · intro hreg
      have h1 := hreg 1 le_rfl (fun _ => 1)
      have h2 := congrFun h1 ⟨⟨rfl, by push_cast; omega⟩⟩
      exact one_ne_zero h2
    · intro i hi x
      funext h
      exact absurd h.down.1 (by omega)
