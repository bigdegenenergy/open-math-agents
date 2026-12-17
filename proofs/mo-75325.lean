import OMAStatements.S_mo_75325
import Mathlib.Tactic.Group

open OMA.S_mo_75325

theorem OMA.solution : type_of% @OMA.S_mo_75325.main := by
  intro G Q _ _ π hπ L hL0 hLinv hLmul
  let s : Q → G := fun q => Function.argminOn L {g | π g = q} (hπ q)
  have hs : ∀ a, π (s a) = a := fun a =>
    Function.argminOn_mem L {g | π g = a} (hπ a)
  have hmin : ∀ g, L (s (π g)) ≤ L g := fun g =>
    Function.argminOn_le L {x | π x = π g} (a := g) rfl
  have key : ∀ t : Q → G, (∀ a, π (t a) = a) → ∀ a, L (s a) ≤ L (t a) := by
    intro t ht a
    have := hmin (t a)
    rw [ht] at this
    exact this
  have key2 : ∀ t : Q → G, (∀ a, π (t a) = a) → (∀ g, L (t (π g)) ≤ L g) →
      ∀ a, L (t a) ≤ L (s a) := by
    intro t ht htm a
    have := htm (s a)
    rw [hs] at this
    exact this
  have hinvq : ∀ q, L (s q⁻¹) = L (s q) := by
    intro q
    apply le_antisymm
    · have := hmin (s q)⁻¹
      rw [map_inv, hs, hLinv] at this
      exact this
    · have := hmin (s q⁻¹)⁻¹
      rw [map_inv, hs, inv_inv, hLinv] at this
      exact this
  refine ⟨s, hs, hmin, ?_, ?_, ?_, ?_, ?_⟩
  · intro R hR
    constructor
    · intro a b
      constructor
      · rintro ⟨x, y, hx, hy, hxy⟩
        refine ⟨(x * (s a)⁻¹)⁻¹ * (y * (s b)⁻¹), ?_, ?_⟩
        · simp [hx, hy, hs]
        · have h := (hR (x * (s a)⁻¹)⁻¹ (by simp [hx, hs]) x y).mpr hxy
          have e1 : (x * (s a)⁻¹)⁻¹ * x = s a := by group
          have e2 : (x * (s a)⁻¹)⁻¹ * y = (x * (s a)⁻¹)⁻¹ * (y * (s b)⁻¹) * s b := by group
          rw [e1, e2] at h
          exact h
      · rintro ⟨k, hk1, hk2⟩
        exact ⟨s a, k * s b, hs a, by simp [hk1, hs], hk2⟩
    · intro a b u v hu hv
      have h := hR u⁻¹ (by simp [hu]) (u * s a) (v * s b)
      have e1 : u⁻¹ * (u * s a) = s a := by group
      have e2 : u⁻¹ * (v * s b) = u⁻¹ * v * s b := by group
      rw [e1, e2] at h
      show _ ↔ π (u⁻¹ * v) = 1 ∧ R (s a) (u⁻¹ * v * s b)
      simp only [map_mul, map_inv, hu, hv, inv_one, mul_one, true_and]
      exact h.symm
  · intro a b
    unfold lee
    rw [hL0]
    constructor
    · intro h
      have := hs (a⁻¹ * b)
      rw [h, map_one] at this
      exact inv_mul_eq_one.mp this.symm
    · intro h
      subst h
      rw [inv_mul_cancel]
      have := hmin 1
      rw [map_one] at this
      have h0 : L 1 = 0 := (hL0 1).mpr rfl
      rw [h0] at this
      exact (hL0 _).mp (Nat.le_zero.mp this)
  · intro a b
    unfold lee
    rw [← hinvq (a⁻¹ * b)]
    simp
  · intro a b c
    unfold lee
    calc L (s (a⁻¹ * c)) ≤ L (s (a⁻¹ * b) * s (b⁻¹ * c)) := by
          have := hmin (s (a⁻¹ * b) * s (b⁻¹ * c))
          rw [map_mul, hs, hs] at this
          have e : a⁻¹ * b * (b⁻¹ * c) = a⁻¹ * c := by group
          rw [e] at this
          exact this
      _ ≤ _ := hLmul _ _
  · intro t ht htm
    funext a b
    unfold lee
    exact le_antisymm (key2 t ht htm _) (key t ht _)
