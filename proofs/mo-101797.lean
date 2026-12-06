import OMAStatements.S_mo_101797

open OMA.S_mo_101797

namespace OMA.P_mo_101797

theorem key_even (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    (b : A) (t : B) (e : (A × A) ≃ B)
    (he : ∀ p : A × A, e p = algebraMap A B p.1 + t * algebraMap A B p.2)
    (ht : t ^ 2 = algebraMap A B b) (k : ℕ) (x y : A) :
    t ^ (2 * k) * e (x, y) = e (b ^ k * x, b ^ k * y) := by
  rw [he, he]
  simp only [map_mul, map_pow, ← ht]
  ring

theorem key_odd (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    (b : A) (t : B) (e : (A × A) ≃ B)
    (he : ∀ p : A × A, e p = algebraMap A B p.1 + t * algebraMap A B p.2)
    (ht : t ^ 2 = algebraMap A B b) (k : ℕ) (x y : A) :
    t ^ (2 * k + 1) * e (x, y) = e (b ^ (k + 1) * y, b ^ k * x) := by
  rw [he, he]
  simp only [map_mul, map_pow, ← ht]
  ring

end OMA.P_mo_101797

theorem OMA.solution : type_of% @OMA.S_mo_101797.main := by
  intro A B _ _ _ b t e he ht m c
  constructor
  · rintro ⟨a, ha⟩ i
    have hi := ha i
    obtain ⟨⟨p1, p2⟩, hp⟩ := e.surjective (a i)
    rw [← hp] at hi
    rcases Nat.even_or_odd' (i : ℕ) with ⟨k, hk | hk⟩
    · rw [hk, OMA.P_mo_101797.key_even A B b t e he ht] at hi
      have h3 := e.injective hi
      have h1 : (2 * k + 1) / 2 = k := by omega
      have h2 : 2 * k / 2 = k := by omega
      rw [hk, h1, h2, ← h3]
      exact ⟨⟨p1, rfl⟩, ⟨p2, rfl⟩⟩
    · rw [hk, OMA.P_mo_101797.key_odd A B b t e he ht] at hi
      have h3 := e.injective hi
      have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      rw [hk, h1, h2, ← h3]
      exact ⟨⟨p2, rfl⟩, ⟨p1, rfl⟩⟩
  · intro h
    have g1 : ∀ i : Fin (m + 1), ∃ x, (c i).1 = b ^ (((i : ℕ) + 1) / 2) * x := fun i => (h i).1
    have g2 : ∀ i : Fin (m + 1), ∃ y, (c i).2 = b ^ ((i : ℕ) / 2) * y := fun i => (h i).2
    choose x hx using g1
    choose y hy using g2
    refine ⟨fun i => if (i : ℕ) % 2 = 0 then e (x i, y i) else e (y i, x i), fun i => ?_⟩
    have hc : c i = (b ^ (((i : ℕ) + 1) / 2) * x i, b ^ ((i : ℕ) / 2) * y i) :=
      Prod.ext (hx i) (hy i)
    rcases Nat.even_or_odd' (i : ℕ) with ⟨k, hk | hk⟩
    · have h0 : (i : ℕ) % 2 = 0 := by omega
      have h1 : (2 * k + 1) / 2 = k := by omega
      have h2 : 2 * k / 2 = k := by omega
      dsimp only
      rw [if_pos h0, hc, hk, h1, h2, OMA.P_mo_101797.key_even A B b t e he ht]
    · have h0 : ¬ ((i : ℕ) % 2 = 0) := by omega
      have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      dsimp only
      rw [if_neg h0, hc, hk, h1, h2, OMA.P_mo_101797.key_odd A B b t e he ht]
