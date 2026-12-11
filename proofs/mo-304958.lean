import OMAStatements.S_mo_304958

open OMA.S_mo_304958

namespace OMA.P_mo_304958

variable {D : Type*} [HeytingAlgebra D]

theorem cart_iff (T : D → D) :
    IsCartesianMonad T ↔ ∀ x, T x = x := by
  constructor
  · intro h x
    have h' := h.2.2.1 x ⊤ le_top
    simpa using h'.symm
  · intro h
    have he : T = id := funext h
    subst T
    refine ⟨⟨monotone_id, fun _ => le_rfl, fun _ => le_rfl⟩, ?_, ?_, ?_⟩
    · intro x y
      rfl
    · intro x y hxy
      exact (inf_eq_right.mpr hxy).symm
    · intro x y hxy
      exact (inf_eq_right.mpr hxy).symm

theorem projection (b : D) :
    InFa (fun x => b ⊓ x) ∧
    GeneratesPolyMonad (fun x => b ⊓ x) ∧
    GaloisConnection (fun x => b ⊓ x) (fun y => b ⇨ y) ∧
    (∀ x, (b ⇨ (b ⊓ x)) = polyFunctor b ⊤ x) := by
  have gc : GaloisConnection (fun x => b ⊓ x) (fun y => b ⇨ y) :=
    gc_inf_himp
  have he (x : D) : (b ⇨ (b ⊓ x)) = polyFunctor b ⊤ x := by
    simp [polyFunctor, himp_inf_distrib]
  refine ⟨⟨?_, ?_, ⟨_, gc⟩⟩, ⟨_, gc, b, ⊤, le_top, he⟩, gc, he⟩
  · intro x y
    simp [inf_assoc, inf_left_comm, inf_comm]
  · intro x y
    exact inf_sup_left b x y

end OMA.P_mo_304958

open OMA.P_mo_304958

theorem OMA.solution : type_of% @OMA.S_mo_304958.main := by
  intro D _
  refine ⟨?_, ?_, ?_, projection, ?_, ?_⟩
  · intro b a hba
    constructor
    · intro hm
      have ht := hm.2.1 ⊤
      exact top_unique (ht.trans inf_le_left)
    · rintro rfl
      refine ⟨?_, ?_, ?_⟩
      · intro x y hxy
        simpa [polyFunctor] using (himp_le_himp_left (c := b) hxy)
      · intro x
        simpa [polyFunctor] using (le_himp : x ≤ b ⇨ x)
      · intro x
        simp [polyFunctor]
  · intro f g hf gc
    refine ⟨⟨gc.monotone_u.comp gc.monotone_l, gc.le_u_l, ?_⟩, ?_⟩
    · intro x
      exact gc.monotone_u (gc.l_u_le (f x))
    · intro x y
      change g (f (x ⊓ y)) = g (f x) ⊓ g (f y)
      rw [hf]
      apply eq_of_forall_le_iff
      intro z
      rw [← gc z (f x ⊓ f y), le_inf_iff, gc z (f x), gc z (f y), le_inf_iff]
  · intro f g b gc
    constructor
    · constructor
      · intro h x y
        rw [gc y (f x), h x, polyFunctor, top_inf_eq, le_himp_iff]
      · intro h x
        apply eq_of_forall_le_iff
        intro y
        rw [← gc y (f x), h x y, polyFunctor, top_inf_eq, le_himp_iff]
    · constructor
      · intro h
        constructor
        · intro x
          apply le_antisymm
          · exact (h (x ⊓ b) x).2 le_rfl
          · exact gc.monotone_l inf_le_left
        · intro x y hx hy hxy
          have hh := (h y x).1 hxy
          rwa [inf_eq_left.mpr hx] at hh
      · rintro ⟨he, hr⟩ x y
        constructor
        · intro h
          have hh : f (y ⊓ b) ≤ f (x ⊓ b) := by
            rw [← he y, ← he x]
            exact h
          exact (hr _ _ inf_le_right inf_le_right hh).trans inf_le_left
        · intro h
          rw [he y]
          exact gc.monotone_l h
  · intro f g gc
    refine ⟨cart_iff _, ?_⟩
    constructor
    · intro h x y
      rw [gc x (f y), h y]
    · intro h x
      exact le_antisymm ((h _ _).1 (gc.l_u_le (f x))) (gc.le_u_l x)
  · rintro ⟨b, hb⟩
    refine ⟨fun x => b ⊓ x, (projection b).1, (projection b).2.1, ?_⟩
    intro g gc hc
    have h := (cart_iff _).1 hc b
    have ht : (⊤ : D) ≤ g (b ⊓ b) := by
      apply (gc ⊤ (b ⊓ b)).1
      simp
    change g (b ⊓ b) = b at h
    exact hb (top_unique (h ▸ ht))
