import OMAStatements.S_mo_409505

open OMA.S_mo_409505

namespace OMA.P_mo_409505
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C]

def mk (t : C → C → C) (e : C)
    (h1 : ∀ {A B D E : C}, Nonempty (A ≅ B) → Nonempty (D ≅ E) → Nonempty (t A D ≅ t B E))
    (h2 : ∀ A B D : C, Nonempty (t (t A B) D ≅ t A (t B D)))
    (h3 : ∀ A : C, Nonempty (t e A ≅ A))
    (h4 : ∀ A B : C, Nonempty (t A B ≅ t B A)) : CommMonoid (Quotient (isoRel C)) where
  mul := Quotient.map₂ t (fun _ _ hAB _ _ hDE => h1 hAB hDE)
  one := cl e
  mul_assoc := by
    intro a b c
    induction a using Quotient.ind
    induction b using Quotient.ind
    induction c using Quotient.ind
    exact Quotient.sound (h2 _ _ _)
  one_mul := by
    intro a
    induction a using Quotient.ind
    exact Quotient.sound (h3 _)
  mul_one := by
    intro a
    induction a using Quotient.ind
    rename_i A
    exact Quotient.sound (Nonempty.map (fun f => f) ((h4 A e).elim fun f =>
      (h3 A).elim fun g => ⟨f.trans g⟩))
  mul_comm := by
    intro a b
    induction a using Quotient.ind
    induction b using Quotient.ind
    exact Quotient.sound (h4 _ _)

theorem cl_surj (q : Quotient (isoRel C)) : ∃ A : C, cl A = q := Quotient.exists_rep q

end OMA.P_mo_409505

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_409505.main := by
  intro C _ t e h1 h2 h3 h4
  letI inst : CommMonoid (Quotient (isoRel C)) := OMA.P_mo_409505.mk t e h1 h2 h3 h4
  refine ⟨inst, ?_⟩
  intro unitObj factor
  have hmul : ∀ A B : C, cl A * cl B = cl (t A B) := fun _ _ => rfl
  have hunit : ∀ A, IsUnit (cl A) ↔ unitObj A := by
    intro A
    rw [isUnit_iff_exists_inv]
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨B, rfl⟩ := OMA.P_mo_409505.cl_surj b
      exact ⟨B, Quotient.exact (show cl (t A B) = cl e from hb)⟩
    · rintro ⟨B, hB⟩
      exact ⟨cl B, Quotient.sound hB⟩
  have hdvd : ∀ A D, cl A ∣ cl D ↔ factor A D := by
    intro A D
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨B, rfl⟩ := OMA.P_mo_409505.cl_surj c
      exact ⟨B, Quotient.exact (show cl D = cl (t A B) from hc)⟩
    · rintro ⟨B, hB⟩
      exact ⟨cl B, Quotient.sound hB⟩
  refine ⟨rfl, hmul, hunit, hdvd, ?_, ?_⟩
  · intro P
    rw [irreducible_iff, hunit P]
    apply and_congr_right
    intro _
    constructor
    · intro h A B hP
      have := @h (cl A) (cl B) (Quotient.sound hP)
      rwa [hunit, hunit] at this
    · intro h a b hab
      obtain ⟨A, rfl⟩ := OMA.P_mo_409505.cl_surj a
      obtain ⟨B, rfl⟩ := OMA.P_mo_409505.cl_surj b
      rw [hunit, hunit]
      exact h A B (Quotient.exact (show cl P = cl (t A B) from hab))
  · intro P
    rw [hunit P]
    apply and_congr_right
    intro _
    constructor
    · intro h A B hf
      have := h (cl A) (cl B) ((hdvd P (t A B)).2 hf)
      rwa [hdvd, hdvd] at this
    · intro h a b hab
      obtain ⟨A, rfl⟩ := OMA.P_mo_409505.cl_surj a
      obtain ⟨B, rfl⟩ := OMA.P_mo_409505.cl_surj b
      rw [hdvd, hdvd]
      exact h A B ((hdvd P (t A B)).1 hab)
