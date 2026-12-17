import Mathlib

/-!
# Kähler surface with certain topology

Source: https://mathoverflow.net/questions/397661

Is there a Kähler surface homeomorphic to either of the following spaces?
* The quotient of the unit sphere times the real plane by the antipodal map
  on the sphere and a reflection on the plane.
* The quotient of the two-torus times the real plane by the involution of
  the usual torus double cover of the Klein bottle and a reflection on the plane.

For the second space use the torus with real periods 1 and 2. Its involution
on base coordinates is (x,y) ↦ (-x,y+1). Write (z,w) = (x+iu,y+iv), so that
reflection of the fiber is (u,v) ↦ (-u,v). Taking the period identifications
and the involution in a single quotient gives the identifications
(z,w) ↦ ((-1)^n z+m,w+n) for integers m,n. The quotient topology agrees
with the successive quotient topology by composition of quotient maps.

A Kähler atlas consists of holomorphic charts and a smooth real 2-form
that is closed, invariant under the complex structure, and positive.
The closure condition below is the coordinate formula for dω = 0.
-/

namespace OMA.S_mo_397661

open Set
open scoped ContDiff

abbrev Model := ℂ × ℂ

abbrev Sphere := { x : EuclideanSpace ℝ (Fin 3) // ‖x‖ = 1 }

def sphereFlip (p : Sphere × (ℝ × ℝ)) : Sphere × (ℝ × ℝ) :=
  (⟨-p.1.val, by rw [norm_neg, p.1.property]⟩, (-p.2.1, p.2.2))

def sphereSetoid : Setoid (Sphere × (ℝ × ℝ)) where
  r a b := b = a ∨ b = sphereFlip a
  iseqv := by
    have inv (a : Sphere × (ℝ × ℝ)) : sphereFlip (sphereFlip a) = a := by
      rcases a with ⟨⟨x, hx⟩, u, v⟩
      simp [sphereFlip]
    constructor
    · intro a
      exact Or.inl rfl
    · rintro a b (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (inv a).symm
    · rintro a b c (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (inv a)

abbrev ProjectiveBundle := Quotient sphereSetoid

noncomputable def sign (n : ℤ) : ℂ := (-1 : ℂ) ^ n

noncomputable def move (m n : ℤ) (x : Model) : Model :=
  (sign n * x.1 + m, x.2 + n)

def signedInt (n m : ℤ) : ℤ := if Even n then m else -m

def kleinSetoid : Setoid Model where
  r a b := ∃ m n : ℤ, b = move m n a
  iseqv := by
    have signedInt_cast (n m : ℤ) : (signedInt n m : ℂ) = sign n * m := by
      rw [signedInt, sign, neg_one_zpow_eq_ite]
      split <;> simp
    have sign_add (n q : ℤ) : sign (n + q) = sign n * sign q :=
      zpow_add₀ (by norm_num) n q
    have move_zero (x : Model) : move 0 0 x = x := by
      simp [move, sign]
    have move_comp (m n p q : ℤ) (x : Model) :
        move p q (move m n x) = move (signedInt q m + p) (q + n) x := by
      apply Prod.ext
      · simp only [move, Int.cast_add, signedInt_cast, sign_add]
        ring
      · simp only [move, Int.cast_add]
        ring
    constructor
    · intro a
      exact ⟨0, 0, (move_zero a).symm⟩
    · rintro a b ⟨m, n, rfl⟩
      refine ⟨-(signedInt (-n) m), -n, ?_⟩
      rw [move_comp, add_neg_cancel, neg_add_cancel, move_zero]
    · rintro a b c ⟨m, n, rfl⟩ ⟨p, q, rfl⟩
      exact ⟨signedInt q m + p, q + n, move_comp m n p q a⟩

abbrev KleinBundle := Quotient kleinSetoid

abbrev TwoForm := Model →ₗ[ℝ] Model →ₗ[ℝ] ℝ

def overlap {X : Type} [TopologicalSpace X] (a b : OpenPartialHomeomorph X Model) :
    Set Model := a.target ∩ a.symm ⁻¹' b.source

structure KahlerAtlas (X : Type) [TopologicalSpace X] where
  charts : X → OpenPartialHomeomorph X Model
  mem_chart : ∀ i, i ∈ (charts i).source
  holomorphic : ∀ i j,
    ContDiffOn ℂ ∞ (charts j ∘ (charts i).symm) (overlap (charts i) (charts j))
  form : X → Model → TwoForm
  smooth : ∀ i, ContDiffOn ℝ ∞
    (fun x : Model × Model × Model => form i x.1 x.2.1 x.2.2)
    ((charts i).target ×ˢ univ)
  alternating : ∀ i x, x ∈ (charts i).target → ∀ u, form i x u u = 0
  hermitian : ∀ i x, x ∈ (charts i).target → ∀ u v,
    form i x (Complex.I • u) (Complex.I • v) = form i x u v
  positive : ∀ i x, x ∈ (charts i).target → ∀ u ≠ 0, 0 < form i x u (Complex.I • u)
  closed : ∀ i x, x ∈ (charts i).target → ∀ u v w,
    fderiv ℝ (fun p => form i p v w) x u +
    fderiv ℝ (fun p => form i p w u) x v +
    fderiv ℝ (fun p => form i p u v) x w = 0
  compatible : ∀ i j x, x ∈ overlap (charts i) (charts j) → ∀ u v,
    let f := charts j ∘ (charts i).symm
    form j (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) = form i x u v

def IsKahlerSurface (X : Type) [TopologicalSpace X] : Prop :=
  T2Space X ∧ SecondCountableTopology X ∧ ConnectedSpace X ∧ Nonempty (KahlerAtlas X)

theorem main : IsKahlerSurface ProjectiveBundle ∨ IsKahlerSurface KleinBundle := by
  sorry

end OMA.S_mo_397661
