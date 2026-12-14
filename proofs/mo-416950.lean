import OMAStatements.S_mo_416950
import Mathlib.CategoryTheory.Yoneda

open OMA.S_mo_416950
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_416950.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ x u y f
    refine ⟨⟨Over.mk (f ≫ u.hom), ⟨Over.homMk f rfl, ⟨rfl, ?_⟩⟩⟩, trivial, ?_⟩
    · change f = eqToHom (rfl : y = y) ≫ f
      simp
    · rintro ⟨v, φ, hφ⟩ _
      obtain ⟨z, g, rfl⟩ := CostructuredArrow.mk_surjective v
      obtain ⟨h, hf⟩ := hφ
      change z = y at h
      subst z
      have hl : φ.left = f := by simpa using hf
      have hg := Over.w φ
      rw [hl] at hg
      change f ≫ u.hom = g at hg
      subst g
      congr 1
      apply Subtype.ext
      exact Over.OverMorphism.ext hl
  · intro C _ x
    exact ⟨yoneda.obj x, fun _ => Equiv.refl _, fun _ _ => rfl⟩
  · intro G _
    refine ⟨Groupoid.invEquivalence G, fun _ => rfl, ?_⟩
    intro a b f
    dsimp only [Groupoid.invEquivalence]
    simp
    exact eqToHom_refl _ _
