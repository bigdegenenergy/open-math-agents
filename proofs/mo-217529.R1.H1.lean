import OMAReductions.R_mo_217529_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_217529 (alt braidRelations wordValue IsReducedWord)

private theorem projection_word {B : Type} (M : CoxeterMatrix B) (w : List (B × Bool)) :
    PresentedGroup.mk (braidRelations M) (FreeGroup.mk w) = wordValue M w := by
  induction w with
  | nil =>
    rw [← FreeGroup.one_eq_mk, map_one]
    rfl
  | cons x w ih =>
    rw [show x :: w = [x] ++ w from rfl, ← FreeGroup.mul_mk, map_mul, ih]
    rcases x with ⟨i, b⟩
    cases b with
    | false =>
      change PresentedGroup.mk (braidRelations M) (FreeGroup.of i)⁻¹ * wordValue M w =
        (PresentedGroup.of i)⁻¹ * wordValue M w
      rw [map_inv]
      rfl
    | true => rfl

private theorem projection_injective {B : Type} (M : CoxeterMatrix B)
    (hM : ∀ i j : B, i ≠ j → M i j = 0) :
    Function.Injective (PresentedGroup.mk (braidRelations M)) := by
  have hrels : braidRelations M ⊆ ({1} : Set (FreeGroup B)) := by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change alt i j (M i j) * (alt j i (M i j))⁻¹ ∈ ({1} : Set (FreeGroup B))
    by_cases hij : i = j
    · subst j
      simp
    · simp [hM i j hij, alt]
  apply (MonoidHom.ker_eq_bot_iff _).mp
  ext x
  rw [MonoidHom.mem_ker, PresentedGroup.mk_eq_one_iff,
    Subgroup.normalClosure_eq_bot_iff.mpr hrels]

private theorem reduction_of_geodesic {B : Type} [DecidableEq B] (M : CoxeterMatrix B)
    (w : List (B × Bool)) (hw : IsReducedWord M w) : FreeGroup.reduce w = w := by
  have hvalue : wordValue M (FreeGroup.reduce w) = wordValue M w := by
    rw [← projection_word, ← projection_word, FreeGroup.reduce.self]
  exact FreeGroup.reduce.red.sublist.eq_of_length_le (hw _ hvalue)

theorem OMA.solution : OMA.R_mo_217529_R1.H1 := by
  classical
  intro B _ M hM w₁ w₂ h₁ h₂ heq
  have hfree : FreeGroup.mk w₁ = FreeGroup.mk w₂ := by
    apply projection_injective M hM
    simpa only [projection_word] using heq
  simpa only [reduction_of_geodesic M w₁ h₁, reduction_of_geodesic M w₂ h₂] using
    FreeGroup.reduce.sound hfree
