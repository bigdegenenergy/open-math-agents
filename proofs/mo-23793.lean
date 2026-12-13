import OMAStatements.S_mo_23793

open OMA.S_mo_23793

namespace OMA.P_mo_23793

variable {X : Type*} [TopologicalSpace X]

lemma invariant_image (D : X ≃ₜ X) {F : Set X}
    (h : Set.MapsTo D F F) (hi : Set.MapsTo D.symm F F) : D '' F = F := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact h hz
  · intro z hz
    exact ⟨D.symm z, hi hz, D.apply_symm_apply z⟩

lemma orbit_invariant (D : X ≃ₜ X) (x : X) : D '' orbit D x = orbit D x := by
  apply invariant_image
  · rintro _ ⟨n, rfl⟩
    cases n with
    | ofNat n =>
      exact ⟨Int.ofNat (n + 1), Function.iterate_succ_apply' (D : X → X) n x⟩
    | negSucc n =>
      cases n with
      | zero =>
        exact ⟨Int.ofNat 0, (D.apply_symm_apply x).symm⟩
      | succ n =>
        refine ⟨Int.negSucc n, ?_⟩
        change (D.symm : X → X)^[n + 1] x = D ((D.symm : X → X)^[n + 2] x)
        rw [Function.iterate_succ_apply' (D.symm : X → X) (n + 1), D.apply_symm_apply]
  · rintro _ ⟨n, rfl⟩
    cases n with
    | ofNat n =>
      cases n with
      | zero => exact ⟨Int.negSucc 0, rfl⟩
      | succ n =>
        refine ⟨Int.ofNat n, ?_⟩
        change (D : X → X)^[n] x = D.symm ((D : X → X)^[n + 1] x)
        rw [Function.iterate_succ_apply', D.symm_apply_apply]
    | negSucc n =>
      exact ⟨Int.negSucc (n + 1),
        Function.iterate_succ_apply' (D.symm : X → X) (n + 1) x⟩

end OMA.P_mo_23793

open OMA.P_mo_23793

theorem OMA.solution : type_of% @OMA.S_mo_23793.main := by
  intro X _ D
  constructor
  · constructor
    · intro h x
      have hx : x ∈ closure (orbit D x) := subset_closure ⟨Int.ofNat 0, rfl⟩
      apply dense_iff_closure_eq.mpr
      rcases h (closure (orbit D x)) isClosed_closure (by
        rw [D.image_closure, orbit_invariant]) with he | hu
      · rw [he] at hx
        exact hx.elim
      · exact hu
    · intro h F hF hInv
      rcases F.eq_empty_or_nonempty with he | ⟨x, hx⟩
      · exact Or.inl he
      · have hf : Set.MapsTo D F F := by
          intro z hz
          rw [← hInv]
          exact ⟨z, hz, rfl⟩
        have hi : Set.MapsTo D.symm F F := by
          intro z hz
          have hz' : z ∈ D '' F := hInv.symm ▸ hz
          rcases hz' with ⟨w, hw, rfl⟩
          simpa only [D.symm_apply_apply] using hw
        have hsub : orbit D x ⊆ F := by
          rintro _ ⟨n, rfl⟩
          cases n with
          | ofNat n => exact hf.iterate n hx
          | negSucc n => exact hi.iterate (n + 1) hx
        have hfull := closure_minimal hsub hF
        rw [(h x).closure_eq] at hfull
        exact Or.inr (Set.Subset.antisymm (Set.subset_univ F) hfull)
  · intro h Y _ _ f hf hInv x y
    let F : Set X := {z | f x = f z}
    have hF : IsClosed F := isClosed_eq continuous_const hf
    have hImage : D '' F = F := by
      apply invariant_image
      · intro z hz
        change f x = f z at hz
        change f x = f (D z)
        rwa [hInv]
      · intro z hz
        change f x = f z at hz
        change f x = f (D.symm z)
        rw [← hInv (D.symm z), D.apply_symm_apply]
        exact hz
    rcases h F hF hImage with he | hu
    · have hx : x ∈ F := rfl
      rw [he] at hx
      exact hx.elim
    · have hy : y ∈ F := hu.symm ▸ Set.mem_univ y
      exact hy
