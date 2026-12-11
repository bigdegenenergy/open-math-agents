import OMAStatements.S_mo_441676

open OMA.S_mo_441676

namespace OMA.P_mo_441676

theorem closed_contains_all {α : Type} {T : TopSpace α} {U C : α → Prop}
    (hirr : IsIrreducible T) (hopen : T.IsOpen U) (hne : ∃ x, U x)
    (hclosed : IsClosed T C) (hsub : ∀ x, U x → C x) : ∀ x, C x := by
  classical
  intro x
  by_cases hx : C x
  · exact hx
  · obtain ⟨z, hz, hnz⟩ := hirr U (fun y => ¬ C y) hopen hclosed hne ⟨x, hx⟩
    exact (hnz (hsub z hz)).elim

end OMA.P_mo_441676

open OMA.P_mo_441676

theorem OMA.solution : type_of% @OMA.S_mo_441676.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro D T hirr hopen hne hclosed
    have hall : ∀ w, ProjectedS D w :=
      closed_contains_all hirr hopen hne hclosed (fun w hw =>
        ⟨D.phi w.val.2, D.phi_in_gamma _ hw, D.phi_contains _ _ hw w.property⟩)
    refine ⟨hall, ?_⟩
    intro H L _ hu p hp
    obtain ⟨L', hgamma, hin⟩ := hall ⟨(p, H), hp⟩
    exact hu L' hgamma ▸ hin
  · intro D TY hirr hopen hne hclosed H L hgamma p hp
    have hall : ∀ y, IncidenceZ D y :=
      closed_contains_all hirr hopen hne hclosed (by
        intro y hy
        change D.InL y.val.1 y.val.2.2
        rw [hy.2]
        exact D.phi_contains _ _ hy.1 y.property.1)
    exact hall ⟨(p, H, L), hp, hgamma⟩
  · constructor
    · rintro ⟨⟨p, H⟩, hp⟩
      cases H with
      | none => exact ⟨p, trivial, rfl⟩
      | some x => exact ⟨x, rfl, hp⟩
    · refine ⟨0, trivial, 1, trivial, ?_⟩
      change (1 : Fin 3) ≠ 0
      decide
  · intro H_sp T h hirr hsemi
    have hall : ∀ U, T.IsOpen U → (∃ H, U H) →
        (∀ H, U H → 1 ≤ h H) → ∀ H, 1 ≤ h H :=
      fun U hopen hne hsub => closed_contains_all hirr hopen hne (hsemi 1) hsub
    refine ⟨hall, ?_⟩
    intro H₀ hzero
    have heq : (fun H => h H = 0) = (fun H => ¬ 1 ≤ h H) := by
      funext H
      apply propext
      cases h H <;> simp
    refine ⟨heq.symm ▸ hsemi 1, ⟨H₀, hzero⟩, ?_⟩
    intro U hopen hne hsub
    have hle := hall U hopen hne hsub H₀
    simpa [hzero] using hle
  · intro K V R VS X₀ beta hspan hvanish v
    induction hspan v with
    | zero => exact beta.map_zero
    | cons a x y hx _ ih =>
      rw [beta.map_add, beta.map_smul, hvanish x hx, ih, R.mul_zero, R.zero_add]
