import OMAStatements.S_mo_416850

open OMA.S_mo_416850
open Set

namespace OMA.P_mo_416850

def onePoint : TopologicalSpace (Option ℝ) where
  IsOpen s := none ∈ s → sᶜ.Countable
  isOpen_univ := by simp
  isOpen_inter s t hs ht := by
    intro h
    rw [compl_inter]
    exact (hs h.1).union (ht h.2)
  isOpen_sUnion S hS := by
    intro h
    obtain ⟨t, ht, hn⟩ := Set.mem_sUnion.mp h
    apply (hS t ht hn).mono
    intro y hy hyt
    exact hy (Set.mem_sUnion.mpr ⟨t, ht, hyt⟩)

theorem onePoint_t2 : @T2Space (Option ℝ) onePoint := by
  letI := onePoint
  have hsing (x : Option ℝ) (hx : x ≠ none) : IsOpen ({x} : Set (Option ℝ)) := by
    change none ∈ ({x} : Set (Option ℝ)) → _
    simpa [Ne.symm hx]
  have hcompl (x : Option ℝ) : IsOpen ({x} : Set (Option ℝ))ᶜ := by
    change none ∈ ({x} : Set (Option ℝ))ᶜ → _
    simp
  constructor
  intro x y hxy
  by_cases hx : x = none
  · have hy : y ≠ none := by
      intro hy
      exact hxy (hx.trans hy.symm)
    exact ⟨{y}ᶜ, {y}, hcompl y, hsing y hy, by simpa using hxy,
      by simp, disjoint_compl_left⟩
  · exact ⟨{x}, {x}ᶜ, hsing x hx, hcompl x, by simp,
      by simpa using Ne.symm hxy, disjoint_compl_right⟩

theorem onePoint_not_tight : ¬ @CountablyTight (Option ℝ) onePoint := by
  letI := onePoint
  intro H
  let A : Set (Option ℝ) := {none}ᶜ
  have hcl : none ∈ closure A := by
    apply mem_closure_iff.mpr
    intro o ho hn
    change (none ∈ o → oᶜ.Countable) at ho
    by_contra h
    have hs : (Option.some ⁻¹' oᶜ : Set ℝ).Countable :=
      (ho hn).preimage (Option.some_injective ℝ)
    apply Set.not_countable_univ (α := ℝ)
    apply hs.mono
    intro r _
    intro hr
    apply h
    exact ⟨some r, hr, by simp [A]⟩
  obtain ⟨B, hBA, hBc, hn⟩ := H A none hcl
  have hnot : none ∉ B := by
    intro h
    simpa [A] using hBA h
  have hclosed : IsClosed B := by
    apply isOpen_compl_iff.mp
    change none ∈ Bᶜ → (Bᶜ)ᶜ.Countable
    simpa using fun (_ : none ∈ Bᶜ) => hBc
  rw [hclosed.closure_eq] at hn
  exact hnot hn

end OMA.P_mo_416850

theorem OMA.solution : type_of% @OMA.S_mo_416850.main := by
  classical
  by_cases h : Cardinal.continuum.{0} = Cardinal.aleph.{0} 1
  · refine ⟨Unit, ⊥, ?_, ?_, ?_⟩
    · constructor
      intro x y hxy
      exact (hxy (Subsingleton.elim x y)).elim
    · intro _ A x hx
      exact ⟨A, subset_rfl, Set.to_countable A, hx⟩
    · intro hn
      exact (hn h).elim
  · exact ⟨Option ℝ, OMA.P_mo_416850.onePoint, OMA.P_mo_416850.onePoint_t2,
      fun hn => (h hn).elim, fun _ => OMA.P_mo_416850.onePoint_not_tight⟩
