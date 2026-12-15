import OMAReductions.R_mo_492078_R1
import Mathlib

/- Credit: @bigdegenenergy -/

open Set Filter TopologicalSpace
open scoped Topology Uniformity

private lemma countable_nhds_of_gdelta {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] (x : X) (hx : IsGδ ({x} : Set X)) :
    (𝓝 x).IsCountablyGenerated := by
  classical
  obtain ⟨U, hUo, hU⟩ := hx.eq_iInter_nat
  have hxU : x ∈ ⋂ n, U n := hU ▸ mem_singleton x
  have hcompact (n : ℕ) : ∃ C : Set X, C ∈ 𝓝 x ∧ C ⊆ U n ∧ IsCompact C :=
    local_compact_nhds ((hUo n).mem_nhds (mem_iInter.mp hxU n))
  choose C hCx hCU hC using hcompact
  let B (t : Finset ℕ) : Set X := C 0 ∩ ⋂ n ∈ t, C n
  have hb : (𝓝 x).HasBasis (fun _ : Finset ℕ => True) B := by
    refine ⟨fun S => ⟨?_, ?_⟩⟩
    · intro hS
      obtain ⟨W, hWS, hWo, hxW⟩ := mem_nhds_iff.mp hS
      -- The complements of the compact neighbourhoods cover C 0 outside W.
      have hcover : C 0 \ W ⊆ ⋃ n, (C n)ᶜ := by
        intro y hy
        by_contra h
        have hyU : y ∈ ⋂ n, U n := mem_iInter.mpr fun n => by
          apply hCU n
          by_contra hn
          exact h (mem_iUnion.mpr ⟨n, hn⟩)
        rw [← hU, mem_singleton_iff] at hyU
        exact hy.2 (hyU.symm ▸ hxW)
      obtain ⟨t, ht⟩ := ((hC 0).diff hWo).elim_finite_subcover
        (fun n => (C n)ᶜ) (fun n => (hC n).isClosed.isOpen_compl) hcover
      refine ⟨t, trivial, fun y hy => hWS ?_⟩
      by_contra hyW
      obtain ⟨n, hn⟩ := mem_iUnion.mp (ht (show y ∈ C 0 \ W from ⟨hy.1, hyW⟩))
      obtain ⟨hnt, hyCn⟩ := mem_iUnion.mp hn
      exact hyCn (mem_iInter.mp (mem_iInter.mp hy.2 n) hnt)
    · rintro ⟨t, _, ht⟩
      apply mem_of_superset _ ht
      exact inter_mem (hCx 0) ((Filter.biInter_finset_mem t).2 fun n _ => hCx n)
  exact hb.isCountablyGenerated

theorem OMA.solution : OMA.R_mo_492078_R1.H1 := by
  intro X _ _ _ _ _ _ hδ
  haveI : (𝓝 (1 : X)).IsCountablyGenerated := countable_nhds_of_gdelta 1 hδ
  letI : UniformSpace X := IsTopologicalGroup.rightUniformSpace X
  haveI : (𝓤 X).IsCountablyGenerated := by
    change (Filter.comap (fun p : X × X => p.2 * p.1⁻¹) (𝓝 (1 : X))).IsCountablyGenerated
    infer_instance
  exact UniformSpace.secondCountable_of_separable X
