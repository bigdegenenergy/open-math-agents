import OMAStatements.S_mo_439971
import Mathlib.Order.Filter.Finite

open OMA.S_mo_439971

namespace OMA.P_mo_439971

theorem le_of_same_stem {F : Filter ℕ} {q p : Mathias F}
    (h : p.stem = q.stem) (hr : q.reservoir ⊆ p.reservoir) : mathiasLe q p :=
  ⟨fun _ ha => h ▸ ha, hr, fun _ ha hn => (hn (h.symm ▸ ha)).elim⟩

end OMA.P_mo_439971

open OMA.P_mo_439971

theorem OMA.solution : type_of% @OMA.S_mo_439971.main := by
  classical
  intro F
  constructor
  · refine ⟨Finset ℕ, inferInstance, fun i => {p | p.stem = i}, fun p => ⟨p.stem, rfl⟩, ?_⟩
    intro i A hA
    by_cases h : A.Nonempty
    · obtain ⟨p₀, hp₀⟩ := h
      have hstem (p : Mathias F) (hp : p ∈ A) : p.stem = i := hA p hp
      let R : Set ℕ := ⋂ p ∈ A, (p : Mathias F).reservoir
      have hR : R ∈ F := (Filter.biInter_finset_mem A).2 (fun p _ => p.mem_filter)
      have hsub (p : Mathias F) (hp : p ∈ A) : R ⊆ p.reservoir :=
        fun _ hb => Set.mem_iInter₂.mp hb p hp
      refine ⟨⟨i, R, hR, fun a ha b hb =>
        p₀.above a ((hstem p₀ hp₀).symm ▸ ha) b (hsub p₀ hp₀ hb)⟩, ?_⟩
      exact fun p hp => le_of_same_stem (hstem p hp) (hsub p hp)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨⟨∅, Set.univ, Filter.univ_mem, by simp⟩, by simp⟩
  · intro S hS
    apply Set.countable_coe_iff.mp
    have hinj : Function.Injective (fun p : S => p.val.stem) := by
      intro p q h
      apply Subtype.ext
      by_contra hne
      apply hS p.val p.property q.val q.property hne
      refine ⟨⟨p.val.stem, p.val.reservoir ∩ q.val.reservoir,
        Filter.inter_mem p.val.mem_filter q.val.mem_filter,
        fun a ha b hb => p.val.above a ha b hb.1⟩, ?_, ?_⟩
      · exact le_of_same_stem rfl (fun _ hb => hb.1)
      · exact le_of_same_stem h.symm (fun _ hb => hb.2)
    exact hinj.countable
