import OMAReductions.R_Green68_green_68_variants_blocking_set_R2

-- Credit: @bigdegenenergy

section

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [Module.Finite K E]

private lemma common_point_unique {U W : Submodule K E}
    (hU : Module.finrank K U = 2) (hW : Module.finrank K W = 2) (hne : U ≠ W)
    {x y : Projectivization K E} (hxU : x.submodule ≤ U) (hxW : x.submodule ≤ W)
    (hyU : y.submodule ≤ U) (hyW : y.submodule ≤ W) : x = y := by
  have hlt : U ⊓ W < U := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    have hle : U ≤ W := he ▸ inf_le_right
    exact hne (Submodule.eq_of_le_of_finrank_eq hle (hU.trans hW.symm))
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  have hx : x.submodule = U ⊓ W :=
    Submodule.eq_of_le_of_finrank_le (le_inf hxU hxW) (by rw [x.finrank_submodule]; omega)
  have hy : y.submodule = U ⊓ W :=
    Submodule.eq_of_le_of_finrank_le (le_inf hyU hyW) (by rw [y.finrank_submodule]; omega)
  exact Projectivization.submodule_injective (hx.trans hy.symm)

omit [Module.Finite K E] in
private lemma vector_outside_both {U V : Submodule K E} (hU : U ≠ ⊤) (hV : V ≠ ⊤) :
    ∃ z : E, z ∉ U ∧ z ∉ V := by
  classical
  obtain ⟨u, -, hu⟩ := SetLike.not_le_iff_exists.mp (mt top_le_iff.mp hU)
  obtain ⟨v, -, hv⟩ := SetLike.not_le_iff_exists.mp (mt top_le_iff.mp hV)
  by_cases huV : u ∈ V
  · by_cases hvU : v ∈ U
    · refine ⟨u + v, ?_, ?_⟩
      · intro hz
        exact hu (by simpa using U.sub_mem hz hvU)
      · intro hz
        exact hv (by simpa [add_comm] using V.sub_mem hz huV)
    · exact ⟨v, hvU, hv⟩
  · exact ⟨u, hu, huV⟩

private lemma two_line_blocking (hdim : Module.finrank K E = 3)
    {B : Set (Projectivization K E)} {U V : Submodule K E}
    (hU : Module.finrank K U = 2) (hV : Module.finrank K V = 2)
    (hcover : ∀ x ∈ B, x.submodule ≤ U ∨ x.submodule ≤ V)
    (hblock : ∀ W : Submodule K E, Module.finrank K W = 2 → ∃ x ∈ B, x.submodule ≤ W) :
    (∀ x : Projectivization K E, x.submodule ≤ U → x ∈ B) ∨
    (∀ x : Projectivization K E, x.submodule ≤ V → x ∈ B) := by
  classical
  have obstruct (W : Submodule K E) (hW : Module.finrank K W = 2)
      (hUW : U ≠ W) (hVW : V ≠ W) {x y : Projectivization K E}
      (hxU : x.submodule ≤ U) (hxW : x.submodule ≤ W) (hxB : x ∉ B)
      (hyV : y.submodule ≤ V) (hyW : y.submodule ≤ W) (hyB : y ∉ B) : False := by
    obtain ⟨a, haB, haW⟩ := hblock W hW
    rcases hcover a haB with haU | haV
    · exact hxB ((common_point_unique hU hW hUW haU haW hxU hxW) ▸ haB)
    · exact hyB ((common_point_unique hV hW hVW haV haW hyV hyW) ▸ haB)
  by_contra h
  by_cases hc : ∃ x : Projectivization K E, x.submodule ≤ U ∧ x.submodule ≤ V ∧ x ∉ B
  · -- Join the missing common point to a vector outside both lines.
    obtain ⟨x, hxU, hxV, hxB⟩ := hc
    have proper {S : Submodule K E} (hS : Module.finrank K S = 2) : S ≠ ⊤ := by
      intro he
      rw [he, finrank_top, hdim] at hS
      omega
    obtain ⟨z, hzU, hzV⟩ := vector_outside_both (proper hU) (proper hV)
    let W := x.submodule ⊔ Submodule.span K {z}
    have hzle : Submodule.span K {z} ≤ W := le_sup_right
    have hzW : z ∈ W := hzle (Submodule.subset_span (Set.mem_singleton z))
    have hxW : x.submodule ≤ W := le_sup_left
    have hW : Module.finrank K W = 2 := by
      exact (Submodule.finrank_sup_span_singleton (fun hz => hzU (hxU hz))).trans
        (by rw [x.finrank_submodule])
    exact obstruct W hW (fun e => hzU (e.symm ▸ hzW)) (fun e => hzV (e.symm ▸ hzW))
      hxU hxW hxB hxV hxW hxB
  · -- Join a missing point of each line; neither is on the other line.
    have miss (S : Submodule K E) (hs : ¬ ∀ x : Projectivization K E,
        x.submodule ≤ S → x ∈ B) : ∃ x : Projectivization K E, x.submodule ≤ S ∧ x ∉ B := by
      by_contra hn
      exact hs (fun x hx => by
        by_contra hxB
        exact hn ⟨x, hx, hxB⟩)
    obtain ⟨x, hxU, hxB⟩ := miss U (fun hU' => h (Or.inl hU'))
    obtain ⟨y, hyV, hyB⟩ := miss V (fun hV' => h (Or.inr hV'))
    have hxV : ¬ x.submodule ≤ V := fun hx => hc ⟨x, hxU, hx, hxB⟩
    have hyU : ¬ y.submodule ≤ U := fun hy => hc ⟨y, hy, hyV, hyB⟩
    let W := x.submodule ⊔ Submodule.span K {y.rep}
    have hxW : x.submodule ≤ W := le_sup_left
    have hyW : y.submodule ≤ W := by rw [y.submodule_eq]; exact le_sup_right
    have hyr : y.rep ∉ x.submodule := by
      intro hr
      apply hyU
      rw [y.submodule_eq]
      exact (Submodule.span_singleton_le_iff_mem y.rep U).mpr (hxU hr)
    have hW : Module.finrank K W = 2 :=
      (Submodule.finrank_sup_span_singleton hyr).trans (by rw [x.finrank_submodule])
    exact obstruct W hW (fun e => hyU (e.symm ▸ hyW)) (fun e => hxV (e.symm ▸ hxW))
      hxU hxW hxB hyV hyW hyB

end

theorem OMA.solution : OMA.R_Green68_green_68_variants_blocking_set_R2.H1 := by
  intro p _ B U V hU hV hcover hblock
  exact two_line_blocking (by simp [Module.finrank_fintype_fun_eq_card]) hU hV hcover hblock
