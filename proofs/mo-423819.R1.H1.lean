import OMAReductions.R_mo_423819_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_423819 (IsIndecomposable RepFinite)

private theorem simple_of_indecomposable (A : Type) [Ring A] [IsSemisimpleRing A]
    (M : ModuleCat.{0} A) (h : IsIndecomposable A M) : IsSimpleModule A M := by
  have : Nontrivial M := h.1
  refine { toIsSimpleOrder := { toNontrivial := inferInstance, eq_bot_or_eq_top := ?_ } }
  intro S
  obtain ⟨T, hST⟩ := exists_isCompl S
  rcases h.2 S T hST with hS | hT
  · exact Or.inl hS
  · exact Or.inr (by simpa [hT] using hST.sup_eq_top)

theorem OMA.solution : OMA.R_mo_423819_R1.H1 := by
  intro A _ hA
  letI : IsSemisimpleRing A := hA
  refine ⟨?_, fun M => Module.injective_of_isSemisimpleRing A M⟩
  obtain ⟨n, S, e, hs⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp A A
  refine ⟨n, fun i => ModuleCat.of A (S i), ?_⟩
  intro M _ hM
  letI : IsSimpleModule A M := simple_of_indecomposable A M hM
  letI : Nontrivial M := hM.1
  obtain ⟨I, ⟨u⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule A M
  let v : M →ₗ[A] A := I.subtype.comp u.toLinearMap
  have hv : Function.Injective v := I.injective_subtype.comp u.injective
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have hex : e (v x) ≠ 0 := by
    intro hz
    apply hx
    apply hv
    apply e.injective
    simpa using hz
  have hi : ∃ i : Fin n, e (v x) i ≠ 0 := by
    classical
    by_contra! hn
    exact hex (DFinsupp.ext fun i => by simpa using hn i)
  obtain ⟨i, hi⟩ := hi
  letI : IsSimpleModule A (S i) := hs i
  let f : M →ₗ[A] S i := (DFinsupp.lapply i).comp (e.toLinearMap.comp v)
  have hf : f ≠ 0 := by
    intro hz
    apply hi
    simpa [f] using LinearMap.congr_fun hz x
  exact ⟨i, ⟨LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf)⟩⟩
