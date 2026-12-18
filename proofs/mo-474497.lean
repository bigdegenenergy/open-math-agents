import OMAStatements.S_mo_474497

namespace OMA.P_mo_474497

open OMA.S_mo_474497

private theorem quotient_of_surjective_trace {K P G : Type} [Field K] [Finite K] [Finite P]
    [Group G] [TopologicalSpace G] {F : P → G}
    (h : Function.Surjective (trace (K := K) F)) : HasFrobeniusQuotient K F := by
  classical
  letI : Fintype P := Fintype.ofFinite P
  letI : TopologicalSpace Kˣ := ⊥
  letI : DiscreteTopology Kˣ := ⟨rfl⟩
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
  let basis (i : P) : P → Kˣ := Pi.mulSingle i ζ
  choose χ hχ using fun i : P => h (basis i)
  let π : G →* (P → Kˣ) := MonoidHom.pi fun j => (χ j).val
  have hπ (i : P) : π (F i) = Pi.mulSingle i ζ := by
    funext j
    change (χ j).val (F i) = basis i j
    rw [show (χ j).val (F i) = basis j i from congrFun (hχ j) i]
    by_cases hij : i = j
    · subst j
      rfl
    · simp [basis, hij, Ne.symm hij]
  let S := Subgroup.closure (Set.range (π ∘ F))
  have generates : S = ⊤ := by
    apply top_unique
    intro f _
    refine Pi.mulSingle_induction (fun b => b ∈ S) f S.one_mem (fun _ _ => S.mul_mem) ?_
    intro i a
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hζ a)
    rw [← hm, Pi.mulSingle_zpow, ← hπ]
    exact S.zpow_mem (Subgroup.subset_closure ⟨i, rfl⟩) m
  have hle : S ≤ π.range := Subgroup.closure_le _ |>.mpr (by
    rintro _ ⟨i, rfl⟩
    exact ⟨F i, rfl⟩)
  have onto : Function.Surjective π := fun f =>
    MonoidHom.mem_range.mp (hle (generates.symm ▸ Subgroup.mem_top f))
  have hcont : Continuous (π : G → P → Kˣ) := continuous_pi fun i => (χ i).property
  refine ⟨P → Kˣ, inferInstance, inferInstance, ?_, ?_, π, ?_, onto, generates⟩
  · rw [Nat.card_pi]
    simp
  · apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro f
    funext i
    exact pow_card_eq_one' (x := f i)
  · exact (DiscreteTopology.eq_bot (α := P → Kˣ)) ▸ hcont

private theorem surjective_trace_of_quotient {K P G : Type} [Field K] [Finite K] [Finite P]
    [Group G] [TopologicalSpace G] {F : P → G}
    (h : HasFrobeniusQuotient K F) : Function.Surjective (trace (K := K) F) := by
  classical
  letI : Fintype P := Fintype.ofFinite P
  obtain ⟨Q, grp, hfinite, hsize, hexponent, π, hcont, _, hgen⟩ := h
  letI : CommGroup Q := grp
  letI : Finite Q := hfinite
  letI : TopologicalSpace Q := ⊥
  letI : DiscreteTopology Q := ⟨rfl⟩
  letI : TopologicalSpace Kˣ := ⊥
  haveI : NeZero (Nat.card Kˣ) := ⟨Nat.card_pos.ne'⟩
  haveI : HasEnoughRootsOfUnity K (Nat.card Kˣ) := by
    apply HasEnoughRootsOfUnity.of_card_le
    have hall : rootsOfUnity (Nat.card Kˣ) K = ⊤ := by
      ext u
      simp [mem_rootsOfUnity, pow_card_eq_one']
    rw [Nat.card_congr (MulEquiv.subgroupCongr hall).toEquiv, Subgroup.card_top]
  haveI : HasEnoughRootsOfUnity K (Monoid.exponent Q) :=
    HasEnoughRootsOfUnity.of_dvd K hexponent
  let eval : (Q →* Kˣ) → (P → Kˣ) := fun ψ x => ψ (π (F x))
  have eval_inj : Function.Injective eval := by
    intro ψ₁ ψ₂ heq
    apply MonoidHom.eq_of_eqOn_dense hgen
    rintro _ ⟨x, rfl⟩
    exact congrFun heq x
  have eval_card : Nat.card (Q →* Kˣ) = Nat.card (P → Kˣ) := by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Q K, hsize, Nat.card_pi]
    simp
  have eval_surj : Function.Surjective eval :=
    ((Nat.bijective_iff_injective_and_card eval).mpr ⟨eval_inj, eval_card⟩).2
  intro t
  obtain ⟨ψ, hψ⟩ := eval_surj t
  have hψcont : Continuous (ψ : Q → Kˣ) := continuous_of_discreteTopology
  exact ⟨⟨ψ.comp π, hψcont.comp hcont⟩, hψ⟩

end OMA.P_mo_474497

theorem OMA.solution : type_of% @OMA.S_mo_474497.main := by
  intro K _ _ P _ G _ _ F
  exact ⟨OMA.P_mo_474497.quotient_of_surjective_trace,
    OMA.P_mo_474497.surjective_trace_of_quotient⟩
