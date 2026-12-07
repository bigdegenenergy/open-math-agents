import OMAStatements.S_mo_238152

open OMA.S_mo_238152

namespace OMA.P_mo_238152

lemma countV (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] :
    ∃ g : V → ℕ, Function.Injective g := by
  have : Countable V :=
    Function.Injective.countable (Module.finBasis ℚ V).equivFun.injective
  exact Countable.exists_injective_nat V

end OMA.P_mo_238152

theorem OMA.solution : type_of% @OMA.S_mo_238152.main := by
  refine ⟨fun s => inferInstance, ?_, ?_⟩
  · intro x hx
    refine ⟨fun v => x {v} ⟨v, Finset.mem_singleton_self v⟩, ?_, ?_⟩
    · intro s i
      exact (hx {(i : ℕ → ℚ)} s (Finset.singleton_subset_iff.2 i.2)
        ⟨(i : ℕ → ℚ), Finset.mem_singleton_self _⟩).symm
    · intro y hy
      funext v
      exact hy {v} ⟨v, Finset.mem_singleton_self v⟩
  · intro V _ _ _ ⟨e, he⟩
    choose g hg using fun n => OMA.P_mo_238152.countV (V n)
    let F : ((n : ℕ) → V n) → (ℕ → ℚ) := fun v n => ((g n (v n) : ℕ) : ℚ)
    have hF : Function.Injective F := by
      intro a b hab
      funext n
      apply hg n
      have : ((g n (a n) : ℕ) : ℚ) = ((g n (b n) : ℕ) : ℚ) := congrFun hab n
      exact_mod_cast this
    classical
    let I : Set (ℕ → ℚ) → ((ℕ → ℚ) → ℚ) := fun s a => if a ∈ s then 1 else 0
    have hI : Function.Injective I := by
      intro s t hst
      ext a
      have := congrFun hst a
      simp only [I] at this
      by_cases ha : a ∈ s <;> by_cases hb : a ∈ t <;> simp_all
    exact Function.cantor_injective (F ∘ e ∘ I) (hF.comp (he.comp hI))
