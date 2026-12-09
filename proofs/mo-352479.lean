import OMAStatements.S_mo_352479

open OMA.S_mo_352479
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_352479.main := by
  classical
  intro C _ _ _ h
  constructor
  · intro A B
    apply Finset.sum_congr rfl
    intro D _
    exact mul_comm _ _
  · intro S v hv
    letI : PartialOrder C :=
      { le := fun A B => Nonempty (A ⟶ B)
        le_refl := fun A => ⟨𝟙 A⟩
        le_trans := fun A B D hab hbd =>
          ⟨hab.some ≫ hbd.some⟩
        le_antisymm := h }
    let T := S.filter (fun A => v A ≠ 0)
    have hn : T.Nonempty := by
      obtain ⟨A, ha, hva⟩ := hv
      exact ⟨A, Finset.mem_filter.mpr ⟨ha, hva⟩⟩
    obtain ⟨M, hm⟩ := T.exists_maximal hn
    have hms : M ∈ S := (Finset.mem_filter.mp hm.1).1
    have hmv : v M ≠ 0 := (Finset.mem_filter.mp hm.1).2
    let f (D A : C) : ℝ := Fintype.card (D ⟶ A)
    have hdiag : f M M ≠ 0 := by
      have hp : 0 < Fintype.card (M ⟶ M) :=
        Fintype.card_pos_iff.mpr ⟨𝟙 M⟩
      have hp' : 0 < f M M := by
        change 0 < (Fintype.card (M ⟶ M) : ℝ)
        exact_mod_cast hp
      exact ne_of_gt hp'
    have hsingle : ∑ A ∈ S, v A * f M A = v M * f M M := by
      apply Finset.sum_eq_single M
      · intro A ha hne
        by_cases hzero : v A = 0
        · simp [hzero]
        · have ht : A ∈ T := Finset.mem_filter.mpr ⟨ha, hzero⟩
          have hno : ¬ Nonempty (M ⟶ A) := by
            intro hma
            have ham : A ≤ M := hm.2 ht hma
            exact hne (h A M ham hma)
          have hc : Fintype.card (M ⟶ A) = 0 :=
            Fintype.card_eq_zero_iff.mpr ⟨fun x => hno ⟨x⟩⟩
          simp [f, hc]
      · exact fun hnot => (hnot hms).elim
    have hpos : 0 < ∑ D : C, (∑ A ∈ S, v A * f D A)^2 := by
      apply Finset.sum_pos'
      · intro D _
        exact sq_nonneg _
      · refine ⟨M, Finset.mem_univ M, ?_⟩
        rw [hsingle]
        exact sq_pos_of_ne_zero (mul_ne_zero hmv hdiag)
    change 0 < ∑ A ∈ S, ∑ B ∈ S, v A * v B * (∑ D : C, f D A * f D B)
    convert hpos using 1
    calc
      (∑ A ∈ S, ∑ B ∈ S, v A * v B * (∑ D : C, f D A * f D B))
          = ∑ A ∈ S, ∑ D : C, ∑ B ∈ S, v A * v B * (f D A * f D B) := by
            apply Finset.sum_congr rfl
            intro A _
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
      _ = ∑ D : C, ∑ A ∈ S, ∑ B ∈ S, v A * v B * (f D A * f D B) :=
        Finset.sum_comm
      _ = ∑ D : C, (∑ A ∈ S, v A * f D A)^2 := by
        apply Finset.sum_congr rfl
        intro D _
        rw [pow_two, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro A _
        apply Finset.sum_congr rfl
        intro B _
        ring
