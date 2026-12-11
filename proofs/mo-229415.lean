import OMAStatements.S_mo_229415

open OMA.S_mo_229415

namespace OMA.P_mo_229415

theorem exists_least_maximizer {α : Type*} [MeasurableSpace α]
    (score : ℕ → α → ℝ) (hscore : ∀ j, Measurable (score j)) (M : ℕ) :
    1 ≤ M → ∃ n : α → ℕ, Measurable n ∧
      ∀ x, 1 ≤ n x ∧ n x ≤ M ∧
        (∀ j, 1 ≤ j → j ≤ M → score j x ≤ score (n x) x) ∧
        (∀ j, 1 ≤ j → j < n x → score j x < score (n x) x) := by
  induction M with
  | zero =>
    intro hM
    omega
  | succ k ih =>
    intro hM
    by_cases hk : 1 ≤ k
    · obtain ⟨n, hn, hspec⟩ := ih hk
      have hold : Measurable (fun x => score (n x) x) := by
        have hpair : Measurable (fun p : α × ℕ => score p.2 p.1) :=
          measurable_from_prod_countable_left hscore
        have hinput : Measurable (fun x => (x, n x)) := measurable_id.prodMk hn
        exact hpair.comp hinput
      refine ⟨fun x => if score (n x) x < score (k + 1) x then k + 1 else n x,
        Measurable.ite (measurableSet_lt hold (hscore (k + 1))) measurable_const hn, ?_⟩
      intro x
      obtain ⟨hlo, hhi, hmax, hleast⟩ := hspec x
      by_cases hnew : score (n x) x < score (k + 1) x
      · simp only [if_pos hnew]
        refine ⟨by omega, le_rfl, ?_, ?_⟩
        · intro j hj hj'
          by_cases heq : j = k + 1
          · subst j
            exact le_rfl
          · exact (hmax j hj (by omega)).trans hnew.le
        · intro j hj hj'
          exact (hmax j hj (by omega)).trans_lt hnew
      · simp only [if_neg hnew]
        refine ⟨hlo, by omega, ?_, hleast⟩
        intro j hj hj'
        by_cases heq : j = k + 1
        · subst j
          exact le_of_not_gt hnew
        · exact hmax j hj (by omega)
    · have hz : k = 0 := by omega
      subst k
      refine ⟨fun _ => 1, measurable_const, fun x => ⟨le_rfl, le_rfl, ?_, ?_⟩⟩
      · intro j hj hj'
        have heq : j = 1 := by omega
        subst j
        exact le_rfl
      · intro j hj hj'
        change j < 1 at hj'
        omega

end OMA.P_mo_229415

theorem OMA.solution : type_of% @OMA.S_mo_229415.main := by
  intro a M
  let score (j : ℕ) (x : AddCircle (2 * Real.pi)) := ‖partialSum a j x‖
  have hscore (j : ℕ) : Measurable (score j) := by
    have hc : Continuous (partialSum a j) := by
      unfold partialSum
      exact continuous_finsetSum _ fun k _ =>
        continuous_const.mul (map_continuous (fourier k))
    exact hc.norm.measurable
  exact OMA.P_mo_229415.exists_least_maximizer score hscore M
