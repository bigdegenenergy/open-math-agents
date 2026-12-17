import OMAStatements.S_mo_144713

open OMA.S_mo_144713
open Filter
open scoped Topology Classical

theorem OMA.solution : type_of% @OMA.S_mo_144713.main := by
  intro F h_empty h_entire h_decay
  have recurrence (S : Finset ℂ) (z : ℂ) (hz : z ∉ S) :
      F (insert z S) = ∑ w ∈ S, F (S.erase w) / (z - w)^2 := by
    obtain ⟨H, hH, h_repr⟩ := h_entire S
    have h_sum : Tendsto (fun z : ℂ => ∑ w ∈ S, F (S.erase w) / (z - w)^2)
        (cocompact ℂ) (𝓝 0) := by
      suffices h : Tendsto (fun z : ℂ => ∑ w ∈ S, F (S.erase w) / (z - w)^2)
          (cocompact ℂ) (𝓝 (∑ _w ∈ S, (0 : ℂ))) by simpa using h
      apply tendsto_finsetSum S
      intro w _
      have h_inv : Tendsto (fun z : ℂ => (z - w)⁻¹) (cocompact ℂ) (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        have h_dist : Tendsto (fun z : ℂ => ‖z - w‖) (cocompact ℂ) atTop := by
          simpa only [dist_eq_norm] using tendsto_dist_right_cocompact_atTop w
        simpa only [norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp h_dist
      simpa [div_eq_mul_inv, inv_pow] using
        (tendsto_const_nhds (x := F (S.erase w))).mul (h_inv.pow 2)
    have h_off : ∀ᶠ x in cocompact ℂ, x ∉ S :=
      S.finite_toSet.isCompact.compl_mem_cocompact
    have h_limit : Tendsto H (cocompact ℂ) (𝓝 0) := by
      have h_diff := (h_decay S).sub h_sum
      rw [sub_zero] at h_diff
      apply h_diff.congr'
      filter_upwards [h_off] with x hx
      change F (insert x S) - (∑ w ∈ S, F (S.erase w) / (x - w)^2) = H x
      rw [h_repr x hx, add_sub_cancel_left]
    rw [h_repr z hz, hH.apply_eq_of_tendsto_cocompact z h_limit, add_zero]
  refine ⟨recurrence, ?_⟩
  have wick_eq (n : ℕ) (S : Finset ℂ) (hn : S.card ≤ n) : F S = wick n S := by
    induction n generalizing S with
    | zero =>
      have hs : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
      subst S
      simpa [wick] using h_empty
    | succ n ih =>
      rw [wick]
      split
      next h =>
        let z := h.choose
        have hz : z ∈ S := h.choose_spec
        have h_card : (S.erase z).card + 1 = S.card := Finset.card_erase_add_one hz
        conv_lhs => rw [← Finset.insert_erase hz]
        rw [recurrence _ _ (Finset.notMem_erase _ _)]
        apply Finset.sum_congr rfl
        intro w hw
        rw [ih ((S.erase z).erase w) (by
          have h_le : ((S.erase z).erase w).card ≤ (S.erase z).card := Finset.card_erase_le
          omega)]
      next h =>
        have hs : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        simpa [hs] using h_empty
  intro S
  exact wick_eq S.card S le_rfl
