import OMAStatements.S_mo_418946
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

open OMA.S_mo_418946

theorem OMA.solution : type_of% @OMA.S_mo_418946.main := by
  have hf_pos : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ f t := by
    intro t ht
    exact div_nonneg ht.1 (sub_pos.mpr ht.2).le
  have hf_den : ∀ t : ℝ, t < 1 → 1 + f t = (1 - t)⁻¹ := by
    intro t ht
    have hd := (sub_pos.mpr ht).ne'
    unfold f
    field_simp [hd] <;> ring
  have hg_den : ∀ s : ℝ, 0 ≤ s → 1 - g s = (1 + s)⁻¹ := by
    intro s hs
    have hd : 0 < 1 + s := by linarith
    unfold g
    field_simp [hd.ne'] <;> ring
  have hleft : Set.LeftInvOn g f (Set.Ico (0 : ℝ) 1) := by
    intro t ht
    change f t / (1 + f t) = t
    rw [hf_den t ht.2]
    unfold f
    rw [div_inv_eq_mul, div_mul_cancel₀ _ (sub_pos.mpr ht.2).ne']
  have hright : Set.RightInvOn g f (Set.Ici (0 : ℝ)) := by
    intro s hs
    change g s / (1 - g s) = s
    rw [hg_den s hs]
    have hd : 0 < 1 + s := by linarith [show 0 ≤ s from hs]
    unfold g
    rw [div_inv_eq_mul, div_mul_cancel₀ _ hd.ne']
  have hmono : StrictMonoOn f (Set.Ico (0 : ℝ) 1) := by
    intro a ha b hb hab
    change a / (1 - a) < b / (1 - b)
    apply (div_lt_div_iff₀ (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)).2
    nlinarith
  have hdf : ∀ t : ℝ, t < 1 → HasDerivAt f ((1 - t)⁻¹ ^ 2) t := by
    intro t ht
    have hi : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id' _
    have hc : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const _ _
    have hd : (1 : ℝ) - t ≠ 0 := (sub_pos.mpr ht).ne'
    have hden : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) t :=
      HasDerivAt.sub hc hi
    have heq : (1 * (1 - t : ℝ) - t * (0 - 1)) / (1 - t) ^ 2 =
        (1 - t)⁻¹ ^ 2 := by
      field_simp [hd] <;> ring
    rw [← heq]
    exact hi.fun_div hden hd
  have hdg : ∀ s : ℝ, 0 ≤ s → HasDerivAt g ((1 + s)⁻¹ ^ 2) s := by
    intro s hs
    have hi : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id' _
    have hc : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 s := hasDerivAt_const _ _
    have hd : (1 : ℝ) + s ≠ 0 := by linarith
    have hden : HasDerivAt (fun x : ℝ => 1 + x) (0 + 1) s :=
      HasDerivAt.add hc hi
    have heq : (1 * (1 + s : ℝ) - s * (0 + 1)) / (1 + s) ^ 2 =
        (1 + s)⁻¹ ^ 2 := by
      field_simp [hd] <;> ring
    rw [← heq]
    exact hi.fun_div hden hd
  refine ⟨⟨hf_pos, hmono.injOn, ?_⟩, ⟨hleft, hright⟩, hmono, hdf, hdg, ?_⟩
  · intro s hs
    have hs' : 0 ≤ s := hs
    have hd : 0 < 1 + s := by linarith
    refine ⟨g s, ⟨div_nonneg hs' hd.le, ?_⟩, hright hs⟩
    change s / (1 + s) < 1
    exact (div_lt_iff₀ hd).2 (by linarith)
  · intro t ht
    rw [(hdg _ (hf_pos t ht)).deriv, hf_den t ht.2, inv_inv]
