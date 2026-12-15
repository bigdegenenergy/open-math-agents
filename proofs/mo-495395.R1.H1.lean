import OMAReductions.R_mo_495395_R1

-- Credit: @bigdegenenergy

private lemma convex_lt (t : unitInterval) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) :
    (1 - (t : ℝ)) * a + (t : ℝ) * c <
      (1 - (t : ℝ)) * b + (t : ℝ) * d := by
  by_cases ht : 0 < (t : ℝ)
  · exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left hab.le (sub_nonneg.mpr t.property.2))
      (mul_lt_mul_of_pos_left hcd ht)
  · have hz : (t : ℝ) = 0 := le_antisymm (le_of_not_gt ht) t.property.1
    simpa [hz] using hab

theorem OMA.solution : OMA.R_mo_495395_R1.H1 := by
  intro f hf hi
  rcases hf.strictMono_of_inj hi with hm | hm
  · refine ⟨ContinuousLinearEquiv.refl ℝ ℝ, ?_⟩
    intro t
    change Topology.IsEmbedding (fun x : ℝ => (1 - (t : ℝ)) * f x + (t : ℝ) * x)
    have hc : Continuous (fun x : ℝ => (1 - (t : ℝ)) * f x + (t : ℝ) * x) := by
      fun_prop
    exact StrictMono.isEmbedding_of_ordConnected
      (fun _ _ hxy => convex_lt t (hm hxy) hxy) (isPreconnected_range hc).ordConnected
  · refine ⟨ContinuousLinearEquiv.neg ℝ, ?_⟩
    intro t
    change Topology.IsEmbedding (fun x : ℝ => (1 - (t : ℝ)) * f x + (t : ℝ) * (-x))
    apply StrictMono.isEmbedding_of_ordConnected (β := ℝᵒᵈ)
    · exact fun _ _ hxy => convex_lt t (hm hxy) (neg_lt_neg hxy)
    · have hc : Continuous (fun x : ℝ => (1 - (t : ℝ)) * f x + (t : ℝ) * (-x)) := by
        fun_prop
      exact (isPreconnected_range (β := ℝᵒᵈ) hc).ordConnected
