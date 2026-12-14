import OMAStatements.S_mo_507092
import Mathlib.Logic.Denumerable

-- Credit: @bigdegenenergy

theorem OMA.solution : type_of% @OMA.S_mo_507092.main := by
  classical
  intro H _ _ _ _ V hclosed hinf
  let : IsClosed (V : Set H) := hclosed
  let : CompleteSpace V := inferInstance
  let : TopologicalSpace.SeparableSpace V := inferInstance
  refine ⟨inferInstance, ?_⟩
  obtain ⟨s, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := V)
  -- The radius-1/2 balls about distinct basis vectors are disjoint.
  have : Countable s := by
    refine Pairwise.countable_of_isOpen_disjoint
      (s := fun i : s => Metric.ball (b i) (1 / 2)) ?_
      (fun _ => Metric.isOpen_ball) (fun _ => Metric.nonempty_ball.mpr (by norm_num))
    intro i j hij
    apply Metric.ball_disjoint_ball
    have hd : ‖b i - b j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, b.orthonormal.norm_eq_one i, b.orthonormal.norm_eq_one j,
        b.orthonormal.inner_eq_zero hij]
      norm_num
    rw [dist_eq_norm]
    have hn : 0 ≤ ‖b i - b j‖ := norm_nonneg _
    by_contra! h
    have hle := pow_le_pow_left₀ hn (h.le.trans_eq (show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num)) 2
    rw [hd] at hle
    norm_num at hle
  have : Infinite s := by
    apply not_finite_iff_infinite.mp
    intro hs
    let : Finite s := hs
    let : Fintype s := Fintype.ofFinite s
    exact hinf b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  obtain ⟨e⟩ := (nonempty_equiv_of_countable : Nonempty (ℕ ≃ s))
  -- Reindex the Hilbert basis without changing its dense span.
  have hspan : ⊤ ≤ (Submodule.span ℝ (Set.range (⇑b ∘ ⇑e))).topologicalClosure := by
    rw [Set.range_comp, e.range_eq_univ, Set.image_univ, b.dense_span]
  exact ⟨(HilbertBasis.mk (b.orthonormal.comp e e.injective) hspan).repr⟩
