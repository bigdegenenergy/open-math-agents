import OMAStatements.S_mo_281354

open OMA.S_mo_281354
open Metric Laplacian Set

theorem OMA.solution : type_of% @OMA.S_mo_281354.main := by
  classical
  intro N hN c ρ hρ f M hM H K hK hc
  let d (a : K) : ℝ := (ρ - dist (a : EuclideanSpace ℝ (Fin N)) c) / 6
  have hd (a : K) : 0 < d a := by
    have ha := mem_ball.mp (hK a.property)
    dsimp [d]
    linarith
  have hlocal (a : K) : ∃ C : ℝ, ∀ x ∈ ball (a : EuclideanSpace ℝ (Fin N)) (d a),
      |f x| ≤ C := by
    let b : ContDiffBump (a : EuclideanSpace ℝ (Fin N)) :=
      ⟨2 * d a, 3 * d a, by linarith [hd a], by linarith [hd a]⟩
    refine ⟨M * ⨆ y, |(Δ (b : EuclideanSpace ℝ (Fin N) → ℝ)) y|, ?_⟩
    intro x hx
    have hx' := mem_ball.mp hx
    have ha : dist (a : EuclideanSpace ℝ (Fin N)) c + 6 * d a = ρ := by
      dsimp [d]
      ring
    have hxc : dist x c ≤ dist x (a : EuclideanSpace ℝ (Fin N)) +
        dist (a : EuclideanSpace ℝ (Fin N)) c := dist_triangle _ _ _
    have hxb : x ∈ ball c ρ := mem_ball.mpr (by linarith [hd a])
    have hs : closedBall x (4 * d a) ⊆ ball c ρ := by
      intro y hy
      have hy' := mem_closedBall.mp hy
      have ht := dist_triangle y x c
      exact mem_ball.mpr (by linarith [hd a])
    refine H x hxb (4 * d a) (by linarith [hd a]) hs
      (d a) (hd a) (by linarith [hd a]) b b.contDiff b.nonneg' ?_ ?_
    · rw [b.tsupport_eq]
      intro y hy
      have hy' : dist y (a : EuclideanSpace ℝ (Fin N)) ≤ 3 * d a :=
        mem_closedBall.mp hy
      have ht := dist_triangle y (a : EuclideanSpace ℝ (Fin N)) x
      rw [dist_comm (a : EuclideanSpace ℝ (Fin N)) x] at ht
      exact mem_ball.mpr (by linarith)
    · intro y hy
      apply b.one_of_mem_closedBall
      have hy' := mem_closedBall.mp hy
      have ht := dist_triangle y x (a : EuclideanSpace ℝ (Fin N))
      apply mem_closedBall.mpr
      change dist y (a : EuclideanSpace ℝ (Fin N)) ≤ 2 * d a
      linarith
  choose C hC using hlocal
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover
    (fun a : K => ball (a : EuclideanSpace ℝ (Fin N)) (d a))
    (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hd ⟨x, hx⟩)⟩)
  obtain ⟨B, hB⟩ := Finite.bddAbove_range (fun a : ↥t => C a.val)
  refine ⟨B, ?_⟩
  intro x hx
  obtain ⟨a, hat, hax⟩ := mem_iUnion₂.mp (ht hx)
  exact (hC a x hax).trans (hB (mem_range_self (⟨a, hat⟩ : ↥t)))
