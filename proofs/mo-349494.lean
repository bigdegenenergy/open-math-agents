import OMAStatements.S_mo_349494

open OMA.S_mo_349494
open scoped BigOperators

namespace OMA.P_mo_349494

variable {R C : Type} [CommRing R] [Fintype C] [PartialOrder C]

lemma boundary_apply (K : CellularIncidence C) (M : C → ModuleCat R)
    (transfer : ∀ s t, M s →ₗ[R] M t) (n : ℕ)
    (x : (s : Cells K.dim (n + 1)) → M s.val) (t : Cells K.dim n) :
    cellularBoundary K M transfer n x t =
      ∑ s : Cells K.dim (n + 1), K.sign n s t • transfer s.val t.val (x s) := by
  simp [cellularBoundary, LinearMap.sum_apply]

lemma transfer_trans (L : LocalCoefficients R C) {t u s : C} (h : t ≤ u) (k : u ≤ s)
    (x : L.sections s) :
    sectionTransfer L u t (sectionTransfer L s u x) = sectionTransfer L s t x := by
  simpa [sectionTransfer, h, k, h.trans k, LinearEquiv.symm_trans_apply] using
    congrArg (fun e : L.sections t ≃ₗ[R] L.sections s => e.symm x)
      (L.restriction_trans h k)

lemma section_boundary_squared (K : CellularIncidence C) (L : LocalCoefficients R C)
    (n : ℕ) : (sectionBoundary K L n).comp (sectionBoundary K L (n + 1)) = 0 := by
  classical
  apply LinearMap.ext
  intro x
  funext t
  change sectionBoundary K L n (sectionBoundary K L (n + 1) x) t = 0
  simp only [boundary_apply]
  calc
    _ = ∑ u : Cells K.dim (n + 1), ∑ s : Cells K.dim (n + 2),
        (K.sign n u t * K.sign (n + 1) s u) • sectionTransfer L s.val t.val (x s) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : t.val ≤ u.val
      · by_cases k : u.val ≤ s.val
        · rw [map_zsmul, smul_smul, transfer_trans L h k]
        · simp [K.nonface (n + 1) s u k]
      · simp [K.nonface n u t h]
    _ = ∑ s : Cells K.dim (n + 2), ∑ u : Cells K.dim (n + 1),
        (K.sign n u t * K.sign (n + 1) s u) • sectionTransfer L s.val t.val (x s) :=
      Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      rw [← Finset.sum_smul, K.cancellation n s t, zero_smul]

lemma evaluation_commutes (K : CellularIncidence C) (L : LocalCoefficients R C)
    (P : PointFibers L) (p : ∀ c, P.points c) (n : ℕ) :
    (stratumEval K P p n).toLinearMap.comp (sectionBoundary K L n) =
      (pointBoundary K P p n).comp (stratumEval K P p (n + 1)).toLinearMap := by
  classical
  apply LinearMap.ext
  intro x
  funext t
  change P.eval t.val (p t.val) (sectionBoundary K L n x t) =
    pointBoundary K P p n (fun s => P.eval s.val (p s.val) (x s)) t
  simp only [boundary_apply, map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : t.val ≤ s.val
  · simp [sectionTransfer, pointTransfer, closedEval, h, L.restriction_refl]
  · simp [sectionTransfer, pointTransfer, h]

lemma line_cycles (f : ℤ → R) : (∀ i, lineBoundary f i = 0) ↔ ∃ a : R, ∀ i, f i = a := by
  constructor
  · intro h
    have period : Function.Periodic f 1 := by
      intro i
      have eq := sub_eq_zero.mp (h (i + 1))
      rw [add_sub_cancel_right] at eq
      exact eq.symm
    exact ⟨f 0, fun i => by simpa using period.int_mul_eq i⟩
  · rintro ⟨a, h⟩ i
    simp [lineBoundary, h]

lemma finite_line_cycle (f : ℤ → R) (hs : (Function.support f).Finite)
    (h : ∀ i, lineBoundary f i = 0) : f = 0 := by
  obtain ⟨a, ha⟩ := (line_cycles f).mp h
  obtain ⟨b, hb⟩ := hs.bddAbove
  have hz : f (b + 1) = 0 := by
    by_contra hn
    have hle : b + 1 ≤ b := hb hn
    omega
  funext i
  exact (ha i).trans ((ha (b + 1)).symm.trans hz)

end OMA.P_mo_349494

theorem OMA.solution : type_of% @OMA.S_mo_349494.main := by
  intro R C _ _ _ _ K L
  exact ⟨OMA.P_mo_349494.section_boundary_squared K L,
    OMA.P_mo_349494.evaluation_commutes K L,
    OMA.P_mo_349494.line_cycles,
    OMA.P_mo_349494.finite_line_cycle⟩
