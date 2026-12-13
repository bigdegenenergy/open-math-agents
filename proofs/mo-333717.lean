import OMAStatements.S_mo_333717
import Mathlib.Topology.Algebra.Indicator

open OMA.S_mo_333717

theorem OMA.solution : type_of% @OMA.S_mo_333717.main := by
  classical
  intro X _ R _ _ _ _ h
  rw [← preconnectedSpace_iff_univ, preconnectedSpace_iff_clopen] at h
  push Not at h
  obtain ⟨s, hs, hs_nonempty, hs_univ⟩ := h
  obtain ⟨x, hx⟩ := hs_nonempty
  have hy_exists : ∃ y, y ∉ s := by
    by_contra! hall
    exact hs_univ (Set.eq_univ_iff_forall.mpr hall)
  obtain ⟨y, hy⟩ := hy_exists
  let e : C(X, R) :=
    ⟨s.indicator (fun _ => 1), hs.continuous_indicator continuous_const⟩
  have he_in (z : X) (hz : z ∈ s) : e z = 1 := by
    change s.indicator (fun _ => (1 : R)) z = 1
    simp [hz]
  have he_out (z : X) (hz : z ∉ s) : e z = 0 := by
    change s.indicator (fun _ => (1 : R)) z = 0
    simp [hz]
  refine ⟨e, ?_, ?_, ?_⟩
  · ext z
    rw [ContinuousMap.mul_apply]
    by_cases hz : z ∈ s
    · simp [he_in z hz]
    · simp [he_out z hz]
  · intro k _ hk
    have hkx := congrArg (fun f : C(X, R) => f x) hk
    exact (one_ne_zero : (1 : R) ≠ 0) (by simpa [he_in x hx] using hkx)
  · rintro ⟨r, hr⟩
    have hrx : (1 : R) = r := by
      simpa [he_in x hx] using congrArg (fun f : C(X, R) => f x) hr
    have hry : (0 : R) = r := by
      simpa [he_out y hy] using congrArg (fun f : C(X, R) => f y) hr
    exact one_ne_zero (hrx.trans hry.symm)
