import OMAReductions.R_mo_506936_R1
import Mathlib.Topology.Separation.DisjointCover

/-! Credit: @bigdegenenergy. -/

open Bundle Set TopologicalSpace
open scoped Topology

theorem OMA.solution : OMA.R_mo_506936_R1.H1 := by
  classical
  intro X _ _ _ k hk E _ _ _ _ _ _
  let F := Fin k → ℂ
  let e (a : X) := trivializationAt F E a
  have hcover : IsOpenCover (fun a : X => (⟨(e a).baseSet, (e a).open_baseSet⟩ : Opens X)) :=
    IsOpenCover.of_sets (fun a => (e a).open_baseSet)
      (iUnion_eq_univ_iff.mpr fun a => ⟨a, mem_baseSet_trivializationAt F E a⟩)
  obtain ⟨n, W, hW, hcov, hdisj⟩ := hcover.exists_finite_nonempty_disjoint_clopen_cover
  have hsub (i : Fin n) : ∃ a : X, (W i : Set X) ⊆ (e a).baseSet := (hW i).2
  choose a ha using hsub
  have hmem (x : X) : ∃ i : Fin n, x ∈ (W i : Set X) :=
    mem_iUnion.mp (hcov (mem_univ x))
  choose j hj using hmem
  have hj_eq {x : X} {i : Fin n} (hx : x ∈ (W i : Set X)) : j x = i := by
    by_contra h
    exact (Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hdisj h))) (hj x) hx
  let v : F := fun _ => 1
  have hv : v ≠ 0 := by
    intro h
    have he := congrFun h ⟨0, hk⟩
    exact one_ne_zero he
  let s (x : X) : E x := (e (a (j x))).symm x v
  refine ⟨s, continuous_iff_continuousAt.mpr ?_, ?_⟩
  · intro x
    let i := j x
    have hx : x ∈ (W i : Set X) := hj x
    have hlocal : ContinuousAt (fun y : X => (⟨y, (e (a i)).symm y v⟩ : TotalSpace F E)) x := by
      have hpair : Continuous (fun y : X => (y, v)) := continuous_id.prodMk continuous_const
      have hmap : MapsTo (fun y : X => (y, v)) (e (a i)).baseSet ((e (a i)).baseSet ×ˢ univ) :=
        fun y hy => ⟨hy, mem_univ v⟩
      exact ((e (a i)).continuousOn_symm.comp hpair.continuousOn hmap).continuousAt
        ((e (a i)).open_baseSet.mem_nhds (ha i hx))
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [(W i).isOpen.mem_nhds hx] with y hy
    change (⟨y, (e (a (j y))).symm y v⟩ : TotalSpace F E) = ⟨y, (e (a i)).symm y v⟩
    rw [hj_eq hy]
  · intro x
    have hx : x ∈ (e (a (j x))).baseSet := ha (j x) (hj x)
    change (e (a (j x))).symm x v ≠ 0
    rw [← (e (a (j x))).linearEquivAt_symm_apply (R := ℂ) x hx v]
    intro hz
    apply hv
    exact ((e (a (j x))).linearEquivAt ℂ x hx).symm.injective (hz.trans (map_zero _).symm)
