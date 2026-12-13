import OMAStatements.S_mo_229455
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_229455

namespace OMA.P_mo_229455

theorem yoneda_exists (E : FourTermExact) (w : E.W.obj 0)
    (hw : E.W.d 0 w = (E.W.inst 1).zero) :
    ∃ z y x, IsYonedaLift E w z y x ∧ E.X.d 2 x = (E.X.inst 3).zero := by
  obtain ⟨z, hz⟩ := E.delta_surj 0 w
  obtain ⟨y, hy⟩ := E.exact_Z 1 (E.Z.d 0 z) (by rw [E.delta.comm, hz, hw])
  obtain ⟨x, hx⟩ := E.exact_Y 2 (E.Y.d 1 y) (by rw [E.v.comm, hy, E.Z.d_comp])
  refine ⟨z, y, x, ⟨hz, hy, hx⟩, E.u_inj 3 _ ?_⟩
  rw [E.u.comm, hx, E.Y.d_comp]

theorem yoneda_eq (E : FourTermExact) (w : E.W.obj 0)
    (z₁ : E.Z.obj 0) (y₁ : E.Y.obj 1) (x₁ : E.X.obj 2)
    (z₂ : E.Z.obj 0) (y₂ : E.Y.obj 1) (x₂ : E.X.obj 2)
    (h₁ : IsYonedaLift E w z₁ y₁ x₁) (h₂ : IsYonedaLift E w z₂ y₂ x₂) :
    InH2Eq E.X x₁ x₂ := by
  letI := E.Z.inst 0
  letI := E.Z.inst 1
  letI := E.W.inst 0
  letI := E.Y.inst 0
  letI := E.Y.inst 1
  letI := E.Y.inst 2
  letI := E.X.inst 1
  letI := E.X.inst 2
  rcases h₁ with ⟨hz₁, hy₁, hx₁⟩
  rcases h₂ with ⟨hz₂, hy₂, hx₂⟩
  obtain ⟨r, hr⟩ := E.exact_Z 0 (z₁ - z₂) (by
    change E.delta.f 0 (z₁ - z₂) = 0
    rw [map_sub, hz₁, hz₂, sub_self])
  obtain ⟨s, hs⟩ := E.exact_Y 1 (y₁ - y₂ - E.Y.d 0 r) (by
    change E.v.f 1 (y₁ - y₂ - E.Y.d 0 r) = 0
    rw [map_sub, map_sub, hy₁, hy₂, E.v.comm, hr, map_sub, sub_self])
  refine ⟨s, sub_eq_zero.mp (E.u_inj 2 _ ?_)⟩
  rw [map_sub, map_sub, hx₁, hx₂, E.u.comm, hs, map_sub, map_sub, E.Y.d_comp]
  change E.Y.d 1 y₁ - E.Y.d 1 y₂ - (E.Y.d 1 y₁ - E.Y.d 1 y₂ - 0) = 0
  rw [sub_zero, sub_self]

theorem transgression_eq (K : Bicomplex) (k01 : K.obj 0 1) (k10 : K.obj 1 0)
    (k01' : K.obj 0 1) (k10' : K.obj 1 0)
    (h : IsTransgressionLift K k01 k10) (h' : IsTransgressionLift K k01' k10')
    (he : InE2_01_Eq K k01 k01') :
    K.dv 2 0 (K.dh 1 0 k10) = (K.inst 2 1).zero ∧
    K.dh 2 0 (K.dh 1 0 k10) = (K.inst 3 0).zero ∧
    InE2_20_Eq K (K.dh 1 0 k10) (K.dh 1 0 k10') := by
  letI := K.inst 0 0
  letI := K.inst 0 1
  letI := K.inst 1 0
  letI := K.inst 1 1
  letI := K.inst 2 0
  letI := K.inst 2 1
  obtain ⟨_, hv⟩ := h
  obtain ⟨_, hv'⟩ := h'
  obtain ⟨s, hs⟩ := he
  refine ⟨?_, K.dh_sq 1 0 k10, k10 - k10' + K.dh 0 0 s, ?_, ?_⟩
  · rw [K.comm, hv, map_neg, K.dh_sq]
    exact neg_zero
  · change K.dv 1 0 (k10 - k10' + K.dh 0 0 s) = 0
    rw [map_add, map_sub, hv, hv', K.comm]
    calc
      _ = -(K.dh 0 1 k01 - K.dh 0 1 k01') + K.dh 0 1 (K.dv 0 0 s) := by abel
      _ = 0 := by rw [← map_sub, hs, neg_add_cancel]
  · change K.dh 1 0 k10 - K.dh 1 0 k10' = K.dh 1 0 (k10 - k10' + K.dh 0 0 s)
    rw [map_add, map_sub, K.dh_sq]
    exact (add_zero _).symm

end OMA.P_mo_229455

open OMA.P_mo_229455

theorem OMA.solution : type_of% @OMA.S_mo_229455.main := by
  intro E K L
  refine ⟨yoneda_exists E, yoneda_eq E, transgression_eq K, ?_⟩
  intro w z y x hl
  letI := K.inst 1 0
  letI := K.inst 2 0
  letI := K.inst 1 1
  rcases hl with ⟨_, hy, hx⟩
  have ht : IsTransgressionLift K (L.b 0 z) (-(L.a 1 y)) := by
    refine ⟨L.b_dv 0 z, ?_⟩
    change K.dv 1 0 (-(L.a 1 y)) = -(K.dh 0 1 (L.b 0 z))
    rw [map_neg, L.dv_a, hy, L.b_dh]
  have hc : K.dh 1 0 (-(L.a 1 y)) = -(L.iota 2 x) := by
    rw [map_neg, ← L.a_dh, ← hx, L.a_u]
  refine ⟨ht, hc, ?_⟩
  intro k01 k10 hk he
  rw [← hc]
  exact (transgression_eq K k01 k10 (L.b 0 z) (-(L.a 1 y)) hk ht he).2.2
