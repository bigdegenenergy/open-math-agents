import OMAStatements.S_mo_297232
import Mathlib.Tactic

open OMA.S_mo_297232

theorem OMA.solution : type_of% @OMA.S_mo_297232.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    rcases x with ⟨x0, x1, x2, x11, x21, x22⟩
    rcases y with ⟨y0, y1, y2, y11, y21, y22⟩
    rcases z with ⟨z0, z1, z2, z11, z21, z22⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [ChowGr24.add, ChowGr24.mul, schub1] <;>
      congr 1 <;> ring
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro c h
    have h12 := h ⟨1, 0, 0, 0, 0, 0⟩ rfl
    have h13 := h ⟨0, 1, 0, 0, 0, 0⟩ rfl
    have h14 := h ⟨0, 0, 1, 0, 0, 0⟩ rfl
    have h23 := h ⟨0, 0, 0, 1, 0, 0⟩ rfl
    have h24 := h ⟨0, 0, 0, 0, 1, 0⟩ rfl
    have h34 := h ⟨0, 0, 0, 0, 0, 1⟩ rfl
    simp [linearForm] at h12 h13 h14 h23 h24 h34
    cases c
    simp_all
  · refine ⟨⟨1, 1, 0, 0, 1, 1⟩, ⟨1, -1, 0, 0, -1, 1⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro h
      have h12 := congrArg PluckerVec.p12 h
      change (1 : Int) = 0 at h12
      omega
    · intro h
      have h12 := congrArg PluckerVec.p12 h
      change (1 : Int) = 0 at h12
      omega
    · intro a b ha _ h
      have h12 := congrArg PluckerVec.p12 h
      have h13 := congrArg PluckerVec.p13 h
      change a * 1 = b * 1 at h12
      change a * 1 = b * (-1) at h13
      omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p h23 h24 h34
      simp [pluckerQuadric, h23, h24, h34]
    · intro p h12 h13 h14
      simp [pluckerQuadric, h12, h13, h14]
    · rintro ⟨p12, p13, p14, p23, p24, p34⟩ h23 h24 h34 h12 h13 h14
      simp_all
    · intro h
      have h2 := congrArg ChowGr24.c2 h
      change (1 : Int) = 0 at h2
      omega
    · intro h
      have h11 := congrArg ChowGr24.c11 h
      change (1 : Int) = 0 at h11
      omega
