import OMAStatements.S_mo_383949
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_383949

namespace OMA.P_mo_383949

theorem part1 (R : Type) [CommRing R] (H : CohomGrading R)
    (S₁ S₂ S : Type) [CommRing S₁] [CommRing S₂] [CommRing S]
    (G₁ : GysinData H S₁) (G₂ : GysinData H S₂) (G : GysinData H S)
    (C : GysinSumCover G₁ G₂ G) :
    ∃ c : R, H.deg c 0 ∧ G₁.euler * G₂.euler = c * G.euler := by
  apply G.gysin_exact
  · have h := H.deg_mul G₁.euler_deg G₂.euler_deg
    have e : 2 * G₁.rank + 2 * G₂.rank = 2 * G.rank := by rw [C.rank_eq]; ring
    rw [e] at h
    exact h
  · rw [map_mul]
    apply C.cup_vanish
    · rw [C.res₁_comp]; exact G₁.pull_euler
    · rw [C.res₂_comp]; exact G₂.pull_euler

end OMA.P_mo_383949

theorem OMA.solution : type_of% @OMA.S_mo_383949.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ H S₁ S₂ S _ _ _ G₁ G₂ G C
    exact OMA.P_mo_383949.part1 R H S₁ S₂ S G₁ G₂ G C
  · intro R _ H S _ G sec hsec
    rw [← hsec G.euler, G.pull_euler, map_zero]
  · intro RB _ HB S₁ S₂ S _ _ _ G₁ G₂ G C hint RT _ fStar hf htf RX _ gStar
    obtain ⟨c, hc, he⟩ := OMA.P_mo_383949.part1 RB HB S₁ S₂ S G₁ G₂ G C
    obtain ⟨k, rfl⟩ := hint c hc
    have h1 : ((k - 1 : ℤ) : RT) * fStar G.euler = 0 := by
      have := congrArg fStar he
      rw [map_mul, map_mul, map_intCast, ← hf] at this
      push_cast
      rw [sub_mul, one_mul, ← this, sub_self]
    have hk : k = 1 := by have := htf _ h1; omega
    subst hk
    rw [← map_mul, he, Int.cast_one, one_mul]
