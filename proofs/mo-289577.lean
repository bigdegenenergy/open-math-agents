import OMAStatements.S_mo_289577
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open OMA.S_mo_289577

namespace OMA.P_mo_289577

theorem coboundary_sq {I G : Type*} [AddCommGroup G]
    (f : I → I → I → G) (i j k l m : I) :
    cech3 (cech2 f) i j k l m = 0 := by
  unfold cech3 cech2
  abel

end OMA.P_mo_289577

open OMA.P_mo_289577

theorem OMA.solution : type_of% @OMA.S_mo_289577.main := by
  intro I c cLift rLift hc hLift hReal
  classical
  have hEven (i j k l : I) : ∃ n : ℤ, cech2 cLift i j k l = 2 * n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    simpa only [cech2, Int.cast_sub, Int.cast_add, hLift] using hc i j k l
  choose β hβ using hEven
  have hβclosed (i j k l m : I) : cech3 β i j k l m = 0 := by
    have h := coboundary_sq cLift i j k l m
    unfold cech3 at h ⊢
    linarith only [h, hβ j k l m, hβ i k l m, hβ i j l m, hβ i j k m, hβ i j k l]
  have hDiff (i j k : I) : ∃ n : ℤ, (c i j k).val - cLift i j k = 2 * n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, hLift, sub_self]
  choose n hn using hDiff
  choose m hm using hReal
  let b (i j k : I) : ℤ := m i j k + n i j k
  have hb (i j k : I) : rLift i j k = (cLift i j k : ℝ) / 2 + (b i j k : ℝ) := by
    have hh := congrArg (fun z : ℤ => (z : ℝ)) (hn i j k)
    push_cast at hh ⊢
    simp only [b, Int.cast_add]
    have h := hm i j k
    change rLift i j k - (ZMod.val (c i j k) : ℝ) / 2 = (m i j k : ℝ) at h
    linarith only [hh, h]
  let d (i j k l : I) : ℤ := β i j k l + cech2 b i j k l
  refine ⟨β, d, fun i j k l => (hβ i j k l).symm, hβclosed, ?_, ?_, ⟨b, ?_⟩⟩
  · intro i j k l
    have hh := congrArg (fun z : ℤ => (z : ℝ)) (hβ i j k l)
    unfold d cech2 at hh ⊢
    push_cast at hh ⊢
    rw [hb j k l, hb i k l, hb i j l, hb i j k]
    linarith only [hh]
  · intro i j k l m
    have h₁ := hβclosed i j k l m
    have h₂ := coboundary_sq b i j k l m
    unfold cech3 at h₁ h₂ ⊢
    dsimp only [d]
    linarith only [h₁, h₂]
  · intro i j k l
    dsimp only [d]
    abel
