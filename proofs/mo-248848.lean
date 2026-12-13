import OMAStatements.S_mo_248848
import Mathlib.Algebra.GroupWithZero.Action.Basic
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_248848

theorem OMA.solution : type_of% @OMA.S_mo_248848.main := by
  classical
  intro Γ V C0 C1 C2 _ _ _ _ _ _ _ _ _ i d0 d1 hi h0 _ hinj hex0 hex1 hac
  dsimp only
  have deltaSub (g : Γ) (x y : C0) :
      g • (x - y) - (x - y) = (g • x - x) - (g • y - y) := by
    rw [smul_sub]
    abel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c
    constructor
    · rintro ⟨hfix, hclosed⟩
      obtain ⟨v, rfl⟩ := (hex0 c).mp hclosed
      exact ⟨v, fun g => hinj ((hi g v).trans (hfix g)), rfl⟩
    · rintro ⟨v, hfix, rfl⟩
      exact ⟨fun g => (hi g v).symm.trans (congrArg i (hfix g)),
        (hex0 (i v)).mpr ⟨v, rfl⟩⟩
  · intro α hfix hclosed
    obtain ⟨f, hf⟩ := (hex1 α).mp hclosed
    have hlift (g : Γ) : ∃ v, i v = g • f - f := by
      apply (hex0 _).mp
      rw [map_sub, h0, hf, hfix, sub_self]
    choose z hz using hlift
    refine ⟨z, ?_, f, hf, hz⟩
    intro g h
    apply hinj
    rw [map_add, hi, hz, hz, hz, mul_smul, smul_sub]
    abel
  · intro z hz
    have hw : IsCocycle (fun g => i (z g)) := by
      intro g h
      change i (z (g * h)) = g • i (z h) + i (z g)
      rw [hz, map_add, hi]
    obtain ⟨f, hf⟩ := hac _ hw
    change ∀ g : Γ, i (z g) = g • f - f at hf
    refine ⟨d0 f, ?_, (hex1 _).mpr ⟨f, rfl⟩, f, rfl, hf⟩
    intro g
    have hzero := (hex0 (i (z g))).mpr ⟨z g, rfl⟩
    rw [hf g, map_sub, h0] at hzero
    exact sub_eq_zero.mp hzero
  · rintro α₁ α₂ z₁ z₂ ⟨f₁, hf₁, hz₁⟩ ⟨f₂, hf₂, hz₂⟩
    refine ⟨f₁ + f₂, by rw [map_add, hf₁, hf₂], ?_⟩
    intro g
    rw [map_add, hz₁, hz₂, smul_add]
    abel
  · rintro α₁ α₂ z₁ z₂ ⟨f₁, hf₁, hz₁⟩ ⟨f₂, hf₂, hz₂⟩
    let x := f₁ - f₂
    have hx : d0 x = α₁ - α₂ := by
      rw [show x = f₁ - f₂ from rfl, map_sub, hf₁, hf₂]
    have hz (g : Γ) : i (z₁ g - z₂ g) = g • x - x := by
      rw [show x = f₁ - f₂ from rfl, map_sub, hz₁, hz₂, deltaSub]
    constructor
    · rintro ⟨f, hfix, hf⟩
      have hzero : d0 (x - f) = 0 := by rw [map_sub, hx, hf, sub_self]
      obtain ⟨v, hv⟩ := (hex0 _).mp hzero
      refine ⟨v, fun g => hinj ?_⟩
      rw [hz, map_sub, hi, hv, deltaSub g x f, hfix, sub_self, sub_zero]
    · rintro ⟨v, hv⟩
      change ∀ g : Γ, z₁ g - z₂ g = g • v - v at hv
      refine ⟨x - i v, ?_, ?_⟩
      · intro g
        have heq := hz g
        rw [hv g, map_sub, hi] at heq
        apply sub_eq_zero.mp
        rw [deltaSub, ← heq, sub_self]
      · rw [map_sub, hx, (hex0 (i v)).mpr ⟨v, rfl⟩, sub_zero]
