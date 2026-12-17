import OMAStatements.S_mo_70151
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open OMA.S_mo_70151

namespace OMA.P_mo_70151

variable {V₀ V₁ : Type} [AddCommGroup V₀] [AddCommGroup V₁]

lemma comm_opp (C : SuperCirc V₀ V₁) : commBracket (oppCirc C) = commBracket C := by
  cases C with
  | mk c00 c01 c10 c11 =>
    simp only [commBracket, oppCirc, SuperCirc.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext a b <;>
      simp only [AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.neg_apply,
        AddMonoidHom.flip_apply] <;> abel

lemma right_lie (C : SuperCirc V₀ V₁) (h : IsRightPreLie C) : IsSuperLie (commBracket C) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp only [commBracket, AddMonoidHom.add_apply, AddMonoidHom.sub_apply,
      AddMonoidHom.neg_apply, AddMonoidHom.flip_apply, map_add, map_sub, map_neg]
  · abel
  · abel
  · abel
  · rename_i a b c
    linear_combination (norm := abel1) -h1 a b c - h1 b c a - h1 c a b
  · rename_i a b c
    linear_combination (norm := abel1) -h4 c a b - h2 a b c - h2 b a c
  · rename_i a b c
    linear_combination (norm := abel1) -h3 a b c + h5 b a c - h5 c a b
  · rename_i a b c
    linear_combination (norm := abel1) -h6 a b c - h6 b c a - h6 c a b

lemma right_opp (C : SuperCirc V₀ V₁) (h : IsRightPreLie C) : IsLeftPreLie (oppCirc C) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro a b c <;>
    simp only [oppCirc, AddMonoidHom.add_apply, AddMonoidHom.sub_apply,
      AddMonoidHom.neg_apply, AddMonoidHom.flip_apply, map_add, map_sub, map_neg]
  · first
    | linear_combination (norm := abel1) h1 c b a
    | linear_combination (norm := abel1) -h1 c b a
  · first
    | linear_combination (norm := abel1) h4 c b a
    | linear_combination (norm := abel1) -h4 c b a
  · first
    | linear_combination (norm := abel1) h2 c a b
    | linear_combination (norm := abel1) -h2 c a b
  · first
    | linear_combination (norm := abel1) h5 c a b
    | linear_combination (norm := abel1) -h5 c a b
  · first
    | linear_combination (norm := abel1) h3 c b a
    | linear_combination (norm := abel1) -h3 c b a
  · first
    | linear_combination (norm := abel1) h6 c b a
    | linear_combination (norm := abel1) -h6 c b a

lemma left_opp (C : SuperCirc V₀ V₁) (h : IsLeftPreLie C) : IsRightPreLie (oppCirc C) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro a b c <;>
    simp only [oppCirc, AddMonoidHom.add_apply, AddMonoidHom.sub_apply,
      AddMonoidHom.neg_apply, AddMonoidHom.flip_apply, map_add, map_sub, map_neg]
  · first
    | linear_combination (norm := abel1) h1 c b a
    | linear_combination (norm := abel1) -h1 c b a
  · first
    | linear_combination (norm := abel1) h3 b c a
    | linear_combination (norm := abel1) -h3 b c a
  · first
    | linear_combination (norm := abel1) h5 c b a
    | linear_combination (norm := abel1) -h5 c b a
  · first
    | linear_combination (norm := abel1) h2 c b a
    | linear_combination (norm := abel1) -h2 c b a
  · first
    | linear_combination (norm := abel1) h4 b c a
    | linear_combination (norm := abel1) -h4 b c a
  · first
    | linear_combination (norm := abel1) h6 c b a
    | linear_combination (norm := abel1) -h6 c b a

lemma lie_deriv (B : SuperCirc V₀ V₁) (hB : IsSuperLie B) (m : V₀) :
    IsDgLieDerivation B m ∧
    (B.c00 m m = 0 →
      (∀ a : V₀, B.c01 m (B.c00 m a) + B.c01 m (B.c00 m a) = 0) ∧
      (∀ a : V₁, B.c00 m (B.c01 m a) + B.c00 m (B.c01 m a) = 0)) := by
  obtain ⟨s1, s2, s3, j4, j5, j6, j7⟩ := hB
  have s2' : ∀ (b : V₁) (a : V₀), B.c10 b a = -B.c01 a b := by
    intro b a; rw [s2]; simp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a b
    have J := j4 m a b
    rw [s1 b m, s2 b] at J
    linear_combination (norm := abel1) J
  · intro a b
    have J := j5 m a b
    rw [s2' b m, s3 b, map_neg] at J
    linear_combination (norm := abel1) J
  · intro a b
    have J := j5 m b a
    rw [s2 b a, s2' a m, map_neg, map_neg, s1 b] at J
    linear_combination (norm := abel1) -J
  · intro a b
    have J := j6 m a b
    rw [s2' b m, s2' b, map_neg] at J
    linear_combination (norm := abel1) J
  · intro h0
    refine ⟨fun a => ?_, fun a => ?_⟩
    · have J := j4 m m a
      rw [s1 a m, h0, map_zero] at J
      simpa using J
    · have J := j5 m m a
      rw [s2' a m, h0, map_zero, map_neg] at J
      simpa [sub_eq_add_neg] using J

lemma part1 (C : SuperCirc V₀ V₁) :
      (IsRightPreLie C →
        IsSuperLie (commBracket C) ∧
        IsLeftPreLie (oppCirc C) ∧
        commBracket (oppCirc C) = commBracket C ∧
        ∀ m : V₀,
          IsDgLieDerivation (commBracket C) m ∧
          (C.c00 m m = 0 →
            (∀ a : V₀, (commBracket C).c01 m ((commBracket C).c00 m a) +
              (commBracket C).c01 m ((commBracket C).c00 m a) = 0) ∧
            (∀ a : V₁, (commBracket C).c00 m ((commBracket C).c01 m a) +
              (commBracket C).c00 m ((commBracket C).c01 m a) = 0))) ∧
      (IsLeftPreLie C →
        IsSuperLie (commBracket C) ∧
        IsRightPreLie (oppCirc C) ∧
        commBracket (oppCirc C) = commBracket C) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hL := right_lie C h
    refine ⟨hL, right_opp C h, comm_opp C, fun m => ?_⟩
    obtain ⟨d1, d2⟩ := lie_deriv _ hL m
    refine ⟨d1, fun h0 => d2 ?_⟩
    simp [commBracket, h0]
  · have hR := left_opp C h
    have hL := right_lie _ hR
    rw [comm_opp] at hL
    exact ⟨hL, hR, comm_opp C⟩

end OMA.P_mo_70151

open OMA.P_mo_70151 in
theorem OMA.solution : type_of% @OMA.S_mo_70151.main := by
  refine ⟨fun V₀ V₁ _ _ C => part1 C, ?_, ?_, ?_⟩
  · intro R _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c; simp only [cupProd]; ext1 <;> simp only <;> ring
    · intro a; simp [cupProd]
    · intro a₀ b₀ b₁; simp only [cupProd]; ext1 <;> simp only <;> ring
    · intro a₁ b₁; simp [cupProd]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
        simp [circPoly, Polynomial.derivative_mul] <;> ring
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
        simp [commBracket, circPoly, Polynomial.derivative_mul] <;> ring
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
        simp [commBracket, circPoly, Polynomial.derivative_mul] <;> ring
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
        simp [circExt, Polynomial.derivative_mul] <;> ring
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
        simp [commBracket, circExt, Polynomial.derivative_mul] <;> ring
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
        simp [commBracket, circExt, Polynomial.derivative_mul] <;> ring
  · intro R _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a; simp [koszulPhi]
    · simp [koszulPhi]
    · intro a b; simp only [koszulPhi, cupProd]; ext1 <;> simp only <;> ring
    · intro a b
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [commBracket, circExt, circPoly] <;> ring
    · intro a b
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [oppCirc, circExt, circPoly] <;> ring
  · intro R _ _ α β hα _ h
    have h1 := h 1 Polynomial.X
    simp [circExt, circPoly] at h1
    exact hα (Polynomial.C_eq_zero.mp h1.symm)
