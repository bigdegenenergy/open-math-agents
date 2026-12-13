import OMAStatements.S_mo_203860
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_203860

namespace OMA.P_mo_203860

lemma preservesZero {A : Type} [AddCommGroup A] {f : A → A}
    (hf : ∀ u v, f (u + v) = f u + f v) : f 0 = 0 :=
  (AddMonoidHom.mk' f hf).map_zero

lemma preservesSub {A : Type} [AddCommGroup A] {f : A → A}
    (hf : ∀ u v, f (u + v) = f u + f v) (u v : A) :
    f (u - v) = f u - f v :=
  map_sub (AddMonoidHom.mk' f hf) u v

end OMA.P_mo_203860

open OMA.P_mo_203860

theorem OMA.solution : type_of% @OMA.S_mo_203860.main := by
  intro R A B X G _ _ _ _ _ br prolong σStar actA actB hp ha he
  rcases hp with ⟨hpDer, hpAdd, hpSmul, hpBr⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro D E hD hE
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      simp only [commBracket, hD.1, hE.1]
      abel
    · intro c u
      simp only [commBracket, hD.2.1, hE.2.1, smul_sub]
    · intro u v
      simp only [commBracket, hD.1, hE.1, hD.2.2, hE.2.2, sub_mul, mul_sub]
      abel
  · intro D u
    simp [commBracket]
  · intro D E F hD hE hF u
    simp only [commBracket, preservesSub hD.1, preservesSub hE.1, preservesSub hF.1]
    abel
  · intro D hD
    refine ⟨preservesZero hD.1, ?_, ?_, ?_⟩
    · have h := hD.2.2 (1 : A) 1
      simp only [one_mul, mul_one] at h
      exact (add_left_cancel ((add_zero (D 1)).trans h)).symm
    · intro u v hu hv
      simp [hD.1, hD.2.2, hu, hv]
    · intro c u hu
      simp [hD.2.1, hu]
  · intro f
    simpa using hpSmul (0 : R) (0 : X) (σStar f)
  · intro x y hx hy f
    rw [hpAdd, hx f, hy f, add_zero]
  · intro c x hx f
    rw [hpSmul, hx f, smul_zero]
  · intro x hx f
    have h := hpAdd x (-x) (σStar f)
    have hz : prolong 0 (σStar f) = 0 := by
      simpa using hpSmul (0 : R) (0 : X) (σStar f)
    simpa only [add_neg_cancel, hz, hx f, zero_add] using h.symm
  · intro x y hx hy f
    rw [hpBr, commBracket, hx f, hy f,
      preservesZero (hpDer x).1, preservesZero (hpDer y).1, sub_self]
  · intro D E hD hE g u
    simp only [commBracket, hD g, hE g, preservesSub (ha g)]
  · intro D hD f hf g
    rw [he, hD g, hf, preservesZero (ha g)]
