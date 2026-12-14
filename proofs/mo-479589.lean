import OMAStatements.S_mo_479589
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_479589

theorem OMA.solution : type_of% @OMA.S_mo_479589.main := by
  constructor
  · intro G X _ _
    constructor
    · intro hinj g x h
      have hp : (g, x) = ((1 : G), x) := hinj (by
        change (g • x, x) = ((1 : G) • x, x)
        rw [one_smul, h])
      exact congrArg Prod.fst hp
    · intro hstab p q h
      rcases p with ⟨g, x⟩
      rcases q with ⟨k, y⟩
      have hxy : x = y := congrArg Prod.snd h
      subst y
      have hsmul : g • x = k • x := congrArg Prod.fst h
      have hfix : (k⁻¹ * g) • x = x := by
        rw [mul_smul, hsmul, ← mul_smul, inv_mul_cancel, one_smul]
      have hkg : k = g := inv_mul_eq_one.mp (hstab (k⁻¹ * g) x hfix)
      subst k
      rfl
  · intro G _
    constructor
    · intro hinj
      refine ⟨fun g k => ?_⟩
      have hp : (g, PUnit.unit) = (k, PUnit.unit) := hinj rfl
      exact congrArg Prod.fst hp
    · intro hsub p q h
      exact Prod.ext (hsub.elim p.1 q.1) (congrArg Prod.fst h)
