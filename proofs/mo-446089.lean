import OMAStatements.S_mo_446089
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open OMA.S_mo_446089

theorem OMA.solution : type_of% @OMA.S_mo_446089.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g γ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      refine Prod.ext rfl (funext fun i => ?_)
      change x.2 i + y.2 i + (x.1 + y.1) * γ i =
        (x.2 i + x.1 * γ i) + (y.2 i + y.1 * γ i)
      ring
    · intro x
      refine Prod.ext rfl (funext fun i => ?_)
      change x.2 i + x.1 * γ i + x.1 * (-γ i) = x.2 i
      ring
    · intro x
      refine Prod.ext rfl (funext fun i => ?_)
      change x.2 i + x.1 * (-γ i) + x.1 * γ i = x.2 i
      ring
    · refine Prod.ext rfl (funext fun i => ?_)
      change 0 + (2 - 2 * (g : Int)) * (-γ i) = (2 * (g : Int) - 2) * γ i
      ring
  · intro g hg
    let i : Fin (2 * g) := ⟨0, by omega⟩
    refine ⟨fun _ => 1, fun he => ?_⟩
    have hi := congrArg (fun x : BundleHom g => x.2 i) he
    change 0 + (2 - 2 * (g : Int)) * (-1) = 0 at hi
    omega
  · intro G _ H _ M k v hk
    have act_sub (g : G) (a b : H) :
        M.act g (a - b) = M.act g a - M.act g b := by
      apply eq_sub_iff_add_eq.mpr
      rw [← M.act_add, sub_add_cancel]
    constructor
    · intro g h
      change k (g * h) + (M.act (g * h) v - v) =
        k g + (M.act g v - v) + M.act g (k h + (M.act h v - v))
      rw [hk g h, M.act_mul, M.act_add, act_sub]
      abel
    · intro h
      refine ⟨v, ?_⟩
      change k h + (M.act h v - v) - k h = M.act h v - v
      abel
  · intro G _ H _ M k h hact hk ⟨v, hv⟩
    exact hk (by rw [hv h, hact v, sub_self])
  · intro g γ
    refine ⟨fun i => (1 - (g : Int)) * γ i, fun i => ?_⟩
    dsimp
    ring
