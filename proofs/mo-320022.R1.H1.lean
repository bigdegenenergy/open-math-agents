import OMAReductions.R_mo_320022_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_320022 (YBTerm)
open scoped Function

namespace YBSeparatedFinite

/-- The surviving variable and the numbers of applications of the two unary maps. -/
private def code : YBTerm → ℕ × ℕ × ℕ
  | .var i => (i, 0, 0)
  | .opF _ v => ((code v).1, (code v).2.1 + 1, (code v).2.2)
  | .opG u _ => ((code u).1, (code u).2.1, (code u).2.2 + 1)

private theorem eval_code {X : Type} (a b : X → X) (hab : Function.Commute a b)
    (ρ : ℕ → X) (u : YBTerm) :
    u.eval (fun _ y => a y) (fun x _ => b x) ρ =
      a^[(code u).2.1] (b^[(code u).2.2] (ρ (code u).1)) := by
  induction u with
  | var i => rfl
  | opF u v ihu ihv =>
      simp only [YBTerm.eval, code, ihv, Function.iterate_succ_apply']
  | opG u v ihu ihv =>
      simp only [YBTerm.eval, code, ihu, Function.iterate_succ_apply']
      exact hab.symm.iterate_right _ _

private def shiftF (n : ℕ) (x : Bool × ZMod n × ZMod n) : Bool × ZMod n × ZMod n :=
  (x.1, x.2.1 + 1, x.2.2)

private def shiftG (n : ℕ) (x : Bool × ZMod n × ZMod n) : Bool × ZMod n × ZMod n :=
  (x.1, x.2.1, x.2.2 + 1)

private theorem eval_grid (n : ℕ) (σ : ℕ → Bool) (u : YBTerm) :
    u.eval (fun _ y => shiftF n y) (fun x _ => shiftG n x) (fun i => (σ i, 0, 0)) =
      (σ (code u).1, ((code u).2.1 : ZMod n), ((code u).2.2 : ZMod n)) := by
  induction u with
  | var i => simp [YBTerm.eval, code]
  | opF u v ihu ihv =>
      simp only [YBTerm.eval, code, ihv]
      simp [shiftF, Nat.cast_succ]
  | opG u v ihu ihv =>
      simp only [YBTerm.eval, code, ihu]
      simp [shiftG, Nat.cast_succ]

end YBSeparatedFinite

open YBSeparatedFinite in
theorem OMA.solution : OMA.R_mo_320022_R1.H1 := by
  intro X a b hab s t ρ hne
  let m := (code s).2.1 + (code t).2.1 + (code s).2.2 + (code t).2.2
  let σ : ℕ → Bool := fun i => decide (i = (code s).1)
  refine ⟨Bool × ZMod (m + 1) × ZMod (m + 1), inferInstance, shiftF (m + 1),
    shiftG (m + 1), fun i => (σ i, 0, 0), ?_, ?_⟩
  · intro x
    rfl
  · rw [eval_grid, eval_grid]
    intro heq
    have hi : (code s).1 = (code t).1 := by
      have h := congrArg Prod.fst heq
      simpa [σ, eq_comm] using h
    have hs₁ : (code s).2.1 < m + 1 := by dsimp [m]; omega
    have ht₁ : (code t).2.1 < m + 1 := by dsimp [m]; omega
    have hs₂ : (code s).2.2 < m + 1 := by dsimp [m]; omega
    have ht₂ : (code t).2.2 < m + 1 := by dsimp [m]; omega
    have hp : (code s).2.1 = (code t).2.1 := by
      have h := congrArg (fun x : Bool × ZMod (m + 1) × ZMod (m + 1) => x.2.1.val) heq
      simpa only [ZMod.val_natCast_of_lt hs₁, ZMod.val_natCast_of_lt ht₁] using h
    have hq : (code s).2.2 = (code t).2.2 := by
      have h := congrArg (fun x : Bool × ZMod (m + 1) × ZMod (m + 1) => x.2.2.val) heq
      simpa only [ZMod.val_natCast_of_lt hs₂, ZMod.val_natCast_of_lt ht₂] using h
    have hcode : code s = code t := Prod.ext hi (Prod.ext hp hq)
    apply hne
    rw [eval_code a b hab ρ s, eval_code a b hab ρ t, hcode]
