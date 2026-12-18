import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R11
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Reading the first bit of the second component is polynomial-time

The input `(x, w)` is encoded as `delimit (bitEncode x) ++ bitEncode w`, and a bit string is
encoded bit by bit as `[true, b, false]`. A two-stack machine (input stack `false`, output stack
`true`) does three things:

* label `0` pops the self-delimiting block of `x`, two bits at a time, until it pops `false`;
* label `1` pops the next encoded bit `[true, b, …]` of `w` and pushes `b` (or pushes `false`
  when `w` is empty and halts);
* label `2` pops the rest of the input and halts on the empty stack.

The state is the last popped symbol, so the machine halts in the initial state `none` with an
empty input stack. It takes at most `|input| + 1` steps.
-/

namespace OMA.P_ComplexityTheory_NP_ne_coNP_R11_H4

open Turing BitstringEncoding

abbrev G : Bool → Type := fun _ => Bool

def prog : Fin 3 → TM2.Stmt G (Fin 3) (Option Bool)
  | 0 => .pop false (fun _ o => o)
      (.branch (fun v => v.getD false) (.pop false (fun _ o => o) (.goto fun _ => 0))
        (.goto fun _ => 1))
  | 1 => .pop false (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.pop false (fun _ o => o) (.push true (fun v => v.getD false) (.goto fun _ => 2)))
        (.push true (fun _ => false) .halt))
  | 2 => .pop false (fun _ o => o) (.branch (fun v => v.isSome) (.goto fun _ => 2) .halt)

def machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := G
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  m := prog

/-- Stacks: `a` is the input stack (`false`), `b` the output stack (`true`). -/
def stks (a b : List Bool) : ∀ k : Bool, List (G k) := fun k => cond k b a

def cfg (l : Option (Fin 3)) (v : Option Bool) (a b : List Bool) : TM2.Cfg G (Fin 3) (Option Bool) :=
  ⟨l, v, stks a b⟩

theorem upd_in (a b a' : List Bool) : Function.update (stks a b) false a' = stks a' b := by
  funext k; cases k <;> rfl

theorem upd_out (a b b' : List Bool) : Function.update (stks a b) true b' = stks a b' := by
  funext k; cases k <;> rfl

abbrev stp := TM2.step prog

theorem adv {c d : TM2.Cfg G (Fin 3) (Option Bool)} (h : stp c = some d) (n : ℕ) :
    (flip bind stp)^[n + 1] (some c) = (flip bind stp)^[n] (some d) := by
  rw [Function.iterate_succ_apply]
  exact congrArg _ h

theorem adv1 {c d : TM2.Cfg G (Fin 3) (Option Bool)} (h : stp c = some d) :
    (flip bind stp)^[1] (some c) = some d := by
  rw [Function.iterate_succ_apply]
  exact h

theorem s0_true (v : Option Bool) (d : Bool) (r b : List Bool) :
    stp (cfg (some 0) v (true :: d :: r) b) = some (cfg (some 0) (some d) r b) := by
  simp only [stp, cfg, TM2.step, prog, TM2.stepAux, stks, cond, upd_in]
  rfl

theorem s0_false (v : Option Bool) (r b : List Bool) :
    stp (cfg (some 0) v (false :: r) b) = some (cfg (some 1) (some false) r b) := by
  simp only [stp, cfg, TM2.step, prog, TM2.stepAux, stks, cond, upd_in]
  rfl

theorem s1_nil (v : Option Bool) (b : List Bool) :
    stp (cfg (some 1) v [] b) = some (cfg none none [] (false :: b)) := by
  simp only [stp, cfg, TM2.step, prog, TM2.stepAux, stks, cond, upd_in, upd_out]
  rfl

theorem s1_cons (v : Option Bool) (c d : Bool) (r b : List Bool) :
    stp (cfg (some 1) v (c :: d :: r) b) = some (cfg (some 2) (some d) r (d :: b)) := by
  simp only [stp, cfg, TM2.step, prog, TM2.stepAux, stks, cond, upd_in, upd_out]
  rfl

theorem s2_cons (v : Option Bool) (c : Bool) (r b : List Bool) :
    stp (cfg (some 2) v (c :: r) b) = some (cfg (some 2) (some c) r b) := by
  simp only [stp, cfg, TM2.step, prog, TM2.stepAux, stks, cond, upd_in]
  rfl

theorem s2_nil (v : Option Bool) (b : List Bool) :
    stp (cfg (some 2) v [] b) = some (cfg none none [] b) := by
  simp only [stp, cfg, TM2.step, prog, TM2.stepAux, stks, cond, upd_in]
  rfl

theorem enc_cons (c : Bool) (l : List Bool) :
    bitEncode (c :: l) = true :: c :: false :: bitEncode l := rfl

theorem enc_nil : bitEncode ([] : List Bool) = [] := rfl

theorem enc_len (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [enc_cons]; simp only [List.length_cons, ih]; ring

theorem phaseA (x rest out : List Bool) (v : Option Bool) :
    (flip bind stp)^[3 * x.length + 1] (some (cfg (some 0) v (delimit (bitEncode x) ++ rest) out)) =
      some (cfg (some 1) (some false) rest out) := by
  induction x generalizing v with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
    exact adv1 (s0_false v rest out)
  | cons c x ih =>
    have e : delimit (bitEncode (c :: x)) ++ rest =
        true :: true :: true :: c :: true :: false :: (delimit (bitEncode x) ++ rest) := by
      rw [enc_cons]; rfl
    have hn : 3 * (c :: x).length + 1 = (3 * x.length + 1 + 2) + 1 := by
      simp only [List.length_cons]; ring
    rw [e, hn, adv (s0_true _ _ _ _),
      show 3 * x.length + 1 + 2 = (3 * x.length + 1 + 1) + 1 by ring,
      adv (s0_true _ _ _ _), adv (s0_true _ _ _ _)]
    exact ih _

theorem phaseC (r out : List Bool) (v : Option Bool) :
    (flip bind stp)^[r.length + 1] (some (cfg (some 2) v r out)) = some (cfg none none [] out) := by
  induction r generalizing v with
  | nil => exact adv1 (s2_nil v out)
  | cons c r ih =>
    rw [List.length_cons, adv (s2_cons _ _ _ _)]
    exact ih _

end OMA.P_ComplexityTheory_NP_ne_coNP_R11_H4

open OMA.P_ComplexityTheory_NP_ne_coNP_R11_H4 BitstringEncoding in
theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R11.H4 := by
  refine ⟨{ tm := machine
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 1
            outputsFun := ?_ }⟩
  rintro ⟨x, w⟩
  have hin : List.map (Equiv.refl Bool).invFun
      ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, w)) =
      delimit (bitEncode x) ++ bitEncode w := by
    simp only [Equiv.invFun_as_coe, Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    rfl
  have hlen : ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, w)).length =
      2 * (3 * x.length) + 1 + 3 * w.length := by
    change (delimit (bitEncode x) ++ bitEncode w).length = _
    rw [List.length_append, length_delimit, enc_len, enc_len]
  have hstart : Turing.initList machine (List.map (Equiv.refl Bool).invFun
      ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, w))) =
      cfg (some 0) none (delimit (bitEncode x) ++ bitEncode w) [] := by
    simp only [Turing.initList, cfg]
    congr 1
    funext k
    cases k
    · exact hin
    · rfl
  have hhalt : ∀ s : List Bool, Turing.haltList machine s = cfg none none [] s := by
    intro s
    simp only [Turing.haltList, cfg]
    congr 1
    funext k
    cases k <;> rfl
  cases w with
  | nil =>
    refine ⟨⟨0 + 1 + (3 * x.length + 1), ?_⟩, ?_⟩
    · change (flip bind stp)^[0 + 1 + (3 * x.length + 1)]
          (some (Turing.initList machine (List.map (Equiv.refl Bool).invFun
            ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, []))))) =
          some (Turing.haltList machine [false])
      rw [hstart, Function.iterate_add_apply (flip bind stp) (0 + 1), enc_nil,
        phaseA, adv (s1_nil _ _) 0, Function.iterate_zero_apply]
      exact congrArg some (hhalt [false]).symm
    · rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, hlen]
      simp only [List.length_nil]
      omega
  | cons b w =>
    refine ⟨⟨(false :: bitEncode w).length + 1 + (0 + 1 + (3 * x.length + 1)), ?_⟩, ?_⟩
    · change (flip bind stp)^[(false :: bitEncode w).length + 1 + (0 + 1 + (3 * x.length + 1))]
          (some (Turing.initList machine (List.map (Equiv.refl Bool).invFun
            ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, b :: w))))) =
          some (Turing.haltList machine [b])
      rw [hstart,
        Function.iterate_add_apply (flip bind stp) ((false :: bitEncode w).length + 1),
        Function.iterate_add_apply (flip bind stp) (0 + 1), enc_cons, phaseA,
        adv (s1_cons _ _ _ _ _) 0, Function.iterate_zero_apply, phaseC]
      exact congrArg some (hhalt [b]).symm
    · rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, hlen]
      simp only [List.length_cons, enc_len]
      omega
