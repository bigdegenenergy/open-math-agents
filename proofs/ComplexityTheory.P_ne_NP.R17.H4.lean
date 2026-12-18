import OMAReductions.R_ComplexityTheory_P_ne_NP_R17
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Testing `x = []` (compared with `b`) and `w = []` is polynomial-time

The input `(x, w)` is encoded as `delimit (bitEncode x) ++ bitEncode w`. A two-stack machine
(input stack `false`, output stack `true`) works as follows.

* Label `0` pops the first bit. It is `false` exactly when `x = []`; then the machine goes to
  label `2`. Otherwise it pops the second bit of the pair and goes to label `1`.
* Label `1` skips the rest of the delimited block, one pair `[true, c]` per step, and goes to
  label `3` at the terminating `false`.
* Labels `2` and `3` pop once more. An empty stack means `w = []`: they push
  `(true == b)` or `(false == b)` and halt. Otherwise they push `false` and go to label `4`.
* Label `4` pops the rest of the input and halts on the empty stack.

The machine halts in the initial state `none` with an empty input stack, in at most
`|input| + 2` steps.
-/

namespace OMA.P_ComplexityTheory_P_ne_NP_R17_H4

open Turing BitstringEncoding

abbrev G : Bool → Type := fun _ => Bool

def prog (b : Bool) : Fin 5 → TM2.Stmt G (Fin 5) (Option Bool)
  | 0 => .pop false (fun _ o => o)
      (.branch (fun v => v.getD false) (.pop false (fun _ o => o) (.goto fun _ => 1))
        (.goto fun _ => 2))
  | 1 => .pop false (fun _ o => o)
      (.branch (fun v => v.getD false) (.pop false (fun _ o => o) (.goto fun _ => 1))
        (.goto fun _ => 3))
  | 2 => .pop false (fun _ o => o)
      (.branch (fun v => v.isSome) (.push true (fun _ => false) (.goto fun _ => 4))
        (.push true (fun _ => (true == b)) .halt))
  | 3 => .pop false (fun _ o => o)
      (.branch (fun v => v.isSome) (.push true (fun _ => false) (.goto fun _ => 4))
        (.push true (fun _ => (false == b)) .halt))
  | 4 => .pop false (fun _ o => o) (.branch (fun v => v.isSome) (.goto fun _ => 4) .halt)

def machine (b : Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := G
  Λ := Fin 5
  main := 0
  σ := Option Bool
  initialState := none
  m := prog b

/-- Stacks: `a` is the input stack (`false`), `o` the output stack (`true`). -/
def stks (a o : List Bool) : ∀ k : Bool, List (G k) := fun k => cond k o a

def cfg (l : Option (Fin 5)) (v : Option Bool) (a o : List Bool) :
    TM2.Cfg G (Fin 5) (Option Bool) :=
  ⟨l, v, stks a o⟩

theorem upd_in (a o a' : List Bool) : Function.update (stks a o) false a' = stks a' o := by
  funext k; cases k <;> rfl

theorem upd_out (a o o' : List Bool) : Function.update (stks a o) true o' = stks a o' := by
  funext k; cases k <;> rfl

variable (b : Bool)

abbrev stp := TM2.step (prog b)

theorem adv {c d : TM2.Cfg G (Fin 5) (Option Bool)} (h : stp b c = some d) (n : ℕ) :
    (flip bind (stp b))^[n + 1] (some c) = (flip bind (stp b))^[n] (some d) := by
  rw [Function.iterate_succ_apply]
  exact congrArg _ h

theorem adv1 {c d : TM2.Cfg G (Fin 5) (Option Bool)} (h : stp b c = some d) :
    (flip bind (stp b))^[1] (some c) = some d := by
  rw [Function.iterate_succ_apply]
  exact h

theorem s0_true (v : Option Bool) (d : Bool) (r o : List Bool) :
    stp b (cfg (some 0) v (true :: d :: r) o) = some (cfg (some 1) (some d) r o) := by
  simp only [stp, cfg, TM2.step, prog, TM2.stepAux, stks, cond, upd_in]
  rfl

theorem s0_false (v : Option Bool) (r o : List Bool) :
    stp b (cfg (some 0) v (false :: r) o) = some (cfg (some 2) (some false) r o) := by
  simp only [stp, cfg, TM2.step, prog, TM2.stepAux, stks, cond, upd_in]
  rfl

theorem s1_true (v : Option Bool) (d : Bool) (r o : List Bool) :
    stp b (cfg (some 1) v (true :: d :: r) o) = some (cfg (some 1) (some d) r o) := by
  simp only [stp, cfg, TM2.step, prog, TM2.stepAux, stks, cond, upd_in]
  rfl

theorem s1_false (v : Option Bool) (r o : List Bool) :
    stp b (cfg (some 1) v (false :: r) o) = some (cfg (some 3) (some false) r o) := by
  simp only [stp, cfg, TM2.step, prog, TM2.stepAux, stks, cond, upd_in]
  rfl

theorem s2_nil (v : Option Bool) (o : List Bool) :
    stp b (cfg (some 2) v [] o) = some (cfg none none [] ((true == b) :: o)) := by
  simp only [stp, cfg, TM2.step, prog, TM2.stepAux, stks, cond, upd_in, upd_out]
  rfl

theorem s2_cons (v : Option Bool) (c : Bool) (r o : List Bool) :
    stp b (cfg (some 2) v (c :: r) o) = some (cfg (some 4) (some c) r (false :: o)) := by
  simp only [stp, cfg, TM2.step, prog, TM2.stepAux, stks, cond, upd_in, upd_out]
  rfl

theorem s3_nil (v : Option Bool) (o : List Bool) :
    stp b (cfg (some 3) v [] o) = some (cfg none none [] ((false == b) :: o)) := by
  simp only [stp, cfg, TM2.step, prog, TM2.stepAux, stks, cond, upd_in, upd_out]
  rfl

theorem s3_cons (v : Option Bool) (c : Bool) (r o : List Bool) :
    stp b (cfg (some 3) v (c :: r) o) = some (cfg (some 4) (some c) r (false :: o)) := by
  simp only [stp, cfg, TM2.step, prog, TM2.stepAux, stks, cond, upd_in, upd_out]
  rfl

theorem s4_cons (v : Option Bool) (c : Bool) (r o : List Bool) :
    stp b (cfg (some 4) v (c :: r) o) = some (cfg (some 4) (some c) r o) := by
  simp only [stp, cfg, TM2.step, prog, TM2.stepAux, stks, cond, upd_in]
  rfl

theorem s4_nil (v : Option Bool) (o : List Bool) :
    stp b (cfg (some 4) v [] o) = some (cfg none none [] o) := by
  simp only [stp, cfg, TM2.step, prog, TM2.stepAux, stks, cond, upd_in]
  rfl

theorem skip (l rest o : List Bool) (v : Option Bool) :
    (flip bind (stp b))^[l.length + 1] (some (cfg (some 1) v (delimit l ++ rest) o)) =
      some (cfg (some 3) (some false) rest o) := by
  induction l generalizing v with
  | nil => exact adv1 b (s1_false b v rest o)
  | cons c l ih =>
    rw [show delimit (c :: l) ++ rest = true :: c :: (delimit l ++ rest) from rfl, List.length_cons,
      adv b (s1_true b _ _ _ _)]
    exact ih _

theorem drain (r o : List Bool) (v : Option Bool) :
    (flip bind (stp b))^[r.length + 1] (some (cfg (some 4) v r o)) = some (cfg none none [] o) := by
  induction r generalizing v with
  | nil => exact adv1 b (s4_nil b v o)
  | cons c r ih =>
    rw [List.length_cons, adv b (s4_cons b _ _ _ _)]
    exact ih _

theorem enc_cons (c : Bool) (l : List Bool) :
    bitEncode (c :: l) = true :: c :: false :: bitEncode l := rfl

theorem enc_len (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [enc_cons]; simp only [List.length_cons, ih]; ring

end OMA.P_ComplexityTheory_P_ne_NP_R17_H4

open OMA.P_ComplexityTheory_P_ne_NP_R17_H4 BitstringEncoding in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R17.H4 := by
  intro b
  refine ⟨{ tm := machine b
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + Polynomial.C 2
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
  have hstart : Turing.initList (machine b) (List.map (Equiv.refl Bool).invFun
      ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, w))) =
      cfg (some 0) none (delimit (bitEncode x) ++ bitEncode w) [] := by
    simp only [Turing.initList, cfg]
    congr 1
    funext k
    cases k
    · exact hin
    · rfl
  have hhalt : ∀ s : List Bool, Turing.haltList (machine b) s = cfg none none [] s := by
    intro s
    simp only [Turing.haltList, cfg]
    congr 1
    funext k
    cases k <;> rfl
  have hev : ∀ (N : ℕ) (r : Bool), (N ≤ 2 * (3 * x.length) + 1 + 3 * w.length + 2) →
      (flip bind (stp b))^[N] (some (cfg (some 0) none (delimit (bitEncode x) ++ bitEncode w) [])) =
        some (cfg none none [] [r]) →
      r = ((x.isEmpty == b) && w.isEmpty) →
      (Turing.TM2OutputsInTime (machine b) (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, w)))
        (some (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding (α := Bool)).encode ((x.isEmpty == b) && w.isEmpty))))
        ((Polynomial.X + Polynomial.C 2 : Polynomial ℕ).eval
          ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, w)).length)) := by
    intro N r hN hrun hr
    subst hr
    refine ⟨⟨N, ?_⟩, ?_⟩
    · change (flip bind (stp b))^[N] (some (Turing.initList (machine b) (List.map
          (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, w))))) =
        some (Turing.haltList (machine b) [(x.isEmpty == b) && w.isEmpty])
      rw [hstart, hrun]
      exact congrArg some (hhalt _).symm
    · change N ≤ Polynomial.eval _ (Polynomial.X + Polynomial.C 2)
      rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, hlen]
      omega
  cases x with
  | nil =>
    cases w with
    | nil =>
      refine hev (0 + 1 + 1) (true == b) (by omega) ?_ (by simp)
      rw [show delimit (bitEncode ([] : List Bool)) ++ bitEncode ([] : List Bool) = [false] from rfl,
        adv b (s0_false b _ _ _), adv b (s2_nil b _ _), Function.iterate_zero_apply]
    | cons c w =>
      refine hev ((c :: false :: bitEncode w).length + 1 + 1 + 1) false ?_ ?_ (by simp)
      · simp only [List.length_cons, enc_len, List.length_nil]
        omega
      · rw [show delimit (bitEncode ([] : List Bool)) ++ bitEncode (c :: w) =
            false :: true :: c :: false :: bitEncode w from rfl,
          adv b (s0_false b _ _ _), adv b (s2_cons b _ _ _ _), drain]
  | cons c x =>
    cases w with
    | nil =>
      refine hev (0 + 1 + ((c :: false :: bitEncode x).length + 1) + 1) (false == b) ?_ ?_
        (by simp)
      · simp only [List.length_cons, enc_len, List.length_nil]
        omega
      · rw [show delimit (bitEncode (c :: x)) ++ bitEncode ([] : List Bool) =
            true :: true :: (delimit (c :: false :: bitEncode x) ++ []) from rfl,
          adv b (s0_true b _ _ _ _), Function.iterate_add_apply, skip, adv b (s3_nil b _ _),
          Function.iterate_zero_apply]
    | cons d w =>
      refine hev ((d :: false :: bitEncode w).length + 1 + 1 +
        ((c :: false :: bitEncode x).length + 1) + 1) false ?_ ?_ (by simp)
      · simp only [List.length_cons, enc_len]
        omega
      · rw [show delimit (bitEncode (c :: x)) ++ bitEncode (d :: w) =
            true :: true :: (delimit (c :: false :: bitEncode x) ++
              (true :: d :: false :: bitEncode w)) from rfl,
          adv b (s0_true b _ _ _ _), Function.iterate_add_apply, skip, adv b (s3_cons b _ _ _ _),
          drain]
