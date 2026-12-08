import OMAStatements.S_mo_509728
import Mathlib.Data.Quot
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases

open OMA.S_mo_509728

namespace OMA.P_mo_509728

open Formula Entails

theorem sound (H : HeytingAlg) (v : Nat → H.Carrier) {a b : Formula}
    (h : Entails a b) : H.le (eval H v a) (eval H v b) := by
  induction h with
  | refl => exact H.le_refl _
  | trans _ _ ih1 ih2 => exact H.le_trans ih1 ih2
  | bot_elim => exact H.bot_le _
  | top_intro => exact H.le_top _
  | and_elim_l => exact H.inf_le_left _ _
  | and_elim_r => exact H.inf_le_right _ _
  | and_intro _ _ ih1 ih2 => exact H.le_inf ih1 ih2
  | or_intro_l => exact H.le_sup_left _ _
  | or_intro_r => exact H.le_sup_right _ _
  | or_elim _ _ ih1 ih2 => exact H.sup_le ih1 ih2
  | imp_intro _ ih => exact H.le_himp_iff.mpr ih
  | imp_elim _ ih => exact H.le_himp_iff.mp ih

def eqv : Setoid Formula where
  r a b := Entails a b ∧ Entails b a
  iseqv := ⟨fun a => ⟨refl a, refl a⟩, fun h => ⟨h.2, h.1⟩,
    fun h k => ⟨trans h.1 k.1, trans k.2 h.2⟩⟩

abbrev Q := Quotient eqv

def q (a : Formula) : Q := Quotient.mk eqv a

def qle (x y : Q) : Prop :=
  Quotient.liftOn₂' x y Entails (by
    intro a b c d h k
    exact propext ⟨fun e => trans h.2 (trans e k.1),
      fun e => trans h.1 (trans e k.2)⟩)

theorem and_mono {a b c d : Formula} (h : Entails a c) (k : Entails b d) :
    Entails (and a b) (and c d) :=
  and_intro (trans (and_elim_l _ _) h) (trans (and_elim_r _ _) k)

theorem or_mono {a b c d : Formula} (h : Entails a c) (k : Entails b d) :
    Entails (or a b) (or c d) :=
  or_elim (trans h (or_intro_l _ _)) (trans k (or_intro_r _ _))

theorem imp_mono {a b c d : Formula} (h : Entails c a) (k : Entails b d) :
    Entails (imp a b) (imp c d) :=
  imp_intro (trans (and_mono (refl _) h) (trans (imp_elim (refl _)) k))

def qand : Q → Q → Q :=
  Quotient.map₂' and (fun _ _ h _ _ k => ⟨and_mono h.1 k.1, and_mono h.2 k.2⟩)

def qor : Q → Q → Q :=
  Quotient.map₂' or (fun _ _ h _ _ k => ⟨or_mono h.1 k.1, or_mono h.2 k.2⟩)

def qimp : Q → Q → Q :=
  Quotient.map₂' imp (fun _ _ h _ _ k => ⟨imp_mono h.2 k.1, imp_mono h.1 k.2⟩)

def freeAlg : HeytingAlg where
  Carrier := Q
  le := qle
  bot := q bot
  top := q top
  inf := qand
  sup := qor
  himp := qimp
  le_refl x := Quotient.inductionOn x (fun a => refl a)
  le_trans := by
    intro x y z
    refine Quotient.inductionOn₃' x y z ?_
    intro a b c
    exact trans
  le_antisymm := by
    intro x y
    refine Quotient.inductionOn₂' x y ?_
    intro a b h k
    exact Quotient.sound' ⟨h, k⟩
  bot_le x := Quotient.inductionOn x (fun a => bot_elim a)
  le_top x := Quotient.inductionOn x (fun a => top_intro a)
  inf_le_left x y := Quotient.inductionOn₂' x y and_elim_l
  inf_le_right x y := Quotient.inductionOn₂' x y and_elim_r
  le_inf := by
    intro z x y
    refine Quotient.inductionOn₃' z x y ?_
    intro a b c
    exact and_intro
  le_sup_left x y := Quotient.inductionOn₂' x y or_intro_l
  le_sup_right x y := Quotient.inductionOn₂' x y or_intro_r
  sup_le := by
    intro x y z
    refine Quotient.inductionOn₃' x y z ?_
    intro a b c
    exact or_elim
  le_himp_iff := by
    intro x y z
    refine Quotient.inductionOn₃' x y z ?_
    intro a b c
    exact ⟨imp_elim, imp_intro⟩

theorem free_eval (a : Formula) : eval freeAlg (fun n => q (var n)) a = q a := by
  induction a with
  | var | bot | top => rfl
  | and a b ha hb =>
    change qand _ _ = _
    rw [ha, hb]
    rfl
  | or a b ha hb =>
    change qor _ _ = _
    rw [ha, hb]
    rfl
  | imp a b ha hb =>
    change qimp _ _ = _
    rw [ha, hb]
    rfl

def three : HeytingAlg where
  Carrier := Fin 3
  le := (· ≤ ·)
  bot := 0
  top := 2
  inf a b := if a ≤ b then a else b
  sup a b := if a ≤ b then b else a
  himp a b := if a ≤ b then 2 else b
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  bot_le := by decide
  le_top := by decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  le_himp_iff := by decide

end OMA.P_mo_509728

open OMA.P_mo_509728

theorem OMA.solution : type_of% @OMA.S_mo_509728.main := by
  constructor
  · intro a
    constructor
    · intro h H v
      exact H.le_antisymm (H.le_top _) (sound H v h)
    · intro h
      have e := h freeAlg (fun n => q (Formula.var n))
      rw [free_eval] at e
      exact (Quotient.exact' e).2
  · intro h
    have he := sound three (fun _ => (1 : Fin 3)) h
    exact (by decide : ¬ ((2 : Fin 3) ≤ 1)) he
