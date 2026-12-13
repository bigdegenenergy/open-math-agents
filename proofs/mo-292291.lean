import OMAStatements.S_mo_292291
import Mathlib.Tactic.Abel

open OMA.S_mo_292291

namespace OMA.P_mo_292291

variable {X P : Type} [AddCommGroup P] {deg : P → Int}
variable {iota : X → PicOne deg} {iotaInv : PicOne deg → X}

lemma point_eq (h : IsAbelJacobiIso deg iota iotaInv)
    {x y : X} (he : (iota x).1 = (iota y).1) : x = y := by
  have hs : iota x = iota y := Subtype.ext he
  simpa only [h.1] using congrArg iotaInv hs

lemma action_val (hdeg : IsGradedPic deg) (h : IsAbelJacobiIso deg iota iotaInv)
    (y : X) (g : PicZero deg) :
    (iota (picAction hdeg iota iotaInv y g)).1 = (iota y).1 + g.1 := by
  let l : PicOne deg := ⟨(iota y).1 + g.1, by
    rw [hdeg, (iota y).2, g.2, add_zero]⟩
  exact congrArg (fun p : PicOne deg => p.1) (h.2 l)

def difference (hdeg : IsGradedPic deg) (a b : PicOne deg) : PicZero deg :=
  ⟨a.1 - b.1, by
    have ht := hdeg (a.1 - b.1) b.1
    rw [sub_add_cancel, a.2, b.2] at ht
    omega⟩

lemma act_difference (hdeg : IsGradedPic deg) (h : IsAbelJacobiIso deg iota iotaInv)
    (x y : X) : picAction hdeg iota iotaInv x (difference hdeg (iota y) (iota x)) = y := by
  apply point_eq h
  rw [action_val hdeg h]
  change (iota x).1 + ((iota y).1 - (iota x).1) = (iota y).1
  abel

lemma difference_act (hdeg : IsGradedPic deg) (h : IsAbelJacobiIso deg iota iotaInv)
    (x : X) (g : PicZero deg) :
    difference hdeg (iota (picAction hdeg iota iotaInv x g)) (iota x) = g := by
  apply Subtype.ext
  change (iota (picAction hdeg iota iotaInv x g)).1 - (iota x).1 = g.1
  rw [action_val hdeg h]
  abel

end OMA.P_mo_292291

open OMA.P_mo_292291

theorem OMA.solution : type_of% @OMA.S_mo_292291.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X P inst deg hdeg iota iotaInv h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro y
      apply point_eq h
      rw [action_val hdeg h]
      exact add_zero _
    · intro y g1 g2
      apply point_eq h
      simp only [action_val hdeg h]
      exact add_assoc _ _ _
    · refine ⟨fun q => (q.1, difference hdeg (iota q.2) (iota q.1)), ?_, ?_, ?_⟩
      · intro y1 y2
        exact ⟨rfl, rfl⟩
      · rintro ⟨y, g⟩
        exact congrArg (Prod.mk y) (difference_act hdeg h y g)
      · rintro ⟨y1, y2⟩
        exact congrArg (Prod.mk y1) (act_difference hdeg h y1 y2)
    · intro y1 y2
      refine ⟨difference hdeg (iota y2) (iota y1), act_difference hdeg h y1 y2, ?_⟩
      intro g hg
      rw [← hg, difference_act hdeg h]
    · intro act ha
      funext y g
      apply point_eq h
      rw [ha, action_val hdeg h]
  · intro X1 X2 P1 P2 inst1 inst2 deg1 deg2 hd1 hd2 i1 inv1 i2 inv2 fX fP h1 h2 hf hd hi y g
    let g2 : PicZero deg2 := ⟨fP g.1, (hd g.1).trans g.2⟩
    have ha : fX (picAction hd1 i1 inv1 y g) = picAction hd2 i2 inv2 (fX y) g2 := by
      apply point_eq h2
      rw [hi, action_val hd1 h1, hf, action_val hd2 h2, hi]
    exact ⟨ha, congrArg (Prod.mk (fX y)) ha⟩
  · intro X P inst deg hdeg iota iotaInv h e
    let diff : X → PicZero deg := fun y => difference hdeg (iota y) (iota e)
    let addE : X → X → X := fun x y => picAction hdeg iota iotaInv x (diff y)
    have hv (x y : X) : (iota (addE x y)).1 = (iota x).1 + ((iota y).1 - (iota e).1) :=
      action_val hdeg h x (diff y)
    refine ⟨diff, addE, fun _ => rfl, difference_act hdeg h e, act_difference hdeg h e,
      fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      apply point_eq h
      rw [hv]
      abel
    · intro y1 y2
      apply point_eq h
      simp only [hv]
      abel
    · intro y1 y2 y3
      apply point_eq h
      simp only [hv]
      abel
    · intro y
      let g : PicZero deg := ⟨(iota e).1 - (iota y).1, (difference hdeg (iota e) (iota y)).2⟩
      refine ⟨picAction hdeg iota iotaInv e g, point_eq h ?_⟩
      rw [hv, action_val hdeg h]
      change (iota y).1 + ((iota e).1 + ((iota e).1 - (iota y).1) - (iota e).1) = (iota e).1
      abel
    · intro g1 g2
      apply point_eq h
      simp only [hv, action_val hdeg h]
      change (iota e).1 + (g1.1 + g2.1) = (iota e).1 + g1.1 + ((iota e).1 + g2.1 - (iota e).1)
      abel
