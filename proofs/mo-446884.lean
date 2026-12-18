import OMAStatements.S_mo_446884
import Mathlib.Tactic

open OMA.S_mo_446884

namespace OMA.P_mo_446884

theorem section_ext {X : SmallGroupoid} {A : AbGrp} {P : Twist X A}
    {s t : TwistedK0 X A P} (h : ∀ x, s.sec x = t.sec x) : s = t := by
  cases s
  cases t
  cases funext h
  rfl

theorem aut_injective {A : AbGrp} (e : AbAut A) {a b : A.Carrier}
    (h : e.toFun a = e.toFun b) : a = b := by
  simpa only [e.left_inv] using congrArg e.invFun h

def inverseTransport {X : SmallGroupoid} {A : AbGrp} {P Q : Twist X A}
    (φ : TwistIso P Q) (s : TwistedK0 X A Q) : TwistedK0 X A P where
  sec x := (φ.iso x).invFun (s.sec x)
  flat := by
    intro x y γ
    apply aut_injective (φ.iso y)
    rw [φ.natural, (φ.iso x).right_inv, (φ.iso y).right_inv, s.flat]

theorem transport_pullback {X Y : SmallGroupoid} {A : AbGrp}
    {f g : GrpdMap X Y} (H : Homotopy f g) (P : Twist Y A) (s : TwistedK0 Y A P) :
    transportK0 (homotopyTransport H P) (pullbackK0 f P s) = pullbackK0 g P s :=
  section_ext fun x => s.flat (H.path x)

def loopHomotopy : Homotopy basepointMap basepointMap where
  path _ := 1
  natural _ := rfl

def oneSection : TwistedK0 pointGrpd intAbGrp (pullbackTwist basepointMap mobiusTwist) where
  sec _ := 1
  flat _ := rfl

theorem distinctTransports :
    transportK0 (homotopyTransport (Homotopy.refl basepointMap) mobiusTwist) oneSection ≠
    transportK0 (homotopyTransport loopHomotopy mobiusTwist) oneSection := by
  intro h
  have hval := congrArg (fun s => s.sec ()) h
  change (1 : Int) = -1 at hval
  omega

end OMA.P_mo_446884

open OMA.P_mo_446884

theorem OMA.solution : type_of% @OMA.S_mo_446884.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y A f g P H
    dsimp only
    let φ := homotopyTransport H P
    refine ⟨?_, ?_, ⟨inverseTransport φ, ?_, ?_⟩, transport_pullback H P⟩
    · exact section_ext fun x => (φ.iso x).map_zero
    · intro s t
      exact section_ext fun x => (φ.iso x).map_add (s.sec x) (t.sec x)
    · intro s
      exact section_ext fun x => (φ.iso x).left_inv (s.sec x)
    · intro t
      exact section_ext fun x => (φ.iso x).right_inv (t.sec x)
  · intro X Y A f g h P H₁ H₂
    constructor
    · intro s
      exact section_ext fun x => P.act_id (f.obj x) (s.sec x)
    · intro s
      exact section_ext fun x => P.act_comp (H₂.path x) (H₁.path x) (s.sec x)
  · intro X Y A f g P H₁ H₂
    refine ⟨fun s => (transport_pullback H₁ P s).trans (transport_pullback H₂ P s).symm, ?_⟩
    have cancel (x : X.Obj) (a : A.Carrier) :
        (P.act (Y.inv (H₂.path x))).toFun ((P.act (H₂.path x)).toFun a) = a := by
      rw [← P.act_comp, Y.inv_comp, P.act_id]
    constructor
    · intro h s x
      have hx := congrArg (fun t => t.sec x) (h s)
      change (P.act (H₁.path x)).toFun (s.sec x) =
        (P.act (H₂.path x)).toFun (s.sec x) at hx
      rw [P.act_comp, hx, cancel]
    · intro h s
      apply section_ext
      intro x
      change (P.act (H₁.path x)).toFun (s.sec x) = (P.act (H₂.path x)).toFun (s.sec x)
      apply aut_injective (P.act (Y.inv (H₂.path x)))
      rw [cancel, ← P.act_comp]
      exact h s x
  · refine ⟨⟨Homotopy.refl basepointMap, loopHomotopy, oneSection, distinctTransports⟩, ?_, ?_⟩
    · rintro ⟨ψ, hψ⟩
      exact distinctTransports ((hψ _ oneSection).symm.trans (hψ _ oneSection))
    · intro s
      have h := s.flat (1 : circleGrpd.Hom () ())
      change -(s.sec () : Int) = s.sec () at h
      change (s.sec () : Int) = 0
      exact eq_zero_of_neg_eq h
  · intro X Y A f g P H₁ H₂ h s
    apply section_ext
    intro x
    change (P.act (H₁.path x)).toFun (s.sec x) = (P.act (H₂.path x)).toFun (s.sec x)
    rcases h with h | h
    · rw [h (H₁.path x) (H₂.path x)]
    · obtain ⟨φ⟩ := h
      apply aut_injective (φ.iso (g.obj x))
      have h₁ := φ.natural (H₁.path x) (s.sec x)
      have h₂ := φ.natural (H₂.path x) (s.sec x)
      change (φ.iso (g.obj x)).toFun ((P.act (H₁.path x)).toFun (s.sec x)) =
        (φ.iso (f.obj x)).toFun (s.sec x) at h₁
      change (φ.iso (g.obj x)).toFun ((P.act (H₂.path x)).toFun (s.sec x)) =
        (φ.iso (f.obj x)).toFun (s.sec x) at h₂
      exact h₁.trans h₂.symm
