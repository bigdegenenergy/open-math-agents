import OMAStatements.S_mo_48196
import Mathlib.Tactic

open OMA.S_mo_48196

namespace OMA.P_mo_48196

variable {Obj : Type} (G : GroupoidData Obj)

lemma cancelRight {a b c : Obj} {f g : G.Hom a b} (h : G.Hom b c)
    (e : G.comp f h = G.comp g h) : f = g := by
  have eq := congrArg (fun k => G.comp k (G.inv h)) e
  simpa only [G.comp_assoc, G.comp_inv, G.comp_id] using eq

lemma fiber_fact {x y : Obj} (t : DiagTwoFiber G x y) :
    G.comp t.α (fiberToHom G t) = t.β := by
  unfold fiberToHom
  rw [← G.comp_assoc, G.comp_inv, G.id_comp]

lemma fiber_iff {x y : Obj} (s t : DiagTwoFiber G x y) :
    DiagTwoFiberIso G s t ↔ fiberToHom G s = fiberToHom G t := by
  constructor
  · rintro ⟨m⟩
    have e : G.comp s.α (fiberToHom G t) = s.β := by
      rw [← m.comm_α, G.comp_assoc, fiber_fact, m.comm_β]
    have eq := congrArg (G.comp (G.inv s.α)) e
    simpa only [← G.comp_assoc, G.inv_comp, G.id_comp, fiberToHom] using eq.symm
  · intro e
    refine ⟨⟨G.comp s.α (G.inv t.α), ?_, ?_⟩⟩
    · rw [G.comp_assoc, G.inv_comp, G.comp_id]
    · rw [G.comp_assoc]
      change G.comp s.α (fiberToHom G t) = s.β
      rw [← e, fiber_fact]

lemma section_eq {x y : Obj} (f : G.Hom x y) :
    fiberToHom G (homToFiber G f) = f := by
  have hi : G.inv (G.id x) = G.id x := by
    simpa only [G.comp_id] using G.inv_comp (G.id x)
  change G.comp (G.inv (G.id x)) f = f
  rw [hi, G.id_comp]

lemma mono_iff : DiagIsMono G ↔ HasTrivialStabilizers G := by
  constructor
  · intro h x f
    have e := (fiber_iff G _ _).mp (h x x (homToFiber G f) (homToFiber G (G.id x)))
    simpa only [section_eq] using e
  · intro h x y s t
    apply (fiber_iff G s t).mpr
    apply cancelRight G (G.inv (fiberToHom G t))
    exact (h x _).trans (G.comp_inv _).symm

lemma mu_extends (x : QNz) (h : InMu2 x) : InDVRUnit2 x := by
  change x.num * x.num * 1 = 1 * (x.den * x.den) at h
  have hz : (x.num - x.den) * (x.num + x.den) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with he | he
  · refine ⟨1, 1, by decide, by decide, ?_⟩
    omega
  · refine ⟨-1, 1, by decide, by decide, ?_⟩
    omega

def boolSite : StackSiteData Bool where
  Hom a b := PLift (a = false ∨ b = true)
  id a := ⟨by cases a <;> simp⟩
  comp {a b c} f g := ⟨by have hf := f.down; have hg := g.down
                          cases a <;> cases b <;> cases c <;> simp_all⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  IsScheme a := a = false
  IsEtaleSurj _ := True
  IsSmoothSurj _ := True
  etale_id _ := trivial
  etale_comp _ _ := trivial
  etale_imp_smooth _ := trivial
  smooth_comp _ _ := trivial
  scheme_iso_inv {a b} _ g _ _ ha := by
    change a = false at ha
    change b = false
    have hg := g.down
    simpa [ha] using hg

end OMA.P_mo_48196

open OMA.P_mo_48196

theorem OMA.solution : type_of% @OMA.S_mo_48196.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Obj G
    refine ⟨?_, ?_, ?_, ?_, mono_iff G⟩
    · intro x y s t m n
      exact cancelRight G t.α (m.comm_α.trans n.comm_α.symm)
    · intro x y s t
      exact fiber_iff G s t
    · intro x y f
      exact section_eq G f
    · intro x y t
      apply (fiber_iff G _ _).mpr
      exact section_eq G _
  · refine ⟨?_, mu_extends, ?_⟩
    · intro h
      have e := (mono_iff classifyingZ2).mp h () true
      change true = false at e
      cases e
    · rintro ⟨a, b, ha, hb, e⟩
      change 2 * b = a * 1 at e
      omega
  · intro Obj S X
    have schemeSpace (U : Obj) (h : S.IsScheme U) : IsAlgSpace S U :=
      ⟨U, h, S.id U, S.etale_id U⟩
    refine ⟨schemeSpace X, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨A, ⟨U, hU, e, he⟩, p, hp⟩
      exact ⟨U, hU, S.comp e p, S.smooth_comp (S.etale_imp_smooth he) hp⟩
    · rintro ⟨U, hU, p, hp⟩
      exact ⟨U, schemeSpace U hU, p, hp⟩
    · rintro ⟨A, ⟨U, hU, e, he⟩, p, hp⟩
      exact ⟨U, hU, S.comp e p, S.etale_comp he hp⟩
    · rintro ⟨U, hU, p, hp⟩
      exact ⟨U, schemeSpace U hU, p, hp⟩
  · constructor
    · intro Obj S X _ hn
      refine ⟨S.etale_id X, S.etale_imp_smooth (S.etale_id X), ?_⟩
      rintro U hU p ⟨q, hpq, hqp⟩
      exact hn (S.scheme_iso_inv p q hpq hqp hU)
    · have cover : HasEtaleSchemePres boolSite true :=
        ⟨false, rfl, ⟨Or.inl rfl⟩, trivial⟩
      exact ⟨Bool, boolSite, true, cover, Bool.noConfusion, cover⟩
