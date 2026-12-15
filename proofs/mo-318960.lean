import OMAStatements.S_mo_318960
import Mathlib.Tactic

open OMA.S_mo_318960

namespace OMA.P_mo_318960

variable {k : Type} [Field k]

lemma basis (h2 : (2:k) ≠ 0) (m c : k) (hm : m ≠ 0) (hc : c ≠ 0)
    (s : SectionH0 k) :
    ∃ a b : k, s = addSection (smulSection a ⟨1,m⟩) (smulSection b ⟨c,-(c*m)⟩) ∧
      ∀ a' b' : k, s = addSection (smulSection a' ⟨1,m⟩)
        (smulSection b' ⟨c,-(c*m)⟩) → a' = a ∧ b' = b := by
  obtain ⟨u,v⟩ := s
  refine ⟨(u + v/m)/2, (u-v/m)/(2*c), ?_, ?_⟩
  · simp only [addSection, smulSection, SectionH0.mk.injEq]
    constructor <;> field_simp <;> ring
  · intro a b e
    have eu := congrArg SectionH0.c0 e
    have ev := congrArg SectionH0.c1 e
    change u = a*1 + b*c at eu
    change v = a*m + b*(-(c*m)) at ev
    rw [eu, ev]
    constructor <;> field_simp <;> ring

end OMA.P_mo_318960

open OMA.P_mo_318960

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_318960.main := by
  intro k _ l h2 h0 h1
  have hl : l - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hL : 1 - l ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q x y hy hx0 hx1 hxL
    have hx : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    have hz : x - l ≠ 0 := sub_ne_zero.mpr hxL
    have d0l : l/x - l = -(l*(x-1))/x := by field_simp <;> ring
    have d11 : (x-l)/(x-1) - 1 = (1-l)/(x-1) := by field_simp <;> ring
    have d1l : (x-l)/(x-1) - l = (x*(1-l))/(x-1) := by field_simp <;> ring
    have dl1 : l*(x-1)/(x-l) - 1 = (x*(l-1))/(x-l) := by field_simp <;> ring
    have dll : l*(x-1)/(x-l) - l = (l*(l-1))/(x-l) := by field_simp <;> ring
    have d01 : l/x - 1 = -(x-l)/x := by field_simp <;> ring
    have sq (a d : k) (hd : d ≠ 0) :
        (-(a*y)/d)* (-(a*y)/d) = (a*a)/(d*d)*(y*y) := by
      field_simp <;> ring
    have hp : OnLegendre l (transX l p x) (transY l p x y) := by
      change y*y = x*(x-1)*(x-l) at hy
      cases p
      · exact hy
      all_goals
        simp only [OnLegendre, transX, transY, d01, d0l, d11, d1l, dl1, dll]
        rw [sq _ _ (mul_ne_zero (by assumption) (by assumption)), hy]
        field_simp <;> ring
    refine ⟨hp, ?_, ?_⟩ <;> cases p <;> cases q <;>
      simp only [transX, transY, e2Add, d01, d0l, d11, d1l, dl1, dll] <;>
      field_simp <;> ring
  · intro p q x hx0 hx1 hxL
    have hx : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    have hz : x - l ≠ 0 := sub_ne_zero.mpr hxL
    cases p <;> cases q <;> simp only [transX, canonFn, thetaCocycle, e2Add] <;>
      field_simp <;> ring
  · rintro ⟨p,a⟩ ⟨q,b⟩ ⟨r,c⟩
    cases p <;> cases q <;> cases r <;>
      simp [thetaMul, thetaInv, thetaOne, thetaCocycle, weilPairing, e2Add,
        h0, hl, hL, mul_ne_zero] <;>
      (repeat' apply And.intro) <;> (repeat' intro) <;> try first | assumption | (field_simp <;> ring)
  · rintro ⟨p,a⟩ ha
    change (∀ h : ThetaElem k, h.scalar ≠ 0 →
      thetaMul l ⟨p,a⟩ h = thetaMul l h ⟨p,a⟩) ↔ p = .inf
    constructor
    · intro e
      cases p
      · rfl
      all_goals
        exfalso
        first
        | have h := congrArg ThetaElem.scalar (e ⟨.p1,1⟩ one_ne_zero)
          simp [thetaMul, thetaCocycle] at h
          apply mul_ne_zero h2 ha
          linear_combination -h
        | have h := congrArg ThetaElem.scalar (e ⟨.p0,1⟩ one_ne_zero)
          simp [thetaMul, thetaCocycle] at h
          first
          | apply mul_ne_zero h2 ha
            linear_combination h
          | apply mul_ne_zero h2 (mul_ne_zero ha (inv_ne_zero h0))
            linear_combination h
    · rintro rfl ⟨q,b⟩ _
      cases q <;> simp [thetaMul, thetaCocycle, e2Add, mul_comm]
  · rintro ⟨p,a⟩ ⟨q,b⟩ ⟨u,v⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx0 hx1 hxL
      have hx : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
      have hz : x - l ≠ 0 := sub_ne_zero.mpr hxL
      cases p <;> simp only [thetaAct, evalSection, canonFn, transX] <;> field_simp <;> ring
    · simp [thetaAct, thetaOne]
    · cases p <;> cases q <;>
        simp only [thetaAct, thetaMul, e2Add, thetaCocycle, SectionH0.mk.injEq] <;>
        constructor <;> field_simp <;> ring
  · rintro ⟨⟨u,v⟩, hv, e⟩
    obtain ⟨a, ea⟩ := e ⟨.p0,1⟩ one_ne_zero
    obtain ⟨b, eb⟩ := e ⟨.p1,1⟩ one_ne_zero
    simp [thetaAct, smulSection] at ea eb
    obtain ⟨ha, ha'⟩ := ea
    obtain ⟨hb, hb'⟩ := eb
    change u ≠ 0 ∨ v ≠ 0 at hv
    have hu : u ≠ 0 := by
      intro z
      have zv : v = 0 := by simpa [z] using hb
      exact hv.elim (fun hn => hn z) (fun hn => hn zv)
    have ha0 : v = a*u*l := (div_eq_iff h0).mp ha
    have hq : v*v = l*u*u := by linear_combination v*ha0 - l*u*ha'
    have hf : 2*u*(l*u+v) = 0 := by linear_combination v*hb - u*hb' - hq
    have hs := (mul_eq_zero.mp hf).resolve_left (mul_ne_zero h2 hu)
    apply mul_ne_zero hl (mul_ne_zero h0 (mul_ne_zero hu hu))
    linear_combination hq - (v-l*u)*hs
  · intro m n hm hn
    dsimp only
    have hm0 : m ≠ 0 := by
      intro e
      simp [e] at hm
      exact h0 hm.symm
    have hn0 : n ≠ 0 := by
      intro e
      simp [e] at hn
      exact hL hn.symm
    have hc : 1 + m ≠ 0 := by
      intro e
      apply h1
      linear_combination -hm + (m-1)*e
    have ht : -((1+m)*m/n) = -(((1+m)/n)*m) := by
      field_simp <;> ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [thetaMul, thetaOne, e2Add, thetaCocycle, hm, h0]
    · simp only [thetaMul, thetaOne, e2Add, thetaCocycle, ThetaElem.mk.injEq, true_and]
      rw [← hn]
      field_simp <;> ring
    · simp [thetaMul, e2Add, thetaCocycle, mul_comm, mul_left_comm]
    · simp [thetaAct, theta0, ← hm, hm0, mul_div_assoc]
    · simp only [thetaAct, theta1, smulSection, SectionH0.mk.injEq]
      constructor
      · field_simp
        linear_combination -hm
      · field_simp <;> ring
    · simp only [thetaAct, theta0, theta1, SectionH0.mk.injEq]
      constructor
      · field_simp <;> ring
      · field_simp
        linear_combination hm
    · simp only [thetaAct, theta0, theta1, SectionH0.mk.injEq]
      constructor <;> field_simp <;>
        first | linear_combination -hm - hn | linear_combination hm - m*hn
    · intro s
      simp only [theta0, theta1, ht]
      exact basis h2 m ((1+m)/n) hm0 (div_ne_zero hc hn0) s
