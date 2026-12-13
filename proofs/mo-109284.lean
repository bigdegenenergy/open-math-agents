import OMAStatements.S_mo_109284
import Mathlib.Tactic

open OMA.S_mo_109284

namespace OMA.P_mo_109284

@[simp] theorem flip_val (s : Sign) : s.flip.val = -s.val := by
  cases s <;> decide

theorem smoothing (cs : List Crossing) :
    othersSelfWrithe true false cs - othersSelfWrithe false false cs = interArcWrithe cs ∧
    othersSelfWrithe false false cs - othersSelfWrithe true true cs = interArcWrithe cs := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    obtain ⟨h₁, h₂⟩ := ih
    rcases c with ⟨a, b, s⟩
    simp only [othersSelfWrithe, interArcWrithe, List.map_cons, List.sum_cons] at h₁ h₂ ⊢
    cases a <;> cases b <;> simp [sameComp, unorientedFactor] at h₁ h₂ ⊢ <;> omega

theorem smooth_diagram (D : FocusedLink) :
    (D.isSelf = true →
      meanWrithe D - orientedSmoothWrithe D = interArcWrithe D.others ∧
      orientedSmoothWrithe D - unorientedSmoothWrithe D = interArcWrithe D.others) ∧
    (D.isSelf = false →
      orientedSmoothWrithe D - meanWrithe D = interArcWrithe D.others ∧
      meanWrithe D - unorientedSmoothWrithe D = interArcWrithe D.others) := by
  constructor <;> intro h <;>
    simpa [meanWrithe, orientedSmoothWrithe, unorientedSmoothWrithe, h] using smoothing D.others

theorem mirror_self (b r : Bool) (cs : List Crossing) :
    othersSelfWrithe b r (cs.map (fun c => { c with sign := c.sign.flip })) =
      -othersSelfWrithe b r cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [othersSelfWrithe, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    by_cases hc : sameComp b c.s1 c.s2 = true <;>
      by_cases hr : r = true <;> simp [hc, hr, mul_neg] <;> omega

theorem mirror_inter (cs : List Crossing) :
    interArcWrithe (cs.map (fun c => { c with sign := c.sign.flip })) = -interArcWrithe cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨a, b, s⟩
    simp only [interArcWrithe, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    cases a <;> cases b <;> simp <;> omega

theorem inter_zero (cs : List Crossing)
    (h : ∀ c, c ∈ cs → ¬((c.s1 = Strand.p1 ∧ c.s2 = Strand.p2) ∨
                         (c.s1 = Strand.p2 ∧ c.s2 = Strand.p1))) :
    interArcWrithe cs = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem c hx))
    rcases c with ⟨a, b, s⟩
    simp only [interArcWrithe, List.map_cons, List.sum_cons] at ht ⊢
    rw [ht]
    cases a <;> cases b <;> simp_all

end OMA.P_mo_109284

open OMA.P_mo_109284

theorem OMA.solution : type_of% @OMA.S_mo_109284.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D
    refine ⟨?_, smooth_diagram D⟩
    cases h : D.isSelf <;> simp [selfWrithe, FocusedLink.flipCenter, meanWrithe, h] <;> omega
  · intro D
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · cases h : D.isSelf <;>
        simp [selfWrithe, FocusedLink.mirror, h, mirror_self, neg_add, add_comm]
    · simp [meanWrithe, FocusedLink.mirror, mirror_self]
    · simp [orientedSmoothWrithe, FocusedLink.mirror, mirror_self]
    · simp [unorientedSmoothWrithe, FocusedLink.mirror, mirror_self]
    · exact mirror_inter D.others
  · intro cs extra hd
    have hz : interArcWrithe extra = 0 := by
      apply inter_zero
      intro c hc
      have he := hd c hc
      rcases c with ⟨a, b, s⟩
      cases a <;> cases b <;> simp_all [isDisjointCrossing]
    unfold interArcWrithe at hz ⊢
    simp [hz]
  · intro D h
    have hz := inter_zero D.others h
    obtain ⟨hs, hf⟩ := smooth_diagram D
    refine ⟨hz, ?_⟩
    cases hb : D.isSelf
    · obtain ⟨h₁, h₂⟩ := hf hb
      constructor <;> omega
    · obtain ⟨h₁, h₂⟩ := hs hb
      constructor <;> omega
  · intro s ext
    cases s <;> simp [interArcWrithe, Sign.flip, Sign.val] <;> omega
  · decide
