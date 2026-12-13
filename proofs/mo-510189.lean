import OMAStatements.S_mo_510189

open OMA.S_mo_510189

namespace OMA.P_mo_510189

theorem otherColor {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem flipProper {V : Type} {G : SimpleGraph V} {c : V → Bool}
    (hc : IsProper2Coloring G c) : IsProper2Coloring G (fun v => !(c v)) := by
  intro u v huv h
  exact hc u v huv (by simpa using congrArg Bool.not h)

theorem walkAgreement {V : Type} {G : SimpleGraph V} {c d : V → Bool}
    (hc : IsProper2Coloring G c) (hd : IsProper2Coloring G d)
    {u v : V} (p : G.Walk u v) : (d u = c u) ↔ (d v = c v) := by
  induction p with
  | nil => rfl
  | @cons u w v h _ ih =>
    rw [otherColor (hc u w h), otherColor (hd u w h)]
    exact (show (!(d w)) = (!(c w)) ↔ d w = c w from
      ⟨fun e => by simpa using congrArg Bool.not e, congrArg Bool.not⟩).trans ih

theorem twoColorings (V : Type) (G : SimpleGraph V)
    (hV : Nonempty V) (hG : G.Connected)
    (c : V → Bool) (hc : IsProper2Coloring G c) :
    c ≠ (fun v => !(c v)) ∧
    IsProper2Coloring G (fun v => !(c v)) ∧
    ∀ d : V → Bool, IsProper2Coloring G d → d = c ∨ d = (fun v => !(c v)) := by
  classical
  obtain ⟨root⟩ := hV
  refine ⟨?_, flipProper hc, ?_⟩
  · intro h
    have e : c root = !(c root) := congrFun h root
    have noFix (b : Bool) : b ≠ !b := by cases b <;> decide
    exact noFix (c root) e
  · intro d hd
    have agree (v : V) : (d root = c root) ↔ (d v = c v) := by
      obtain ⟨p⟩ := hG root v
      exact walkAgreement hc hd p
    by_cases e : d root = c root
    · exact Or.inl (funext fun v => (agree v).mp e)
    · exact Or.inr (funext fun v => otherColor fun ev => e ((agree v).mpr ev))

end OMA.P_mo_510189

open OMA.P_mo_510189

theorem OMA.solution : type_of% @OMA.S_mo_510189.main := by
  refine ⟨twoColorings, ?_⟩
  intro Ω V G hΩ hG
  let Ω' := { p : (T : Ω) × (V T → Bool) // IsProper2Coloring (G p.1) p.2 }
  let π : Ω' → Ω := fun x => x.1.1
  have fibers (T : Ω) : ∃ x₁ x₂ : Ω', x₁ ≠ x₂ ∧ π x₁ = T ∧ π x₂ = T ∧
      ∀ x : Ω', π x = T → x = x₁ ∨ x = x₂ := by
    obtain ⟨hV, hconn, c, hc⟩ := hG T
    obtain ⟨hne, hflip, hunique⟩ := twoColorings (V T) (G T) hV hconn c hc
    refine ⟨⟨⟨T, c⟩, hc⟩, ⟨⟨T, fun v => !(c v)⟩, hflip⟩, ?_, rfl, rfl, ?_⟩
    · intro e
      exact hne (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val e)).2)
    · rintro ⟨⟨U, d⟩, hd⟩ e
      change U = T at e
      subst U
      rcases hunique d hd with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  refine ⟨fibers, ?_⟩
  rintro ⟨F, hF⟩
  obtain ⟨T⟩ := hΩ
  obtain ⟨x₁, x₂, hne, h₁, h₂, _⟩ := fibers T
  exact hne ((hF x₁).symm.trans ((congrArg F (h₁.trans h₂.symm)).trans (hF x₂)))
