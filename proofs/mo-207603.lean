import OMAStatements.S_mo_207603

open OMA.S_mo_207603

namespace OMA.P_mo_207603

def diagSetoid {A Y : Type*} [CommGroup A] (G : Subgroup A) [MulAction G Y] :
    Setoid (A × Y) where
  r := DiagRel G
  iseqv := by
    constructor
    · rintro ⟨a, y⟩
      exact ⟨1, by simp⟩
    · rintro ⟨a, y⟩ q ⟨g, rfl⟩
      exact ⟨g⁻¹, by simp [← mul_assoc, ← mul_smul]⟩
    · rintro ⟨a, y⟩ q r ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨h * g, by simp [mul_assoc, mul_smul]⟩

end OMA.P_mo_207603

open OMA.P_mo_207603

theorem OMA.solution : type_of% @OMA.S_mo_207603.main := by
  intro A Y _ G _ hfree
  refine ⟨?_, ?_⟩
  · intro g p hp
    exact hfree g p.2 (congrArg Prod.snd hp)
  let act (a : A) : Quot (DiagRel G (Y := Y)) → Quot (DiagRel G (Y := Y)) :=
    Quot.lift (fun p => Quot.mk _ (a * p.1, p.2)) (by
      rintro ⟨b, y⟩ q ⟨g, rfl⟩
      exact Quot.sound (show DiagRel G (a * b, y) (a * (g.1 * b), g • y) from
        ⟨g, by simp [mul_left_comm]⟩))
  refine ⟨act, fun _ _ _ => rfl, ?_, ?_⟩
  · intro a x
    refine Quot.inductionOn x ?_
    rintro ⟨b, y⟩ hx
    change Quot.mk (DiagRel G) (a * b, y) = Quot.mk _ (b, y) at hx
    have hr : DiagRel G (a * b, y) (b, y) :=
      Quotient.exact (s := diagSetoid G) hx
    obtain ⟨g, hg⟩ := hr
    have hg1 := hfree g y (congrArg Prod.snd hg)
    subst g
    apply mul_right_cancel (b := b)
    simpa using congrArg Prod.fst hg
  · rintro ⟨g, hg⟩ ⟨y⟩ φ hφ ⟨c, hc⟩
    have he : Quot.mk (DiagRel G) (1, y) = act g.1 (Quot.mk _ (1, g • y)) := by
      change Quot.mk (DiagRel G) (1, y) = Quot.mk _ (g.1 * 1, g • y)
      exact Quot.sound ⟨g, rfl⟩
    have h : c = g.1 * c := calc
      c = φ (Quot.mk _ (1, y)) := (hc y).symm
      _ = φ (act g.1 (Quot.mk _ (1, g • y))) := congrArg φ he
      _ = g.1 * φ (Quot.mk _ (1, g • y)) := hφ g.1 (Quot.mk (DiagRel G) (1, g • y))
      _ = g.1 * c := congrArg (g.1 * ·) (hc (g • y))
    apply hg
    apply Subtype.ext
    apply mul_right_cancel (b := c)
    simpa using h.symm
