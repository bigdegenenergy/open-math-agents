import OMAStatements.S_mo_499156
import Mathlib.Tactic

open OMA.S_mo_499156

namespace OMA.P_mo_499156

lemma weight_inj : Function.Injective weight := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change (b : ℤ) - a = (d : ℤ) - c at h₁
  change -(a : ℤ) - b = -(c : ℤ) - d at h₂
  have ha : a = c := by omega
  have hb : b = d := by omega
  simp [ha, hb]

end OMA.P_mo_499156

theorem OMA.solution : type_of% @OMA.S_mo_499156.main := by
  classical
  intro S ι act fin degree g hd hs
  have hdeg (w : ι × Exponent) : degree (value g w) = wordDegree degree g w :=
    hd w.2 (g w.1)
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have h : IsAntichain (· ≤ ·) (minimalMeet g i j) :=
      setOfPred_minimal_antichain _
    exact ⟨WellQuasiOrderedLE.finite_of_isAntichain h, h⟩
  · intro w z
    constructor
    · intro h
      have he : value g w = value g z := Quotient.exact h
      have hm : meets g w.1 z.1 w.2 := ⟨z.2, he⟩
      obtain ⟨a, ha, ham⟩ := exists_minimal_le_of_wellFoundedLT _ _ hm
      exact ⟨(hdeg w).symm.trans (he ▸ hdeg z), a, ham, ha⟩
    · rintro ⟨hdegEq, a, ha, haw⟩
      have ham : Minimal (meets g w.1 z.1) a := ha
      obtain ⟨b,hb⟩ := ham.prop
      let d : Exponent := (w.2.1 - a.1, w.2.2 - a.2)
      have hdadd : d + a = w.2 := by
        apply Prod.ext
        · change w.2.1 - a.1 + a.1 = w.2.1
          exact Nat.sub_add_cancel haw.1
        · change w.2.2 - a.2 + a.2 = w.2.2
          exact Nat.sub_add_cancel haw.2
      have he : value g w = (d + b) +ᵥ g z.1 := by
        change w.2 +ᵥ g w.1 = (d + b) +ᵥ g z.1
        rw [← hdadd, add_vadd, add_vadd, hb]
      have hedeg : weight (d + b) + degree (g z.1) =
          weight z.2 + degree (g z.1) := by
        calc
          _ = degree ((d + b) +ᵥ g z.1) := (hd _ _).symm
          _ = degree (value g w) := congrArg degree he.symm
          _ = wordDegree degree g w := hdeg w
          _ = _ := hdegEq
      have hex : d + b = z.2 :=
        OMA.P_mo_499156.weight_inj (add_right_cancel hedeg)
      apply Quotient.sound
      change value g w = z.2 +ᵥ g z.1
      simpa only [hex] using he
  · intro K field
    let E : Presented g ≃ S := Setoid.quotientKerEquivOfSurjective (value g) hs
    have hE (w : ι × Exponent) : E ⟦w⟧ = value g w := rfl
    refine ⟨Finsupp.mapDomain.linearEquiv K K E, ?_, ?_⟩
    · intro w c
      exact ⟨by simp [Finsupp.mapDomain_single, hE], hdeg w⟩
    · intro a f
      change Finsupp.mapDomain E (Finsupp.mapDomain (translate g a) f) =
        Finsupp.mapDomain (fun s : S => a +ᵥ s) (Finsupp.mapDomain E f)
      rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      congr 1
      funext q
      refine Quotient.inductionOn q ?_
      intro w
      change value g (w.1, a + w.2) = a +ᵥ value g w
      exact add_vadd _ _ _
