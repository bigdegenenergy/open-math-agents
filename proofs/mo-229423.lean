import OMAStatements.S_mo_229423
import Mathlib.GroupTheory.Commutator.Basic

open OMA.S_mo_229423

theorem OMA.solution : type_of% @OMA.S_mo_229423.main := by
  intro G _ _ _
  have hc : Continuous (OMA.S_mo_229423.commutator G) := by
    unfold OMA.S_mo_229423.commutator
    exact ((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_snd.inv
  refine ⟨hc, fun x y => commutatorElement_inv x y, fun _ _ =>
    commutatorElement_eq_one_iff_commute, ?_⟩
  have hw (p : G × G) (h : p.1 = 1 ∨ p.2 = 1) : OMA.S_mo_229423.commutator G p = 1 := by
    rcases h with h | h <;> simp [OMA.S_mo_229423.commutator, h]
  have hr : ∀ p q, (wedgeSetoid G).r p q → OMA.S_mo_229423.commutator G p = OMA.S_mo_229423.commutator G q := by
    intro p q h
    change p = q ∨ ((p.1 = 1 ∨ p.2 = 1) ∧ (q.1 = 1 ∨ q.2 = 1)) at h
    rcases h with rfl | ⟨hp, hq⟩
    · rfl
    · exact (hw p hp).trans (hw q hq).symm
  refine ⟨Quotient.lift (OMA.S_mo_229423.commutator G) hr, ⟨hc.quotient_lift hr, fun _ => rfl⟩, ?_⟩
  intro f hf
  funext z
  refine Quotient.ind (motive := fun q => f q = Quotient.lift _ hr q) ?_ z
  exact fun p => hf.2 p
