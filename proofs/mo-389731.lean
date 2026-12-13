import OMAStatements.S_mo_389731
import Mathlib.Tactic.Abel

open OMA.S_mo_389731

namespace OMA.P_mo_389731

lemma neg_of_additive {A : Type} [AddCommGroup A] (F : A → A)
    (hF : ∀ a b, F (a + b) = F a + F b) (a : A) :
    F (-a) = -F a := by
  have hzero : F 0 = 0 := by
    apply add_left_cancel (a := F 0)
    simpa only [zero_add, add_zero] using (hF 0 0).symm
  apply add_left_cancel (a := F a)
  calc
    F a + F (-a) = F (a + -a) := (hF a (-a)).symm
    _ = F a + -F a := by rw [add_neg_cancel, hzero, add_neg_cancel]

end OMA.P_mo_389731

open OMA.P_mo_389731

theorem OMA.solution : type_of% @OMA.S_mo_389731.main := by
  intro O M instO instM HO idOp circ HM lcirc rcirc hO hM
  rcases hO with ⟨_, hid, _, _, closed, assoc, unitL, unitR⟩
  rcases hM with ⟨graded, _, lcAdd, rcAdd, _, lcClosed, rcClosed,
    assocL, assocMix, assocR, unitML, unitMR⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro k l i j f g hf hg hi hj
    exact ⟨closed k l i f g hf hg hi, Nat.add_le_add hi hj⟩
  · intro k l i j r f g h hf hg hi hj
    rw [assoc k l i j f g h hf hg hi hj, Nat.add_assoc]
  · intro i f
    rw [unitL, Nat.zero_add]
  · intro k i f hf hi
    rw [unitR k i f hf hi, Nat.add_zero]
  · intro k l i j r f g x hf hg hi hj
    rw [assocL k l i j f g x hf hg hi hj, Nat.add_assoc]
  · intro k l i j r f x g hf hx hi hj
    rw [assocMix k l i j f x g hf hx hi hj, Nat.add_assoc]
  · intro k l i j r x g h hx hg hi hj
    rw [assocR k l i j x g h hx hg hi hj, Nat.add_assoc]
  · intro i x
    rw [unitML, Nat.zero_add]
  · intro k i x hx hi
    rw [unitMR k i x hx hi, Nat.add_zero]
  · intro D hD
    have he := hD.2 0 0 0 idOp idOp hid hid (Nat.le_refl 0)
    rw [unitL, unitMR 0 0 (D idOp) (hD.1 0 idOp hid) (Nat.le_refl 0), unitML] at he
    apply add_left_cancel (a := D idOp)
    simpa only [add_zero] using he.symm
  · intro μ hμ k l m i j f g h hf hg hh hi hj
    have he := hμ.2 k l m i j f g h hf hg hh hi hj
    calc
      _ = (μ i f (circ j g h) + lcirc i f (μ j g h)) -
          (μ (i + j) (circ i f g) h + rcirc (i + j) (μ i f g) h) := by abel
      _ = 0 := by rw [← he, sub_self]
  · intro η hη
    constructor
    · intro k l i f g hf hg hi
      obtain ⟨_, add_mem, neg_mem⟩ := graded (k + l)
      exact add_mem _ _
        (add_mem _ _ (lcClosed k l i f (η g) hf (hη l g hg) hi)
          (neg_mem _ (hη (k + l) _ (closed k l i f g hf hg hi))))
        (rcClosed k l i (η f) g (hη k f hf) hg hi)
    · intro k l m i j f g h hf hg hh hi hj
      have lcNeg (a : Nat) (u : O) (x : M) :
          lcirc a u (-x) = -lcirc a u x :=
        neg_of_additive (lcirc a u) (lcAdd a u) x
      have rcNeg (a : Nat) (u : O) (x : M) :
          rcirc a (-x) u = -rcirc a x u :=
        neg_of_additive (fun y => rcirc a y u) (fun y z => rcAdd a y z u) x
      simp only [operadCoboundary, lcAdd, rcAdd, lcNeg, rcNeg]
      rw [assoc k l i j f g h hf hg hi hj,
        assocL k l i j f g (η h) hf hg hi hj,
        assocMix k l i j f (η g) h hf (hη l g hg) hi hj,
        assocR k l i j (η f) g h (hη k f hf) hg hi hj]
      abel
  · intro η hη
    constructor
    · intro hz
      refine ⟨hη, ?_⟩
      intro k l i f g hf hg hi
      calc
        η (circ i f g) = (rcirc i (η f) g + lcirc i f (η g)) -
            operadCoboundary circ lcirc rcirc η i f g := by
          unfold operadCoboundary
          abel
        _ = _ := by rw [hz k l i f g hf hg hi, sub_zero]
    · intro hD k l i f g hf hg hi
      unfold operadCoboundary
      rw [hD.2 k l i f g hf hg hi]
      abel
