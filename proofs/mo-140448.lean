import OMAStatements.S_mo_140448

open OMA.S_mo_140448

namespace OMA.P_mo_140448

/-- Test the two vertex partitions, the face partition and the Euler relation. -/
def passportDecidable {n : ℕ} (black white : Multiset ℕ) (p : RotationPair n) :
    Decidable (HasPassport black white p) := by
  unfold HasPassport
  infer_instance

/-- Enumerate edge-labeled trees by filtering the pairs of permutations. -/
def enumerate (n : ℕ) (black white : Multiset ℕ) : Finset (RotationPair n) :=
  letI : DecidablePred (HasPassport (n := n) black white) := passportDecidable black white
  Finset.univ.filter (HasPassport black white)

/-- Reflection across the horizontal axis exchanges the upper and lower arms. -/
def reflection : Equiv.Perm (Fin 8) :=
  Equiv.swap 0 1 * Equiv.swap 4 6 * Equiv.swap 5 7

end OMA.P_mo_140448

open OMA.P_mo_140448

set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_140448.main := by
  refine ⟨⟨enumerate, ?_⟩, ?_, reflection, ?_, ?_⟩
  · intro n black white p
    simp [enumerate]
  · letI := passportDecidable ([3, 3, 1, 1] : Multiset ℕ)
      ([2, 2, 2, 1, 1] : Multiset ℕ) firstTree
    decide
  · decide
  · decide
