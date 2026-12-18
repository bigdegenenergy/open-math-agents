import OMAStatements.S_mo_191593

open OMA.S_mo_191593

namespace OMA.P_mo_191593

-- Bose, Shrikhande and Parker, Orthogonal Latin Squares and Euler's Conjecture,
-- Example (10), p. 200. The tens and units digits are the two entries.
def entries : Fin 10 → Fin 10 → ℕ :=
  ![![0, 67, 58, 49, 91, 83, 75, 12, 24, 36],
    ![76, 11, 7, 68, 59, 92, 84, 23, 35, 40],
    ![85, 70, 22, 17, 8, 69, 93, 34, 46, 51],
    ![94, 86, 71, 33, 27, 18, 9, 45, 50, 62],
    ![19, 95, 80, 72, 44, 37, 28, 56, 61, 3],
    ![38, 29, 96, 81, 73, 55, 47, 60, 2, 14],
    ![57, 48, 39, 90, 82, 74, 66, 1, 13, 25],
    ![21, 32, 43, 54, 65, 6, 10, 77, 88, 99],
    ![42, 53, 64, 5, 16, 20, 31, 89, 97, 78],
    ![63, 4, 15, 26, 30, 41, 52, 98, 79, 87]]

def left (i j : Fin 10) : Fin 10 := Fin.ofNat 10 (entries i j / 10)
def right (i j : Fin 10) : Fin 10 := Fin.ofNat 10 (entries i j)

set_option maxHeartbeats 2000000 in
theorem leftLatin : IsLatin left := by
  constructor
  · change ∀ i j k : Fin 10, left i j = left i k → j = k
    decide +kernel
  · change ∀ j i k : Fin 10, left i j = left k j → i = k
    decide +kernel

set_option maxHeartbeats 2000000 in
theorem rightLatin : IsLatin right := by
  constructor
  · change ∀ i j k : Fin 10, right i j = right i k → j = k
    decide +kernel
  · change ∀ j i k : Fin 10, right i j = right k j → i = k
    decide +kernel

set_option maxHeartbeats 4000000 in
theorem entriesOrthogonal : Orthogonal left right := by
  have checked : ∀ i j k l : Fin 10,
      left i j = left k l → right i j = right k l → i = k ∧ j = l := by
    decide +kernel
  intro p q h
  obtain ⟨hi, hj⟩ := checked p.1 p.2 q.1 q.2 (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact Prod.ext hi hj

end OMA.P_mo_191593

theorem OMA.solution : type_of% @OMA.S_mo_191593.main := by
  exact ⟨_, _, P_mo_191593.leftLatin, P_mo_191593.rightLatin, P_mo_191593.entriesOrthogonal⟩
