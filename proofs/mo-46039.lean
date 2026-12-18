import OMAStatements.S_mo_46039

open OMA.S_mo_46039

theorem OMA.solution : type_of% @OMA.S_mo_46039.main := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · intro p hp
    have hfour : (2 : ZMod 5) * 2 = -1 := by decide +kernel
    constructor
    · change (2 * p.2) ^ 2 = (-p.1) ^ 3 - (-p.1)
      change p.2 ^ 2 = p.1 ^ 3 - p.1 at hp
      calc
        (2 * p.2) ^ 2 = (2 * 2) * p.2 ^ 2 := by ring
        _ = (-p.1) ^ 3 - (-p.1) := by rw [hfour, hp]; ring
    · change (-(-p.1), 2 * (2 * p.2)) = (p.1, -p.2)
      rw [neg_neg, ← mul_assoc, hfour, neg_one_mul]
  · decide +kernel
