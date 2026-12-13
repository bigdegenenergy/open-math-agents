import OMAStatements.S_mo_235581
import Mathlib.Tactic

open OMA.S_mo_235581

namespace OMA.P_mo_235581

def split (p : GrPlus22) : S2 × S2 :=
  let q : Fin 6 → ℝ := p.val
  ⟨⟨(q 0 + q 5, q 1 - q 4, q 2 + q 3), by
      dsimp [q]
      linear_combination p.property.2 + 2 * p.property.1⟩,
   ⟨(q 0 - q 5, q 1 + q 4, q 2 - q 3), by
      dsimp [q]
      linear_combination p.property.2 - 2 * p.property.1⟩⟩

noncomputable def join (s : S2 × S2) : GrPlus22 :=
  let x : ℝ × ℝ × ℝ := s.1.val
  let y : ℝ × ℝ × ℝ := s.2.val
  ⟨![(x.1 + y.1) / 2, (x.2.1 + y.2.1) / 2, (x.2.2 + y.2.2) / 2,
      (x.2.2 - y.2.2) / 2, (y.2.1 - x.2.1) / 2, (x.1 - y.1) / 2], by
    constructor <;> simp [x, y]
    · linear_combination (s.1.property - s.2.property) / 4
    · linear_combination (s.1.property + s.2.property) / 2⟩

noncomputable def equivalence : GrPlus22 ≃ S2 × S2 where
  toFun := split
  invFun := join
  left_inv p := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [join, split] <;> ring
  right_inv s := by
    apply Prod.ext <;> apply Subtype.ext
    all_goals
      apply Prod.ext
      · simp [split, join] <;> ring
      · apply Prod.ext <;> simp [split, join] <;> ring

end OMA.P_mo_235581

theorem OMA.solution : type_of% @OMA.S_mo_235581.main := by
  constructor
  · intro u v hu hv huv
    constructor <;> simp [wedge]
    · ring
    · linear_combination (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) * hu + hv -
        (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) * huv
  · exact ⟨OMA.P_mo_235581.equivalence⟩
