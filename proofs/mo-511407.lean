import OMAStatements.S_mo_511407
import Mathlib.Tactic.Ring

open OMA.S_mo_511407

theorem OMA.solution : type_of% @OMA.S_mo_511407.main := by
  intro R _ N
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x a b
    apply Prod.ext
    · change (x.1 * a + x.2 * N a) * b + x.2 * a * N b =
        x.1 * (a * b) + x.2 * N (a * b)
      rw [N.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    · exact mul_assoc x.2 a b
  · rintro ⟨u, v⟩
    simp [rightAct, N.map_one_eq_zero]
  · intro x y a
    apply Prod.ext
    · change (x.1 + y.1) * a + (x.2 + y.2) * N a =
        (x.1 * a + x.2 * N a) + (y.1 * a + y.2 * N a)
      ring
    · exact add_mul x.2 y.2 a
  · intro x a b
    apply Prod.ext
    · change x.1 * (a + b) + x.2 * N (a + b) =
        (x.1 * a + x.2 * N a) + (x.1 * b + x.2 * N b)
      rw [N.map_add]
      ring
    · exact mul_add x.2 a b
  · intro a b x
    apply Prod.ext
    · change a * x.1 * b + a * x.2 * N b = a * (x.1 * b + x.2 * N b)
      ring
    · exact mul_assoc a x.2 b
  · intro r a
    simp [leftAct, rightAct]
  · intro x a
    exact ⟨rfl, rfl⟩
  · intro r s h
    exact congrArg Prod.fst h
  · intro r
    exact ⟨(0, r), rfl⟩
  · rintro ⟨u, v⟩
    constructor
    · intro h
      change v = 0 at h
      subst v
      exact ⟨u, rfl⟩
    · rintro ⟨r, h⟩
      exact (congrArg Prod.snd h).symm
