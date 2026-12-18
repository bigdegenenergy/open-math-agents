import OMAStatements.S_mo_413581

open OMA.S_mo_413581

namespace OMA.P_mo_413581

def turn (t : ℤ) : Equiv.Perm (ℤ × ℤ) where
  toFun p := (t - p.2, p.1 + p.2)
  invFun p := (p.1 + p.2 - t, t - p.1)
  left_inv p := by
    apply Prod.ext <;> dsimp <;> ring
  right_inv p := by
    apply Prod.ext <;> dsimp <;> ring

lemma turn_six (t : ℤ) : turn t ^ 6 = 1 := by
  apply Equiv.ext
  intro p
  simp only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  apply Prod.ext <;> dsimp [turn] <;> ring

lemma braid : turn 0 * turn 1 * turn 0 = turn 1 * turn 0 * turn 1 := by
  apply Equiv.ext
  intro p
  simp only [Equiv.Perm.mul_apply]
  apply Prod.ext <;> dsimp [turn] <;> ring

def gen (i : Fin 2) : Equiv.Perm (ℤ × ℤ) := if i = 0 then turn 0 else turn 1

def action : PresentedGroup rels →* Equiv.Perm (ℤ × ℤ) :=
  PresentedGroup.toGroup (f := gen) (by
    intro r hr
    simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · simp [gen, braid]
    · simp [gen, turn_six]
    · simp [gen, turn_six])

lemma translation (p : ℤ × ℤ) : (turn 1 * (turn 0)⁻¹) p = (p.1 + 1, p.2) := by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  apply Prod.ext <;> dsimp [turn] <;> ring

lemma translation_pow (n : ℕ) :
    (((turn 1 * (turn 0)⁻¹) ^ n) (0, 0)).1 = (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, translation]
    simp [ih]

lemma group_infinite : Infinite (PresentedGroup rels) := by
  let g : PresentedGroup rels := PresentedGroup.of 1 * (PresentedGroup.of 0)⁻¹
  have hg (n : ℕ) : action (g ^ n) = (turn 1 * (turn 0)⁻¹) ^ n := by
    simp [g, action, gen]
  apply Infinite.of_injective (fun n : ℕ => g ^ n)
  intro m n h
  have hh := congrArg (fun x : PresentedGroup rels => (action x (0, 0)).1) h
  change (action (g ^ m) (0, 0)).1 = (action (g ^ n) (0, 0)).1 at hh
  rw [hg, hg, translation_pow, translation_pow] at hh
  exact_mod_cast hh

end OMA.P_mo_413581

theorem OMA.solution : type_of% @OMA.S_mo_413581.main := by
  intro k _ h
  letI := h
  letI := OMA.P_mo_413581.group_infinite
  have hf := Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv k (S := k) (M := PresentedGroup rels))
  rcases Module.finite_finsupp_self_iff.mp hf with hs | hs
  · exact (zero_ne_one (α := k)) (hs.elim _ _)
  · exact not_finite (PresentedGroup rels)
