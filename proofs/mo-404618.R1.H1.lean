import OMAReductions.R_mo_404618_R1

open Function OMA.S_mo_404618

-- Credit: @bigdegenenergy.
namespace AntAdjacent

private def shift (a : Cell) : Cell ↪ Cell where
  toFun p := (a.1 + p.1, a.2 + p.2)
  inj' := by
    intro p q h
    exact Prod.ext (add_left_cancel (congrArg Prod.fst h))
      (add_left_cancel (congrArg Prod.snd h))

private def shiftAnt (a : Cell) (u : Ant) : Ant :=
  ⟨shift a u.position, u.direction⟩

private theorem shiftAnt_inj (a : Cell) : Injective (shiftAnt a) := by
  intro u v h
  have hp := (shift a).injective (congrArg Ant.position h)
  have hd := congrArg Ant.direction h
  cases u
  cases v
  simp_all [shiftAnt]

private def shiftConfig (a : Cell) (s : Configuration) : Configuration :=
  ⟨s.black.map (shift a), shiftAnt a s.first, shiftAnt a s.second⟩

private theorem shift_mem (a : Cell) (b : Finset Cell) (p : Cell) :
    shift a p ∈ b.map (shift a) ↔ p ∈ b := by
  simp

private theorem shift_toggle (a : Cell) (b : Finset Cell) (p : Cell) :
    toggle (b.map (shift a)) (shift a p) = (toggle b p).map (shift a) := by
  by_cases h : p ∈ b <;> simp [toggle, shift_mem, h, Finset.map_erase, Finset.map_insert]

private theorem shift_move (a : Cell) (b : Finset Cell) (u : Ant) :
    moveAnt (b.map (shift a)) (shiftAnt a u) = shiftAnt a (moveAnt b u) := by
  rcases u with ⟨⟨x, y⟩, ⟨dx, dy⟩⟩
  by_cases h : (x, y) ∈ b
  all_goals
    simp only [moveAnt, shiftAnt, shift_mem, h, if_true, if_false]
    congr 1 <;> apply Prod.ext <;> change _ + _ + _ = _ + (_ + _) <;> exact add_assoc ..

private theorem shiftAnt_pos (a : Cell) (u : Ant) :
    (shiftAnt a u).position = shift a u.position := rfl

private theorem shift_step (a : Cell) (s : Configuration) :
    step (shiftConfig a s) = shiftConfig a (step s) := by
  simp only [step, shiftConfig, shiftAnt_pos, shift_toggle, shift_move]

private theorem shift_iterate (a : Cell) (n : ℕ) (s : Configuration) :
    (step^[n]) (shiftConfig a s) = shiftConfig a ((step^[n]) s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, shift_step]

private theorem shift_returns (a p q : Cell) (n : ℕ) :
    Returns (shift a p) (shift a q) n ↔ Returns p q n := by
  have init : initial (shift a p) (shift a q) = shiftConfig a (initial p q) := rfl
  unfold Returns
  dsimp only
  rw [init, shift_iterate]
  simp only [shiftConfig, Finset.map_inj, (shiftAnt_inj a).eq_iff]

private instance (p q : Cell) (n : ℕ) : Decidable (Returns p q n) := by
  unfold Returns
  infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem canonical (d : ℤ) (hd : d = 1 ∨ d = -1) :
    IsLeast {t : ℕ | 0 < t ∧ Returns (0, 0) (d, 0) t} 28 := by
  constructor
  · change 0 < 28 ∧ Returns (0, 0) (d, 0) 28
    rcases hd with rfl | rfl <;> decide
  · intro n hn
    change 0 < n ∧ Returns (0, 0) (d, 0) n at hn
    by_contra! h
    have hlo := hn.1
    have hret := hn.2
    clear hn
    rcases hd with rfl | rfl <;> interval_cases n <;> exact (by decide : ¬ Returns _ _ _) hret

end AntAdjacent

open AntAdjacent in
theorem OMA.solution : OMA.R_mo_404618_R1.H1 := by
  intro p q hx hy
  let d := q.1 - p.1
  have hd : d = 1 ∨ d = -1 := by
    change q.1 - p.1 = 1 ∨ q.1 - p.1 = -1
    omega
  have hp : shift p (0, 0) = p := by
    change (p.1 + 0, p.2 + 0) = p
    simp
  have hq : shift p (d, 0) = q := by
    change (p.1 + (q.1 - p.1), p.2 + 0) = q
    exact Prod.ext (by omega) (by simpa using hy)
  have hr (n : ℕ) : Returns p q n ↔ Returns (0, 0) (d, 0) n := by
    simpa only [hp, hq] using shift_returns p (0, 0) (d, 0) n
  simpa only [hr] using canonical d hd
