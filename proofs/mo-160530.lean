import OMAStatements.S_mo_160530

open OMA.S_mo_160530

namespace OMA.P_mo_160530

def zeroRow : Fin 4 → Bool := fun _ => false

def flipRow (a r : Fin 4 → Bool) : Fin 4 → Bool := fun k => Bool.xor (a k) (r k)

theorem flip_dot (a r s : Fin 4 → Bool) :
    dot (flipRow a r) (flipRow a s) = dot r s := by
  have h : ∀ a b c : Bool, sgn (Bool.xor a b) * sgn (Bool.xor a c) = sgn b * sgn c := by
    decide
  unfold dot flipRow
  exact Finset.sum_congr rfl fun k _ => h (a k) (r k) (s k)

theorem flip_self (a : Fin 4 → Bool) : flipRow a a = zeroRow := by
  funext k
  change Bool.xor (a k) (a k) = false
  cases a k <;> rfl

theorem flip_left (a r s : Fin 4 → Bool) :
    dot (flipRow a r) s = dot r (flipRow a s) := by
  have hh : flipRow a (flipRow a s) = s := by
    funext k
    have h : ∀ b c : Bool, Bool.xor b (Bool.xor b c) = c := by decide
    exact h (a k) (s k)
  rw [← flip_dot a r (flipRow a s), hh]

theorem extend_one : ∃ r : Fin 4 → Bool, dot r zeroRow = 0 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem extend_two : ∀ b : Fin 4 → Bool, dot b zeroRow = 0 →
    ∃ r : Fin 4 → Bool, dot r zeroRow = 0 ∧ dot r b = 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem extend_three : ∀ b c : Fin 4 → Bool,
    dot b zeroRow = 0 → dot c zeroRow = 0 → dot b c = 0 →
    ∃ r : Fin 4 → Bool, dot r zeroRow = 0 ∧ dot r b = 0 ∧ dot r c = 0 := by
  decide +kernel

def fullMatrix : Fin 4 → Fin 4 → Bool :=
  ![zeroRow, ![false, false, true, true], ![false, true, false, true],
    ![false, true, true, false]]

theorem full_ortho : Ortho fullMatrix := by
  unfold Ortho
  decide +kernel

theorem full_maximal : ¬ ∃ r : Fin 4 → Bool, ∀ i, dot r (fullMatrix i) = 0 := by
  decide +kernel

end OMA.P_mo_160530

open OMA.P_mo_160530

theorem OMA.solution : type_of% @OMA.S_mo_160530.main := by
  refine ⟨⟨fullMatrix, full_ortho, full_maximal⟩, ?_⟩
  intro m hm
  by_contra h
  obtain ⟨M, hM, hno⟩ := hm
  apply hno
  have cases_m : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases cases_m with rfl | rfl | rfl | rfl
  · exact ⟨zeroRow, fun i => Fin.elim0 i⟩
  · obtain ⟨r, hr⟩ := extend_one
    refine ⟨flipRow (M 0) r, ?_⟩
    intro i
    fin_cases i
    change dot (flipRow (M 0) r) (M 0) = 0
    rw [flip_left, flip_self]
    exact hr
  · let a := M 0
    have hb : dot (flipRow a (M 1)) zeroRow = 0 := by
      rw [← flip_self a, flip_dot]
      exact hM 1 0 (by decide)
    obtain ⟨r, hr, hrb⟩ := extend_two _ hb
    rw [← flip_self a] at hr
    refine ⟨flipRow a r, ?_⟩
    intro i
    fin_cases i
    · exact (flip_left a r (M 0)).trans hr
    · exact (flip_left a r (M 1)).trans hrb
  · let a := M 0
    have hb : dot (flipRow a (M 1)) zeroRow = 0 := by
      rw [← flip_self a, flip_dot]
      exact hM 1 0 (by decide)
    have hc : dot (flipRow a (M 2)) zeroRow = 0 := by
      rw [← flip_self a, flip_dot]
      exact hM 2 0 (by decide)
    have hbc : dot (flipRow a (M 1)) (flipRow a (M 2)) = 0 := by
      rw [flip_dot]
      exact hM 1 2 (by decide)
    obtain ⟨r, hr, hrb, hrc⟩ := extend_three _ _ hb hc hbc
    rw [← flip_self a] at hr
    refine ⟨flipRow a r, ?_⟩
    intro i
    fin_cases i
    · exact (flip_left a r (M 0)).trans hr
    · exact (flip_left a r (M 1)).trans hrb
    · exact (flip_left a r (M 2)).trans hrc
