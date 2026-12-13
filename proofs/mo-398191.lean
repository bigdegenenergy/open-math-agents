import OMAStatements.S_mo_398191
import Mathlib

open OMA.S_mo_398191

theorem OMA.solution : type_of% @OMA.S_mo_398191.main := by
  refine ⟨⟨by decide, fun k => ⟨by omega, by omega⟩⟩,
    ⟨by decide, fun k => ⟨by omega, by omega⟩⟩, ?_, ?_⟩
  · intro n a b _ _ _
    constructor
    · rintro ⟨k, hk | hk⟩
      · exact ⟨k, by simpa [Nat.mul_comm] using hk.symm⟩
      · exact ⟨2 * k, by calc
          2 * b = 2 * (k * a) := by rw [hk]
          _ = a * (2 * k) := by ring⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, Or.inl (by simpa [Nat.mul_comm] using hk.symm)⟩
  · intro n m hn hm a b
    let t : ℕ := 2 ^ m
    have ht : 8 ≤ t := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hm
    have hx : 0 < n - 2 := by omega
    have hmul := Nat.mul_le_mul_right (n - 2) ht
    have ha : 2 * n < a := by
      change 2 * n < t * (n - 2) - 1
      omega
    have ha' : a + 1 = t * (n - 2) := by
      change t * (n - 2) - 1 + 1 = t * (n - 2)
      exact Nat.sub_add_cancel (Nat.mul_pos (by omega) hx)
    have hb : b = t * n := rfl
    refine ⟨by omega, ?_, ?_⟩
    · calc
        n * a < n * (a + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ = (n - 2) * b := by rw [ha', hb]; ring
    · have hnot (k : ℕ) (hk : 0 < k) (hle : k * a ≤ 2 * b)
          (hd : t ∣ k * a) : False := by
        have hadd : t ∣ k * a + k := ⟨k * (n - 2), by
          calc
            k * a + k = k * (a + 1) := by ring
            _ = t * (k * (n - 2)) := by rw [ha']; ring⟩
        have hdk : t ∣ k := by
          simpa [Nat.add_sub_cancel_left] using Nat.dvd_sub hadd hd
        have htk := Nat.le_of_dvd hk hdk
        have hlt : 2 * b < t * a := by
          calc
            2 * b = t * (2 * n) := by rw [hb]; ring
            _ < t * a := Nat.mul_lt_mul_of_pos_left ha (by omega)
        exact (not_lt_of_ge (le_trans (Nat.mul_le_mul_right a htk) hle)) hlt
      have hbpos : 0 < b := hb ▸ Nat.mul_pos (by omega) (by omega)
      intro k
      constructor
      · intro he
        have hk : 0 < k := by
          by_contra h
          have : k = 0 := by omega
          simp [this] at he
          omega
        exact hnot k hk he.le ⟨2 * n, by rw [he, hb]; ring⟩
      · intro he
        have hk : 0 < k := by
          by_contra h
          have : k = 0 := by omega
          simp [this] at he
          omega
        exact hnot k hk (by omega) ⟨n, he.trans hb⟩
