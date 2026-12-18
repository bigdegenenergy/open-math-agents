import OMAStatements.S_mo_48669

open OMA.S_mo_48669

theorem OMA.solution : type_of% @OMA.S_mo_48669.main := by
  intro f he p q hp hq h
  rcases hp.eq_two_or_odd' with hp2 | ⟨k, hk⟩
  · exact Or.inl hp2
  right
  have hd : (2 : ℤ) ∣ (p : ℤ) - 1 := by
    refine ⟨(k : ℤ), ?_⟩
    rw [hk]
    push_cast
    ring
  have hf := hd.trans (Polynomial.sub_dvd_eval_sub (p : ℤ) 1 f)
  have hqInt : (2 : ℤ) ∣ (q : ℤ) := by
    rw [← h]
    simpa only [sub_add_cancel] using dvd_add hf he
  exact (hq.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp (Int.natCast_dvd_natCast.mp hqInt)
