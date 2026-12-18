import OMAStatements.S_mo_458806

open OMA.S_mo_458806

theorem OMA.solution : type_of% @OMA.S_mo_458806.main := by
  intro z
  rw [← Int.isUnit_iff, Int.isUnit_iff_natAbs_eq]
  constructor
  · intro h
    by_contra hz
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hz
    exact h p hp (Int.natCast_dvd.mpr hd)
  · intro hz p hp hd
    exact hp.ne_one (Nat.dvd_one.mp (hz ▸ Int.natCast_dvd.mp hd))
