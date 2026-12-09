import OMAStatements.S_mo_395775

open OMA.S_mo_395775

theorem OMA.solution : type_of% @OMA.S_mo_395775.main := by
  intro p hp A _ _ G _ d hd hdd hleib hcomm hacyc σ w hw f hf hz n hn a ha
  let x := a * a
  have hx : x ∈ G (n + n) := SetLike.mul_mem_graded ha ha
  have he : Even (n + n) := ⟨n, rfl⟩
  have hs : (-1 : A) ^ (n + n) = 1 := he.neg_one_pow
  have hc : Commute x (d x) := by
    have h := hcomm (n + n) (n + n + 1) x hx (d x) (hd _ _ hx)
    rw [(he.mul_right (n + n + 1)).neg_one_pow, one_mul] at h
    exact h
  have hpow : ∀ k : ℕ, d (x ^ (k + 1)) = (k + 1) • (x ^ k * d x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' x (k + 1), hleib _ x hx, hs, one_mul, ih,
        (hc.symm.pow_right (k + 1)).eq, mul_smul_comm,
        ← mul_assoc, ← pow_succ']
      exact (succ_nsmul' (x ^ (k + 1) * d x) (k + 1)).symm
  have hp' : p.Prime := hp.out
  have hcycle : d (x ^ p) = 0 := by
    have h := hpow (p - 1)
    rw [Nat.sub_add_cancel hp'.one_le, ← Nat.cast_smul_eq_nsmul (ZMod p),
      ZMod.natCast_self, zero_smul] at h
    exact h
  have hxp : x ^ p ∈ G (p * (n + n)) := SetLike.pow_mem_graded p hx
  obtain ⟨b, hb, hdb⟩ := hacyc _ (Nat.mul_pos hp'.pos (by omega)) _ hxp hcycle
  have hfx : f (x ^ p) = 0 := hdb ▸ hz b
  have hfx' : f x = 0 := eq_zero_of_pow_eq_zero (by simpa only [map_pow] using hfx)
  have hfa : f a * f a = 0 := by simpa only [x, map_mul] using hfx'
  exact (mul_eq_zero.mp hfa).elim id id
