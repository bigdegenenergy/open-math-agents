import OMAStatements.S_mo_167844

open OMA.S_mo_167844

namespace OMA.P_mo_167844

abbrev A := ℚ × ZMod 2

def e : A := (1, 0)
def d : A := (0, 1)

theorem cross {S : Type} [CommSemiring S] (f g : A →+* S) :
    f e * g d = 0 := by
  have he : (2 : A) * ((1 / 2 : ℚ), (0 : ZMod 2)) = e := by
    ext <;> norm_num [e]
  have hd : (2 : A) * d = 0 := by
    ext <;> norm_num [d]
    decide
  have hz := congrArg g hd
  rw [map_mul, map_ofNat, map_zero] at hz
  rw [← he, map_mul, map_ofNat, mul_comm (2 : S), mul_assoc, hz, mul_zero]

theorem agree {S : Type} [CommSemiring S] (f g : A →+* S) : f = g := by
  have hsum : e + d = 1 := by ext <;> simp [e, d]
  have hf : f e + f d = 1 := by rw [← map_add, hsum, map_one]
  have hg : g e + g d = 1 := by rw [← map_add, hsum, map_one]
  have hfd : f d * g e = 0 := by rw [mul_comm, cross]
  have heq : f e = g e := by
    calc
      f e = f e * (g e + g d) := by rw [hg, mul_one]
      _ = f e * g e := by rw [mul_add, cross, add_zero]
      _ = (f e + f d) * g e := by rw [add_mul, hfd, add_zero]
      _ = g e := by rw [hf, one_mul]
  have hdq : f d = g d := by
    calc
      f d = f d * (g e + g d) := by rw [hg, mul_one]
      _ = f d * g d := by rw [mul_add, hfd, zero_add]
      _ = (f e + f d) * g d := by rw [add_mul, cross, zero_add]
      _ = g d := by rw [hf, one_mul]
  have hn (n : ℕ) : f (n : A) = g (n : A) := by simp
  have hi (n : ℤ) : f (n : A) = g (n : A) := by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · simpa using hn k
    · push_cast
      have h1 : f (-(k : A)) + f (k : A) = 0 := by rw [← map_add, neg_add_cancel, map_zero]
      have h2 : g (k : A) + g (-(k : A)) = 0 := by rw [← map_add, add_neg_cancel, map_zero]
      calc
        f (-(k : A)) = f (-(k : A)) + (g (k : A) + g (-(k : A))) := by rw [h2, add_zero]
        _ = g (-(k : A)) := by rw [← add_assoc, ← hn k, h1, zero_add]
  have hq (q : ℚ) : f (q, 0) = g (q, 0) := by
    let b : A := ((q.den : ℚ), 1)
    have hb : b = (q.den : A) * e + d := by ext <;> simp [b, e, d]
    have hbe : f b = g b := by rw [hb, map_add, map_add, map_mul, map_mul, hn, heq, hdq]
    have hbunit : IsUnit b := by
      apply Prod.isUnit_iff.mpr
      change IsUnit (q.den : ℚ) ∧ IsUnit (1 : ZMod 2)
      exact ⟨isUnit_iff_ne_zero.mpr (by exact_mod_cast q.den_ne_zero), isUnit_one⟩
    have hp : (q, (0 : ZMod 2)) * b = (q.num : A) * e := by
      ext
      · change q * (q.den : ℚ) = (q.num : ℚ) * 1
        rw [mul_one]
        exact (eq_div_iff (by exact_mod_cast q.den_ne_zero)).mp q.num_div_den.symm
      · simp [b, e]
    apply ((hbunit.map f).mul_left_inj).mp
    calc
      f (q, 0) * f b = f ((q.num : A) * e) := by rw [← map_mul, hp]
      _ = g ((q.num : A) * e) := by rw [map_mul, map_mul, hi, heq]
      _ = g (q, 0) * f b := by rw [hbe, ← map_mul, hp]
  have hz (z : ZMod 2) : f (0, z) = g (0, z) := by
    have h : (0, z) = (z.val : A) * d := by ext <;> simp [d, ZMod.natCast_zmod_val]
    rw [h, map_mul, map_mul, hn, hdq]
  ext ⟨q, z⟩
  have h : (q, z) = ((q, 0) : A) + (0, z) := by ext <;> simp
  rw [h, map_add, map_add, hq, hz]

end OMA.P_mo_167844

open OMA.P_mo_167844

theorem OMA.solution : type_of% @OMA.S_mo_167844.main := by
  refine ⟨fun S _ f g => agree f g, ?_, ?_⟩
  · intro M f hs
    obtain ⟨x, hx⟩ := hs d
    obtain ⟨⟨n, m⟩, hm⟩ := IsLocalization.surj M x
    have h := congrArg f hm
    rw [map_mul, hx] at h
    have hn : f (algebraMap ℕ (Localization M) n) = (n : A) := by simp
    rw [hn] at h
    have h0 : n = 0 := by
      have hh := congrArg Prod.fst h
      simp [d] at hh
      exact_mod_cast hh.symm
    have hu := (IsLocalization.map_units (Localization M) m).map f
    have hz : d = 0 := hu.mul_left_eq_zero.mp (by simpa [h0] using h)
    exact one_ne_zero (congrArg Prod.snd hz)
  · intro M f hs
    obtain ⟨x, hx⟩ := hs d
    obtain ⟨⟨n, m⟩, hm⟩ := IsLocalization.surj M x
    have h := congrArg f hm
    rw [map_mul, hx] at h
    have hn : f (algebraMap ℤ (Localization M) n) = (n : A) := by simp
    rw [hn] at h
    have h0 : n = 0 := by
      have hh := congrArg Prod.fst h
      simp [d] at hh
      exact_mod_cast hh.symm
    have hu := (IsLocalization.map_units (Localization M) m).map f
    have hz : d = 0 := hu.mul_left_eq_zero.mp (by simpa [h0] using h)
    exact one_ne_zero (congrArg Prod.snd hz)
