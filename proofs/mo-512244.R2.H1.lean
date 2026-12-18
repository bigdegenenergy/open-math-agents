import OMAReductions.R_mo_512244_R2

/- Credit: @bigdegenenergy. -/

open Function
open OMA.S_mo_512244 (quadraticMap hasCycleType)

theorem OMA.solution : OMA.R_mo_512244_R2.H1 := by
  classical
  intro p hp hp2 a b ha hb hab
  haveI : Fact p.Prime := ⟨hp⟩
  let f := quadraticMap a b
  let m := (p - 1) / 2
  change hasCycleType f
  have hm : 2 * m = p - 1 := by
    obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
    dsimp [m]
    omega
  have hmpos : 0 < m := by omega
  have horder : orderOf (a * b) = m := hab
  have ha0 : a ≠ 0 := fun h => ha (h ▸ IsSquare.zero)
  have hb0 : b ≠ 0 := fun h => hb (h ▸ IsSquare.zero)
  let χ := quadraticChar (ZMod p)
  have hχa : χ a = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr ha
  have hχb : χ b = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hb
  have hzero : f 0 = 0 := by simp [f, quadraticMap]
  have hfs (x : ZMod p) (hx : IsSquare x) : f x = a * x := by
    simp [f, quadraticMap, hx]
  have hfn (x : ZMod p) (hx : ¬ IsSquare x) : f x = b * x := by
    simp [f, quadraticMap, hx]
  have hfne (x : ZMod p) (hx : x ≠ 0) : f x ≠ 0 := by
    by_cases hs : IsSquare x
    · rw [hfs x hs]
      exact mul_ne_zero ha0 hx
    · rw [hfn x hs]
      exact mul_ne_zero hb0 hx
  have hχf (x : ZMod p) : χ (f x) = -χ x := by
    by_cases hs : IsSquare x
    · rw [hfs x hs, map_mul, hχa, neg_one_mul]
    · rw [hfn x hs, map_mul, hχb, neg_one_mul]
  have htwo (x : ZMod p) : f (f x) = (a * b) * x := by
    by_cases hx : x = 0
    · simp [hx, hzero]
    have hs' : IsSquare (f x) ↔ ¬ IsSquare x := by
      rw [← quadraticChar_one_iff_isSquare (hfne x hx),
        ← quadraticChar_neg_one_iff_not_isSquare]
      change χ (f x) = 1 ↔ χ x = -1
      rw [hχf]
      omega
    by_cases hs : IsSquare x
    · have ht : ¬ IsSquare (f x) := fun h => hs'.mp h hs
      rw [hfn (f x) ht, hfs x hs]
      ac_rfl
    · rw [hfs (f x) (hs'.mpr hs), hfn x hs, mul_assoc]
  have heven (n : ℕ) (x : ZMod p) : f^[2 * n] x = (a * b)^n * x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 + 2 * n by omega, iterate_add_apply]
      change f (f (f^[2 * n] x)) = _
      rw [htwo, ih, pow_succ']
      ac_rfl
  have hevenχ (n : ℕ) (x : ZMod p) : χ (f^[2 * n] x) = χ x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 + 2 * n by omega, iterate_add_apply]
      change χ (f (f (f^[2 * n] x))) = _
      rw [hχf, hχf, neg_neg, ih]
  have hreturn (x : ZMod p) : f^[2 * m] x = x := by
    rw [heven, ← horder, pow_orderOf_eq_one, one_mul]
  have hleft : LeftInverse (f^[2 * m - 1]) f := by
    intro x
    rw [← iterate_succ_apply, show (2 * m - 1).succ = 2 * m by omega, hreturn]
  refine ⟨hleft.injective.bijective_of_finite, 0, hzero, ?_⟩
  intro x hx y hy
  have hminpos : 0 < minimalPeriod f x :=
    IsPeriodicPt.minimalPeriod_pos (n := 2 * m) (by omega) (hreturn x)
  have hmin : 2 * m ≤ minimalPeriod f x := by
    let k := minimalPeriod f x
    have hk : f^[k] x = x := iterate_minimalPeriod
    change 2 * m ≤ k
    have hkpos : 0 < k := hminpos
    by_cases hpar : k % 2 = 0
    · have hke : k = 2 * (k / 2) := by omega
      have hpow : (a * b)^(k / 2) = 1 := by
        apply mul_right_cancel₀ hx
        conv_rhs => rw [one_mul]
        conv_lhs => rw [← heven, ← hke, hk]
      have hd : m ∣ k / 2 := horder ▸ orderOf_dvd_of_pow_eq_one hpow
      have := Nat.le_of_dvd (show 0 < k / 2 by omega) hd
      omega
    · have hko : k = (2 * (k / 2)).succ := by omega
      have h := congrArg χ hk
      conv_lhs at h => rw [hko, iterate_succ_apply', hχf, hevenχ]
      have hz : χ x ≠ 0 := fun hz => hx (quadraticChar_eq_zero_iff.mp hz)
      omega
  have hne (k : ℕ) : f^[k] x ≠ 0 := by
    induction k with
    | zero => exact hx
    | succ k ih => rw [iterate_succ_apply']; exact hfne _ ih
  let g (i : Fin (2 * m)) : (ZMod p)ˣ := Units.mk0 (f^[i.val] x) (hne i.val)
  have hg : Injective g := by
    intro i j hij
    apply Fin.ext
    apply iterate_injOn_Iio_minimalPeriod (f := f) (x := x)
    · exact lt_of_lt_of_le i.isLt hmin
    · exact lt_of_lt_of_le j.isLt hmin
    · exact congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hij
  have hcard : Fintype.card (Fin (2 * m)) = Fintype.card (ZMod p)ˣ := by
    rw [Fintype.card_fin, ZMod.card_units, hm]
  have hsurj := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, hcard⟩).2
  obtain ⟨i, hi⟩ := hsurj (Units.mk0 y hy)
  exact ⟨i.val, congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hi⟩
