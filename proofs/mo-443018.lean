import OMAStatements.S_mo_443018
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Int.Cast.Lemmas

open OMA.S_mo_443018

theorem OMA.solution : type_of% @OMA.S_mo_443018.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M _
    exact (multiplesHom M).symm.bijective
  · intro G _
    refine ⟨?_, ?_⟩
    · intro f g h
      apply AddMonoidHom.ext_int
      have h₁ := DFunLike.congr_fun h (1 : ℕ)
      change f ((1 : ℕ) : ℤ) = g ((1 : ℕ) : ℤ) at h₁
      simpa only [Nat.cast_one] using h₁
    · intro f
      refine ⟨zmultiplesHom G (f 1), AddMonoidHom.ext_nat ?_⟩
      change zmultiplesHom G (f 1) ((1 : ℕ) : ℤ) = f 1
      rw [Nat.cast_one, zmultiplesHom_apply, one_zsmul]
  · intro K _ f hf
    letI : CharZero K := ⟨by
      intro a b hab
      have h : f (a : ℤ) = f (b : ℤ) := by
        rw [map_natCast, map_natCast]
        exact hab
      exact Int.ofNat.inj (hf h)⟩
    refine ⟨Rat.castHom K, ?_, ?_⟩
    · exact Subsingleton.elim _ _
    · intro g _
      exact RingHom.ext fun q => eq_ratCast g q
  · intro n hn q
    refine ⟨q / (n : ℚ), ?_⟩
    rw [zsmul_eq_mul, mul_div_cancel₀ q (Int.cast_ne_zero.mpr hn)]
  · intro H h
    obtain ⟨q, hq, hnq⟩ := h
    exact ⟨q.num, Rat.num_ne_zero.mpr hnq,
      by simpa only [nsmul_eq_mul, Rat.den_mul_eq_num] using nsmul_mem hq q.den⟩
