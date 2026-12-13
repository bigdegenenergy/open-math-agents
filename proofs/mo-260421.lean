import OMAStatements.S_mo_260421
import Mathlib.Tactic.Linarith

open OMA.S_mo_260421

theorem OMA.solution : type_of% @OMA.S_mo_260421.main := by
  intro V _ _ H hsmul hadd hstar
  dsimp only
  have hswap (u v : V) : (H v u).im = -(H u v).im := by
    rw [hstar u v]
    exact Complex.conj_im (H u v)
  have hreal (r : ℝ) (u v : V) : (H ((r : ℂ) • u) v).im = r * (H u v).im := by
    rw [hsmul, Complex.mul_im]
    simp
  have hsum (u₁ u₂ v : V) :
      (H (u₁ + u₂) v).im = (H u₁ v).im + (H u₂ v).im := by
    rw [hadd, Complex.add_im]
  refine ⟨?_, hswap, hreal, hsum, ?_, ?_, ?_⟩
  · intro u
    linarith [hswap u u]
  · intro r u v
    rw [hswap ((r : ℂ) • v) u, hreal, hswap u v]
    simp
  · intro u v₁ v₂
    rw [hswap (v₁ + v₂) u, hsum, hswap u v₁, hswap u v₂]
    simp [add_comm]
  · intro u v
    have hre : (H (Complex.I • u) v).im = (H u v).re := by
      rw [hsmul, Complex.mul_im]
      simp
    apply Complex.ext
    · simp [hre, Complex.add_re, Complex.mul_re]
    · simp [Complex.add_im, Complex.mul_im]
