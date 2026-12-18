import OMAStatements.S_mo_237703
import Mathlib.Tactic.Ring

open OMA.S_mo_237703

namespace OMA.P_mo_237703

theorem sum_head (f : Nat → Int) (n : Nat) :
    natSumInt (n + 1) f = f 0 + natSumInt n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp [natSumInt]
  | succ n ih => simp only [natSumInt] at ih ⊢; rw [ih, add_assoc]

theorem sum_congr (f g : Nat → Int) (n : Nat) (h : ∀ k < n, f k = g k) :
    natSumInt n f = natSumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [natSumInt] using congrArg₂ (· + ·)
      (ih fun k hk => h k (by omega)) (h n (by omega))

theorem sum_zero (n : Nat) : natSumInt n (fun _ => 0) = 0 := by
  induction n <;> simp_all [natSumInt]

theorem unique_inverse (p f g : Nat → Int) (hp : p 0 = 1)
    (hf : IsFpsInverse p f) (hg : IsFpsInverse p g) (n : Nat) : f n = g n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have h := (hf n).trans (hg n).symm
    unfold fpsMul at h
    rw [sum_head, sum_head, hp] at h
    rw [sum_congr _ (fun k => p (k + 1) * g (n - (k + 1))) n] at h
    · simpa using h
    · intro k hk
      rw [ih _ (by omega)]

theorem conv (p g : Nat → Int) (hp : p 0 = 1) (hz : ∀ j, p (j + 3) = 0)
    (n : Nat) : fpsMul p g (n + 2) = g (n + 2) + p 1 * g (n + 1) + p 2 * g n := by
  unfold fpsMul
  rw [sum_head, sum_head, sum_head, hp]
  rw [sum_congr _ (fun _ => 0) n (fun k _ => by simpa [hz k])]
  simp [sum_zero] <;> ring

theorem inverse_sparse (p g : Nat → Int) (hp : p 0 = 1)
    (hz : ∀ j, p (j + 3) = 0) (h0 : g 0 = 1)
    (h1 : g 1 + p 1 * g 0 = 0)
    (hs : ∀ n, g (n + 2) + p 1 * g (n + 1) + p 2 * g n = 0) :
    IsFpsInverse p g := by
  intro n
  rcases n with _ | _ | n
  · simp [fpsMul, natSumInt, hp, h0, fpsOne]
  · simpa [fpsMul, natSumInt, hp, fpsOne, add_comm] using h1
  · simpa [fpsOne, conv p g hp hz n] using hs n

theorem chi_rec (y : Int) (n : Nat) : chiYProj y (n + 1) = 1 + -y * chiYProj y n := by
  induction n with
  | zero => simp [chiYProj, natSumInt, intPow]
  | succ n ih =>
    change chiYProj y (n + 1) + intPow (-y) (n + 2) = _
    nth_rw 1 [ih]
    change 1 + -y * chiYProj y n + -y * intPow (-y) (n + 1) =
      1 + -y * (chiYProj y n + intPow (-y) (n + 1))
    ring

theorem symm_chi (y : Int) (i j : Nat) : fglChiY y i j = fglChiY y j i := by
  by_cases h : i = j + 1
  · have h' : j ≠ i + 1 := by omega
    simp only [fglChiY, if_pos h, if_neg h']
  · by_cases h' : j = i + 1
    · simp only [fglChiY, if_neg h, if_pos h']
    · simp only [fglChiY, h, h', if_false]
      by_cases e : i = j
      · subst j; rfl
      · simp [e, Ne.symm e]

theorem chi_zero (i j : Nat) : fglChiY 0 i j = fglMul 1 i j := by
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
    simp [fglChiY, fglMul, intPow] <;>
    split_ifs <;> simp_all [intPow] <;> omega

end OMA.P_mo_237703

open OMA.P_mo_237703

theorem OMA.solution : type_of% @OMA.S_mo_237703.main := by
  refine ⟨unique_inverse, ?_, ?_, ?_, ?_, ⟨chi_zero, ?_⟩, ?_, ?_⟩
  · intro y
    refine ⟨symm_chi y, ?_, ?_⟩
    · intro i
      rcases i with _ | _ | i <;> simp [fglChiY, intPow]
    · intro x z w
      constructor <;>
        simp only [chiYAssocNumL, chiYAssocNumR, chiYAssocDenL, chiYAssocDenR, chiYNum, chiYDen] <;> ring
  · apply inverse_sparse <;> intros <;> simp [fglPartial2, fglAdd, fpsOne]
  · intro β
    apply inverse_sparse <;> intros <;> simp [fglPartial2, fglMul, intPow] <;> ring
  · intro y
    apply inverse_sparse
    · simp [fglPartial2, fglChiY, intPow]
    · intro j
      simp [fglPartial2, fglChiY]
    · simp [chiYProj, natSumInt, intPow]
    · rw [chi_rec]
      simp [fglPartial2, fglChiY, chiYProj, natSumInt, intPow]
      ring
    · intro n
      have h := chi_rec y n
      rw [chi_rec y (n + 1)]
      simp [fglPartial2, fglChiY, intPow]
      rw [h]
      ring
  · intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [chi_rec, ih]
  · intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [chi_rec, ih]
      split_ifs <;> omega
  · intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [chi_rec, ih, Nat.cast_succ] <;> ring
