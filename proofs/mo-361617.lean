import OMAStatements.S_mo_361617
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_361617

namespace OMA.P_mo_361617

theorem prodFin_mul {F : Type} [Field F] (n : Nat) (f g : Nat → F) :
    prodFin n (fun i => f i * g i) = prodFin n f * prodFin n g := by
  induction n with
  | zero => simp [prodFin]
  | succ n ih => simp only [prodFin, ih]; ring

theorem prodFin_one {F : Type} [Field F] (n : Nat) :
    prodFin n (fun _ => (1 : F)) = 1 := by
  induction n with
  | zero => simp [prodFin]
  | succ n ih => simp only [prodFin, ih]; ring

theorem sumFin_congr {F : Type} [Field F] (n : Nat) (f g : Nat → F)
    (h : ∀ i, f i = g i) : sumFin n f = sumFin n g := by
  have : f = g := funext h
  rw [this]

end OMA.P_mo_361617

open OMA.P_mo_361617

theorem OMA.solution : type_of% @OMA.S_mo_361617.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F _ st d α T
    cases st with
    | split =>
      simp only [baseChangeEulerInv, twistedEulerInv, twistChar, one_mul]
    | inert =>
      simp only [baseChangeEulerInv, twistedEulerInv, twistChar, eulerInv]
      rw [← prodFin_mul]
      have : (fun i => 1 - α i ^ 2 * T ^ 2) =
          (fun i => (1 - α i * T) * (1 - α i * (-1 * T))) := by
        funext i; ring
      rw [this]
    | ramified =>
      simp only [baseChangeEulerInv, twistedEulerInv, twistChar, eulerInv, zero_mul,
        mul_zero, sub_zero]
      rw [prodFin_one, mul_one]
  · intro F _ st d k α hk
    cases st with
    | split =>
      simp only [baseChangeTrace, twistChar, one_pow, one_mul]; ring
    | inert =>
      simp only [baseChangeTrace, twistChar]
      rcases Nat.even_or_odd k with he | ho
      · have h0 : k % 2 = 0 := Nat.even_iff.mp he
        rw [if_pos h0, he.neg_one_pow]; ring
      · have h1 : ¬ k % 2 = 0 := by
          have := Nat.odd_iff.mp ho; omega
        rw [if_neg h1, ho.neg_one_pow]; ring
    | ramified =>
      simp only [baseChangeTrace, twistChar]
      rw [zero_pow (by omega : k ≠ 0)]; ring
  · intro F _ ΛM ΛMdual ΛMK ΛMKdual ΛMχ ΛMχdual εM εMK s h1 h2 h3 h4 h5
    rw [h1, h2, h3]
    constructor
    · intro h
      rw [h]; field_simp
    · intro h
      have h' : ΛMχ s * εM s = εMK s * ΛMχdual (1 - s) := by
        have := mul_right_cancel₀ h5 (show (ΛMχ s * εM s) * ΛMdual (1 - s) =
          (εMK s * ΛMχdual (1 - s)) * ΛMdual (1 - s) by
            calc (ΛMχ s * εM s) * ΛMdual (1 - s) = εM s * ΛMdual (1 - s) * ΛMχ s := by ring
              _ = εMK s * (ΛMdual (1 - s) * ΛMχdual (1 - s)) := h
              _ = _ := by ring)
        exact this
      rw [div_mul_eq_mul_div, eq_div_iff h4]
      exact h'
  · intro F _ εM εMdual εMK εMKdual s h1 h2
    rw [div_mul_div_comm, h2, h1, div_one]
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0,
      fun _ => 1, fun _ => 1, ?_, ?_, ?_, ?_, ?_⟩
    · intro s; simp
    · intro s; simp
    · intro s; simp
    · intro s; simp
    · intro c; exact ⟨0, by simp⟩
