import OMAStatements.S_mo_408626
import Mathlib.Data.Fintype.Prod

open OMA.S_mo_408626

namespace OMA.P_mo_408626

theorem shell_sum {ball shell : ℕ → ℝ} {r a : ℝ}
    (hb : ball 0 = 1) (h₀ : shell 0 = 1)
    (hs : ∀ n, shell (n + 1) = ball (n + 1) - ball n * r)
    (h : HasSum ball a) : HasSum shell ((1 - r) * a) := by
  let prev : ℕ → ℝ
    | 0 => 0
    | n + 1 => ball n
  have hp : HasSum prev a := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa [prev] using h
  have he : (fun n => ball n - prev n * r) = shell := by
    funext n
    cases n with
    | zero => simp [prev, hb, h₀]
    | succ n => exact (hs n).symm
  have hh := h.sub (hp.mul_right r)
  rw [he] at hh
  rw [show (1 - r) * a = a - a * r by ring]
  exact hh

theorem weighted_pow {q x : ℝ} (hq : q ≠ 0) {a b d n : ℕ}
    (hab : a + b = d * n) :
    q ^ a * (x / q ^ d) ^ n = x ^ n / q ^ b := by
  calc
    _ = (q ^ a * x ^ n) / (q ^ a * q ^ b) := by
      rw [div_pow, ← pow_mul, ← pow_add, hab, mul_div_assoc]
    _ = _ := by field_simp [hq]

theorem split_sum (q x : ℝ) (hq : 0 < q) (hx : |x| < 1) :
    HasSum (fun n => splitShellVol q n * (x / q) ^ n) ((1 - x / q) / (1 - x)) := by
  let ball (n : ℕ) := q ^ n * (x / q) ^ n
  have he (n : ℕ) : ball n = x ^ n := by
    dsimp [ball]
    rw [← mul_pow, mul_div_cancel₀ _ hq.ne']
  have hg : HasSum ball (1 - x)⁻¹ := by
    rw [funext he]
    exact hasSum_geometric_of_norm_lt_one (by simpa using hx)
  rw [div_eq_mul_inv]
  refine shell_sum (by simp [ball]) (by simp [splitShellVol]) ?_ hg
  intro n
  simp only [splitShellVol, ball, pow_succ]
  ring

theorem su3_sum (q x : ℝ) (hq : 0 < q) (hx : |x| < 1) :
    HasSum (fun n => su3ShellVol q n * (x / q ^ 2) ^ n)
      (((1 - x / q ^ 2) / (1 - x)) * ((1 + x / q) / (1 + x))) := by
  let ball (n : ℕ) := su3BallVol q n * (x / q ^ 2) ^ n
  let a : ℝ := (1 + q⁻¹) / 2
  let b : ℝ := (1 - q⁻¹) / 2
  have he (n : ℕ) : ball n = a * x ^ n + b * (-x) ^ n := by
    change q ^ (2 * n - n % 2) * (x / q ^ 2) ^ n = _
    have hp : 2 * n - n % 2 + n % 2 = 2 * n := by omega
    rw [weighted_pow hq.ne' hp, neg_pow, neg_one_pow_eq_pow_mod_two]
    have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hm with hm | hm <;> simp only [hm, pow_zero, pow_one, div_one, a, b, div_eq_mul_inv] <;> ring
  have hg : HasSum ball (a * (1 - x)⁻¹ + b * (1 - (-x))⁻¹) := by
    have hx₁ : ‖x‖ < 1 := by simpa using hx
    have hx₂ : ‖-x‖ < 1 := by simpa using hx₁
    rw [funext he]
    exact ((hasSum_geometric_of_norm_lt_one hx₁).mul_left a).add
      ((hasSum_geometric_of_norm_lt_one hx₂).mul_left b)
  have hs : HasSum (fun n => su3ShellVol q n * (x / q ^ 2) ^ n)
      ((1 - x / q ^ 2) * (a * (1 - x)⁻¹ + b * (1 - (-x))⁻¹)) := by
    refine shell_sum (by simp [ball, su3BallVol]) (by simp [su3ShellVol]) ?_ hg
    intro n
    simp only [su3ShellVol, ball, pow_succ (x / q ^ 2) n]
    ring
  have hm : 1 - x ≠ 0 := by have := (abs_lt.mp hx).2; linarith
  have hp : 1 + x ≠ 0 := by have := (abs_lt.mp hx).1; linarith
  convert hs using 1
  simp only [sub_neg_eq_add, a, b]
  field_simp [hm, hp, hq.ne']
  <;> ring

theorem count (K k : Type) [AddCommGroup K] [AddCommGroup k] [Fintype K] [Fintype k]
    [DecidableEq k] (Tr : K →+ k) (Nm : K → k) (h : Function.Surjective Tr) :
    Fintype.card {p : K × K // Nm p.1 + Tr p.2 = 0} * Fintype.card k =
      Fintype.card K * Fintype.card K := by
  classical
  choose s hs using h
  let e : ({p : K × K // Nm p.1 + Tr p.2 = 0} × k) ≃ K × K :=
    { toFun := fun p => (p.1.val.1, p.1.val.2 + s p.2)
      invFun := fun p =>
        (⟨(p.1, p.2 - s (Nm p.1 + Tr p.2)), by simp [map_sub, hs, add_sub_assoc]⟩,
          Nm p.1 + Tr p.2)
      left_inv := by
        rintro ⟨⟨⟨u, v⟩, hv⟩, t⟩
        have ht : Nm u + Tr (v + s t) = t := by
          rw [map_add, ← add_assoc, show Nm u + Tr v = 0 from hv, zero_add, hs]
        apply Prod.ext
        · apply Subtype.ext
          change (u, v + s t - s (Nm u + Tr (v + s t))) = (u, v)
          rw [ht, add_sub_cancel_right]
        · exact ht
      right_inv := by
        rintro ⟨u, v⟩
        change (u, v - s (Nm u + Tr v) + s (Nm u + Tr v)) = (u, v)
        rw [sub_add_cancel] }
  simpa only [Fintype.card_prod] using Fintype.card_congr e

end OMA.P_mo_408626

open OMA.P_mo_408626

theorem OMA.solution : type_of% @OMA.S_mo_408626.main := by
  refine ⟨split_sum, su3_sum, count, ?_⟩
  intro ι _ spec h
  apply Finset.prod_congr rfl
  intro i _
  have hi := h i
  rcases e : spec i with ⟨kind, q, x⟩
  rw [e] at hi
  cases kind
  · exact (split_sum q x hi.1 hi.2).tsum_eq
  · exact (su3_sum q x hi.1 hi.2).tsum_eq
