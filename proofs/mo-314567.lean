import OMAStatements.S_mo_314567
import Mathlib

open OMA.S_mo_314567

namespace OMA.P_mo_314567

theorem intSum_eq (f : Nat → Int) (n : Nat) : intSum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem count (L H : Int) (f : Nat → Int) (M : Nat)
    (hf : ∀ i, i < M → f i = if L ≤ (i:Int) ∧ (i:Int) ≤ H then 1 else 0) :
    intSum f M = max 0 (min ((M:Int) - 1) H - max 0 L + 1) := by
  induction M with
  | zero => simp only [intSum]; omega
  | succ M ih =>
    show intSum f M + f M = _
    rw [ih (fun i hi => hf i (by omega)), hf M (by omega)]
    split_ifs <;> omega

def rr (c : Nat) (x y : Int) (k : Nat) : Int :=
  if (k:Int) ≤ x ∧ (k:Int) ≤ y ∧ 2 * (k:Int) ≤ x + y - c ∧ (x + y + c) % 2 = 0 then 1 else 0

def Fz (q : Int) (c N : Nat) (x y : Int) : Int := ∑ k ∈ Finset.range N, q ^ k * rr c x y k

def Gf (q : Int) (c N a b i j : Nat) : Int :=
  Fz q c N ((a:Int) - 2 * (i:Int)) ((b:Int) - 2 * (j:Int))

theorem one_term (q u : Int) (N t : Nat) (ht : t < N) {f : Nat → Int} {V : Int}
    (hf : ∀ k, f k = u * (if k = t then 1 else 0)) (hv : V = u * q ^ t) :
    V = ∑ k ∈ Finset.range N, q ^ k * f k := by
  rw [hv]
  simp only [hf, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range, ht, if_true]
  ring

theorem two_term (q u v : Int) (N t : Nat) (ht : t + 1 < N) {f : Nat → Int} {V : Int}
    (hf : ∀ k, f k = u * (if k = t + 1 then 1 else 0) + v * (if k = t then 1 else 0))
    (hv : V = u * q ^ (t + 1) + v * q ^ t) :
    V = ∑ k ∈ Finset.range N, q ^ k * f k := by
  have ht' : t < N := by omega
  rw [hv]
  simp only [hf, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_range, ht, ht', if_true]
  ring

set_option maxHeartbeats 8000000 in
theorem core (q : Int) (a b c N : Nat) (hN : min a b < N) :
    heckeStratumMul q a b c =
      (Fz q c N a b - Fz q c N ((a:Int) - 2) b) -
        (Fz q c N a ((b:Int) - 2) - Fz q c N ((a:Int) - 2) ((b:Int) - 2)) := by
  unfold Fz
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  simp only [heckeStratumMul]
  split_ifs
  · apply one_term q 1 N 0 (by omega)
    · intro k; simp only [rr]; split_ifs <;> omega
    · ring
  · apply one_term q 0 N 0 (by omega)
    · intro k; simp only [rr]; split_ifs <;> omega
    · ring
  · apply one_term q 1 N 0 (by omega)
    · intro k; simp only [rr]; split_ifs <;> omega
    · ring
  · apply one_term q 0 N 0 (by omega)
    · intro k; simp only [rr]; split_ifs <;> omega
    · ring
  · apply one_term q 0 N 0 (by omega)
    · intro k; simp only [rr]; split_ifs <;> omega
    · ring
  · apply one_term q 1 N 0 (by omega)
    · intro k; simp only [rr]; split_ifs <;> omega
    · ring
  · apply two_term q 1 1 N ((a + b - c) / 2 - 1) (by omega)
    · intro k; simp only [rr]; split_ifs <;> omega
    · ring
  · apply one_term q 1 N ((a + b - c) / 2) (by omega)
    · intro k; simp only [rr]; split_ifs <;> omega
    · ring
  · apply two_term q 1 (-1) N ((a + b - c) / 2 - 1) (by omega)
    · intro k; simp only [rr]; split_ifs <;> omega
    · ring

theorem Fz_neg_x (q : Int) (c N : Nat) (x y : Int) (hx : x < 0) : Fz q c N x y = 0 := by
  unfold Fz
  apply Finset.sum_eq_zero
  intro k _
  simp only [rr]
  rw [if_neg (by omega), mul_zero]

theorem Fz_neg_y (q : Int) (c N : Nat) (x y : Int) (hy : y < 0) : Fz q c N x y = 0 := by
  unfold Fz
  apply Finset.sum_eq_zero
  intro k _
  simp only [rr]
  rw [if_neg (by omega), mul_zero]

theorem part1 (q : Int) (a b c : Nat) :
    icBallConv q a b c =
      intSum (fun k => q ^ k * icTraceCoeff (a + b - 2 * k) c) (min a b + 1) := by
  have hsd : ∀ i j, i < a / 2 + 1 → j < b / 2 + 1 →
      heckeStratumMul q (a - 2 * i) (b - 2 * j) c =
        (Gf q c (min a b + 1) a b i j - Gf q c (min a b + 1) a b (i + 1) j) -
          (Gf q c (min a b + 1) a b i (j + 1) - Gf q c (min a b + 1) a b (i + 1) (j + 1)) := by
    intro i j hi hj
    rw [core q (a - 2 * i) (b - 2 * j) c (min a b + 1) (by omega)]
    unfold Gf
    have e1 : (((a - 2 * i : Nat)) : Int) = (a:Int) - 2 * (i:Int) := by omega
    have e2 : (((b - 2 * j : Nat)) : Int) = (b:Int) - 2 * (j:Int) := by omega
    have e3 : (a:Int) - 2 * (i:Int) - 2 = (a:Int) - 2 * ((i + 1 : Nat) : Int) := by push_cast; ring
    have e4 : (b:Int) - 2 * (j:Int) - 2 = (b:Int) - 2 * ((j + 1 : Nat) : Int) := by push_cast; ring
    rw [e1, e2, e3, e4]
  unfold icBallConv
  simp only [intSum_eq]
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl
    (fun j hj => hsd i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)))]
  have hin : ∀ i, ∑ j ∈ Finset.range (b / 2 + 1),
      ((Gf q c (min a b + 1) a b i j - Gf q c (min a b + 1) a b (i + 1) j) -
        (Gf q c (min a b + 1) a b i (j + 1) - Gf q c (min a b + 1) a b (i + 1) (j + 1))) =
      Gf q c (min a b + 1) a b i 0 - Gf q c (min a b + 1) a b (i + 1) 0 := by
    intro i
    have := Finset.sum_range_sub'
      (fun j => Gf q c (min a b + 1) a b i j - Gf q c (min a b + 1) a b (i + 1) j) (b / 2 + 1)
    rw [this]
    have z1 : Gf q c (min a b + 1) a b i (b / 2 + 1) = 0 := by
      unfold Gf; apply Fz_neg_y; push_cast; omega
    have z2 : Gf q c (min a b + 1) a b (i + 1) (b / 2 + 1) = 0 := by
      unfold Gf; apply Fz_neg_y; push_cast; omega
    rw [z1, z2]; ring
  rw [Finset.sum_congr rfl (fun i _ => hin i)]
  have := Finset.sum_range_sub'
    (fun i => Gf q c (min a b + 1) a b i 0) (a / 2 + 1)
  rw [this]
  have z3 : Gf q c (min a b + 1) a b (a / 2 + 1) 0 = 0 := by
    unfold Gf; apply Fz_neg_x; push_cast; omega
  rw [z3, sub_zero]
  unfold Gf Fz
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  congr 1
  unfold icTraceCoeff rr
  push_cast
  split_ifs <;> omega

theorem part2 (a b : Nat) (n : Int) :
    satakeCharMul a b n = intSum (fun k => satakeChar (a + b - 2 * k) n) (min a b + 1) := by
  unfold satakeCharMul
  by_cases hP : (n + a + b) % 2 = 0
  · have e1 := count ((n + a - b + 1) / 2) ((n + a + b) / 2)
      (fun j => satakeChar b (n - (2 * (j : Int) - (a : Int)))) (a + 1)
      (fun j _ => by simp only [satakeChar]; split_ifs <;> omega)
    have e2 := count 0 (min ((a + b + n) / 2) ((a + b - n) / 2))
      (fun k => satakeChar (a + b - 2 * k) n) (min a b + 1)
      (fun k hk => by simp only [satakeChar]; split_ifs <;> omega)
    rw [e1, e2]
    push_cast
    omega
  · have e1 := count 1 0
      (fun j => satakeChar b (n - (2 * (j : Int) - (a : Int)))) (a + 1)
      (fun j _ => by simp only [satakeChar]; split_ifs <;> omega)
    have e2 := count 1 0
      (fun k => satakeChar (a + b - 2 * k) n) (min a b + 1)
      (fun k hk => by simp only [satakeChar]; split_ifs <;> omega)
    rw [e1, e2]
    push_cast
    omega

theorem part3 (N : Nat) (m₁ m₂ : Nat → Int)
    (H : ∀ n : Int, intSum (fun c => m₁ c * satakeChar c n) (N + 1) =
      intSum (fun c => m₂ c * satakeChar c n) (N + 1))
    (c : Nat) (hc : c ≤ N) : m₁ c = m₂ c := by
  have key : ∀ m : Nat → Int,
      intSum (fun d => m d * satakeChar d (c : Int)) (N + 1) -
        intSum (fun d => m d * satakeChar d ((c : Int) + 2)) (N + 1) = m c := by
    intro m
    rw [intSum_eq, intSum_eq, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (fun d _ =>
      show m d * satakeChar d (c : Int) - m d * satakeChar d ((c : Int) + 2) =
        if c = d then m d else 0 by
      unfold satakeChar; split_ifs <;> omega)]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (by omega))]
  have k1 := key m₁
  have k2 := key m₂
  have h1 := H (c : Int)
  have h2 := H ((c : Int) + 2)
  linarith

end OMA.P_mo_314567

theorem OMA.solution : type_of% @OMA.S_mo_314567.main := by
  exact ⟨OMA.P_mo_314567.part1, OMA.P_mo_314567.part2, fun N m₁ m₂ H c hc =>
    OMA.P_mo_314567.part3 N m₁ m₂ H c hc⟩
