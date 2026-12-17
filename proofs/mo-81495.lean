import OMAStatements.S_mo_81495
import Mathlib

open OMA.S_mo_81495

namespace OMA.P_mo_81495

def u (t : Int) : Nat → Int
  | 0 => -1
  | 1 => 0
  | n + 2 => t * u t (n + 1) - u t n

theorem cox_pow (a b : Int) (n : Nat) :
    mat2PowInt (cartanCoxInt a b) n =
      ⟨u (a*b-2) (n+1) * (a*b-1) - u (a*b-2) n, u (a*b-2) (n+1) * a,
       u (a*b-2) (n+1) * (-b), u (a*b-2) (n+1) * (-1) - u (a*b-2) n⟩ := by
  induction n with
  | zero => simp [mat2PowInt, u, mat2OneInt]
  | succ n ih =>
    have e : u (a*b-2) (n+1+1) = (a*b-2) * u (a*b-2) (n+1) - u (a*b-2) n := rfl
    show mat2MulInt (mat2PowInt (cartanCoxInt a b) n) (cartanCoxInt a b) = _
    rw [ih, e]
    simp only [mat2MulInt, cartanCoxInt, cartanS1Int, cartanS2Int, Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem pow_iff (a b : Int) (n : Nat) :
    mat2PowInt (cartanCoxInt a b) n = mat2OneInt ↔
      (u (a*b-2) (n+1) * (a*b-1) - u (a*b-2) n = 1 ∧ u (a*b-2) (n+1) * a = 0 ∧
       u (a*b-2) (n+1) * (-b) = 0 ∧ u (a*b-2) (n+1) * (-1) - u (a*b-2) n = 1) := by
  rw [cox_pow, mat2OneInt, Mat2.mk.injEq]

theorem u_grow (t : Int) (ht : 2 ≤ |t|) : ∀ n, |u t (n+1)| + 1 ≤ |u t (n+2)| := by
  intro n
  induction n with
  | zero => simp [u]
  | succ n ih =>
    show |u t (n+2)| + 1 ≤ |u t (n+3)|
    have e : u t (n+3) = t * u t (n+2) - u t (n+1) := rfl
    rw [e]
    have h1 : |t * u t (n+2)| = |t| * |u t (n+2)| := abs_mul _ _
    have h2 : |t * u t (n+2)| - |u t (n+1)| ≤ |t * u t (n+2) - u t (n+1)| :=
      abs_sub_abs_le_abs_sub _ _
    have h3 : 0 ≤ |u t (n+2)| := abs_nonneg _
    nlinarith

theorem u_ge (t : Int) (ht : 2 ≤ |t|) : ∀ n : Nat, (n:Int) ≤ |u t (n+1)| := by
  intro n
  induction n with
  | zero => simp [u]
  | succ n ih =>
    show ((n+1:Nat):Int) ≤ |u t (n+2)|
    have := u_grow t ht n
    push_cast
    linarith

theorem u_ne (t : Int) (ht : 2 ≤ |t|) (n : Nat) (hn : 1 ≤ n) : u t (n+1) ≠ 0 := by
  intro h
  have := u_ge t ht n
  rw [h] at this
  simp at this
  omega

theorem pow_one' (X : Mat2 Int) : mat2PowInt X 1 = X := by
  cases X
  simp [mat2PowInt, mat2MulInt, mat2OneInt]

theorem part1a (a b : Int) :
    mat2PowInt (cartanS1Int a) 2 = mat2OneInt ∧
    mat2PowInt (cartanS2Int b) 2 = mat2OneInt ∧
    mat2TrInt (cartanCoxInt a b) = a * b - 2 ∧
    mat2DetInt (cartanCoxInt a b) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mat2PowInt, mat2MulInt, mat2OneInt, cartanS1Int]
  · simp [mat2PowInt, mat2MulInt, mat2OneInt, cartanS2Int]
  · simp [mat2TrInt, mat2MulInt, cartanCoxInt, cartanS1Int, cartanS2Int] <;> ring
  · simp [mat2DetInt, mat2MulInt, cartanCoxInt, cartanS1Int, cartanS2Int] <;> ring

theorem case1 (a b : Int) (hab : a * b = 1) :
    mat2PowInt (cartanCoxInt a b) 3 = mat2OneInt ∧
    mat2PowInt (cartanCoxInt a b) 2 ≠ mat2OneInt := by
  simp only [ne_eq, pow_iff, hab]
  norm_num [u]

theorem case2 (a b : Int) (hab : a * b = 2) :
    mat2PowInt (cartanCoxInt a b) 4 = mat2OneInt ∧
    mat2PowInt (cartanCoxInt a b) 2 ≠ mat2OneInt ∧
    mat2PowInt (cartanCoxInt a b) 3 ≠ mat2OneInt := by
  simp only [ne_eq, pow_iff, hab]
  norm_num [u]

theorem case3 (a b : Int) (hab : a * b = 3) :
    mat2PowInt (cartanCoxInt a b) 6 = mat2OneInt ∧
    mat2PowInt (cartanCoxInt a b) 2 ≠ mat2OneInt ∧
    mat2PowInt (cartanCoxInt a b) 3 ≠ mat2OneInt ∧
    mat2PowInt (cartanCoxInt a b) 4 ≠ mat2OneInt ∧
    mat2PowInt (cartanCoxInt a b) 5 ≠ mat2OneInt := by
  simp only [ne_eq, pow_iff, hab]
  norm_num [u]

theorem part1b (a b : Int) (hiff : a = 0 ↔ b = 0) :
    (a * b = 0 → mat2PowInt (cartanCoxInt a b) 2 = mat2OneInt) ∧
    (a * b = 1 → mat2PowInt (cartanCoxInt a b) 3 = mat2OneInt ∧
                  mat2PowInt (cartanCoxInt a b) 2 ≠ mat2OneInt) ∧
    (a * b = 2 → mat2PowInt (cartanCoxInt a b) 4 = mat2OneInt ∧
                  mat2PowInt (cartanCoxInt a b) 2 ≠ mat2OneInt ∧
                  mat2PowInt (cartanCoxInt a b) 3 ≠ mat2OneInt) ∧
    (a * b = 3 → mat2PowInt (cartanCoxInt a b) 6 = mat2OneInt ∧
                  mat2PowInt (cartanCoxInt a b) 2 ≠ mat2OneInt ∧
                  mat2PowInt (cartanCoxInt a b) 3 ≠ mat2OneInt ∧
                  mat2PowInt (cartanCoxInt a b) 4 ≠ mat2OneInt ∧
                  mat2PowInt (cartanCoxInt a b) 5 ≠ mat2OneInt) := by
  refine ⟨?_, case1 a b, case2 a b, case3 a b⟩
  intro h
  have ha : a = 0 := by
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact hiff.mpr h
  have hb : b = 0 := hiff.mp ha
  subst ha; subst hb
  decide

theorem abs_big (a b : Int) (h0 : a * b ≠ 0) (h1 : a * b ≠ 1) (h2 : a * b ≠ 2) (h3 : a * b ≠ 3) :
    2 ≤ |a * b - 2| := by
  generalize a * b = c at *
  rw [le_abs]
  omega

theorem part1c (a b : Int) (h0 : a * b ≠ 0) (h1 : a * b ≠ 1) (h2 : a * b ≠ 2) (h3 : a * b ≠ 3)
    (n : Nat) (hn : 1 ≤ n) : mat2PowInt (cartanCoxInt a b) n ≠ mat2OneInt := by
  intro h
  rw [pow_iff] at h
  obtain ⟨_, ha, _, _⟩ := h
  have ha0 : a ≠ 0 := by rintro rfl; simp at h0
  have hu : u (a*b-2) (n+1) = 0 := by
    rcases mul_eq_zero.mp ha with h | h
    · exact h
    · exact absurd h ha0
  exact u_ne _ (abs_big a b h0 h1 h2 h3) n hn hu

theorem part1d (a b : Int) (m : Nat) (hm : 1 ≤ m)
    (hne : cartanCoxInt a b ≠ mat2OneInt)
    (hpow : mat2PowInt (cartanCoxInt a b) m = mat2OneInt)
    (hmin : ∀ k : Nat, 1 ≤ k → k < m → mat2PowInt (cartanCoxInt a b) k ≠ mat2OneInt) :
    m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 := by
  have h1 : mat2PowInt (cartanCoxInt a b) 1 ≠ mat2OneInt := by rw [pow_one']; exact hne
  by_cases hz : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hz
    have h2 : mat2PowInt (cartanCoxInt 0 0) 2 = mat2OneInt := by decide
    have : m ≤ 2 := by
      by_contra hc
      exact hmin 2 (by omega) (by omega) h2
    interval_cases m
    · exact absurd hpow h1
    · left; rfl
  · have hp := hpow
    rw [pow_iff] at hp
    obtain ⟨_, ha, hb, _⟩ := hp
    have hu : u (a*b-2) (m+1) = 0 := by
      by_contra hu
      apply hz
      constructor
      · rcases mul_eq_zero.mp ha with h | h
        · exact absurd h hu
        · exact h
      · rcases mul_eq_zero.mp hb with h | h
        · exact absurd h hu
        · simpa using h
    have hlt : |a * b - 2| < 2 := by
      by_contra hc
      exact u_ne _ (by omega) m hm hu
    have hc : a * b = 1 ∨ a * b = 2 ∨ a * b = 3 ∨ a * b = 0 := by
      generalize a * b = c at *
      rw [abs_lt] at hlt
      omega
    have hab0 : a * b ≠ 0 := by
      intro h0
      rw [h0] at hlt
      norm_num at hlt
    have ha0 : a ≠ 0 := by rintro rfl; simp at hab0
    have hb0 : b ≠ 0 := by rintro rfl; simp at hab0
    rcases hc with h | h | h | h
    · obtain ⟨e3, e2⟩ := case1 a b h
      have : m ≤ 3 := by
        by_contra hc
        exact hmin 3 (by omega) (by omega) e3
      interval_cases m
      · exact absurd hpow h1
      · exact absurd hpow e2
      · right; left; rfl
    · obtain ⟨e4, e2, e3⟩ := case2 a b h
      have : m ≤ 4 := by
        by_contra hc
        exact hmin 4 (by omega) (by omega) e4
      interval_cases m
      · exact absurd hpow h1
      · exact absurd hpow e2
      · exact absurd hpow e3
      · right; right; left; rfl
    · obtain ⟨e6, e2, e3, e4, e5⟩ := case3 a b h
      have : m ≤ 6 := by
        by_contra hc
        exact hmin 6 (by omega) (by omega) e6
      interval_cases m
      · exact absurd hpow h1
      · exact absurd hpow e2
      · exact absurd hpow e3
      · exact absurd hpow e4
      · exact absurd hpow e5
      · right; right; right; rfl
    · exact absurd h hab0

theorem no_rat (p q : Int) (hq : q ≠ 0) : p * p - 3 * p * q + q * q ≠ 0 := by
  intro h
  have h5 : Irrational (√((5:ℕ):ℝ)) := Nat.prime_five.irrational_sqrt
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  have keyZ : (2*p - 3*q)^2 = 5 * q^2 := by linear_combination 4 * h
  have key : ((2*p - 3*q : ℤ):ℝ)^2 = 5 * (q:ℝ)^2 := by exact_mod_cast keyZ
  have hx : ((((2*p - 3*q : ℤ):ℝ) / (q:ℝ)))^2 = 5 := by
    rw [div_pow, key]
    field_simp
  apply h5
  refine ⟨|(((2*p - 3*q : ℤ) : ℚ) / (q:ℚ))|, ?_⟩
  have hs : √((5:ℕ):ℝ) = |(((2*p - 3*q : ℤ):ℝ) / (q:ℝ))| := by
    rw [Nat.cast_ofNat, ← hx, Real.sqrt_sq_eq_abs]
  rw [hs]
  norm_cast

end OMA.P_mo_81495

open OMA.P_mo_81495 in
theorem OMA.solution : type_of% @OMA.S_mo_81495.main := by
  refine ⟨⟨part1a, part1b, part1c, part1d, no_rat⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, ?_,
      ?_, ?_⟩
    · rintro ⟨r, b⟩
      fin_cases r <;> cases b <;> decide +kernel
    · rintro ⟨r1, b1⟩ ⟨r2, b2⟩
      fin_cases r1 <;> fin_cases r2 <;> cases b1 <;> cases b2 <;> decide +kernel
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
    · rintro ⟨r, b⟩
      fin_cases r <;> cases b <;> decide +kernel
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, ?_, ?_, by decide +kernel⟩
    · rintro ⟨x1, x2⟩ ⟨y1, y2⟩
      refine ⟨rfl, rfl, ?_⟩
      simp only [fibMul, FibRing.mk.injEq]
      constructor <;> ring
    · rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩
      simp only [fibMul, FibRing.mk.injEq]
      constructor <;> ring
