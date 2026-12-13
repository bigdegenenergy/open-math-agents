import OMAStatements.S_mo_429409
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Basic

namespace OMA.P_mo_429409

def word (i : Fin 84) : List Bool :=
  ([
    [true], [false, true, false, true, false, false, true, false, false],
    [true, false, false, true, false, false, true, false], [true, false, false, true, false, true, false],
    [false, false, true, false, true], [true, false, true, false, true, false, false, true, false, false, true],
    [], [false, false, true, false, true, false, false, true, false],
    [true, false, true], [false, true, false, false],
    [false, true, false, false, true, false, false], [false, false],
    [true, false, true, false, true, false, false, true, false, false, true, false], [false, true, false, true],
    [true, false, true, false, false, true], [true, false, true, false, true, false, false, true],
    [false, false, true, false, false, true], [true, false, false, true, false, true, false, false, true, false, true],
    [false, false, true, false, true, false, false, true, false, true], [false, true, false, true, false, false, true, false, false, true],
    [true, false, false, true, false, true, false, false, true, false], [true, false, false, true],
    [false, true, false, true, false, true], [false, true, false, true, false, false],
    [false], [true, false, true, false, true, false, true, false, false, true],
    [false, true, false, false, true, false, true, false], [true, false, true, false, true, false, true, false],
    [true, false, true, false, false, true, false, false, true], [false, true, false, false, true, false, true, false, true, false, true],
    [true, false, false], [true, false],
    [true, false, false, true, false, false, true, false, true], [false, false, true, false, false],
    [false, true, false, false, true, false, true, false, true, false], [false, false, true, false, true, false, false, true],
    [true, false, true, false, true, false, true, false, false, true, false], [false, false, true, false, true, false],
    [false, true, false, true, false, true, false], [true, false, true, false, true],
    [false, true, false, false, true, false, true, false, false, true], [false, true, false, false, true, false, true],
    [false, false, true, false, true, false, false], [false, true, false, true, false],
    [false, true, false, false, true], [true, false, false, true, false, true, false, true],
    [true, false, true, false, true, false, false], [true, false, true, false, false, true, false, false],
    [false, true, false, false, true, false], [false, true, false, true, false, false, true, false, true],
    [false, false, true, false, false, true, false], [false, true, false, false, true, false, true, false, false, true, false],
    [true, false, true, false, true, false, false, true, false, true], [true, false, false, true, false, true, false, false, true],
    [false, true, false, true, false, false, true, false], [false, true, false, true, false, false, true, false, false, true, false],
    [false, true, false, true, false, false, true], [false, true, false, false, true, false, false, true],
    [false, false, true, false], [true, false, true, false, false],
    [false, false, true, false, false, true, false, false], [false, true, false, false, true, false, true, false, false],
    [true, false, false, true, false, true, false, false], [true, false, false, true, false],
    [true, false, false, true, false, true, false, true, false], [true, false, true, false, true, false, true],
    [true, false, false, true, false, true], [false, true, false, true, false, true, false, false],
    [true, false, true, false, false, true, false], [false, true],
    [false, false, true], [true, false, true, false, true, false, false, true, false, false],
    [false, true, false], [false, true, false, false, true, false, true, false, true],
    [true, false, true, false], [true, false, true, false, true, false, false, true, false],
    [true, false, true, false, true, false], [true, false, false, true, false, false],
    [true, false, false, true, false, false, true], [false, true, false, false, true, false, false, true, false],
    [true, false, false, true, false, true, false, false, true, false, false], [false, true, false, true, false, true, false, true],
    [true, false, true, false, true, false, true, false, false], [false, true, false, false, true, false, true, false, false, true, false, false]
  ] : List (List Bool)).getD i.val []

lemma reachable (f : List Bool → Fin 84)
    (h : ∀ i, f (word i) = i) : ∀ i, ∃ w, f w = i :=
  fun i => ⟨word i, h i⟩

lemma relation (A : Type) (e : A) (op : A → A → A)
    (ha : ∀ a b c, op (op a b) c = op a (op b c))
    (hc : ∀ a b, op a b = op b a)
    (he : ∀ a, op e a = a)
    (x y z : A)
    (hx : op x x = e)
    (hy : op (op y y) y = e)
    (hz : op (op (op (op (op (op z z) z) z) z) z) z = e)
    (hxyz : op (op x y) z = e) : x = e ∧ y = e ∧ z = e := by
  letI : CommMonoid A :=
    { mul := op
      one := e
      mul_assoc := ha
      mul_comm := hc
      one_mul := he
      mul_one := fun a => (hc a e).trans (he a) }
  change x * x = 1 at hx
  change y * y * y = 1 at hy
  change z * z * z * z * z * z * z = 1 at hz
  change x * y * z = 1 at hxyz
  change x = 1 ∧ y = 1 ∧ z = 1
  have hx2 : x ^ 2 = 1 := by simpa only [pow_succ, pow_zero, one_mul] using hx
  have hy3 : y ^ 3 = 1 := by simpa only [pow_succ, pow_zero, one_mul] using hy
  have hz7 : z ^ 7 = 1 := by simpa only [pow_succ, pow_zero, one_mul] using hz
  have hx6 : x ^ 6 = 1 := by
    rw [show (6 : Nat) = 2 * 3 by decide, pow_mul, hx2, one_pow]
  have hy6 : y ^ 6 = 1 := by
    rw [show (6 : Nat) = 3 * 2 by decide, pow_mul, hy3, one_pow]
  have hz6 : z ^ 6 = 1 := by
    have h := congrArg (fun a : A => a ^ (6 : Nat)) hxyz
    simpa only [mul_pow, hx6, hy6, one_mul, one_pow] using h
  have hz1 : z = 1 := by
    simpa only [show z ^ 7 = z ^ 6 * z from pow_succ z 6, hz6, one_mul] using hz7
  have hxy : x * y = 1 := by simpa only [hz1, mul_one] using hxyz
  have hx3 : x ^ 3 = x := by rw [show x ^ 3 = x ^ 2 * x from pow_succ x 2, hx2, one_mul]
  have hx1 : x = 1 := by
    have h := congrArg (fun a : A => a ^ (3 : Nat)) hxy
    simpa only [mul_pow, hx3, hy3, mul_one, one_pow] using h
  exact ⟨hx1, by simpa only [hx1, one_mul] using hxy, hz1⟩

lemma period (f : Nat → Fin 8 → Fin 8)
    (h : ∀ v, f 8 v = v ∧ ∀ k : Fin 8, 1 ≤ k.val → f k.val v ≠ v) :
    ∀ v, f 8 v = v ∧ ∀ k, 1 ≤ k → k < 8 → f k v ≠ v :=
  fun v => ⟨(h v).1, fun k hk hk' => (h v).2 ⟨k, hk'⟩ hk⟩

lemma visits (f : Nat → Fin 8 → Fin 8)
    (h : ∀ v, ∃ k : Fin 8, f k.val 0 = v) :
    ∀ v, ∃ k, k < 8 ∧ f k 0 = v := by
  intro v
  obtain ⟨k, hk⟩ := h v
  exact ⟨k.val, k.isLt, hk⟩

end OMA.P_mo_429409

open OMA.P_mo_429409

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_429409.main := by
  intro mulM detM idM negIdM powM decode84 encodeVec act84 applyWord pairEdge vertexStep iterStep
  refine ⟨?_, by decide, relation, ?_, ?_, ?_, ?_, by decide⟩
  · dsimp only [mulM, detM, idM, negIdM, powM, decode84, encodeVec, act84, applyWord]
    refine ⟨(0, 12, 1, 0), (2, 2, 5, 12), ?_⟩
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, by decide⟩
    · apply reachable
      decide +kernel
    · decide +kernel
    · decide +kernel
  · intro pi s
    refine ⟨by omega, by omega, ?_⟩
    constructor <;> intro h <;> omega
  · dsimp only [pairEdge]
    decide +kernel
  · refine period iterStep ?_
    dsimp only [iterStep, vertexStep, pairEdge]
    decide +kernel
  · refine visits iterStep ?_
    dsimp only [iterStep, vertexStep, pairEdge]
    decide +kernel
