import OMAStatements.S_mo_271192
import Mathlib

open OMA.S_mo_271192

namespace OMA.P_mo_271192

theorem matrixPart (n : Nat) (B : Fin n → Fin n → Int) (k : Fin n)
    (h : IsSkewSymm B) : IsSkewSymm (mutateMatrix B k) ∧
      mutateMatrix (mutateMatrix B k) k = B := by
  have odd (a b : Int) : sgnProd (-a) (-b) = -sgnProd a b := by
    unfold sgnProd
    split_ifs <;> first | (exfalso; omega) | ring
  have symm (a b : Int) : sgnProd a b = sgnProd b a := by
    simp [sgnProd, and_comm, mul_comm]
  constructor
  · intro i j
    by_cases e : i = k ∨ j = k
    · have f : j = k ∨ i = k := e.symm
      simp [mutateMatrix, e, f, h i j]
    · have f : ¬ (j = k ∨ i = k) := by tauto
      simp only [mutateMatrix, if_neg e, if_neg f]
      rw [h j k, h k i, odd, symm (B k j), h j i]
      ring
  · funext i j
    by_cases e : i = k ∨ j = k
    · simp [mutateMatrix, e]
    · simp [mutateMatrix, e, odd]

theorem eqBool (L M : Laur2) : laurEqBool L M = true ↔ laurEq L M := by
  simp only [laurEqBool, List.all_eq_true, beq_iff_eq, laurEq]
  have zero (K : Laur2) (a b : Int) (h : ∀ p ∈ K, p.1 ≠ (a,b)) :
      coeffOf K a b = 0 := by
    induction K with
    | nil => rfl
    | cons p K ih =>
      have e : p.1 ≠ (a,b) := h p (by simp)
      change (if p.1 == (a,b) then p.2 + coeffOf K a b else coeffOf K a b) = 0
      simpa only [beq_iff_eq, if_neg e] using ih (fun q hq => h q (by simp [hq]))
  constructor
  · intro h a b
    by_cases e : ∃ p ∈ L ++ M, p.1 = (a,b)
    · obtain ⟨p, hp, he⟩ := e
      simpa only [he] using h p hp
    · push Not at e
      rw [zero L a b (fun p hp => e p (List.mem_append_left M hp)),
          zero M a b (fun p hp => e p (List.mem_append_right L hp))]
  · exact fun h p _ => h p.1.1 p.1.2

abbrev A := AddMonoidAlgebra Int (Int × Int)

noncomputable def poly : Laur2 → A
  | [] => 0
  | p :: L => AddMonoidAlgebra.single p.1 p.2 + poly L

theorem coeffPoly (L : Laur2) (a b : Int) : (poly L).coeff (a,b) = coeffOf L a b := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change (AddMonoidAlgebra.single p.1 p.2 + poly L).coeff (a,b) =
      (if p.1 == (a,b) then p.2 + coeffOf L a b else coeffOf L a b)
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_single_apply, ih, beq_iff_eq]
    split_ifs <;> simp

theorem eqPoly (L M : Laur2) : laurEq L M ↔ poly L = poly M := by
  constructor
  · intro h
    ext ⟨a,b⟩
    exact (coeffPoly L a b).trans ((h a b).trans (coeffPoly M a b).symm)
  · intro h a b
    rw [← coeffPoly, ← coeffPoly, h]

@[simp] theorem polyAdd (L M : Laur2) :
    poly (laurAdd L M) = poly L + poly M := by
  induction L with
  | nil => simp [laurAdd, poly]
  | cons p L ih =>
    change AddMonoidAlgebra.single p.1 p.2 + poly (laurAdd L M) = _
    rw [ih, poly, add_assoc]

@[simp] theorem polyNeg (L : Laur2) : poly (laurNeg L) = -poly L := by
  induction L with
  | nil => simp [laurNeg, poly]
  | cons p L ih =>
    change AddMonoidAlgebra.single p.1 (-p.2) + poly (laurNeg L) = _
    simp [ih, poly, AddMonoidAlgebra.single_neg, add_comm]

@[simp] theorem polyMul (L M : Laur2) :
    poly (laurMul L M) = poly L * poly M := by
  have step (p : (Int × Int) × Int) (K : Laur2) :
      poly (K.map (fun q => ((p.1.1 + q.1.1, p.1.2 + q.1.2), p.2 * q.2))) =
        AddMonoidAlgebra.single p.1 p.2 * poly K := by
    induction K with
    | nil => simp [poly]
    | cons q K ih => simp [poly, ih, mul_add]; rfl
  induction L with
  | nil => simp [laurMul, poly]
  | cons p L ih =>
    change poly (laurAdd _ (laurMul L M)) = _
    simp [polyAdd, step, ih, poly, add_mul]

@[simp] theorem polyOne : poly laurOne = 1 := by
  change AddMonoidAlgebra.single (0 : Int × Int) (1 : Int) + 0 = _
  exact add_zero _

noncomputable def aug : A →ₐ[Int] Int := AddMonoidAlgebra.lift Int Int (Int × Int) 1

@[simp] theorem augPoly (L : Laur2) : aug (poly L) = eval11 L := by
  induction L with
  | nil => simp [poly, eval11]
  | cons p L ih =>
    change aug (AddMonoidAlgebra.single p.1 p.2 + poly L) = p.2 + eval11 L
    rw [map_add, ih]
    simp [aug]

theorem a2Cong (m n : Int) (h : (m - 1) % 5 = (n - 1) % 5) :
    a2Var m = a2Var n := by simp [a2Var, h]

theorem a2Part (m : Int) : a2Var (m + 5) = a2Var m ∧
    laurEq (laurMul (a2Var (m - 1)) (a2Var (m + 1))) (laurAdd (a2Var m) laurOne) := by
  refine ⟨a2Cong _ _ (by omega), ?_⟩
  let r := (m - 1) % 5
  have h : r = (m - 1) % 5 := rfl
  rw [a2Cong (m - 1) r (by omega), a2Cong (m + 1) (r + 2) (by omega),
    a2Cong m (r + 1) (by omega)]
  have hl : 0 ≤ r := by omega
  have hr : r < 5 := by omega
  apply (eqBool _ _).mp
  clear_value r
  interval_cases r <;> decide +kernel

theorem a2Decision (L : Laur2) : decideA2 L = true ↔ ∃ m : Int, laurEq L (a2Var m) := by
  simp only [decideA2, List.any_eq_true, List.mem_range, eqBool]
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨_, hk⟩
  · rintro ⟨m, hm⟩
    let r := ((m - 1) % 5).toNat
    exact ⟨r, by dsimp [r]; omega, by
      rw [a2Cong _ m (by dsimp [r]; omega)]
      exact hm⟩

theorem kronRight (i : Nat) : kronVar ((i : Int) + 1) = kronPos i := by
  change kronVar (Int.ofNat (i + 1)) = _
  rfl

theorem kronLeft (i : Nat) : kronVar (2 - (i : Int)) = kronNeg i := by
  rcases i with _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · rw [show 2 - ((i + 3 : Nat) : Int) = Int.negSucc i by omega]
    rfl

theorem kronSeq (f : Nat → Laur2)
    (hs : ∀ i, f (i+2) = laurSub (laurMul laurKronT (f (i+1))) (f i))
    (hb : laurEq (laurMul (f 0) (f 2)) (laurAdd (laurMul (f 1) (f 1)) laurOne))
    (i : Nat) : laurEq (laurMul (f i) (f (i+2)))
      (laurAdd (laurMul (f (i+1)) (f (i+1))) laurOne) := by
  simp only [eqPoly, polyAdd, polyMul, polyOne] at hb ⊢
  induction i with
  | zero => exact hb
  | succ i ih =>
    rw [show i.succ + 2 = i + 1 + 2 by omega, hs (i+1)]
    simp only [laurSub, polyAdd, polyMul, polyNeg]
    have he : poly (f (i+2)) = poly laurKronT * poly (f (i+1)) - poly (f i) := by
      rw [hs i]
      simp [laurSub, sub_eq_add_neg]
    change poly (f (i+1)) * (poly laurKronT * poly (f (i+2)) + -poly (f (i+1))) =
      poly (f (i+2)) * poly (f (i+2)) + 1
    linear_combination ih - poly (f (i+2)) * he

theorem kronExchange (m : Int) :
    laurEq (laurMul (kronVar (m - 1)) (kronVar (m + 1)))
      (laurAdd (laurMul (kronVar m) (kronVar m)) laurOne) := by
  by_cases h : 2 ≤ m
  · let i := (m-2).toNat
    have hm : m = (i : Int) + 2 := by dsimp [i]; omega
    rw [show m-1 = (i : Int)+1 by omega, show m+1 = ((i+2 : Nat) : Int)+1 by omega,
      show m = ((i+1 : Nat) : Int)+1 by omega, kronRight, kronRight, kronRight]
    exact kronSeq kronPos (fun _ => rfl) ((eqBool _ _).mp (by decide +kernel)) i
  · let i := (1-m).toNat
    have hm : m = 1 - (i : Int) := by dsimp [i]; omega
    rw [show m-1 = 2-((i+2 : Nat) : Int) by omega, show m+1 = 2-(i : Int) by omega,
      show m = 2-((i+1 : Nat) : Int) by omega, kronLeft, kronLeft, kronLeft]
    simpa only [eqPoly, polyMul, mul_comm] using
      kronSeq kronNeg (fun _ => rfl) ((eqBool _ _).mp (by decide +kernel)) i

theorem growth (v : Nat → Int) (b : Nat) (hb : 2 ≤ b)
    (h0 : v 0 = 1) (h1 : v 1 = 1) (hp : ∀ i, 1 ≤ v i)
    (hr : ∀ i, v i * v (i+2) = v (i+1)^b + 1) (i : Nat) :
    v (i+1) < v (i+2) ∧ (i : Int)+1 ≤ v (i+1) := by
  induction i with
  | zero => have h := hr 0; simp_all
  | succ i ih =>
    have hpow := pow_le_pow_right₀ (hp (i+2)) hb
    have hh : v (i+1) * v (i+3) = v (i+2)^b + 1 := hr (i+1)
    change v (i+2) < v (i+3) ∧ ((i+1 : Nat) : Int)+1 ≤ v (i+2)
    have ht : v (i+1) * v (i+2) ≤ v (i+2)^2 := by
      simpa [pow_two] using mul_le_mul_of_nonneg_right ih.1.le (by have := hp (i+2); omega)
    have hn : ¬ v (i+3) ≤ v (i+2) := by
      intro he
      exact (not_le_of_gt (show v (i+2)^b < v (i+1) * v (i+3) by omega))
        ((mul_le_mul_of_nonneg_left he (by have := hp (i+1); omega)).trans (ht.trans hpow))
    exact ⟨by omega, by have := ih.2; have := ih.1; omega⟩

theorem rankBounds (b : Nat) (v : Int → Int) (hb : 2 ≤ b)
    (h1 : v 1 = 1) (h2 : v 2 = 1) (hp : ∀ m, 1 ≤ v m)
    (hr : ∀ m, v (m-1) * v (m+1) = v m ^ b + 1) :
    (∀ k : Nat, v ((k : Int)+2) < v ((k : Int)+3) ∧ (k : Int)+1 ≤ v ((k : Int)+2)) ∧
    (∀ k : Nat, v (1-(k : Int)) < v (-(k : Int)) ∧ (k : Int)+1 ≤ v (1-(k : Int))) ∧
    (∀ m N : Int, v m = N → 1-N ≤ m ∧ m ≤ N+2) := by
  have r (k : Nat) : v ((k : Int)+2) < v ((k : Int)+3) ∧ (k : Int)+1 ≤ v ((k : Int)+2) := by
    have e (i : Nat) : v ((i : Int)+1) * v (((i+2 : Nat) : Int)+1) =
        v (((i+1 : Nat) : Int)+1)^b + 1 := by
      convert hr ((i : Int)+2) using 2 <;> congr 1 <;> omega
    simpa [Nat.cast_add, add_assoc] using growth (fun i => v ((i : Int)+1)) b hb
      (by simpa using h1) (by simpa using h2) (fun _ => hp _) e k
  have l (k : Nat) : v (1-(k : Int)) < v (-(k : Int)) ∧ (k : Int)+1 ≤ v (1-(k : Int)) := by
    have e (i : Nat) : v (2-(i : Int)) * v (2-((i+2 : Nat) : Int)) =
        v (2-((i+1 : Nat) : Int))^b + 1 := by
      rw [mul_comm]
      rw [show 2-((i+1 : Nat) : Int) = 1-(i : Int) by omega]
      convert hr (1-(i : Int)) using 2 <;> congr 1 <;> omega
    have h := growth (fun i => v (2-(i : Int))) b hb
      (by simpa using h2) (by simpa using h1) (fun _ => hp _) e k
    rwa [show 2-((k+1 : Nat) : Int) = 1-(k : Int) by omega,
      show 2-((k+2 : Nat) : Int) = -(k : Int) by omega] at h
  refine ⟨r, l, fun m N hm => ?_⟩
  have hn := hp m
  by_cases h : 2 ≤ m
  · obtain ⟨_, hh⟩ := r (m-2).toNat
    rw [show (((m-2).toNat : Nat) : Int)+2 = m by omega, hm] at hh
    omega
  · obtain ⟨_, hh⟩ := l (1-m).toNat
    rw [show 1-(((1-m).toNat : Nat) : Int) = m by omega, hm] at hh
    omega

theorem kronPositive (f : Nat → Laur2) (h0 : eval11 (f 0) = 1)
    (h1 : eval11 (f 1) = 1)
    (hs : ∀ i, f (i+2) = laurSub (laurMul laurKronT (f (i+1))) (f i))
    (i : Nat) : 1 ≤ eval11 (f i) ∧ eval11 (f i) ≤ eval11 (f (i+1)) := by
  induction i with
  | zero => simp [h0, h1]
  | succ i ih =>
    have e : eval11 (f (i+2)) = 3 * eval11 (f (i+1)) - eval11 (f i) := by
      rw [← augPoly (f (i+2)), hs i]
      simp only [laurSub, polyAdd, polyMul, polyNeg, map_add, map_mul, map_neg,
        augPoly]
      change 3 * eval11 (f (i+1)) + -eval11 (f i) = _
      ring
    change 1 ≤ eval11 (f (i+1)) ∧ eval11 (f (i+1)) ≤ eval11 (f (i+2))
    obtain ⟨hl, hm⟩ := ih
    exact ⟨by omega, by omega⟩

theorem kronBounds :
    (∀ k : Nat, eval11 (kronVar ((k : Int)+2)) < eval11 (kronVar ((k : Int)+3)) ∧
      (k : Int)+1 ≤ eval11 (kronVar ((k : Int)+2))) ∧
    (∀ k : Nat, eval11 (kronVar (1-(k : Int))) < eval11 (kronVar (-(k : Int))) ∧
      (k : Int)+1 ≤ eval11 (kronVar (1-(k : Int)))) ∧
    (∀ m N : Int, eval11 (kronVar m) = N → 1-N ≤ m ∧ m ≤ N+2) := by
  have hp (m : Int) : 1 ≤ eval11 (kronVar m) := by
    by_cases h : 1 ≤ m
    · rw [show m = (((m-1).toNat : Nat) : Int)+1 by omega, kronRight]
      exact (kronPositive kronPos rfl rfl (fun _ => rfl) _).1
    · rw [show m = 2-(((2-m).toNat : Nat) : Int) by omega, kronLeft]
      exact (kronPositive kronNeg rfl rfl (fun _ => rfl) _).1
  have hr (m : Int) : eval11 (kronVar (m-1)) * eval11 (kronVar (m+1)) =
      eval11 (kronVar m)^2 + 1 := by
    have h := congrArg aug ((eqPoly _ _).mp (kronExchange m))
    simpa only [polyAdd, polyMul, polyOne, map_add, map_mul, map_one, augPoly, pow_two] using h
  exact rankBounds 2 (fun m => eval11 (kronVar m)) le_rfl rfl rfl hp hr

end OMA.P_mo_271192

open OMA.P_mo_271192

theorem OMA.solution : type_of% @OMA.S_mo_271192.main := by
  refine ⟨matrixPart, fun L M => ⟨eqBool L M, fun h => by rw [← augPoly, ← augPoly, (eqPoly _ _).mp h]⟩,
    ⟨a2Part, a2Decision⟩, ⟨kronExchange, ?_, ?_⟩, rankBounds⟩
  · have hs : StrictMono (fun i : Nat => eval11 (kronVar ((i : Int)+2))) :=
      strictMono_nat_of_lt_succ (by simpa [Nat.cast_add, add_assoc] using
        (fun i => (kronBounds.1 i).1))
    intro i j hij h
    apply hij (hs.injective _)
    simpa only [augPoly, Int.ofNat_eq_natCast] using congrArg aug ((eqPoly _ _).mp h)
  · intro L
    simp only [decideKronecker, List.any_eq_true, List.mem_range, eqBool]
    constructor
    · rintro ⟨k, _, hk⟩
      exact ⟨_, hk⟩
    · rintro ⟨m, hm⟩
      have he : eval11 L = eval11 (kronVar m) := by
        simpa only [augPoly] using congrArg aug ((eqPoly _ _).mp hm)
      obtain ⟨hl, hu⟩ := kronBounds.2.2 m (eval11 L) he.symm
      let N := (eval11 L).toNat
      let k := (m + (N : Int) + 1).toNat
      refine ⟨k, by dsimp [k, N]; omega, ?_⟩
      change laurEq L (kronVar ((k : Int) - (N : Int) - 1))
      rw [show (k : Int) - (N : Int) - 1 = m by dsimp [k, N]; omega]
      exact hm
