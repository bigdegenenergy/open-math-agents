import OMAStatements.S_mo_403657

open OMA.S_mo_403657
open scoped Matrix

namespace OMA.P_mo_403657

/-! ### Section 1: Explicit bound and Primrec/Computable bounded search -/

def maxAbsList (l : List ℤ) : ℕ :=
  l.foldl (fun acc z => max acc z.natAbs) 0

def solBound (n M L : ℕ) : ℕ :=
  let nm := (n * M) ^ n
  let dmax := nm * (2 ^ n * L * nm) ^ n
  let c2 := n ^ 2 * dmax + 1
  let invC1 := 2 * n ^ 2 * 8 ^ n * L * nm
  let nMat := (2 * c2 + 1) ^ (n ^ 2)
  let bW := c2 * invC1
  let b0 := c2 * nm
  let bX := L * invC1
  4 * M ^ 2 * L + n * b0 * (n * bW) ^ nMat * bX

def decodeCoord (B code i : ℕ) : ℤ :=
  (((code / (2 * B + 1) ^ i) % (2 * B + 1) : ℕ) : ℤ) - (B : ℤ)

def evalQCode (n : ℕ) (l : List ℤ) (B code : ℕ) : ℤ :=
  (List.range n).foldl (fun acc i =>
    acc + (List.range n).foldl (fun acc2 j =>
      acc2 + l.getD (i * n + j) 0 * decodeCoord B code i * decodeCoord B code j) 0) 0

def searchSol (p : ℕ × List ℤ × ℤ) : Bool :=
  let n := p.1
  let l := p.2.1
  let lam := p.2.2
  let M := 1 + maxAbsList l
  let L := lam.natAbs
  let B := solBound n M L
  (List.range ((2 * B + 1) ^ n)).foldl
    (fun acc code => acc || decide (evalQCode n l B code = lam)) false

lemma primrec_nat_pow : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

lemma primrec_nat_max : Primrec₂ (fun a b : ℕ => max a b) := by
  have h : (fun p : ℕ × ℕ => max p.1 p.2) = fun p => if p.1 ≤ p.2 then p.2 else p.1 := by
    funext ⟨a, b⟩
    simp [max_def]
  change Primrec (fun p : ℕ × ℕ => max p.1 p.2)
  rw [h]
  exact Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst

lemma int_encode_ofNat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = 2 * n
  rfl

lemma int_encode_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = 2 * n + 1
  rfl

lemma int_natAbs_eq_encode (z : ℤ) : z.natAbs = (Encodable.encode z + 1) / 2 := by
  cases z with
  | ofNat n =>
    rw [int_encode_ofNat]
    change n = (2 * n + 1) / 2
    omega
  | negSucc n =>
    rw [int_encode_negSucc]
    omega

lemma primrec_int_natAbs : Primrec Int.natAbs := by
  have h : Int.natAbs = fun z : ℤ => (Encodable.encode z + 1) / 2 := funext int_natAbs_eq_encode
  rw [h]
  exact Primrec.nat_div.comp (Primrec.nat_add.comp Primrec.encode (Primrec.const 1)) (Primrec.const 2)

lemma primrec_int_ofNat : Primrec (fun n : ℕ => (n : ℤ)) := by
  have h : (fun n : ℕ => (n : ℤ)) = fun n => Denumerable.ofNat ℤ (2 * n) := by
    funext n
    rw [← Int.ofNat_eq_natCast, ← int_encode_ofNat n, Denumerable.ofNat_encode]
  rw [h]
  exact (Primrec.ofNat ℤ).comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)

lemma int_neg_encode (z : ℤ) :
    Encodable.encode (-z) =
      if Encodable.encode z = 0 then 0
      else if Encodable.encode z % 2 = 0 then Encodable.encode z - 1
      else Encodable.encode z + 1 := by
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      have h0 : Encodable.encode (0 : ℤ) = 0 := int_encode_ofNat 0
      simp [h0]
    | succ k =>
      have : -(Int.ofNat (k + 1)) = Int.negSucc k := rfl
      rw [this, int_encode_ofNat, int_encode_negSucc]
      split_ifs <;> omega
  | negSucc n =>
    have : -(Int.negSucc n) = Int.ofNat (n + 1) := rfl
    rw [this, int_encode_ofNat, int_encode_negSucc]
    split_ifs <;> omega

lemma primrec_int_neg : Primrec (fun z : ℤ => -z) := by
  have h : (fun z : ℤ => -z) = fun z =>
      Denumerable.ofNat ℤ
        (if Encodable.encode z = 0 then 0
         else if Encodable.encode z % 2 = 0 then Encodable.encode z - 1
         else Encodable.encode z + 1) := by
    funext z
    rw [← int_neg_encode z, Denumerable.ofNat_encode]
  rw [h]
  refine (Primrec.ofNat ℤ).comp (Primrec.ite (Primrec.eq.comp Primrec.encode (Primrec.const 0))
    (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0))
      (Primrec.nat_sub.comp Primrec.encode (Primrec.const 1))
      (Primrec.nat_add.comp Primrec.encode (Primrec.const 1))))

lemma int_add_eq_nat (a b : ℤ) :
    a + b =
      if Encodable.encode a % 2 = 0 then
        if Encodable.encode b % 2 = 0 then ((a.natAbs + b.natAbs : ℕ) : ℤ)
        else if b.natAbs ≤ a.natAbs then ((a.natAbs - b.natAbs : ℕ) : ℤ)
        else -((b.natAbs - a.natAbs : ℕ) : ℤ)
      else
        if Encodable.encode b % 2 = 0 then
          if a.natAbs ≤ b.natAbs then ((b.natAbs - a.natAbs : ℕ) : ℤ)
          else -((a.natAbs - b.natAbs : ℕ) : ℤ)
        else -((a.natAbs + b.natAbs : ℕ) : ℤ) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat k =>
      simp only [int_encode_ofNat, Nat.mul_mod_right, ↓reduceIte]
      simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]
      omega
    | negSucc k =>
      simp only [int_encode_ofNat, int_encode_negSucc, Nat.mul_mod_right, ↓reduceIte,
        Nat.mul_add_mod_self_left, Nat.one_mod, one_ne_zero]
      simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast, Int.natAbs_negSucc]
      split_ifs <;> omega
  | negSucc m =>
    cases b with
    | ofNat k =>
      simp only [int_encode_ofNat, int_encode_negSucc, Nat.mul_mod_right, ↓reduceIte,
        Nat.mul_add_mod_self_left, Nat.one_mod, one_ne_zero]
      simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast, Int.natAbs_negSucc]
      split_ifs <;> omega
    | negSucc k =>
      simp only [int_encode_negSucc, Nat.mul_add_mod_self_left, Nat.one_mod, one_ne_zero,
        ↓reduceIte, Int.natAbs_negSucc]
      omega

lemma primrec_int_add : Primrec₂ (fun a b : ℤ => a + b) := by
  change Primrec (fun p : ℤ × ℤ => p.1 + p.2)
  have h : (fun p : ℤ × ℤ => p.1 + p.2) = fun p =>
      if Encodable.encode p.1 % 2 = 0 then
        if Encodable.encode p.2 % 2 = 0 then ((p.1.natAbs + p.2.natAbs : ℕ) : ℤ)
        else if p.2.natAbs ≤ p.1.natAbs then ((p.1.natAbs - p.2.natAbs : ℕ) : ℤ)
        else -((p.2.natAbs - p.1.natAbs : ℕ) : ℤ)
      else
        if Encodable.encode p.2 % 2 = 0 then
          if p.1.natAbs ≤ p.2.natAbs then ((p.2.natAbs - p.1.natAbs : ℕ) : ℤ)
          else -((p.1.natAbs - p.2.natAbs : ℕ) : ℤ)
        else -((p.1.natAbs + p.2.natAbs : ℕ) : ℤ) := by
    funext ⟨a, b⟩
    exact int_add_eq_nat a b
  rw [h]
  have ha : Primrec (fun p : ℤ × ℤ => p.1.natAbs) := primrec_int_natAbs.comp Primrec.fst
  have hb : Primrec (fun p : ℤ × ℤ => p.2.natAbs) := primrec_int_natAbs.comp Primrec.snd
  have he1 : PrimrecPred (fun p : ℤ × ℤ => Encodable.encode p.1 % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.encode.comp Primrec.fst) (Primrec.const 2)) (Primrec.const 0)
  have he2 : PrimrecPred (fun p : ℤ × ℤ => Encodable.encode p.2 % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.encode.comp Primrec.snd) (Primrec.const 2)) (Primrec.const 0)
  refine Primrec.ite he1
    (Primrec.ite he2
      (primrec_int_ofNat.comp (Primrec.nat_add.comp ha hb))
      (Primrec.ite (Primrec.nat_le.comp hb ha)
        (primrec_int_ofNat.comp (Primrec.nat_sub.comp ha hb))
        (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.nat_sub.comp hb ha)))))
    (Primrec.ite he2
      (Primrec.ite (Primrec.nat_le.comp ha hb)
        (primrec_int_ofNat.comp (Primrec.nat_sub.comp hb ha))
        (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.nat_sub.comp ha hb))))
      (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.nat_add.comp ha hb))))

lemma primrec_int_sub : Primrec₂ (fun a b : ℤ => a - b) := by
  have h : (fun p : ℤ × ℤ => p.1 - p.2) = fun p => p.1 + (-p.2) := by
    funext ⟨a, b⟩; ring
  change Primrec (fun p : ℤ × ℤ => p.1 - p.2)
  rw [h]
  exact primrec_int_add.comp Primrec.fst (primrec_int_neg.comp Primrec.snd)

lemma int_mul_eq_nat (a b : ℤ) :
    a * b =
      if Encodable.encode a % 2 = Encodable.encode b % 2 then
        ((a.natAbs * b.natAbs : ℕ) : ℤ)
      else
        -((a.natAbs * b.natAbs : ℕ) : ℤ) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat k =>
      simp only [int_encode_ofNat, Nat.mul_mod_right, ↓reduceIte, Int.natAbs_natCast]
      simp
    | negSucc k =>
      simp only [int_encode_ofNat, int_encode_negSucc, Nat.mul_mod_right,
        Nat.mul_add_mod_self_left, Nat.one_mod, zero_ne_one, ↓reduceIte, Int.natAbs_natCast,
        Int.natAbs_negSucc]
      change (m : ℤ) * -((k + 1 : ℕ) : ℤ) = -((m * (k + 1) : ℕ) : ℤ)
      push_cast; ring
  | negSucc m =>
    cases b with
    | ofNat k =>
      simp only [int_encode_ofNat, int_encode_negSucc, Nat.mul_mod_right,
        Nat.mul_add_mod_self_left, Nat.one_mod, one_ne_zero, ↓reduceIte, Int.natAbs_natCast,
        Int.natAbs_negSucc]
      change -((m + 1 : ℕ) : ℤ) * (k : ℤ) = -(((m + 1) * k : ℕ) : ℤ)
      push_cast; ring
    | negSucc k =>
      simp only [int_encode_negSucc, Nat.mul_add_mod_self_left, Nat.one_mod, ↓reduceIte,
        Int.natAbs_negSucc]
      change -((m + 1 : ℕ) : ℤ) * -((k + 1 : ℕ) : ℤ) = (((m + 1) * (k + 1) : ℕ) : ℤ)
      push_cast; ring

lemma primrec_int_mul : Primrec₂ (fun a b : ℤ => a * b) := by
  change Primrec (fun p : ℤ × ℤ => p.1 * p.2)
  have h : (fun p : ℤ × ℤ => p.1 * p.2) = fun p =>
      if Encodable.encode p.1 % 2 = Encodable.encode p.2 % 2 then
        ((p.1.natAbs * p.2.natAbs : ℕ) : ℤ)
      else
        -((p.1.natAbs * p.2.natAbs : ℕ) : ℤ) := by
    funext ⟨a, b⟩
    exact int_mul_eq_nat a b
  rw [h]
  have hprod : Primrec (fun p : ℤ × ℤ => ((p.1.natAbs * p.2.natAbs : ℕ) : ℤ)) :=
    primrec_int_ofNat.comp (Primrec.nat_mul.comp (primrec_int_natAbs.comp Primrec.fst)
      (primrec_int_natAbs.comp Primrec.snd))
  exact Primrec.ite
    (Primrec.eq.comp
      (Primrec.nat_mod.comp (Primrec.encode.comp Primrec.fst) (Primrec.const 2))
      (Primrec.nat_mod.comp (Primrec.encode.comp Primrec.snd) (Primrec.const 2)))
    hprod (primrec_int_neg.comp hprod)

lemma primrec_maxAbsList : Primrec maxAbsList := by
  unfold maxAbsList
  have hstep : Primrec₂ (fun (_ : List ℤ) (sb : ℕ × ℤ) => max sb.1 sb.2.natAbs) :=
    primrec_nat_max.comp (Primrec.fst.comp Primrec.snd)
      (primrec_int_natAbs.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldl Primrec.id (Primrec.const 0) hstep

lemma primrec_solBound : Primrec (fun p : ℕ × ℕ × ℕ => solBound p.1 p.2.1 p.2.2) := by
  unfold solBound
  have hn : Primrec (fun p : ℕ × ℕ × ℕ => p.1) := Primrec.fst
  have hM : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have hL : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have hnm : Primrec (fun p : ℕ × ℕ × ℕ => (p.1 * p.2.1) ^ p.1) :=
    primrec_nat_pow.comp (Primrec.nat_mul.comp hn hM) hn
  have h2n : Primrec (fun p : ℕ × ℕ × ℕ => 2 ^ p.1) :=
    primrec_nat_pow.comp (Primrec.const 2) hn
  have h8n : Primrec (fun p : ℕ × ℕ × ℕ => 8 ^ p.1) :=
    primrec_nat_pow.comp (Primrec.const 8) hn
  have hn2 : Primrec (fun p : ℕ × ℕ × ℕ => p.1 ^ 2) :=
    primrec_nat_pow.comp hn (Primrec.const 2)
  have hdmax : Primrec (fun p : ℕ × ℕ × ℕ =>
      (p.1 * p.2.1) ^ p.1 * (2 ^ p.1 * p.2.2 * (p.1 * p.2.1) ^ p.1) ^ p.1) :=
    Primrec.nat_mul.comp hnm
      (primrec_nat_pow.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp h2n hL) hnm) hn)
  have hc2 : Primrec (fun p : ℕ × ℕ × ℕ =>
      p.1 ^ 2 * ((p.1 * p.2.1) ^ p.1 * (2 ^ p.1 * p.2.2 * (p.1 * p.2.1) ^ p.1) ^ p.1) + 1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp hn2 hdmax) (Primrec.const 1)
  have hinvC1 : Primrec (fun p : ℕ × ℕ × ℕ =>
      2 * p.1 ^ 2 * 8 ^ p.1 * p.2.2 * (p.1 * p.2.1) ^ p.1) :=
    Primrec.nat_mul.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hn2) h8n) hL) hnm
  have hnMat := primrec_nat_pow.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hc2) (Primrec.const 1)) hn2
  have hbW := Primrec.nat_mul.comp hc2 hinvC1
  have hb0 := Primrec.nat_mul.comp hc2 hnm
  have hbX := Primrec.nat_mul.comp hL hinvC1
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4)
      (primrec_nat_pow.comp hM (Primrec.const 2))) hL)
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp hn hb0)
        (primrec_nat_pow.comp (Primrec.nat_mul.comp hn hbW) hnMat))
      hbX)

lemma primrec_decodeCoord : Primrec (fun p : ℕ × ℕ × ℕ => decodeCoord p.1 p.2.1 p.2.2) := by
  unfold decodeCoord
  have hB : Primrec (fun p : ℕ × ℕ × ℕ => p.1) := Primrec.fst
  have hcode : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have hi : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have hbase : Primrec (fun p : ℕ × ℕ × ℕ => 2 * p.1 + 1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hB) (Primrec.const 1)
  exact primrec_int_sub.comp
    (primrec_int_ofNat.comp
      (Primrec.nat_mod.comp (Primrec.nat_div.comp hcode (primrec_nat_pow.comp hbase hi)) hbase))
    (primrec_int_ofNat.comp hB)

set_option maxHeartbeats 2000000 in
lemma primrec_evalQCode : Primrec (fun p : (ℕ × List ℤ) × (ℕ × ℕ) => evalQCode p.1.1 p.1.2 p.2.1 p.2.2) := by
  unfold evalQCode
  have hstep2 : Primrec₂ (fun (q : ((ℕ × List ℤ) × (ℕ × ℕ)) × ℤ × ℕ) (sb : ℤ × ℕ) =>
      sb.1 + q.1.1.2.getD (q.2.2 * q.1.1.1 + sb.2) 0 *
        decodeCoord q.1.2.1 q.1.2.2 q.2.2 * decodeCoord q.1.2.1 q.1.2.2 sb.2) := by
    change Primrec (fun r : (((ℕ × List ℤ) × (ℕ × ℕ)) × ℤ × ℕ) × ℤ × ℕ =>
      r.2.1 + r.1.1.1.2.getD (r.1.2.2 * r.1.1.1.1 + r.2.2) 0 *
        decodeCoord r.1.1.2.1 r.1.1.2.2 r.1.2.2 * decodeCoord r.1.1.2.1 r.1.1.2.2 r.2.2)
    let R := (((ℕ × List ℤ) × (ℕ × ℕ)) × ℤ × ℕ) × ℤ × ℕ
    have hr1 : Primrec (fun r : R => r.1) := Primrec.fst
    have hr11 : Primrec (fun r : R => r.1.1) := Primrec.fst.comp hr1
    have hr111 : Primrec (fun r : R => r.1.1.1) := Primrec.fst.comp hr11
    have hr112 : Primrec (fun r : R => r.1.1.2) := Primrec.snd.comp hr11
    have hr12 : Primrec (fun r : R => r.1.2) := Primrec.snd.comp hr1
    have hr2 : Primrec (fun r : R => r.2) := Primrec.snd
    have hn : Primrec (fun r : R => r.1.1.1.1) := Primrec.fst.comp hr111
    have hl : Primrec (fun r : R => r.1.1.1.2) := Primrec.snd.comp hr111
    have hB : Primrec (fun r : R => r.1.1.2.1) := Primrec.fst.comp hr112
    have hcode : Primrec (fun r : R => r.1.1.2.2) := Primrec.snd.comp hr112
    have hi : Primrec (fun r : R => r.1.2.2) := Primrec.snd.comp hr12
    have hacc2 : Primrec (fun r : R => r.2.1) := Primrec.fst.comp hr2
    have hj : Primrec (fun r : R => r.2.2) := Primrec.snd.comp hr2
    have hget : Primrec (fun r : R => r.1.1.1.2.getD (r.1.2.2 * r.1.1.1.1 + r.2.2) 0) :=
      (Primrec.list_getD (0 : ℤ)).comp hl (Primrec.nat_add.comp (Primrec.nat_mul.comp hi hn) hj)
    have hxi : Primrec (fun r : R => decodeCoord r.1.1.2.1 r.1.1.2.2 r.1.2.2) :=
      primrec_decodeCoord.comp (hB.pair (hcode.pair hi))
    have hxj : Primrec (fun r : R => decodeCoord r.1.1.2.1 r.1.1.2.2 r.2.2) :=
      primrec_decodeCoord.comp (hB.pair (hcode.pair hj))
    exact primrec_int_add.comp hacc2 (primrec_int_mul.comp (primrec_int_mul.comp hget hxi) hxj)
  have hinner : Primrec (fun q : ((ℕ × List ℤ) × (ℕ × ℕ)) × ℤ × ℕ =>
      (List.range q.1.1.1).foldl (fun acc2 j =>
        acc2 + q.1.1.2.getD (q.2.2 * q.1.1.1 + j) 0 *
          decodeCoord q.1.2.1 q.1.2.2 q.2.2 * decodeCoord q.1.2.1 q.1.2.2 j) 0) := by
    have hq1 : Primrec (fun q : ((ℕ × List ℤ) × (ℕ × ℕ)) × ℤ × ℕ => q.1) := Primrec.fst
    have hq11 : Primrec (fun q : ((ℕ × List ℤ) × (ℕ × ℕ)) × ℤ × ℕ => q.1.1) := Primrec.fst.comp hq1
    have hqn : Primrec (fun q : ((ℕ × List ℤ) × (ℕ × ℕ)) × ℤ × ℕ => q.1.1.1) := Primrec.fst.comp hq11
    exact Primrec.list_foldl (Primrec.list_range.comp hqn) (Primrec.const (0 : ℤ)) hstep2
  have hstep1 : Primrec₂ (fun (p : (ℕ × List ℤ) × (ℕ × ℕ)) (sb : ℤ × ℕ) =>
      sb.1 + (List.range p.1.1).foldl (fun acc2 j =>
        acc2 + p.1.2.getD (sb.2 * p.1.1 + j) 0 *
          decodeCoord p.2.1 p.2.2 sb.2 * decodeCoord p.2.1 p.2.2 j) 0) := by
    have hq2 : Primrec (fun q : ((ℕ × List ℤ) × (ℕ × ℕ)) × ℤ × ℕ => q.2) := Primrec.snd
    have hacc1 : Primrec (fun q : ((ℕ × List ℤ) × (ℕ × ℕ)) × ℤ × ℕ => q.2.1) := Primrec.fst.comp hq2
    exact primrec_int_add.comp hacc1 hinner
  have hp1 : Primrec (fun p : (ℕ × List ℤ) × (ℕ × ℕ) => p.1) := Primrec.fst
  have hpn : Primrec (fun p : (ℕ × List ℤ) × (ℕ × ℕ) => p.1.1) := Primrec.fst.comp hp1
  exact Primrec.list_foldl (Primrec.list_range.comp hpn) (Primrec.const (0 : ℤ)) hstep1

def searchSolAux (p : (ℕ × List ℤ) × (ℕ × ℤ)) : Bool :=
  (List.range ((2 * p.2.1 + 1) ^ p.1.1)).foldl
    (fun acc code => acc || decide (evalQCode p.1.1 p.1.2 p.2.1 code = p.2.2)) false

set_option maxHeartbeats 2000000 in
lemma primrec_searchSolAux : Primrec searchSolAux := by
  unfold searchSolAux
  have hstep : Primrec₂ (fun (p : (ℕ × List ℤ) × (ℕ × ℤ)) (sb : Bool × ℕ) =>
      sb.1 || decide (evalQCode p.1.1 p.1.2 p.2.1 sb.2 = p.2.2)) := by
    change Primrec (fun q : ((ℕ × List ℤ) × (ℕ × ℤ)) × Bool × ℕ =>
      q.2.1 || decide (evalQCode q.1.1.1 q.1.1.2 q.1.2.1 q.2.2 = q.1.2.2))
    let Q := ((ℕ × List ℤ) × (ℕ × ℤ)) × Bool × ℕ
    have hq1 : Primrec (fun q : Q => q.1) := Primrec.fst
    have hq11 : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp hq1
    have hq12 : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp hq1
    have hq2 : Primrec (fun q : Q => q.2) := Primrec.snd
    have hB : Primrec (fun q : Q => q.1.2.1) := Primrec.fst.comp hq12
    have hlam : Primrec (fun q : Q => q.1.2.2) := Primrec.snd.comp hq12
    have hacc : Primrec (fun q : Q => q.2.1) := Primrec.fst.comp hq2
    have hcode : Primrec (fun q : Q => q.2.2) := Primrec.snd.comp hq2
    have heval : Primrec (fun q : Q => evalQCode q.1.1.1 q.1.1.2 q.1.2.1 q.2.2) :=
      primrec_evalQCode.comp (hq11.pair (hB.pair hcode))
    have hdec : Primrec (fun q : Q => decide (evalQCode q.1.1.1 q.1.1.2 q.1.2.1 q.2.2 = q.1.2.2)) := by
      have hite : Primrec (fun q : Q =>
          if evalQCode q.1.1.1 q.1.1.2 q.1.2.1 q.2.2 = q.1.2.2 then true else false) :=
        Primrec.ite (Primrec.eq.comp heval hlam) (Primrec.const true) (Primrec.const false)
      convert hite using 1
      ext q; simp
    exact Primrec.or.comp hacc hdec
  have hp1 : Primrec (fun p : (ℕ × List ℤ) × (ℕ × ℤ) => p.1) := Primrec.fst
  have hp2 : Primrec (fun p : (ℕ × List ℤ) × (ℕ × ℤ) => p.2) := Primrec.snd
  have hpn : Primrec (fun p : (ℕ × List ℤ) × (ℕ × ℤ) => p.1.1) := Primrec.fst.comp hp1
  have hpB : Primrec (fun p : (ℕ × List ℤ) × (ℕ × ℤ) => p.2.1) := Primrec.fst.comp hp2
  exact Primrec.list_foldl
    (Primrec.list_range.comp
      (primrec_nat_pow.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hpB) (Primrec.const 1))
        hpn))
    (Primrec.const false) hstep

lemma computable_searchSol : Computable searchSol := by
  apply Primrec.to_comp
  have hEq : searchSol = fun p : ℕ × List ℤ × ℤ =>
      searchSolAux ((p.1, p.2.1), (solBound p.1 (1 + maxAbsList p.2.1) p.2.2.natAbs, p.2.2)) := by
    funext ⟨n, l, lam⟩
    rfl
  rw [hEq]
  have hn : Primrec (fun p : ℕ × List ℤ × ℤ => p.1) := Primrec.fst
  have hp2 : Primrec (fun p : ℕ × List ℤ × ℤ => p.2) := Primrec.snd
  have hl : Primrec (fun p : ℕ × List ℤ × ℤ => p.2.1) := Primrec.fst.comp hp2
  have hlam : Primrec (fun p : ℕ × List ℤ × ℤ => p.2.2) := Primrec.snd.comp hp2
  have hB : Primrec (fun p : ℕ × List ℤ × ℤ =>
      solBound p.1 (1 + maxAbsList p.2.1) p.2.2.natAbs) :=
    primrec_solBound.comp
      (hn.pair
        ((Primrec.nat_add.comp (Primrec.const 1) (primrec_maxAbsList.comp hl)).pair
          (primrec_int_natAbs.comp hlam)))
  exact primrec_searchSolAux.comp ((hn.pair hl).pair (hB.pair hlam))

lemma list_foldl_add_eq_sum {n : ℕ} (f : ℕ → ℤ) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Fin.sum_univ_castSucc]
    rfl

lemma evalQCode_eq_qform (n : ℕ) (l : List ℤ) (B code : ℕ) :
    evalQCode n l B code = qform (gram n l) (fun i : Fin n => decodeCoord B code i) := by
  unfold evalQCode qform gram
  rw [list_foldl_add_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [list_foldl_add_eq_sum]

lemma foldl_or_eq_true {α : Type*} (L : List α) (p : α → Bool) (init : Bool) :
    L.foldl (fun acc a => acc || p a) init = true ↔ init = true ∨ ∃ a ∈ L, p a = true := by
  induction L generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨a, ha, hp⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, Or.inl rfl, h⟩
      · exact Or.inr ⟨a, Or.inr ha, hp⟩
    · rintro (h | ⟨a, rfl | ha, hp⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hp)
      · exact Or.inr ⟨a, ha, hp⟩

lemma encode_vec_exists {n B : ℕ} (x : Fin n → ℤ) (hx : ∀ i, (x i).natAbs ≤ B) :
    ∃ code < (2 * B + 1) ^ n, ∀ i : Fin n, decodeCoord B code i = x i := by
  let d : Fin n → ℕ := fun i => (x i + (B : ℤ)).toNat
  have hd_lt : ∀ i, d i < 2 * B + 1 := by
    intro i
    have h1 := hx i
    have h2 : -(B : ℤ) ≤ x i ∧ x i ≤ (B : ℤ) := by
      constructor <;> omega
    dsimp [d]; omega
  have hd_eq : ∀ i, ((d i : ℕ) : ℤ) - (B : ℤ) = x i := by
    intro i
    have h1 := hx i
    dsimp [d]; omega
  let base := 2 * B + 1
  have hbase : 0 < base := by omega
  let code : ℕ := ∑ i : Fin n, d i * base ^ (i : ℕ)
  have hcode_lt : code < base ^ n := by
    have hsum : ∀ m : ℕ, ∀ f : Fin m → ℕ, (∀ i, f i < base) →
        ∑ i : Fin m, f i * base ^ (i : ℕ) < base ^ m := by
      intro m
      induction m with
      | zero => intro f _; simp
      | succ k ih =>
        intro f hf
        rw [Fin.sum_univ_castSucc, pow_succ]
        have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
        have h2 := hf (Fin.last k)
        calc (∑ i : Fin k, f i.castSucc * base ^ (i : ℕ)) + f (Fin.last k) * base ^ k
            < base ^ k + f (Fin.last k) * base ^ k := Nat.add_lt_add_right h1 _
          _ = (1 + f (Fin.last k)) * base ^ k := by ring
          _ ≤ base * base ^ k := Nat.mul_le_mul_right _ (by omega)
          _ = base ^ k * base := mul_comm _ _
    exact hsum n d hd_lt
  refine ⟨code, hcode_lt, fun i => ?_⟩
  unfold decodeCoord
  have hdigit : (code / base ^ (i : ℕ)) % base = d i := by
    let lo := ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < i), d j * base ^ (j : ℕ)
    let hi := ∑ j ∈ Finset.univ.filter (fun j : Fin n => (i : ℕ) < j), d j * base ^ ((j : ℕ) - i - 1)
    have hlo_lt : lo < base ^ (i : ℕ) := by
      have hsum : ∀ m : ℕ, ∀ f : Fin m → ℕ, (∀ j, f j < base) →
          ∑ j : Fin m, f j * base ^ (j : ℕ) < base ^ m := by
        intro m
        induction m with
        | zero => intro f _; simp
        | succ k ih =>
          intro f hf
          rw [Fin.sum_univ_castSucc, pow_succ]
          have h1 := ih (fun j => f j.castSucc) (fun j => hf j.castSucc)
          have h2 := hf (Fin.last k)
          calc (∑ j : Fin k, f j.castSucc * base ^ (j : ℕ)) + f (Fin.last k) * base ^ k
              < base ^ k + f (Fin.last k) * base ^ k := Nat.add_lt_add_right h1 _
            _ = (1 + f (Fin.last k)) * base ^ k := by ring
            _ ≤ base * base ^ k := Nat.mul_le_mul_right _ (by omega)
            _ = base ^ k * base := mul_comm _ _
      have heq : lo = ∑ j : Fin (i : ℕ), d ⟨j, lt_trans j.2 i.2⟩ * base ^ (j : ℕ) := by
        dsimp [lo]
        symm
        refine Finset.sum_nbij (fun j : Fin (i : ℕ) => (⟨j.1, lt_trans j.2 i.2⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact j.2
        · intro j₁ _ j₂ _ h; ext; exact congrArg (fun x : Fin n => x.1) h
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.1, hj⟩, Finset.mem_coe.2 (Finset.mem_univ _), by ext; rfl⟩
        · intro j _; rfl
      rw [heq]
      exact hsum i (fun j => d ⟨j, lt_trans j.2 i.2⟩) (fun j => hd_lt _)
    have hdecomp : code = lo + (d i + hi * base) * base ^ (i : ℕ) := by
      have hpart : Finset.univ =
          (Finset.univ.filter (fun j : Fin n => (j : ℕ) < i)) ∪
          ({i} ∪ Finset.univ.filter (fun j : Fin n => (i : ℕ) < j)) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
          Finset.mem_singleton, true_and, true_iff]
        rcases lt_trichotomy (j : ℕ) (i : ℕ) with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr h)
      have hdisj1 : Disjoint (Finset.univ.filter (fun j : Fin n => (j : ℕ) < i))
          ({i} ∪ Finset.univ.filter (fun j : Fin n => (i : ℕ) < j)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton] at hj1 hj2
        rcases hj2 with rfl | hj2 <;> omega
      have hdisj2 : Disjoint ({i} : Finset (Fin n)) (Finset.univ.filter (fun j : Fin n => (i : ℕ) < j)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        subst hj1; omega
      dsimp [code]
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
      have hhi : ∑ j ∈ Finset.univ.filter (fun j : Fin n => (i : ℕ) < j), d j * base ^ (j : ℕ) =
          hi * base * base ^ (i : ℕ) := by
        dsimp [hi]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [mul_assoc, mul_assoc, mul_comm base (base ^ (i : ℕ)), ← pow_succ, ← pow_add]
        congr 2; omega
      rw [hhi]; ring
    rw [hdecomp, Nat.add_mul_div_right _ _ (pow_pos hbase _), Nat.div_eq_of_lt hlo_lt, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hd_lt i)]
  rw [hdigit, hd_eq i]

lemma searchSol_eq_true_iff (n : ℕ) (l : List ℤ) (lam : ℤ) :
    searchSol (n, l, lam) = true ↔
      ∃ x : Fin n → ℤ,
        (∀ i, (x i).natAbs ≤ solBound n (1 + maxAbsList l) lam.natAbs) ∧
        qform (gram n l) x = lam := by
  unfold searchSol
  simp only [foldl_or_eq_true, Bool.false_eq_true, false_or, List.mem_range, decide_eq_true_eq]
  set B := solBound n (1 + maxAbsList l) lam.natAbs
  constructor
  · rintro ⟨code, _, hq⟩
    rw [evalQCode_eq_qform] at hq
    refine ⟨fun i => decodeCoord B code i, fun i => ?_, hq⟩
    unfold decodeCoord
    dsimp only
    have hlt : (code / (2 * B + 1) ^ (i : ℕ)) % (2 * B + 1) < 2 * B + 1 :=
      Nat.mod_lt _ (by omega)
    omega
  · rintro ⟨x, hx, hq⟩
    obtain ⟨code, hcode, hdec⟩ := encode_vec_exists x hx
    refine ⟨code, hcode, ?_⟩
    rw [evalQCode_eq_qform]
    have hfun : (fun i : Fin n => decodeCoord B code i) = x := funext hdec
    rw [hfun, hq]

lemma maxAbsList_ge (l : List ℤ) (i : ℕ) : (l.getD i 0).natAbs ≤ maxAbsList l := by
  unfold maxAbsList
  have hfold : ∀ (L : List ℤ) (acc : ℕ), acc ≤ L.foldl (fun a z => max a z.natAbs) acc ∧
      ∀ z ∈ L, z.natAbs ≤ L.foldl (fun a z => max a z.natAbs) acc := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc x.natAbs)
      refine ⟨le_trans (le_max_left _ _) h1, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hmem
      · exact le_trans (le_max_right _ _) h1
      · exact h2 z hmem
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem l 0 hi]
    exact (hfold l 0).2 l[i] (List.getElem_mem hi)
  · rw [List.getD_eq_default l 0 (Nat.le_of_not_lt hi)]
    simp

/-! ### Section 2: Small cases (lam = 0, n = 1, n = 2 isotropic) -/

lemma qform_eq_dotProduct {n : ℕ} (G : Fin n → Fin n → ℤ) (x : Fin n → ℤ) :
    (qform G x : ℝ) =
      dotProduct (fun i => (x i : ℝ)) (Matrix.of (fun i j => (G i j : ℝ)) *ᵥ (fun i => (x i : ℝ))) := by
  simp only [qform, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma qform_zero {n : ℕ} (G : Fin n → Fin n → ℤ) : qform G 0 = 0 := by
  unfold qform
  simp

lemma bound_n_eq_one (G : Fin 1 → Fin 1 → ℤ) (hG : IsHyperbolicGram 1 G) (lam : ℤ)
    (x : Fin 1 → ℤ) (hx : qform G x = lam) :
    ∀ i : Fin 1, (x i).natAbs ≤ lam.natAbs := by
  obtain ⟨_, _, P, hP, hPG⟩ := hG
  have hG00 : G 0 0 ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun hPG 0) 0
    simp [Matrix.mul_apply, h0] at h00
  have hq : qform G x = G 0 0 * x 0 * x 0 := by
    unfold qform; simp
  rw [hq] at hx
  intro i
  fin_cases i
  have h1 : (G 0 0).natAbs * (x 0).natAbs * (x 0).natAbs = lam.natAbs := by
    rw [← hx, Int.natAbs_mul, Int.natAbs_mul]
  have hpos : 1 ≤ (G 0 0).natAbs := Int.natAbs_pos.2 hG00
  change (x 0).natAbs ≤ lam.natAbs
  have h1' : (G 0 0).natAbs * ((x 0).natAbs * (x 0).natAbs) = lam.natAbs := by
    rw [← mul_assoc]; exact h1
  have hsq : (x 0).natAbs ≤ (x 0).natAbs * (x 0).natAbs := Nat.le_mul_self _
  have h2 : (x 0).natAbs * (x 0).natAbs ≤ (G 0 0).natAbs * ((x 0).natAbs * (x 0).natAbs) :=
    Nat.le_mul_of_pos_left _ hpos
  linarith

lemma bound_n_eq_two_iso (G : Fin 2 → Fin 2 → ℤ) (hG : IsHyperbolicGram 2 G)
    (M : ℕ) (hM : ∀ i j, (G i j).natAbs ≤ M) (lam : ℤ) (hlam : lam ≠ 0)
    (hiso : ∃ v : Fin 2 → ℤ, v ≠ 0 ∧ qform G v = 0)
    (x : Fin 2 → ℤ) (hx : qform G x = lam) :
    ∀ i : Fin 2, (x i).natAbs ≤ 4 * M ^ 2 * lam.natAbs := by
  obtain ⟨_, hsym, P, hP, hPG⟩ := hG
  set a := G 0 0
  set b := G 0 1
  set c := G 1 1
  have hba : G 1 0 = b := hsym 1 0
  have hq : ∀ z : Fin 2 → ℤ, qform G z = a * z 0 ^ 2 + 2 * b * z 0 * z 1 + c * z 1 ^ 2 := by
    intro z
    unfold qform
    simp only [Fin.sum_univ_two, hba]
    ring
  have hdet_neg : a * c - b ^ 2 < 0 := by
    have hdet := congrArg Matrix.det hPG
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at hdet
    simp only [Fin.prod_univ_two, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, mul_one] at hdet
    have hdetG : (Matrix.of (fun i j : Fin 2 => (G i j : ℝ))).det = (a * c - b ^ 2 : ℝ) := by
      rw [Matrix.det_fin_two]
      simp [a, b, c, hba]; ring
    rw [hdetG] at hdet
    have hPdet : P.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det P).1 hP |>.ne_zero
    have hP2 : 0 < P.det ^ 2 := sq_pos_of_ne_zero hPdet
    have hreal : (a * c - b ^ 2 : ℝ) < 0 := by nlinarith
    exact_mod_cast hreal
  have hD_pos : 0 < b ^ 2 - a * c := by omega
  have hD_sq : ∃ d : ℕ, 1 ≤ d ∧ (d : ℤ) ^ 2 = b ^ 2 - a * c := by
    obtain ⟨v, hv0, hvq⟩ := hiso
    rw [hq] at hvq
    by_cases hv1 : v 1 = 0
    · have hv0' : v 0 ≠ 0 := by
        intro h0; apply hv0; ext i; fin_cases i <;> assumption
      have ha0 : a = 0 := by
        rw [hv1] at hvq; simp at hvq
        exact hvq.resolve_right hv0'
      refine ⟨b.natAbs, ?_, ?_⟩
      · have : b ≠ 0 := by intro hb0; rw [ha0, hb0] at hD_pos; simp at hD_pos
        exact Int.natAbs_pos.2 this
      · rw [ha0]; simp [Int.natAbs_sq]
    · have hsq : (a * v 0 + b * v 1) ^ 2 = (b ^ 2 - a * c) * (v 1) ^ 2 := by
        linear_combination a * hvq
      have hdvd : v 1 ∣ a * v 0 + b * v 1 := by
        have h1 : (v 1) ^ 2 ∣ (a * v 0 + b * v 1) ^ 2 := ⟨b ^ 2 - a * c, by linarith⟩
        exact (Int.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).1 h1
      obtain ⟨k, hk⟩ := hdvd
      have hk2 : k ^ 2 = b ^ 2 - a * c := by
        have : (v 1) ^ 2 * k ^ 2 = (v 1) ^ 2 * (b ^ 2 - a * c) := by
          calc (v 1) ^ 2 * k ^ 2 = (v 1 * k) ^ 2 := by ring
            _ = (a * v 0 + b * v 1) ^ 2 := by rw [← hk]
            _ = (v 1) ^ 2 * (b ^ 2 - a * c) := by rw [hsq]; ring
        exact mul_left_cancel₀ (pow_ne_zero 2 hv1) this
      refine ⟨k.natAbs, ?_, ?_⟩
      · have : k ≠ 0 := by nlinarith
        exact Int.natAbs_pos.2 this
      · rw [Int.natAbs_sq, hk2]
  obtain ⟨d, hd1, hd2⟩ := hD_sq
  have haM : a.natAbs ≤ M := hM 0 0
  have hbM : b.natAbs ≤ M := hM 0 1
  have hcM : c.natAbs ≤ M := hM 1 1
  have hdM : d ≤ 2 * M := by
    have : (d : ℤ) ^ 2 ≤ (2 * (M : ℤ)) ^ 2 := by
      rw [hd2]
      have h1 : b ^ 2 ≤ (M : ℤ) ^ 2 := by
        rw [← Int.natAbs_sq]; exact_mod_cast Nat.pow_le_pow_left hbM 2
      have h2 : -(a * c) ≤ (M : ℤ) ^ 2 := by
        have hnat : (a * c).natAbs ≤ M * M := by
          rw [Int.natAbs_mul]; exact Nat.mul_le_mul haM hcM
        have hz : ((a * c).natAbs : ℤ) ≤ (M : ℤ) ^ 2 := by
          rw [sq]; exact_mod_cast hnat
        have habs : -(a * c) ≤ |a * c| := neg_le_abs (a * c)
        rw [Int.abs_eq_natAbs] at habs
        linarith
      nlinarith
    nlinarith
  rw [hq] at hx
  by_cases ha0 : a = 0
  · rw [ha0] at hx hD_pos
    have hfac : x 1 * (2 * b * x 0 + c * x 1) = lam := by linarith
    have hx1_ne : x 1 ≠ 0 := by
      intro h0; rw [h0] at hfac; simp at hfac; exact hlam hfac.symm
    have hx1_le : (x 1).natAbs ≤ lam.natAbs := by
      have : (x 1).natAbs ∣ lam.natAbs := ⟨(2 * b * x 0 + c * x 1).natAbs, by
        rw [← hfac, Int.natAbs_mul]⟩
      exact Nat.le_of_dvd (Int.natAbs_pos.2 hlam) this
    have hb_ne : b ≠ 0 := by nlinarith
    have hb1 : 1 ≤ b.natAbs := Int.natAbs_pos.2 hb_ne
    have h2bx0 : (2 * b * x 0 + c * x 1).natAbs ≤ lam.natAbs := by
      have : (2 * b * x 0 + c * x 1).natAbs ∣ lam.natAbs := ⟨(x 1).natAbs, by
        rw [← hfac, Int.natAbs_mul, mul_comm]⟩
      exact Nat.le_of_dvd (Int.natAbs_pos.2 hlam) this
    have hx0_le : (x 0).natAbs ≤ (M + 1) * lam.natAbs := by
      have hcx1 : (c * x 1).natAbs ≤ M * lam.natAbs := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul hcM hx1_le
      have h2b : (2 * b * x 0).natAbs ≤ (2 * b * x 0 + c * x 1).natAbs + (c * x 1).natAbs := by
        have : 2 * b * x 0 = (2 * b * x 0 + c * x 1) - c * x 1 := by ring
        rw [this]; omega
      have hle1 : 2 * b.natAbs * (x 0).natAbs ≤ lam.natAbs + M * lam.natAbs := by
        have hmul : (2 * b * x 0).natAbs = 2 * b.natAbs * (x 0).natAbs := by
          simp [Int.natAbs_mul]
        omega
      have hle2 : (x 0).natAbs ≤ 2 * b.natAbs * (x 0).natAbs :=
        Nat.le_mul_of_pos_left _ (by omega)
      calc (x 0).natAbs ≤ lam.natAbs + M * lam.natAbs := le_trans hle2 hle1
        _ = (M + 1) * lam.natAbs := by ring
    intro i
    have hM1 : 1 ≤ M := le_trans hb1 hbM
    fin_cases i
    · calc (x 0).natAbs ≤ (M + 1) * lam.natAbs := hx0_le
        _ ≤ 4 * M ^ 2 * lam.natAbs := Nat.mul_le_mul_right _ (by nlinarith)
    · calc (x 1).natAbs ≤ lam.natAbs := hx1_le
        _ ≤ 4 * M ^ 2 * lam.natAbs := Nat.le_mul_of_pos_left _ (by nlinarith)
  · set u := a * x 0 + (b + d) * x 1
    set v := a * x 0 + (b - d) * x 1
    have huv : u * v = a * lam := by
      dsimp [u, v]
      have : (a * x 0 + (b + d) * x 1) * (a * x 0 + (b - d) * x 1) =
          a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2) +
          (b ^ 2 - a * c - (d : ℤ) ^ 2) * x 1 ^ 2 := by ring
      rw [this, hx, hd2]; ring
    have halam_ne : a * lam ≠ 0 := mul_ne_zero ha0 hlam
    have halam_le : (a * lam).natAbs ≤ M * lam.natAbs := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul_right _ haM
    have hu_le : u.natAbs ≤ M * lam.natAbs := by
      have : u.natAbs ∣ (a * lam).natAbs := ⟨v.natAbs, by rw [← huv, Int.natAbs_mul]⟩
      exact le_trans (Nat.le_of_dvd (Int.natAbs_pos.2 halam_ne) this) halam_le
    have hv_le : v.natAbs ≤ M * lam.natAbs := by
      have : v.natAbs ∣ (a * lam).natAbs := ⟨u.natAbs, by rw [← huv, Int.natAbs_mul, mul_comm]⟩
      exact le_trans (Nat.le_of_dvd (Int.natAbs_pos.2 halam_ne) this) halam_le
    have h2dx1 : 2 * (d : ℤ) * x 1 = u - v := by dsimp [u, v]; ring
    have hx1_le : (x 1).natAbs ≤ M * lam.natAbs := by
      have h1 : 2 * d * (x 1).natAbs = (u - v).natAbs := by
        rw [← h2dx1]; simp [Int.natAbs_mul]
      have h2 : (u - v).natAbs ≤ u.natAbs + v.natAbs := by omega
      have h3 : 2 * (x 1).natAbs ≤ 2 * d * (x 1).natAbs :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hax0 : a * x 0 = u - (b + d) * x 1 := by dsimp [u]; ring
    have ha1 : 1 ≤ a.natAbs := Int.natAbs_pos.2 ha0
    have hM1 : 1 ≤ M := le_trans ha1 haM
    have hx0_le : (x 0).natAbs ≤ 4 * M ^ 2 * lam.natAbs := by
      have h1 : a.natAbs * (x 0).natAbs = (u - (b + d) * x 1).natAbs := by
        rw [← hax0, Int.natAbs_mul]
      have hbd : (b + d).natAbs ≤ 3 * M := by omega
      have h2 : (u - (b + d) * x 1).natAbs ≤ u.natAbs + (b + d).natAbs * (x 1).natAbs := by
        have : ((b + d) * x 1).natAbs = (b + d).natAbs * (x 1).natAbs := Int.natAbs_mul _ _
        omega
      have h3 : (b + d).natAbs * (x 1).natAbs ≤ 3 * M * (M * lam.natAbs) :=
        Nat.mul_le_mul hbd hx1_le
      have hM_le : M ≤ M * M := Nat.le_mul_of_pos_right M hM1
      calc (x 0).natAbs ≤ a.natAbs * (x 0).natAbs := Nat.le_mul_of_pos_left _ ha1
        _ ≤ u.natAbs + (b + d).natAbs * (x 1).natAbs := by omega
        _ ≤ M * lam.natAbs + 3 * M * (M * lam.natAbs) := Nat.add_le_add hu_le h3
        _ ≤ M * M * lam.natAbs + 3 * M * (M * lam.natAbs) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hM_le) _
        _ = 4 * M ^ 2 * lam.natAbs := by ring
    intro i
    fin_cases i
    · exact hx0_le
    · calc (x 1).natAbs ≤ M * lam.natAbs := hx1_le
        _ ≤ 4 * M ^ 2 * lam.natAbs := Nat.mul_le_mul_right _ (by
          have : M ≤ M * M := Nat.le_mul_of_pos_right M hM1
          rw [sq]; omega)

/-! ### Section 3: Primitive vector extension and Korkine-Zolotarev reduction -/

lemma exists_unimodular_first_col :
    ∀ {n : ℕ} (v : Fin (n + 1) → ℤ),
      (∀ k : ℕ, 2 ≤ k → ¬ (∀ i, (k : ℤ) ∣ v i)) → v ≠ 0 →
      ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
        IsUnit U ∧ ∀ i, U i 0 = v i := by
  intro n
  induction n with
  | zero =>
    intro v hprim hv0
    have hv : v 0 = 1 ∨ v 0 = -1 := by
      by_contra h
      have hne : v 0 ≠ 0 := by
        intro h0; apply hv0; ext i; fin_cases i; exact h0
      have hge2 : 2 ≤ (v 0).natAbs := by omega
      apply hprim (v 0).natAbs hge2
      intro i; fin_cases i
      exact Int.natAbs_dvd_self
    refine ⟨Matrix.of (fun _ _ => v 0), ?_, fun i => by fin_cases i; rfl⟩
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
    change IsUnit (v 0)
    rcases hv with h1 | h1 <;> rw [h1]
    · exact isUnit_one
    · exact isUnit_one.neg
  | succ m ih =>
    intro v hprim hv0
    let tail : Fin (m + 1) → ℤ := fun i => v i.succ
    let g : ℕ := Finset.univ.gcd (fun i : Fin (m + 1) => (tail i).natAbs)
    by_cases hg0 : g = 0
    · have htail0 : ∀ i : Fin (m + 1), tail i = 0 := by
        intro i
        have : g ∣ (tail i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
        rw [hg0, zero_dvd_iff] at this
        exact Int.natAbs_eq_zero.1 this
      have hv0_unit : v 0 = 1 ∨ v 0 = -1 := by
        by_contra h
        have hne : v 0 ≠ 0 := by
          intro h0; apply hv0; ext i
          refine Fin.cases h0 (fun j => htail0 j) i
        have hge2 : 2 ≤ (v 0).natAbs := by omega
        apply hprim (v 0).natAbs hge2
        intro i
        refine Fin.cases Int.natAbs_dvd_self (fun j => ?_) i
        change ((v 0).natAbs : ℤ) ∣ tail j
        rw [htail0 j]; exact dvd_zero _
      let U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
        Matrix.diagonal (Fin.cons (v 0) (fun _ => 1))
      refine ⟨U, ?_, fun i => ?_⟩
      · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_const_one, mul_one]
        rcases hv0_unit with h1 | h1 <;> rw [h1]
        · exact isUnit_one
        · exact isUnit_one.neg
      · refine Fin.cases ?_ (fun j => ?_) i
        · simp [U]
        · simp [U, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j)]
          exact (htail0 j).symm
    · have hg_pos : 0 < g := Nat.pos_of_ne_zero hg0
      have hg_dvd : ∀ i : Fin (m + 1), (g : ℤ) ∣ tail i := by
        intro i
        have h1 : g ∣ (tail i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
        exact Int.natCast_dvd.2 h1
      let w : Fin (m + 1) → ℤ := fun i => tail i / (g : ℤ)
      have hw_mul : ∀ i, (g : ℤ) * w i = tail i := fun i => Int.mul_ediv_cancel' (hg_dvd i)
      have hw_ne : w ≠ 0 := by
        intro h0
        have htail0 : ∀ i, tail i = 0 := fun i => by rw [← hw_mul i, h0]; simp
        have : g = 0 := by
          dsimp [g]
          rw [Finset.gcd_eq_zero_iff]
          intro i _; simp [htail0 i]
        exact hg0 this
      have hw_prim : ∀ k : ℕ, 2 ≤ k → ¬ (∀ i, (k : ℤ) ∣ w i) := by
        intro k hk hkd
        have hk_dvd_tail : ∀ i, k * g ∣ (tail i).natAbs := by
          intro i
          obtain ⟨q, hq⟩ := hkd i
          have : tail i = ((k * g : ℕ) : ℤ) * q := by
            rw [← hw_mul i, hq]; push_cast; ring
          exact ⟨q.natAbs, by rw [this, Int.natAbs_mul, Int.natAbs_natCast]⟩
        have hkg_dvd_g : k * g ∣ g := Finset.dvd_gcd (fun i _ => hk_dvd_tail i)
        have : k * g ≤ g := Nat.le_of_dvd hg_pos hkg_dvd_g
        nlinarith
      obtain ⟨A, hA_unit, hA_col⟩ := ih w hw_prim hw_ne
      have hcop : Nat.Coprime (v 0).natAbs g := by
        by_contra hnc
        set k := Nat.gcd (v 0).natAbs g
        have hk2 : 2 ≤ k := by
          have hk0 : k ≠ 0 := Nat.gcd_ne_zero_right hg0
          have hk1 : k ≠ 1 := hnc
          omega
        apply hprim k hk2
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        · exact dvd_trans (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)) (hg_dvd j)
      have hbez : ∃ a b : ℤ, a * v 0 - b * (g : ℤ) = 1 := by
        have h1 : (Nat.gcd (v 0).natAbs g : ℤ) = 1 := by exact_mod_cast hcop
        have h2 := Int.gcd_eq_gcd_ab (v 0) (g : ℤ)
        have h3 : (Int.gcd (v 0) (g : ℤ) : ℤ) = 1 := by
          simp only [Int.gcd, Int.natAbs_natCast]
          exact h1
        rw [h3] at h2
        refine ⟨Int.gcdA (v 0) (g : ℤ), -Int.gcdB (v 0) (g : ℤ), ?_⟩
        linarith
      obtain ⟨a, b, hab⟩ := hbez
      let B1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
        Matrix.of (fun i j =>
          Fin.cases (Fin.cases 1 (fun _ => 0) j)
            (fun i' => Fin.cases 0 (fun j' => A i' j') j) i)
      let B2 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
        Matrix.of (fun i j =>
          if i = 0 ∧ j = 0 then v 0
          else if i = 0 ∧ j = 1 then b
          else if i = 1 ∧ j = 0 then (g : ℤ)
          else if i = 1 ∧ j = 1 then a
          else if i = j then 1 else 0)
      have hB1_det : B1.det = A.det := by
        rw [Matrix.det_succ_row_zero]
        rw [Finset.sum_eq_single (0 : Fin (m + 2))]
        · simp only [Fin.val_zero, pow_zero, one_mul]
          have h00 : B1 0 0 = 1 := rfl
          rw [h00, one_mul]; rfl
        · intro j _ hj
          have : B1 0 j = 0 := by
            obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj
            rfl
          simp [this]
        · intro h; exact absurd (Finset.mem_univ 0) h
      have hB2_det : B2.det = v 0 * a - b * (g : ℤ) := by
        have hdet2 : ∀ (k : ℕ) (x y z t : ℤ),
            (Matrix.of (fun i j : Fin (k + 2) =>
              if i = 0 ∧ j = 0 then x
              else if i = 0 ∧ j = 1 then y
              else if i = 1 ∧ j = 0 then z
              else if i = 1 ∧ j = 1 then t
              else if i = j then 1 else 0)).det = x * t - y * z := by
          intro k
          induction k with
          | zero =>
            intro x y z t
            rw [Matrix.det_fin_two]
            simp
          | succ r ihr =>
            intro x y z t
            rw [Matrix.det_succ_row _ (Fin.last (r + 2))]
            rw [Finset.sum_eq_single (Fin.last (r + 2))]
            · have hlast0 : Fin.last (r + 2) ≠ 0 := by
                intro h; have := congrArg Fin.val h; simp at this
              have hlast1 : Fin.last (r + 2) ≠ 1 := by
                intro h; have := congrArg Fin.val h; simp at this
              have hent : (Matrix.of (fun i j : Fin (r + 3) =>
                  if i = 0 ∧ j = 0 then x
                  else if i = 0 ∧ j = 1 then y
                  else if i = 1 ∧ j = 0 then z
                  else if i = 1 ∧ j = 1 then t
                  else if i = j then 1 else 0)) (Fin.last (r + 2)) (Fin.last (r + 2)) = 1 := by
                simp [hlast0, hlast1]
              rw [hent, mul_one, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
              have hsub : (Matrix.of (fun i j : Fin (r + 3) =>
                  if i = 0 ∧ j = 0 then x
                  else if i = 0 ∧ j = 1 then y
                  else if i = 1 ∧ j = 0 then z
                  else if i = 1 ∧ j = 1 then t
                  else if i = j then 1 else 0)).submatrix (Fin.last (r + 2)).succAbove
                  (Fin.last (r + 2)).succAbove =
                Matrix.of (fun i j : Fin (r + 2) =>
                  if i = 0 ∧ j = 0 then x
                  else if i = 0 ∧ j = 1 then y
                  else if i = 1 ∧ j = 0 then z
                  else if i = 1 ∧ j = 1 then t
                  else if i = j then 1 else 0) := by
                ext i j
                simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last]
                have h0 : i.castSucc = 0 ↔ i = 0 := by simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_zero]
                have h0' : j.castSucc = 0 ↔ j = 0 := by simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_zero]
                have h1 : i.castSucc = 1 ↔ i = 1 := by simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_one]
                have h1' : j.castSucc = 1 ↔ j = 1 := by simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_one]
                have heq : i.castSucc = j.castSucc ↔ i = j := by simp only [Fin.ext_iff, Fin.val_castSucc]
                simp only [h0, h0', h1, h1', heq]
              rw [hsub]
              exact ihr x y z t
            · intro j _ hj
              have hlast0 : Fin.last (r + 2) ≠ 0 := by
                intro h; have := congrArg Fin.val h; simp at this
              have hlast1 : Fin.last (r + 2) ≠ 1 := by
                intro h; have := congrArg Fin.val h; simp at this
              simp [hlast0, hlast1, hj.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
        exact hdet2 m (v 0) b (g : ℤ) a
      refine ⟨B1 * B2, ?_, fun i => ?_⟩
      · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, hB1_det, hB2_det]
        have h1 : v 0 * a - b * (g : ℤ) = 1 := by linarith
        rw [h1, mul_one]
        exact (Matrix.isUnit_iff_isUnit_det A).1 hA_unit
      · rw [Matrix.mul_apply]
        have hB2_col0 : ∀ k : Fin (m + 2), B2 k 0 = if k = 0 then v 0 else if k = 1 then (g : ℤ) else 0 := by
          intro k
          dsimp [B2]
          by_cases hk0 : k = 0
          · subst hk0; simp
          · by_cases hk1 : k = 1
            · subst hk1; simp
            · simp [hk0, hk1]
        simp_rw [hB2_col0]
        rw [Fin.sum_univ_succ]
        simp only [↓reduceIte]
        rw [Fin.sum_univ_succ]
        have h10 : (Fin.succ (0 : Fin (m + 1))) ≠ 0 := Fin.succ_ne_zero 0
        have h11 : (Fin.succ (0 : Fin (m + 1))) = (1 : Fin (m + 2)) := rfl
        have hrest : ∑ x : Fin m, B1 i (Fin.succ (Fin.succ x)) *
            (if Fin.succ (Fin.succ x) = (0 : Fin (m + 2)) then v 0
             else if Fin.succ (Fin.succ x) = (1 : Fin (m + 2)) then (g : ℤ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          have hne0 : Fin.succ (Fin.succ x) ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
          have hne1 : Fin.succ (Fin.succ x) ≠ (1 : Fin (m + 2)) := by
            intro h; have := congrArg Fin.val h; simp at this
          simp [hne0, hne1]
        rw [hrest, add_zero]
        simp only [h10, ↓reduceIte, h11]
        refine Fin.cases ?_ (fun i' => ?_) i
        · have hb00 : B1 0 0 = 1 := rfl
          have hb01 : B1 0 1 = 0 := rfl
          rw [hb00, hb01]; ring
        · have hbi0 : B1 i'.succ 0 = 0 := rfl
          have hbi1 : B1 i'.succ 1 = A i' 0 := rfl
          have h10' : (1 : Fin (m + 2)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
          rw [hbi0, hbi1, hA_col i', zero_mul, zero_add, if_neg h10', mul_comm, hw_mul i']

def IsPosDefReal {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  S.transpose = S ∧ ∀ x : Fin n → ℝ, x ≠ 0 → 0 < dotProduct x (S *ᵥ x)

lemma posDef_lower_bound {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsPosDefReal S) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x : Fin n → ℝ, μ * ∑ i, (x i) ^ 2 ≤ dotProduct x (S *ᵥ x) := by
  by_cases hn : n = 0
  · subst hn; exact ⟨1, one_pos, fun x => by simp [dotProduct]⟩
  · have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hHerm : S.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hS.1
    let μ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n => hHerm.eigenvalues i)
    have hμ_pos : 0 < μ := by
      rw [Finset.lt_inf'_iff]
      intro i _
      have hev := hHerm.eigenvalues_eq i
      simp only [RCLike.re_to_real, star_trivial] at hev
      rw [hev]
      apply hS.2
      intro h0
      have h1 := hHerm.eigenvectorBasis.orthonormal.1 i
      have h2 : ‖hHerm.eigenvectorBasis i‖ = 0 := by
        rw [EuclideanSpace.norm_eq]
        have : ∀ j, (hHerm.eigenvectorBasis i : Fin n → ℝ) j = 0 := congrFun h0
        simp [this]
      linarith
    refine ⟨μ, hμ_pos, fun x => ?_⟩
    let U : Matrix (Fin n) (Fin n) ℝ := hHerm.eigenvectorUnitary
    have hspec : S = U * Matrix.diagonal hHerm.eigenvalues * U.transpose := by
      have h := hHerm.spectral_theorem
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, U] using h
    have hUU : U.transpose * U = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff').1 hHerm.eigenvectorUnitary.2
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, U] using h
    have hUUt : U * U.transpose = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff).1 hHerm.eigenvectorUnitary.2
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, U] using h
    let y := U.transpose *ᵥ x
    have hquad : dotProduct x (S *ᵥ x) = ∑ i, hHerm.eigenvalues i * (y i) ^ 2 := by
      conv_lhs => rw [hspec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hxt : x ᵥ* U = y := by
        rw [← Matrix.mulVec_transpose]
      rw [hxt]
      unfold dotProduct
      simp only [Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hnorm : ∑ i, (y i) ^ 2 = ∑ i, (x i) ^ 2 := by
      have : dotProduct y y = dotProduct x x := by
        dsimp [y]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
      simpa [dotProduct, sq] using this
    rw [hquad, ← hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle : μ ≤ hHerm.eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

lemma exists_shortest_int_vec {n : ℕ} {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsPosDefReal S) :
    ∃ v : Fin (n + 1) → ℤ, v ≠ 0 ∧
      ∀ w : Fin (n + 1) → ℤ, w ≠ 0 →
        dotProduct (fun i => (v i : ℝ)) (S *ᵥ (fun i => (v i : ℝ))) ≤
        dotProduct (fun i => (w i : ℝ)) (S *ᵥ (fun i => (w i : ℝ))) := by
  obtain ⟨μ, hμ, hlow⟩ := posDef_lower_bound hS
  let e0 : Fin (n + 1) → ℤ := fun i => if i = 0 then 1 else 0
  let R : ℝ := dotProduct (fun i => (e0 i : ℝ)) (S *ᵥ (fun i => (e0 i : ℝ)))
  let B : ℕ := Nat.ceil (Real.sqrt (R / μ)) + 1
  let box : Finset (Fin (n + 1) → ℤ) :=
    (Fintype.piFinset (fun _ : Fin (n + 1) => Finset.Icc (-(B : ℤ)) (B : ℤ))).filter (fun v => v ≠ 0)
  have he0_mem : e0 ∈ box := by
    simp only [box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun i => ?_, ?_⟩
    · dsimp [e0]; split_ifs <;> omega
    · intro h0; have := congrFun h0 0; simp [e0] at this
  obtain ⟨v, hv_mem, hv_min⟩ := Finset.exists_min_image box
    (fun v => dotProduct (fun i => (v i : ℝ)) (S *ᵥ (fun i => (v i : ℝ)))) ⟨e0, he0_mem⟩
  have hv_ne : v ≠ 0 := (Finset.mem_filter.1 hv_mem).2
  refine ⟨v, hv_ne, fun w hw => ?_⟩
  by_cases hw_mem : w ∈ box
  · exact hv_min w hw_mem
  · have hleR : dotProduct (fun i => (v i : ℝ)) (S *ᵥ (fun i => (v i : ℝ))) ≤ R := hv_min e0 he0_mem
    have hgtB : ∃ i, (B : ℤ) < (w i).natAbs := by
      by_contra hall
      push Not at hall
      apply hw_mem
      simp only [box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun i => ?_, hw⟩
      have := hall i; omega
    obtain ⟨i0, hi0⟩ := hgtB
    have hR0 : 0 ≤ R := le_of_lt (hS.2 _ (by
      intro h0; have := congrFun h0 0; simp [e0] at this))
    have hB_ge : Real.sqrt (R / μ) ≤ (B : ℝ) := by
      have : Real.sqrt (R / μ) ≤ (Nat.ceil (Real.sqrt (R / μ)) : ℝ) := Nat.le_ceil _
      have : (Nat.ceil (Real.sqrt (R / μ)) : ℝ) ≤ (B : ℝ) := by dsimp [B]; push_cast; linarith
      linarith
    have hwi_gt : (B : ℝ) < |(w i0 : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast hi0
    have hsq : R / μ < (w i0 : ℝ) ^ 2 := by
      have h1 : Real.sqrt (R / μ) < |(w i0 : ℝ)| := lt_of_le_of_lt hB_ge hwi_gt
      have h2 : (Real.sqrt (R / μ)) ^ 2 < |(w i0 : ℝ)| ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg (R / μ)]) h1
      rw [Real.sq_sqrt (div_nonneg hR0 (le_of_lt hμ)), sq_abs] at h2
      exact h2
    have hsum : (w i0 : ℝ) ^ 2 ≤ ∑ i, (w i : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin (n + 1) => (w i : ℝ) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i0)
    have hRw : R < dotProduct (fun i => (w i : ℝ)) (S *ᵥ (fun i => (w i : ℝ))) := by
      have h1 : R < μ * (w i0 : ℝ) ^ 2 := (div_lt_iff₀' hμ).1 hsq
      have h2 : μ * (w i0 : ℝ) ^ 2 ≤ μ * ∑ i, (w i : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (le_of_lt hμ)
      linarith [hlow (fun i => (w i : ℝ))]
    linarith

lemma kz_reduction :
    ∀ {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ), IsPosDefReal S →
      ∃ (U : Matrix (Fin n) (Fin n) ℤ) (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
        IsUnit U ∧
        (∀ i, L i i = 1) ∧
        (∀ i j : Fin n, (j : ℕ) < (i : ℕ) → L i j = 0) ∧
        (∀ i j : Fin n, (i : ℕ) < (j : ℕ) → |L i j| ≤ 1 / 2) ∧
        (∀ i, 0 < d i) ∧
        (∀ (i : Fin n) (h : (i : ℕ) + 1 < n), (3 / 4 : ℝ) * d i ≤ d ⟨(i : ℕ) + 1, h⟩) ∧
        (∀ (h0 : 0 < n) (v : Fin n → ℤ), v ≠ 0 →
          d ⟨0, h0⟩ ≤ dotProduct (fun i => (v i : ℝ)) (S *ᵥ (fun i => (v i : ℝ)))) ∧
        (U.map (Int.cast : ℤ → ℝ)).transpose * S * U.map (Int.cast : ℤ → ℝ) =
          L.transpose * Matrix.diagonal d * L := by
  intro n
  induction n with
  | zero =>
    intro S _
    refine ⟨1, 1, Fin.elim0, isUnit_one, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun h0 => absurd h0 (lt_irrefl 0), ?_⟩
    ext i; exact i.elim0
  | succ m ih =>
    intro S hS
    obtain ⟨v0, hv0_ne, hv0_min⟩ := exists_shortest_int_vec hS
    have hv0_prim : ∀ k : ℕ, 2 ≤ k → ¬ (∀ i, (k : ℤ) ∣ v0 i) := by
      intro k hk hkd
      let w : Fin (m + 1) → ℤ := fun i => v0 i / (k : ℤ)
      have hw_mul : ∀ i, (k : ℤ) * w i = v0 i := fun i => Int.mul_ediv_cancel' (hkd i)
      have hw_ne : w ≠ 0 := by
        intro h0; apply hv0_ne; ext i; rw [← hw_mul i, h0]; simp
      have hq : dotProduct (fun i => (v0 i : ℝ)) (S *ᵥ (fun i => (v0 i : ℝ))) =
          (k : ℝ) ^ 2 * dotProduct (fun i => (w i : ℝ)) (S *ᵥ (fun i => (w i : ℝ))) := by
        have hv_eq : (fun i => (v0 i : ℝ)) = (k : ℝ) • (fun i => (w i : ℝ)) := by
          ext i; simp only [Pi.smul_apply, smul_eq_mul]; exact_mod_cast (hw_mul i).symm
        rw [hv_eq, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      have hw_pos : 0 < dotProduct (fun i => (w i : ℝ)) (S *ᵥ (fun i => (w i : ℝ))) := by
        apply hS.2
        intro h0; apply hw_ne; ext i; exact Int.cast_eq_zero.1 (congrFun h0 i)
      have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      have hmin := hv0_min w hw_ne
      nlinarith
    obtain ⟨U1, hU1_unit, hU1_col⟩ := exists_unimodular_first_col v0 hv0_prim hv0_ne
    let U1R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := U1.map Int.cast
    let S1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := U1R.transpose * S * U1R
    have hU1R_unit : IsUnit U1R := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hdet : U1R.det = (U1.det : ℝ) := ((Int.castRingHom ℝ).map_det U1).symm
      rw [hdet]
      have h1 := (Matrix.isUnit_iff_isUnit_det U1).1 hU1_unit
      exact isUnit_iff_ne_zero.2 (by exact_mod_cast h1.ne_zero)
    have hS1_pd : IsPosDefReal S1 := by
      refine ⟨?_, fun x hx => ?_⟩
      · dsimp [S1]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS.1, Matrix.mul_assoc]
      · dsimp [S1]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        apply hS.2
        intro h0
        apply hx
        obtain ⟨u, hu⟩ := hU1R_unit
        have : u⁻¹.1 *ᵥ (U1R *ᵥ x) = 0 := by rw [h0, Matrix.mulVec_zero]
        rw [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec] at this
        exact this
    let d0 : ℝ := S1 0 0
    have hd0_eq : d0 = dotProduct (fun i => (v0 i : ℝ)) (S *ᵥ (fun i => (v0 i : ℝ))) := by
      let e0 : Fin (m + 1) → ℝ := fun i => if i = 0 then 1 else 0
      have he0 : d0 = dotProduct e0 (S1 *ᵥ e0) := by
        simp [d0, dotProduct, Matrix.mulVec, e0]
      rw [he0]
      dsimp [S1]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have hU1e0 : U1R *ᵥ e0 = fun i => (v0 i : ℝ) := by
        ext i
        simp [Matrix.mulVec, dotProduct, e0, U1R, hU1_col]
      rw [hU1e0]
    have hd0_pos : 0 < d0 := by
      rw [hd0_eq]
      apply hS.2
      intro h0; apply hv0_ne; ext i; exact Int.cast_eq_zero.1 (congrFun h0 i)
    let b : Fin m → ℝ := fun j => S1 0 j.succ
    let Sschur : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of (fun i j => S1 i.succ j.succ - b i * b j / d0)
    have hSschur_pd : IsPosDefReal Sschur := by
      refine ⟨?_, fun z hz => ?_⟩
      · ext i j
        have hsym := congrFun (congrFun hS1_pd.1 i.succ) j.succ
        simp only [Matrix.transpose_apply, Matrix.of_apply, Sschur] at hsym ⊢
        rw [hsym]; ring
      · let t : ℝ := -(∑ j : Fin m, b j * z j) / d0
        let y : Fin (m + 1) → ℝ := Fin.cons t z
        have hy_ne : y ≠ 0 := by
          intro h0; apply hz; ext j; exact congrFun h0 j.succ
        have hy_pos : 0 < dotProduct y (S1 *ᵥ y) := hS1_pd.2 y hy_ne
        have heq : dotProduct z (Sschur *ᵥ z) = dotProduct y (S1 *ᵥ y) := by
          have hsym_b : ∀ i : Fin m, S1 i.succ 0 = b i := fun i => by
            have := congrFun (congrFun hS1_pd.1 0) i.succ
            simpa [Matrix.transpose_apply, b] using this
          simp only [dotProduct, Matrix.mulVec]
          rw [Fin.sum_univ_succ]
          simp only [y, Fin.cons_zero, Fin.cons_succ]
          have hrow0 : ∑ j : Fin (m + 1), S1 0 j * (Fin.cons t z : Fin (m + 1) → ℝ) j = d0 * t + ∑ j : Fin m, b j * z j := by
            rw [Fin.sum_univ_succ]; rfl
          have hrow0_zero : d0 * t + ∑ j : Fin m, b j * z j = 0 := by
            dsimp [t]; field_simp [ne_of_gt hd0_pos]; ring
          rw [hrow0, hrow0_zero, mul_zero, zero_add]
          have hrows : ∀ i : Fin m,
              ∑ j : Fin (m + 1), S1 i.succ j * (Fin.cons t z : Fin (m + 1) → ℝ) j =
              b i * t + ∑ j : Fin m, S1 i.succ j.succ * z j := by
            intro i
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, hsym_b]
          simp only [hrows, Sschur, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, mul_sub,
            mul_add, Finset.sum_add_distrib]
          have hsub : ∑ i : Fin m, z i * ∑ j : Fin m, b i * b j / d0 * z j =
              -(∑ i : Fin m, z i * (b i * t)) := by
            dsimp [t]
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [neg_div, mul_neg, mul_neg, neg_neg, mul_div_assoc', ← mul_div_assoc, Finset.mul_sum,
              Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hsub]; ring
        rw [heq]; exact hy_pos
    obtain ⟨U2, L2, d2, hU2_unit, hL2_diag, hL2_low, hL2_up, hd2_pos, hd2_step, hd2_min, hSschur_eq⟩ :=
      ih Sschur hSschur_pd
    let U2R : Matrix (Fin m) (Fin m) ℝ := U2.map Int.cast
    let r : Fin m → ℝ := (1 / d0) • (U2R.transpose *ᵥ b)
    let k : Fin m → ℤ := fun j => round (r j)
    let r' : Fin m → ℝ := fun j => r j - (k j : ℝ)
    have hr'_le : ∀ j, |r' j| ≤ 1 / 2 := fun j => by
      dsimp [r', k]
      have := abs_sub_round (r j)
      linarith
    let U2hat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
      Matrix.of (fun i j =>
        Fin.cases (Fin.cases 1 (fun _ => 0) j)
          (fun i' => Fin.cases 0 (fun j' => U2 i' j') j) i)
    let U3 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
      Matrix.of (fun i j =>
        Fin.cases (Fin.cases 1 (fun j' => -k j') j)
          (fun i' => Fin.cases 0 (fun j' => if i' = j' then 1 else 0) j) i)
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := U1 * U2hat * U3
    let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of (fun i j =>
        Fin.cases (Fin.cases 1 (fun j' => r' j') j)
          (fun i' => Fin.cases 0 (fun j' => L2 i' j') j) i)
    let d : Fin (m + 1) → ℝ := Fin.cons d0 d2
    have hU2hat_unit : IsUnit U2hat := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hdet : U2hat.det = U2.det := by
        rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp only [Fin.val_zero, pow_zero, one_mul]
          have h00 : U2hat 0 0 = 1 := rfl
          rw [h00, one_mul]; rfl
        · intro j _ hj
          obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj
          have : U2hat 0 j'.succ = 0 := rfl
          simp [this]
        · intro h; exact absurd (Finset.mem_univ 0) h
      rw [hdet]
      exact (Matrix.isUnit_iff_isUnit_det U2).1 hU2_unit
    have hU3_unit : IsUnit U3 := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hdet : U3.det = 1 := by
        rw [Matrix.det_of_isUpperTriangular]
        · rw [Fin.prod_univ_succ]
          have h00 : U3 0 0 = 1 := rfl
          have hss : ∀ i : Fin m, U3 i.succ i.succ = 1 := fun i => by simp [U3]
          simp [h00, hss]
        · intro i j hij
          refine Fin.cases (fun h => ?_) (fun i' h => ?_) i hij
          · exact absurd h (Nat.not_lt_zero _)
          · refine Fin.cases (fun _ => rfl) (fun j' h' => ?_) j h
            have hne : i' ≠ j' := by
              intro heq; subst heq; exact lt_irrefl _ h'
            simp [U3, hne]
      rw [hdet]; exact isUnit_one
    have hU_unit : IsUnit U := (hU1_unit.mul hU2hat_unit).mul hU3_unit
    have hfact : (U.map (Int.cast : ℤ → ℝ)).transpose * S * U.map (Int.cast : ℤ → ℝ) =
        L.transpose * Matrix.diagonal d * L := by
      let U2hatR : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := U2hat.map Int.cast
      let U3R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := U3.map Int.cast
      have hUmap : U.map (Int.cast : ℤ → ℝ) = U1R * U2hatR * U3R := by
        ext i j
        simp only [U, U1R, U2hatR, U3R, Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
      rw [hUmap]
      have hLHS : (U1R * U2hatR * U3R).transpose * S * (U1R * U2hatR * U3R) =
          U3R.transpose * (U2hatR.transpose * S1 * U2hatR) * U3R := by
        dsimp [S1]
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hLHS]
      have hmid : U2hatR.transpose * S1 * U2hatR =
          Matrix.of (fun i j =>
            Fin.cases (Fin.cases d0 (fun j' => d0 * r j') j)
              (fun i' => Fin.cases (d0 * r i')
                (fun j' => (L2.transpose * Matrix.diagonal d2 * L2) i' j' + d0 * r i' * r j') j) i) := by
        have hsym_b : ∀ i : Fin m, S1 i.succ 0 = b i := fun i => by
          have := congrFun (congrFun hS1_pd.1 0) i.succ
          simpa [Matrix.transpose_apply, b] using this
        have hU2hatR_00 : U2hatR 0 0 = 1 := by simp [U2hatR, U2hat]
        have hU2hatR_0s : ∀ j : Fin m, U2hatR 0 j.succ = 0 := fun j => by simp [U2hatR, U2hat]
        have hU2hatR_s0 : ∀ i : Fin m, U2hatR i.succ 0 = 0 := fun i => by simp [U2hatR, U2hat]
        have hU2hatR_ss : ∀ i j : Fin m, U2hatR i.succ j.succ = U2R i j := fun i j => by
          simp [U2hatR, U2hat, U2R]
        ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simp [Fin.sum_univ_succ, hU2hatR_00, hU2hatR_s0, d0]
          · simp only [Fin.sum_univ_succ, hU2hatR_00, hU2hatR_0s, hU2hatR_s0, hU2hatR_ss,
              zero_mul, mul_zero, zero_add, one_mul]
            have hr_eq : d0 * r j' = ∑ x : Fin m, b x * U2R x j' := by
              dsimp [r, Matrix.mulVec, dotProduct]
              rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hd0_pos), one_mul]
              refine Finset.sum_congr rfl fun x _ => by simp [Matrix.transpose_apply, mul_comm]
            simpa [b] using hr_eq.symm
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simp only [Fin.sum_univ_succ, hU2hatR_00, hU2hatR_0s, hU2hatR_s0, hU2hatR_ss,
              zero_mul, mul_zero, zero_add, mul_one]
            have hr_eq : d0 * r i' = ∑ x : Fin m, U2R x i' * b x := by
              dsimp [r, Matrix.mulVec, dotProduct]
              rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hd0_pos), one_mul]
            simpa [hsym_b] using hr_eq.symm
          · simp only [Fin.sum_univ_succ, hU2hatR_0s, hU2hatR_ss, zero_mul, mul_zero, zero_add]
            change ∑ x, (∑ y, U2R y i' * S1 y.succ x.succ) * U2R x j' =
              (L2.transpose * Matrix.diagonal d2 * L2) i' j' + d0 * r i' * r j'
            rw [← hSschur_eq]
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Sschur, Matrix.of_apply]
            have hr_i : d0 * r i' = ∑ x : Fin m, U2R x i' * b x := by
              dsimp [r, Matrix.mulVec, dotProduct]
              rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hd0_pos), one_mul]
            have hr_j : d0 * r j' = ∑ y : Fin m, b y * U2R y j' := by
              dsimp [r, Matrix.mulVec, dotProduct]
              rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hd0_pos), one_mul]
              refine Finset.sum_congr rfl fun y _ => by simp [Matrix.transpose_apply, mul_comm]
            have hprod : d0 * r i' * r j' =
                ∑ x : Fin m, (∑ y : Fin m, U2R y i' * (b y * b x / d0)) * U2R x j' := by
              have h1 : d0 * r i' * r j' = (d0 * r i') * (d0 * r j') / d0 := by
                field_simp [ne_of_gt hd0_pos]
              rw [h1, hr_i, hr_j]
              rw [Finset.sum_mul]
              have hcomm : (∑ y : Fin m, ∑ x : Fin m, U2R y i' * b y * (b x * U2R x j')) / d0 =
                  ∑ x : Fin m, (∑ y : Fin m, U2R y i' * (b y * b x / d0)) * U2R x j' := by
                rw [Finset.sum_comm, Finset.sum_div]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.sum_div, Finset.sum_mul]
                refine Finset.sum_congr rfl fun y _ => by ring
              rw [← hcomm]
              congr 1
              refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
            rw [hprod]
            simp_rw [mul_sub, Finset.sum_sub_distrib, sub_mul, Finset.sum_sub_distrib]
            ring
      rw [hmid]
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [Fin.sum_univ_succ, U3R, U3, L, d]
      · simp [Fin.sum_univ_succ, U3R, U3, L, d, r']; ring
      · simp [Fin.sum_univ_succ, U3R, U3, L, d, r']; ring
      · simp [Fin.sum_univ_succ, U3R, U3, L, d, r', Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]; ring
    refine ⟨U, L, d, hU_unit, ?_, ?_, ?_, ?_, ?_, ?_, hfact⟩
    · intro i
      refine Fin.cases rfl (fun i' => hL2_diag i') i
    · intro i j hij
      refine Fin.cases (fun h => absurd h (Nat.not_lt_zero _)) (fun i' h => ?_) i hij
      refine Fin.cases (fun _ => rfl) (fun j' h' => hL2_low i' j' (Nat.lt_of_succ_lt_succ h')) j h
    · intro i j hij
      refine Fin.cases (fun h => ?_) (fun i' h => ?_) i hij
      · refine Fin.cases (fun h' => absurd h' (lt_irrefl 0)) (fun j' _ => hr'_le j') j h
      · refine Fin.cases (fun h' => absurd h' (Nat.not_lt_zero _))
          (fun j' h' => hL2_up i' j' (Nat.lt_of_succ_lt_succ h')) j h
    · intro i
      refine Fin.cases hd0_pos (fun i' => hd2_pos i') i
    · intro i hi
      refine Fin.cases (fun h => ?_) (fun i' h => ?_) i hi
      · have hm0 : 0 < m := Nat.lt_of_succ_lt_succ h
        have hstep0 : (3 / 4 : ℝ) * d0 ≤ d2 ⟨0, hm0⟩ := by
          let e1 : Fin (m + 1) → ℤ := fun j => if j = ⟨1, h⟩ then 1 else 0
          let w1 : Fin (m + 1) → ℤ := U *ᵥ e1
          have hw1_ne : w1 ≠ 0 := by
            intro h0
            obtain ⟨u, hu⟩ := hU_unit
            have : u⁻¹.1 *ᵥ (U *ᵥ e1) = 0 := by change u⁻¹.1 *ᵥ w1 = 0; rw [h0, Matrix.mulVec_zero]
            rw [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec] at this
            have := congrFun this ⟨1, h⟩
            simp [e1] at this
          have hmin1 := hv0_min w1 hw1_ne
          rw [← hd0_eq] at hmin1
          have hw1_val : dotProduct (fun i => (w1 i : ℝ)) (S *ᵥ (fun i => (w1 i : ℝ))) =
              d0 * (r' ⟨0, hm0⟩) ^ 2 + d2 ⟨0, hm0⟩ := by
            have hw1R : (fun i => (w1 i : ℝ)) = (U.map Int.cast) *ᵥ (fun j => (e1 j : ℝ)) := by
              ext i; simp [w1, Matrix.mulVec, dotProduct]
            have hconj : dotProduct (fun i => (w1 i : ℝ)) (S *ᵥ (fun i => (w1 i : ℝ))) =
                dotProduct (fun j => (e1 j : ℝ)) (((U.map Int.cast).transpose * S * U.map Int.cast) *ᵥ (fun j => (e1 j : ℝ))) := by
              rw [hw1R]; symm
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
            rw [hconj, hfact]
            let e1R : Fin (m + 1) → ℝ := fun j => (e1 j : ℝ)
            have hLe1 : L *ᵥ e1R = Fin.cons (r' ⟨0, hm0⟩) (fun j => if j = ⟨0, hm0⟩ then 1 else 0) := by
              ext j
              simp only [Matrix.mulVec, dotProduct, e1R, e1, Int.cast_ite, Int.cast_one, Int.cast_zero,
                mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              refine Fin.cases ?_ (fun j' => ?_) j
              · rfl
              · simp only [Fin.cons_succ]
                change L2 j' ⟨0, hm0⟩ = if j' = ⟨0, hm0⟩ then 1 else 0
                by_cases hj0 : j' = ⟨0, hm0⟩
                · subst hj0; simp [hL2_diag]
                · rw [if_neg hj0]
                  exact hL2_low j' ⟨0, hm0⟩ (Nat.pos_of_ne_zero (fun h0 => hj0 (Fin.ext h0)))
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
              Matrix.vecMul_transpose, hLe1]
            unfold dotProduct
            simp only [Matrix.mulVec_diagonal]
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, d]
            rw [Finset.sum_eq_single (⟨0, hm0⟩ : Fin m)]
            · simp; ring
            · intro j _ hj; simp [hj]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [hw1_val] at hmin1
          have hr2 : (r' ⟨0, hm0⟩) ^ 2 ≤ 1 / 4 := by
            have h1 := hr'_le ⟨0, hm0⟩
            have h2 := sq_le_sq' (by linarith [abs_nonneg (r' ⟨0, hm0⟩)]) h1
            nlinarith [abs_nonneg (r' ⟨0, hm0⟩), sq_abs (r' ⟨0, hm0⟩)]
          nlinarith
        exact hstep0
      · exact hd2_step i' (Nat.lt_of_succ_lt_succ h)
    · intro _ v hv
      simpa [d, hd0_eq] using hv0_min v hv

lemma kz_quadratic_bounds {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    {dmin dmax : ℝ} (hdmin : 0 < dmin)
    (hL_diag : ∀ i, L i i = 1)
    (hL_low : ∀ i j : Fin n, (j : ℕ) < (i : ℕ) → L i j = 0)
    (hL_up : ∀ i j : Fin n, (i : ℕ) < (j : ℕ) → |L i j| ≤ 1 / 2)
    (hd_lo : ∀ i, dmin ≤ d i)
    (hd_hi : ∀ i, d i ≤ dmax)
    (z : Fin n → ℝ) :
    (dmin / ((n : ℝ) ^ 2 * (4 : ℝ) ^ n)) * (∑ i, (z i) ^ 2) ≤
      dotProduct z ((L.transpose * Matrix.diagonal d * L) *ᵥ z) ∧
    dotProduct z ((L.transpose * Matrix.diagonal d * L) *ᵥ z) ≤
      ((n : ℝ) ^ 2 * dmax) * (∑ i, (z i) ^ 2) := by
  let y := L *ᵥ z
  have hquad : dotProduct z ((L.transpose * Matrix.diagonal d * L) *ᵥ z) =
      ∑ i, d i * (y i) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    unfold dotProduct
    simp only [Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hquad]
  have hcs : ∀ u : Fin n → ℝ, (∑ i, |u i|) ^ 2 ≤ (n : ℝ) * ∑ i, (u i) ^ 2 := by
    intro u
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun i => |u i|)
    simpa [sq_abs] using h1
  constructor
  · have hback : ∀ m : ℕ, ∀ i : Fin n, n - 1 - (i : ℕ) = m →
        |z i| ≤ (2 : ℝ) ^ m * ∑ l, |y l| := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro i hi
        have hyi : y i = z i + ∑ j ∈ Finset.univ.filter (fun j : Fin n => (i : ℕ) < j), L i j * z j := by
          dsimp [y, Matrix.mulVec, dotProduct]
          have hpart : Finset.univ = {i} ∪
              Finset.univ.filter (fun j : Fin n => (j : ℕ) < i) ∪
              Finset.univ.filter (fun j : Fin n => (i : ℕ) < j) := by
            ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
              Finset.mem_filter, true_and, true_iff]
            rcases lt_trichotomy (j : ℕ) (i : ℕ) with h | h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl (Fin.ext h))
            · exact Or.inr h
          conv_lhs => rw [hpart]
          rw [Finset.sum_union, Finset.sum_union, Finset.sum_singleton, hL_diag i, one_mul]
          · have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < i), L i j * z j = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              rw [hL_low i j hj, zero_mul]
            rw [hzero, add_zero]
          · rw [Finset.disjoint_left]; intro j hj1 hj2
            simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
            subst hj1; omega
          · rw [Finset.disjoint_left]; intro j hj1 hj2
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
            rcases hj1 with rfl | hj1 <;> omega
        have hzi : |z i| ≤ |y i| + ∑ j ∈ Finset.univ.filter (fun j : Fin n => (i : ℕ) < j), (1 / 2 : ℝ) * |z j| := by
          have h1 : z i = y i - ∑ j ∈ Finset.univ.filter (fun j : Fin n => (i : ℕ) < j), L i j * z j := by
            linarith
          rw [h1]
          calc |y i - ∑ j ∈ Finset.univ.filter (fun j : Fin n => (i : ℕ) < j), L i j * z j|
              ≤ |y i| + |∑ j ∈ Finset.univ.filter (fun j : Fin n => (i : ℕ) < j), L i j * z j| := abs_sub _ _
            _ ≤ |y i| + ∑ j ∈ Finset.univ.filter (fun j : Fin n => (i : ℕ) < j), |L i j * z j| :=
                add_le_add (le_refl _) (Finset.abs_sum_le_sum_abs _ _)
            _ ≤ |y i| + ∑ j ∈ Finset.univ.filter (fun j : Fin n => (i : ℕ) < j), (1 / 2 : ℝ) * |z j| := by
                refine add_le_add (le_refl _) (Finset.sum_le_sum fun j hj => ?_)
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (hL_up i j hj) (abs_nonneg _)
        have hsum_y_nonneg : 0 ≤ ∑ l, |y l| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        have htail_le : ∑ j ∈ Finset.univ.filter (fun j : Fin n => (i : ℕ) < j), (1 / 2 : ℝ) * |z j| ≤
            ((2 : ℝ) ^ m - 1) / 2 * ∑ l, |y l| := by
          have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => (i : ℕ) < j), (1 / 2 : ℝ) * |z j| ≤
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => (i : ℕ) < j),
                (1 / 2 : ℝ) * ((2 : ℝ) ^ (n - 1 - (j : ℕ)) * ∑ l, |y l|) := by
            refine Finset.sum_le_sum fun j hj => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hlt : n - 1 - (j : ℕ) < m := by omega
            exact mul_le_mul_of_nonneg_left (ih _ hlt j rfl) (by norm_num)
          have hgeom : ∑ j ∈ Finset.univ.filter (fun j : Fin n => (i : ℕ) < j), (2 : ℝ) ^ (n - 1 - (j : ℕ)) =
              (2 : ℝ) ^ m - 1 := by
            have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin n => (i : ℕ) < j), (2 : ℝ) ^ (n - 1 - (j : ℕ)) =
                ∑ r ∈ Finset.range m, (2 : ℝ) ^ r := by
              refine Finset.sum_nbij (fun j : Fin n => n - 1 - (j : ℕ)) ?_ ?_ ?_ ?_
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
                omega
              · intro j₁ hj₁ j₂ hj₂ heq
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
                dsimp only at heq; ext; omega
              · intro r hr
                simp only [Finset.mem_coe, Finset.mem_range] at hr
                refine ⟨⟨n - 1 - r, by omega⟩, ?_, ?_⟩
                · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
                · dsimp; omega
              · intro j _; rfl
            rw [hbij]
            have hgs : ∀ k : ℕ, ∑ r ∈ Finset.range k, (2 : ℝ) ^ r = (2 : ℝ) ^ k - 1 := by
              intro k; induction k with
              | zero => simp
              | succ k' ihk => rw [Finset.sum_range_succ, ihk, pow_succ]; ring
            exact hgs m
          calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => (i : ℕ) < j), (1 / 2 : ℝ) * |z j|
              ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => (i : ℕ) < j),
                  (1 / 2 : ℝ) * ((2 : ℝ) ^ (n - 1 - (j : ℕ)) * ∑ l, |y l|) := h1
            _ = (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.filter (fun j : Fin n => (i : ℕ) < j),
                  (2 : ℝ) ^ (n - 1 - (j : ℕ))) * ∑ l, |y l| := by
                rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
            _ = ((2 : ℝ) ^ m - 1) / 2 * ∑ l, |y l| := by rw [hgeom]; ring
        have hyi_le : |y i| ≤ ∑ l, |y l| :=
          Finset.single_le_sum (f := fun l : Fin n => |y l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        nlinarith
    have hz_sq : ∀ i : Fin n, (z i) ^ 2 ≤ (4 : ℝ) ^ n * ((n : ℝ) * ∑ l, (y l) ^ 2) := by
      intro i
      have h1 : |z i| ≤ (2 : ℝ) ^ n * ∑ l, |y l| := by
        have hm := hback (n - 1 - (i : ℕ)) i rfl
        have hpow : (2 : ℝ) ^ (n - 1 - (i : ℕ)) ≤ (2 : ℝ) ^ n :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hyn : 0 ≤ ∑ l, |y l| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        nlinarith
      have h2 : (z i) ^ 2 ≤ ((2 : ℝ) ^ n * ∑ l, |y l|) ^ 2 := by
        rw [← sq_abs]
        have hnn : 0 ≤ (2 : ℝ) ^ n * ∑ l, |y l| :=
          mul_nonneg (pow_nonneg (by norm_num) n) (Finset.sum_nonneg (fun l _ => abs_nonneg (y l)))
        exact sq_le_sq' (by linarith [abs_nonneg (z i)]) h1
      have h4 : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h3 : ((2 : ℝ) ^ n * ∑ l, |y l|) ^ 2 = (4 : ℝ) ^ n * (∑ l, |y l|) ^ 2 := by
        rw [mul_pow, h4]
      rw [h3] at h2
      have hcsy := hcs y
      have h4pos : 0 ≤ (4 : ℝ) ^ n := pow_nonneg (by norm_num) n
      nlinarith
    have hsum_z : ∑ i, (z i) ^ 2 ≤ ((n : ℝ) ^ 2 * (4 : ℝ) ^ n) * ∑ l, (y l) ^ 2 := by
      calc ∑ i : Fin n, (z i) ^ 2 ≤ ∑ _i : Fin n, ((4 : ℝ) ^ n * ((n : ℝ) * ∑ l, (y l) ^ 2)) :=
            Finset.sum_le_sum fun i _ => hz_sq i
        _ = ((n : ℝ) ^ 2 * (4 : ℝ) ^ n) * ∑ l, (y l) ^ 2 := by simp; ring
    have hsum_y : dmin * ∑ i, (y i) ^ 2 ≤ ∑ i, d i * (y i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd_lo i) (sq_nonneg _)
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hdenom : 0 < (n : ℝ) ^ 2 * (4 : ℝ) ^ n := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hdenom]
      have hmul := mul_le_mul_of_nonneg_left hsum_z (le_of_lt hdmin)
      nlinarith
  · have hyi : ∀ i : Fin n, |y i| ≤ ∑ j, |z j| := by
      intro i
      dsimp [y, Matrix.mulVec, dotProduct]
      calc |∑ j, L i j * z j| ≤ ∑ j, |L i j * z j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |z j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have hLle : |L i j| ≤ 1 := by
            rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
            · linarith [hL_up i j h]
            · have : i = j := Fin.ext h; subst this; rw [hL_diag i]; norm_num
            · rw [hL_low i j h]; norm_num
          nlinarith [abs_nonneg (z j)]
    have hy2 : ∀ i : Fin n, (y i) ^ 2 ≤ (n : ℝ) * ∑ j, (z j) ^ 2 := by
      intro i
      have hnn : 0 ≤ ∑ j, |z j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      calc (y i) ^ 2 = |y i| ^ 2 := (sq_abs _).symm
        _ ≤ (∑ j, |z j|) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (y i)]) (hyi i)
        _ ≤ (n : ℝ) * ∑ j, (z j) ^ 2 := hcs z
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have h0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
      have hd_nonneg : 0 ≤ dmax := by linarith [hd_lo h0, hd_hi h0]
      calc ∑ i, d i * (y i) ^ 2 ≤ ∑ i : Fin n, dmax * ((n : ℝ) * ∑ j, (z j) ^ 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : d i * (y i) ^ 2 ≤ dmax * (y i) ^ 2 := mul_le_mul_of_nonneg_right (hd_hi i) (sq_nonneg _)
            have h2 : dmax * (y i) ^ 2 ≤ dmax * ((n : ℝ) * ∑ j, (z j) ^ 2) :=
              mul_le_mul_of_nonneg_left (hy2 i) hd_nonneg
            linarith
        _ = (n : ℝ) * (dmax * ((n : ℝ) * ∑ j, (z j) ^ 2)) := by simp
        _ = ((n : ℝ) ^ 2 * dmax) * ∑ j, (z j) ^ 2 := by ring

/-! ### Section 4: Hyperboloid majorants, initial majorant, and solution majorant -/

def Jmat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i : Fin n => if (i : ℕ) = 0 then (-1 : ℝ) else 1)

noncomputable def uHyp {m : ℕ} (w : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons (Real.sqrt (1 + ∑ k : Fin m, (w k) ^ 2)) w

noncomputable def Hmat {m : ℕ} (w : Fin m → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of (fun i j => 2 * (Jmat (m + 1) *ᵥ uHyp w) i * (Jmat (m + 1) *ᵥ uHyp w) j + Jmat (m + 1) i j)

noncomputable def Smat {m : ℕ} (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (w : Fin m → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Q.transpose * Hmat w * Q

lemma Jmat_symm (n : ℕ) : (Jmat n).transpose = Jmat n := by
  unfold Jmat; exact Matrix.diagonal_transpose _

lemma Jmat_mulVec_apply {m : ℕ} (y : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    (Jmat (m + 1) *ᵥ y) i = if (i : ℕ) = 0 then -y i else y i := by
  simp only [Jmat, Matrix.mulVec_diagonal]
  split_ifs <;> ring

lemma dotProduct_Jmat {m : ℕ} (y₁ y₂ : Fin (m + 1) → ℝ) :
    dotProduct y₁ (Jmat (m + 1) *ᵥ y₂) = -y₁ 0 * y₂ 0 + ∑ k : Fin m, y₁ k.succ * y₂ k.succ := by
  unfold dotProduct
  rw [Fin.sum_univ_succ]
  simp only [Jmat_mulVec_apply, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
  ring

lemma uHyp_dot_J_self {m : ℕ} (w : Fin m → ℝ) :
    dotProduct (uHyp w) (Jmat (m + 1) *ᵥ uHyp w) = -1 := by
  rw [dotProduct_Jmat]
  simp only [uHyp, Fin.cons_zero, Fin.cons_succ]
  have hnn : 0 ≤ 1 + ∑ k : Fin m, (w k) ^ 2 := by
    linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => sq_nonneg (w k))]
  have hsq : Real.sqrt (1 + ∑ k : Fin m, (w k) ^ 2) * Real.sqrt (1 + ∑ k : Fin m, (w k) ^ 2) =
      1 + ∑ k : Fin m, (w k) ^ 2 := Real.mul_self_sqrt hnn
  have hsum : ∑ k : Fin m, w k * w k = ∑ k : Fin m, (w k) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]; nlinarith

lemma Hmat_symm {m : ℕ} (w : Fin m → ℝ) : (Hmat w).transpose = Hmat w := by
  ext i j
  simp only [Matrix.transpose_apply, Hmat, Matrix.of_apply]
  have hJ := congrFun (congrFun (Jmat_symm (m + 1)) i) j
  simp only [Matrix.transpose_apply] at hJ
  rw [hJ]; ring

lemma dotProduct_Hmat {m : ℕ} (w : Fin m → ℝ) (y : Fin (m + 1) → ℝ) :
    dotProduct y (Hmat w *ᵥ y) =
      2 * (dotProduct y (Jmat (m + 1) *ᵥ uHyp w)) ^ 2 + dotProduct y (Jmat (m + 1) *ᵥ y) := by
  have h1 : dotProduct y (Hmat w *ᵥ y) =
      (∑ i : Fin (m + 1), y i * ∑ j : Fin (m + 1),
        2 * (Jmat (m + 1) *ᵥ uHyp w) i * (Jmat (m + 1) *ᵥ uHyp w) j * y j) +
      dotProduct y (Jmat (m + 1) *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Hmat, Matrix.of_apply, mul_add, add_mul, Finset.sum_add_distrib]
  rw [h1]
  congr 1
  have h2 : ∑ i : Fin (m + 1), y i * ∑ j : Fin (m + 1),
      2 * (Jmat (m + 1) *ᵥ uHyp w) i * (Jmat (m + 1) *ᵥ uHyp w) j * y j =
      2 * (dotProduct y (Jmat (m + 1) *ᵥ uHyp w)) ^ 2 := by
    rw [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h2]

lemma ortho_Jmat_posDef {m : ℕ} (w : Fin m → ℝ) (z : Fin (m + 1) → ℝ)
    (hz : dotProduct z (Jmat (m + 1) *ᵥ uHyp w) = 0) :
    0 ≤ dotProduct z (Jmat (m + 1) *ᵥ z) ∧
    (dotProduct z (Jmat (m + 1) *ᵥ z) = 0 → z = 0) := by
  rw [dotProduct_Jmat] at hz ⊢
  simp only [uHyp, Fin.cons_zero, Fin.cons_succ] at hz
  set u0 := Real.sqrt (1 + ∑ k : Fin m, (w k) ^ 2)
  have hu0_sq : u0 ^ 2 = 1 + ∑ k : Fin m, (w k) ^ 2 :=
    Real.sq_sqrt (by linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => sq_nonneg (w k))])
  have hu0_pos : 0 < u0 := Real.sqrt_pos.2 (by linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => sq_nonneg (w k))])
  have hz0 : z 0 * u0 = ∑ k : Fin m, z k.succ * w k := by linarith
  have hcs : (∑ k : Fin m, z k.succ * w k) ^ 2 ≤
      (∑ k : Fin m, (z k.succ) ^ 2) * (∑ k : Fin m, (w k) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => z k.succ) w
  have h1 : (z 0) ^ 2 * u0 ^ 2 ≤ (∑ k : Fin m, (z k.succ) ^ 2) * (u0 ^ 2 - 1) := by
    have hsq : (z 0) ^ 2 * u0 ^ 2 = (z 0 * u0) ^ 2 := by ring
    have hw_eq : ∑ k : Fin m, (w k) ^ 2 = u0 ^ 2 - 1 := by linarith
    rw [hsq, hz0, ← hw_eq]
    exact hcs
  have hsum_eq : ∑ k : Fin m, z k.succ * z k.succ = ∑ k : Fin m, (z k.succ) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [hsum_eq]
  have h2 : (∑ k : Fin m, (z k.succ) ^ 2) ≤ (-(z 0 * z 0) + ∑ k : Fin m, (z k.succ) ^ 2) * u0 ^ 2 := by
    nlinarith
  have hnn : 0 ≤ -(z 0 * z 0) + ∑ k : Fin m, (z k.succ) ^ 2 := by
    have hsum_nn : 0 ≤ ∑ k : Fin m, (z k.succ) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    nlinarith [sq_pos_of_pos hu0_pos]
  refine ⟨by linarith, fun h0 => ?_⟩
  have hsum0 : ∑ k : Fin m, (z k.succ) ^ 2 = 0 := by
    have : ∑ k : Fin m, (z k.succ) ^ 2 ≤ 0 := by nlinarith
    linarith [Finset.sum_nonneg (fun (k : Fin m) (_ : k ∈ Finset.univ) => sq_nonneg (z k.succ))]
  have hzk : ∀ k : Fin m, z k.succ = 0 := by
    intro k
    have hle : (z k.succ) ^ 2 ≤ ∑ j : Fin m, (z j.succ) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin m => (z j.succ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
    have : (z k.succ) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sq_eq_zero_iff.1 this
  have hz0_eq : z 0 = 0 := by
    have hsum_w : ∑ k : Fin m, z k.succ * w k = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [hzk k]
    rw [hsum_w] at hz0
    exact (mul_eq_zero.1 hz0).resolve_right (ne_of_gt hu0_pos)
  ext i
  exact Fin.cases hz0_eq hzk i

lemma Hmat_posDef {m : ℕ} (w : Fin m → ℝ) : IsPosDefReal (Hmat w) := by
  refine ⟨Hmat_symm w, fun y hy => ?_⟩
  rw [dotProduct_Hmat]
  set a := dotProduct y (Jmat (m + 1) *ᵥ uHyp w)
  let z : Fin (m + 1) → ℝ := y + a • uHyp w
  have hz_ortho : dotProduct z (Jmat (m + 1) *ᵥ uHyp w) = 0 := by
    dsimp [z]
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, uHyp_dot_J_self]
    ring
  have hz_quad : dotProduct z (Jmat (m + 1) *ᵥ z) =
      dotProduct y (Jmat (m + 1) *ᵥ y) + a ^ 2 := by
    dsimp [z]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
      add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, uHyp_dot_J_self]
    have hsym : dotProduct (uHyp w) (Jmat (m + 1) *ᵥ y) = a := by
      dsimp [a]
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Jmat_symm, dotProduct_comm]
    rw [hsym]; ring
  obtain ⟨hnn, heq0⟩ := ortho_Jmat_posDef w z hz_ortho
  have hge : 0 ≤ a ^ 2 + dotProduct z (Jmat (m + 1) *ᵥ z) := add_nonneg (sq_nonneg a) hnn
  have hsum : 2 * a ^ 2 + dotProduct y (Jmat (m + 1) *ᵥ y) = a ^ 2 + dotProduct z (Jmat (m + 1) *ᵥ z) := by
    linarith
  rw [hsum]
  by_contra hle
  push Not at hle
  have ha0 : a = 0 := by nlinarith
  have hz0 : dotProduct z (Jmat (m + 1) *ᵥ z) = 0 := by rw [ha0] at hle; linarith
  have hz_vec : z = 0 := heq0 hz0
  apply hy
  ext i
  have := congrFun hz_vec i
  simp [z, ha0] at this
  exact this

lemma Hmat_cauchy_schwarz {m : ℕ} (w : Fin m → ℝ) (y₁ y₂ : Fin (m + 1) → ℝ) :
    |dotProduct y₁ (Jmat (m + 1) *ᵥ y₂)| ≤
      Real.sqrt (dotProduct y₁ (Hmat w *ᵥ y₁)) * Real.sqrt (dotProduct y₂ (Hmat w *ᵥ y₂)) := by
  set a₁ := dotProduct y₁ (Jmat (m + 1) *ᵥ uHyp w)
  set a₂ := dotProduct y₂ (Jmat (m + 1) *ᵥ uHyp w)
  let z₁ := y₁ + a₁ • uHyp w
  let z₂ := y₂ + a₂ • uHyp w
  have hz1 : dotProduct z₁ (Jmat (m + 1) *ᵥ uHyp w) = 0 := by
    dsimp [z₁]; rw [add_dotProduct, smul_dotProduct, smul_eq_mul, uHyp_dot_J_self]; ring
  have hz2 : dotProduct z₂ (Jmat (m + 1) *ᵥ uHyp w) = 0 := by
    dsimp [z₂]; rw [add_dotProduct, smul_dotProduct, smul_eq_mul, uHyp_dot_J_self]; ring
  have hsymJ : ∀ v₁ v₂ : Fin (m + 1) → ℝ,
      dotProduct v₁ (Jmat (m + 1) *ᵥ v₂) = dotProduct v₂ (Jmat (m + 1) *ᵥ v₁) := by
    intro v₁ v₂
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hJ := congrFun (congrFun (Jmat_symm (m + 1)) i) j
    simp only [Matrix.transpose_apply] at hJ
    rw [hJ]; ring
  have hbil : dotProduct z₁ (Jmat (m + 1) *ᵥ z₂) =
      dotProduct y₁ (Jmat (m + 1) *ᵥ y₂) + a₁ * a₂ := by
    dsimp [z₁, z₂]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
      add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, uHyp_dot_J_self, hsymJ (uHyp w) y₂]
    dsimp [a₁, a₂]; ring
  have hq1 : dotProduct y₁ (Hmat w *ᵥ y₁) = a₁ ^ 2 + dotProduct z₁ (Jmat (m + 1) *ᵥ z₁) := by
    rw [dotProduct_Hmat]
    have h1 : dotProduct z₁ (Jmat (m + 1) *ᵥ z₁) = dotProduct y₁ (Jmat (m + 1) *ᵥ y₁) + a₁ ^ 2 := by
      dsimp [z₁]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
        add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, uHyp_dot_J_self, hsymJ (uHyp w) y₁]
      dsimp [a₁]; ring
    linarith
  have hq2 : dotProduct y₂ (Hmat w *ᵥ y₂) = a₂ ^ 2 + dotProduct z₂ (Jmat (m + 1) *ᵥ z₂) := by
    rw [dotProduct_Hmat]
    have h2 : dotProduct z₂ (Jmat (m + 1) *ᵥ z₂) = dotProduct y₂ (Jmat (m + 1) *ᵥ y₂) + a₂ ^ 2 := by
      dsimp [z₂]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
        add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, uHyp_dot_J_self, hsymJ (uHyp w) y₂]
      dsimp [a₂]; ring
    linarith
  have hcs_z : (dotProduct z₁ (Jmat (m + 1) *ᵥ z₂)) ^ 2 ≤
      dotProduct z₁ (Jmat (m + 1) *ᵥ z₁) * dotProduct z₂ (Jmat (m + 1) *ᵥ z₂) := by
    have hquad : ∀ t : ℝ, 0 ≤ dotProduct (z₁ + t • z₂) (Jmat (m + 1) *ᵥ (z₁ + t • z₂)) := by
      intro t
      refine (ortho_Jmat_posDef w (z₁ + t • z₂) ?_).1
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hz1, hz2]; ring
    have hexp : ∀ t : ℝ, dotProduct (z₁ + t • z₂) (Jmat (m + 1) *ᵥ (z₁ + t • z₂)) =
        dotProduct z₂ (Jmat (m + 1) *ᵥ z₂) * t ^ 2 +
        2 * dotProduct z₁ (Jmat (m + 1) *ᵥ z₂) * t +
        dotProduct z₁ (Jmat (m + 1) *ᵥ z₁) := by
      intro t
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
        add_dotProduct, smul_dotProduct, smul_eq_mul, hsymJ z₂ z₁]
      ring
    set A := dotProduct z₂ (Jmat (m + 1) *ᵥ z₂)
    set B := dotProduct z₁ (Jmat (m + 1) *ᵥ z₂)
    set C := dotProduct z₁ (Jmat (m + 1) *ᵥ z₁)
    by_cases hA : A = 0
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * B * t + C := fun t => by
        have := hquad t; rw [hexp t, hA] at this; linarith
      have hB0 : B = 0 := by
        by_contra hB
        have := hlin (-(C + 1) / (2 * B))
        have hmul : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by field_simp [hB]
        linarith
      rw [hB0, hA]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne (ortho_Jmat_posDef w z₂ hz2).1 (Ne.symm hA)
      have := hquad (-B / A)
      rw [hexp (-B / A)] at this
      have hcalc : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = C - B ^ 2 / A := by
        field_simp [hA]; ring
      rw [hcalc] at this
      have hdiv : B ^ 2 / A ≤ C := by linarith
      have := (div_le_iff₀ hApos).1 hdiv
      linarith
  have hz1_nn := (ortho_Jmat_posDef w z₁ hz1).1
  have hz2_nn := (ortho_Jmat_posDef w z₂ hz2).1
  have h1 : |dotProduct z₁ (Jmat (m + 1) *ᵥ z₂)| ≤
      Real.sqrt (dotProduct z₁ (Jmat (m + 1) *ᵥ z₁)) * Real.sqrt (dotProduct z₂ (Jmat (m + 1) *ᵥ z₂)) := by
    rw [← Real.sqrt_mul hz1_nn]
    exact Real.abs_le_sqrt hcs_z
  have h2 : |dotProduct y₁ (Jmat (m + 1) *ᵥ y₂)| ≤
      |a₁| * |a₂| + Real.sqrt (dotProduct z₁ (Jmat (m + 1) *ᵥ z₁)) * Real.sqrt (dotProduct z₂ (Jmat (m + 1) *ᵥ z₂)) := by
    have heq : dotProduct y₁ (Jmat (m + 1) *ᵥ y₂) = dotProduct z₁ (Jmat (m + 1) *ᵥ z₂) - a₁ * a₂ := by
      linarith
    rw [heq]
    calc |dotProduct z₁ (Jmat (m + 1) *ᵥ z₂) - a₁ * a₂|
        ≤ |dotProduct z₁ (Jmat (m + 1) *ᵥ z₂)| + |a₁ * a₂| := abs_sub _ _
      _ = |dotProduct z₁ (Jmat (m + 1) *ᵥ z₂)| + |a₁| * |a₂| := by rw [abs_mul]
      _ ≤ _ := by linarith
  have h3 : (|a₁| * |a₂| + Real.sqrt (dotProduct z₁ (Jmat (m + 1) *ᵥ z₁)) *
      Real.sqrt (dotProduct z₂ (Jmat (m + 1) *ᵥ z₂))) ^ 2 ≤
      dotProduct y₁ (Hmat w *ᵥ y₁) * dotProduct y₂ (Hmat w *ᵥ y₂) := by
    rw [hq1, hq2]
    set s1 := Real.sqrt (dotProduct z₁ (Jmat (m + 1) *ᵥ z₁))
    set s2 := Real.sqrt (dotProduct z₂ (Jmat (m + 1) *ᵥ z₂))
    have hs1 : s1 ^ 2 = dotProduct z₁ (Jmat (m + 1) *ᵥ z₁) := Real.sq_sqrt hz1_nn
    have hs2 : s2 ^ 2 = dotProduct z₂ (Jmat (m + 1) *ᵥ z₂) := Real.sq_sqrt hz2_nn
    rw [← hs1, ← hs2]
    have : (|a₁| ^ 2 + s1 ^ 2) * (|a₂| ^ 2 + s2 ^ 2) - (|a₁| * |a₂| + s1 * s2) ^ 2 =
        (|a₁| * s2 - |a₂| * s1) ^ 2 := by ring
    nlinarith [sq_nonneg (|a₁| * s2 - |a₂| * s1), sq_abs a₁, sq_abs a₂]
  have hnn1 : 0 ≤ dotProduct y₁ (Hmat w *ᵥ y₁) := by rw [hq1]; linarith [sq_nonneg a₁]
  have hnn2 : 0 ≤ dotProduct y₂ (Hmat w *ᵥ y₂) := by rw [hq2]; linarith [sq_nonneg a₂]
  rw [← Real.sqrt_mul hnn1]
  have hle4 : |a₁| * |a₂| + Real.sqrt (dotProduct z₁ (Jmat (m + 1) *ᵥ z₁)) *
      Real.sqrt (dotProduct z₂ (Jmat (m + 1) *ᵥ z₂)) ≤
      Real.sqrt (dotProduct y₁ (Hmat w *ᵥ y₁) * dotProduct y₂ (Hmat w *ᵥ y₂)) := by
    exact Real.le_sqrt_of_sq_le h3
  linarith

lemma Hmat_det {m : ℕ} (w : Fin m → ℝ) : (Hmat w).det = 1 := by
  set u0 := Real.sqrt (1 + ∑ k : Fin m, (w k) ^ 2)
  have hu0_sq : u0 ^ 2 = 1 + ∑ k : Fin m, (w k) ^ 2 :=
    Real.sq_sqrt (by linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => sq_nonneg (w k))])
  have hu0_ge1 : 1 ≤ u0 := by
    have h1 : (1 : ℝ) ≤ 1 + ∑ k : Fin m, (w k) ^ 2 := by
      linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => sq_nonneg (w k))]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at h2
  have hu0p1 : u0 + 1 ≠ 0 := by linarith
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of (fun i j =>
      Fin.cases (Fin.cases u0 (fun j' => -w j') j)
        (fun i' => Fin.cases (-w i') (fun j' => (if i' = j' then 1 else 0) + w i' * w j' / (u0 + 1)) j) i)
  have hsum_w : ∑ k : Fin m, w k * w k = u0 ^ 2 - 1 := by
    have : ∑ k : Fin m, w k * w k = ∑ k : Fin m, (w k) ^ 2 := Finset.sum_congr rfl fun k _ => by ring
    linarith
  have hBB : B * B = Hmat w := by
    ext i j
    simp only [Matrix.mul_apply, Hmat, Matrix.of_apply, Jmat_mulVec_apply, uHyp]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · rw [Fin.sum_univ_succ]
      simp only [B, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.val_zero,
        ↓reduceIte, Jmat, Matrix.diagonal_apply_eq, neg_mul_neg]
      rw [hsum_w]; ring
    · rw [Fin.sum_univ_succ]
      simp only [B, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ,
        Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Jmat,
        Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j').symm]
      have hs : ∑ k : Fin m, (-w k) * ((if k = j' then 1 else 0) + w k * w j' / (u0 + 1)) =
          -(w j' + w j' * (u0 ^ 2 - 1) / (u0 + 1)) := by
        simp_rw [neg_mul]
        rw [Finset.sum_neg_distrib]
        congr 1
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        congr 1
        have : ∑ k : Fin m, w k * (w k * w j' / (u0 + 1)) =
            (∑ k : Fin m, w k * w k) * (w j' / (u0 + 1)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [this, hsum_w]; ring
      rw [hs]
      change u0 * (-w j') + -(w j' + w j' * (u0 ^ 2 - 1) / (u0 + 1)) = 2 * (-u0) * w j' + 0
      field_simp [hu0p1]; ring
    · rw [Fin.sum_univ_succ]
      simp only [B, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ,
        Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Jmat,
        Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i')]
      have hs : ∑ k : Fin m, ((if i' = k then 1 else 0) + w i' * w k / (u0 + 1)) * (-w k) =
          -(w i' + w i' * (u0 ^ 2 - 1) / (u0 + 1)) := by
        simp_rw [mul_neg]
        rw [Finset.sum_neg_distrib]
        congr 1
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        congr 1
        have : ∑ k : Fin m, w i' * w k / (u0 + 1) * w k =
            w i' / (u0 + 1) * (∑ k : Fin m, w k * w k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [this, hsum_w]; ring
      rw [hs]
      change (-w i') * u0 + -(w i' + w i' * (u0 ^ 2 - 1) / (u0 + 1)) = 2 * w i' * (-u0) + 0
      field_simp [hu0p1]; ring
    · rw [Fin.sum_univ_succ]
      simp only [B, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_succ,
        Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Jmat, Matrix.diagonal_apply, Fin.succ_inj]
      have hs : ∑ k : Fin m,
          ((if i' = k then 1 else 0) + w i' * w k / (u0 + 1)) *
          ((if k = j' then 1 else 0) + w k * w j' / (u0 + 1)) =
          (if i' = j' then 1 else 0) + 2 * w i' * w j' / (u0 + 1) +
          w i' * w j' * (u0 ^ 2 - 1) / (u0 + 1) ^ 2 := by
        have hexp : ∀ k : Fin m,
            ((if i' = k then 1 else 0) + w i' * w k / (u0 + 1)) *
            ((if k = j' then 1 else 0) + w k * w j' / (u0 + 1)) =
            (if i' = k then (if k = j' then (1 : ℝ) else 0) else 0) +
            (if i' = k then w k * w j' / (u0 + 1) else 0) +
            (if k = j' then w i' * w k / (u0 + 1) else 0) +
            (w i' * w j' / (u0 + 1) ^ 2) * (w k * w k) := by
          intro k
          split_ifs <;> field_simp [hu0p1] <;> try ring
        simp only [hexp, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hsum_w]
        ring
      rw [hs]
      field_simp [hu0p1]
      split_ifs <;> ring
  have hBJB : B * Jmat (m + 1) * B = Jmat (m + 1) := by
    ext i j
    simp only [Matrix.mul_apply, Jmat, Matrix.diagonal_apply]
    have hBJ : ∀ a k : Fin (m + 1),
        (∑ x : Fin (m + 1), B a x * (if x = k then if (x : ℕ) = 0 then (-1 : ℝ) else 1 else 0)) =
        B a k * (if (k : ℕ) = 0 then (-1 : ℝ) else 1) := by
      intro a k
      rw [Finset.sum_eq_single k]
      · simp
      · intro x _ hxk; simp [hxk]
      · intro h; exact absurd (Finset.mem_univ k) h
    simp_rw [hBJ]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · rw [Fin.sum_univ_succ]
      simp only [B, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, ↓reduceIte,
        Fin.val_succ, Nat.succ_ne_zero, mul_one, neg_mul_neg]
      rw [hsum_w]; ring
    · rw [Fin.sum_univ_succ]
      simp only [B, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, ↓reduceIte,
        Fin.val_succ, Nat.succ_ne_zero, mul_one, (Fin.succ_ne_zero j').symm]
      have hs : ∑ k : Fin m, (-w k) * ((if k = j' then 1 else 0) + w k * w j' / (u0 + 1)) =
          -(w j' + w j' * (u0 ^ 2 - 1) / (u0 + 1)) := by
        simp_rw [neg_mul]
        rw [Finset.sum_neg_distrib]
        congr 1
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        congr 1
        have : ∑ k : Fin m, w k * (w k * w j' / (u0 + 1)) =
            (∑ k : Fin m, w k * w k) * (w j' / (u0 + 1)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [this, hsum_w]; ring
      rw [hs]; field_simp [hu0p1]; ring
    · rw [Fin.sum_univ_succ]
      simp only [B, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, ↓reduceIte,
        Fin.val_succ, Nat.succ_ne_zero, mul_one, Fin.succ_ne_zero i']
      have hs : ∑ k : Fin m, ((if i' = k then 1 else 0) + w i' * w k / (u0 + 1)) * (-w k) =
          -(w i' + w i' * (u0 ^ 2 - 1) / (u0 + 1)) := by
        simp_rw [mul_neg]
        rw [Finset.sum_neg_distrib]
        congr 1
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        congr 1
        have : ∑ k : Fin m, w i' * w k / (u0 + 1) * w k =
            w i' / (u0 + 1) * (∑ k : Fin m, w k * w k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [this, hsum_w]; ring
      rw [hs]; field_simp [hu0p1]; ring
    · rw [Fin.sum_univ_succ]
      simp only [B, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, ↓reduceIte,
        Fin.val_succ, Nat.succ_ne_zero, mul_one, Fin.succ_inj]
      have hs : ∑ k : Fin m,
          ((if i' = k then 1 else 0) + w i' * w k / (u0 + 1)) *
          ((if k = j' then 1 else 0) + w k * w j' / (u0 + 1)) =
          (if i' = j' then 1 else 0) + 2 * w i' * w j' / (u0 + 1) +
          w i' * w j' * (u0 ^ 2 - 1) / (u0 + 1) ^ 2 := by
        have hexp : ∀ k : Fin m,
            ((if i' = k then 1 else 0) + w i' * w k / (u0 + 1)) *
            ((if k = j' then 1 else 0) + w k * w j' / (u0 + 1)) =
            (if i' = k then (if k = j' then (1 : ℝ) else 0) else 0) +
            (if i' = k then w k * w j' / (u0 + 1) else 0) +
            (if k = j' then w i' * w k / (u0 + 1) else 0) +
            (w i' * w j' / (u0 + 1) ^ 2) * (w k * w k) := by
          intro k
          split_ifs <;> field_simp [hu0p1] <;> try ring
        simp only [hexp, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hsum_w]
        ring
      rw [hs]; field_simp [hu0p1]
      split_ifs <;> ring
  have hdetJ : (Jmat (m + 1)).det = -1 := by
    rw [Jmat, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp
  have hdet1 := congrArg Matrix.det hBJB
  rw [Matrix.det_mul, Matrix.det_mul, hdetJ] at hdet1
  have hB2 : B.det * B.det = 1 := by linarith
  rw [← hBB, Matrix.det_mul, hB2]

lemma Smat_posDef {m : ℕ} {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hQ : IsUnit Q)
    (w : Fin m → ℝ) : IsPosDefReal (Smat Q w) := by
  refine ⟨?_, fun x hx => ?_⟩
  · dsimp [Smat]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Hmat_symm, Matrix.mul_assoc]
  · dsimp [Smat]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    apply (Hmat_posDef w).2
    intro h0
    apply hx
    obtain ⟨u, hu⟩ := hQ
    have : u⁻¹.1 *ᵥ (Q *ᵥ x) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec] at this
    exact this

lemma Smat_det {m : ℕ} {G : Fin (m + 1) → Fin (m + 1) → ℤ}
    {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hGQ : Matrix.of (fun i j => (G i j : ℝ)) = Q.transpose * Jmat (m + 1) * Q)
    (w : Fin m → ℝ) :
    (Smat Q w).det = |(Matrix.of G).det| := by
  dsimp [Smat]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Hmat_det, mul_one]
  have hdetG := congrArg Matrix.det hGQ
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdetG
  have hdetJ : (Jmat (m + 1)).det = -1 := by
    rw [Jmat, Matrix.det_diagonal, Fin.prod_univ_succ]; simp
  rw [hdetJ] at hdetG
  have hcast : (Matrix.of (fun i j => (G i j : ℝ))).det = ((Matrix.of G).det : ℝ) :=
    ((Int.castRingHom ℝ).map_det (Matrix.of G)).symm
  rw [hcast] at hdetG
  have hnn : 0 ≤ Q.det * Q.det := mul_self_nonneg Q.det
  have habs : |((Matrix.of G).det : ℝ)| = Q.det * Q.det := by
    rw [hdetG]; simp only [mul_neg, mul_one, neg_mul, abs_neg, abs_of_nonneg hnn]
  simpa [Int.cast_abs] using habs.symm

lemma Smat_cauchy_schwarz {m : ℕ} {G : Fin (m + 1) → Fin (m + 1) → ℤ}
    {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hGQ : Matrix.of (fun i j => (G i j : ℝ)) = Q.transpose * Jmat (m + 1) * Q)
    (w : Fin m → ℝ) (x₁ x₂ : Fin (m + 1) → ℝ) :
    |dotProduct x₁ (Matrix.of (fun i j => (G i j : ℝ)) *ᵥ x₂)| ≤
      Real.sqrt (dotProduct x₁ (Smat Q w *ᵥ x₁)) * Real.sqrt (dotProduct x₂ (Smat Q w *ᵥ x₂)) := by
  have hG : dotProduct x₁ (Matrix.of (fun i j => (G i j : ℝ)) *ᵥ x₂) =
      dotProduct (Q *ᵥ x₁) (Jmat (m + 1) *ᵥ (Q *ᵥ x₂)) := by
    rw [hGQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hS1 : dotProduct x₁ (Smat Q w *ᵥ x₁) = dotProduct (Q *ᵥ x₁) (Hmat w *ᵥ (Q *ᵥ x₁)) := by
    dsimp [Smat]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hS2 : dotProduct x₂ (Smat Q w *ᵥ x₂) = dotProduct (Q *ᵥ x₂) (Hmat w *ᵥ (Q *ᵥ x₂)) := by
    dsimp [Smat]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hG, hS1, hS2]
  exact Hmat_cauchy_schwarz w (Q *ᵥ x₁) (Q *ᵥ x₂)

lemma exists_initial_majorant {m : ℕ} {G : Fin (m + 1) → Fin (m + 1) → ℤ}
    (hsym : ∀ i j, G i j = G j i)
    {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hQ : IsUnit Q)
    (hGQ : Matrix.of (fun i j => (G i j : ℝ)) = Q.transpose * Jmat (m + 1) * Q)
    (M : ℕ) (hM1 : 1 ≤ M) (hM : ∀ i j, (G i j).natAbs ≤ M) :
    ∃ w0 : Fin m → ℝ,
      ∀ x : Fin (m + 1) → ℝ,
        (1 / (((m + 1) * M : ℝ) ^ (m + 1))) * (∑ i, (x i) ^ 2) ≤
          dotProduct x (Smat Q w0 *ᵥ x) := by
  let GR : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of (fun i j => (G i j : ℝ))
  have hHerm : GR.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp [GR, hsym j i]
  let O : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := hHerm.eigenvectorUnitary
  let ev : Fin (m + 1) → ℝ := hHerm.eigenvalues
  have hspec : GR = O * Matrix.diagonal ev * O.transpose := by
    have h := hHerm.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, O, ev] using h
  have hOOt : O * O.transpose = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).1 hHerm.eigenvectorUnitary.2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, O] using h
  have hOtO : O.transpose * O = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').1 hHerm.eigenvectorUnitary.2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, O] using h
  have hdet_ne : GR.det ≠ 0 := by
    dsimp [GR]; rw [hGQ, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hdetJ : (Jmat (m + 1)).det = -1 := by
      rw [Jmat, Matrix.det_diagonal, Fin.prod_univ_succ]; simp
    have hQdet : Q.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Q).1 hQ).ne_zero
    rw [hdetJ]
    exact mul_ne_zero (mul_ne_zero hQdet (by norm_num)) hQdet
  have hev_ne : ∀ i, ev i ≠ 0 := by
    intro i hi
    have hdet := hHerm.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet
    have : ∏ j, ev j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    exact hdet_ne (hdet.trans this)
  have hquad_ev : ∀ x : Fin (m + 1) → ℝ,
      dotProduct x (GR *ᵥ x) = ∑ i, ev i * ((O.transpose *ᵥ x) i) ^ 2 := by
    intro x
    rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    unfold dotProduct
    simp only [Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hex_neg : ∃ i0 : Fin (m + 1), ev i0 < 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨uQ, huQ⟩ := hQ
    let e0 : Fin (m + 1) → ℝ := fun i => if i = 0 then 1 else 0
    let x0 := uQ⁻¹.1 *ᵥ e0
    have hQx0 : Q *ᵥ x0 = e0 := by
      dsimp [x0]; rw [Matrix.mulVec_mulVec, ← huQ, Units.mul_inv, Matrix.one_mulVec]
    have hneg : dotProduct x0 (GR *ᵥ x0) = -1 := by
      dsimp [GR]
      rw [hGQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, hQx0, dotProduct_Jmat]
      simp [e0]
    have hpos : 0 ≤ dotProduct x0 (GR *ᵥ x0) := by
      rw [hquad_ev]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hall i) (sq_nonneg _)
    linarith
  obtain ⟨i0, hi0_neg⟩ := hex_neg
  have huniq_neg : ∀ i, i ≠ i0 → 0 < ev i := by
    intro i1 hi1
    by_contra hle
    push Not at hle
    have hi1_neg : ev i1 < 0 := lt_of_le_of_ne hle (hev_ne i1)
    let e : Fin (m + 1) → Fin (m + 1) → ℝ := fun k j => if j = k then 1 else 0
    let v0 := O *ᵥ e i0
    let v1 := O *ᵥ e i1
    let y0 := Q *ᵥ v0
    let y1 := Q *ᵥ v1
    let a : ℝ := if y0 0 = 0 then 1 else y1 0
    let b : ℝ := if y0 0 = 0 then 0 else -y0 0
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      dsimp [a, b]
      by_cases h0 : y0 0 = 0
      · left; simp [h0]
      · right; simp [h0]
    let v := a • v0 + b • v1
    have hQv0 : (Q *ᵥ v) 0 = 0 := by
      dsimp [v, y0, y1, a, b]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs with h0
      · rw [h0]; ring
      · ring
    have hge0 : 0 ≤ dotProduct v (GR *ᵥ v) := by
      dsimp [GR]
      rw [hGQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, dotProduct_Jmat, hQv0]
      simp only [neg_zero, zero_mul, zero_add]
      exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
    have hOtv : O.transpose *ᵥ v = a • e i0 + b • e i1 := by
      dsimp [v, v0, v1]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hOtO, Matrix.one_mulVec, Matrix.one_mulVec]
    have hlt0 : dotProduct v (GR *ᵥ v) < 0 := by
      rw [hquad_ev, hOtv]
      have hsum : ∑ i, ev i * ((a • e i0 + b • e i1) i) ^ 2 = ev i0 * a ^ 2 + ev i1 * b ^ 2 := by
        have hpart : ∀ i : Fin (m + 1),
            ev i * ((a • e i0 + b • e i1) i) ^ 2 =
            (if i = i0 then ev i0 * a ^ 2 else 0) + (if i = i1 then ev i1 * b ^ 2 else 0) := by
          intro i
          by_cases h0 : i = i0
          · subst h0; simp [e, hi1.symm]
          · by_cases h1 : i = i1
            · subst h1; simp [e, hi1]
            · simp [e, h0, h1]
        simp only [hpart, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum]
      rcases hab with ha | hb
      · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
      · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
    linarith
  let e_i0 : Fin (m + 1) → ℝ := fun j => if j = i0 then 1 else 0
  let v_raw : Fin (m + 1) → ℝ := (1 / Real.sqrt (-ev i0)) • (O *ᵥ e_i0)
  let u_raw : Fin (m + 1) → ℝ := Q *ᵥ v_raw
  have hu_raw_J : dotProduct u_raw (Jmat (m + 1) *ᵥ u_raw) = -1 := by
    have h1 : dotProduct u_raw (Jmat (m + 1) *ᵥ u_raw) = dotProduct v_raw (GR *ᵥ v_raw) := by
      dsimp [u_raw, GR]; symm
      rw [hGQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    rw [h1, hquad_ev]
    have hOt : O.transpose *ᵥ v_raw = (1 / Real.sqrt (-ev i0)) • e_i0 := by
      dsimp [v_raw]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hOtO, Matrix.one_mulVec]
    rw [hOt]
    rw [Finset.sum_eq_single i0]
    · simp only [Pi.smul_apply, smul_eq_mul, e_i0, ↓reduceIte, mul_one, one_div, inv_pow,
        Real.sq_sqrt (by linarith : 0 ≤ -ev i0)]
      field_simp [ne_of_lt hi0_neg]
    · intro j _ hj; simp [e_i0, hj]
    · intro h; exact absurd (Finset.mem_univ i0) h
  let sgn : ℝ := if 0 ≤ u_raw 0 then 1 else -1
  let u_pos : Fin (m + 1) → ℝ := sgn • u_raw
  let w0 : Fin m → ℝ := fun k => u_pos k.succ
  have huHyp_eq : uHyp w0 = u_pos := by
    have hu_pos_J : dotProduct u_pos (Jmat (m + 1) *ᵥ u_pos) = -1 := by
      dsimp [u_pos]
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hu_raw_J]
      have hs2 : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      nlinarith
    rw [dotProduct_Jmat] at hu_pos_J
    have hu0_sq : (u_pos 0) ^ 2 = 1 + ∑ k : Fin m, (w0 k) ^ 2 := by
      have hsum : ∑ k : Fin m, u_pos k.succ * u_pos k.succ = ∑ k : Fin m, (w0 k) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by dsimp [w0]; ring
      nlinarith
    have hu0_nn : 0 ≤ u_pos 0 := by
      dsimp [u_pos, sgn]
      split_ifs with h0
      · simp [h0]
      · simp only [neg_one_mul]; linarith
    ext i
    refine Fin.cases ?_ (fun k => rfl) i
    simp only [uHyp, Fin.cons_zero, ← hu0_sq, Real.sqrt_sq hu0_nn]
  have hS0_eq : ∀ x : Fin (m + 1) → ℝ,
      dotProduct x (Smat Q w0 *ᵥ x) = ∑ i, |ev i| * ((O.transpose *ᵥ x) i) ^ 2 := by
    intro x
    have hS : dotProduct x (Smat Q w0 *ᵥ x) =
        2 * (dotProduct (Q *ᵥ x) (Jmat (m + 1) *ᵥ u_pos)) ^ 2 + dotProduct x (GR *ᵥ x) := by
      dsimp [Smat]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, dotProduct_Hmat, huHyp_eq]
      congr 1
      dsimp [GR]; symm
      rw [hGQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    have hdot : dotProduct (Q *ᵥ x) (Jmat (m + 1) *ᵥ u_pos) =
        sgn * (1 / Real.sqrt (-ev i0)) * ev i0 * (O.transpose *ᵥ x) i0 := by
      have h1 : dotProduct (Q *ᵥ x) (Jmat (m + 1) *ᵥ u_pos) =
          sgn * dotProduct x (GR *ᵥ v_raw) := by
        dsimp [u_pos, u_raw, GR]
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        congr 1; symm
        rw [hGQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      rw [h1]
      have h2 : dotProduct x (GR *ᵥ v_raw) =
          (1 / Real.sqrt (-ev i0)) * ev i0 * (O.transpose *ᵥ x) i0 := by
        rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
        have hOt : O.transpose *ᵥ v_raw = (1 / Real.sqrt (-ev i0)) • e_i0 := by
          dsimp [v_raw]
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hOtO, Matrix.one_mulVec]
        rw [hOt]
        unfold dotProduct
        simp only [Matrix.mulVec_diagonal]
        rw [Finset.sum_eq_single i0]
        · simp [e_i0]; ring
        · intro j _ hj; simp [e_i0, hj]
        · intro h; exact absurd (Finset.mem_univ i0) h
      rw [h2]; ring
    rw [hS, hdot, hquad_ev]
    have hs2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hterm : 2 * (sgn * (1 / Real.sqrt (-ev i0)) * ev i0 * (O.transpose *ᵥ x) i0) ^ 2 =
        2 * (-ev i0) * ((O.transpose *ᵥ x) i0) ^ 2 := by
      have hsq : (Real.sqrt (-ev i0)) ^ 2 = -ev i0 := Real.sq_sqrt (by linarith)
      have hne : -ev i0 ≠ 0 := by linarith
      calc 2 * (sgn * (1 / Real.sqrt (-ev i0)) * ev i0 * (O.transpose *ᵥ x) i0) ^ 2
          = 2 * sgn ^ 2 * (ev i0 ^ 2 / (Real.sqrt (-ev i0)) ^ 2) * ((O.transpose *ᵥ x) i0) ^ 2 := by ring
        _ = 2 * 1 * (ev i0 ^ 2 / (-ev i0)) * ((O.transpose *ᵥ x) i0) ^ 2 := by rw [hs2, hsq]
        _ = 2 * (-ev i0) * ((O.transpose *ᵥ x) i0) ^ 2 := by field_simp [hne]
    rw [hterm]
    have hsplit : ∑ i : Fin (m + 1), |ev i| * ((O.transpose *ᵥ x) i) ^ 2 =
        ∑ i : Fin (m + 1), (ev i * ((O.transpose *ᵥ x) i) ^ 2 +
          if i = i0 then 2 * (-ev i0) * ((O.transpose *ᵥ x) i0) ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = i0
      · subst hi; rw [if_pos rfl, abs_of_neg hi0_neg]; ring
      · rw [if_neg hi, abs_of_pos (huniq_neg i hi)]; ring
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have htr : ∑ i, (ev i) ^ 2 ≤ ((m + 1) * M : ℝ) ^ 2 := by
    have hGR2 : (GR * GR).trace = ∑ i, (ev i) ^ 2 := by
      have h1 : GR * GR = O * Matrix.diagonal (fun i => (ev i) ^ 2) * O.transpose := by
        calc GR * GR = O * Matrix.diagonal ev * (O.transpose * O) * Matrix.diagonal ev * O.transpose := by
              conv_lhs => rw [hspec]
              simp only [Matrix.mul_assoc]
          _ = O * (Matrix.diagonal ev * Matrix.diagonal ev) * O.transpose := by
              rw [hOtO, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = O * Matrix.diagonal (fun i => (ev i) ^ 2) * O.transpose := by
              rw [Matrix.diagonal_mul_diagonal]; simp [sq]
      rw [h1, Matrix.trace_mul_cycle, hOtO, Matrix.one_mul, Matrix.trace_diagonal]
    have hGR2_le : (GR * GR).trace ≤ ((m + 1) * M : ℝ) ^ 2 := by
      unfold Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply, GR, Matrix.of_apply]
      calc ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (G i j : ℝ) * (G j i : ℝ)
          ≤ ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1), (M : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [hsym j i]
            have hle : |(G i j : ℝ)| ≤ (M : ℝ) := by
              rw [← Int.cast_abs]
              have : (G i j).natAbs ≤ M := hM i j
              have h1 : |G i j| = ((G i j).natAbs : ℤ) := Int.abs_eq_natAbs _
              rw [h1]; exact_mod_cast this
            have := sq_le_sq' (by linarith [abs_nonneg (G i j : ℝ)]) hle
            rw [sq_abs] at this; linarith
        _ = ((m + 1) * M : ℝ) ^ 2 := by simp; ring
    linarith
  have hev_hi : ∀ i, |ev i| ≤ ((m + 1) * M : ℝ) := by
    intro i
    have h1 : (ev i) ^ 2 ≤ ∑ j, (ev j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : |ev i| ^ 2 ≤ ((m + 1) * M : ℝ) ^ 2 := by rw [sq_abs]; linarith
    have h3 : 0 ≤ ((m + 1) * M : ℝ) := by positivity
    nlinarith [abs_nonneg (ev i)]
  have hdet_ge1 : (1 : ℝ) ≤ ∏ i, |ev i| := by
    have hdet := hHerm.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet
    have hcast : GR.det = ((Matrix.of G).det : ℝ) :=
      ((Int.castRingHom ℝ).map_det (Matrix.of G)).symm
    have hne0 : (Matrix.of G).det ≠ 0 := by
      intro h0; exact hdet_ne (by rw [hcast, h0]; simp)
    have h1 : (1 : ℤ) ≤ |(Matrix.of G).det| := Int.one_le_abs hne0
    have h2 : (1 : ℝ) ≤ |GR.det| := by rw [hcast]; exact_mod_cast h1
    rw [hdet, Finset.abs_prod] at h2
    exact h2
  have hev_lo : ∀ i, 1 / (((m + 1) * M : ℝ) ^ (m + 1)) ≤ |ev i| := by
    intro i
    have hprod_le : ∏ j ∈ Finset.univ.erase i, |ev j| ≤ ((m + 1) * M : ℝ) ^ m := by
      calc ∏ j ∈ Finset.univ.erase i, |ev j|
          ≤ ∏ _j ∈ Finset.univ.erase i, ((m + 1) * M : ℝ) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hev_hi j)
        _ = ((m + 1) * M : ℝ) ^ m := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            simp
    have hsplit : ∏ j, |ev j| = |ev i| * ∏ j ∈ Finset.univ.erase i, |ev j| :=
      (Finset.mul_prod_erase Finset.univ (fun j => |ev j|) (Finset.mem_univ i)).symm
    have hMpos : (1 : ℝ) ≤ ((m + 1) * M : ℝ) := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      have : (1 : ℝ) ≤ (m + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith
    have hpow_le : ((m + 1) * M : ℝ) ^ m ≤ ((m + 1) * M : ℝ) ^ (m + 1) :=
      pow_le_pow_right₀ hMpos (Nat.le_succ m)
    have hpow_pos : 0 < ((m + 1) * M : ℝ) ^ (m + 1) := by positivity
    rw [div_le_iff₀ hpow_pos]
    have h1 : 1 ≤ |ev i| * ((m + 1) * M : ℝ) ^ m := by
      calc (1 : ℝ) ≤ ∏ j, |ev j| := hdet_ge1
        _ = |ev i| * ∏ j ∈ Finset.univ.erase i, |ev j| := hsplit
        _ ≤ |ev i| * ((m + 1) * M : ℝ) ^ m := mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
    nlinarith [abs_nonneg (ev i)]
  refine ⟨w0, fun x => ?_⟩
  rw [hS0_eq]
  have hnorm : ∑ i, ((O.transpose *ᵥ x) i) ^ 2 = ∑ i, (x i) ^ 2 := by
    have : dotProduct (O.transpose *ᵥ x) (O.transpose *ᵥ x) = dotProduct x x := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hOOt, Matrix.one_mulVec]
    simpa [dotProduct, sq] using this
  rw [← hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hev_lo i) (sq_nonneg _)

/-! ### Section 5: Disjoint horoballs, connectedness of thick part, and boundedness -/

def ThickPart {m : ℕ} (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (eps : ℝ) : Set (Fin m → ℝ) :=
  { w | ∀ v : Fin (m + 1) → ℤ, v ≠ 0 →
      eps ≤ dotProduct (fun i => (v i : ℝ)) (Smat Q w *ᵥ (fun i => (v i : ℝ))) }

def Horoball {m : ℕ} (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (eps : ℝ) (v : Fin (m + 1) → ℤ) :
    Set (Fin m → ℝ) :=
  { w | dotProduct (fun i => (v i : ℝ)) (Smat Q w *ᵥ (fun i => (v i : ℝ))) < eps }

lemma continuous_uHyp {m : ℕ} : Continuous (@uHyp m) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun k => continuous_apply k) i
  simp only [uHyp, Fin.cons_zero]
  exact Real.continuous_sqrt.comp (continuous_const.add
    (continuous_finsetSum _ fun k _ => (continuous_apply k).pow 2))

lemma continuous_Smat_quad {m : ℕ} (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (x : Fin (m + 1) → ℝ) :
    Continuous (fun w : Fin m → ℝ => dotProduct x (Smat Q w *ᵥ x)) := by
  have heq : (fun w : Fin m → ℝ => dotProduct x (Smat Q w *ᵥ x)) =
      fun w => 2 * (dotProduct (Q *ᵥ x) (Jmat (m + 1) *ᵥ uHyp w)) ^ 2 +
        dotProduct (Q *ᵥ x) (Jmat (m + 1) *ᵥ (Q *ᵥ x)) := by
    funext w
    dsimp [Smat]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, dotProduct_Hmat]
  rw [heq]
  refine (continuous_const.mul ((continuous_finsetSum _ fun i _ => ?_).pow 2)).add continuous_const
  refine continuous_const.mul ?_
  have : (fun w : Fin m → ℝ => (Jmat (m + 1) *ᵥ uHyp w) i) =
      fun w => if (i : ℕ) = 0 then -uHyp w i else uHyp w i := funext fun w => Jmat_mulVec_apply _ i
  rw [this]
  split_ifs
  · exact ((continuous_apply i).comp continuous_uHyp).neg
  · exact (continuous_apply i).comp continuous_uHyp

lemma horoball_isOpen {m : ℕ} (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (eps : ℝ)
    (v : Fin (m + 1) → ℤ) : IsOpen (Horoball Q eps v) :=
  isOpen_lt (continuous_Smat_quad Q _) continuous_const

lemma isotropic_dot_ne_zero {m : ℕ} {G : Fin (m + 1) → Fin (m + 1) → ℤ}
    {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hQ : IsUnit Q)
    (hGQ : Matrix.of (fun i j => (G i j : ℝ)) = Q.transpose * Jmat (m + 1) * Q)
    {v₁ v₂ : Fin (m + 1) → ℤ} (hv1 : v₁ ≠ 0) (hv2 : v₂ ≠ 0)
    (hq1 : qform G v₁ = 0) (hq2 : qform G v₂ = 0)
    (hnp : ∀ c : ℝ, (fun i => (v₁ i : ℝ)) ≠ c • (fun i => (v₂ i : ℝ))) :
    dotProduct (fun i => (v₁ i : ℝ)) (Matrix.of (fun i j => (G i j : ℝ)) *ᵥ (fun i => (v₂ i : ℝ))) ≠ 0 := by
  let y₁ := Q *ᵥ (fun i => (v₁ i : ℝ))
  let y₂ := Q *ᵥ (fun i => (v₂ i : ℝ))
  have hy1_ne : y₁ ≠ 0 := by
    intro h0; apply hv1
    obtain ⟨u, hu⟩ := hQ
    have : u⁻¹.1 *ᵥ y₁ = 0 := by rw [h0, Matrix.mulVec_zero]
    dsimp [y₁] at this
    rw [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec] at this
    ext i; exact Int.cast_eq_zero.1 (congrFun this i)
  have hy2_ne : y₂ ≠ 0 := by
    intro h0; apply hv2
    obtain ⟨u, hu⟩ := hQ
    have : u⁻¹.1 *ᵥ y₂ = 0 := by rw [h0, Matrix.mulVec_zero]
    dsimp [y₂] at this
    rw [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec] at this
    ext i; exact Int.cast_eq_zero.1 (congrFun this i)
  have hy1_iso : (y₁ 0) ^ 2 = ∑ k : Fin m, (y₁ k.succ) ^ 2 := by
    have h := qform_eq_dotProduct G v₁
    rw [hq1, Int.cast_zero, hGQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h
    change (0 : ℝ) = dotProduct y₁ (Jmat (m + 1) *ᵥ y₁) at h
    rw [dotProduct_Jmat] at h
    have hsum : ∑ k : Fin m, y₁ k.succ * y₁ k.succ = ∑ k : Fin m, (y₁ k.succ) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by ring
    nlinarith
  have hy2_iso : (y₂ 0) ^ 2 = ∑ k : Fin m, (y₂ k.succ) ^ 2 := by
    have h := qform_eq_dotProduct G v₂
    rw [hq2, Int.cast_zero, hGQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h
    change (0 : ℝ) = dotProduct y₂ (Jmat (m + 1) *ᵥ y₂) at h
    rw [dotProduct_Jmat] at h
    have hsum : ∑ k : Fin m, y₂ k.succ * y₂ k.succ = ∑ k : Fin m, (y₂ k.succ) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by ring
    nlinarith
  have hy1_0 : y₁ 0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hy1_iso
    apply hy1_ne; ext i
    refine Fin.cases h0 (fun k => ?_) i
    have hle : (y₁ k.succ) ^ 2 ≤ ∑ j : Fin m, (y₁ j.succ) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin m => (y₁ j.succ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
    exact sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _))
  have hy2_0 : y₂ 0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hy2_iso
    apply hy2_ne; ext i
    refine Fin.cases h0 (fun k => ?_) i
    have hle : (y₂ k.succ) ^ 2 ≤ ∑ j : Fin m, (y₂ j.succ) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin m => (y₂ j.succ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
    exact sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _))
  intro hdot0
  rw [hGQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose] at hdot0
  change dotProduct y₁ (Jmat (m + 1) *ᵥ y₂) = 0 at hdot0
  rw [dotProduct_Jmat] at hdot0
  set c := y₁ 0 / y₂ 0
  have hsum0 : ∑ k : Fin m, (y₁ k.succ - c * y₂ k.succ) ^ 2 = 0 := by
    have hexp : ∑ k : Fin m, (y₁ k.succ - c * y₂ k.succ) ^ 2 =
        (∑ k : Fin m, (y₁ k.succ) ^ 2) - 2 * c * (∑ k : Fin m, y₁ k.succ * y₂ k.succ) +
        c ^ 2 * (∑ k : Fin m, (y₂ k.succ) ^ 2) := by
      have : ∀ k : Fin m, (y₁ k.succ - c * y₂ k.succ) ^ 2 =
          (y₁ k.succ) ^ 2 - 2 * c * (y₁ k.succ * y₂ k.succ) + c ^ 2 * (y₂ k.succ) ^ 2 := fun k => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, ← hy1_iso, ← hy2_iso]
    have hcross : ∑ k : Fin m, y₁ k.succ * y₂ k.succ = y₁ 0 * y₂ 0 := by linarith
    rw [hcross]
    dsimp [c]; field_simp [hy2_0]; ring
  have hy_eq : y₁ = c • y₂ := by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i
    · change y₁ 0 = c * y₂ 0; dsimp [c]; field_simp [hy2_0]
    · have hle : (y₁ k.succ - c * y₂ k.succ) ^ 2 ≤ ∑ j : Fin m, (y₁ j.succ - c * y₂ j.succ) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin m => (y₁ j.succ - c * y₂ j.succ) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ k)
      have h0 : y₁ k.succ - c * y₂ k.succ = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _))
      simp only [Pi.smul_apply, smul_eq_mul]; linarith
  apply hnp c
  obtain ⟨u, hu⟩ := hQ
  have h1 : u⁻¹.1 *ᵥ y₁ = u⁻¹.1 *ᵥ (c • y₂) := congrArg (u⁻¹.1 *ᵥ ·) hy_eq
  dsimp [y₁, y₂] at h1
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hu, Units.inv_mul,
    Matrix.one_mulVec, Matrix.one_mulVec] at h1
  exact h1

lemma horoballs_disjoint {m : ℕ} {G : Fin (m + 1) → Fin (m + 1) → ℤ}
    {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hQ : IsUnit Q)
    (hGQ : Matrix.of (fun i j => (G i j : ℝ)) = Q.transpose * Jmat (m + 1) * Q)
    {eps : ℝ} (heps1 : eps ≤ 1)
    {v₁ v₂ : Fin (m + 1) → ℤ} (hv1 : v₁ ≠ 0) (hv2 : v₂ ≠ 0)
    (hq1 : qform G v₁ = 0) (hq2 : qform G v₂ = 0)
    (hnp : ∀ c : ℝ, (fun i => (v₁ i : ℝ)) ≠ c • (fun i => (v₂ i : ℝ))) :
    Disjoint (Horoball Q eps v₁) (Horoball Q eps v₂) := by
  rw [Set.disjoint_left]
  intro w hw1 hw2
  have hne := isotropic_dot_ne_zero hQ hGQ hv1 hv2 hq1 hq2 hnp
  have hint : ∃ k : ℤ, dotProduct (fun i => (v₁ i : ℝ))
      (Matrix.of (fun i j => (G i j : ℝ)) *ᵥ (fun i => (v₂ i : ℝ))) = (k : ℝ) := by
    refine ⟨∑ i, ∑ j, G i j * v₁ i * v₂ j, ?_⟩
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨k, hk⟩ := hint
  have hk_ne : k ≠ 0 := by intro h0; apply hne; rw [hk, h0]; simp
  have h1 : (1 : ℝ) ≤ |dotProduct (fun i => (v₁ i : ℝ))
      (Matrix.of (fun i j => (G i j : ℝ)) *ᵥ (fun i => (v₂ i : ℝ)))| := by
    rw [hk]; exact_mod_cast Int.one_le_abs hk_ne
  have hcs := Smat_cauchy_schwarz hGQ w (fun i => (v₁ i : ℝ)) (fun i => (v₂ i : ℝ))
  have hs1 : Real.sqrt (dotProduct (fun i => (v₁ i : ℝ)) (Smat Q w *ᵥ (fun i => (v₁ i : ℝ)))) < 1 := by
    have : dotProduct (fun i => (v₁ i : ℝ)) (Smat Q w *ᵥ (fun i => (v₁ i : ℝ))) < 1 := lt_of_lt_of_le hw1 heps1
    simpa using Real.sqrt_lt_sqrt (le_of_lt ((Smat_posDef hQ w).2 _ (by
      intro h0; apply hv1; ext i; exact Int.cast_eq_zero.1 (congrFun h0 i)))) this
  have hs2 : Real.sqrt (dotProduct (fun i => (v₂ i : ℝ)) (Smat Q w *ᵥ (fun i => (v₂ i : ℝ)))) < 1 := by
    have : dotProduct (fun i => (v₂ i : ℝ)) (Smat Q w *ᵥ (fun i => (v₂ i : ℝ))) < 1 := lt_of_lt_of_le hw2 heps1
    simpa using Real.sqrt_lt_sqrt (le_of_lt ((Smat_posDef hQ w).2 _ (by
      intro h0; apply hv2; ext i; exact Int.cast_eq_zero.1 (congrFun h0 i)))) this
  nlinarith [Real.sqrt_nonneg (dotProduct (fun i => (v₁ i : ℝ)) (Smat Q w *ᵥ (fun i => (v₁ i : ℝ)))),
    Real.sqrt_nonneg (dotProduct (fun i => (v₂ i : ℝ)) (Smat Q w *ᵥ (fun i => (v₂ i : ℝ))))]

lemma horoball_boundary_path {m : ℕ} {G : Fin (m + 1) → Fin (m + 1) → ℤ}
    {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hQ : IsUnit Q)
    (hGQ : Matrix.of (fun i j => (G i j : ℝ)) = Q.transpose * Jmat (m + 1) * Q)
    {eps : ℝ} (heps : 0 < eps)
    {v : Fin (m + 1) → ℤ} (hv : v ≠ 0) (hq : qform G v = 0)
    (p q : Fin m → ℝ)
    (hp : dotProduct (fun i => (v i : ℝ)) (Smat Q p *ᵥ (fun i => (v i : ℝ))) = eps)
    (hq_eq : dotProduct (fun i => (v i : ℝ)) (Smat Q q *ᵥ (fun i => (v i : ℝ))) = eps) :
    ∃ α : ℝ → (Fin m → ℝ), Continuous α ∧ α 0 = p ∧ α 1 = q ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dotProduct (fun i => (v i : ℝ)) (Smat Q (α t) *ᵥ (fun i => (v i : ℝ))) = eps := by
  let y_raw := Q *ᵥ (fun i => (v i : ℝ))
  have hy_raw_ne : y_raw ≠ 0 := by
    intro h0; apply hv
    obtain ⟨u, hu⟩ := hQ
    have : u⁻¹.1 *ᵥ y_raw = 0 := by rw [h0, Matrix.mulVec_zero]
    dsimp [y_raw] at this
    rw [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec] at this
    ext i; exact Int.cast_eq_zero.1 (congrFun this i)
  have hy_raw_iso : (y_raw 0) ^ 2 = ∑ k : Fin m, (y_raw k.succ) ^ 2 := by
    have h := qform_eq_dotProduct G v
    rw [hq, Int.cast_zero, hGQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h
    change (0 : ℝ) = dotProduct y_raw (Jmat (m + 1) *ᵥ y_raw) at h
    rw [dotProduct_Jmat] at h
    have hsum : ∑ k : Fin m, y_raw k.succ * y_raw k.succ = ∑ k : Fin m, (y_raw k.succ) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by ring
    nlinarith
  have hy_raw_0 : y_raw 0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hy_raw_iso
    apply hy_raw_ne; ext i
    refine Fin.cases h0 (fun k => ?_) i
    have hle : (y_raw k.succ) ^ 2 ≤ ∑ j : Fin m, (y_raw j.succ) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin m => (y_raw j.succ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
    exact sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _))
  let sgn : ℝ := if 0 < y_raw 0 then 1 else -1
  let y : Fin (m + 1) → ℝ := sgn • y_raw
  have hy0_pos : 0 < y 0 := by
    dsimp [y, sgn]; split_ifs with h0
    · simpa using h0
    · simp only [neg_one_mul]; exact neg_pos.2 (lt_of_le_of_ne (le_of_not_gt h0) hy_raw_0)
  have hy_iso : (y 0) ^ 2 = ∑ k : Fin m, (y k.succ) ^ 2 := by
    dsimp [y]
    have hs2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    simp only [mul_pow, hs2, one_mul]
    exact hy_raw_iso
  let e : Fin m → ℝ := fun k => y k.succ / y 0
  have he_norm : ∑ k : Fin m, (e k) ^ 2 = 1 := by
    dsimp [e]
    simp_rw [div_pow, ← Finset.sum_div, ← hy_iso]
    exact div_self (ne_of_gt (sq_pos_of_pos hy0_pos))
  set r : ℝ := Real.sqrt (eps / 2) / y 0
  have hr_pos : 0 < r := div_pos (Real.sqrt_pos.2 (by linarith)) hy0_pos
  have hchar : ∀ w : Fin m → ℝ,
      dotProduct (fun i => (v i : ℝ)) (Smat Q w *ᵥ (fun i => (v i : ℝ))) = eps ↔
      ∑ k : Fin m, w k * e k =
        (1 - r ^ 2 + ∑ k : Fin m, (w k - (∑ j, w j * e j) * e k) ^ 2) / (2 * r) := by
    intro w
    have hquad : dotProduct (fun i => (v i : ℝ)) (Smat Q w *ᵥ (fun i => (v i : ℝ))) =
        2 * (y 0 * (Real.sqrt (1 + ∑ k, (w k) ^ 2) - ∑ k, w k * e k)) ^ 2 := by
      dsimp [Smat]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, dotProduct_Hmat]
      have hJ0 : dotProduct y_raw (Jmat (m + 1) *ᵥ y_raw) = 0 := by
        have h := qform_eq_dotProduct G v
        rw [hq, Int.cast_zero, hGQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h
        exact h.symm
      change 2 * (dotProduct y_raw (Jmat (m + 1) *ᵥ uHyp w)) ^ 2 +
        dotProduct y_raw (Jmat (m + 1) *ᵥ y_raw) = _
      rw [hJ0, add_zero]
      have hs2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      have hdot_y : dotProduct y (Jmat (m + 1) *ᵥ uHyp w) =
          -(y 0 * (Real.sqrt (1 + ∑ k, (w k) ^ 2) - ∑ k, w k * e k)) := by
        rw [dotProduct_Jmat]
        simp only [uHyp, Fin.cons_zero, Fin.cons_succ]
        have hsum : y 0 * ∑ k : Fin m, w k * e k = ∑ k : Fin m, y k.succ * w k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [e]; field_simp [ne_of_gt hy0_pos]
        linarith
      have hdy : (dotProduct y_raw (Jmat (m + 1) *ᵥ uHyp w)) ^ 2 =
          (dotProduct y (Jmat (m + 1) *ᵥ uHyp w)) ^ 2 := by
        dsimp [y]; rw [smul_dotProduct, smul_eq_mul, mul_pow, hs2, one_mul]
      rw [hdy, hdot_y]; ring
    set s := ∑ k : Fin m, w k * e k
    set wperp2 := ∑ k : Fin m, (w k - s * e k) ^ 2
    have hpyth : ∑ k : Fin m, (w k) ^ 2 = s ^ 2 + wperp2 := by
      dsimp [wperp2]
      have : ∀ k : Fin m, (w k - s * e k) ^ 2 = (w k) ^ 2 - 2 * s * (w k * e k) + s ^ 2 * (e k) ^ 2 :=
        fun k => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, he_norm]
      change _ = s ^ 2 + (∑ k, (w k) ^ 2 - 2 * s * s + s ^ 2 * 1)
      ring
    have hdiff_pos : 0 < Real.sqrt (1 + ∑ k, (w k) ^ 2) - s := by
      have h1 : s ^ 2 ≤ ∑ k, (w k) ^ 2 := by
        rw [hpyth]; linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => sq_nonneg (w k - s * e k))]
      have h2 : |s| < Real.sqrt (1 + ∑ k, (w k) ^ 2) := by
        have hsq : |s| ^ 2 < 1 + ∑ k, (w k) ^ 2 := by rw [sq_abs]; linarith
        have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
        rwa [Real.sqrt_sq (abs_nonneg s)] at this
      linarith [le_abs_self s]
    rw [hquad]
    constructor
    · intro h
      have hsq : (Real.sqrt (1 + ∑ k, (w k) ^ 2) - s) ^ 2 = r ^ 2 := by
        dsimp [r]
        rw [div_pow, Real.sq_sqrt (by linarith)]
        have hy2 : (y 0) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hy0_pos)
        field_simp [hy2]; linarith
      have heq_r : Real.sqrt (1 + ∑ k, (w k) ^ 2) - s = r := by
        have := sq_eq_sq₀ (le_of_lt hdiff_pos) (le_of_lt hr_pos) |>.1 hsq
        exact this
      have hsr : (s + r) ^ 2 = 1 + s ^ 2 + wperp2 := by
        rw [← heq_r]
        have : s + (Real.sqrt (1 + ∑ k, (w k) ^ 2) - s) = Real.sqrt (1 + ∑ k, (w k) ^ 2) := by ring
        rw [this, Real.sq_sqrt (by linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => sq_nonneg (w k))]), hpyth]
        ring
      field_simp [ne_of_gt hr_pos]; linarith
    · intro h
      have h2rs : 2 * r * s = 1 - r ^ 2 + wperp2 := by
        have := (eq_div_iff (by linarith : 2 * r ≠ 0)).1 h
        linarith
      have hsr_pos : 0 < s + r := by
        have h1 : 2 * r * (s + r) = 1 + r ^ 2 + wperp2 := by linarith
        have hwp : 0 ≤ wperp2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
      have hsr_sq : (s + r) ^ 2 = 1 + ∑ k, (w k) ^ 2 := by rw [hpyth]; linarith
      have hsqrt : Real.sqrt (1 + ∑ k, (w k) ^ 2) = s + r := by
        rw [← hsr_sq, Real.sqrt_sq (le_of_lt hsr_pos)]
      rw [hsqrt]
      have : s + r - s = r := by ring
      rw [this]
      dsimp [r]
      have hy0_ne : y 0 ≠ 0 := ne_of_gt hy0_pos
      have hr2 : (y 0 * (Real.sqrt (eps / 2) / y 0)) ^ 2 = eps / 2 := by
        rw [mul_div_cancel₀ _ hy0_ne, Real.sq_sqrt (by linarith)]
      rw [hr2]; ring
  let p_perp : Fin m → ℝ := fun k => p k - (∑ j, p j * e j) * e k
  let q_perp : Fin m → ℝ := fun k => q k - (∑ j, q j * e j) * e k
  let w_perp : ℝ → Fin m → ℝ := fun t k => (1 - t) * p_perp k + t * q_perp k
  let s_fun : ℝ → ℝ := fun t => (1 - r ^ 2 + ∑ k, (w_perp t k) ^ 2) / (2 * r)
  let α : ℝ → Fin m → ℝ := fun t k => s_fun t * e k + w_perp t k
  have hperp_ortho : ∀ t, ∑ k, w_perp t k * e k = 0 := by
    intro t
    have hp0 : ∑ k, p_perp k * e k = 0 := by
      dsimp [p_perp]; simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      have : ∑ k, e k * e k = 1 := by
        simpa [sq] using he_norm
      rw [this]; ring
    have hq0 : ∑ k, q_perp k * e k = 0 := by
      dsimp [q_perp]; simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      have : ∑ k, e k * e k = 1 := by simpa [sq] using he_norm
      rw [this]; ring
    dsimp [w_perp]
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hp0, hq0]; ring
  refine ⟨α, ?_, ?_, ?_, ?_⟩
  · refine continuous_pi fun k => ?_
    have hwp : Continuous (fun t => w_perp t k) :=
      ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
    have hsf : Continuous s_fun :=
      (continuous_const.add (continuous_finsetSum _ fun j _ =>
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).pow 2)).div_const _
    exact (hsf.mul continuous_const).add hwp
  · have hsp : s_fun 0 = ∑ j, p j * e j := by
      have h := (hchar p).1 hp
      dsimp [s_fun, w_perp]; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact h.symm
    ext k
    dsimp [α]; rw [hsp]; dsimp [w_perp, p_perp]; ring
  · have hsq : s_fun 1 = ∑ j, q j * e j := by
      have h := (hchar q).1 hq_eq
      dsimp [s_fun, w_perp]; simp only [sub_self, zero_mul, one_mul, zero_add]; exact h.symm
    ext k
    dsimp [α]; rw [hsq]; dsimp [w_perp, q_perp]; ring
  · intro t _
    rw [hchar (α t)]
    have hdot : ∑ k, α t k * e k = s_fun t := by
      dsimp [α]
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      have : ∑ k, e k * e k = 1 := by simpa [sq] using he_norm
      rw [this, hperp_ortho t]; ring
    rw [hdot]
    have hsub : ∀ k, α t k - s_fun t * e k = w_perp t k := fun k => by dsimp [α]; ring
    simp_rw [hsub]; rfl

lemma thickPart_path_connected {m : ℕ} {G : Fin (m + 1) → Fin (m + 1) → ℤ}
    {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hQ : IsUnit Q)
    (hGQ : Matrix.of (fun i j => (G i j : ℝ)) = Q.transpose * Jmat (m + 1) * Q)
    {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    (w0 w1 : Fin m → ℝ) (hw0 : w0 ∈ ThickPart Q eps) (hw1 : w1 ∈ ThickPart Q eps) :
    ∃ γ : ℝ → (Fin m → ℝ), Continuous γ ∧ γ 0 = w0 ∧ γ 1 = w1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ ThickPart Q eps := by
  let σ : ℝ → Fin m → ℝ := fun t k => (1 - t) * w0 k + t * w1 k
  have hσ_cont : Continuous σ :=
    continuous_pi fun k =>
      ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
  -- Uniform lower bound on Smat Q (σ t) on [0, 1]
  have hex_unif : ∃ μ : ℝ, 0 < μ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : Fin (m + 1) → ℝ,
      μ * ∑ i, (x i) ^ 2 ≤ dotProduct x (Smat Q (σ t) *ᵥ x) := by
    let sph : Set (Fin (m + 1) → ℝ) := { x | ∑ i, (x i) ^ 2 = 1 }
    have hsph_comp : IsCompact sph := by
      have hclosed : IsClosed sph := isClosed_eq
        (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const
      have hsub : sph ⊆ Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
        intro x hx i _
        have h1 : (x i) ^ 2 ≤ 1 := by
          have hx' : ∑ j, (x j) ^ 2 = 1 := hx
          have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (x j)) (Finset.mem_univ i)
          linarith
        have h2 : |x i| ≤ 1 := by nlinarith [sq_abs (x i), abs_nonneg (x i)]
        exact abs_le.1 h2
      exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
    have hsph_ne : sph.Nonempty := by
      refine ⟨fun i => if i = 0 then 1 else 0, ?_⟩
      simp [sph]
    let f : ℝ × (Fin (m + 1) → ℝ) → ℝ := fun p => dotProduct p.2 (Smat Q (σ p.1) *ᵥ p.2)
    have hf_cont : Continuous f := by
      have heq : f = fun p =>
          2 * (dotProduct (Q *ᵥ p.2) (Jmat (m + 1) *ᵥ uHyp (σ p.1))) ^ 2 +
          dotProduct (Q *ᵥ p.2) (Jmat (m + 1) *ᵥ (Q *ᵥ p.2)) := by
        funext p; dsimp [f, Smat]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, dotProduct_Hmat]
      rw [heq]
      have hQx : Continuous (fun p : ℝ × (Fin (m + 1) → ℝ) => Q *ᵥ p.2) :=
        continuous_pi fun i => by
          simp only [Matrix.mulVec, dotProduct]
          exact continuous_finsetSum _ fun j _ =>
            continuous_const.mul ((continuous_apply j).comp continuous_snd)
      have hJu : Continuous (fun p : ℝ × (Fin (m + 1) → ℝ) => Jmat (m + 1) *ᵥ uHyp (σ p.1)) :=
        continuous_pi fun i => by
          simp only [Matrix.mulVec, dotProduct]
          exact continuous_finsetSum _ fun j _ =>
            continuous_const.mul ((continuous_apply j).comp (continuous_uHyp.comp (hσ_cont.comp continuous_fst)))
      have hJQ : Continuous (fun p : ℝ × (Fin (m + 1) → ℝ) => Jmat (m + 1) *ᵥ (Q *ᵥ p.2)) :=
        continuous_pi fun i => by
          simp only [Matrix.mulVec, dotProduct]
          exact continuous_finsetSum _ fun j _ =>
            continuous_const.mul ((continuous_apply j).comp hQx)
      exact (continuous_const.mul ((continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp hQx).mul ((continuous_apply i).comp hJu)).pow 2)).add
        (continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp hQx).mul ((continuous_apply i).comp hJQ))
    have hprod_comp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ sph) := isCompact_Icc.prod hsph_comp
    have hprod_ne : (Set.Icc (0 : ℝ) 1 ×ˢ sph).Nonempty := ⟨⟨0, hsph_ne.some⟩, ⟨by norm_num, by norm_num⟩, hsph_ne.some_mem⟩
    obtain ⟨p0, hp0_mem, hp0_min⟩ := hprod_comp.exists_isMinOn hprod_ne hf_cont.continuousOn
    have hμ_pos : 0 < f p0 := by
      apply (Smat_posDef hQ (σ p0.1)).2
      intro h0
      have := hp0_mem.2
      simp [sph, h0] at this
    refine ⟨f p0, hμ_pos, fun t ht x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp [dotProduct]
    · set r := Real.sqrt (∑ i, (x i) ^ 2)
      have hr_pos : 0 < r := by
        apply Real.sqrt_pos.2
        have ⟨i0, hi0⟩ : ∃ i, x i ≠ 0 := by
          by_contra hall; push Not at hall; exact hx (funext hall)
        have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (x j)) (Finset.mem_univ i0)
        linarith [sq_pos_of_ne_zero hi0]
      let u : Fin (m + 1) → ℝ := (1 / r) • x
      have hu_mem : u ∈ sph := by
        dsimp [sph, u]
        simp only [mul_pow, ← Finset.mul_sum, one_div, inv_pow]
        have hr2 : r ^ 2 = ∑ i, (x i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [hr2]
        have hne : ∑ i, (x i) ^ 2 ≠ 0 := by
          have : 0 < r ^ 2 := sq_pos_of_pos hr_pos; linarith
        exact inv_mul_cancel₀ hne
      have hmin : f p0 ≤ f (t, u) := hp0_min ⟨ht, hu_mem⟩
      have hscale : f (t, u) = (1 / r ^ 2) * dotProduct x (Smat Q (σ t) *ᵥ x) := by
        dsimp [f, u]
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      rw [hscale] at hmin
      have hr2 : r ^ 2 = ∑ i, (x i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h1 : f p0 * r ^ 2 ≤ dotProduct x (Smat Q (σ t) *ᵥ x) := by
        have hpos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
        have := mul_le_mul_of_nonneg_right hmin (le_of_lt hpos)
        have hcancel : 1 / r ^ 2 * dotProduct x (Smat Q (σ t) *ᵥ x) * r ^ 2 =
            dotProduct x (Smat Q (σ t) *ᵥ x) := by field_simp [ne_of_gt hpos]
        linarith
      rw [hr2] at h1; exact h1
  obtain ⟨μ, hμ_pos, hμ_le⟩ := hex_unif
  let B_box : ℕ := Nat.ceil (Real.sqrt (eps / μ)) + 1
  let badFinset : Finset (Fin (m + 1) → ℤ) :=
    (Fintype.piFinset (fun _ : Fin (m + 1) => Finset.Icc (-(B_box : ℤ)) (B_box : ℤ))).filter
      (fun v => v ≠ 0 ∧ qform G v = 0 ∧ Finset.univ.gcd (fun i => (v i).natAbs) = 1)
  have hσ_cover : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      σ t ∈ ThickPart Q eps ∪ ⋃ v ∈ badFinset, Horoball Q eps v := by
    intro t ht
    by_cases hT : σ t ∈ ThickPart Q eps
    · exact Or.inl hT
    · right
      simp only [ThickPart, Set.mem_ofPred_eq, not_forall, not_le] at hT
      obtain ⟨v0, hv0_ne, hv0_lt⟩ := hT
      let g : ℕ := Finset.univ.gcd (fun i => (v0 i).natAbs)
      have hg_pos : 0 < g := by
        by_contra h0
        have hg0 : g = 0 := Nat.eq_zero_of_not_pos h0
        apply hv0_ne; ext i
        have : g ∣ (v0 i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
        rw [hg0, zero_dvd_iff] at this
        exact Int.natAbs_eq_zero.1 this
      let v : Fin (m + 1) → ℤ := fun i => v0 i / (g : ℤ)
      have hv_mul : ∀ i, (g : ℤ) * v i = v0 i := fun i =>
        Int.mul_ediv_cancel' (Int.natCast_dvd.2 (Finset.gcd_dvd (Finset.mem_univ i)))
      have hv_ne : v ≠ 0 := by
        intro h0; apply hv0_ne; ext i; rw [← hv_mul i, h0]; simp
      have hv_prim : Finset.univ.gcd (fun i => (v i).natAbs) = 1 := by
        set g' := Finset.univ.gcd (fun i => (v i).natAbs)
        have h1 : ∀ i, g * g' ∣ (v0 i).natAbs := by
          intro i
          have hd : g' ∣ (v i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
          have hmul : (v0 i).natAbs = g * (v i).natAbs := by
            rw [← hv_mul i, Int.natAbs_mul, Int.natAbs_natCast]
          rw [hmul]; exact Nat.mul_dvd_mul_left g hd
        have h2 : g * g' ∣ g := Finset.dvd_gcd (fun i _ => h1 i)
        have h3 : g * g' ≤ g := Nat.le_of_dvd hg_pos h2
        have hg'_pos : 0 < g' := by
          by_contra h0; have hg'0 : g' = 0 := Nat.eq_zero_of_not_pos h0
          apply hv_ne; ext i
          have : g' ∣ (v i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
          rw [hg'0, zero_dvd_iff] at this; exact Int.natAbs_eq_zero.1 this
        nlinarith
      have hv_lt : dotProduct (fun i => (v i : ℝ)) (Smat Q (σ t) *ᵥ (fun i => (v i : ℝ))) < eps := by
        have hv0_eq : (fun i => (v0 i : ℝ)) = (g : ℝ) • (fun i => (v i : ℝ)) := by
          ext i; simp only [Pi.smul_apply, smul_eq_mul]; exact_mod_cast (hv_mul i).symm
        have hq : dotProduct (fun i => (v0 i : ℝ)) (Smat Q (σ t) *ᵥ (fun i => (v0 i : ℝ))) =
            (g : ℝ) ^ 2 * dotProduct (fun i => (v i : ℝ)) (Smat Q (σ t) *ᵥ (fun i => (v i : ℝ))) := by
          rw [hv0_eq, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
          ring
        have hg1 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
          nlinarith
        have hpos : 0 < dotProduct (fun i => (v i : ℝ)) (Smat Q (σ t) *ᵥ (fun i => (v i : ℝ))) :=
          (Smat_posDef hQ (σ t)).2 _ (by intro h0; apply hv_ne; ext i; exact Int.cast_eq_zero.1 (congrFun h0 i))
        nlinarith
      have hv_iso : qform G v = 0 := by
        by_contra hq_ne
        have h1 : (1 : ℝ) ≤ |(qform G v : ℝ)| := by exact_mod_cast Int.one_le_abs hq_ne
        rw [qform_eq_dotProduct] at h1
        have hcs := Smat_cauchy_schwarz hGQ (σ t) (fun i => (v i : ℝ)) (fun i => (v i : ℝ))
        rw [Real.mul_self_sqrt (le_of_lt ((Smat_posDef hQ (σ t)).2 _ (by
          intro h0; apply hv_ne; ext i; exact Int.cast_eq_zero.1 (congrFun h0 i))))] at hcs
        linarith
      have hv_mem : v ∈ badFinset := by
        simp only [badFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
        refine ⟨fun i => ?_, hv_ne, hv_iso, hv_prim⟩
        have hlow := hμ_le t ht (fun j => (v j : ℝ))
        have hvi : (v i : ℝ) ^ 2 ≤ ∑ j, (v j : ℝ) ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin (m + 1) => (v j : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        have hsq : (v i : ℝ) ^ 2 < eps / μ := by
          rw [lt_div_iff₀ hμ_pos]; nlinarith
        have habs : |(v i : ℝ)| < (B_box : ℝ) := by
          have h1 : |(v i : ℝ)| < Real.sqrt (eps / μ) := by
            have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
            simpa [Real.sqrt_sq_eq_abs] using this
          have h2 : Real.sqrt (eps / μ) ≤ (Nat.ceil (Real.sqrt (eps / μ)) : ℝ) := Nat.le_ceil _
          dsimp [B_box]; push_cast; linarith
        have hnat : ((v i).natAbs : ℝ) < (B_box : ℝ) := by
          rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]; exact habs
        have hnat' : (v i).natAbs < B_box := by exact_mod_cast hnat
        omega
      exact Set.mem_biUnion hv_mem hv_lt
  -- Induction on finite set of horoballs
  have hind : ∀ F : Finset (Fin (m + 1) → ℤ),
      (∀ v ∈ F, v ≠ 0 ∧ qform G v = 0 ∧ Finset.univ.gcd (fun i => (v i).natAbs) = 1) →
      ∀ γ : ℝ → (Fin m → ℝ), Continuous γ → γ 0 = w0 → γ 1 = w1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ ThickPart Q eps ∪ ⋃ v ∈ F, Horoball Q eps v) →
      ∃ γ' : ℝ → (Fin m → ℝ), Continuous γ' ∧ γ' 0 = w0 ∧ γ' 1 = w1 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ' t ∈ ThickPart Q eps := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _ γ hγ h0 h1 hcov
      refine ⟨γ, hγ, h0, h1, fun t ht => ?_⟩
      simpa using hcov t ht
    | @insert v F hvF ih =>
      intro hF γ hγ h0 h1 hcov
      have hv_prop := hF v (Finset.mem_insert_self v F)
      have hF_prop : ∀ u ∈ F, u ≠ 0 ∧ qform G u = 0 ∧ Finset.univ.gcd (fun i => (u i).natAbs) = 1 :=
        fun u hu => hF u (Finset.mem_insert_of_mem hu)
      by_cases hhit : ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Horoball Q eps v
      · let S_hit : Set ℝ := { t ∈ Set.Icc (0 : ℝ) 1 | γ t ∈ Horoball Q eps v }
        have hS_ne : S_hit.Nonempty := by obtain ⟨t, ht, htv⟩ := hhit; exact ⟨t, ht, htv⟩
        have hS_bddB : BddBelow S_hit := ⟨0, fun t ht => ht.1.1⟩
        have hS_bddA : BddAbove S_hit := ⟨1, fun t ht => ht.1.2⟩
        set t1 := sInf S_hit
        set t2 := sSup S_hit
        have ht1_le_t2 : t1 ≤ t2 := le_trans (csInf_le hS_bddB hS_ne.some_mem) (le_csSup hS_bddA hS_ne.some_mem)
        have ht1_Icc : t1 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_csInf hS_ne (fun t ht => ht.1.1), le_trans (csInf_le hS_bddB hS_ne.some_mem) hS_ne.some_mem.1.2⟩
        have ht2_Icc : t2 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans hS_ne.some_mem.1.1 (le_csSup hS_bddA hS_ne.some_mem), csSup_le hS_ne (fun t ht => ht.1.2)⟩
        let g : ℝ → ℝ := fun t => dotProduct (fun i => (v i : ℝ)) (Smat Q (γ t) *ᵥ (fun i => (v i : ℝ)))
        have hg_cont : Continuous g := (continuous_Smat_quad Q _).comp hγ
        have ht1_eq : g t1 = eps := by
          have hle : g t1 ≤ eps := by
            by_contra hgt
            push Not at hgt
            have hopen : IsOpen { t | eps < g t } := isOpen_lt continuous_const hg_cont
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen t1 hgt
            have hlt : t1 < t1 + δ := by linarith
            obtain ⟨s, hs_mem, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt
            have hs_ge : t1 ≤ s := csInf_le hS_bddB hs_mem
            have hdist : dist s t1 < δ := by
              rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
            have hgt' : eps < g s := hball hdist
            have hlt' : g s < eps := hs_mem.2
            linarith
          have hge : eps ≤ g t1 := by
            by_contra hlt
            push Not at hlt
            have ht1_pos : 0 < t1 := by
              by_contra h0'; have ht10 : t1 = 0 := le_antisymm (le_of_not_gt h0') ht1_Icc.1
              rw [ht10] at hlt
              have : eps ≤ g 0 := by dsimp [g]; rw [h0]; exact hw0 v hv_prop.1
              linarith
            have hopen : IsOpen { t | g t < eps } := isOpen_lt hg_cont continuous_const
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen t1 hlt
            set s := max 0 (t1 - δ / 2)
            have hs_lt : s < t1 := max_lt ht1_pos (by linarith)
            have hs_dist : dist s t1 < δ := by
              rw [Real.dist_eq, abs_of_neg (by linarith)]
              have : t1 - δ / 2 ≤ s := le_max_right _ _
              linarith
            have hs_mem : s ∈ S_hit := ⟨⟨le_max_left _ _, le_trans (le_of_lt hs_lt) ht1_Icc.2⟩, hball hs_dist⟩
            have := csInf_le hS_bddB hs_mem
            linarith
          linarith
        have ht2_eq : g t2 = eps := by
          have hle : g t2 ≤ eps := by
            by_contra hgt
            push Not at hgt
            have hopen : IsOpen { t | eps < g t } := isOpen_lt continuous_const hg_cont
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen t2 hgt
            obtain ⟨s, hs_mem, hs_gt⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : t2 - δ < t2)
            have hs_le : s ≤ t2 := le_csSup hS_bddA hs_mem
            have hdist : dist s t2 < δ := by
              rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
            have hgt' : eps < g s := hball hdist
            have hlt' : g s < eps := hs_mem.2
            linarith
          have hge : eps ≤ g t2 := by
            by_contra hlt
            push Not at hlt
            have ht2_lt1 : t2 < 1 := by
              by_contra h1'; have ht21 : t2 = 1 := le_antisymm ht2_Icc.2 (le_of_not_gt h1')
              rw [ht21] at hlt
              have : eps ≤ g 1 := by dsimp [g]; rw [h1]; exact hw1 v hv_prop.1
              linarith
            have hopen : IsOpen { t | g t < eps } := isOpen_lt hg_cont continuous_const
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen t2 hlt
            set s := min 1 (t2 + δ / 2)
            have hs_gt : t2 < s := lt_min ht2_lt1 (by linarith)
            have hs_dist : dist s t2 < δ := by
              rw [Real.dist_eq, abs_of_pos (by linarith)]
              have : s ≤ t2 + δ / 2 := min_le_right _ _
              linarith
            have hs_mem : s ∈ S_hit := ⟨⟨le_trans ht2_Icc.1 (le_of_lt hs_gt), min_le_left _ _⟩, hball hs_dist⟩
            have := le_csSup hS_bddA hs_mem
            linarith
          linarith
        have ht1_lt_t2 : t1 < t2 := by
          obtain ⟨s, hs⟩ := hS_ne
          have h1 : t1 ≤ s := csInf_le hS_bddB hs
          have h2 : s ≤ t2 := le_csSup hS_bddA hs
          have hne : t1 ≠ s := by
            intro heq; rw [heq] at ht1_eq
            have hgs : g s < eps := hs.2
            exact ne_of_lt hgs ht1_eq
          exact lt_of_lt_of_le (lt_of_le_of_ne h1 hne) h2
        obtain ⟨α, hα_cont, hα0, hα1, hα_eq⟩ :=
          horoball_boundary_path hQ hGQ heps hv_prop.1 hv_prop.2.1 (γ t1) (γ t2) ht1_eq ht2_eq
        let γ_new : ℝ → Fin m → ℝ := fun t =>
          if t ≤ t1 then γ t
          else if t ≤ t2 then α ((t - t1) / (t2 - t1))
          else γ t
        have hγ_new_cont : Continuous γ_new := by
          have h1 : ContinuousOn (fun t => γ t) (Set.Iic t1) := hγ.continuousOn
          have h2 : ContinuousOn (fun t => α ((t - t1) / (t2 - t1))) (Set.Icc t1 t2) :=
            (hα_cont.comp ((continuous_id.sub continuous_const).div_const _)).continuousOn
          have h3 : ContinuousOn (fun t => γ t) (Set.Ici t2) := hγ.continuousOn
          have hleft : Continuous (fun t => if t ≤ t1 then γ t else α ((t - t1) / (t2 - t1))) := by
            refine Continuous.if_le hγ (hα_cont.comp ((continuous_id.sub continuous_const).div_const _))
              continuous_id continuous_const ?_
            intro t ht; rw [ht, sub_self, zero_div, hα0]
          have hfull : γ_new = fun t =>
              if t ≤ t2 then (if t ≤ t1 then γ t else α ((t - t1) / (t2 - t1))) else γ t := by
            funext t; dsimp [γ_new]
            by_cases h1' : t ≤ t1
            · rw [if_pos h1', if_pos (le_trans h1' (le_of_lt ht1_lt_t2)), if_pos h1']
            · rw [if_neg h1']; split_ifs <;> simp
          rw [hfull]
          refine Continuous.if_le hleft hγ continuous_id continuous_const ?_
          intro t ht
          have hnt : ¬ (t ≤ t1) := by linarith
          rw [if_neg hnt, ht, div_self (by linarith), hα1]
        have hγ_new_0 : γ_new 0 = w0 := by
          dsimp [γ_new]; rw [if_pos ht1_Icc.1, h0]
        have hγ_new_1 : γ_new 1 = w1 := by
          dsimp [γ_new]
          by_cases h11 : 1 ≤ t1
          · exfalso; linarith [ht2_Icc.2]
          · rw [if_neg h11]
            by_cases h12 : 1 ≤ t2
            · have ht21 : t2 = 1 := le_antisymm ht2_Icc.2 h12
              rw [if_pos h12, ← ht21, div_self (by linarith), hα1, ht21, h1]
            · rw [if_neg h12, h1]
        have hbd_in_T : ∀ w : Fin m → ℝ,
            dotProduct (fun i => (v i : ℝ)) (Smat Q w *ᵥ (fun i => (v i : ℝ))) = eps →
            w ∈ ThickPart Q eps := by
          intro w hw u hu
          by_contra hlt
          push Not at hlt
          have hu_iso : qform G u = 0 := by
            by_contra hq_ne
            have h1 : (1 : ℝ) ≤ |(qform G u : ℝ)| := by exact_mod_cast Int.one_le_abs hq_ne
            rw [qform_eq_dotProduct] at h1
            have hcs := Smat_cauchy_schwarz hGQ w (fun i => (u i : ℝ)) (fun i => (u i : ℝ))
            rw [Real.mul_self_sqrt (le_of_lt ((Smat_posDef hQ w).2 _ (by
              intro h0; apply hu; ext i; exact Int.cast_eq_zero.1 (congrFun h0 i))))] at hcs
            linarith
          by_cases hprop : ∃ c : ℝ, (fun i => (u i : ℝ)) = c • (fun i => (v i : ℝ))
          · obtain ⟨c, hc⟩ := hprop
            have hquad_u : dotProduct (fun i => (u i : ℝ)) (Smat Q w *ᵥ (fun i => (u i : ℝ))) =
                c ^ 2 * eps := by
              rw [hc, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hw]
              ring
            have hc_lt1 : c ^ 2 < 1 := by nlinarith
            have ⟨i0, hi0⟩ : ∃ i, v i ≠ 0 := by
              by_contra hall; push Not at hall; exact hv_prop.1 (funext hall)
            have hc_rat : c = (u i0 : ℝ) / (v i0 : ℝ) := by
              have h0 := congrFun hc i0
              simp only [Pi.smul_apply, smul_eq_mul] at h0
              have hv0 : (v i0 : ℝ) ≠ 0 := by exact_mod_cast hi0
              field_simp [hv0]; linarith
            let qrat : ℚ := (u i0 : ℚ) / (v i0 : ℚ)
            have hc_q : c = (qrat : ℝ) := by
              rw [hc_rat]; push_cast [qrat]; rfl
            have hq_mul : ∀ i, (qrat.den : ℤ) * u i = qrat.num * v i := by
              intro i
              have hi := congrFun hc i
              simp only [Pi.smul_apply, smul_eq_mul, hc_q] at hi
              have hqR : (qrat : ℝ) = (qrat.num : ℝ) / (qrat.den : ℝ) := by
                exact_mod_cast (Rat.num_div_den qrat).symm
              rw [hqR] at hi
              have hden : (qrat.den : ℝ) ≠ 0 := by exact_mod_cast qrat.den_nz
              have hR : (qrat.den : ℝ) * (u i : ℝ) = (qrat.num : ℝ) * (v i : ℝ) := by
                field_simp [hden] at hi; linarith
              exact_mod_cast hR
            have hden_dvd : ∀ i, qrat.den ∣ (v i).natAbs := by
              intro i
              have h1 : qrat.den ∣ qrat.num.natAbs * (v i).natAbs := by
                refine ⟨(u i).natAbs, ?_⟩
                have := congrArg Int.natAbs (hq_mul i)
                simpa [Int.natAbs_mul, Int.natAbs_natCast] using this.symm
              exact qrat.reduced.symm.dvd_of_dvd_mul_left h1
            have hden1 : qrat.den = 1 := by
              have hdvd : qrat.den ∣ Finset.univ.gcd (fun i => (v i).natAbs) :=
                Finset.dvd_gcd (fun i _ => hden_dvd i)
              rw [hv_prop.2.2] at hdvd
              exact Nat.eq_one_of_dvd_one hdvd
            have hnum_ne : qrat.num ≠ 0 := by
              intro h0
              apply hu; ext i
              have := hq_mul i; rw [h0, zero_mul, hden1] at this; simp only [Pi.zero_apply]; omega
            have hc_ge1 : (1 : ℝ) ≤ |c| := by
              rw [hc_q]
              have hqR : (qrat : ℝ) = (qrat.num : ℝ) / (qrat.den : ℝ) := by
                exact_mod_cast (Rat.num_div_den qrat).symm
              rw [hqR, hden1, Nat.cast_one, div_one]
              exact_mod_cast Int.one_le_abs hnum_ne
            nlinarith [sq_abs c, abs_nonneg c]
          · push Not at hprop
            have hne := isotropic_dot_ne_zero hQ hGQ hu hv_prop.1 hu_iso hv_prop.2.1 hprop
            have hint : ∃ k : ℤ, dotProduct (fun i => (u i : ℝ))
                (Matrix.of (fun i j => (G i j : ℝ)) *ᵥ (fun i => (v i : ℝ))) = (k : ℝ) := by
              refine ⟨∑ i, ∑ j, G i j * u i * v j, ?_⟩
              simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
              push_cast
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            obtain ⟨k, hk⟩ := hint
            have hk_ne : k ≠ 0 := by intro h0; apply hne; rw [hk, h0]; simp
            have h1 : (1 : ℝ) ≤ |dotProduct (fun i => (u i : ℝ))
                (Matrix.of (fun i j => (G i j : ℝ)) *ᵥ (fun i => (v i : ℝ)))| := by
              rw [hk]; exact_mod_cast Int.one_le_abs hk_ne
            have hcs := Smat_cauchy_schwarz hGQ w (fun i => (u i : ℝ)) (fun i => (v i : ℝ))
            rw [hw] at hcs
            have hs1 : Real.sqrt (dotProduct (fun i => (u i : ℝ)) (Smat Q w *ᵥ (fun i => (u i : ℝ)))) < 1 := by
              simpa using Real.sqrt_lt_sqrt (le_of_lt ((Smat_posDef hQ w).2 _ (by
                intro h0; apply hu; ext i; exact Int.cast_eq_zero.1 (congrFun h0 i)))) (lt_of_lt_of_le hlt heps1)
            have hs2 : Real.sqrt eps ≤ 1 := by simpa using Real.sqrt_le_sqrt heps1
            nlinarith [Real.sqrt_nonneg eps, Real.sqrt_nonneg (dotProduct (fun i => (u i : ℝ)) (Smat Q w *ᵥ (fun i => (u i : ℝ))))]
        refine ih hF_prop γ_new hγ_new_cont hγ_new_0 hγ_new_1 fun t ht => ?_
        dsimp [γ_new]
        by_cases ht1 : t ≤ t1
        · rw [if_pos ht1]
          rcases hcov t ht with hT | hU
          · exact Or.inl hT
          · simp only [Finset.mem_insert, Set.mem_iUnion] at hU
            obtain ⟨u, hu_mem, htu⟩ := hU
            rcases hu_mem with rfl | huF
            · exfalso
              have hlt : t1 ≤ t := csInf_le hS_bddB ⟨ht, htu⟩
              have heq : t = t1 := le_antisymm ht1 hlt
              rw [heq] at htu
              exact ne_of_lt htu ht1_eq
            · exact Or.inr (Set.mem_biUnion huF htu)
        · rw [if_neg ht1]
          by_cases ht2 : t ≤ t2
          · rw [if_pos ht2]
            have harg : (t - t1) / (t2 - t1) ∈ Set.Icc (0 : ℝ) 1 := by
              constructor
              · exact div_nonneg (by linarith) (by linarith)
              · rw [div_le_one (by linarith)]; linarith
            exact Or.inl (hbd_in_T _ (hα_eq _ harg))
          · rw [if_neg ht2]
            rcases hcov t ht with hT | hU
            · exact Or.inl hT
            · simp only [Finset.mem_insert, Set.mem_iUnion] at hU
              obtain ⟨u, hu_mem, htu⟩ := hU
              rcases hu_mem with rfl | huF
              · exfalso
                have hle : t ≤ t2 := le_csSup hS_bddA ⟨ht, htu⟩
                linarith
              · exact Or.inr (Set.mem_biUnion huF htu)
      · refine ih hF_prop γ hγ h0 h1 fun t ht => ?_
        rcases hcov t ht with hT | hU
        · exact Or.inl hT
        · simp only [Finset.mem_insert, Set.mem_iUnion] at hU
          obtain ⟨u, hu_mem, htu⟩ := hU
          rcases hu_mem with rfl | huF
          · exact absurd ⟨t, ht, htu⟩ hhit
          · exact Or.inr (Set.mem_biUnion huF htu)
  exact hind badFinset (fun v hv => (Finset.mem_filter.1 hv).2) σ hσ_cont
    (by ext k; simp [σ]) (by ext k; simp [σ]) hσ_cover

set_option maxHeartbeats 800000 in
lemma exists_sol_majorant {m : ℕ} (_hm : 1 ≤ m) {G : Fin (m + 1) → Fin (m + 1) → ℤ}
    {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hQ : IsUnit Q)
    (hGQ : Matrix.of (fun i j => (G i j : ℝ)) = Q.transpose * Jmat (m + 1) * Q)
    {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    {lam : ℤ} (hlam : lam ≠ 0) (heps_lam : eps ≤ 2 / (lam.natAbs : ℝ))
    (hcase : 2 ≤ m ∨ ∀ v : Fin (m + 1) → ℤ, v ≠ 0 → qform G v ≠ 0)
    (x : Fin (m + 1) → ℤ) (hx : qform G x = lam) :
    ∃ wx : Fin m → ℝ, wx ∈ ThickPart Q eps ∧
      dotProduct (fun i => (x i : ℝ)) (Smat Q wx *ᵥ (fun i => (x i : ℝ))) = (lam.natAbs : ℝ) := by
  let y := Q *ᵥ (fun i => (x i : ℝ))
  have hy_quad : dotProduct y (Jmat (m + 1) *ᵥ y) = (lam : ℝ) := by
    have h := qform_eq_dotProduct G x
    rw [hx, hGQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h
    exact h.symm
  by_cases hneg : lam < 0
  · have hL_pos : (0 : ℝ) < (lam.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 hlam
    have hlam_eq : (lam : ℝ) = -(lam.natAbs : ℝ) := by
      have : lam = -(lam.natAbs : ℤ) := by omega
      exact_mod_cast this
    let sgn : ℝ := if 0 ≤ y 0 then 1 else -1
    let u : Fin (m + 1) → ℝ := (sgn / Real.sqrt (lam.natAbs : ℝ)) • y
    have hu_J : dotProduct u (Jmat (m + 1) *ᵥ u) = -1 := by
      dsimp [u]
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hy_quad, hlam_eq]
      have hs2 : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      have hsq : Real.sqrt (lam.natAbs : ℝ) * Real.sqrt (lam.natAbs : ℝ) = (lam.natAbs : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hL_pos)
      field_simp [ne_of_gt (Real.sqrt_pos.2 hL_pos)]
      nlinarith
    let wx : Fin m → ℝ := fun k => u k.succ
    have huHyp_eq : uHyp wx = u := by
      rw [dotProduct_Jmat] at hu_J
      have hu0_sq : (u 0) ^ 2 = 1 + ∑ k : Fin m, (wx k) ^ 2 := by
        have hsum : ∑ k : Fin m, u k.succ * u k.succ = ∑ k : Fin m, (wx k) ^ 2 :=
          Finset.sum_congr rfl fun k _ => by dsimp [wx]; ring
        nlinarith
      have hu0_nn : 0 ≤ u 0 := by
        dsimp [u, sgn]
        have hr : 0 < Real.sqrt (lam.natAbs : ℝ) := Real.sqrt_pos.2 hL_pos
        split_ifs with h0
        · exact mul_nonneg (div_nonneg (by norm_num) (le_of_lt hr)) h0
        · have : y 0 < 0 := lt_of_not_ge h0
          have : -1 / Real.sqrt (lam.natAbs : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hr
          nlinarith
      ext i
      refine Fin.cases ?_ (fun k => rfl) i
      simp only [uHyp, Fin.cons_zero, ← hu0_sq, Real.sqrt_sq hu0_nn]
    refine ⟨wx, ?_, ?_⟩
    · intro v hv
      by_cases hvq : qform G v = 0
      · have hdot_ne : dotProduct (fun i => (v i : ℝ)) (Matrix.of (fun i j => (G i j : ℝ)) *ᵥ (fun i => (x i : ℝ))) ≠ 0 := by
          intro h0
          rw [hGQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose] at h0
          have hortho : dotProduct (Q *ᵥ (fun i => (v i : ℝ))) (Jmat (m + 1) *ᵥ uHyp wx) = 0 := by
            rw [huHyp_eq]
            dsimp [u]
            rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, h0, mul_zero]
          have hvJ0 : dotProduct (Q *ᵥ (fun i => (v i : ℝ))) (Jmat (m + 1) *ᵥ (Q *ᵥ (fun i => (v i : ℝ)))) = 0 := by
            have h := qform_eq_dotProduct G v
            rw [hvq, Int.cast_zero, hGQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h
            exact h.symm
          have hQv0 := (ortho_Jmat_posDef wx _ hortho).2 hvJ0
          apply hv
          obtain ⟨uQ, huQ⟩ := hQ
          have : uQ⁻¹.1 *ᵥ (Q *ᵥ (fun i => (v i : ℝ))) = 0 := by rw [hQv0, Matrix.mulVec_zero]
          rw [Matrix.mulVec_mulVec, ← huQ, Units.inv_mul, Matrix.one_mulVec] at this
          ext i; exact Int.cast_eq_zero.1 (congrFun this i)
        have hint : ∃ k : ℤ, dotProduct (fun i => (v i : ℝ))
            (Matrix.of (fun i j => (G i j : ℝ)) *ᵥ (fun i => (x i : ℝ))) = (k : ℝ) := by
          refine ⟨∑ i, ∑ j, G i j * v i * x j, ?_⟩
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
          push_cast
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        obtain ⟨k, hk⟩ := hint
        have hk_ne : k ≠ 0 := by intro h0; apply hdot_ne; rw [hk, h0]; simp
        have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ k ^ 2 := by nlinarith [Int.one_le_abs hk_ne, sq_abs k]
          exact_mod_cast this
        have hS : dotProduct (fun i => (v i : ℝ)) (Smat Q wx *ᵥ (fun i => (v i : ℝ))) =
            2 * (k : ℝ) ^ 2 / (lam.natAbs : ℝ) := by
          dsimp [Smat]
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose, dotProduct_Hmat, huHyp_eq]
          have hvJ0 : dotProduct (Q *ᵥ (fun i => (v i : ℝ))) (Jmat (m + 1) *ᵥ (Q *ᵥ (fun i => (v i : ℝ)))) = 0 := by
            have h := qform_eq_dotProduct G v
            rw [hvq, Int.cast_zero, hGQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h
            exact h.symm
          rw [hvJ0, add_zero]
          dsimp [u]
          rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
          have hdot_k : dotProduct (Q *ᵥ (fun i => (v i : ℝ))) (Jmat (m + 1) *ᵥ y) = (k : ℝ) := by
            rw [← hk]; symm
            rw [hGQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          rw [hdot_k]
          have hs2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
          have hsq : (Real.sqrt (lam.natAbs : ℝ)) ^ 2 = (lam.natAbs : ℝ) := Real.sq_sqrt (le_of_lt hL_pos)
          rw [mul_pow, div_pow, hs2, hsq]; ring
        rw [hS]
        have h2 : 2 / (lam.natAbs : ℝ) ≤ 2 * (k : ℝ) ^ 2 / (lam.natAbs : ℝ) := by
          rw [div_le_div_iff_of_pos_right hL_pos]; linarith
        linarith
      · have h1 : (1 : ℝ) ≤ |(qform G v : ℝ)| := by exact_mod_cast Int.one_le_abs hvq
        rw [qform_eq_dotProduct] at h1
        have hcs := Smat_cauchy_schwarz hGQ wx (fun i => (v i : ℝ)) (fun i => (v i : ℝ))
        rw [Real.mul_self_sqrt (le_of_lt ((Smat_posDef hQ wx).2 _ (by
          intro h0; apply hv; ext i; exact Int.cast_eq_zero.1 (congrFun h0 i))))] at hcs
        linarith
    · dsimp [Smat]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, dotProduct_Hmat, huHyp_eq]
      change 2 * (dotProduct y (Jmat (m + 1) *ᵥ u)) ^ 2 + dotProduct y (Jmat (m + 1) *ᵥ y) = _
      dsimp [u]
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hy_quad, hlam_eq]
      have hs2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      have hsq : (Real.sqrt (lam.natAbs : ℝ)) ^ 2 = (lam.natAbs : ℝ) := Real.sq_sqrt (le_of_lt hL_pos)
      have hne : (lam.natAbs : ℝ) ≠ 0 := ne_of_gt hL_pos
      calc 2 * (sgn / Real.sqrt (lam.natAbs : ℝ) * -(lam.natAbs : ℝ)) ^ 2 + -(lam.natAbs : ℝ)
          = 2 * (sgn ^ 2 / (Real.sqrt (lam.natAbs : ℝ)) ^ 2 * (lam.natAbs : ℝ) ^ 2) - (lam.natAbs : ℝ) := by ring
        _ = 2 * (1 / (lam.natAbs : ℝ) * (lam.natAbs : ℝ) ^ 2) - (lam.natAbs : ℝ) := by rw [hs2, hsq]
        _ = (lam.natAbs : ℝ) := by field_simp [hne]; try ring
  · have hpos : 0 < lam := by omega
    have hL_eq : (lam : ℝ) = (lam.natAbs : ℝ) := by
      rw [← Int.cast_natCast]; congr 1; omega
    have hL_pos : (0 : ℝ) < (lam.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 hlam
    -- Construct one u1 with u1^T J u1 = -1, u1 0 > 0, y^T J u1 = 0
    rw [dotProduct_Jmat] at hy_quad
    have hybar_sq : ∑ k : Fin m, (y k.succ) ^ 2 = (y 0) ^ 2 + (lam : ℝ) := by
      have hsum : ∑ k : Fin m, y k.succ * y k.succ = ∑ k : Fin m, (y k.succ) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by ring
      nlinarith
    set R2 := ∑ k : Fin m, (y k.succ) ^ 2
    have hR2_pos : 0 < R2 := by linarith [sq_nonneg (y 0)]
    have hdiff_pos : 0 < R2 - (y 0) ^ 2 := by linarith
    set t0 : ℝ := y 0 / Real.sqrt (R2 * (R2 - (y 0) ^ 2))
    let w1 : Fin m → ℝ := fun k => t0 * y k.succ
    have hw1_ortho : dotProduct y (Jmat (m + 1) *ᵥ uHyp w1) = 0 := by
      rw [dotProduct_Jmat]
      simp only [uHyp, Fin.cons_zero, Fin.cons_succ]
      have hsum_w1 : ∑ k : Fin m, (w1 k) ^ 2 = (y 0) ^ 2 / (R2 - (y 0) ^ 2) := by
        dsimp [w1, t0]
        simp_rw [mul_pow, ← Finset.mul_sum, div_pow, Real.sq_sqrt (le_of_lt (mul_pos hR2_pos hdiff_pos))]
        change (y 0) ^ 2 / (R2 * (R2 - (y 0) ^ 2)) * R2 = _
        field_simp [ne_of_gt hR2_pos, ne_of_gt hdiff_pos]
      have h1p : 1 + ∑ k : Fin m, (w1 k) ^ 2 = R2 / (R2 - (y 0) ^ 2) := by
        rw [hsum_w1]; field_simp [ne_of_gt hdiff_pos]; ring
      have hdot_w1 : ∑ k : Fin m, y k.succ * w1 k = y 0 * Real.sqrt (R2 / (R2 - (y 0) ^ 2)) := by
        dsimp [w1, t0]
        have : ∑ k : Fin m, y k.succ * (y 0 / Real.sqrt (R2 * (R2 - (y 0) ^ 2)) * y k.succ) =
            y 0 / Real.sqrt (R2 * (R2 - (y 0) ^ 2)) * ∑ k : Fin m, (y k.succ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [this]
        change y 0 / Real.sqrt (R2 * (R2 - (y 0) ^ 2)) * R2 = y 0 * Real.sqrt (R2 / (R2 - (y 0) ^ 2))
        rw [Real.sqrt_mul (le_of_lt hR2_pos), Real.sqrt_div (le_of_lt hR2_pos)]
        have hsR : Real.sqrt R2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hR2_pos)
        have hsd : Real.sqrt (R2 - (y 0) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hdiff_pos)
        have hsqR : Real.sqrt R2 * Real.sqrt R2 = R2 := Real.mul_self_sqrt (le_of_lt hR2_pos)
        field_simp [hsR, hsd]
        calc y 0 * R2 = y 0 * (Real.sqrt R2 * Real.sqrt R2) := by rw [hsqR]
          _ = y 0 * Real.sqrt R2 ^ 2 := by ring
      rw [h1p, hdot_w1]; ring
    have hw1_S : ∀ w : Fin m → ℝ, dotProduct y (Jmat (m + 1) *ᵥ uHyp w) = 0 →
        dotProduct (fun i => (x i : ℝ)) (Smat Q w *ᵥ (fun i => (x i : ℝ))) = (lam.natAbs : ℝ) := by
      intro w hw
      dsimp [Smat]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, dotProduct_Hmat]
      change 2 * (dotProduct y (Jmat (m + 1) *ᵥ uHyp w)) ^ 2 + dotProduct y (Jmat (m + 1) *ᵥ y) = _
      rw [hw, zero_pow (by norm_num), mul_zero, zero_add]
      rw [dotProduct_Jmat]
      have hsum : ∑ k : Fin m, y k.succ * y k.succ = ∑ k : Fin m, (y k.succ) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [hsum, ← hL_eq]; linarith
    rcases hcase with hm2 | haniso
    · -- m ≥ 2 (n ≥ 3): construct a geodesic in y^⊥ and use connectedness of ℝ
      let f_lin : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
        { toFun := fun z i => if i = 0 then dotProduct z (Jmat (m + 1) *ᵥ uHyp w1)
            else dotProduct z (Jmat (m + 1) *ᵥ y)
          map_add' := fun z₁ z₂ => by ext i; by_cases hi : i = 0 <;> simp [hi, add_dotProduct]
          map_smul' := fun c z => by ext i; by_cases hi : i = 0 <;> simp [hi, smul_dotProduct] }
      have hker_nontriv : ∃ z : Fin (m + 1) → ℝ, z ≠ 0 ∧ f_lin z = 0 := by
        by_contra htriv
        push Not at htriv
        have hinj : Function.Injective f_lin := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro z hz
          by_contra hz0
          exact htriv z hz0 hz
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        simp only [Module.finrank_pi, Fintype.card_fin] at hle
        omega
      obtain ⟨z0, hz0_ne, hz0_ker⟩ := hker_nontriv
      have hz0_u : dotProduct z0 (Jmat (m + 1) *ᵥ uHyp w1) = 0 := by
        have := congrFun hz0_ker 0; simpa [f_lin] using this
      have hz0_y : dotProduct z0 (Jmat (m + 1) *ᵥ y) = 0 := by
        have := congrFun hz0_ker 1; simpa [f_lin] using this
      have hz0_pos : 0 < dotProduct z0 (Jmat (m + 1) *ᵥ z0) := by
        obtain ⟨hnn, heq0⟩ := ortho_Jmat_posDef w1 z0 hz0_u
        exact lt_of_le_of_ne hnn (fun h0 => hz0_ne (heq0 h0.symm))
      let z1 : Fin (m + 1) → ℝ := (1 / Real.sqrt (dotProduct z0 (Jmat (m + 1) *ᵥ z0))) • z0
      have hz1_u : dotProduct z1 (Jmat (m + 1) *ᵥ uHyp w1) = 0 := by
        dsimp [z1]; rw [smul_dotProduct, smul_eq_mul, hz0_u, mul_zero]
      have hz1_y : dotProduct z1 (Jmat (m + 1) *ᵥ y) = 0 := by
        dsimp [z1]; rw [smul_dotProduct, smul_eq_mul, hz0_y, mul_zero]
      have hz1_z1 : dotProduct z1 (Jmat (m + 1) *ᵥ z1) = 1 := by
        dsimp [z1]
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        have hsq : Real.sqrt (dotProduct z0 (Jmat (m + 1) *ᵥ z0)) *
            Real.sqrt (dotProduct z0 (Jmat (m + 1) *ᵥ z0)) = dotProduct z0 (Jmat (m + 1) *ᵥ z0) :=
          Real.mul_self_sqrt (le_of_lt hz0_pos)
        field_simp [ne_of_gt (Real.sqrt_pos.2 hz0_pos)]
        nlinarith
      let ug : ℝ → Fin (m + 1) → ℝ := fun t => Real.cosh t • uHyp w1 + Real.sinh t • z1
      have hsymJ : ∀ v₁ v₂ : Fin (m + 1) → ℝ,
          dotProduct v₁ (Jmat (m + 1) *ᵥ v₂) = dotProduct v₂ (Jmat (m + 1) *ᵥ v₁) := by
        intro v₁ v₂; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hJ := congrFun (congrFun (Jmat_symm (m + 1)) i) j
        simp only [Matrix.transpose_apply] at hJ; rw [hJ]; ring
      have hug_J : ∀ t, dotProduct (ug t) (Jmat (m + 1) *ᵥ ug t) = -1 := by
        intro t; dsimp [ug]
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
          add_dotProduct, smul_dotProduct, smul_eq_mul, uHyp_dot_J_self,
          hsymJ (uHyp w1) z1, hz1_u, hz1_z1]
        have hch := Real.cosh_sq_sub_sinh_sq t
        nlinarith
      have hug_0_pos : ∀ t, 0 < ug t 0 := by
        intro t
        have hne0 : ∀ s, ug s 0 ≠ 0 := by
          intro s hs
          have h := hug_J s
          rw [dotProduct_Jmat, hs] at h
          have hnn : 0 ≤ ∑ k : Fin m, ug s k.succ * ug s k.succ :=
            Finset.sum_nonneg fun _ _ => mul_self_nonneg _
          linarith
        have hcont : Continuous (fun s => ug s 0) :=
          (Real.continuous_cosh.mul continuous_const).add (Real.continuous_sinh.mul continuous_const)
        have h0pos : 0 < ug 0 0 := by
          simp only [ug, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.cosh_zero, Real.sinh_zero,
            one_mul, zero_mul, add_zero, uHyp, Fin.cons_zero]
          exact Real.sqrt_pos.2 (by linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => sq_nonneg (w1 k))])
        by_contra hle
        push Not at hle
        have hlt : ug t 0 < 0 := lt_of_le_of_ne hle (hne0 t)
        have h0_mem : (0 : ℝ) ∈ (fun s => ug s 0) '' Set.univ := by
          rcases le_total 0 t with h0t | ht0
          · have hmem : (0 : ℝ) ∈ Set.Icc (ug t 0) (ug 0 0) := ⟨le_of_lt hlt, le_of_lt h0pos⟩
            have hsub : Set.Icc (ug t 0) (ug 0 0) ⊆ (fun s => ug s 0) '' Set.Icc 0 t :=
              intermediate_value_Icc' h0t hcont.continuousOn
            exact Set.image_mono (Set.subset_univ _) (hsub hmem)
          · have hmem : (0 : ℝ) ∈ Set.Icc (ug t 0) (ug 0 0) := ⟨le_of_lt hlt, le_of_lt h0pos⟩
            have hsub : Set.Icc (ug t 0) (ug 0 0) ⊆ (fun s => ug s 0) '' Set.Icc t 0 :=
              intermediate_value_Icc ht0 hcont.continuousOn
            exact Set.image_mono (Set.subset_univ _) (hsub hmem)
        obtain ⟨s, _, hs⟩ := h0_mem
        exact hne0 s hs
      let wg : ℝ → Fin m → ℝ := fun t k => ug t k.succ
      have hwg_uHyp : ∀ t, uHyp (wg t) = ug t := by
        intro t
        have hJ := hug_J t
        rw [dotProduct_Jmat] at hJ
        have hsq : (ug t 0) ^ 2 = 1 + ∑ k : Fin m, (wg t k) ^ 2 := by
          have hsum : ∑ k : Fin m, ug t k.succ * ug t k.succ = ∑ k : Fin m, (wg t k) ^ 2 :=
            Finset.sum_congr rfl fun k _ => by dsimp [wg]; ring
          nlinarith
        ext i
        refine Fin.cases ?_ (fun k => rfl) i
        simp only [uHyp, Fin.cons_zero, ← hsq, Real.sqrt_sq (le_of_lt (hug_0_pos t))]
      have hwg_ortho : ∀ t, dotProduct y (Jmat (m + 1) *ᵥ uHyp (wg t)) = 0 := by
        intro t
        rw [hwg_uHyp t]
        dsimp [ug]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hw1_ortho,
          hsymJ y z1, hz1_y]
        ring
      have hwg_cont : Continuous wg :=
        continuous_pi fun k =>
          (Real.continuous_cosh.mul continuous_const).add (Real.continuous_sinh.mul continuous_const)
      have hex_t : ∃ t : ℝ, wg t ∈ ThickPart Q eps := by
        by_contra hall
        push Not at hall
        have hcov : ∀ t : ℝ, ∃ v : Fin (m + 1) → ℤ,
            v ≠ 0 ∧ qform G v = 0 ∧ wg t ∈ Horoball Q eps v := by
          intro t
          have ht := hall t
          simp only [ThickPart, Set.mem_ofPred_eq, not_forall, not_le] at ht
          obtain ⟨v, hv_ne, hv_lt⟩ := ht
          have hv_iso : qform G v = 0 := by
            by_contra hq_ne
            have h1 : (1 : ℝ) ≤ |(qform G v : ℝ)| := by exact_mod_cast Int.one_le_abs hq_ne
            rw [qform_eq_dotProduct] at h1
            have hcs := Smat_cauchy_schwarz hGQ (wg t) (fun i => (v i : ℝ)) (fun i => (v i : ℝ))
            rw [Real.mul_self_sqrt (le_of_lt ((Smat_posDef hQ (wg t)).2 _ (by
              intro h0; apply hv_ne; ext i; exact Int.cast_eq_zero.1 (congrFun h0 i))))] at hcs
            linarith
          exact ⟨v, hv_ne, hv_iso, hv_lt⟩
        obtain ⟨v0, hv0_ne, hv0_iso, hv0_mem⟩ := hcov 0
        let U1 : Set ℝ := { t | ∃ v : Fin (m + 1) → ℤ, v ≠ 0 ∧ qform G v = 0 ∧
            (∃ c : ℝ, (fun i => (v i : ℝ)) = c • (fun i => (v0 i : ℝ))) ∧ wg t ∈ Horoball Q eps v }
        let U2 : Set ℝ := { t | ∃ v : Fin (m + 1) → ℤ, v ≠ 0 ∧ qform G v = 0 ∧
            (∀ c : ℝ, (fun i => (v i : ℝ)) ≠ c • (fun i => (v0 i : ℝ))) ∧ wg t ∈ Horoball Q eps v }
        have hU1_open : IsOpen U1 := by
          have : U1 = ⋃ (v : { v : Fin (m + 1) → ℤ // v ≠ 0 ∧ qform G v = 0 ∧
              ∃ c : ℝ, (fun i => (v i : ℝ)) = c • (fun i => (v0 i : ℝ)) }),
              wg ⁻¹' Horoball Q eps v.1 := by
            ext t; simp only [U1, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Subtype.exists]
            exact ⟨fun ⟨v, h1, h2, h3, h4⟩ => ⟨v, ⟨h1, h2, h3⟩, h4⟩,
              fun ⟨v, ⟨h1, h2, h3⟩, h4⟩ => ⟨v, h1, h2, h3, h4⟩⟩
          rw [this]
          exact isOpen_iUnion fun v => (horoball_isOpen Q eps v.1).preimage hwg_cont
        have hU2_open : IsOpen U2 := by
          have : U2 = ⋃ (v : { v : Fin (m + 1) → ℤ // v ≠ 0 ∧ qform G v = 0 ∧
              ∀ c : ℝ, (fun i => (v i : ℝ)) ≠ c • (fun i => (v0 i : ℝ)) }),
              wg ⁻¹' Horoball Q eps v.1 := by
            ext t; simp only [U2, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Subtype.exists]
            exact ⟨fun ⟨v, h1, h2, h3, h4⟩ => ⟨v, ⟨h1, h2, h3⟩, h4⟩,
              fun ⟨v, ⟨h1, h2, h3⟩, h4⟩ => ⟨v, h1, h2, h3, h4⟩⟩
          rw [this]
          exact isOpen_iUnion fun v => (horoball_isOpen Q eps v.1).preimage hwg_cont
        have hdisj : Disjoint U1 U2 := by
          rw [Set.disjoint_left]
          intro t ht1 ht2
          obtain ⟨v1, hv1_ne, hv1_iso, ⟨c1, hc1⟩, h1⟩ := ht1
          obtain ⟨v2, hv2_ne, hv2_iso, hnp2, h2⟩ := ht2
          have hnp12 : ∀ c : ℝ, (fun i => (v1 i : ℝ)) ≠ c • (fun i => (v2 i : ℝ)) := by
            intro c hc
            have hc1_ne : c1 ≠ 0 := by
              intro h0; apply hv1_ne; ext i; have := congrFun hc1 i; simp [h0] at this; exact this
            have hc_ne : c ≠ 0 := by
              intro h0; apply hv1_ne; ext i; have := congrFun hc i; simp [h0] at this; exact this
            apply hnp2 (c1 / c)
            ext i
            have h1i := congrFun hc1 i
            have h2i := congrFun hc i
            simp only [Pi.smul_apply, smul_eq_mul] at h1i h2i ⊢
            field_simp [hc_ne]; linarith
          exact Set.disjoint_left.1 (horoballs_disjoint hQ hGQ heps1 hv1_ne hv2_ne hv1_iso hv2_iso hnp12) h1 h2
        have hunion : Set.univ ⊆ U1 ∪ U2 := by
          intro t _
          obtain ⟨v, hv_ne, hv_iso, hmem⟩ := hcov t
          by_cases hprop : ∃ c : ℝ, (fun i => (v i : ℝ)) = c • (fun i => (v0 i : ℝ))
          · exact Or.inl ⟨v, hv_ne, hv_iso, hprop, hmem⟩
          · push Not at hprop; exact Or.inr ⟨v, hv_ne, hv_iso, hprop, hmem⟩
        have h0_in_U1 : (0 : ℝ) ∈ U1 := ⟨v0, hv0_ne, hv0_iso, ⟨1, by ext i; simp⟩, hv0_mem⟩
        have hsub : Set.univ ⊆ U1 := by
          rcases (isPreconnected_iff_subset_of_disjoint.1 isPreconnected_univ) U1 U2 hU1_open hU2_open
            hunion (by rw [Set.univ_inter]; exact Set.disjoint_iff_inter_eq_empty.1 hdisj) with hL | hR
          · exact hL
          · exfalso; exact Set.disjoint_left.1 hdisj h0_in_U1 (hR (Set.mem_univ 0))
        -- For every t, wg t is in Horoball Q eps v for some integer multiple v of v0;
        -- divide by gcd so v0_prim is the shortest integer vector on the line of v0!
        let g0 : ℕ := Finset.univ.gcd (fun i => (v0 i).natAbs)
        have hg0_pos : 0 < g0 := by
          by_contra h0; have hg0 : g0 = 0 := Nat.eq_zero_of_not_pos h0
          apply hv0_ne; ext i
          have : g0 ∣ (v0 i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
          rw [hg0, zero_dvd_iff] at this
          exact Int.natAbs_eq_zero.1 this
        let vp : Fin (m + 1) → ℤ := fun i => v0 i / (g0 : ℤ)
        have hvp_mul : ∀ i, (g0 : ℤ) * vp i = v0 i := fun i =>
          Int.mul_ediv_cancel' (Int.natCast_dvd.2 (Finset.gcd_dvd (Finset.mem_univ i)))
        have hvp_ne : vp ≠ 0 := by
          intro h0; apply hv0_ne; ext i; rw [← hvp_mul i, h0]; simp
        have hvp_prim : Finset.univ.gcd (fun i => (vp i).natAbs) = 1 := by
          set g' := Finset.univ.gcd (fun i => (vp i).natAbs)
          have h1 : ∀ i, g0 * g' ∣ (v0 i).natAbs := by
            intro i
            have hd : g' ∣ (vp i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
            have hmul : (v0 i).natAbs = g0 * (vp i).natAbs := by
              rw [← hvp_mul i, Int.natAbs_mul, Int.natAbs_natCast]
            rw [hmul]; exact Nat.mul_dvd_mul_left g0 hd
          have h2 : g0 * g' ∣ g0 := Finset.dvd_gcd (fun i _ => h1 i)
          have h3 : g0 * g' ≤ g0 := Nat.le_of_dvd hg0_pos h2
          have hg'_pos : 0 < g' := by
            by_contra h0; have hg'0 : g' = 0 := Nat.eq_zero_of_not_pos h0
            apply hvp_ne; ext i
            have : g' ∣ (vp i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
            rw [hg'0, zero_dvd_iff] at this; exact Int.natAbs_eq_zero.1 this
          nlinarith
        have hvp_iso : qform G vp = 0 := by
          have h1 : (qform G v0 : ℝ) = (g0 : ℝ) ^ 2 * (qform G vp : ℝ) := by
            rw [qform_eq_dotProduct, qform_eq_dotProduct]
            have : (fun i => (v0 i : ℝ)) = (g0 : ℝ) • (fun i => (vp i : ℝ)) := by
              ext i; simp only [Pi.smul_apply, smul_eq_mul]; exact_mod_cast (hvp_mul i).symm
            rw [this, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
          rw [hv0_iso, Int.cast_zero] at h1
          have hg0_ne : (g0 : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast ne_of_gt hg0_pos)
          have h2 : (qform G vp : ℝ) = 0 := (mul_eq_zero.1 h1.symm).resolve_left hg0_ne
          exact_mod_cast h2
        have hall_vp : ∀ t : ℝ, dotProduct (fun i => (vp i : ℝ)) (Smat Q (wg t) *ᵥ (fun i => (vp i : ℝ))) < eps := by
          intro t
          obtain ⟨v, hv_ne, _, ⟨c, hc⟩, hmem⟩ := hsub (Set.mem_univ t)
          have hvc : (fun i => (v i : ℝ)) = (c * (g0 : ℝ)) • (fun i => (vp i : ℝ)) := by
            ext i
            have hi := congrFun hc i
            simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
            have hmul : (v0 i : ℝ) = (g0 : ℝ) * (vp i : ℝ) := by exact_mod_cast (hvp_mul i).symm
            rw [hi, hmul]; ring
          set d := c * (g0 : ℝ)
          have hd_ge1 : (1 : ℝ) ≤ d ^ 2 := by
            have ⟨i0, hi0⟩ : ∃ i, vp i ≠ 0 := by
              by_contra hall'; push Not at hall'; exact hvp_ne (funext hall')
            have hd_rat : d = (v i0 : ℝ) / (vp i0 : ℝ) := by
              have h0 := congrFun hvc i0
              simp only [Pi.smul_apply, smul_eq_mul] at h0
              have hv0' : (vp i0 : ℝ) ≠ 0 := by exact_mod_cast hi0
              field_simp [hv0']; linarith
            let qrat : ℚ := (v i0 : ℚ) / (vp i0 : ℚ)
            have hd_q : d = (qrat : ℝ) := by rw [hd_rat]; push_cast [qrat]; rfl
            have hq_mul : ∀ i, (qrat.den : ℤ) * v i = qrat.num * vp i := by
              intro i
              have hi := congrFun hvc i
              simp only [Pi.smul_apply, smul_eq_mul, hd_q] at hi
              have hqR : (qrat : ℝ) = (qrat.num : ℝ) / (qrat.den : ℝ) := by
                exact_mod_cast (Rat.num_div_den qrat).symm
              rw [hqR] at hi
              have hden : (qrat.den : ℝ) ≠ 0 := by exact_mod_cast qrat.den_nz
              have hR : (qrat.den : ℝ) * (v i : ℝ) = (qrat.num : ℝ) * (vp i : ℝ) := by
                field_simp [hden] at hi; linarith
              exact_mod_cast hR
            have hden1 : qrat.den = 1 := by
              have hdvd : qrat.den ∣ Finset.univ.gcd (fun i => (vp i).natAbs) := by
                refine Finset.dvd_gcd fun i _ => ?_
                have h1 : qrat.den ∣ qrat.num.natAbs * (vp i).natAbs := by
                  refine ⟨(v i).natAbs, ?_⟩
                  have := congrArg Int.natAbs (hq_mul i)
                  simpa [Int.natAbs_mul, Int.natAbs_natCast] using this.symm
                exact qrat.reduced.symm.dvd_of_dvd_mul_left h1
              rw [hvp_prim] at hdvd; exact Nat.eq_one_of_dvd_one hdvd
            have hnum_ne : qrat.num ≠ 0 := by
              intro h0; apply hv_ne; ext i
              have := hq_mul i; rw [h0, zero_mul, hden1] at this; simp only [Pi.zero_apply]; omega
            have hd_ge : (1 : ℝ) ≤ |d| := by
              rw [hd_q]
              have hqR : (qrat : ℝ) = (qrat.num : ℝ) / (qrat.den : ℝ) := by
                exact_mod_cast (Rat.num_div_den qrat).symm
              rw [hqR, hden1, Nat.cast_one, div_one]
              exact_mod_cast Int.one_le_abs hnum_ne
            nlinarith [sq_abs d, abs_nonneg d]
          have hq_v : dotProduct (fun i => (v i : ℝ)) (Smat Q (wg t) *ᵥ (fun i => (v i : ℝ))) =
              d ^ 2 * dotProduct (fun i => (vp i : ℝ)) (Smat Q (wg t) *ᵥ (fun i => (vp i : ℝ))) := by
            rw [hvc, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
          have hpos : 0 < dotProduct (fun i => (vp i : ℝ)) (Smat Q (wg t) *ᵥ (fun i => (vp i : ℝ))) :=
            (Smat_posDef hQ (wg t)).2 _ (by intro h0; apply hvp_ne; ext i; exact Int.cast_eq_zero.1 (congrFun h0 i))
          have hmem' : dotProduct (fun i => (v i : ℝ)) (Smat Q (wg t) *ᵥ (fun i => (v i : ℝ))) < eps := hmem
          nlinarith
        -- Now evaluate at t and -t to contradict boundedness
        set A := dotProduct (Q *ᵥ (fun i => (vp i : ℝ))) (Jmat (m + 1) *ᵥ uHyp w1)
        set B := dotProduct (Q *ᵥ (fun i => (vp i : ℝ))) (Jmat (m + 1) *ᵥ z1)
        have hA_ne : A ≠ 0 := by
          intro h0
          have hvJ0 : dotProduct (Q *ᵥ (fun i => (vp i : ℝ))) (Jmat (m + 1) *ᵥ (Q *ᵥ (fun i => (vp i : ℝ)))) = 0 := by
            have h := qform_eq_dotProduct G vp
            rw [hvp_iso, Int.cast_zero, hGQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h
            exact h.symm
          have hQv0 := (ortho_Jmat_posDef w1 _ h0).2 hvJ0
          apply hvp_ne
          obtain ⟨uQ, huQ⟩ := hQ
          have : uQ⁻¹.1 *ᵥ (Q *ᵥ (fun i => (vp i : ℝ))) = 0 := by rw [hQv0, Matrix.mulVec_zero]
          rw [Matrix.mulVec_mulVec, ← huQ, Units.inv_mul, Matrix.one_mulVec] at this
          ext i; exact Int.cast_eq_zero.1 (congrFun this i)
        have hform : ∀ t : ℝ, dotProduct (fun i => (vp i : ℝ)) (Smat Q (wg t) *ᵥ (fun i => (vp i : ℝ))) =
            2 * (Real.cosh t * A + Real.sinh t * B) ^ 2 := by
          intro t
          dsimp [Smat]
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose, dotProduct_Hmat, hwg_uHyp t]
          have hvJ0 : dotProduct (Q *ᵥ (fun i => (vp i : ℝ))) (Jmat (m + 1) *ᵥ (Q *ᵥ (fun i => (vp i : ℝ)))) = 0 := by
            have h := qform_eq_dotProduct G vp
            rw [hvp_iso, Int.cast_zero, hGQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h
            exact h.symm
          rw [hvJ0, add_zero]
          dsimp [ug, A, B]
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
            dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have hsum_t : ∀ t : ℝ, 4 * (Real.cosh t * A) ^ 2 < 2 * eps := by
          intro t
          have h1 := hall_vp t
          have h2 := hall_vp (-t)
          rw [hform t] at h1
          rw [hform (-t), Real.cosh_neg, Real.sinh_neg] at h2
          have hident : 2 * (Real.cosh t * A + Real.sinh t * B) ^ 2 +
              2 * (Real.cosh t * A + -Real.sinh t * B) ^ 2 =
              4 * (Real.cosh t * A) ^ 2 + 4 * (Real.sinh t * B) ^ 2 := by ring
          linarith [sq_nonneg (Real.sinh t * B)]
        set t_big : ℝ := Real.log (2 * (Real.sqrt eps / |A| + 1))
        have hch_big : Real.sqrt eps / |A| + 1 ≤ Real.cosh t_big := by
          have hpos_arg : 0 < 2 * (Real.sqrt eps / |A| + 1) := by
            have : 0 < |A| := abs_pos.2 hA_ne
            positivity
          rw [Real.cosh_eq, Real.exp_log hpos_arg]
          have hnn : 0 ≤ Real.exp (-t_big) := le_of_lt (Real.exp_pos _)
          linarith
        have hch_A : Real.sqrt eps < Real.cosh t_big * |A| := by
          have hA_pos : 0 < |A| := abs_pos.2 hA_ne
          have := mul_le_mul_of_nonneg_right hch_big (le_of_lt hA_pos)
          have hcalc : (Real.sqrt eps / |A| + 1) * |A| = Real.sqrt eps + |A| := by
            field_simp [ne_of_gt hA_pos]
          linarith
        have hsq_big : eps < (Real.cosh t_big * A) ^ 2 := by
          have h1 : (Real.sqrt eps) ^ 2 < (Real.cosh t_big * |A|) ^ 2 :=
            sq_lt_sq' (by linarith [Real.sqrt_nonneg eps]) hch_A
          rw [Real.sq_sqrt (le_of_lt heps), mul_pow, sq_abs, ← mul_pow] at h1
          exact h1
        linarith [hsum_t t_big]
      obtain ⟨t, ht⟩ := hex_t
      exact ⟨wg t, ht, hw1_S (wg t) (hwg_ortho t)⟩
    · -- Anisotropic: w1 is already in ThickPart Q eps!
      refine ⟨w1, ?_, hw1_S w1 hw1_ortho⟩
      intro v hv
      have hvq : qform G v ≠ 0 := haniso v hv
      have h1 : (1 : ℝ) ≤ |(qform G v : ℝ)| := by exact_mod_cast Int.one_le_abs hvq
      rw [qform_eq_dotProduct] at h1
      have hcs := Smat_cauchy_schwarz hGQ w1 (fun i => (v i : ℝ)) (fun i => (v i : ℝ))
      rw [Real.mul_self_sqrt (le_of_lt ((Smat_posDef hQ w1).2 _ (by
        intro h0; apply hv; ext i; exact Int.cast_eq_zero.1 (congrFun h0 i))))] at hcs
      linarith

lemma matrix_mul_entry_bound {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (a b : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ a) (hB : ∀ i j, (B i j).natAbs ≤ b) :
    ∀ i j, ((A * B) i j).natAbs ≤ n * a * b := by
  intro i j
  rw [Matrix.mul_apply]
  have hsum : ∀ s : Finset (Fin n), (∑ k ∈ s, A i k * B k j).natAbs ≤ s.card * (a * b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih =>
      rw [Finset.sum_insert hks, Finset.card_insert_of_notMem hks]
      have hterm : (A i k * B k j).natAbs ≤ a * b := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hA i k) (hB k j)
      have htri : (A i k * B k j + ∑ x ∈ s, A i x * B x j).natAbs ≤
          (A i k * B k j).natAbs + (∑ x ∈ s, A i x * B x j).natAbs := Int.natAbs_add_le _ _
      calc (A i k * B k j + ∑ x ∈ s, A i x * B x j).natAbs
          ≤ a * b + s.card * (a * b) := by omega
        _ = (s.card + 1) * (a * b) := by ring
  simpa [mul_assoc] using hsum Finset.univ

set_option maxHeartbeats 1600000 in
lemma exists_bounded_solution (n : ℕ) (G : Fin n → Fin n → ℤ) (hG : IsHyperbolicGram n G)
    (M : ℕ) (hM1 : 1 ≤ M) (hM : ∀ i j, (G i j).natAbs ≤ M)
    (lam : ℤ) (x : Fin n → ℤ) (hx : qform G x = lam) :
    ∃ x' : Fin n → ℤ, (∀ i, (x' i).natAbs ≤ solBound n M lam.natAbs) ∧ qform G x' = lam := by
  by_cases hlam0 : lam = 0
  · refine ⟨0, fun i => by simp, ?_⟩
    rw [qform_zero, hlam0]
  have hL1 : 1 ≤ lam.natAbs := Int.natAbs_pos.2 hlam0
  obtain ⟨hn_pos, hsym, P, hP, hPG⟩ := hG
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨x, fun i => ?_, hx⟩
    have h1 := bound_n_eq_one G ⟨hn_pos, hsym, P, hP, hPG⟩ lam x hx i
    unfold solBound; dsimp only
    calc (x i).natAbs ≤ lam.natAbs := h1
      _ ≤ 4 * M ^ 2 * lam.natAbs := Nat.le_mul_of_pos_left _ (by nlinarith)
      _ ≤ _ := Nat.le_add_right _ _
  have hn2 : 2 ≤ n := by omega
  by_cases hn2_iso : n = 2 ∧ ∃ v : Fin n → ℤ, v ≠ 0 ∧ qform G v = 0
  · obtain ⟨rfl, hiso⟩ := hn2_iso
    refine ⟨x, fun i => ?_, hx⟩
    have h1 := bound_n_eq_two_iso G ⟨hn_pos, hsym, P, hP, hPG⟩ M hM lam hlam0 hiso x hx i
    unfold solBound; dsimp only
    exact le_trans h1 (Nat.le_add_right _ _)
  -- Now either n ≥ 3 or (n = 2 and G is anisotropic)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hcase : 2 ≤ m ∨ ∀ v : Fin (m + 1) → ℤ, v ≠ 0 → qform G v ≠ 0 := by
    by_cases hm2 : 2 ≤ m
    · exact Or.inl hm2
    · right
      have hm_eq : m = 1 := by omega
      intro v hv hqv
      apply hn2_iso
      exact ⟨by omega, v, hv, hqv⟩
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := hP.unit⁻¹.1
  have hQ : IsUnit Q := hP.unit⁻¹.isUnit
  have hGQ : Matrix.of (fun i j => (G i j : ℝ)) = Q.transpose * Jmat (m + 1) * Q := by
    have hPQ : P * Q = 1 := hP.unit.mul_inv
    have hQP : Q * P = 1 := hP.unit.inv_mul
    have hQtPt : Q.transpose * P.transpose = 1 := by
      rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
    calc Matrix.of (fun i j => (G i j : ℝ))
        = (Q.transpose * P.transpose) * Matrix.of (fun i j => (G i j : ℝ)) * (P * Q) := by
          rw [hQtPt, hPQ, Matrix.one_mul, Matrix.mul_one]
      _ = Q.transpose * (P.transpose * Matrix.of (fun i j => (G i j : ℝ)) * P) * Q := by
          simp only [Matrix.mul_assoc]
      _ = Q.transpose * Jmat (m + 1) * Q := by rw [hPG]; rfl
  set L := lam.natAbs
  set nm : ℕ := ((m + 1) * M) ^ (m + 1)
  have hnm_pos : 0 < nm := pow_pos (Nat.mul_pos (Nat.succ_pos m) hM1) _
  set eps : ℝ := 1 / ((L : ℝ) * (nm : ℝ))
  have heps_pos : 0 < eps := by positivity
  have heps1 : eps ≤ 1 := by
    dsimp [eps]
    rw [div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have h2 : (1 : ℝ) ≤ (nm : ℝ) := by exact_mod_cast hnm_pos
    nlinarith
  have heps_lam : eps ≤ 2 / (L : ℝ) := by
    dsimp [eps]
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
    have hnm1 : (1 : ℝ) ≤ (nm : ℝ) := by exact_mod_cast hnm_pos
    rw [div_le_div_iff₀ (by positivity) hLpos]
    nlinarith
  set dmin : ℝ := eps / (2 : ℝ) ^ (m + 1)
  have hdmin_pos : 0 < dmin := by positivity
  set dmax_nat : ℕ := nm * (2 ^ (m + 1) * L * nm) ^ (m + 1)
  set c2_nat : ℕ := (m + 1) ^ 2 * dmax_nat + 1
  set invC1_nat : ℕ := 2 * (m + 1) ^ 2 * 8 ^ (m + 1) * L * nm
  set c1 : ℝ := 1 / (invC1_nat : ℝ)
  set c2 : ℝ := (c2_nat : ℝ)
  have hc1_pos : 0 < c1 := by positivity
  have hc2_pos : 0 < c2 := by positivity
  -- Initial majorant w0 ∈ ThickPart Q eps
  obtain ⟨w0, hw0_low⟩ := exists_initial_majorant hsym hQ hGQ M hM1 hM
  have hw0_T : w0 ∈ ThickPart Q eps := by
    intro v hv
    have hv1 : (1 : ℝ) ≤ ∑ i, (v i : ℝ) ^ 2 := by
      have ⟨i0, hi0⟩ : ∃ i, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      have hsq1 : (1 : ℝ) ≤ (v i0 : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ (v i0) ^ 2 := by nlinarith [Int.one_le_abs hi0, sq_abs (v i0)]
        exact_mod_cast this
      have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (v j : ℝ)) (Finset.mem_univ i0)
      linarith
    have h1 := hw0_low (fun i => (v i : ℝ))
    have hnm_eq : (((m + 1) * M : ℝ) ^ (m + 1)) = (nm : ℝ) := by dsimp [nm]; push_cast; rfl
    rw [hnm_eq] at h1
    have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have hnm_posR : (0 : ℝ) < (nm : ℝ) := by exact_mod_cast hnm_pos
    have heps_le : eps ≤ 1 / (nm : ℝ) := by
      dsimp [eps]
      rw [div_le_div_iff₀ (by positivity) hnm_posR]
      nlinarith
    nlinarith
  -- Solution majorant wx ∈ ThickPart Q eps
  obtain ⟨wx, hwx_T, hwx_val⟩ := exists_sol_majorant hm1 hQ hGQ heps_pos heps1 hlam0 heps_lam hcase x hx
  -- Path γ in ThickPart Q eps from w0 to wx
  obtain ⟨γ, hγ_cont, hγ0, hγ1, hγ_T⟩ := thickPart_path_connected hQ hGQ heps_pos heps1 w0 wx hw0_T hwx_T
  -- Define open cover C U of ThickPart Q eps
  let C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ → Set (Fin m → ℝ) := fun U =>
    { w | ∀ z : Fin (m + 1) → ℝ, z ≠ 0 →
        c1 * ∑ i, (z i) ^ 2 <
          dotProduct z (((U.map Int.cast).transpose * Smat Q w * U.map Int.cast) *ᵥ z) ∧
        dotProduct z (((U.map Int.cast).transpose * Smat Q w * U.map Int.cast) *ᵥ z) <
          c2 * ∑ i, (z i) ^ 2 }
  -- Bound |det G| ≤ nm
  have hdetG_le : |(Matrix.of G).det| ≤ (nm : ℤ) := by
    rw [Matrix.det_apply]
    have h1 : |∑ σ : Equiv.Perm (Fin (m + 1)), (Equiv.Perm.sign σ : ℤ) * ∏ i, G (σ i) i| ≤
        ∑ σ : Equiv.Perm (Fin (m + 1)), |(Equiv.Perm.sign σ : ℤ) * ∏ i, G (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ σ : Equiv.Perm (Fin (m + 1)),
        |(Equiv.Perm.sign σ : ℤ) * ∏ i, G (σ i) i| ≤ (M : ℤ) ^ (m + 1) := by
      intro σ
      have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [abs_mul, hsign, one_mul, Finset.abs_prod]
      calc ∏ i : Fin (m + 1), |G (σ i) i|
          ≤ ∏ _i : Fin (m + 1), (M : ℤ) := by
            refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
            rw [Int.abs_eq_natAbs]; exact_mod_cast hM (σ i) i
        _ = (M : ℤ) ^ (m + 1) := by simp
    have hsum_le : ∑ σ : Equiv.Perm (Fin (m + 1)), |(Equiv.Perm.sign σ : ℤ) * ∏ i, G (σ i) i| ≤
        (Nat.factorial (m + 1) : ℤ) * (M : ℤ) ^ (m + 1) := by
      calc ∑ σ : Equiv.Perm (Fin (m + 1)), |(Equiv.Perm.sign σ : ℤ) * ∏ i, G (σ i) i|
          ≤ ∑ _σ : Equiv.Perm (Fin (m + 1)), (M : ℤ) ^ (m + 1) := Finset.sum_le_sum fun σ _ => hterm σ
        _ = (Fintype.card (Equiv.Perm (Fin (m + 1))) : ℤ) * (M : ℤ) ^ (m + 1) := by simp
        _ = (Nat.factorial (m + 1) : ℤ) * (M : ℤ) ^ (m + 1) := by rw [Fintype.card_perm, Fintype.card_fin]
    have hfac : Nat.factorial (m + 1) ≤ (m + 1) ^ (m + 1) := Nat.factorial_le_pow (m + 1)
    have hfacZ : (Nat.factorial (m + 1) : ℤ) ≤ ((m + 1 : ℤ) ^ (m + 1)) := by exact_mod_cast hfac
    have hnmZ : (nm : ℤ) = ((m + 1 : ℤ) ^ (m + 1)) * (M : ℤ) ^ (m + 1) := by
      dsimp [nm]; rw [mul_pow]
    rw [hnmZ]
    have hMnn : (0 : ℤ) ≤ (M : ℤ) ^ (m + 1) := by positivity
    calc |∑ σ : Equiv.Perm (Fin (m + 1)), (Equiv.Perm.sign σ : ℤ) * ∏ i, G (σ i) i|
        ≤ ∑ σ : Equiv.Perm (Fin (m + 1)), |(Equiv.Perm.sign σ : ℤ) * ∏ i, G (σ i) i| := h1
      _ ≤ (Nat.factorial (m + 1) : ℤ) * (M : ℤ) ^ (m + 1) := hsum_le
      _ ≤ (m + 1 : ℤ) ^ (m + 1) * (M : ℤ) ^ (m + 1) := mul_le_mul_of_nonneg_right hfacZ hMnn
  -- Every w ∈ ThickPart Q eps lies in C U for some unimodular U
  have hcover : ∀ w ∈ ThickPart Q eps, ∃ U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ, IsUnit U ∧ w ∈ C U := by
    intro w hw
    obtain ⟨U, Lmat, d, hU_unit, hL_diag, hL_low, hL_up, hd_pos, hd_step, hd_min, hfact⟩ :=
      kz_reduction (Smat Q w) (Smat_posDef hQ w)
    have hd0_ge : eps ≤ d 0 := by
      have he0 : (fun i : Fin (m + 1) => if i = 0 then (1 : ℤ) else 0) ≠ 0 := by
        intro h0; have := congrFun h0 0; simp at this
      have hmin_ge : eps ≤ d 0 := by
        -- d 0 = (U e0)^T S (U e0) ≥ eps since w ∈ ThickPart Q eps and U e0 ≠ 0
        let e0 : Fin (m + 1) → ℤ := fun i => if i = 0 then 1 else 0
        let v := U *ᵥ e0
        have hv_ne : v ≠ 0 := by
          intro h0; obtain ⟨u, hu⟩ := hU_unit
          have : u⁻¹.1 *ᵥ (U *ᵥ e0) = 0 := by change u⁻¹.1 *ᵥ v = 0; rw [h0, Matrix.mulVec_zero]
          rw [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec] at this
          exact he0 this
        have hval : dotProduct (fun i => (v i : ℝ)) (Smat Q w *ᵥ (fun i => (v i : ℝ))) = d 0 := by
          have hvR : (fun i => (v i : ℝ)) = (U.map Int.cast) *ᵥ (fun i => (e0 i : ℝ)) := by
            ext i; simp [v, Matrix.mulVec, dotProduct]
          have hconj : dotProduct (fun i => (v i : ℝ)) (Smat Q w *ᵥ (fun i => (v i : ℝ))) =
              dotProduct (fun i => (e0 i : ℝ)) (((U.map Int.cast).transpose * Smat Q w * U.map Int.cast) *ᵥ (fun i => (e0 i : ℝ))) := by
            rw [hvR]; symm
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          rw [hconj, hfact]
          have hLe0 : Lmat *ᵥ (fun i => (e0 i : ℝ)) = fun i => (e0 i : ℝ) := by
            ext i; simp only [Matrix.mulVec, dotProduct, e0, Int.cast_ite, Int.cast_one, Int.cast_zero,
              mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            by_cases hi : i = 0
            · subst hi; simp [hL_diag]
            · rw [if_neg hi]; exact hL_low i 0 (Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0)))
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose, hLe0]
          unfold dotProduct
          simp only [Matrix.mulVec_diagonal]
          rw [Finset.sum_eq_single (0 : Fin (m + 1))]
          · simp [e0]
          · intro j _ hj; simp [e0, hj]
          · intro h; exact absurd (Finset.mem_univ 0) h
        rw [← hval]
        exact hw v hv_ne
      exact hmin_ge
    have hd_lo : ∀ i : Fin (m + 1), dmin ≤ d i := by
      intro i
      have hind_d : ∀ k : ℕ, (hk : k < m + 1) → (1 / 2 : ℝ) ^ k * d 0 ≤ d ⟨k, hk⟩ := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k' ihk =>
          intro hk
          have h1 := hd_step ⟨k', by omega⟩ hk
          have h2 := ihk (by omega)
          have hd_nn : 0 ≤ d ⟨k', by omega⟩ := le_of_lt (hd_pos _)
          calc (1 / 2 : ℝ) ^ (k' + 1) * d 0 = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k' * d 0) := by ring
            _ ≤ (1 / 2 : ℝ) * d ⟨k', by omega⟩ := mul_le_mul_of_nonneg_left h2 (by norm_num)
            _ ≤ (3 / 4 : ℝ) * d ⟨k', by omega⟩ := by linarith
            _ ≤ d ⟨k' + 1, hk⟩ := h1
      have h1 := hind_d i.1 i.2
      have hpow : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (i : ℕ) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_lt i.2)
      have hd0_nn : 0 ≤ d 0 := le_of_lt (hd_pos 0)
      have h2 : (1 / 2 : ℝ) ^ (m + 1) * eps ≤ (1 / 2 : ℝ) ^ (i : ℕ) * d 0 :=
        mul_le_mul hpow hd0_ge (le_of_lt heps_pos) (pow_nonneg (by norm_num) _)
      have hdm : dmin = (1 / 2 : ℝ) ^ (m + 1) * eps := by dsimp [dmin]; rw [one_div, inv_pow]; ring
      linarith
    have hprod_d : ∏ i : Fin (m + 1), d i = ((|(Matrix.of G).det| : ℤ) : ℝ) := by
      have hdet := congrArg Matrix.det hfact
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_transpose, Matrix.det_diagonal] at hdet
      have hLdet : Lmat.det = 1 := by
        rw [Matrix.det_of_isUpperTriangular]
        · simp [hL_diag]
        · intro i j hij; exact hL_low i j hij
      have hUdet : (U.map (Int.cast : ℤ → ℝ)).det * (U.map (Int.cast : ℤ → ℝ)).det = 1 := by
        have hcast : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) :=
          ((Int.castRingHom ℝ).map_det U).symm
        rw [hcast]
        have hu := Int.isUnit_iff.1 ((Matrix.isUnit_iff_isUnit_det U).1 hU_unit)
        rcases hu with h1 | h1 <;> rw [h1] <;> norm_num
      rw [hLdet, one_mul, mul_one, Smat_det hGQ w] at hdet
      have h1 : (U.map (Int.cast : ℤ → ℝ)).det * ((|(Matrix.of G).det| : ℤ) : ℝ) *
          (U.map (Int.cast : ℤ → ℝ)).det = ((|(Matrix.of G).det| : ℤ) : ℝ) := by
        calc _ = ((U.map (Int.cast : ℤ → ℝ)).det * (U.map (Int.cast : ℤ → ℝ)).det) *
            ((|(Matrix.of G).det| : ℤ) : ℝ) := by ring
          _ = ((|(Matrix.of G).det| : ℤ) : ℝ) := by rw [hUdet, one_mul]
      linarith
    have hd_hi : ∀ i : Fin (m + 1), d i ≤ (dmax_nat : ℝ) := by
      intro i
      have hprod_ge : dmin ^ m ≤ ∏ j ∈ Finset.univ.erase i, d j := by
        calc dmin ^ m = ∏ _j ∈ Finset.univ.erase i, dmin := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; simp
          _ ≤ ∏ j ∈ Finset.univ.erase i, d j :=
              Finset.prod_le_prod (fun _ _ => le_of_lt hdmin_pos) (fun j _ => hd_lo j)
      have hsplit : ∏ j, d j = d i * ∏ j ∈ Finset.univ.erase i, d j :=
        (Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)).symm
      have hdet_leR : ((|(Matrix.of G).det| : ℤ) : ℝ) ≤ (nm : ℝ) := by exact_mod_cast hdetG_le
      have h1 : d i * dmin ^ m ≤ (nm : ℝ) := by
        have hpos_i : 0 ≤ d i := le_of_lt (hd_pos i)
        calc d i * dmin ^ m ≤ d i * ∏ j ∈ Finset.univ.erase i, d j := mul_le_mul_of_nonneg_left hprod_ge hpos_i
          _ = ∏ j, d j := hsplit.symm
          _ = ((|(Matrix.of G).det| : ℤ) : ℝ) := hprod_d
          _ ≤ (nm : ℝ) := hdet_leR
      have hdm_le1 : dmin ≤ 1 := by
        dsimp [dmin]; rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
        linarith
      have hpow_le : dmin ^ (m + 1) ≤ dmin ^ m :=
        pow_le_pow_of_le_one (le_of_lt hdmin_pos) hdm_le1 (Nat.le_succ m)
      have h2 : d i * dmin ^ (m + 1) ≤ (nm : ℝ) := by nlinarith [hd_pos i]
      have hdmin_eq : dmin = 1 / ((2 ^ (m + 1) * L * nm : ℕ) : ℝ) := by
        dsimp [dmin, eps]; push_cast; ring
      rw [hdmin_eq, div_pow, one_pow] at h2
      have hdmax_eq : (dmax_nat : ℝ) = (nm : ℝ) * (((2 ^ (m + 1) * L * nm : ℕ) : ℝ) ^ (m + 1)) := by
        dsimp [dmax_nat]; push_cast; rfl
      rw [hdmax_eq]
      have hden_pos : 0 < ((2 ^ (m + 1) * L * nm : ℕ) : ℝ) ^ (m + 1) := by positivity
      have h3 : d i / (((2 ^ (m + 1) * L * nm : ℕ) : ℝ) ^ (m + 1)) ≤ (nm : ℝ) := by
        simpa [div_eq_mul_inv] using h2
      exact (div_le_iff₀ hden_pos).1 h3
    refine ⟨U, hU_unit, fun z hz => ?_⟩
    rw [hfact]
    obtain ⟨hlo, hhi⟩ := kz_quadratic_bounds hdmin_pos hL_diag hL_low hL_up hd_lo hd_hi z
    have hsum_pos : 0 < ∑ i, (z i) ^ 2 := by
      have ⟨i0, hi0⟩ : ∃ i, z i ≠ 0 := by
        by_contra hall; push Not at hall; exact hz (funext hall)
      have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (z j)) (Finset.mem_univ i0)
      linarith [sq_pos_of_ne_zero hi0]
    have hc1_lt : c1 < dmin / (((m + 1 : ℝ) ^ 2) * (4 : ℝ) ^ (m + 1)) := by
      have h1 : dmin / (((m + 1 : ℝ) ^ 2) * (4 : ℝ) ^ (m + 1)) = 2 * c1 := by
        dsimp [c1, invC1_nat, dmin, eps]
        have h8 : (8 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 1) * (4 : ℝ) ^ (m + 1) := by
          rw [← mul_pow]; norm_num
        push_cast; rw [h8]
        have hne1 : ((m + 1 : ℝ) ^ 2) ≠ 0 := by positivity
        have hne2 : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
        have hne3 : (4 : ℝ) ^ (m + 1) ≠ 0 := by positivity
        have hne4 : (L : ℝ) ≠ 0 := by positivity
        have hne5 : (nm : ℝ) ≠ 0 := by positivity
        field_simp [hne1, hne2, hne3, hne4, hne5]; try ring
      linarith
    have hc2_gt : ((m + 1 : ℝ) ^ 2 * (dmax_nat : ℝ)) < c2 := by
      dsimp [c2, c2_nat]; push_cast; linarith
    push_cast at hlo hhi
    constructor
    · calc c1 * ∑ i, (z i) ^ 2 < (dmin / (((m + 1 : ℝ) ^ 2) * (4 : ℝ) ^ (m + 1))) * ∑ i, (z i) ^ 2 :=
            mul_lt_mul_of_pos_right hc1_lt hsum_pos
        _ ≤ _ := hlo
    · calc _ ≤ ((m + 1 : ℝ) ^ 2 * (dmax_nat : ℝ)) * ∑ i, (z i) ^ 2 := hhi
        _ < c2 * ∑ i, (z i) ^ 2 := mul_lt_mul_of_pos_right hc2_gt hsum_pos
  -- Each C U is open in Fin m → ℝ
  have hC_open : ∀ U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ, IsOpen (C U) := by
    intro U
    let sph : Set (Fin (m + 1) → ℝ) := { z | ∑ i, (z i) ^ 2 = 1 }
    have hsph_comp : IsCompact sph := by
      have hclosed : IsClosed sph := isClosed_eq
        (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const
      have hsub : sph ⊆ Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
        intro z hz i _
        have h1 : (z i) ^ 2 ≤ 1 := by
          have hz' : ∑ j, (z j) ^ 2 = 1 := hz
          have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (z j)) (Finset.mem_univ i)
          linarith
        exact abs_le.1 (by nlinarith [sq_abs (z i), abs_nonneg (z i)])
      exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
    let fU : (Fin m → ℝ) × (Fin (m + 1) → ℝ) → ℝ :=
      fun p => dotProduct p.2 (((U.map Int.cast).transpose * Smat Q p.1 * U.map Int.cast) *ᵥ p.2)
    have hfU_cont : Continuous fU := by
      have heq : fU = fun p =>
          2 * (dotProduct (Q *ᵥ (U.map Int.cast *ᵥ p.2)) (Jmat (m + 1) *ᵥ uHyp p.1)) ^ 2 +
          dotProduct (Q *ᵥ (U.map Int.cast *ᵥ p.2)) (Jmat (m + 1) *ᵥ (Q *ᵥ (U.map Int.cast *ᵥ p.2))) := by
        funext p; dsimp [fU, Smat]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_Hmat]
      rw [heq]
      have hQU : Continuous (fun p : (Fin m → ℝ) × (Fin (m + 1) → ℝ) => Q *ᵥ (U.map Int.cast *ᵥ p.2)) :=
        continuous_pi fun i => by
          simp only [Matrix.mulVec, dotProduct]
          exact continuous_finsetSum _ fun j _ =>
            continuous_const.mul (continuous_finsetSum _ fun k _ =>
              continuous_const.mul ((continuous_apply k).comp continuous_snd))
      have hJu : Continuous (fun p : (Fin m → ℝ) × (Fin (m + 1) → ℝ) => Jmat (m + 1) *ᵥ uHyp p.1) :=
        continuous_pi fun i => by
          simp only [Matrix.mulVec, dotProduct]
          exact continuous_finsetSum _ fun j _ =>
            continuous_const.mul ((continuous_apply j).comp (continuous_uHyp.comp continuous_fst))
      have hJQ : Continuous (fun p : (Fin m → ℝ) × (Fin (m + 1) → ℝ) => Jmat (m + 1) *ᵥ (Q *ᵥ (U.map Int.cast *ᵥ p.2))) :=
        continuous_pi fun i => by
          simp only [Matrix.mulVec, dotProduct]
          exact continuous_finsetSum _ fun j _ =>
            continuous_const.mul ((continuous_apply j).comp hQU)
      exact (continuous_const.mul ((continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp hQU).mul ((continuous_apply i).comp hJu)).pow 2)).add
        (continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp hQU).mul ((continuous_apply i).comp hJQ))
    have hC_eq : C U = { w | ∀ z ∈ sph, c1 < fU (w, z) ∧ fU (w, z) < c2 } := by
      ext w
      constructor
      · intro hw z hz
        have hz_ne : z ≠ 0 := by intro h0; simp [sph, h0] at hz
        have h := hw z hz_ne
        rw [hz, mul_one, mul_one] at h
        exact h
      · intro hw z hz
        set r := Real.sqrt (∑ i, (z i) ^ 2)
        have hr_pos : 0 < r := by
          apply Real.sqrt_pos.2
          have ⟨i0, hi0⟩ : ∃ i, z i ≠ 0 := by
            by_contra hall; push Not at hall; exact hz (funext hall)
          have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (z j)) (Finset.mem_univ i0)
          linarith [sq_pos_of_ne_zero hi0]
        let u : Fin (m + 1) → ℝ := (1 / r) • z
        have hu_mem : u ∈ sph := by
          dsimp [sph, u]
          simp only [mul_pow, ← Finset.mul_sum, one_div, inv_pow]
          have hr2 : r ^ 2 = ∑ i, (z i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          rw [hr2]
          have hne : ∑ i, (z i) ^ 2 ≠ 0 := by
            have : 0 < r ^ 2 := sq_pos_of_pos hr_pos; linarith
          exact inv_mul_cancel₀ hne
        have ⟨hlo, hhi⟩ := hw u hu_mem
        have hscale : fU (w, u) = (1 / r ^ 2) * fU (w, z) := by
          dsimp [fU, u]
          rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
        rw [hscale] at hlo hhi
        have hr2 : r ^ 2 = ∑ i, (z i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
        constructor
        · rw [← hr2]
          have := mul_lt_mul_of_pos_right hlo hr2_pos
          have hc : 1 / r ^ 2 * fU (w, z) * r ^ 2 = fU (w, z) := by field_simp [ne_of_gt hr2_pos]
          linarith
        · rw [← hr2]
          have := mul_lt_mul_of_pos_right hhi hr2_pos
          have hc : 1 / r ^ 2 * fU (w, z) * r ^ 2 = fU (w, z) := by field_simp [ne_of_gt hr2_pos]
          linarith
    rw [hC_eq, isOpen_iff_mem_nhds]
    intro w hw
    have hopen_pair : IsOpen { p : (Fin m → ℝ) × (Fin (m + 1) → ℝ) | c1 < fU p ∧ fU p < c2 } :=
      (isOpen_lt continuous_const hfU_cont).inter (isOpen_lt hfU_cont continuous_const)
    obtain ⟨U_nbhd, V_nbhd, hU_open, _, hwU, hsphV, hsub⟩ :=
      generalized_tube_lemma isCompact_singleton hsph_comp hopen_pair (by
        rintro ⟨w', z⟩ ⟨hw', hz⟩
        rw [Set.mem_singleton_iff] at hw'; subst hw'
        exact hw z hz)
    exact mem_nhds_iff.2 ⟨U_nbhd, fun w' hw' z hz => hsub ⟨hw', hsphV hz⟩, hU_open, hwU rfl⟩
  -- Pick U0 for w0 and Ux for wx
  obtain ⟨U0, hU0_unit, hU0_mem⟩ := hcover w0 hw0_T
  obtain ⟨Ux, hUx_unit, hUx_mem⟩ := hcover wx hwx_T
  -- Nerve graph reachability along γ([0, 1])
  let Adj : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ → Prop :=
    fun U₁ U₂ => IsUnit U₁ ∧ IsUnit U₂ ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ C U₁ ∧ γ t ∈ C U₂
  let Reach : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ → Prop :=
    fun U => Relation.ReflTransGen Adj U0 U
  have hUx_reach : Reach Ux := by
    let A : Set ℝ := ⋃ (U : { U // IsUnit U ∧ Reach U }), γ ⁻¹' C U.1
    let B : Set ℝ := ⋃ (U : { U // IsUnit U ∧ ¬ Reach U }), γ ⁻¹' C U.1
    have hA_open : IsOpen A := isOpen_iUnion fun U => (hC_open U.1).preimage hγ_cont
    have hB_open : IsOpen B := isOpen_iUnion fun U => (hC_open U.1).preimage hγ_cont
    have hcov_Icc : Set.Icc (0 : ℝ) 1 ⊆ A ∪ B := by
      intro t ht
      obtain ⟨U, hU_unit, hU_mem⟩ := hcover (γ t) (hγ_T t ht)
      by_cases hR : Reach U
      · exact Or.inl (Set.mem_iUnion.2 ⟨⟨U, hU_unit, hR⟩, hU_mem⟩)
      · exact Or.inr (Set.mem_iUnion.2 ⟨⟨U, hU_unit, hR⟩, hU_mem⟩)
    have hdisj : Set.Icc (0 : ℝ) 1 ∩ (A ∩ B) = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro ht htA htB
      obtain ⟨⟨U₁, hU1_u, hU1_r⟩, h1⟩ := Set.mem_iUnion.1 htA
      obtain ⟨⟨U₂, hU2_u, hU2_nr⟩, h2⟩ := Set.mem_iUnion.1 htB
      exact hU2_nr (Relation.ReflTransGen.tail hU1_r ⟨hU1_u, hU2_u, t, ht, h1, h2⟩)
    have h0_A : (0 : ℝ) ∈ A := Set.mem_iUnion.2 ⟨⟨U0, hU0_unit, Relation.ReflTransGen.refl⟩, by simpa [hγ0] using hU0_mem⟩
    have h1_Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h1_A : (1 : ℝ) ∈ A := by
      rcases (isPreconnected_iff_subset_of_disjoint.1 isPreconnected_Icc) A B hA_open hB_open
        hcov_Icc hdisj with hL | hR
      · exact hL h1_Icc
      · exfalso
        have h1 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ (A ∩ B) := ⟨h0_Icc, h0_A, hR h0_Icc⟩
        rw [hdisj] at h1; exact h1
    obtain ⟨⟨U_end, hUe_u, hUe_r⟩, hUe_mem⟩ := Set.mem_iUnion.1 h1_A
    exact Relation.ReflTransGen.tail hUe_r ⟨hUe_u, hUx_unit, 1, h1_Icc, hUe_mem, by simpa [hγ1] using hUx_mem⟩
  -- Extract bounds on G_U = Uᵀ G U and transition W = U₁⁻¹ U₂
  set bW : ℕ := c2_nat * invC1_nat
  set b0 : ℕ := c2_nat * nm
  set bX : ℕ := L * invC1_nat
  set nMat : ℕ := (2 * c2_nat + 1) ^ ((m + 1) ^ 2)
  have hG_bound : ∀ U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ, ∀ w, w ∈ C U →
      ∀ i j, ((U.transpose * Matrix.of G * U) i j).natAbs ≤ c2_nat := by
    intro U w hw i j
    let ei : Fin (m + 1) → ℝ := fun k => if k = i then 1 else 0
    let ej : Fin (m + 1) → ℝ := fun k => if k = j then 1 else 0
    have hei_ne : ei ≠ 0 := by intro h0; have := congrFun h0 i; simp [ei] at this
    have hej_ne : ej ≠ 0 := by intro h0; have := congrFun h0 j; simp [ej] at this
    have hi_lt := (hw ei hei_ne).2
    have hj_lt := (hw ej hej_ne).2
    have hsum_ei : ∑ k, (ei k) ^ 2 = 1 := by simp [ei]
    have hsum_ej : ∑ k, (ej k) ^ 2 = 1 := by simp [ej]
    rw [hsum_ei, mul_one] at hi_lt
    rw [hsum_ej, mul_one] at hj_lt
    have hent : ((U.transpose * Matrix.of G * U) i j : ℝ) =
        dotProduct (U.map Int.cast *ᵥ ei) (Matrix.of (fun a b => (G a b : ℝ)) *ᵥ (U.map Int.cast *ᵥ ej)) := by
      let UR : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := U.map Int.cast
      have hcast : ((U.transpose * Matrix.of G * U) i j : ℝ) =
          (UR.transpose * Matrix.of (fun a b => (G a b : ℝ)) * UR) i j := by
        simp only [UR, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.map_apply,
          Int.cast_sum, Int.cast_mul]
      rw [hcast]
      have hdot : dotProduct ei ((UR.transpose * Matrix.of (fun a b => (G a b : ℝ)) * UR) *ᵥ ej) =
          (UR.transpose * Matrix.of (fun a b => (G a b : ℝ)) * UR) i j := by
        simp [dotProduct, Matrix.mulVec, ei, ej]
      rw [← hdot, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hcs := Smat_cauchy_schwarz hGQ w (U.map Int.cast *ᵥ ei) (U.map Int.cast *ᵥ ej)
    rw [← hent] at hcs
    have hS1 : dotProduct (U.map Int.cast *ᵥ ei) (Smat Q w *ᵥ (U.map Int.cast *ᵥ ei)) < c2 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hi_lt
      exact hi_lt
    have hS2 : dotProduct (U.map Int.cast *ᵥ ej) (Smat Q w *ᵥ (U.map Int.cast *ᵥ ej)) < c2 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hj_lt
      exact hj_lt
    have hle : |((U.transpose * Matrix.of G * U) i j : ℝ)| ≤ c2 := by
      have h1 : Real.sqrt (dotProduct (U.map Int.cast *ᵥ ei) (Smat Q w *ᵥ (U.map Int.cast *ᵥ ei))) ≤ Real.sqrt c2 :=
        Real.sqrt_le_sqrt (le_of_lt hS1)
      have h2 : Real.sqrt (dotProduct (U.map Int.cast *ᵥ ej) (Smat Q w *ᵥ (U.map Int.cast *ᵥ ej))) ≤ Real.sqrt c2 :=
        Real.sqrt_le_sqrt (le_of_lt hS2)
      have h3 : Real.sqrt c2 * Real.sqrt c2 = c2 := Real.mul_self_sqrt (le_of_lt hc2_pos)
      calc |((U.transpose * Matrix.of G * U) i j : ℝ)|
          ≤ Real.sqrt (dotProduct (U.map Int.cast *ᵥ ei) (Smat Q w *ᵥ (U.map Int.cast *ᵥ ei))) *
            Real.sqrt (dotProduct (U.map Int.cast *ᵥ ej) (Smat Q w *ᵥ (U.map Int.cast *ᵥ ej))) := hcs
        _ ≤ Real.sqrt c2 * Real.sqrt c2 :=
            mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = c2 := h3
    have hnat : (((U.transpose * Matrix.of G * U) i j).natAbs : ℝ) ≤ (c2_nat : ℝ) := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]; exact hle
    exact_mod_cast hnat
  have hW_bound : ∀ U₁ U₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
      Adj U₁ U₂ → ∃ W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
        (∀ i j, (W i j).natAbs ≤ bW) ∧
        W.transpose * (U₁.transpose * Matrix.of G * U₁) * W = U₂.transpose * Matrix.of G * U₂ := by
    rintro U₁ U₂ ⟨hU1_u, _, t, _, h1, h2⟩
    let W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := hU1_u.unit⁻¹.1 * U₂
    refine ⟨W, fun i j => ?_, ?_⟩
    · let ej : Fin (m + 1) → ℝ := fun k => if k = j then 1 else 0
      have hej_ne : ej ≠ 0 := by intro h0; have := congrFun h0 j; simp [ej] at this
      let z := W.map (Int.cast : ℤ → ℝ) *ᵥ ej
      have hz_eq : U₁.map (Int.cast : ℤ → ℝ) *ᵥ z = U₂.map (Int.cast : ℤ → ℝ) *ᵥ ej := by
        dsimp [z]
        rw [Matrix.mulVec_mulVec]
        have hmul : U₁ * W = U₂ := by
          dsimp [W]; rw [← Matrix.mul_assoc, hU1_u.mul_val_inv, Matrix.one_mul]
        have hcast : U₁.map (Int.cast : ℤ → ℝ) * W.map (Int.cast : ℤ → ℝ) = U₂.map (Int.cast : ℤ → ℝ) := by
          rw [← hmul]; ext a b; simp only [Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
        exact congrArg (· *ᵥ ej) hcast
      have hsum_ej : ∑ k, (ej k) ^ 2 = 1 := by simp [ej]
      have hhi : dotProduct z (((U₁.map Int.cast).transpose * Smat Q (γ t) * U₁.map Int.cast) *ᵥ z) < c2 := by
        have h := (h2 ej hej_ne).2
        rw [hsum_ej, mul_one] at h
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h ⊢
        rw [hz_eq]; exact h
      by_cases hz0 : z = 0
      · have hWij : W i j = 0 := by
          have := congrFun hz0 i; simp [z, Matrix.mulVec, dotProduct, ej] at this
          exact Int.cast_eq_zero.1 this
        rw [hWij]; simp
      · have hlo := (h1 z hz0).1
        have hzi_sq : (W i j : ℝ) ^ 2 ≤ ∑ k, (z k) ^ 2 := by
          have hzi : z i = (W i j : ℝ) := by simp [z, Matrix.mulVec, dotProduct, ej]
          rw [← hzi]
          exact Finset.single_le_sum (f := fun k : Fin (m + 1) => (z k) ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
        have hsq : (W i j : ℝ) ^ 2 ≤ (bW : ℝ) := by
          have h1' : c1 * (W i j : ℝ) ^ 2 < c2 := by nlinarith
          have h2' : (W i j : ℝ) ^ 2 < c2 / c1 := (lt_div_iff₀ hc1_pos).2 (by linarith)
          have h3' : c2 / c1 = (bW : ℝ) := by
            dsimp [c2, c1, bW]; push_cast; field_simp; try ring
          linarith
        have hnat : ((W i j).natAbs : ℝ) ^ 2 ≤ (bW : ℝ) := by
          rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]; exact hsq
        have hnat' : (W i j).natAbs ^ 2 ≤ bW := by exact_mod_cast hnat
        exact le_trans (Nat.le_self_pow (by norm_num) _) hnat'
    · have hmul : U₁ * W = U₂ := by
        dsimp [W]; rw [← Matrix.mul_assoc, hU1_u.mul_val_inv, Matrix.one_mul]
      have htmul : W.transpose * U₁.transpose = U₂.transpose := by
        rw [← Matrix.transpose_mul, hmul]
      calc W.transpose * (U₁.transpose * Matrix.of G * U₁) * W
          = (W.transpose * U₁.transpose) * Matrix.of G * (U₁ * W) := by simp only [Matrix.mul_assoc]
        _ = U₂.transpose * Matrix.of G * U₂ := by rw [htmul, hmul]
  -- Build a chain of bounded matrices from G0 = U0ᵀ G U0 to Gx = Uxᵀ G Ux, then shortcut cycles!
  let G0 := U0.transpose * Matrix.of G * U0
  let Gx := Ux.transpose * Matrix.of G * Ux
  have hchain : ∃ (k : ℕ) (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ),
      k + 1 ≤ nMat ∧
      (∀ i j, (W i j).natAbs ≤ ((m + 1) * bW) ^ k) ∧
      W.transpose * G0 * W = Gx := by
    -- First extract a raw list of matrices (G_0, ..., G_r) with bounded steps
    have hraw : ∀ U, Reach U →
        ∃ (Gs : List (Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ))
          (Ws : List (Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ))
          (_hlen : Gs.length = Ws.length + 1),
          Gs.head? = some G0 ∧
          Gs.getLast? = some (U.transpose * Matrix.of G * U) ∧
          (∀ A ∈ Gs, ∀ i j, (A i j).natAbs ≤ c2_nat) ∧
          (∀ W ∈ Ws, ∀ i j, (W i j).natAbs ≤ bW) ∧
          (∀ (r : ℕ) (h1 : r < Ws.length),
            Ws[r].transpose * Gs[r]'(by omega) * Ws[r] = Gs[r + 1]'(by omega)) := by
      intro U hR
      induction hR with
      | refl =>
        refine ⟨[G0], [], rfl, rfl, rfl, ?_, by simp, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
        intro A hA
        rw [List.mem_singleton] at hA; subst hA
        exact hG_bound U0 w0 hU0_mem
      | @tail U₁ U₂ _ hadj ih =>
        obtain ⟨Gs, Ws, hlen, hhead, hlast, hGs, hWs, hstep⟩ := ih
        obtain ⟨W, hW_b, hW_eq⟩ := hW_bound U₁ U₂ hadj
        obtain ⟨_, _, t, _, _, hU2_mem⟩ := hadj
        refine ⟨Gs ++ [U₂.transpose * Matrix.of G * U₂], Ws ++ [W], by simp [hlen], ?_, ?_, ?_, ?_, ?_⟩
        · cases Gs with
          | nil => simp at hlen
          | cons g gs => simpa using hhead
        · simp
        · intro A hA
          rcases List.mem_append.1 hA with h1 | h2
          · exact hGs A h1
          · rw [List.mem_singleton] at h2; subst h2
            exact hG_bound U₂ (γ t) hU2_mem
        · intro W' hW'
          rcases List.mem_append.1 hW' with h1 | h2
          · exact hWs W' h1
          · rw [List.mem_singleton] at h2; subst h2; exact hW_b
        · intro r hr
          simp only [List.length_append, List.length_singleton] at hr
          by_cases hlt : r < Ws.length
          · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega),
              List.getElem_append_left (by omega)]
            exact hstep r hlt
          · have hr_eq : r = Ws.length := by omega
            subst hr_eq
            rw [List.getElem_append_right (le_refl _), List.getElem_append_left (by omega),
              List.getElem_append_right (by omega)]
            have hlast_eq : Gs[Ws.length]'(by omega) = U₁.transpose * Matrix.of G * U₁ := by
              have hne : Gs ≠ [] := by intro h; simp [h] at hlen
              have h1 := List.getLast?_eq_some_getLast hne
              rw [hlast] at h1
              have h2 := Option.some.inj h1
              rw [List.getLast_eq_getElem] at h2
              simpa [hlen] using h2.symm
            simp only [hlen, Nat.sub_self, List.getElem_cons_zero]
            rw [hlast_eq]; exact hW_eq
    obtain ⟨Gs, Ws, hlen, hhead, hlast, hGs, hWs, hstep⟩ := hraw Ux hUx_reach
    -- Shortcut cycles by strong induction on Ws.length
    have hshort : ∀ N : ℕ, ∀ (Gs : List (Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ))
        (Ws : List (Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)),
        Ws.length = N →
        (_hlen_in : Gs.length = Ws.length + 1) →
        Gs.head? = some G0 →
        Gs.getLast? = some Gx →
        (∀ A ∈ Gs, ∀ i j, (A i j).natAbs ≤ c2_nat) →
        (∀ W ∈ Ws, ∀ i j, (W i j).natAbs ≤ bW) →
        (∀ (r : ℕ) (h1 : r < Ws.length),
          Ws[r].transpose * Gs[r]'(by omega) * Ws[r] = Gs[r + 1]'(by omega)) →
        ∃ (Gs' : List (Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ))
          (Ws' : List (Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ))
          (_hlen' : Gs'.length = Ws'.length + 1),
          Gs'.Nodup ∧
          Gs'.head? = some G0 ∧
          Gs'.getLast? = some Gx ∧
          (∀ A ∈ Gs', ∀ i j, (A i j).natAbs ≤ c2_nat) ∧
          (∀ W ∈ Ws', ∀ i j, (W i j).natAbs ≤ bW) ∧
          (∀ (r : ℕ) (h1 : r < Ws'.length),
            Ws'[r].transpose * Gs'[r]'(by omega) * Ws'[r] = Gs'[r + 1]'(by omega)) := by
      intro N
      induction N using Nat.strongRecOn with
      | ind N ih =>
        intro Gs Ws hN hlen hhead hlast hGs hWs hstep
        by_cases hnd : Gs.Nodup
        · exact ⟨Gs, Ws, hlen, hnd, hhead, hlast, hGs, hWs, hstep⟩
        · have hex_dup : ∃ (a b : ℕ) (_hab : a < b) (_hb : b < Gs.length), Gs[a]'(by omega) = Gs[b]'(by omega) := by
            by_contra hno
            push Not at hno
            apply hnd
            rw [List.nodup_iff_injective_getElem]
            intro ⟨a, ha⟩ ⟨b, hb⟩ hab
            ext
            rcases lt_trichotomy a b with hlt | heq | hgt
            · exact absurd hab (hno a b hlt hb)
            · exact heq
            · exact absurd hab.symm (hno b a hgt ha)
          obtain ⟨a, b, hab, hb, heq⟩ := hex_dup
          let Gs1 := Gs.take (a + 1) ++ Gs.drop (b + 1)
          let Ws1 := Ws.take a ++ Ws.drop b
          have hWs1_len : Ws1.length = Ws.length - (b - a) := by
            dsimp [Ws1]; simp only [List.length_append, List.length_take, List.length_drop]
            omega
          have hGs1_len : Gs1.length = Ws1.length + 1 := by
            dsimp [Gs1]; simp only [List.length_append, List.length_take, List.length_drop, hWs1_len]
            omega
          have hGs1_head : Gs1.head? = some G0 := by
            cases Gs with
            | nil => simp at hlen
            | cons g gs => simp [Gs1, ← hhead]
          have hGs1_last : Gs1.getLast? = some Gx := by
            by_cases hb_last : b + 1 = Gs.length
            · have hdrop : Gs.drop (b + 1) = [] := List.drop_eq_nil_of_le (by omega)
              have hGs1_eq : Gs1 = Gs.take (a + 1) := by simp [Gs1, hdrop]
              rw [hGs1_eq]
              have hne1 : Gs.take (a + 1) ≠ [] := by
                intro h; have h0 := congrArg List.length h; simp only [List.length_take, List.length_nil] at h0; omega
              rw [List.getLast?_eq_some_getLast hne1, List.getLast_eq_getElem]
              have hne0 : Gs ≠ [] := by intro h; simp [h] at hlen
              have hl := List.getLast?_eq_some_getLast hne0
              rw [hlast] at hl
              have hl' := Option.some.inj hl
              rw [List.getLast_eq_getElem] at hl'
              congr 1
              have htake : (Gs.take (a + 1))[(Gs.take (a + 1)).length - 1]'(by simp; omega) = Gs[a]'(by omega) := by
                rw [List.getElem_take]; congr 1; simp; omega
              rw [htake, heq]
              have hb_idx : b = Gs.length - 1 := by omega
              simpa [hb_idx] using hl'.symm
            · have hne_drop : Gs.drop (b + 1) ≠ [] := by
                intro h; have h0 := congrArg List.length h; simp only [List.length_drop, List.length_nil] at h0; omega
              dsimp [Gs1]
              rw [List.getLast?_append_of_ne_nil _ hne_drop]
              rw [List.getLast?_eq_some_getLast hne_drop, List.getLast_eq_getElem]
              have hne0 : Gs ≠ [] := by intro h; simp [h] at hlen
              have hl := List.getLast?_eq_some_getLast hne0
              rw [hlast] at hl
              have hl' := Option.some.inj hl
              rw [List.getLast_eq_getElem] at hl'
              congr 1
              have hdrop_elem : (Gs.drop (b + 1))[(Gs.drop (b + 1)).length - 1]'(by simp; omega) = Gs[Gs.length - 1]'(by omega) := by
                rw [List.getElem_drop]; congr 1; simp; omega
              rw [hdrop_elem]; exact hl'.symm
          refine ih Ws1.length (by omega) Gs1 Ws1 rfl hGs1_len hGs1_head hGs1_last ?_ ?_ ?_
          · intro A hA
            rcases List.mem_append.1 hA with h1 | h2
            · exact hGs A (List.mem_of_mem_take h1)
            · exact hGs A (List.mem_of_mem_drop h2)
          · intro W hW
            rcases List.mem_append.1 hW with h1 | h2
            · exact hWs W (List.mem_of_mem_take h1)
            · exact hWs W (List.mem_of_mem_drop h2)
          · intro r hr
            by_cases hra : r < a
            · have h1 : Ws1[r] = Ws[r]'(by omega) := by
                dsimp [Ws1]; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
              have h2 : Gs1[r]'(by omega) = Gs[r]'(by omega) := by
                dsimp [Gs1]; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
              have h3 : Gs1[r + 1]'(by omega) = Gs[r + 1]'(by omega) := by
                dsimp [Gs1]; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
              rw [h1, h2, h3]; exact hstep r (by omega)
            · have h1 : Ws1[r] = Ws[b + (r - a)]'(by omega) := by
                dsimp [Ws1]
                rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
                congr 1; simp; omega
              have h3 : Gs1[r + 1]'(by omega) = Gs[b + (r - a) + 1]'(by omega) := by
                dsimp [Gs1]
                rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
                congr 1; simp; omega
              by_cases hreq : r = a
              · subst hreq
                have h2 : Gs1[r]'(by omega) = Gs[r]'(by omega) := by
                  dsimp [Gs1]; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
                rw [h1, h2, h3, heq]
                simpa using hstep b (by omega)
              · have h2 : Gs1[r]'(by omega) = Gs[b + (r - a)]'(by omega) := by
                  dsimp [Gs1]
                  rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
                  congr 1; simp; omega
                rw [h1, h2, h3]
                exact hstep (b + (r - a)) (by omega)
    obtain ⟨Gs', Ws', hlen', hnd, hhead', hlast', hGs', hWs', hstep'⟩ :=
      hshort Ws.length Gs Ws rfl hlen hhead hlast hGs hWs hstep
    -- Bound Ws'.length ≤ nMat because Gs' is nodup inside the box of matrices with entries in [-c2_nat, c2_nat]
    have hcard_le : Gs'.length ≤ nMat := by
      let toFn : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ → (Fin (m + 1) → Fin (m + 1) → ℤ) :=
        fun A i j => A i j
      let matBox : Finset (Fin (m + 1) → Fin (m + 1) → ℤ) :=
        Fintype.piFinset (fun _ : Fin (m + 1) => Fintype.piFinset (fun _ : Fin (m + 1) =>
          Finset.Icc (-(c2_nat : ℤ)) (c2_nat : ℤ)))
      have hsub : (Gs'.map toFn).toFinset ⊆ matBox := by
        intro A hA
        rw [List.mem_toFinset, List.mem_map] at hA
        obtain ⟨M_mat, hM_mem, rfl⟩ := hA
        simp only [matBox, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i j
        have := hGs' M_mat hM_mem i j; dsimp [toFn]; omega
      have hnd_map : (Gs'.map toFn).Nodup := hnd.map (fun _ _ h => Matrix.ext fun i j => congrFun (congrFun h i) j)
      have hcard1 : Gs'.length = (Gs'.map toFn).toFinset.card := by
        rw [List.toFinset_card_of_nodup hnd_map, List.length_map]
      have hcard2 : matBox.card = nMat := by
        dsimp [matBox, nMat]
        simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Int.card_Icc, ← pow_mul]
        have hIcc : ((c2_nat : ℤ) + 1 - -(c2_nat : ℤ)).toNat = 2 * c2_nat + 1 := by omega
        rw [hIcc, sq]
      rw [hcard1, ← hcard2]
      exact Finset.card_le_card hsub
    -- Multiply out Ws' into a single matrix W
    have hprod_W : ∀ (k : ℕ) (Gs_k : List (Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ))
        (Ws_k : List (Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ))
        (_hWk : Ws_k.length = k) (_hGk : Gs_k.length = k + 1),
        (∀ W ∈ Ws_k, ∀ i j, (W i j).natAbs ≤ bW) →
        (∀ (r : ℕ) (hr : r < k),
          (Ws_k[r]'(by omega)).transpose * (Gs_k[r]'(by omega)) * (Ws_k[r]'(by omega)) = Gs_k[r + 1]'(by omega)) →
        ∃ W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
          (∀ i j, (W i j).natAbs ≤ ((m + 1) * bW) ^ k) ∧
          W.transpose * (Gs_k[0]'(by omega)) * W = Gs_k[k]'(by omega) := by
      intro k
      induction k with
      | zero =>
        intro Gs_k Ws_k _ _ _ _
        refine ⟨1, fun i j => ?_, by simp⟩
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      | succ k' ihk =>
        intro Gs_k Ws_k hWk hGk hW_b hst
        obtain ⟨W1, hW1_b, hW1_eq⟩ := ihk (Gs_k.take (k' + 1)) (Ws_k.take k')
          (by simp [hWk]) (by simp [hGk])
          (fun W hW => hW_b W (List.mem_of_mem_take hW))
          (fun r hr => by simpa [List.getElem_take] using hst r (by omega))
        let Wlast := Ws_k[k']'(by omega)
        have hWlast_b : ∀ i j, (Wlast i j).natAbs ≤ bW :=
          hW_b Wlast (List.getElem_mem (by omega))
        refine ⟨W1 * Wlast, fun i j => ?_, ?_⟩
        · have h1 := matrix_mul_entry_bound W1 Wlast (((m + 1) * bW) ^ k') bW hW1_b hWlast_b i j
          calc ((W1 * Wlast) i j).natAbs ≤ (m + 1) * ((m + 1) * bW) ^ k' * bW := h1
            _ = ((m + 1) * bW) ^ (k' + 1) := by rw [pow_succ]; ring
        · have hstep_last := hst k' (Nat.lt_succ_self k')
          simp only [List.getElem_take] at hW1_eq
          calc (W1 * Wlast).transpose * Gs_k[0]'(by omega) * (W1 * Wlast)
              = Wlast.transpose * (W1.transpose * Gs_k[0]'(by omega) * W1) * Wlast := by
                rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
            _ = Wlast.transpose * Gs_k[k']'(by omega) * Wlast := by rw [hW1_eq]
            _ = Gs_k[k' + 1]'(by omega) := hstep_last
    obtain ⟨W, hW_b, hW_eq⟩ := hprod_W Ws'.length Gs' Ws' rfl hlen' hWs' (fun r hr => hstep' r hr)
    have hG0_eq : Gs'[0]'(by omega) = G0 := by
      cases Gs' with
      | nil => simp at hlen'
      | cons g gs => simp at hhead'; exact hhead'
    have hGx_eq : Gs'[Ws'.length]'(by omega) = Gx := by
      have hne : Gs' ≠ [] := by intro h; simp [h] at hlen'
      have hl := List.getLast?_eq_some_getLast hne
      rw [hlast'] at hl
      have hl' := Option.some.inj hl
      rw [List.getLast_eq_getElem] at hl'
      simpa [hlen'] using hl'.symm
    rw [hG0_eq, hGx_eq] at hW_eq
    exact ⟨Ws'.length, W, by omega, hW_b, hW_eq⟩
  obtain ⟨k, W, hk_le, hW_b, hW_eq⟩ := hchain
  -- Bound U0 entries by b0
  have hU0_b : ∀ i j, (U0 i j).natAbs ≤ b0 := by
    intro i j
    let ej : Fin (m + 1) → ℝ := fun r => if r = j then 1 else 0
    have hej_ne : ej ≠ 0 := by intro h0; have := congrFun h0 j; simp [ej] at this
    have hhi := (hU0_mem ej hej_ne).2
    have hsum_ej : ∑ r, (ej r) ^ 2 = 1 := by simp [ej]
    rw [hsum_ej, mul_one] at hhi
    let col := U0.map (Int.cast : ℤ → ℝ) *ᵥ ej
    have hlow := hw0_low col
    have hnm_eq : (((m + 1) * M : ℝ) ^ (m + 1)) = (nm : ℝ) := by dsimp [nm]; push_cast; rfl
    rw [hnm_eq] at hlow
    have hcol_S : dotProduct col (Smat Q w0 *ᵥ col) < c2 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hhi
      exact hhi
    have hcol_i : col i = (U0 i j : ℝ) := by simp [col, Matrix.mulVec, dotProduct, ej]
    have hsq : (U0 i j : ℝ) ^ 2 ≤ ∑ r, (col r) ^ 2 := by
      rw [← hcol_i]; exact Finset.single_le_sum (f := fun r : Fin (m + 1) => (col r) ^ 2) (fun r _ => sq_nonneg _) (Finset.mem_univ i)
    have hnm_posR : (0 : ℝ) < (nm : ℝ) := by exact_mod_cast hnm_pos
    have hlt : (U0 i j : ℝ) ^ 2 < (b0 : ℝ) := by
      have h1 : (1 / (nm : ℝ)) * (U0 i j : ℝ) ^ 2 < c2 :=
        lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_left hsq (by positivity)) hlow) hcol_S
      have h2 : (U0 i j : ℝ) ^ 2 < c2 * (nm : ℝ) := by
        have := mul_lt_mul_of_pos_right h1 hnm_posR
        have hc : 1 / (nm : ℝ) * (U0 i j : ℝ) ^ 2 * (nm : ℝ) = (U0 i j : ℝ) ^ 2 := by
          field_simp [ne_of_gt hnm_posR]
        linarith
      have hb0_eq : (b0 : ℝ) = c2 * (nm : ℝ) := by dsimp [b0, c2]; push_cast; rfl
      linarith
    have hnat : ((U0 i j).natAbs : ℝ) ^ 2 ≤ (b0 : ℝ) := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]; exact le_of_lt hlt
    have hnat' : (U0 i j).natAbs ^ 2 ≤ b0 := by exact_mod_cast hnat
    exact le_trans (Nat.le_self_pow (by norm_num) _) hnat'
  -- Bound x0 = Ux⁻¹ *ᵥ x by bX
  let x0 : Fin (m + 1) → ℤ := hUx_unit.unit⁻¹.1 *ᵥ x
  have hx0_mul : Ux *ᵥ x0 = x := by
    dsimp [x0]; rw [Matrix.mulVec_mulVec, hUx_unit.mul_val_inv, Matrix.one_mulVec]
  have hx0_b : ∀ i, (x0 i).natAbs ≤ bX := by
    intro i
    by_cases hx0_zero : x0 = 0
    · rw [hx0_zero]; simp
    · let x0R : Fin (m + 1) → ℝ := fun r => (x0 r : ℝ)
      have hx0R_ne : x0R ≠ 0 := by
        intro h0; apply hx0_zero; ext r; exact Int.cast_eq_zero.1 (congrFun h0 r)
      have hlo := (hUx_mem x0R hx0R_ne).1
      have hUx_x0 : Ux.map (Int.cast : ℤ → ℝ) *ᵥ x0R = fun r => (x r : ℝ) := by
        ext r
        have h := congrFun hx0_mul r
        have h' : ((Ux *ᵥ x0) r : ℝ) = (x r : ℝ) := by exact_mod_cast h
        simpa [x0R, Matrix.mulVec, dotProduct] using h'
      have hval : dotProduct x0R (((Ux.map Int.cast).transpose * Smat Q wx * Ux.map Int.cast) *ᵥ x0R) = (L : ℝ) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hUx_x0]
        exact hwx_val
      rw [hval] at hlo
      have hsq : (x0 i : ℝ) ^ 2 ≤ ∑ r, (x0R r) ^ 2 :=
        Finset.single_le_sum (f := fun r : Fin (m + 1) => (x0R r) ^ 2) (fun r _ => sq_nonneg _) (Finset.mem_univ i)
      have hlt : (x0 i : ℝ) ^ 2 < (bX : ℝ) := by
        have h1 : c1 * (x0 i : ℝ) ^ 2 < (L : ℝ) := by nlinarith
        have h2 : (x0 i : ℝ) ^ 2 < (L : ℝ) / c1 := (lt_div_iff₀ hc1_pos).2 (by linarith)
        have hbX_eq : (L : ℝ) / c1 = (bX : ℝ) := by
          dsimp [c1, bX]; push_cast; field_simp; try ring
        linarith
      have hnat : ((x0 i).natAbs : ℝ) ^ 2 ≤ (bX : ℝ) := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]; exact le_of_lt hlt
      have hnat' : (x0 i).natAbs ^ 2 ≤ bX := by exact_mod_cast hnat
      exact le_trans (Nat.le_self_pow (by norm_num) _) hnat'
  -- Final solution x' = (U0 * W) *ᵥ x0
  let Utilde : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := U0 * W
  let x' : Fin (m + 1) → ℤ := Utilde *ᵥ x0
  have hUtilde_G : Utilde.transpose * Matrix.of G * Utilde = Gx := by
    dsimp [Utilde]
    rw [Matrix.transpose_mul]
    calc W.transpose * U0.transpose * Matrix.of G * (U0 * W)
        = W.transpose * (U0.transpose * Matrix.of G * U0) * W := by simp only [Matrix.mul_assoc]
      _ = Gx := hW_eq
  have hx'_q : qform G x' = lam := by
    have hq_eq : ∀ y : Fin (m + 1) → ℤ, qform G y = dotProduct y (Matrix.of G *ᵥ y) := by
      intro y; simp only [qform, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hconj : ∀ A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
        dotProduct (A *ᵥ x0) (Matrix.of G *ᵥ (A *ᵥ x0)) = dotProduct x0 ((A.transpose * Matrix.of G * A) *ᵥ x0) := fun A => by
      symm; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hq_eq x', ← hx, hq_eq x, ← hx0_mul]
    dsimp [x']
    rw [hconj Utilde, hconj Ux, hUtilde_G]
  have hUtilde_b : ∀ i j, (Utilde i j).natAbs ≤ b0 * ((m + 1) * bW) ^ nMat := by
    intro i j
    have h1 := matrix_mul_entry_bound U0 W b0 (((m + 1) * bW) ^ k) hU0_b hW_b i j
    have hbW_pos : 1 ≤ bW := by
      have h1' : 1 ≤ c2_nat := by dsimp [c2_nat]; omega
      have h2' : 1 ≤ invC1_nat := Nat.succ_le_of_lt (by dsimp [invC1_nat]; positivity)
      exact Nat.mul_pos h1' h2'
    have hmbW_pos : 1 ≤ (m + 1) * bW := by nlinarith
    have hpow : ((m + 1) * bW) ^ (k + 1) ≤ ((m + 1) * bW) ^ nMat :=
      Nat.pow_le_pow_right hmbW_pos hk_le
    calc (Utilde i j).natAbs ≤ (m + 1) * b0 * ((m + 1) * bW) ^ k := h1
      _ ≤ (m + 1) * b0 * (((m + 1) * bW) ^ k * bW) := by
          have : ((m + 1) * bW) ^ k ≤ ((m + 1) * bW) ^ k * bW := Nat.le_mul_of_pos_right _ hbW_pos
          exact Nat.mul_le_mul_left _ this
      _ = b0 * ((m + 1) * bW) ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ b0 * ((m + 1) * bW) ^ nMat := Nat.mul_le_mul_left _ hpow
  refine ⟨x', fun i => ?_, hx'_q⟩
  have hx'_b : (x' i).natAbs ≤ (m + 1) * (b0 * ((m + 1) * bW) ^ nMat) * bX := by
    dsimp [x', Matrix.mulVec, dotProduct]
    have hsum : ∀ s : Finset (Fin (m + 1)),
        (∑ j ∈ s, Utilde i j * x0 j).natAbs ≤ s.card * (b0 * ((m + 1) * bW) ^ nMat * bX) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hjs ih =>
        rw [Finset.sum_insert hjs, Finset.card_insert_of_notMem hjs]
        have hterm : (Utilde i j * x0 j).natAbs ≤ b0 * ((m + 1) * bW) ^ nMat * bX := by
          rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hUtilde_b i j) (hx0_b j)
        have htri := Int.natAbs_add_le (Utilde i j * x0 j) (∑ r ∈ s, Utilde i r * x0 r)
        calc (Utilde i j * x0 j + ∑ r ∈ s, Utilde i r * x0 r).natAbs
            ≤ b0 * ((m + 1) * bW) ^ nMat * bX + s.card * (b0 * ((m + 1) * bW) ^ nMat * bX) := by omega
          _ = (s.card + 1) * (b0 * ((m + 1) * bW) ^ nMat * bX) := by ring
    simpa [mul_assoc] using hsum Finset.univ
  unfold solBound; dsimp only
  calc (x' i).natAbs ≤ (m + 1) * (b0 * ((m + 1) * bW) ^ nMat) * bX := hx'_b
    _ = (m + 1) * b0 * ((m + 1) * bW) ^ nMat * bX := by ring
    _ ≤ 4 * M ^ 2 * L + (m + 1) * b0 * ((m + 1) * bW) ^ nMat * bX := Nat.le_add_left _ _

end OMA.P_mo_403657

theorem OMA.solution : type_of% @OMA.S_mo_403657.main := by
  refine ⟨OMA.P_mo_403657.searchSol, OMA.P_mo_403657.computable_searchSol, ?_⟩
  intro n l lam hlen hG
  rw [OMA.P_mo_403657.searchSol_eq_true_iff]
  constructor
  · rintro ⟨x, _, hq⟩; exact ⟨x, hq⟩
  · rintro ⟨x, hq⟩
    have hM : ∀ i j : Fin n, (gram n l i j).natAbs ≤ 1 + OMA.P_mo_403657.maxAbsList l := fun i j =>
      le_trans (OMA.P_mo_403657.maxAbsList_ge l _) (Nat.le_add_left _ _)
    exact OMA.P_mo_403657.exists_bounded_solution n (gram n l) hG
      (1 + OMA.P_mo_403657.maxAbsList l) (Nat.le_add_right 1 _) hM lam x hq


