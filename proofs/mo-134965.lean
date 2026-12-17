import OMAStatements.S_mo_134965
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Semiconj.Basic

open OMA.S_mo_134965

namespace OMA.P_mo_134965

def toGroup (H : SimpleGroup) : Group H.Carrier where
  mul := H.mul
  one := H.one
  inv := H.inv
  mul_assoc := H.mul_assoc
  one_mul := H.one_mul
  mul_one := H.mul_one
  inv_mul_cancel := H.inv_mul

section
variable {G : Type} [Group G]

def F (x t : G) (g : GRedElem) : G :=
  if g.parity then x ^ g.a * (t * x * t) ^ g.b * t else x ^ g.a * (t * x * t) ^ g.b

lemma key (x y : G) (hc : Commute x y) (a b c d : Int) :
    x ^ a * y ^ b * (x ^ c * y ^ d) = x ^ (a + c) * y ^ (b + d) := by
  rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (y ^ b), ((hc.zpow_zpow c b).eq).symm]
  simp only [mul_assoc]

lemma tswap (x y t : G) (h1 : t * x = y * t) (h2 : t * y = x * t) (hc : Commute x y)
    (c d : Int) : t * (x ^ c * y ^ d) = x ^ d * y ^ c * t := by
  have e1 := ((SemiconjBy.zpow_right (show SemiconjBy t x y from h1) c)).eq
  have e2 := ((SemiconjBy.zpow_right (show SemiconjBy t y x from h2) d)).eq
  rw [← mul_assoc t (x ^ c) (y ^ d), e1, mul_assoc (y ^ c) t (y ^ d), e2,
    ← mul_assoc (y ^ c) (x ^ d) t, ((hc.zpow_zpow d c).eq).symm]

def F' (x y t : G) (g : GRedElem) : G :=
  if g.parity then x ^ g.a * y ^ g.b * t else x ^ g.a * y ^ g.b

lemma F'_mul (x y t : G) (htt : t * t = 1) (h1 : t * x = y * t) (h2 : t * y = x * t)
    (hc : Commute x y) (g₁ g₂ : GRedElem) :
    F' x y t (gredMul g₁ g₂) = F' x y t g₁ * F' x y t g₂ := by
  obtain ⟨a₁, b₁, p₁⟩ := g₁
  obtain ⟨a₂, b₂, p₂⟩ := g₂
  cases p₁ <;> cases p₂ <;> simp only [F', gredMul, Bool.false_eq_true, if_false, if_true,
    Bool.not_false, Bool.not_true] <;> symm
  · rw [key _ _ hc]
  · rw [← mul_assoc (x ^ a₁ * y ^ b₁) (x ^ a₂ * y ^ b₂) t, key _ _ hc]
  · rw [mul_assoc (x ^ a₁ * y ^ b₁) t (x ^ a₂ * y ^ b₂), tswap x y t h1 h2 hc,
      ← mul_assoc (x ^ a₁ * y ^ b₁) (x ^ b₂ * y ^ a₂) t, key _ _ hc]
  · rw [← mul_assoc (x ^ a₁ * y ^ b₁ * t) (x ^ a₂ * y ^ b₂) t,
      mul_assoc (x ^ a₁ * y ^ b₁) t (x ^ a₂ * y ^ b₂), tswap x y t h1 h2 hc,
      ← mul_assoc (x ^ a₁ * y ^ b₁) (x ^ b₂ * y ^ a₂) t,
      mul_assoc (x ^ a₁ * y ^ b₁ * (x ^ b₂ * y ^ a₂)) t t, htt, mul_one, key _ _ hc]

lemma F_mul (x t : G) (htt : t * t = 1) (hc : Commute x (t * x * t)) (g₁ g₂ : GRedElem) :
    F x t (gredMul g₁ g₂) = F x t g₁ * F x t g₂ := by
  have h1 : t * x = t * x * t * t := by rw [mul_assoc (t * x), htt, mul_one]
  have h2 : t * (t * x * t) = x * t := by rw [← mul_assoc, ← mul_assoc, htt, one_mul]
  exact F'_mul x (t * x * t) t htt h1 h2 hc g₁ g₂

lemma pow_of_succ (f : Int → G) (u : G) (h0 : f 0 = 1) (hs : ∀ n, f (n + 1) = f n * u) :
    ∀ n, f n = u ^ n := by
  intro n
  refine Int.induction_on n ?_ ?_ ?_
  · simpa using h0
  · intro i ih
    rw [hs, ih, zpow_add_one]
  · intro i ih
    have h := hs (-(i : Int) - 1)
    rw [Int.sub_add_cancel, ih] at h
    rw [zpow_sub_one, h, mul_inv_cancel_right]

lemma uniq (x t : G) (ψ : GRedElem → G) (h1 : ψ gredOne = 1)
    (hm : ∀ g₁ g₂, ψ (gredMul g₁ g₂) = ψ g₁ * ψ g₂)
    (hx : ψ gredMeridian = x) (ht : ψ gredRP1 = t) : ∀ g, ψ g = F x t g := by
  have hA : ∀ n : Int, ψ ⟨n, 0, false⟩ = x ^ n := by
    refine pow_of_succ (fun n => ψ ⟨n, 0, false⟩) x h1 ?_
    intro n
    show ψ ⟨n + 1, 0, false⟩ = ψ ⟨n, 0, false⟩ * x
    rw [← hx, ← hm]
    congr 1
    try simp [gredMul, gredMeridian]
  have hy : ψ ⟨0, 1, false⟩ = t * x * t := by
    rw [← hx, ← ht, ← hm, ← hm]
    congr 1
  have hB : ∀ n : Int, ψ ⟨0, n, false⟩ = (t * x * t) ^ n := by
    refine pow_of_succ (fun n => ψ ⟨0, n, false⟩) _ h1 ?_
    intro n
    show ψ ⟨0, n + 1, false⟩ = ψ ⟨0, n, false⟩ * (t * x * t)
    rw [← hy, ← hm]
    congr 1
    try simp [gredMul]
  intro g
  obtain ⟨a, b, p⟩ := g
  have hE : ψ ⟨a, b, false⟩ = x ^ a * (t * x * t) ^ b := by
    rw [← hA, ← hB, ← hm]
    congr 1
    try simp [gredMul]
  cases p
  · simpa [F] using hE
  · have : ψ ⟨a, b, true⟩ = ψ ⟨a, b, false⟩ * t := by
      rw [← ht, ← hm]
      congr 1
      try simp [gredMul, gredRP1]
    rw [this, hE]
    simp [F]

end

lemma conj_even (a b c d : Int) :
    gredConj ⟨a, b, false⟩ ⟨c, d, false⟩ ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · rintro ⟨⟨e, f, p⟩, h⟩
    cases p <;> simp [gredMul, gredInv] at h <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨gredOne, by simp [gredMul, gredInv, gredOne]⟩
    · exact ⟨gredRP1, by simp [gredMul, gredInv, gredRP1]⟩

lemma conj_odd (a b c d : Int) :
    gredConj ⟨a, b, true⟩ ⟨c, d, true⟩ ↔ a + b = c + d := by
  constructor
  · rintro ⟨⟨e, f, p⟩, h⟩
    cases p <;> simp [gredMul, gredInv] at h <;> omega
  · intro h
    exact ⟨⟨c - a, 0, false⟩, by simp [gredMul, gredInv]; omega⟩

lemma sym2_eq (a b c d : Int) :
    mkSym2 a b = mkSym2 c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold mkSym2
  split_ifs with h₁ h₂ h₂ <;> simp only [Sym2Int.mk.injEq] <;> constructor <;> intro h <;> omega

lemma even_iff (x y : EvenGRed) : gredConj x.1 y.1 ↔ evenPairInv x = evenPairInv y := by
  obtain ⟨⟨a, b, p⟩, hp⟩ := x
  obtain ⟨⟨c, d, q⟩, hq⟩ := y
  cases p
  · cases q
    · show gredConj ⟨a, b, false⟩ ⟨c, d, false⟩ ↔ mkSym2 a b = mkSym2 c d
      rw [conj_even, sym2_eq]
    · exact absurd hq (by simp)
  · exact absurd hp (by simp)

lemma odd_iff (x y : OddGRed) : gredConj x.1 y.1 ↔ oddSumInv x = oddSumInv y := by
  obtain ⟨⟨a, b, p⟩, hp⟩ := x
  obtain ⟨⟨c, d, q⟩, hq⟩ := y
  cases p
  · exact absurd hp (by simp)
  · cases q
    · exact absurd hq (by simp)
    · show gredConj ⟨a, b, true⟩ ⟨c, d, true⟩ ↔ a + b = c + d
      rw [conj_odd]

end OMA.P_mo_134965

open OMA.P_mo_134965 in
theorem OMA.solution : type_of% @OMA.S_mo_134965.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro g₁ g₂ g₃
    obtain ⟨a₁, b₁, p₁⟩ := g₁
    obtain ⟨a₂, b₂, p₂⟩ := g₂
    obtain ⟨a₃, b₃, p₃⟩ := g₃
    cases p₁ <;> cases p₂ <;> cases p₃ <;> simp [gredMul] <;> omega
  · intro g
    obtain ⟨a, b, p⟩ := g
    cases p <;> simp [gredMul, gredOne]
  · intro g
    obtain ⟨a, b, p⟩ := g
    cases p <;> simp [gredMul, gredInv, gredOne] <;> omega
  · simp [gredMul, gredRP1, gredOne]
  · intro g
    obtain ⟨a, b, p⟩ := g
    cases p <;> simp [gredMul, gredInv, gredMeridian] <;> omega
  · intro H xH tH htt hc
    letI := toGroup H
    have htt' : tH * tH = 1 := htt
    have hc' : Commute xH (tH * xH * tH) := hc
    refine ⟨⟨F xH tH, ?_, F_mul xH tH htt' hc'⟩, ?_, ?_, ?_⟩
    · show xH ^ (0 : Int) * (tH * xH * tH) ^ (0 : Int) = 1
      simp
    · show xH ^ (1 : Int) * (tH * xH * tH) ^ (0 : Int) = xH
      simp
    · show xH ^ (0 : Int) * (tH * xH * tH) ^ (0 : Int) * tH = tH
      simp
    · intro ψ hx ht g
      exact uniq xH tH ψ.toFun ψ.map_one ψ.map_mul hx ht g
  · exact even_iff
  · refine ⟨Quot.lift evenPairInv (fun x y h => (even_iff x y).1 h), ⟨?_, ?_⟩, fun x => rfl⟩
    · intro q₁ q₂
      obtain ⟨x⟩ := q₁
      obtain ⟨y⟩ := q₂
      intro h
      exact Quot.sound ((even_iff x y).2 h)
    · intro p
      refine ⟨Quot.mk _ ⟨⟨p.lo, p.hi, false⟩, rfl⟩, ?_⟩
      show mkSym2 p.lo p.hi = p
      unfold mkSym2
      rw [dif_pos p.le]
  · exact odd_iff
  · refine ⟨Quot.lift oddSumInv (fun x y h => (odd_iff x y).1 h), ⟨?_, ?_⟩, fun x => rfl⟩
    · intro q₁ q₂
      obtain ⟨x⟩ := q₁
      obtain ⟨y⟩ := q₂
      intro h
      exact Quot.sound ((odd_iff x y).2 h)
    · intro n
      exact ⟨Quot.mk _ ⟨⟨n, 0, true⟩, rfl⟩, by show n + 0 = n; omega⟩
  · intro k
    simp only [totalLinking]
    omega
  · intro m hm
    exact ⟨m / 2, by simp only [totalLinking]; omega⟩
  · intro c
    cases c with
    | type00 p =>
      obtain ⟨lo, hi, le⟩ := p
      simp [reverseOrientation, totalLinking]
      omega
    | type10 n => simp [reverseOrientation, totalLinking]
    | type01 n => simp [reverseOrientation, totalLinking]
    | type11 k =>
      simp [reverseOrientation, totalLinking]
      omega
  · refine ⟨⟨⟨0, 0, false⟩, rfl⟩, ⟨⟨1, -1, false⟩, rfl⟩, by decide, ?_⟩
    show ¬ gredConj ⟨0, 0, false⟩ ⟨1, -1, false⟩
    rw [conj_even]
    omega
  · intro a _
    simp [reverseOrientation]
  · intro k h
    simp [reverseOrientation] at h
    omega
