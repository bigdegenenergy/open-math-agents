import OMAStatements.S_mo_302628
import Mathlib.Tactic

open OMA.S_mo_302628

namespace OMA.P_mo_302628

section
variable {G : Type} (cg : ConjAbGrp G)

theorem mul_one' (a : G) : cg.mul a cg.one = a := by
  rw [cg.mul_comm]; exact cg.one_mul a

theorem mul_inv' (a : G) : cg.mul a (cg.inv a) = cg.one := by
  rw [cg.mul_comm]; exact cg.inv_mul a

theorem cancel_left' {a b c : G} (h : cg.mul a b = cg.mul a c) : b = c := by
  have h2 : cg.mul (cg.inv a) (cg.mul a b) = cg.mul (cg.inv a) (cg.mul a c) := by rw [h]
  rw [← cg.mul_assoc, ← cg.mul_assoc, cg.inv_mul, cg.one_mul, cg.one_mul] at h2
  exact h2

theorem conj_one' : cg.conj cg.one = cg.one := by
  have h := cg.conj_mul cg.one cg.one
  rw [cg.one_mul] at h
  have h2 : cg.mul (cg.conj cg.one) cg.one = cg.mul (cg.conj cg.one) (cg.conj cg.one) := by
    rw [mul_one']; exact h
  exact (cancel_left' cg h2).symm

theorem inv_one' : cg.inv cg.one = cg.one := by
  have h := cg.inv_mul cg.one
  rw [mul_one'] at h
  exact h

theorem conj_inv' (a : G) : cg.conj (cg.inv a) = cg.inv (cg.conj a) := by
  have h1 : cg.mul (cg.conj a) (cg.conj (cg.inv a)) = cg.one := by
    rw [← cg.conj_mul, mul_inv', conj_one']
  have h2 : cg.mul (cg.conj a) (cg.inv (cg.conj a)) = cg.one := mul_inv' cg _
  exact cancel_left' cg (h1.trans h2.symm)

theorem mul_left_comm' (a b c : G) : cg.mul a (cg.mul b c) = cg.mul b (cg.mul a c) := by
  rw [← cg.mul_assoc, cg.mul_comm a b, cg.mul_assoc]

end

theorem gMul_zero (a : GaussInt) : gMul a gZero = gZero := by
  simp [gMul, gZero]

theorem zero_gMul (a : GaussInt) : gMul gZero a = gZero := by
  simp [gMul, gZero]

theorem gMul_one (a : GaussInt) : gMul a gOne = a := by
  simp [gMul, gOne]

theorem one_gMul (a : GaussInt) : gMul gOne a = a := by
  simp [gMul, gOne]

theorem gAdd_zero (a : GaussInt) : gAdd a gZero = a := by
  simp [gAdd, gZero]

theorem zero_gAdd (a : GaussInt) : gAdd gZero a = a := by
  simp [gAdd, gZero]

theorem gMul_assoc (a b c : GaussInt) : gMul (gMul a b) c = gMul a (gMul b c) := by
  simp only [gMul, Prod.mk.injEq]; constructor <;> ring

theorem gMul_comm (a b : GaussInt) : gMul a b = gMul b a := by
  simp only [gMul, Prod.mk.injEq]; constructor <;> ring

theorem gcancel {a b x : GaussInt} (h : gMul a x = gMul b x) (hx : x ≠ gZero) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨x1, x2⟩ := x
  simp only [gMul, Prod.mk.injEq] at h
  have hpos : x1 * x1 + x2 * x2 ≠ 0 := by
    intro h0
    apply hx
    have e1 : x1 = 0 := by nlinarith
    have e2 : x2 = 0 := by nlinarith
    simp [gZero, e1, e2]
  have e1 : (a1 - b1) * (x1 * x1 + x2 * x2) = 0 := by linear_combination x1 * h.1 + x2 * h.2
  have e2 : (a2 - b2) * (x1 * x1 + x2 * x2) = 0 := by linear_combination (-x2) * h.1 + x1 * h.2
  rcases mul_eq_zero.mp e1 with h1 | h1
  · rcases mul_eq_zero.mp e2 with h2 | h2
    · simp only [Prod.mk.injEq]; constructor <;> linarith
    · exact absurd h2 hpos
  · exact absurd h1 hpos

theorem part1 {G : Type} (cg : ConjAbGrp G) (u v w : WeilElem G) (z : G) :
      weilMul cg (weilMul cg u v) w = weilMul cg u (weilMul cg v w) ∧
      weilMul cg (weilOne cg) u = u ∧
      weilMul cg (weilInv cg u) u = weilOne cg ∧
      weilMul cg (weilJ cg) (weilJ cg) = weilIncl cg.negOne ∧
      weilMul cg (weilMul cg (weilJ cg) (weilIncl z)) (weilInv cg (weilJ cg)) =
        weilIncl (cg.conj z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases u with ⟨_ | _, a⟩ <;> rcases v with ⟨_ | _, b⟩ <;> rcases w with ⟨_ | _, c⟩ <;>
      simp only [weilMul, Prod.mk.injEq, true_and, cg.conj_mul, cg.conj_invol, cg.conj_negOne,
        cg.mul_assoc, cg.mul_comm, mul_left_comm' cg]
  · rcases u with ⟨_ | _, a⟩ <;>
      simp only [weilMul, weilOne, cg.one_mul, conj_one' cg]
  · rcases u with ⟨_ | _, a⟩
    · simp only [weilMul, weilInv, weilOne, cg.inv_mul]
    · simp only [weilMul, weilInv, weilOne, cg.conj_mul, cg.conj_invol, cg.conj_negOne]
      rw [cg.mul_assoc cg.negOne (cg.inv a) a, cg.inv_mul, mul_one', cg.negOne_sq]
  · simp only [weilMul, weilJ, weilIncl, conj_one' cg, cg.one_mul, mul_one']
  · simp only [weilMul, weilJ, weilIncl, weilInv, inv_one' cg, conj_one' cg, cg.one_mul,
      mul_one']
    rw [cg.mul_comm (cg.conj z) cg.negOne, ← cg.mul_assoc, cg.negOne_sq, cg.one_mul]

theorem part2 {G : Type} (cg : ConjAbGrp G) (ψ : WeilElem G → GaussInt) (hψ : IsWRChar cg ψ) :
      (∀ z : G, ψ (weilIncl (cg.conj z)) = ψ (weilIncl z)) ∧
      IsWRChar cg (fun w => gMul (ψ w) (weilSgn w)) ∧
      (∀ z : G, gMul (ψ (weilIncl z)) (weilSgn (weilIncl z)) = ψ (weilIncl z)) := by
  obtain ⟨h1, h2⟩ := hψ
  refine ⟨?_, ?_, ?_⟩
  · intro z
    have e := (part1 cg (weilOne cg) (weilOne cg) (weilJ cg) z)
    rw [← e.2.2.2.2, h2, h2]
    have hk : gMul (ψ (weilInv cg (weilJ cg))) (ψ (weilJ cg)) = gOne := by
      rw [← h2, (part1 cg (weilJ cg) (weilJ cg) (weilJ cg) z).2.2.1, h1]
    rw [gMul_comm (ψ (weilJ cg)), gMul_assoc, gMul_comm (ψ (weilJ cg)) _, hk, gMul_one]
  · refine ⟨?_, ?_⟩
    · show gMul (ψ (weilOne cg)) gOne = gOne
      rw [h1, gMul_one]
    · intro u v
      show gMul (ψ (weilMul cg u v)) (weilSgn (weilMul cg u v)) =
        gMul (gMul (ψ u) (weilSgn u)) (gMul (ψ v) (weilSgn v))
      rw [h2]
      rcases u with ⟨_ | _, a⟩ <;> rcases v with ⟨_ | _, b⟩ <;>
        simp only [weilMul, weilSgn, gMul, gNeg, gOne, Prod.mk.injEq] <;> constructor <;> ring
  · intro z
    exact gMul_one _

theorem part3 {G : Type} (cg : ConjAbGrp G) (χ : G → GaussInt) (hχ : IsWCChar cg χ) :
      (indRep cg χ (weilOne cg) = matId ∧
        ∀ u v, indRep cg χ (weilMul cg u v) = matMul (indRep cg χ u) (indRep cg χ v)) ∧
      (∀ z : G, indRep cg χ (weilIncl z) = ⟨χ z, gZero, gZero, conjChar cg χ z⟩) ∧
      (let D : Mat2G := ⟨gOne, gZero, gZero, gNeg gOne⟩
       ∀ w, matMul (matMul D (indRep cg χ w)) D = matScale (weilSgn w) (indRep cg χ w)) ∧
      (let P : Mat2G := ⟨gZero, χ cg.negOne, gOne, gZero⟩
       let Pinv : Mat2G := ⟨gZero, gOne, χ cg.negOne, gZero⟩
       matMul P Pinv = matId ∧
       ∀ w, matMul (matMul P (indRep cg χ w)) Pinv = indRep cg (conjChar cg χ) w) ∧
      ((∃ z : G, χ z ≠ conjChar cg χ z) →
        ∀ v : GaussInt × GaussInt, v ≠ (gZero, gZero) →
          ¬ ∀ w : WeilElem G, ∃ lam : GaussInt,
            matApply (indRep cg χ w) v = (gMul lam v.1, gMul lam v.2)) := by
  obtain ⟨h1, h2⟩ := hχ
  have hm : gMul (χ cg.negOne) (χ cg.negOne) = gOne := by
    rw [← h2, cg.negOne_sq, h1]
  have hmym : ∀ y, gMul (gMul (χ cg.negOne) y) (χ cg.negOne) = y := by
    intro y
    rw [gMul_comm, ← gMul_assoc, hm, one_gMul]
  have hc1 : χ (cg.conj cg.one) = gOne := by rw [conj_one', h1]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [indRep, weilOne, matId, hc1, h1]
  · intro u v
    rcases u with ⟨_ | _, a⟩ <;> rcases v with ⟨_ | _, b⟩ <;>
      simp only [weilMul, indRep, matMul, cg.conj_mul, cg.conj_invol, cg.conj_negOne, h2,
        Mat2G.mk.injEq] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [gAdd, gMul, gZero, Prod.mk.injEq] <;> constructor <;> ring
  · intro z
    rfl
  · intro D w
    rcases w with ⟨_ | _, a⟩ <;>
      simp only [D, indRep, matMul, matScale, weilSgn, Mat2G.mk.injEq] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [gAdd, gMul, gZero, gOne, gNeg, Prod.mk.injEq] <;> constructor <;> ring
  · simp only [matMul, matId, zero_gMul, gMul_zero, gAdd_zero, zero_gAdd, hm, gMul_one,
      one_gMul]
  · intro w
    rcases w with ⟨_ | _, a⟩ <;>
      simp only [indRep, conjChar, matMul, cg.conj_invol, cg.conj_negOne, zero_gMul, gMul_zero,
        gAdd_zero, zero_gAdd, gMul_one, one_gMul, hmym, Mat2G.mk.injEq] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first
        | rfl
        | (simp only [gAdd, gMul, gZero, Prod.mk.injEq]; constructor <;> ring)
  · rintro ⟨z, hz⟩ ⟨v1, v2⟩ hv hall
    obtain ⟨l, hl⟩ := hall (false, z)
    obtain ⟨μ, hμ⟩ := hall (true, cg.one)
    simp only [indRep, matApply, hc1, h1, zero_gMul, gMul_zero, gAdd_zero, zero_gAdd, gMul_one,
      one_gMul, Prod.mk.injEq] at hl hμ
    obtain ⟨hl1, hl2⟩ := hl
    obtain ⟨hμ1, hμ2⟩ := hμ
    by_cases e2 : v2 = gZero
    · apply hv
      rw [e2, gMul_zero] at hμ2
      rw [hμ2, e2]
    · by_cases e1 : v1 = gZero
      · apply e2
        rw [e1, gMul_zero] at hμ1
        have : gMul (χ cg.negOne) (gMul (χ cg.negOne) v2) = v2 := by
          rw [← gMul_assoc, hm, one_gMul]
        rw [← this, hμ1, gMul_zero]
      · apply hz
        have a1 := gcancel hl1 e1
        have a2 := gcancel hl2 e2
        simp only [conjChar]
        rw [a1, a2]

end OMA.P_mo_302628

theorem OMA.solution : type_of% @OMA.S_mo_302628.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G cg u v w z
    exact OMA.P_mo_302628.part1 cg u v w z
  · intro G cg ψ hψ
    exact OMA.P_mo_302628.part2 cg ψ hψ
  · intro G cg χ hχ
    exact OMA.P_mo_302628.part3 cg χ hχ
  · refine ⟨⟨?_, ?_⟩, ⟨⟨1, by decide⟩, by decide⟩⟩
    · rfl
    · decide
