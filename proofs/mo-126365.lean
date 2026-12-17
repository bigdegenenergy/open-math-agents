import OMAStatements.S_mo_126365
import Mathlib

open OMA.S_mo_126365

namespace OMA.P_mo_126365

lemma divL1 (m : Int) (hm : m ≠ 0) (a b d : Int) :
    (a % m + b + d) / m = (a + b + d) / m - a / m := by
  have h : a + b + d = (a % m + b + d) + (a / m) * m := by
    have := Int.emod_add_mul_ediv a m
    linarith
  rw [h, Int.add_mul_ediv_right _ _ hm]
  ring

lemma divL2 (m : Int) (hm : m ≠ 0) (a b d : Int) :
    (a + b % m + d) / m = (a + b + d) / m - b / m := by
  have h : a + b + d = (a + b % m + d) + (b / m) * m := by
    have := Int.emod_add_mul_ediv b m
    linarith
  rw [h, Int.add_mul_ediv_right _ _ hm]
  ring

lemma trL (m : Int) (hm : m ≠ 0) (s : Int) : (s - s % m) / m = s / m := by
  have h : s - s % m = m * (s / m) := by
    have := Int.emod_add_mul_ediv s m
    linarith
  rw [h, Int.mul_ediv_cancel_left _ hm]

end OMA.P_mo_126365

open OMA.P_mo_126365

theorem OMA.solution : type_of% @OMA.S_mo_126365.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G mul m hassoc hm
    have hm0 : m ≠ 0 := by omega
    refine ⟨?_, ?_⟩
    · intro c hc g1 g2 g3 g4
      have key : ∀ x y z, cobound2 mul c x y z = m * bockstein mul m c x y z :=
        fun x y z => (Int.mul_ediv_cancel' (hc x y z)).symm
      have e1 := key g2 g3 g4
      have e2 := key (mul g1 g2) g3 g4
      have e3 := key g1 (mul g2 g3) g4
      have e4 := key g1 g2 (mul g3 g4)
      have e5 := key g1 g2 g3
      unfold cobound2 at e1 e2 e3 e4 e5
      simp only [hassoc] at e1 e2 e3 e4 e5
      have hz : m * cobound3 mul (bockstein mul m c) g1 g2 g3 g4 = 0 := by
        unfold cobound3
        linear_combination -(e1 - e2 + e3 - e4 + e5)
      exact (mul_eq_zero.mp hz).resolve_left hm0
    · intro c c' η hc hc'
      have hex : ∀ x y, ∃ k, c' x y - c x y - cobound1 mul η x y = m * k :=
        fun x y => hc' x y
      choose k hk using hex
      refine ⟨k, ?_⟩
      intro g1 g2 g3
      have E : cobound2 mul c' g1 g2 g3 =
          cobound2 mul c g1 g2 g3 + cobound2 mul k g1 g2 g3 * m := by
        have h1 := hk g2 g3
        have h2 := hk (mul g1 g2) g3
        have h3 := hk g1 (mul g2 g3)
        have h4 := hk g1 g2
        unfold cobound1 at h1 h2 h3 h4
        simp only [hassoc] at h1 h2 h3 h4
        unfold cobound2
        linear_combination h1 - h2 + h3 - h4
      obtain ⟨j, hj⟩ := hc g1 g2 g3
      unfold bockstein
      rw [E, hj, Int.add_mul_ediv_right _ _ hm0, Int.mul_ediv_cancel_left _ hm0]
      ring
  · intro G mul one m c hassoc hone hm hcn hc
    have hm0 : m ≠ 0 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g1 g2 g3 z1 z2 z3
      simp only [extMul, hassoc, Prod.mk.injEq, true_and]
      have h1 := Int.mod_modEq (z1 + z2 + c g1 g2) m
      have h2 := Int.mod_modEq (z2 + z3 + c g2 g3) m
      have hmid : (z1 + z2 + c g1 g2) + z3 + c (mul g1 g2) g3 ≡
          z1 + (z2 + z3 + c g2 g3) + c g1 (mul g2 g3) [ZMOD m] := by
        apply Int.modEq_iff_dvd.mpr
        have := hc g1 g2 g3
        unfold cobound2 at this
        convert this using 1
        ring
      have : (z1 + z2 + c g1 g2) % m + z3 + c (mul g1 g2) g3 ≡
          z1 + (z2 + z3 + c g2 g3) % m + c g1 (mul g2 g3) [ZMOD m] :=
        ((h1.add_right z3).add_right _).trans (hmid.trans ((h2.symm.add_left z1).add_right _))
      exact this
    · intro g z hz0 hzm
      simp [extMul, (hone g).1, (hone g).2, (hcn g).1, (hcn g).2, Int.emod_eq_of_lt hz0 hzm]
    · intro z1 z2
      simp [transgrCochain, fiberFundCocycle, (hcn one).1]
    · intro g1 g2 g3 z1 z2 z3 _ _ _ _ _ _
      obtain ⟨j, hj⟩ := hc g1 g2 g3
      have hb : bockstein mul m c g1 g2 g3 = j := by
        unfold bockstein
        rw [hj, Int.mul_ediv_cancel_left _ hm0]
      rw [hb]
      unfold cobound2 at hj ⊢
      simp only [transgrCochain, extMul, trL m hm0, divL1 m hm0, divL2 m hm0]
      have key : z1 + (z2 + z3 + c g2 g3) + c g1 (mul g2 g3) =
          (z1 + z2 + c g1 g2 + z3 + c (mul g1 g2) g3) + j * m := by
        linarith
      rw [key, Int.add_mul_ediv_right _ _ hm0]
      ring
  · refine ⟨by decide, by decide, ?_⟩
    intro η h
    have h1 := h (false, false) (false, false) (false, false)
    have h2 := h (false, false) (false, false) (false, true)
    have h3 := h (false, false) (false, false) (true, false)
    have h4 := h (false, false) (false, false) (true, true)
    have h5 := h (false, false) (false, true) (false, false)
    have h6 := h (false, false) (false, true) (false, true)
    have h7 := h (false, false) (false, true) (true, false)
    have h8 := h (false, false) (false, true) (true, true)
    have h9 := h (false, false) (true, false) (false, false)
    have h10 := h (false, false) (true, false) (false, true)
    have h11 := h (false, false) (true, false) (true, false)
    have h12 := h (false, false) (true, false) (true, true)
    have h13 := h (false, false) (true, true) (false, false)
    have h14 := h (false, false) (true, true) (false, true)
    have h15 := h (false, false) (true, true) (true, false)
    have h16 := h (false, false) (true, true) (true, true)
    have h17 := h (false, true) (false, false) (false, false)
    have h18 := h (false, true) (false, false) (false, true)
    have h19 := h (false, true) (false, false) (true, false)
    have h20 := h (false, true) (false, false) (true, true)
    have h21 := h (false, true) (false, true) (false, false)
    have h22 := h (false, true) (false, true) (false, true)
    have h23 := h (false, true) (false, true) (true, false)
    have h24 := h (false, true) (false, true) (true, true)
    have h25 := h (false, true) (true, false) (false, false)
    have h26 := h (false, true) (true, false) (false, true)
    have h27 := h (false, true) (true, false) (true, false)
    have h28 := h (false, true) (true, false) (true, true)
    have h29 := h (false, true) (true, true) (false, false)
    have h30 := h (false, true) (true, true) (false, true)
    have h31 := h (false, true) (true, true) (true, false)
    have h32 := h (false, true) (true, true) (true, true)
    have h33 := h (true, false) (false, false) (false, false)
    have h34 := h (true, false) (false, false) (false, true)
    have h35 := h (true, false) (false, false) (true, false)
    have h36 := h (true, false) (false, false) (true, true)
    have h37 := h (true, false) (false, true) (false, false)
    have h38 := h (true, false) (false, true) (false, true)
    have h39 := h (true, false) (false, true) (true, false)
    have h40 := h (true, false) (false, true) (true, true)
    have h41 := h (true, false) (true, false) (false, false)
    have h42 := h (true, false) (true, false) (false, true)
    have h43 := h (true, false) (true, false) (true, false)
    have h44 := h (true, false) (true, false) (true, true)
    have h45 := h (true, false) (true, true) (false, false)
    have h46 := h (true, false) (true, true) (false, true)
    have h47 := h (true, false) (true, true) (true, false)
    have h48 := h (true, false) (true, true) (true, true)
    have h49 := h (true, true) (false, false) (false, false)
    have h50 := h (true, true) (false, false) (false, true)
    have h51 := h (true, true) (false, false) (true, false)
    have h52 := h (true, true) (false, false) (true, true)
    have h53 := h (true, true) (false, true) (false, false)
    have h54 := h (true, true) (false, true) (false, true)
    have h55 := h (true, true) (false, true) (true, false)
    have h56 := h (true, true) (false, true) (true, true)
    have h57 := h (true, true) (true, false) (false, false)
    have h58 := h (true, true) (true, false) (false, true)
    have h59 := h (true, true) (true, false) (true, false)
    have h60 := h (true, true) (true, false) (true, true)
    have h61 := h (true, true) (true, true) (false, false)
    have h62 := h (true, true) (true, true) (false, true)
    have h63 := h (true, true) (true, true) (true, false)
    have h64 := h (true, true) (true, true) (true, true)
    simp [bockstein, cobound2, v4Mul, d8Cocycle] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64
    omega
