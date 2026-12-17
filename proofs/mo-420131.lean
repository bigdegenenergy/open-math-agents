import OMAStatements.S_mo_420131
import Mathlib

open OMA.S_mo_420131

namespace OMA.P_mo_420131

theorem two_mul_eq_zero {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {a : K} (h : 2 * a = 0) :
    a = 0 := by
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h h2
  · exact h

theorem tauP_tauP {K : Type} [Field K] [DecidableEq K] (a : EPoint K) : tauP (tauP a) = a := by
  have := (eOrbSetoid K).iseqv.symm (Or.inr rfl : (eOrbSetoid K).r a (tauP a))
  rcases this with h1 | h2
  · rw [h1, h1]
  · exact h2.symm

theorem tauP_ne {K : Type} [Field K] [DecidableEq K] (h2 : (2 : K) ≠ 0) (Q : EPoint K) :
    tauP Q ≠ Q := by
  cases Q with
  | infty => simp [tauP]
  | affine x y h =>
    by_cases hx : x = 0
    · subst hx
      simp [tauP]
    · simp only [tauP, hx, ↓reduceDIte]
      intro heq
      simp only [EPoint.affine.injEq] at heq
      obtain ⟨h1, h3⟩ := heq
      have hinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
      have hx2 : x ^ 2 = -1 := by linear_combination (-x) * h1 + (-1 : K) * hinv
      have hinv2 : x⁻¹ ^ 2 = -1 := by rw [inv_pow, hx2]; norm_num
      rw [hinv2] at h3
      have hy0 : y = 0 := two_mul_eq_zero h2 (by linear_combination (-1 : K) * h3)
      have : x = 0 := two_mul_eq_zero h2 (by linear_combination x * hx2 + h - y * hy0)
      exact hx this

theorem finSum_eq : ∀ (n : ℕ) (f : Fin n → ℤ), finSum n f = ∑ j, f j
  | 0, f => by simp [finSum]
  | n + 1, f => by
    rw [finSum, finSum_eq n, Fin.sum_univ_castSucc]
    rfl

theorem succmod {v x : ℕ} (hx : x < v) : (x + 1) % v = if x + 1 = v then 0 else x + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem rowsum (v : ℕ) (hv : 1 ≤ v) (i : Fin v) :
    finSum v (fun j => kodairaInter v i j) = 0 := by
  rw [finSum_eq]
  by_cases h1 : v = 1
  · subst h1
    simp [kodairaInter]
  by_cases h2 : v = 2
  · subst h2
    fin_cases i <;> decide
  have hv3 : 3 ≤ v := by omega
  have hiv := i.2
  let S : ℕ := if i.val + 1 = v then 0 else i.val + 1
  let P : ℕ := if i.val = 0 then v - 1 else i.val - 1
  have hS : S < v := by simp only [S]; split_ifs <;> omega
  have hP : P < v := by simp only [P]; split_ifs <;> omega
  have key : ∀ j : Fin v, kodairaInter v i j =
      (if j = i then -2 else 0) + (if j = ⟨S, hS⟩ then 1 else 0) +
        (if j = ⟨P, hP⟩ then 1 else 0) := by
    intro j
    have hjv := j.2
    simp only [kodairaInter, neronAdj, if_neg h1, if_neg h2, Fin.ext_iff, succmod i.2,
      succmod j.2, S, P]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun j _ => key j)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp

theorem diag (v : ℕ) (i : Fin v) : kodairaInter v i i ≠ -1 := by
  simp only [kodairaInter]
  split_ifs <;> norm_num

theorem ord_one {B : Type} [CommRing B] (V : BaseValuation B) : V.ord 1 = 0 := by
  have hne : (1 : B) ≠ 0 := by
    intro h
    apply V.u_ne_zero
    rw [← mul_one V.u, h, mul_zero]
  have := V.ord_mul 1 1 hne hne
  rw [mul_one] at this
  omega

theorem ord_pow {B : Type} [CommRing B] (V : BaseValuation B) (a : B) :
    ∀ j : ℕ, a ^ j ≠ 0 → V.ord (a ^ j) = j * V.ord a
  | 0, _ => by simp [ord_one]
  | j + 1, h => by
    have ha : a ≠ 0 := by
      intro ha; apply h; rw [ha, zero_pow (Nat.succ_ne_zero j)]
    have hj : a ^ j ≠ 0 := by
      intro hj; apply h; rw [pow_succ, hj, zero_mul]
    rw [pow_succ, V.ord_mul _ _ hj ha, ord_pow V a j hj]
    ring

end OMA.P_mo_420131

open OMA.P_mo_420131
theorem OMA.solution : type_of% @OMA.S_mo_420131.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro K _ _ h2
    refine ⟨fun x y h => ?_, fun X Y h => ?_, fun p => ⟨?_, ?_⟩, fun t₀ ht₀ => ?_, ?_,
      fun x y t hx h => ?_⟩
    · by_contra hc
      push_neg at hc
      obtain ⟨ha, hb⟩ := hc
      have hy : y = 0 := two_mul_eq_zero h2 (by linear_combination (-1 : K) * hb)
      have hx : x = 0 := two_mul_eq_zero h2
        (by linear_combination x * ha + 3 * h - 3 * y * hy)
      have : (1 : K) = 0 := by linear_combination (-1 : K) * ha + 3 * x * hx
      exact one_ne_zero this
    · by_contra hc
      push_neg at hc
      obtain ⟨ha, hb⟩ := hc
      have hy : Y = 0 := two_mul_eq_zero h2 (by linear_combination (-1 : K) * hb)
      have h8 : (2 : K) * (2 * (2 * X)) = 0 := by
        linear_combination (-X) * ha - 3 * h + 3 * Y * hy
      have hX : X = 0 := two_mul_eq_zero h2 (two_mul_eq_zero h2 (two_mul_eq_zero h2 h8))
      have : (2 : K) * 2 = 0 := by linear_combination ha - 3 * X * hX
      exact h2 (two_mul_eq_zero h2 this)
    · rcases p with ⟨Q, t⟩
      simp [involution, tauP_tauP]
    · rcases p with ⟨Q, t⟩
      intro h
      exact tauP_ne h2 Q (congrArg Prod.fst h)
    · constructor
      · intro Q Q' h
        have h1 : Quotient.mk (surfOrbSetoid K) (Q, t₀) = Quotient.mk (surfOrbSetoid K) (Q', t₀) :=
          congrArg Subtype.val h
        have h3 : (surfOrbSetoid K).r (Q, t₀) (Q', t₀) := Quotient.exact h1
        rcases h3 with h3 | h3
        · exact congrArg Prod.fst h3
        · have h4 : t₀ = -t₀ := congrArg Prod.snd h3
          exact absurd (two_mul_eq_zero h2 (by linear_combination h4)) ht₀
      · rintro ⟨s, hs⟩
        obtain ⟨⟨Q, t⟩, rfl⟩ := Quotient.exists_rep s
        change t ^ 2 = t₀ ^ 2 at hs
        have hm : (t - t₀) * (t + t₀) = 0 := by linear_combination hs
        rcases mul_eq_zero.mp hm with h3 | h3
        · have : t = t₀ := by linear_combination h3
          subst this
          exact ⟨Q, rfl⟩
        · have : t = -t₀ := by linear_combination h3
          subst this
          refine ⟨tauP Q, ?_⟩
          apply Subtype.ext
          show Quotient.mk (surfOrbSetoid K) (tauP Q, t₀) = Quotient.mk (surfOrbSetoid K) (Q, -t₀)
          apply Quotient.sound
          exact (show (surfOrbSetoid K).r (tauP Q, t₀) (Q, -t₀) from
            Or.inr (by simp [involution, tauP_tauP]))
    · constructor
      · intro a b h
        obtain ⟨a, rfl⟩ := Quotient.exists_rep a
        obtain ⟨b, rfl⟩ := Quotient.exists_rep b
        have h1 : Quotient.mk (surfOrbSetoid K) (a, (0 : K)) =
            Quotient.mk (surfOrbSetoid K) (b, 0) := congrArg Subtype.val h
        have h3 : (surfOrbSetoid K).r (a, 0) (b, 0) := Quotient.exact h1
        apply Quotient.sound
        rcases h3 with h3 | h3
        · exact (show (eOrbSetoid K).r a b from Or.inl (congrArg Prod.fst h3))
        · exact (show (eOrbSetoid K).r a b from Or.inr (congrArg Prod.fst h3))
      · rintro ⟨s, hs⟩
        obtain ⟨⟨Q, t⟩, rfl⟩ := Quotient.exists_rep s
        change t ^ 2 = 0 at hs
        have : t = 0 := (pow_eq_zero_iff (by norm_num)).mp hs
        subst this
        exact ⟨Quotient.mk (eOrbSetoid K) Q, rfl⟩
    · have hinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [inv_neg, inv_inv]; ring
      · rw [inv_neg, inv_inv]; field_simp; ring
      · have e1 : (y * (1 + x⁻¹ ^ 2)) ^ 2 = y ^ 2 * (1 + x⁻¹ ^ 2) ^ 2 := by ring
        rw [e1, h]
        field_simp
        ring
      · rw [inv_neg, inv_inv]; ring
      · field_simp
        ring
  · -- Part 2a
    intro K _ m hm E A ζ hζ hm0
    refine ⟨?_, ?_, ?_⟩
    · intro k p h
      exact A.act_free k p.1 (congrArg Prod.fst h)
    · intro t₀ ht₀
      constructor
      · intro Q Q' h
        have h1 : Quotient.mk (prodCyclicSetoid hm0 A ζ hζ.1) (Q, t₀) =
            Quotient.mk (prodCyclicSetoid hm0 A ζ hζ.1) (Q', t₀) := congrArg Subtype.val h
        have h3 : (prodCyclicSetoid hm0 A ζ hζ.1).r (Q, t₀) (Q', t₀) := Quotient.exact h1
        obtain ⟨k, hk, hq⟩ := h3
        simp only [Prod.mk.injEq] at hq
        obtain ⟨hq1, hq2⟩ := hq
        have hzk : ζ ^ k = 1 := by
          have : ζ ^ k * t₀ = 1 * t₀ := by rw [one_mul]; exact hq2.symm
          exact mul_right_cancel₀ ht₀ this
        have hk0 : k = 0 := by
          by_contra hk0
          exact hζ.2.1 k (Nat.pos_of_ne_zero hk0) hk hzk
        rw [hq1, hk0, A.act_zero]
      · rintro ⟨s, hs⟩
        obtain ⟨⟨Q, t⟩, rfl⟩ := Quotient.exists_rep s
        change t ^ m = t₀ ^ m at hs
        have hr : (t / t₀) ^ m = 1 := by
          rw [div_pow, hs, div_self (pow_ne_zero _ ht₀)]
        obtain ⟨k, hk, hrk⟩ := hζ.2.2 _ hr
        have htk : t = ζ ^ k * t₀ := by
          rw [← hrk]; field_simp
        refine ⟨A.act (m - k) Q, ?_⟩
        apply Subtype.ext
        show Quotient.mk (prodCyclicSetoid hm0 A ζ hζ.1) (A.act (m - k) Q, t₀) =
          Quotient.mk (prodCyclicSetoid hm0 A ζ hζ.1) (Q, t)
        apply Quotient.sound
        refine (show (prodCyclicSetoid hm0 A ζ hζ.1).r (A.act (m - k) Q, t₀) (Q, t) from
          ⟨k, hk, ?_⟩)
        ext
        · show Q = A.act k (A.act (m - k) Q)
          rw [A.act_add, Nat.add_sub_cancel' hk.le, A.act_period]
        · exact htk
    · constructor
      · intro a b h
        obtain ⟨a, rfl⟩ := Quotient.exists_rep a
        obtain ⟨b, rfl⟩ := Quotient.exists_rep b
        have h1 : Quotient.mk (prodCyclicSetoid hm0 A ζ hζ.1) (a, (0 : K)) =
            Quotient.mk (prodCyclicSetoid hm0 A ζ hζ.1) (b, 0) := congrArg Subtype.val h
        have h3 : (prodCyclicSetoid hm0 A ζ hζ.1).r (a, 0) (b, 0) := Quotient.exact h1
        obtain ⟨k, hk, hq⟩ := h3
        apply Quotient.sound
        exact (show (cyclicOrbSetoid hm0 A).r a b from ⟨k, hk, congrArg Prod.fst hq⟩)
      · rintro ⟨s, hs⟩
        obtain ⟨⟨Q, t⟩, rfl⟩ := Quotient.exists_rep s
        change t ^ m = 0 at hs
        have : t = 0 := (pow_eq_zero_iff hm0.ne').mp hs
        subst this
        exact ⟨Quotient.mk (cyclicOrbSetoid hm0 A) Q, rfl⟩
  · -- Part 2b
    intro m v hm hv
    have hv0 : 0 < v := hv
    have hN : 0 < m * v := Nat.mul_pos (by omega) hv0
    let A : FreeCyclicAction m (Fin (m * v)) :=
      { act := fun k i => ⟨(i.val + k * v) % (m * v), Nat.mod_lt _ hN⟩
        act_zero := by
          intro x
          apply Fin.ext
          simp [Nat.mod_eq_of_lt x.2]
        act_add := by
          intro a b x
          apply Fin.ext
          show ((x.val + b * v) % (m * v) + a * v) % (m * v) = (x.val + (a + b) * v) % (m * v)
          rw [Nat.mod_add_mod]
          congr 1
          ring
        act_period := by
          intro x
          apply Fin.ext
          show (x.val + m * v) % (m * v) = x.val
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
        act_free := by
          intro k x h
          have h1 : (x.val + k * v) % (m * v) = x.val := congrArg Fin.val h
          have h2 : (x.val + k * v) % (m * v) = x.val % (m * v) := by
            rw [h1, Nat.mod_eq_of_lt x.2]
          have h3 : (k * v) % (m * v) = 0 := by
            have := Nat.sub_mod_eq_zero_of_mod_eq h2
            simpa using this
          have h4 : m * v ∣ k * v := Nat.dvd_of_mod_eq_zero h3
          exact Nat.dvd_of_mul_dvd_mul_right hv0 h4 }
    refine ⟨⟨A, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro k i
      show (i.val + k * v) % (m * v) % v = i.val % v
      rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left m rfl), Nat.add_mul_mod_self_right]
    · intro k i j hij
      show ((i.val + k * v) % (m * v) + 1) % (m * v) = (j.val + k * v) % (m * v) ∨
        ((j.val + k * v) % (m * v) + 1) % (m * v) = (i.val + k * v) % (m * v)
      rcases hij with h | h
      · left
        rw [Nat.mod_add_mod, ← h, Nat.mod_add_mod]
        congr 1
        ring
      · right
        rw [Nat.mod_add_mod, ← h, Nat.mod_add_mod]
        congr 1
        ring
    · intro i j hij
      have hi := Nat.mod_add_div i.val v
      have hj := Nat.mod_add_div j.val v
      have hai : i.val / v < m := (Nat.div_lt_iff_lt_mul hv0).mpr i.2
      have haj : j.val / v < m := (Nat.div_lt_iff_lt_mul hv0).mpr j.2
      generalize i.val / v = a at hi hai
      generalize j.val / v = b at hj haj
      rw [hij] at hi
      by_cases hab : a ≤ b
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        refine ⟨d, by omega, ?_⟩
        apply Fin.ext
        show j.val = (i.val + d * v) % (m * v)
        have : i.val + d * v = j.val := by linarith
        rw [this, Nat.mod_eq_of_lt j.2]
      · push_neg at hab
        obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hab
        obtain ⟨f, hf⟩ : ∃ f, m = e + 1 + f := ⟨m - (e + 1), by omega⟩
        refine ⟨f, by omega, ?_⟩
        apply Fin.ext
        show j.val = (i.val + f * v) % (m * v)
        have hmv : m * v = (e + 1 + f) * v := by rw [hf]
        have : i.val + f * v = j.val + m * v := by linarith
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    · intro i
      exact ⟨by rw [rowsum v hv i, mul_zero], diag v i⟩
    · have : (fun i => finSum v (fun j => kodairaInter v i j)) = fun _ => 0 := by
        funext i
        exact rowsum v hv i
      rw [this, finSum_eq]
      simp
  · -- Part 3
    intro B R _ _ V piStar sigmaStar hsec m w e h
    have h2 : V.u = sigmaStar w ^ m * sigmaStar (e : R) := by
      rw [← hsec V.u, h, map_mul, map_pow]
    have hc1 : sigmaStar (e : R) * sigmaStar ((e⁻¹ : Rˣ) : R) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hne1 : (1 : B) ≠ 0 := by
      intro h1
      apply V.u_ne_zero
      rw [← mul_one V.u, h1, mul_zero]
    have hc0 : sigmaStar (e : R) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hc1; exact hne1 hc1.symm
    have hc0' : sigmaStar ((e⁻¹ : Rˣ) : R) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hc1; exact hne1 hc1.symm
    have hordc : V.ord (sigmaStar (e : R)) = 0 := by
      have := V.ord_mul _ _ hc0 hc0'
      rw [hc1, ord_one] at this
      omega
    have ham : sigmaStar w ^ m ≠ 0 := by
      intro h0; apply V.u_ne_zero; rw [h2, h0, zero_mul]
    have hu := V.ord_u
    rw [h2, V.ord_mul _ _ ham hc0, hordc, ord_pow V _ m ham] at hu
    simp only [add_zero] at hu
    exact Nat.eq_one_of_mul_eq_one_right hu
