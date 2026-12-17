import OMAStatements.S_mo_505913
import Mathlib.Tactic

open OMA.S_mo_505913

namespace OMA.P_mo_505913

theorem part1 (X : Type) [AddCommGroup X] (A B : AddSubpred X) :
    Nonempty (Bijection
      { p : {x : X // A.mem x} × {y : X // B.mem y} // p.1.val + p.2.val = 0 }
      { x : X // A.mem x ∧ B.mem x }) := by
  refine ⟨{ toFun := fun p => ⟨p.1.1.1, p.1.1.2, by
              have h := B.neg_mem p.1.2.2
              have e : -p.1.1.1 = p.1.2.1 := neg_eq_of_add_eq_zero_right p.2
              rw [← e, neg_neg] at h
              exact h⟩,
            invFun := fun x => ⟨(⟨x.1, x.2.1⟩, ⟨-x.1, B.neg_mem x.2.2⟩), add_neg_cancel _⟩,
            left_inv := ?_, right_inv := ?_ }⟩
  · rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hp⟩
    have hp' : x + y = 0 := hp
    have : y = -x := (neg_eq_of_add_eq_zero_right hp').symm
    subst this
    rfl
  · intro x
    rfl

theorem part2 (Λ : Type) [AddCommGroup Λ] (E : AlternatingForm Λ) (A : AddSubpred Λ)
    (hnd : IsNonDegenerateOn E A) :
      (∀ x, A.mem x → orthSublattice E A x → x = 0) ∧
      (∀ x, (restrictForm E A x = fun _ => 0) ↔ orthSublattice E A x) ∧
      (∀ x, sumSublattice A (orthSublattice E A) x ↔
        InPolarizationImage E A (restrictForm E A x)) ∧
      ((∀ f, IsAdditiveOn A f → ∃ x, restrictForm E A x = f) →
        (∀ f, IsAdditiveOn A f → ∃ x, restrictForm E A x = f ∧
          (InPolarizationImage E A f ↔ sumSublattice A (orthSublattice E A) x)) ∧
        (∀ x y, InPolarizationImage E A (fun a => restrictForm E A x a - restrictForm E A y a) ↔
          sumSublattice A (orthSublattice E A) (x - y))) := by
  have hz : ∀ x, E.eval x 0 = 0 := by
    intro x
    have := E.add_right x 0 0
    rw [add_zero] at this
    linarith
  have hneg : ∀ x y, E.eval x (-y) = -E.eval x y := by
    intro x y
    have := E.add_right x y (-y)
    rw [add_neg_cancel, hz] at this
    linarith
  have hsub : ∀ x y z, E.eval x (y - z) = E.eval x y - E.eval x z := by
    intro x y z
    rw [sub_eq_add_neg, E.add_right, hneg]
    ring
  have hanti : ∀ x y, E.eval x y = -E.eval y x := by
    intro x y
    have h := E.alt (x + y)
    rw [E.add_left, E.add_right, E.add_right, E.alt x, E.alt y] at h
    linarith
  have hc : ∀ x, sumSublattice A (orthSublattice E A) x ↔
      InPolarizationImage E A (restrictForm E A x) := by
    intro x
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      refine ⟨a, ha, ?_⟩
      funext c
      show E.eval c.1 a = E.eval c.1 (a + b)
      rw [E.add_right, hb c.1 c.2, add_zero]
    · rintro ⟨a, ha, h⟩
      refine ⟨a, x - a, ha, ?_, by rw [add_comm, sub_add_cancel]⟩
      intro c hc
      have this : E.eval c a = E.eval c x := congrFun h ⟨c, hc⟩
      rw [hsub, this, sub_self]
  refine ⟨?_, ?_, hc, ?_⟩
  · intro x hx ho
    apply hnd x hx
    intro y hy
    rw [hanti, ho y hy, neg_zero]
  · intro x
    constructor
    · intro h a ha
      exact congrFun h ⟨a, ha⟩
    · intro h
      funext a
      exact h a.1 a.2
  · intro hsurj
    refine ⟨?_, ?_⟩
    · intro f hf
      obtain ⟨x, hx⟩ := hsurj f hf
      refine ⟨x, hx, ?_⟩
      subst hx
      exact (hc x).symm
    · intro x y
      have : (fun a => restrictForm E A x a - restrictForm E A y a) = restrictForm E A (x - y) := by
        funext a
        exact (hsub a.1 x y).symm
      rw [this]
      exact (hc _).symm

theorem key (d : Nat) : ∀ v : Z4, sumAdBd d v ↔ ((d : Int) ∣ v.2.1 ∧ (d : Int) ∣ v.2.2.2) := by
  rintro ⟨v1, v2, v3, v4⟩
  show _ ↔ ((d : Int) ∣ v2 ∧ (d : Int) ∣ v4)
  constructor
  · rintro ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ha, hb, he⟩
    have ha2 : a2 = (d : Int) * a3 := ha.1
    have ha4 : a4 = 0 := ha.2
    have h1 : b2 = 0 := by
      have := hb (1, 0, 0, 0) (by simp [sublatticeAd])
      simp only [stdSymplectic] at this
      linarith
    have h2 : b4 = (d : Int) * b1 := by
      have := hb (0, (d : Int), 1, 0) (by simp [sublatticeAd])
      simp only [stdSymplectic] at this
      linarith
    simp only [z4Add, Prod.mk.injEq] at he
    obtain ⟨e1, e2, e3, e4⟩ := he
    exact ⟨⟨a3, by linarith⟩, ⟨b1, by linarith⟩⟩
  · rintro ⟨h2, h4⟩
    obtain ⟨c, hc⟩ : (d : Int) ∣ v2 := h2
    obtain ⟨t, ht⟩ : (d : Int) ∣ v4 := h4
    subst hc ht
    refine ⟨(v1 - t, (d : Int) * c, c, 0), (t, 0, v3 - c, (d : Int) * t), ⟨rfl, rfl⟩, ?_, ?_⟩
    · rintro ⟨a1, a2, a3, a4⟩ ha
      have ha2 : a2 = (d : Int) * a3 := ha.1
      have ha4 : a4 = 0 := ha.2
      subst ha2 ha4
      simp only [stdSymplectic]
      ring
    · simp only [z4Add, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩

theorem rep_aux (d : Nat) (hd : 0 < d) (x : Int) :
    ∃ r : Fin d, (d : Int) ∣ x + -((r.val : Nat) : Int) := by
  have hd' : (0 : Int) < d := by exact_mod_cast hd
  have h0 := Int.emod_nonneg x (ne_of_gt hd')
  have h1 := Int.emod_lt_of_pos x hd'
  have h2 := Int.mul_ediv_add_emod x (d : Int)
  refine ⟨⟨(x % (d : Int)).toNat, by generalize x % (d : Int) = r at h0 h1 ⊢; omega⟩, ?_⟩
  refine ⟨x / (d : Int), ?_⟩
  show x + -(((x % (d : Int)).toNat : Nat) : Int) = (d : Int) * (x / (d : Int))
  rw [Int.toNat_of_nonneg h0]
  linarith

theorem uniq_aux (d : Nat) (p q : Fin d)
    (h : (d : Int) ∣ ((p.val : Nat) : Int) + -((q.val : Nat) : Int)) : p = q := by
  obtain ⟨c, hc⟩ := h
  have hp := p.isLt
  have hq := q.isLt
  have hd0 : (0 : Int) ≤ d := Int.natCast_nonneg d
  apply Fin.ext
  have hc0 : c = 0 := by
    rcases lt_trichotomy c 0 with h | h | h
    · have : (d : Int) * c ≤ -(d : Int) := by nlinarith
      omega
    · exact h
    · have : (d : Int) * c ≥ (d : Int) := by nlinarith
      omega
  subst hc0
  omega

end OMA.P_mo_505913

theorem OMA.solution : type_of% @OMA.S_mo_505913.main := by
  refine ⟨OMA.P_mo_505913.part1, OMA.P_mo_505913.part2, ?_, ?_⟩
  · intro d hd
    refine ⟨OMA.P_mo_505913.key d, ?_, ?_⟩
    · intro v
      obtain ⟨r1, hr1⟩ := OMA.P_mo_505913.rep_aux d hd v.2.1
      obtain ⟨r2, hr2⟩ := OMA.P_mo_505913.rep_aux d hd v.2.2.2
      refine ⟨(r1, r2), ?_⟩
      rw [OMA.P_mo_505913.key]
      exact ⟨hr1, hr2⟩
    · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ h
      rw [OMA.P_mo_505913.key] at h
      obtain ⟨h1, h2⟩ := h
      rw [OMA.P_mo_505913.uniq_aux d p1 q1 h1, OMA.P_mo_505913.uniq_aux d p2 q2 h2]
  · intro d hd
    refine ⟨?_, ?_⟩
    · rintro ⟨v1, v2, v3, v4⟩
      refine ⟨(v1, v2, 0, 0), (0, 0, v3, v4), ⟨rfl, rfl⟩, ?_, ?_⟩
      · rintro ⟨a1, a2, a3, a4⟩ ha
        have ha3 : a3 = 0 := ha.1
        have ha4 : a4 = 0 := ha.2
        subst ha3 ha4
        simp [scaledSymplectic, stdSymplectic]
      · simp [z4Add]
    · rintro ⟨⟨a1, a2, a3, a4⟩, _, h⟩
      have h0 := h (0, 1, 0, 0) ⟨rfl, rfl⟩
      simp only [scaledSymplectic, stdSymplectic] at h0
      have h3 : (1 : Int) = (d : Int) * (-a1) := by linear_combination -h0
      have h4 : (d : Int) = 1 := Int.eq_one_of_dvd_one (Int.natCast_nonneg d) ⟨-a1, h3⟩
      omega
