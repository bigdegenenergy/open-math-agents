import OMAStatements.S_mo_314812
import Mathlib

open OMA.S_mo_314812

namespace OMA.P_mo_314812

lemma part1 : ∀ (R : Type*) [Ring R] (I J : R → Prop),
      (∀ x y, I x → I y → I (x + y)) →
      ∀ (hImul : ∀ r x, I x → I (r * x)),
      (∀ x y, J x → J y → J (x + y)) →
      ∀ (hJmul : ∀ r x, J x → J (r * x)),
      (∃ a b : R, I a ∧ J b ∧ a + b = 1) →
      ∃ Φ : {x : R // I x} × {y : R // J y} → R × {z : R // I z ∧ J z},
        Function.Injective Φ ∧ Function.Surjective Φ ∧
        (∀ r : R, ∀ p : {x : R // I x} × {y : R // J y},
          (Φ (⟨r * p.1.1, hImul r p.1.1 p.1.2⟩,
              ⟨r * p.2.1, hJmul r p.2.1 p.2.2⟩)).1 = r * (Φ p).1 ∧
          (Φ (⟨r * p.1.1, hImul r p.1.1 p.1.2⟩,
              ⟨r * p.2.1, hJmul r p.2.1 p.2.2⟩)).2.1 = r * (Φ p).2.1) := by
  intro R _ I J hIadd hImul hJadd hJmul hex
  obtain ⟨a, b, ha, hb, hab⟩ := hex
  have hIsub : ∀ x y, I x → I y → I (x - y) := fun x y hx hy => by
    rw [sub_eq_add_neg, ← neg_one_mul]; exact hIadd _ _ hx (hImul _ _ hy)
  have hJsub : ∀ x y, J x → J y → J (x - y) := fun x y hx hy => by
    rw [sub_eq_add_neg, ← neg_one_mul]; exact hJadd _ _ hx (hJmul _ _ hy)
  have hb' : b = 1 - a := by rw [← hab]; abel
  have memI : ∀ x y : R, I x → I ((x + y) * b - y) := fun x y hx => by
    have : (x + y) * b - y = x - (x + y) * a := by rw [hb']; noncomm_ring
    rw [this]; exact hIsub _ _ hx (hImul _ _ ha)
  have memJ : ∀ x y : R, J y → J ((x + y) * b - y) := fun x y hy =>
    hJsub _ _ (hJmul _ _ hb) hy
  refine ⟨fun p => (p.1.1 + p.2.1, ⟨(p.1.1 + p.2.1) * b - p.2.1,
    memI _ _ p.1.2, memJ _ _ p.2.2⟩), ?_, ?_, ?_⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    have hy : y = y' := by
      have := congrArg (fun t => (x' + y') * b - t) h2
      simpa using this
    have hx : x = x' := by rw [hy] at h1; exact add_right_cancel h1
    subst hx hy; rfl
  · rintro ⟨r, ⟨z, hzI, hzJ⟩⟩
    refine ⟨(⟨r * a + z, hIadd _ _ (hImul r a ha) hzI⟩, ⟨r * b - z, hJsub _ _ (hJmul r b hb) hzJ⟩), ?_⟩
    have e : r * a + z + (r * b - z) = r := by
      rw [show r * a + z + (r * b - z) = r * (a + b) by noncomm_ring, hab, mul_one]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · exact e
    · show (r * a + z + (r * b - z)) * b - (r * b - z) = z
      rw [e]; abel
  · intro r p
    constructor
    · show r * p.1.1 + r * p.2.1 = r * (p.1.1 + p.2.1)
      rw [mul_add]
    · show (r * p.1.1 + r * p.2.1) * b - r * p.2.1 = r * ((p.1.1 + p.2.1) * b - p.2.1)
      noncomm_ring

lemma hpar (p : ℤ × ℤ × ℤ × ℤ) (h : isHurwitz p) :
    ∃ a k1 k2 k3 : ℤ, p = (a, a + 2 * k1, a + 2 * k2, a + 2 * k3) := by
  obtain ⟨p0, p1, p2, p3⟩ := p
  simp only [isHurwitz] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : p0 + 2 * ((p1 - p0) / 2) = p1 := by omega
  have e2 : p0 + 2 * ((p2 - p0) / 2) = p2 := by omega
  have e3 : p0 + 2 * ((p3 - p0) / 2) = p3 := by omega
  exact ⟨p0, (p1 - p0) / 2, (p2 - p0) / 2, (p3 - p0) / 2, by rw [e1, e2, e3]⟩

lemma hpar_isH (a k1 k2 k3 : ℤ) : isHurwitz (a, a + 2 * k1, a + 2 * k2, a + 2 * k3) := by
  simp only [isHurwitz]; omega

lemma mulP (a k1 k2 k3 b l1 l2 l3 : ℤ) :
    hMul (a, a + 2 * k1, a + 2 * k2, a + 2 * k3) (b, b + 2 * l1, b + 2 * l2, b + 2 * l3) =
    (-a*b - a*l1 - a*l2 - a*l3 - b*k1 - b*k2 - b*k3 - 2*k1*l1 - 2*k2*l2 - 2*k3*l3,
     (-a*b - a*l1 - a*l2 - a*l3 - b*k1 - b*k2 - b*k3 - 2*k1*l1 - 2*k2*l2 - 2*k3*l3) +
       2 * (a*b + a*l1 + a*l3 + b*k1 + b*k2 + k1*l1 + k2*l2 + k2*l3 - k3*l2 + k3*l3),
     (-a*b - a*l1 - a*l2 - a*l3 - b*k1 - b*k2 - b*k3 - 2*k1*l1 - 2*k2*l2 - 2*k3*l3) +
       2 * (a*b + a*l1 + a*l2 + b*k2 + b*k3 + k1*l1 - k1*l3 + k2*l2 + k3*l1 + k3*l3),
     (-a*b - a*l1 - a*l2 - a*l3 - b*k1 - b*k2 - b*k3 - 2*k1*l1 - 2*k2*l2 - 2*k3*l3) +
       2 * (a*b + a*l2 + a*l3 + b*k1 + b*k3 + k1*l1 + k1*l2 - k2*l1 + k2*l2 + k3*l3)) := by
  simp only [hMul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Int.ediv_eq_of_eq_mul_left (by norm_num) <;> ring

lemma normP (a k1 k2 k3 : ℤ) : hNorm (a, a + 2 * k1, a + 2 * k2, a + 2 * k3) =
    a * a + a * (k1 + k2 + k3) + k1 * k1 + k2 * k2 + k3 * k3 := by
  simp only [hNorm]; apply Int.ediv_eq_of_eq_mul_left (by norm_num); ring

lemma normsq (x : ℤ × ℤ × ℤ × ℤ) (h : isHurwitz x) :
    x.1 * x.1 + x.2.1 * x.2.1 + x.2.2.1 * x.2.2.1 + x.2.2.2 * x.2.2.2 = 4 * hNorm x := by
  obtain ⟨a, k1, k2, k3, rfl⟩ := hpar x h
  rw [normP]; dsimp only; ring

lemma mulH (p q : ℤ × ℤ × ℤ × ℤ) (hp : isHurwitz p) (hq : isHurwitz q) :
    isHurwitz (hMul p q) ∧ hNorm (hMul p q) = hNorm p * hNorm q := by
  obtain ⟨a, k1, k2, k3, rfl⟩ := hpar p hp
  obtain ⟨b, l1, l2, l3, rfl⟩ := hpar q hq
  rw [mulP, normP, normP, normP]
  exact ⟨hpar_isH _ _ _ _, by ring⟩

lemma mul2 (p q : ℤ × ℤ × ℤ × ℤ) (hp : isHurwitz p) (hq : isHurwitz q) :
    2 * (hMul p q).1 = p.1*q.1 - p.2.1*q.2.1 - p.2.2.1*q.2.2.1 - p.2.2.2*q.2.2.2 ∧
    2 * (hMul p q).2.1 = p.1*q.2.1 + p.2.1*q.1 + p.2.2.1*q.2.2.2 - p.2.2.2*q.2.2.1 ∧
    2 * (hMul p q).2.2.1 = p.1*q.2.2.1 - p.2.1*q.2.2.2 + p.2.2.1*q.1 + p.2.2.2*q.2.1 ∧
    2 * (hMul p q).2.2.2 = p.1*q.2.2.2 + p.2.1*q.2.2.1 - p.2.2.1*q.2.1 + p.2.2.2*q.1 := by
  obtain ⟨a, k1, k2, k3, rfl⟩ := hpar p hp
  obtain ⟨b, l1, l2, l3, rfl⟩ := hpar q hq
  rw [mulP]; dsimp only
  exact ⟨by ring, by ring, by ring, by ring⟩

lemma normpos (q : ℤ × ℤ × ℤ × ℤ) (h : isHurwitz q) :
    0 ≤ hNorm q ∧ (hNorm q = 0 ↔ q = (0, 0, 0, 0)) := by
  have hs := normsq q h
  obtain ⟨q0, q1, q2, q3⟩ := q
  simp only at hs
  have n0 := mul_self_nonneg q0
  have n1 := mul_self_nonneg q1
  have n2 := mul_self_nonneg q2
  have n3 := mul_self_nonneg q3
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · intro h0
    rw [h0] at hs
    have e0 : q0 * q0 = 0 := by linarith
    have e1 : q1 * q1 = 0 := by linarith
    have e2 : q2 * q2 = 0 := by linarith
    have e3 : q3 * q3 = 0 := by linarith
    rw [mul_self_eq_zero.1 e0, mul_self_eq_zero.1 e1, mul_self_eq_zero.1 e2,
      mul_self_eq_zero.1 e3]
  · intro h0
    rw [h0]
    decide

lemma coord (s m : ℤ) (hm : 0 < m) :
    ∃ e o : ℤ, e % 2 = 0 ∧ o % 2 = 1 ∧ (s - m * e) ^ 2 + (s - m * o) ^ 2 ≤ m ^ 2 := by
  have h1 := Int.emod_nonneg s hm.ne'
  have h2 := Int.emod_lt_of_pos s hm
  have h3 := Int.mul_ediv_add_emod s m
  have hp : 0 ≤ (s % m) * (m - s % m) := mul_nonneg h1 (by linarith)
  rcases Int.emod_two_eq_zero_or_one (s / m) with hk | hk
  · refine ⟨s / m, s / m + 1, hk, by omega, ?_⟩
    have e1 : s - m * (s / m) = s % m := by linear_combination -h3
    have e2 : s - m * (s / m + 1) = s % m - m := by linear_combination -h3
    rw [e1, e2]; nlinarith
  · refine ⟨s / m + 1, s / m, by omega, hk, ?_⟩
    have e1 : s - m * (s / m) = s % m := by linear_combination -h3
    have e2 : s - m * (s / m + 1) = s % m - m := by linear_combination -h3
    rw [e1, e2]; nlinarith

lemma key (u0 u1 u2 u3 v0 v1 v2 v3 q0 q1 q2 q3 : ℤ) (hu : isHurwitz (u0, u1, u2, u3))
    (hv : isHurwitz (v0, v1, v2, v3)) (hq : isHurwitz (q0, q1, q2, q3))
    (hn : 0 < hNorm (v0, v1, v2, v3))
    (h : (u0*v0 + u1*v1 + u2*v2 + u3*v3 - 2 * hNorm (v0, v1, v2, v3) * q0) ^ 2 +
      (-u0*v1 + u1*v0 - u2*v3 + u3*v2 - 2 * hNorm (v0, v1, v2, v3) * q1) ^ 2 +
      (-u0*v2 + u1*v3 + u2*v0 - u3*v1 - 2 * hNorm (v0, v1, v2, v3) * q2) ^ 2 +
      (-u0*v3 - u1*v2 + u2*v1 + u3*v0 - 2 * hNorm (v0, v1, v2, v3) * q3) ^ 2 ≤
      8 * hNorm (v0, v1, v2, v3) ^ 2) :
    ∃ q r, isHurwitz q ∧ isHurwitz r ∧ (u0, u1, u2, u3) = hAdd (hMul q (v0, v1, v2, v3)) r ∧
      0 ≤ hNorm r ∧ hNorm r < hNorm (v0, v1, v2, v3) := by
  have hv2 := normsq _ hv
  have hm2 := mul2 _ _ hq hv
  have hwH := (mulH _ _ hq hv).1
  rcases hW : hMul (q0, q1, q2, q3) (v0, v1, v2, v3) with ⟨w0, w1, w2, w3⟩
  rw [hW] at hm2 hwH
  dsimp only at hv2 hm2
  obtain ⟨m0, m1, m2, m3⟩ := hm2
  have hrH : isHurwitz (u0 - w0, u1 - w1, u2 - w2, u3 - w3) := by
    obtain ⟨a1, a2, a3⟩ := hu
    obtain ⟨b1, b2, b3⟩ := hwH
    simp only [isHurwitz] at a1 a2 a3 b1 b2 b3 ⊢
    omega
  refine ⟨(q0, q1, q2, q3), (u0 - w0, u1 - w1, u2 - w2, u3 - w3), hq, hrH, ?_,
    (normpos _ hrH).1, ?_⟩
  · rw [hW]; simp only [hAdd, Prod.mk.injEq]; omega
  have hr2 := normsq _ hrH
  dsimp only at hr2
  have iden : ((2*u0 - (q0*v0 - q1*v1 - q2*v2 - q3*v3)) ^ 2 +
      (2*u1 - (q0*v1 + q1*v0 + q2*v3 - q3*v2)) ^ 2 +
      (2*u2 - (q0*v2 - q1*v3 + q2*v0 + q3*v1)) ^ 2 +
      (2*u3 - (q0*v3 + q1*v2 - q2*v1 + q3*v0)) ^ 2) * (v0*v0 + v1*v1 + v2*v2 + v3*v3) =
      (2*(u0*v0 + u1*v1 + u2*v2 + u3*v3) - (v0*v0 + v1*v1 + v2*v2 + v3*v3) * q0) ^ 2 +
      (2*(-u0*v1 + u1*v0 - u2*v3 + u3*v2) - (v0*v0 + v1*v1 + v2*v2 + v3*v3) * q1) ^ 2 +
      (2*(-u0*v2 + u1*v3 + u2*v0 - u3*v1) - (v0*v0 + v1*v1 + v2*v2 + v3*v3) * q2) ^ 2 +
      (2*(-u0*v3 - u1*v2 + u2*v1 + u3*v0) - (v0*v0 + v1*v1 + v2*v2 + v3*v3) * q3) ^ 2 := by
    ring
  rw [← m0, ← m1, ← m2, ← m3, hv2] at iden
  generalize hNorm (v0, v1, v2, v3) = n at *
  generalize hNorm (u0 - w0, u1 - w1, u2 - w2, u3 - w3) = N at *
  have e1 : 64 * (N * n) =
      4 * ((u0*v0 + u1*v1 + u2*v2 + u3*v3 - 2 * n * q0) ^ 2 +
      (-u0*v1 + u1*v0 - u2*v3 + u3*v2 - 2 * n * q1) ^ 2 +
      (-u0*v2 + u1*v3 + u2*v0 - u3*v1 - 2 * n * q2) ^ 2 +
      (-u0*v3 - u1*v2 + u2*v1 + u3*v0 - 2 * n * q3) ^ 2) := by
    linear_combination iden - 16 * n * hr2
  nlinarith

lemma euclid : ∀ u v, isHurwitz u → isHurwitz v → v ≠ (0, 0, 0, 0) →
    ∃ q r, isHurwitz q ∧ isHurwitz r ∧ u = hAdd (hMul q v) r ∧
      0 ≤ hNorm r ∧ hNorm r < hNorm v := by
  intro u v hu hv hv0
  obtain ⟨u0, u1, u2, u3⟩ := u
  obtain ⟨v0, v1, v2, v3⟩ := v
  have hn : 0 < hNorm (v0, v1, v2, v3) := by
    obtain ⟨h1, h2⟩ := normpos _ hv
    rcases h1.lt_or_eq with h | h
    · exact h
    · exact absurd (h2.1 h.symm) hv0
  obtain ⟨e0, o0, he0, ho0, c0⟩ := coord (u0*v0 + u1*v1 + u2*v2 + u3*v3)
    (2 * hNorm (v0, v1, v2, v3)) (by omega)
  obtain ⟨e1, o1, he1, ho1, c1⟩ := coord (-u0*v1 + u1*v0 - u2*v3 + u3*v2)
    (2 * hNorm (v0, v1, v2, v3)) (by omega)
  obtain ⟨e2, o2, he2, ho2, c2⟩ := coord (-u0*v2 + u1*v3 + u2*v0 - u3*v1)
    (2 * hNorm (v0, v1, v2, v3)) (by omega)
  obtain ⟨e3, o3, he3, ho3, c3⟩ := coord (-u0*v3 - u1*v2 + u2*v1 + u3*v0)
    (2 * hNorm (v0, v1, v2, v3)) (by omega)
  by_cases hc : (u0*v0 + u1*v1 + u2*v2 + u3*v3 - 2 * hNorm (v0, v1, v2, v3) * e0) ^ 2 +
      (-u0*v1 + u1*v0 - u2*v3 + u3*v2 - 2 * hNorm (v0, v1, v2, v3) * e1) ^ 2 +
      (-u0*v2 + u1*v3 + u2*v0 - u3*v1 - 2 * hNorm (v0, v1, v2, v3) * e2) ^ 2 +
      (-u0*v3 - u1*v2 + u2*v1 + u3*v0 - 2 * hNorm (v0, v1, v2, v3) * e3) ^ 2 ≤
      8 * hNorm (v0, v1, v2, v3) ^ 2
  · exact key u0 u1 u2 u3 v0 v1 v2 v3 e0 e1 e2 e3 hu hv
      (by simp only [isHurwitz]; omega) hn hc
  · exact key u0 u1 u2 u3 v0 v1 v2 v3 o0 o1 o2 o3 hu hv
      (by simp only [isHurwitz]; omega) hn (by push_neg at hc; nlinarith)

lemma principal : ∀ I : (ℤ × ℤ × ℤ × ℤ) → Prop,
        (∀ x, I x → isHurwitz x) →
        I (0, 0, 0, 0) →
        (∀ x y, I x → I y → I (hSub x y)) →
        (∀ q x, isHurwitz q → I x → I (hMul q x)) →
        ∃ d, I d ∧ ∀ x, I x → ∃ q, isHurwitz q ∧ x = hMul q d := by
  intro I hIH hI0 hIsub hImul
  by_cases hz : ∀ x, I x → x = (0, 0, 0, 0)
  · refine ⟨(0, 0, 0, 0), hI0, fun x hx => ⟨(0, 0, 0, 0), ⟨rfl, rfl, rfl⟩, ?_⟩⟩
    rw [hz x hx]; simp [hMul]
  push_neg at hz
  obtain ⟨x0, hx0, hx0ne⟩ := hz
  classical
  have hex : ∃ k : ℕ, ∃ x, I x ∧ x ≠ (0, 0, 0, 0) ∧ (hNorm x).toNat = k :=
    ⟨_, x0, hx0, hx0ne, rfl⟩
  obtain ⟨d, hd, hdne, hdk⟩ := Nat.find_spec hex
  refine ⟨d, hd, fun x hx => ?_⟩
  obtain ⟨q, r, hq, hr, hxe, hr0, hrlt⟩ := euclid x d (hIH x hx) (hIH d hd) hdne
  have hrI : I r := by
    have : r = hSub x (hMul q d) := by
      rw [hxe]
      generalize hMul q d = w
      obtain ⟨w0, w1, w2, w3⟩ := w
      obtain ⟨r0, r1, r2, r3⟩ := r
      simp only [hAdd, hSub, Prod.mk.injEq]; omega
    rw [this]; exact hIsub _ _ hx (hImul q d hq hd)
  by_cases hr0' : r = (0, 0, 0, 0)
  · refine ⟨q, hq, ?_⟩
    rw [hxe, hr0']
    generalize hMul q d = w
    obtain ⟨w0, w1, w2, w3⟩ := w
    simp [hAdd]
  · exfalso
    have hmin := Nat.find_min' hex ⟨r, hrI, hr0', rfl⟩
    rw [← hdk] at hmin
    have := (normpos d (hIH d hd)).1
    omega

lemma lipP (x : ℤ × ℤ × ℤ × ℤ) (h : isLipschitz x) :
    ∃ y0 y1 y2 y3 : ℤ, x = (2 * y0, 2 * y1, 2 * y2, 2 * y3) := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only at h0 h1 h2 h3
  exact ⟨x0 / 2, x1 / 2, x2 / 2, x3 / 2, by simp only [Prod.mk.injEq]; omega⟩

lemma mulTwo (y0 y1 y2 y3 w0 w1 w2 w3 : ℤ) :
    hMul (2 * y0, 2 * y1, 2 * y2, 2 * y3) (w0, w1, w2, w3) =
    (y0*w0 - y1*w1 - y2*w2 - y3*w3, y0*w1 + y1*w0 + y2*w3 - y3*w2,
     y0*w2 - y1*w3 + y2*w0 + y3*w1, y0*w3 + y1*w2 - y2*w1 + y3*w0) := by
  simp only [hMul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Int.ediv_eq_of_eq_mul_left (by norm_num) <;> ring

lemma part3a : ∀ q, isLipschitz q →
    hNorm (4, 0, 0, 0) ≤ hNorm (hSub (2, 2, 2, 2) (hMul q (4, 0, 0, 0))) := by
  intro q hq
  obtain ⟨t0, t1, t2, t3, rfl⟩ := lipP q hq
  rw [mulTwo]
  have e : hNorm (hSub (2, 2, 2, 2) (t0*4 - t1*0 - t2*0 - t3*0, t0*0 + t1*4 + t2*0 - t3*0,
      t0*0 - t1*0 + t2*4 + t3*0, t0*0 + t1*0 - t2*0 + t3*4)) =
      (1 - 2*t0)^2 + (1 - 2*t1)^2 + (1 - 2*t2)^2 + (1 - 2*t3)^2 := by
    simp only [hSub, hNorm]; apply Int.ediv_eq_of_eq_mul_left (by norm_num); ring
  rw [e]
  have h4 : hNorm (4, 0, 0, 0) = 4 := by simp [hNorm]
  rw [h4]
  have k : ∀ t : ℤ, 1 ≤ (1 - 2*t)^2 := fun t => by
    rcases le_or_gt t 0 with h | h
    · nlinarith
    · have : 1 ≤ t := h
      nlinarith
  linarith [k t0, k t1, k t2, k t3]

lemma small (t : ℤ) (h : t * t ≤ 2) : -1 ≤ t ∧ t ≤ 1 := by
  constructor <;> nlinarith

lemma part3b : (let I_lip (x : ℤ × ℤ × ℤ × ℤ) : Prop :=
        ∃ a b, isLipschitz a ∧ isLipschitz b ∧
          x = hAdd (hMul a (4, 0, 0, 0)) (hMul b (2, 2, 2, 2))
      ¬ ∃ d, I_lip d ∧
        (∃ q1, isLipschitz q1 ∧ (4, 0, 0, 0) = hMul q1 d) ∧
        (∃ q2, isLipschitz q2 ∧ (2, 2, 2, 2) = hMul q2 d)) := by
  dsimp only
  rintro ⟨d, ⟨a, b, ha, hb, rfl⟩, ⟨q1, hq1, h1⟩, ⟨q2, hq2, h2⟩⟩
  obtain ⟨a0, a1, a2, a3, rfl⟩ := lipP a ha
  obtain ⟨b0, b1, b2, b3, rfl⟩ := lipP b hb
  obtain ⟨x0, x1, x2, x3, rfl⟩ := lipP q1 hq1
  obtain ⟨y0, y1, y2, y3, rfl⟩ := lipP q2 hq2
  simp only [mulTwo, hAdd, Prod.mk.injEq] at h1 h2
  obtain ⟨D0, hD0⟩ : ∃ D, D = 2*a0 + b0 - b1 - b2 - b3 := ⟨_, rfl⟩
  obtain ⟨D1, hD1⟩ : ∃ D, D = 2*a1 + b0 + b1 + b2 - b3 := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D, D = 2*a2 + b0 - b1 + b2 + b3 := ⟨_, rfl⟩
  obtain ⟨D3, hD3⟩ : ∃ D, D = 2*a3 + b0 + b1 - b2 + b3 := ⟨_, rfl⟩
  have p1 : D1 % 2 = D0 % 2 := by omega
  have p2 : D2 % 2 = D0 % 2 := by omega
  have p3 : D3 % 2 = D0 % 2 := by omega
  have E0 : 2 * (x0*D0 - x1*D1 - x2*D2 - x3*D3) = 4 := by
    rw [hD0, hD1, hD2, hD3]; linear_combination -h1.1
  have E1 : 2 * (x0*D1 + x1*D0 + x2*D3 - x3*D2) = 0 := by
    rw [hD0, hD1, hD2, hD3]; linear_combination -h1.2.1
  have E2 : 2 * (x0*D2 - x1*D3 + x2*D0 + x3*D1) = 0 := by
    rw [hD0, hD1, hD2, hD3]; linear_combination -h1.2.2.1
  have E3 : 2 * (x0*D3 + x1*D2 - x2*D1 + x3*D0) = 0 := by
    rw [hD0, hD1, hD2, hD3]; linear_combination -h1.2.2.2
  have G0' : 2 * (y0*D0 - y1*D1 - y2*D2 - y3*D3) = 2 := by
    rw [hD0, hD1, hD2, hD3]; linear_combination -h2.1
  have F0 : x0*D0 - x1*D1 - x2*D2 - x3*D3 = 2 := by omega
  have F1 : x0*D1 + x1*D0 + x2*D3 - x3*D2 = 0 := by omega
  have F2 : x0*D2 - x1*D3 + x2*D0 + x3*D1 = 0 := by omega
  have F3 : x0*D3 + x1*D2 - x2*D1 + x3*D0 = 0 := by omega
  have G0 : y0*D0 - y1*D1 - y2*D2 - y3*D3 = 1 := by omega
  clear hD0 hD1 hD2 hD3 h1 h2 E0 E1 E2 E3 G0'
  have hXS : (x0*x0 + x1*x1 + x2*x2 + x3*x3) * (D0*D0 + D1*D1 + D2*D2 + D3*D3) = 4 := by
    have e : (x0*x0 + x1*x1 + x2*x2 + x3*x3) * (D0*D0 + D1*D1 + D2*D2 + D3*D3) =
        (x0*D0 - x1*D1 - x2*D2 - x3*D3)^2 + (x0*D1 + x1*D0 + x2*D3 - x3*D2)^2 +
        (x0*D2 - x1*D3 + x2*D0 + x3*D1)^2 + (x0*D3 + x1*D2 - x2*D1 + x3*D0)^2 := by ring
    rw [e, F0, F1, F2, F3]; norm_num
  have hX0 : 0 ≤ x0*x0 + x1*x1 + x2*x2 + x3*x3 := by
    nlinarith [mul_self_nonneg x0, mul_self_nonneg x1, mul_self_nonneg x2, mul_self_nonneg x3]
  have hS0 : 0 ≤ D0*D0 + D1*D1 + D2*D2 + D3*D3 := by
    nlinarith [mul_self_nonneg D0, mul_self_nonneg D1, mul_self_nonneg D2, mul_self_nonneg D3]
  rcases (show x0*x0 + x1*x1 + x2*x2 + x3*x3 = 0 ∨ 1 ≤ x0*x0 + x1*x1 + x2*x2 + x3*x3 by omega)
    with hX | hX
  · rw [hX] at hXS; simp at hXS
  have hS4 : D0*D0 + D1*D1 + D2*D2 + D3*D3 ≤ 4 := by nlinarith
  rcases (show D0*D0 + D1*D1 + D2*D2 + D3*D3 ≤ 2 ∨ D0*D0 + D1*D1 + D2*D2 + D3*D3 = 3 ∨
      D0*D0 + D1*D1 + D2*D2 + D3*D3 = 4 by omega) with hS | hS | hS
  · have hS1 : 1 ≤ D0*D0 + D1*D1 + D2*D2 + D3*D3 := by
      rcases (show D0*D0 + D1*D1 + D2*D2 + D3*D3 = 0 ∨ 1 ≤ D0*D0 + D1*D1 + D2*D2 + D3*D3 by
        omega) with h | h
      · rw [h] at hXS; simp at hXS
      · exact h
    have b0 := small D0 (by linarith [mul_self_nonneg D1, mul_self_nonneg D2, mul_self_nonneg D3])
    have b1 := small D1 (by linarith [mul_self_nonneg D0, mul_self_nonneg D2, mul_self_nonneg D3])
    have b2 := small D2 (by linarith [mul_self_nonneg D1, mul_self_nonneg D0, mul_self_nonneg D3])
    have b3 := small D3 (by linarith [mul_self_nonneg D1, mul_self_nonneg D2, mul_self_nonneg D0])
    obtain ⟨b0l, b0u⟩ := b0
    obtain ⟨b1l, b1u⟩ := b1
    obtain ⟨b2l, b2u⟩ := b2
    obtain ⟨b3l, b3u⟩ := b3
    clear hXS F0 F1 F2 F3 G0 hS4 hS0
    interval_cases D0 <;> interval_cases D1 <;> interval_cases D2 <;> interval_cases D3 <;> omega
  · rw [hS] at hXS; omega
  · rw [hS] at hXS
    have hX1 : x0*x0 + x1*x1 + x2*x2 + x3*x3 = 1 := by omega
    have K0 : (x0*x0 + x1*x1 + x2*x2 + x3*x3) * D0 = 2 * x0 := by
      linear_combination x0 * F0 + x1 * F1 + x2 * F2 + x3 * F3
    have K1 : (x0*x0 + x1*x1 + x2*x2 + x3*x3) * D1 = -2 * x1 := by
      linear_combination x0 * F1 - x1 * F0 - x2 * F3 + x3 * F2
    have K2 : (x0*x0 + x1*x1 + x2*x2 + x3*x3) * D2 = -2 * x2 := by
      linear_combination x0 * F2 + x1 * F3 - x2 * F0 - x3 * F1
    have K3 : (x0*x0 + x1*x1 + x2*x2 + x3*x3) * D3 = -2 * x3 := by
      linear_combination x0 * F3 - x1 * F2 + x2 * F1 - x3 * F0
    rw [hX1, one_mul] at K0 K1 K2 K3
    subst K0 K1 K2 K3
    have : 2 * (y0*x0 + y1*x1 + y2*x2 + y3*x3) = 1 := by linear_combination G0
    omega

end OMA.P_mo_314812

theorem OMA.solution : type_of% @OMA.S_mo_314812.main := by
  refine ⟨OMA.P_mo_314812.part1, ⟨fun p q hp hq => OMA.P_mo_314812.mulH p q hp hq,
    OMA.P_mo_314812.normpos, OMA.P_mo_314812.euclid, OMA.P_mo_314812.principal⟩,
    OMA.P_mo_314812.part3a, OMA.P_mo_314812.part3b, ⟨⟨rfl, rfl, rfl⟩, by decide⟩⟩
