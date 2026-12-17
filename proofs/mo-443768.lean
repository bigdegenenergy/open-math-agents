import OMAStatements.S_mo_443768
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_443768

namespace OMA.P_mo_443768

open Classical

variable {K : Type} [Field K]

theorem sq_ne {a b : K} (h : a ≠ 0 ∨ b ≠ 0) : a * a ≠ 0 ∨ b * b ≠ 0 ∨ a * b ≠ 0 :=
  h.elim (fun ha => Or.inl (mul_self_ne_zero.mpr ha))
    (fun hb => Or.inr (Or.inl (mul_self_ne_zero.mpr hb)))

theorem aux {a b c' u1 u2 u3 : K} (hu : u1 ≠ 0) (hp : a ≠ 0 ∨ b ≠ 0 ∨ c' ≠ 0)
    (f2 : a * u2 = b * u1) (f3 : a * u3 = c' * u1) :
    ∃ c : K, c ≠ 0 ∧ a = c * u1 ∧ b = c * u2 ∧ c' = c * u3 := by
  have ha : a ≠ 0 := by
    intro ha
    subst ha
    have hb : b = 0 := by
      have : b * u1 = 0 := by rw [← f2, zero_mul]
      exact (mul_eq_zero.mp this).resolve_right hu
    have hc : c' = 0 := by
      have : c' * u1 = 0 := by rw [← f3, zero_mul]
      exact (mul_eq_zero.mp this).resolve_right hu
    rcases hp with h | h | h
    · exact h rfl
    · exact h hb
    · exact h hc
  refine ⟨a / u1, div_ne_zero ha hu, ?_, ?_, ?_⟩
  · field_simp
  · rw [div_mul_eq_mul_div, eq_div_iff hu]; exact f2.symm
  · rw [div_mul_eq_mul_div, eq_div_iff hu]; exact f3.symm

theorem prop_line {x y z v1 v2 v3 : K} (hp : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hv : v1 ≠ 0 ∨ v2 ≠ 0 ∨ v3 ≠ 0)
    (e1 : x * v2 = y * v1) (e2 : x * v3 = z * v1) (e3 : y * v3 = z * v2) :
    ∃ c : K, c ≠ 0 ∧ x = c * v1 ∧ y = c * v2 ∧ z = c * v3 := by
  rcases hv with h | h | h
  · exact aux h hp e1 e2
  · obtain ⟨c, hc, h1, h2, h3⟩ := aux (a := y) (b := x) (c' := z) (u2 := v1) (u3 := v3) h
      (hp.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))
      e1.symm e3
    exact ⟨c, hc, h2, h1, h3⟩
  · obtain ⟨c, hc, h1, h2, h3⟩ := aux (a := z) (b := x) (c' := y) (u2 := v1) (u3 := v2) h
      (hp.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim (fun h => Or.inr (Or.inr h)) Or.inl))
      e2.symm e3.symm
    exact ⟨c, hc, h2, h3, h1⟩

theorem on_cone {x y z v1 v2 v3 : K} (hv : v1 ≠ 0 ∨ v2 ≠ 0 ∨ v3 ≠ 0)
    (e1 : x * v2 = y * v1) (e2 : x * v3 = z * v1) (e3 : y * v3 = z * v2)
    (e4 : v1 * v2 = v3 * v3) : x * y = z * z := by
  by_cases hp : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0
  · obtain ⟨c, -, rfl, rfl, rfl⟩ := prop_line hp hv e1 e2 e3
    linear_combination c * c * e4
  · simp only [ne_eq, not_or, not_not] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    ring

theorem one_ne' (t : K) : (1:K) ≠ 0 ∨ t * t ≠ 0 ∨ t ≠ 0 := Or.inl one_ne_zero
theorem one_ne'' (s : K) : s * s ≠ 0 ∨ (1:K) ≠ 0 ∨ s ≠ 0 := Or.inr (Or.inl one_ne_zero)

noncomputable def chartL (x t : K) : StrictTransform K :=
  ⟨((x, x * t * t, x * t), Quot.mk p2Rel ⟨(1, t * t, t), one_ne' t⟩),
    ⟨⟨(1, t * t, t), one_ne' t⟩, rfl, by dsimp only; ring, by dsimp only; ring,
      by dsimp only; ring, by dsimp only; ring⟩⟩

noncomputable def chartR (y s : K) : StrictTransform K :=
  ⟨((y * s * s, y, y * s), Quot.mk p2Rel ⟨(s * s, 1, s), one_ne'' s⟩),
    ⟨⟨(s * s, 1, s), one_ne'' s⟩, rfl, by dsimp only; ring, by dsimp only; ring,
      by dsimp only; ring, by dsimp only; ring⟩⟩

noncomputable def fromF : (K × K) ⊕ (K × K) → StrictTransform K :=
  Sum.elim (fun p => chartL p.1 p.2) (fun p => chartR p.1 p.2)

noncomputable def fromB : O_P1_neg2 K → StrictTransform K :=
  Quot.lift fromF (by
    rintro u v ⟨x, t, ht, rfl, rfl⟩
    apply Subtype.ext
    change ((x, x * t * t, x * t), Quot.mk p2Rel ⟨(1, t * t, t), one_ne' t⟩) =
      ((t * t * x * t⁻¹ * t⁻¹, t * t * x, t * t * x * t⁻¹),
        Quot.mk p2Rel ⟨(t⁻¹ * t⁻¹, 1, t⁻¹), one_ne'' t⁻¹⟩)
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
    · show x = t * t * x * t⁻¹ * t⁻¹
      field_simp
    · show x * t * t = t * t * x
      ring
    · show x * t = t * t * x * t⁻¹
      field_simp
    · apply Quot.sound
      refine ⟨t * t, mul_self_ne_zero.mpr ht, ?_, ?_, ?_⟩
      · show (1:K) = t * t * (t⁻¹ * t⁻¹)
        field_simp
      · show t * t = t * t * 1
        ring
      · show t = t * t * t⁻¹
        field_simp)

noncomputable def toG (pt : K × K × K) (v : { w : K × K × K // w.1 ≠ 0 ∨ w.2.1 ≠ 0 ∨ w.2.2 ≠ 0 }) :
    O_P1_neg2 K :=
  if v.1.1 = 0 then Quot.mk _ (Sum.inr (pt.2.1, v.1.2.2 / v.1.2.1))
  else Quot.mk _ (Sum.inl (pt.1, v.1.2.2 / v.1.1))

theorem toWD (pt : K × K × K) :
    ∀ u v, p2Rel u v → toG pt u = toG pt v := by
  rintro u v ⟨c, hc, h1, h2, h3⟩
  simp only [toG, h1, h2, h3, mul_div_mul_left _ _ hc, mul_eq_zero, hc, false_or]

noncomputable def toB (p : StrictTransform K) : O_P1_neg2 K :=
  Quot.lift (toG p.1.1) (toWD p.1.1) p.1.2

theorem left_inv (z : O_P1_neg2 K) : toB (fromB z) = z := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep z
  rcases a with ⟨x, t⟩ | ⟨y, s⟩
  · change toG (x, x * t * t, x * t) ⟨(1, t * t, t), one_ne' t⟩ = _
    simp only [toG, one_ne_zero, if_false, div_one]
  · change toG (y * s * s, y, y * s) ⟨(s * s, 1, s), one_ne'' s⟩ = _
    by_cases hs : s = 0
    · subst hs
      simp [toG]
    · have hss : s * s ≠ 0 := mul_self_ne_zero.mpr hs
      simp only [toG, hss, if_false]
      apply Quot.sound
      refine ⟨y * s * s, s / (s * s), div_ne_zero hs hss, rfl, ?_⟩
      simp only [Sum.inr.injEq, Prod.mk.injEq]
      constructor
      · field_simp
      · field_simp

theorem right_inv (p : StrictTransform K) : fromB (toB p) = p := by
  obtain ⟨⟨⟨x, y, z⟩, q⟩, hpr⟩ := p
  obtain ⟨⟨⟨v1, v2, v3⟩, hv⟩, hq, e1, e2, e3, e4⟩ := hpr
  dsimp only at hq e1 e2 e3 e4
  subst hq
  change fromB (toG (x, y, z) ⟨(v1, v2, v3), hv⟩) = _
  by_cases h1 : v1 = 0
  · subst h1
    have h3 : v3 = 0 := mul_self_eq_zero.mp (by rw [← e4, zero_mul])
    subst h3
    have h2 : v2 ≠ 0 := by
      rcases hv with h | h | h
      · exact absurd rfl h
      · exact h
      · exact absurd rfl h
    have hx : x = 0 := by
      have : x * v2 = 0 := by rw [e1, mul_zero]
      exact (mul_eq_zero.mp this).resolve_right h2
    have hz : z = 0 := by
      have : z * v2 = 0 := by rw [← e3, mul_zero]
      exact (mul_eq_zero.mp this).resolve_right h2
    subst hx hz
    simp only [toG, if_true, zero_div]
    change chartR y 0 = _
    apply Subtype.ext
    simp only [chartR, Prod.mk.injEq, mul_zero, zero_mul, true_and]
    exact (Quot.sound ⟨v2, h2, by simp, by simp, by simp⟩).symm
  · simp only [toG, h1, if_false]
    change chartL x (v3 / v1) = _
    apply Subtype.ext
    simp only [chartL, Prod.mk.injEq, true_and]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [show x * (v3 / v1) * (v3 / v1) = x * v3 * v3 / (v1 * v1) by ring,
        div_eq_iff (mul_ne_zero h1 h1)]
      linear_combination v1 * e1 - x * e4
    · rw [show x * (v3 / v1) = x * v3 / v1 by ring, div_eq_iff h1]
      linear_combination e2
    · refine (Quot.sound ⟨v1, h1, ?_, ?_, ?_⟩).symm
      · show v1 = v1 * 1
        ring
      · show v2 = v1 * (v3 / v1 * (v3 / v1))
        rw [show v1 * (v3 / v1 * (v3 / v1)) = v3 * v3 / v1 by field_simp, eq_div_iff h1]
        linear_combination e4
      · show v3 = v1 * (v3 / v1)
        field_simp

theorem zs (z : O_P1_neg2 K) : IsZeroSection z ↔ (fromB z).1.1 = (0, 0, 0) := by
  constructor
  · rintro (⟨t, rfl⟩ | ⟨s, rfl⟩)
    · show ((0:K), 0 * t * t, 0 * t) = (0, 0, 0)
      simp
    · show ((0:K) * s * s, 0, 0 * s) = (0, 0, 0)
      simp
  · obtain ⟨a, rfl⟩ := Quot.exists_rep z
    rcases a with ⟨x, t⟩ | ⟨y, s⟩
    · intro h
      change ((x, x * t * t, x * t) : K × K × K) = (0, 0, 0) at h
      simp only [Prod.mk.injEq] at h
      left
      exact ⟨t, by rw [h.1]⟩
    · intro h
      change ((y * s * s, y, y * s) : K × K × K) = (0, 0, 0) at h
      simp only [Prod.mk.injEq] at h
      right
      exact ⟨s, by rw [h.2.1]⟩

noncomputable def fromP1G (u : { p : K × K // p.1 ≠ 0 ∨ p.2 ≠ 0 }) :
    { p : StrictTransform K // p.1.1 = (0, 0, 0) } :=
  ⟨⟨((0, 0, 0), Quot.mk p2Rel ⟨(u.1.1 * u.1.1, u.1.2 * u.1.2, u.1.1 * u.1.2), sq_ne u.2⟩),
    ⟨⟨(u.1.1 * u.1.1, u.1.2 * u.1.2, u.1.1 * u.1.2), sq_ne u.2⟩, rfl,
      by dsimp only; ring, by dsimp only; ring, by dsimp only; ring, by dsimp only; ring⟩⟩, rfl⟩

noncomputable def fromP1 : P1 K → { p : StrictTransform K // p.1.1 = (0, 0, 0) } :=
  Quot.lift fromP1G (by
    rintro u v ⟨c, hc, h1, h2⟩
    apply Subtype.ext
    apply Subtype.ext
    simp only [fromP1G, Prod.mk.injEq, true_and]
    apply Quot.sound
    refine ⟨c * c, mul_self_ne_zero.mpr hc, ?_, ?_, ?_⟩
    · show u.1.1 * u.1.1 = c * c * (v.1.1 * v.1.1)
      rw [h1]; ring
    · show u.1.2 * u.1.2 = c * c * (v.1.2 * v.1.2)
      rw [h2]; ring
    · show u.1.1 * u.1.2 = c * c * (v.1.1 * v.1.2)
      rw [h1, h2]; ring)

theorem nz2 {v : K × K × K} (hv : v.1 ≠ 0 ∨ v.2.1 ≠ 0 ∨ v.2.2 ≠ 0) (h : v.2.1 = 0) :
    v.1 ≠ 0 ∨ v.2.2 ≠ 0 :=
  hv.elim Or.inl (fun h' => h'.elim (fun h2 => absurd h h2) Or.inr)

noncomputable def toP1G (v : { w : K × K × K // w.1 ≠ 0 ∨ w.2.1 ≠ 0 ∨ w.2.2 ≠ 0 }) : P1 K :=
  if h : v.1.2.1 = 0 then Quot.mk _ ⟨(v.1.1, v.1.2.2), nz2 v.2 h⟩
  else Quot.mk _ ⟨(v.1.2.2, v.1.2.1), Or.inr h⟩

theorem toP1WD : ∀ u v : { w : K × K × K // w.1 ≠ 0 ∨ w.2.1 ≠ 0 ∨ w.2.2 ≠ 0 },
    p2Rel u v → toP1G u = toP1G v := by
  rintro u v ⟨c, hc, h1, h2, h3⟩
  unfold toP1G
  by_cases hv : v.1.2.1 = 0
  · have hu : u.1.2.1 = 0 := by rw [h2, hv, mul_zero]
    rw [dif_pos hu, dif_pos hv]
    exact Quot.sound ⟨c, hc, h1, h3⟩
  · have hu : u.1.2.1 ≠ 0 := by rw [h2]; exact mul_ne_zero hc hv
    rw [dif_neg hu, dif_neg hv]
    exact Quot.sound ⟨c, hc, h3, h2⟩

noncomputable def toP1 (e : { p : StrictTransform K // p.1.1 = (0, 0, 0) }) : P1 K :=
  Quot.lift toP1G toP1WD e.1.1.2

theorem p1_left (u : P1 K) : toP1 (fromP1 u) = u := by
  obtain ⟨⟨⟨a, b⟩, h⟩, rfl⟩ := Quot.exists_rep u
  change toP1G ⟨(a * a, b * b, a * b), sq_ne h⟩ = _
  unfold toP1G
  by_cases hb : b = 0
  · have hbb : b * b = 0 := by rw [hb, mul_zero]
    have ha : a ≠ 0 := by
      rcases h with h | h
      · exact h
      · exact absurd hb h
    rw [dif_pos hbb]
    exact Quot.sound ⟨a, ha, rfl, rfl⟩
  · have hbb : b * b ≠ 0 := mul_self_ne_zero.mpr hb
    rw [dif_neg hbb]
    exact Quot.sound ⟨b, hb, mul_comm a b, rfl⟩

theorem p1_right (e : { p : StrictTransform K // p.1.1 = (0, 0, 0) }) : fromP1 (toP1 e) = e := by
  obtain ⟨⟨⟨pt, q⟩, hpr⟩, hpt⟩ := e
  dsimp only at hpt
  subst hpt
  obtain ⟨⟨⟨v1, v2, v3⟩, hv⟩, hq, e1, e2, e3, e4⟩ := hpr
  dsimp only at hq e4
  subst hq
  change fromP1 (toP1G ⟨(v1, v2, v3), hv⟩) = _
  unfold toP1G
  by_cases h2 : v2 = 0
  · subst h2
    have h3 : v3 = 0 := mul_self_eq_zero.mp (by rw [← e4, mul_zero])
    subst h3
    have h1 : v1 ≠ 0 := by
      rcases hv with h | h | h
      · exact h
      · exact absurd rfl h
      · exact absurd rfl h
    rw [dif_pos rfl]
    apply Subtype.ext
    apply Subtype.ext
    change ((0, 0, 0), Quot.mk p2Rel ⟨(v1 * v1, 0 * 0, v1 * 0), _⟩) = ((0, 0, 0), _)
    simp only [Prod.mk.injEq, true_and]
    exact Quot.sound ⟨v1, h1, rfl, by simp, by simp⟩
  · rw [dif_neg h2]
    apply Subtype.ext
    apply Subtype.ext
    change ((0, 0, 0), Quot.mk p2Rel ⟨(v3 * v3, v2 * v2, v3 * v2), _⟩) = ((0, 0, 0), _)
    simp only [Prod.mk.injEq, true_and]
    refine Quot.sound ⟨v2, h2, ?_, rfl, mul_comm v3 v2⟩
    show v3 * v3 = v2 * v1
    rw [← e4, mul_comm]

theorem nzq (q : { q : ConeA1 K // q ≠ coneOrigin K }) :
    q.1.1.1 ≠ 0 ∨ q.1.1.2.1 ≠ 0 ∨ q.1.1.2.2 ≠ 0 := by
  obtain ⟨⟨⟨x, y, z⟩, hq⟩, hne⟩ := q
  by_contra hc
  simp only [ne_eq, not_or, not_not] at hc
  obtain ⟨rfl, rfl, rfl⟩ := hc
  exact hne rfl

noncomputable def liftQ (q : { q : ConeA1 K // q ≠ coneOrigin K }) : StrictTransform K :=
  ⟨(q.1.1, Quot.mk p2Rel ⟨q.1.1, nzq q⟩),
    ⟨⟨q.1.1, nzq q⟩, rfl, mul_comm _ _, mul_comm _ _, mul_comm _ _, q.1.2⟩⟩

theorem liftQ_uniq (p : StrictTransform K) (hp : p.1.1 ≠ (0, 0, 0))
    (q : { q : ConeA1 K // q ≠ coneOrigin K }) (hq : q.1.1 = p.1.1) : liftQ q = p := by
  obtain ⟨⟨⟨x, y, z⟩, Q⟩, hpr⟩ := p
  dsimp only at hp hq
  obtain ⟨⟨⟨v1, v2, v3⟩, hv⟩, hQ, e1, e2, e3, e4⟩ := hpr
  dsimp only at hQ e1 e2 e3
  subst hQ
  obtain ⟨⟨pt, hpt⟩, hne⟩ := q
  dsimp only at hq
  subst hq
  have hp' : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
    by_contra hc
    simp only [ne_eq, not_or, not_not] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    exact hp rfl
  obtain ⟨c, hc, h1, h2, h3⟩ := prop_line hp' hv e1 e2 e3
  apply Subtype.ext
  change ((x, y, z), Quot.mk p2Rel ⟨(x, y, z), _⟩) = ((x, y, z), _)
  simp only [Prod.mk.injEq, true_and]
  exact Quot.sound ⟨c, hc, h1, h2, h3⟩

end OMA.P_mo_443768

open OMA.P_mo_443768 in
theorem OMA.solution : type_of% @OMA.S_mo_443768.main := by
  intro K _
  refine ⟨?_, ?_, ⟨toB, fromB, right_inv, left_inv, ?_, ?_, ?_⟩,
    ⟨toP1, fromP1, p1_right, p1_left, ?_⟩, ⟨liftQ, ?_, ?_⟩, ?_, ?_⟩
  · intro p
    constructor
    · obtain ⟨⟨x, y, z⟩, hp⟩ := p
      rintro ⟨hy, hx, -⟩
      dsimp only at hx hy hp
      subst hx hy
      have hz : z = 0 := mul_self_eq_zero.mp (by rw [← hp, mul_zero])
      subst hz
      rfl
    · rintro rfl
      refine ⟨rfl, rfl, ?_⟩
      show -(2 * (0:K)) = 0
      rw [mul_zero, neg_zero]
  · rintro ⟨⟨⟨x, y, z⟩, q⟩, ⟨⟨v1, v2, v3⟩, hv⟩, -, e1, e2, e3, e4⟩
    exact on_cone hv e1 e2 e3 e4
  · intro x t
    rfl
  · intro y s
    rfl
  · intro p
    rw [zs, right_inv]
  · intro a b h
    exact ⟨sq_ne h, rfl⟩
  · intro q
    rfl
  · intro p hp q hq
    exact liftQ_uniq p hp q hq
  · intro t ht
    field_simp
  · intro a b h
    refine ⟨sq_ne h, fun lam => ⟨⟨(a * a, b * b, a * b), sq_ne h⟩, rfl, ?_, ?_, ?_, ?_⟩⟩ <;>
      dsimp only <;> ring
