import OMAStatements.S_mo_292671
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.RelClasses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_292671

namespace OMA.P_mo_292671

noncomputable abbrev fieldOf (F : OrderedField) : Field F.carrier := by
  classical
  letI : Zero F.carrier := ⟨F.zero⟩
  letI : One F.carrier := ⟨F.one⟩
  letI : Add F.carrier := ⟨F.add⟩
  letI : Mul F.carrier := ⟨F.mul⟩
  letI : Neg F.carrier := ⟨F.neg⟩
  letI : Inv F.carrier := ⟨fun a => if a = F.zero then F.zero else F.inv a⟩
  exact Field.ofMinimalAxioms F.carrier F.add_assoc F.zero_add
    F.add_left_neg F.mul_assoc F.mul_comm F.one_mul
    (fun a h => by
      change F.mul a (if a = F.zero then F.zero else F.inv a) = F.one
      have hK : a ≠ F.zero := h
      rw [if_neg hK]
      exact F.mul_inv_cancel hK)
    (by change (if F.zero = F.zero then F.zero else F.inv F.zero) = F.zero; rw [if_pos rfl])
    F.left_distrib ⟨F.zero, F.one, F.one_ne_zero.symm⟩

noncomputable abbrev orderOf (F : OrderedField) : LinearOrder F.carrier := by
  classical
  letI : IsStrictTotalOrder F.carrier F.lt :=
    { irrefl := F.lt_irrefl
      trans := fun _ _ _ => F.lt_trans
      trichotomous := fun a b hab hba =>
        (F.lt_trichotomy a b).resolve_left hab |>.resolve_right hba }
  exact linearOrderOfSTO F.lt

lemma lt_iff (F : OrderedField) (a b : F.carrier) :
    @LT.lt F.carrier (orderOf F).toLT a b ↔ F.lt a b := Iff.rfl

lemma le_iff (F : OrderedField) (a b : F.carrier) :
    @LE.le F.carrier (orderOf F).toLE a b ↔ leF F a b := by
  let := orderOf F
  exact le_iff_lt_or_eq

theorem orderedOf (F : OrderedField) :
    @IsStrictOrderedRing F.carrier (fieldOf F).toSemiring (orderOf F).toPartialOrder := by
  let := fieldOf F
  let := orderOf F
  have h_add_left : ∀ a b c : F.carrier, a < b → c + a < c + b := fun a b c h =>
    (lt_iff F _ _).mpr (F.add_lt_add_left ((lt_iff F a b).mp h) c)
  have h_le_iff : ∀ a b : F.carrier, a ≤ b ↔ a < b ∨ a = b := fun a b =>
    (le_iff F a b).trans (by simp [leF, lt_iff])
  exact
    { zero_le_one := (le_iff F _ _).mpr (Or.inl F.zero_lt_one)
      add_le_add_right := fun a b h c => by
        rcases (h_le_iff a b).mp h with hlt | rfl
        · exact le_of_lt (h_add_left a b c hlt)
        · exact le_rfl
      add_le_add_left := fun a b h c => by
        rw [add_comm a c, add_comm b c]
        rcases (h_le_iff a b).mp h with hlt | rfl
        · exact le_of_lt (h_add_left a b c hlt)
        · exact le_rfl
      le_of_add_le_add_left := fun a b c h => by
        by_contra hn
        have hcb : c < b := lt_of_not_ge hn
        have hlt : a + c < a + b := h_add_left c b a hcb
        exact (not_le_of_gt hlt) h
      mul_lt_mul_of_pos_left := fun a ha b c h => by
        have h0cb : 0 < c - b := by
          have h1 := h_add_left b c (-b) h
          have h2 : -b + b = 0 := F.add_left_neg b
          have h3 : -b + c = c - b := by rw [add_comm]; rfl
          rwa [h2, h3] at h1
        have hpos : 0 < a * (c - b) :=
          (lt_iff F _ _).mpr (F.mul_pos ((lt_iff F _ _).mp ha) ((lt_iff F _ _).mp h0cb))
        have h4 : a * b + 0 < a * b + a * (c - b) := h_add_left 0 (a * (c - b)) (a * b) hpos
        have h5 : a * b + 0 = a * b := by ring
        have h6 : a * b + a * (c - b) = a * c := by ring
        rwa [h5, h6] at h4
      mul_lt_mul_of_pos_right := fun a ha b c h => by
        rw [mul_comm b a, mul_comm c a]
        have h0cb : 0 < c - b := by
          have h1 := h_add_left b c (-b) h
          have h2 : -b + b = 0 := F.add_left_neg b
          have h3 : -b + c = c - b := by rw [add_comm]; rfl
          rwa [h2, h3] at h1
        have hpos : 0 < a * (c - b) :=
          (lt_iff F _ _).mpr (F.mul_pos ((lt_iff F _ _).mp ha) ((lt_iff F _ _).mp h0cb))
        have h4 : a * b + 0 < a * b + a * (c - b) := h_add_left 0 (a * (c - b)) (a * b) hpos
        have h5 : a * b + 0 = a * b := by ring
        have h6 : a * b + a * (c - b) = a * c := by ring
        rwa [h5, h6] at h4 }

section FieldHelpers

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

lemma sq_add_sq_eq_zero {x y : F} : x * x + y * y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hx : 0 ≤ x * x := mul_self_nonneg x
    have hy : 0 ≤ y * y := mul_self_nonneg y
    have hx0 : x * x = 0 := by linarith
    have hy0 : y * y = 0 := by linarith
    exact ⟨mul_self_eq_zero.mp hx0, mul_self_eq_zero.mp hy0⟩
  · rintro ⟨rfl, rfl⟩; ring

lemma cauchy_schwarz_2d (a b c d : F) :
    (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d) := by
  have h : 0 ≤ (a * d - b * c) * (a * d - b * c) := mul_self_nonneg _
  linarith [show (a * a + b * b) * (c * c + d * d) - (a * c + b * d) * (a * c + b * d) =
    (a * d - b * c) * (a * d - b * c) by ring]

lemma abs_le_of_sq_le_sq {x y : F} (hy : 0 ≤ y) (h : x * x ≤ y * y) : -y ≤ x ∧ x ≤ y := by
  constructor
  · by_contra hx
    have h1 : x < -y := lt_of_not_ge hx
    have h2 : (-y - x) * (y - x) > 0 := mul_pos (by linarith) (by linarith)
    linarith [show (-y - x) * (y - x) = x * x - y * y by ring]
  · by_contra hx
    have h1 : y < x := lt_of_not_ge hx
    have h2 : (x - y) * (x + y) > 0 := mul_pos (by linarith) (by linarith)
    linarith [show (x - y) * (x + y) = x * x - y * y by ring]

lemma abs_lt_of_sq_lt_sq {x y : F} (hy : 0 < y) (h : x * x < y * y) : -y < x ∧ x < y := by
  constructor
  · by_contra hx
    have h1 : x ≤ -y := le_of_not_gt hx
    have h2 : 0 ≤ (-y - x) * (y - x) := mul_nonneg (by linarith) (by linarith)
    linarith [show (-y - x) * (y - x) = x * x - y * y by ring]
  · by_contra hx
    have h1 : y ≤ x := le_of_not_gt hx
    have h2 : 0 ≤ (x - y) * (x + y) := mul_nonneg (by linarith) (by linarith)
    linarith [show (x - y) * (x + y) = x * x - y * y by ring]

lemma exists_min_pos {m : Nat} (P : Fin m → F → Prop)
    (hmono : ∀ i e e', 0 < e' → e' ≤ e → P i e → P i e')
    (hex : ∀ i, ∃ e, 0 < e ∧ P i e) : ∃ e, 0 < e ∧ ∀ i, P i e := by
  induction m with
  | zero => exact ⟨1, zero_lt_one, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨e1, he1, hP1⟩ := ih (fun i => P i.castSucc)
      (fun i e e' => hmono i.castSucc e e') (fun i => hex i.castSucc)
    obtain ⟨e2, he2, hP2⟩ := hex (Fin.last m)
    refine ⟨min e1 e2, lt_min he1 he2, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hmono (Fin.last m) e2 (min e1 e2) (lt_min he1 he2) (min_le_right _ _) hP2
    · exact hmono j.castSucc e1 (min e1 e2) (lt_min he1 he2) (min_le_left _ _) (hP1 j)

end FieldHelpers

lemma subF_eq (F : OrderedField) (a b : F.carrier) :
    @HSub.hSub F.carrier F.carrier F.carrier (@instHSub _ (fieldOf F).toSub) a b = subF F a b := rfl

lemma sqF_eq (F : OrderedField) (a : F.carrier) :
    sqF F a = @HMul.hMul F.carrier F.carrier F.carrier (@instHMul _ (fieldOf F).toMul) a a := rfl

lemma inv_eq (F : OrderedField) {a : F.carrier} (ha : a ≠ F.zero) :
    F.inv a = @Inv.inv F.carrier (fieldOf F).toInv a := by
  classical
  change F.inv a = if a = F.zero then F.zero else F.inv a
  rw [if_neg ha]

lemma four_ne_zero (F : OrderedField) :
    let := fieldOf F
    (4 : F.carrier) ≠ 0 := by
  let := fieldOf F
  let := orderOf F
  let := orderedOf F
  positivity

/-! ### Pillar 1 -/

lemma pillar1 : Pillar1PairwiseTangencyAndC2Partition := by
  intro F c₁ c₂
  let := fieldOf F
  let := orderOf F
  let := orderedOf F
  have hr1 : (0 : F.carrier) < c₁.rad := (lt_iff F _ _).mpr c₁.rad_pos
  have hr2 : (0 : F.carrier) < c₂.rad := (lt_iff F _ _).mpr c₂.rad_pos
  have hSpos : (0 : F.carrier) < c₁.rad + c₂.rad := by linarith
  have hSne : F.add c₁.rad c₂.rad ≠ F.zero := ne_of_gt hSpos
  have hd2_nonneg : (0 : F.carrier) ≤ distSq F c₁.center c₂.center := by
    change 0 ≤ (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx) + (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy)
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hDltS : sqF F (subF F c₁.rad c₂.rad) < sqF F (F.add c₁.rad c₂.rad) := by
    change (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad) < (c₁.rad + c₂.rad) * (c₁.rad + c₂.rad)
    nlinarith
  have hOnPair : ∀ p : Pt2 F, OnCircle c₁ p → OnCircle c₂ p →
      (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad) ≤ distSq F c₁.center c₂.center ∧
      distSq F c₁.center c₂.center ≤ (c₁.rad + c₂.rad) * (c₁.rad + c₂.rad) ∧
      distSq F c₁.center c₂.center =
        c₁.rad * c₁.rad + c₂.rad * c₂.rad -
          2 * ((p.1 - c₁.cx) * (p.1 - c₂.cx) + (p.2 - c₁.cy) * (p.2 - c₂.cy)) := by
    intro p hp1 hp2
    change (p.1 - c₁.cx) * (p.1 - c₁.cx) + (p.2 - c₁.cy) * (p.2 - c₁.cy) = c₁.rad * c₁.rad at hp1
    change (p.1 - c₂.cx) * (p.1 - c₂.cx) + (p.2 - c₂.cy) * (p.2 - c₂.cy) = c₂.rad * c₂.rad at hp2
    set u1 := p.1 - c₁.cx
    set u2 := p.2 - c₁.cy
    set w1 := p.1 - c₂.cx
    set w2 := p.2 - c₂.cy
    have hd_eq : distSq F c₁.center c₂.center =
        c₁.rad * c₁.rad + c₂.rad * c₂.rad - 2 * (u1 * w1 + u2 * w2) := by
      change (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx) + (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy) = _
      have h1 : c₁.cx - c₂.cx = w1 - u1 := by dsimp [u1, w1]; ring
      have h2 : c₁.cy - c₂.cy = w2 - u2 := by dsimp [u2, w2]; ring
      rw [h1, h2]
      linarith [show (w1 - u1) * (w1 - u1) + (w2 - u2) * (w2 - u2) =
        (u1 * u1 + u2 * u2) + (w1 * w1 + w2 * w2) - 2 * (u1 * w1 + u2 * w2) by ring]
    have hcs : (u1 * w1 + u2 * w2) * (u1 * w1 + u2 * w2) ≤ (c₁.rad * c₂.rad) * (c₁.rad * c₂.rad) := by
      have hcs0 := cauchy_schwarz_2d u1 u2 w1 w2
      rw [hp1, hp2] at hcs0
      linarith [show (c₁.rad * c₁.rad) * (c₂.rad * c₂.rad) = (c₁.rad * c₂.rad) * (c₁.rad * c₂.rad) by ring]
    obtain ⟨hlo, hhi⟩ := abs_le_of_sq_le_sq (mul_nonneg hr1.le hr2.le) hcs
    refine ⟨?_, ?_, hd_eq⟩
    · rw [hd_eq]; linarith [show (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad) =
        c₁.rad * c₁.rad + c₂.rad * c₂.rad - 2 * (c₁.rad * c₂.rad) by ring]
    · rw [hd_eq]; linarith [show (c₁.rad + c₂.rad) * (c₁.rad + c₂.rad) =
        c₁.rad * c₁.rad + c₂.rad * c₂.rad + 2 * (c₁.rad * c₂.rad) by ring]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp1 hp2
    obtain ⟨h1, h2, _⟩ := hOnPair p hp1 hp2
    exact ⟨(le_iff F _ _).mp h1, (le_iff F _ _).mp h2⟩
  · intro hExt
    change distSq F c₁.center c₂.center = (c₁.rad + c₂.rad) * (c₁.rad + c₂.rad) at hExt
    have hinv : F.inv (F.add c₁.rad c₂.rad) = (c₁.rad + c₂.rad)⁻¹ := inv_eq F hSne
    have hx1 : (extTanPt c₁ c₂).1 - c₁.cx = (c₁.rad / (c₁.rad + c₂.rad)) * (c₂.cx - c₁.cx) := by
      change F.mul (F.inv (F.add c₁.rad c₂.rad)) (F.add (F.mul c₂.rad c₁.cx) (F.mul c₁.rad c₂.cx)) - c₁.cx = _
      rw [hinv]
      change (c₁.rad + c₂.rad)⁻¹ * (c₂.rad * c₁.cx + c₁.rad * c₂.cx) - c₁.cx = _
      field_simp; ring
    have hy1 : (extTanPt c₁ c₂).2 - c₁.cy = (c₁.rad / (c₁.rad + c₂.rad)) * (c₂.cy - c₁.cy) := by
      change F.mul (F.inv (F.add c₁.rad c₂.rad)) (F.add (F.mul c₂.rad c₁.cy) (F.mul c₁.rad c₂.cy)) - c₁.cy = _
      rw [hinv]
      change (c₁.rad + c₂.rad)⁻¹ * (c₂.rad * c₁.cy + c₁.rad * c₂.cy) - c₁.cy = _
      field_simp; ring
    have hx2 : (extTanPt c₁ c₂).1 - c₂.cx = (c₂.rad / (c₁.rad + c₂.rad)) * (c₁.cx - c₂.cx) := by
      change F.mul (F.inv (F.add c₁.rad c₂.rad)) (F.add (F.mul c₂.rad c₁.cx) (F.mul c₁.rad c₂.cx)) - c₂.cx = _
      rw [hinv]
      change (c₁.rad + c₂.rad)⁻¹ * (c₂.rad * c₁.cx + c₁.rad * c₂.cx) - c₂.cx = _
      field_simp; ring
    have hy2 : (extTanPt c₁ c₂).2 - c₂.cy = (c₂.rad / (c₁.rad + c₂.rad)) * (c₁.cy - c₂.cy) := by
      change F.mul (F.inv (F.add c₁.rad c₂.rad)) (F.add (F.mul c₂.rad c₁.cy) (F.mul c₁.rad c₂.cy)) - c₂.cy = _
      rw [hinv]
      change (c₁.rad + c₂.rad)⁻¹ * (c₂.rad * c₁.cy + c₁.rad * c₂.cy) - c₂.cy = _
      field_simp; ring
    have hc1 : OnCircle c₁ (extTanPt c₁ c₂) := by
      change ((extTanPt c₁ c₂).1 - c₁.cx) * ((extTanPt c₁ c₂).1 - c₁.cx) +
        ((extTanPt c₁ c₂).2 - c₁.cy) * ((extTanPt c₁ c₂).2 - c₁.cy) = c₁.rad * c₁.rad
      rw [hx1, hy1]
      have hd : (c₂.cx - c₁.cx) * (c₂.cx - c₁.cx) + (c₂.cy - c₁.cy) * (c₂.cy - c₁.cy) =
          (c₁.rad + c₂.rad) * (c₁.rad + c₂.rad) := by
        change (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx) + (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy) = _ at hExt
        linarith [show (c₂.cx - c₁.cx) * (c₂.cx - c₁.cx) + (c₂.cy - c₁.cy) * (c₂.cy - c₁.cy) =
          (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx) + (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy) by ring]
      calc (c₁.rad / (c₁.rad + c₂.rad) * (c₂.cx - c₁.cx)) * (c₁.rad / (c₁.rad + c₂.rad) * (c₂.cx - c₁.cx)) +
            (c₁.rad / (c₁.rad + c₂.rad) * (c₂.cy - c₁.cy)) * (c₁.rad / (c₁.rad + c₂.rad) * (c₂.cy - c₁.cy))
          = (c₁.rad / (c₁.rad + c₂.rad)) * (c₁.rad / (c₁.rad + c₂.rad)) *
              ((c₂.cx - c₁.cx) * (c₂.cx - c₁.cx) + (c₂.cy - c₁.cy) * (c₂.cy - c₁.cy)) := by ring
        _ = (c₁.rad / (c₁.rad + c₂.rad)) * (c₁.rad / (c₁.rad + c₂.rad)) *
              ((c₁.rad + c₂.rad) * (c₁.rad + c₂.rad)) := by rw [hd]
        _ = c₁.rad * c₁.rad := by field_simp
    have hc2 : OnCircle c₂ (extTanPt c₁ c₂) := by
      change ((extTanPt c₁ c₂).1 - c₂.cx) * ((extTanPt c₁ c₂).1 - c₂.cx) +
        ((extTanPt c₁ c₂).2 - c₂.cy) * ((extTanPt c₁ c₂).2 - c₂.cy) = c₂.rad * c₂.rad
      rw [hx2, hy2]
      have hd : (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx) + (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy) =
          (c₁.rad + c₂.rad) * (c₁.rad + c₂.rad) := hExt
      calc (c₂.rad / (c₁.rad + c₂.rad) * (c₁.cx - c₂.cx)) * (c₂.rad / (c₁.rad + c₂.rad) * (c₁.cx - c₂.cx)) +
            (c₂.rad / (c₁.rad + c₂.rad) * (c₁.cy - c₂.cy)) * (c₂.rad / (c₁.rad + c₂.rad) * (c₁.cy - c₂.cy))
          = (c₂.rad / (c₁.rad + c₂.rad)) * (c₂.rad / (c₁.rad + c₂.rad)) *
              ((c₁.cx - c₂.cx) * (c₁.cx - c₂.cx) + (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy)) := by ring
        _ = (c₂.rad / (c₁.rad + c₂.rad)) * (c₂.rad / (c₁.rad + c₂.rad)) *
              ((c₁.rad + c₂.rad) * (c₁.rad + c₂.rad)) := by rw [hd]
        _ = c₂.rad * c₂.rad := by field_simp
    refine ⟨hc1, hc2, fun p hp1 hp2 => ?_⟩
    obtain ⟨_, _, hdeq⟩ := hOnPair p hp1 hp2
    have hdot : (p.1 - c₁.cx) * (p.1 - c₂.cx) + (p.2 - c₁.cy) * (p.2 - c₂.cy) = -(c₁.rad * c₂.rad) := by
      linarith
    change (p.1 - c₁.cx) * (p.1 - c₁.cx) + (p.2 - c₁.cy) * (p.2 - c₁.cy) = c₁.rad * c₁.rad at hp1
    change (p.1 - c₂.cx) * (p.1 - c₂.cx) + (p.2 - c₂.cy) * (p.2 - c₂.cy) = c₂.rad * c₂.rad at hp2
    have hsum0 : (c₂.rad * (p.1 - c₁.cx) + c₁.rad * (p.1 - c₂.cx)) *
        (c₂.rad * (p.1 - c₁.cx) + c₁.rad * (p.1 - c₂.cx)) +
        (c₂.rad * (p.2 - c₁.cy) + c₁.rad * (p.2 - c₂.cy)) *
        (c₂.rad * (p.2 - c₁.cy) + c₁.rad * (p.2 - c₂.cy)) = 0 := by
      calc _ = c₂.rad * c₂.rad * ((p.1 - c₁.cx) * (p.1 - c₁.cx) + (p.2 - c₁.cy) * (p.2 - c₁.cy)) +
            c₁.rad * c₁.rad * ((p.1 - c₂.cx) * (p.1 - c₂.cx) + (p.2 - c₂.cy) * (p.2 - c₂.cy)) +
            2 * c₁.rad * c₂.rad * ((p.1 - c₁.cx) * (p.1 - c₂.cx) + (p.2 - c₁.cy) * (p.2 - c₂.cy)) := by ring
        _ = c₂.rad * c₂.rad * (c₁.rad * c₁.rad) + c₁.rad * c₁.rad * (c₂.rad * c₂.rad) +
            2 * c₁.rad * c₂.rad * (-(c₁.rad * c₂.rad)) := by rw [hp1, hp2, hdot]
        _ = 0 := by ring
    obtain ⟨hpx, hpy⟩ :=
      (@sq_add_sq_eq_zero F.carrier (fieldOf F) (orderOf F) (orderedOf F) _ _).mp hsum0
    apply Prod.ext
    · change p.1 = F.mul (F.inv (F.add c₁.rad c₂.rad)) (F.add (F.mul c₂.rad c₁.cx) (F.mul c₁.rad c₂.cx))
      rw [hinv]
      change p.1 = (c₁.rad + c₂.rad)⁻¹ * (c₂.rad * c₁.cx + c₁.rad * c₂.cx)
      have hpx' : (c₁.rad + c₂.rad) * p.1 = c₂.rad * c₁.cx + c₁.rad * c₂.cx := by
        calc (c₁.rad + c₂.rad) * p.1
            = (c₂.rad * (p.1 - c₁.cx) + c₁.rad * (p.1 - c₂.cx)) + (c₂.rad * c₁.cx + c₁.rad * c₂.cx) := by ring
          _ = c₂.rad * c₁.cx + c₁.rad * c₂.cx := by rw [hpx]; ring
      field_simp [ne_of_gt hSpos]
      rw [mul_comm p.1]; exact hpx'
    · change p.2 = F.mul (F.inv (F.add c₁.rad c₂.rad)) (F.add (F.mul c₂.rad c₁.cy) (F.mul c₁.rad c₂.cy))
      rw [hinv]
      change p.2 = (c₁.rad + c₂.rad)⁻¹ * (c₂.rad * c₁.cy + c₁.rad * c₂.cy)
      have hpy' : (c₁.rad + c₂.rad) * p.2 = c₂.rad * c₁.cy + c₁.rad * c₂.cy := by
        calc (c₁.rad + c₂.rad) * p.2
            = (c₂.rad * (p.2 - c₁.cy) + c₁.rad * (p.2 - c₂.cy)) + (c₂.rad * c₁.cy + c₁.rad * c₂.cy) := by ring
          _ = c₂.rad * c₁.cy + c₁.rad * c₂.cy := by rw [hpy]; ring
      field_simp [ne_of_gt hSpos]
      rw [mul_comm p.2]; exact hpy'
  · intro hInt
    have ⟨hDne, hIntEq⟩ : subF F c₁.rad c₂.rad ≠ F.zero ∧
        distSq F c₁.center c₂.center = (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad) := by
      rcases hInt with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨ne_of_gt (sub_pos.mpr ((lt_iff F _ _).mpr h1)), h2⟩
      · exact ⟨ne_of_lt (sub_neg.mpr ((lt_iff F _ _).mpr h1)), h2⟩
    have hDne' : c₁.rad - c₂.rad ≠ 0 := hDne
    have hinv : F.inv (subF F c₁.rad c₂.rad) = (c₁.rad - c₂.rad)⁻¹ := inv_eq F hDne
    have hx1 : (intTanPt c₁ c₂).1 - c₁.cx = (c₁.rad / (c₁.rad - c₂.rad)) * (c₂.cx - c₁.cx) := by
      change F.mul (F.inv (subF F c₁.rad c₂.rad)) (subF F (F.mul c₁.rad c₂.cx) (F.mul c₂.rad c₁.cx)) - c₁.cx = _
      rw [hinv]
      change (c₁.rad - c₂.rad)⁻¹ * (c₁.rad * c₂.cx - c₂.rad * c₁.cx) - c₁.cx = _
      field_simp; ring
    have hy1 : (intTanPt c₁ c₂).2 - c₁.cy = (c₁.rad / (c₁.rad - c₂.rad)) * (c₂.cy - c₁.cy) := by
      change F.mul (F.inv (subF F c₁.rad c₂.rad)) (subF F (F.mul c₁.rad c₂.cy) (F.mul c₂.rad c₁.cy)) - c₁.cy = _
      rw [hinv]
      change (c₁.rad - c₂.rad)⁻¹ * (c₁.rad * c₂.cy - c₂.rad * c₁.cy) - c₁.cy = _
      field_simp; ring
    have hx2 : (intTanPt c₁ c₂).1 - c₂.cx = (c₂.rad / (c₁.rad - c₂.rad)) * (c₂.cx - c₁.cx) := by
      change F.mul (F.inv (subF F c₁.rad c₂.rad)) (subF F (F.mul c₁.rad c₂.cx) (F.mul c₂.rad c₁.cx)) - c₂.cx = _
      rw [hinv]
      change (c₁.rad - c₂.rad)⁻¹ * (c₁.rad * c₂.cx - c₂.rad * c₁.cx) - c₂.cx = _
      field_simp; ring
    have hy2 : (intTanPt c₁ c₂).2 - c₂.cy = (c₂.rad / (c₁.rad - c₂.rad)) * (c₂.cy - c₁.cy) := by
      change F.mul (F.inv (subF F c₁.rad c₂.rad)) (subF F (F.mul c₁.rad c₂.cy) (F.mul c₂.rad c₁.cy)) - c₂.cy = _
      rw [hinv]
      change (c₁.rad - c₂.rad)⁻¹ * (c₁.rad * c₂.cy - c₂.rad * c₁.cy) - c₂.cy = _
      field_simp; ring
    have hc1 : OnCircle c₁ (intTanPt c₁ c₂) := by
      change ((intTanPt c₁ c₂).1 - c₁.cx) * ((intTanPt c₁ c₂).1 - c₁.cx) +
        ((intTanPt c₁ c₂).2 - c₁.cy) * ((intTanPt c₁ c₂).2 - c₁.cy) = c₁.rad * c₁.rad
      rw [hx1, hy1]
      have hd : (c₂.cx - c₁.cx) * (c₂.cx - c₁.cx) + (c₂.cy - c₁.cy) * (c₂.cy - c₁.cy) =
          (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad) := by
        change (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx) + (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy) = _ at hIntEq
        linarith [show (c₂.cx - c₁.cx) * (c₂.cx - c₁.cx) + (c₂.cy - c₁.cy) * (c₂.cy - c₁.cy) =
          (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx) + (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy) by ring]
      calc (c₁.rad / (c₁.rad - c₂.rad) * (c₂.cx - c₁.cx)) * (c₁.rad / (c₁.rad - c₂.rad) * (c₂.cx - c₁.cx)) +
            (c₁.rad / (c₁.rad - c₂.rad) * (c₂.cy - c₁.cy)) * (c₁.rad / (c₁.rad - c₂.rad) * (c₂.cy - c₁.cy))
          = (c₁.rad / (c₁.rad - c₂.rad)) * (c₁.rad / (c₁.rad - c₂.rad)) *
              ((c₂.cx - c₁.cx) * (c₂.cx - c₁.cx) + (c₂.cy - c₁.cy) * (c₂.cy - c₁.cy)) := by ring
        _ = (c₁.rad / (c₁.rad - c₂.rad)) * (c₁.rad / (c₁.rad - c₂.rad)) *
              ((c₁.rad - c₂.rad) * (c₁.rad - c₂.rad)) := by rw [hd]
        _ = c₁.rad * c₁.rad := by field_simp
    have hc2 : OnCircle c₂ (intTanPt c₁ c₂) := by
      change ((intTanPt c₁ c₂).1 - c₂.cx) * ((intTanPt c₁ c₂).1 - c₂.cx) +
        ((intTanPt c₁ c₂).2 - c₂.cy) * ((intTanPt c₁ c₂).2 - c₂.cy) = c₂.rad * c₂.rad
      rw [hx2, hy2]
      have hd : (c₂.cx - c₁.cx) * (c₂.cx - c₁.cx) + (c₂.cy - c₁.cy) * (c₂.cy - c₁.cy) =
          (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad) := by
        change (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx) + (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy) = _ at hIntEq
        linarith [show (c₂.cx - c₁.cx) * (c₂.cx - c₁.cx) + (c₂.cy - c₁.cy) * (c₂.cy - c₁.cy) =
          (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx) + (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy) by ring]
      calc (c₂.rad / (c₁.rad - c₂.rad) * (c₂.cx - c₁.cx)) * (c₂.rad / (c₁.rad - c₂.rad) * (c₂.cx - c₁.cx)) +
            (c₂.rad / (c₁.rad - c₂.rad) * (c₂.cy - c₁.cy)) * (c₂.rad / (c₁.rad - c₂.rad) * (c₂.cy - c₁.cy))
          = (c₂.rad / (c₁.rad - c₂.rad)) * (c₂.rad / (c₁.rad - c₂.rad)) *
              ((c₂.cx - c₁.cx) * (c₂.cx - c₁.cx) + (c₂.cy - c₁.cy) * (c₂.cy - c₁.cy)) := by ring
        _ = (c₂.rad / (c₁.rad - c₂.rad)) * (c₂.rad / (c₁.rad - c₂.rad)) *
              ((c₁.rad - c₂.rad) * (c₁.rad - c₂.rad)) := by rw [hd]
        _ = c₂.rad * c₂.rad := by field_simp
    refine ⟨hc1, hc2, fun p hp1 hp2 => ?_⟩
    obtain ⟨_, _, hdeq⟩ := hOnPair p hp1 hp2
    have hdot : (p.1 - c₁.cx) * (p.1 - c₂.cx) + (p.2 - c₁.cy) * (p.2 - c₂.cy) = c₁.rad * c₂.rad := by
      linarith
    change (p.1 - c₁.cx) * (p.1 - c₁.cx) + (p.2 - c₁.cy) * (p.2 - c₁.cy) = c₁.rad * c₁.rad at hp1
    change (p.1 - c₂.cx) * (p.1 - c₂.cx) + (p.2 - c₂.cy) * (p.2 - c₂.cy) = c₂.rad * c₂.rad at hp2
    have hsum0 : (c₂.rad * (p.1 - c₁.cx) - c₁.rad * (p.1 - c₂.cx)) *
        (c₂.rad * (p.1 - c₁.cx) - c₁.rad * (p.1 - c₂.cx)) +
        (c₂.rad * (p.2 - c₁.cy) - c₁.rad * (p.2 - c₂.cy)) *
        (c₂.rad * (p.2 - c₁.cy) - c₁.rad * (p.2 - c₂.cy)) = 0 := by
      calc _ = c₂.rad * c₂.rad * ((p.1 - c₁.cx) * (p.1 - c₁.cx) + (p.2 - c₁.cy) * (p.2 - c₁.cy)) +
            c₁.rad * c₁.rad * ((p.1 - c₂.cx) * (p.1 - c₂.cx) + (p.2 - c₂.cy) * (p.2 - c₂.cy)) -
            2 * c₁.rad * c₂.rad * ((p.1 - c₁.cx) * (p.1 - c₂.cx) + (p.2 - c₁.cy) * (p.2 - c₂.cy)) := by ring
        _ = c₂.rad * c₂.rad * (c₁.rad * c₁.rad) + c₁.rad * c₁.rad * (c₂.rad * c₂.rad) -
            2 * c₁.rad * c₂.rad * (c₁.rad * c₂.rad) := by rw [hp1, hp2, hdot]
        _ = 0 := by ring
    obtain ⟨hpx, hpy⟩ :=
      (@sq_add_sq_eq_zero F.carrier (fieldOf F) (orderOf F) (orderedOf F) _ _).mp hsum0
    apply Prod.ext
    · change p.1 = F.mul (F.inv (subF F c₁.rad c₂.rad)) (subF F (F.mul c₁.rad c₂.cx) (F.mul c₂.rad c₁.cx))
      rw [hinv]
      change p.1 = (c₁.rad - c₂.rad)⁻¹ * (c₁.rad * c₂.cx - c₂.rad * c₁.cx)
      have hpx' : (c₁.rad - c₂.rad) * p.1 = c₁.rad * c₂.cx - c₂.rad * c₁.cx := by
        calc (c₁.rad - c₂.rad) * p.1
            = -(c₂.rad * (p.1 - c₁.cx) - c₁.rad * (p.1 - c₂.cx)) + (c₁.rad * c₂.cx - c₂.rad * c₁.cx) := by ring
          _ = c₁.rad * c₂.cx - c₂.rad * c₁.cx := by rw [hpx]; ring
      field_simp [hDne']
      rw [mul_comm p.1]; exact hpx'
    · change p.2 = F.mul (F.inv (subF F c₁.rad c₂.rad)) (subF F (F.mul c₁.rad c₂.cy) (F.mul c₂.rad c₁.cy))
      rw [hinv]
      change p.2 = (c₁.rad - c₂.rad)⁻¹ * (c₁.rad * c₂.cy - c₂.rad * c₁.cy)
      have hpy' : (c₁.rad - c₂.rad) * p.2 = c₁.rad * c₂.cy - c₂.rad * c₁.cy := by
        calc (c₁.rad - c₂.rad) * p.2
            = -(c₂.rad * (p.2 - c₁.cy) - c₁.rad * (p.2 - c₂.cy)) + (c₁.rad * c₂.cy - c₂.rad * c₁.cy) := by ring
          _ = c₁.rad * c₂.cy - c₂.rad * c₁.cy := by rw [hpy]; ring
      field_simp [hDne']
      rw [mul_comm p.2]; exact hpy'
  · have huniq : ∀ r1 r2 : Rel2, HasRel2 c₁ c₂ r1 → HasRel2 c₁ c₂ r2 → r1 = r2 := by
      intro r1 r2 hr1' hr2'
      cases r1 <;> cases r2
      all_goals try rfl
      all_goals
        simp only [HasRel2, ← lt_iff F] at hr1' hr2'
        try rcases hr1' with ⟨h1a, h1b, h1c⟩
        try rcases hr1' with ⟨h1a, h1b⟩
        try rcases hr2' with ⟨h2a, h2b, h2c⟩
        try rcases hr2' with ⟨h2a, h2b⟩
        try
          ( have hd0 : distSq F c₁.center c₂.center = 0 := by
              change (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx) + (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy) = 0
              rw [h1a, h1b]; ring
            have hs0 : sqF F (subF F c₁.rad c₂.rad) = 0 := by
              change (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad) = 0
              rw [h1c]; ring )
        try
          ( have hd0 : distSq F c₁.center c₂.center = 0 := by
              change (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx) + (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy) = 0
              rw [h2a, h2b]; ring
            have hs0 : sqF F (subF F c₁.rad c₂.rad) = 0 := by
              change (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad) = 0
              rw [h2c]; ring )
        exfalso
        linarith
    rcases lt_trichotomy (sqF F (F.add c₁.rad c₂.rad)) (distSq F c₁.center c₂.center) with hS | hS | hS
    · exact ⟨.extDisj, (lt_iff F _ _).mp hS, fun r' hr' => huniq r' .extDisj hr' ((lt_iff F _ _).mp hS)⟩
    · exact ⟨.extTan, hS.symm, fun r' hr' => huniq r' .extTan hr' hS.symm⟩
    · rcases lt_trichotomy (sqF F (subF F c₁.rad c₂.rad)) (distSq F c₁.center c₂.center) with hD | hD | hD
      · exact ⟨.transverse, ⟨(lt_iff F _ _).mp hD, (lt_iff F _ _).mp hS⟩,
          fun r' hr' => huniq r' .transverse hr' ⟨(lt_iff F _ _).mp hD, (lt_iff F _ _).mp hS⟩⟩
      · rcases lt_trichotomy c₂.rad c₁.rad with hrad | hrad | hrad
        · exact ⟨.intTan12, ⟨(lt_iff F _ _).mp hrad, hD.symm⟩,
            fun r' hr' => huniq r' .intTan12 hr' ⟨(lt_iff F _ _).mp hrad, hD.symm⟩⟩
        · have h0 : distSq F c₁.center c₂.center = 0 := by
            rw [← hD, hrad]; change (c₁.rad - c₁.rad) * (c₁.rad - c₁.rad) = 0; ring
          change (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx) + (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy) = 0 at h0
          obtain ⟨hx, hy⟩ := sq_add_sq_eq_zero.mp h0
          have hcoinc : HasRel2 c₁ c₂ .coinc := ⟨sub_eq_zero.mp hx, sub_eq_zero.mp hy, hrad.symm⟩
          exact ⟨.coinc, hcoinc, fun r' hr' => huniq r' .coinc hr' hcoinc⟩
        · exact ⟨.intTan21, ⟨(lt_iff F _ _).mp hrad, hD.symm⟩,
            fun r' hr' => huniq r' .intTan21 hr' ⟨(lt_iff F _ _).mp hrad, hD.symm⟩⟩
      · rcases lt_trichotomy c₂.rad c₁.rad with hrad | hrad | hrad
        · exact ⟨.nested12, ⟨(lt_iff F _ _).mp hrad, (lt_iff F _ _).mp hD⟩,
            fun r' hr' => huniq r' .nested12 hr' ⟨(lt_iff F _ _).mp hrad, (lt_iff F _ _).mp hD⟩⟩
        · exfalso
          have h0 : sqF F (subF F c₁.rad c₂.rad) = 0 := by
            rw [hrad]; change (c₁.rad - c₁.rad) * (c₁.rad - c₁.rad) = 0; ring
          linarith
        · exact ⟨.nested21, ⟨(lt_iff F _ _).mp hrad, (lt_iff F _ _).mp hD⟩,
            fun r' hr' => huniq r' .nested21 hr' ⟨(lt_iff F _ _).mp hrad, (lt_iff F _ _).mp hD⟩⟩
  · constructor
    · intro htan
      change (distSq F c₁.center c₂.center - sqF F (F.add c₁.rad c₂.rad)) *
        (distSq F c₁.center c₂.center - sqF F (subF F c₁.rad c₂.rad)) ≠ 0 at htan
      have hne1 : distSq F c₁.center c₂.center ≠ sqF F (F.add c₁.rad c₂.rad) :=
        fun he => htan (by rw [he]; ring)
      have hne2 : distSq F c₁.center c₂.center ≠ sqF F (subF F c₁.rad c₂.rad) :=
        fun he => htan (by rw [he]; ring)
      rcases lt_trichotomy (sqF F (F.add c₁.rad c₂.rad)) (distSq F c₁.center c₂.center) with hS | hS | hS
      · exact Or.inl ((lt_iff F _ _).mp hS)
      · exact False.elim (hne1 hS.symm)
      · rcases lt_trichotomy (sqF F (subF F c₁.rad c₂.rad)) (distSq F c₁.center c₂.center) with hD | hD | hD
        · exact Or.inr (Or.inl ⟨(lt_iff F _ _).mp hD, (lt_iff F _ _).mp hS⟩)
        · exact False.elim (hne2 hD.symm)
        · rcases lt_trichotomy c₂.rad c₁.rad with hrad | hrad | hrad
          · exact Or.inr (Or.inr (Or.inl ⟨(lt_iff F _ _).mp hrad, (lt_iff F _ _).mp hD⟩))
          · exfalso
            have h0 : sqF F (subF F c₁.rad c₂.rad) = 0 := by
              rw [hrad]; change (c₁.rad - c₁.rad) * (c₁.rad - c₁.rad) = 0; ring
            linarith
          · exact Or.inr (Or.inr (Or.inr ⟨(lt_iff F _ _).mp hrad, (lt_iff F _ _).mp hD⟩))
    · intro hopen htan
      change (distSq F c₁.center c₂.center - sqF F (F.add c₁.rad c₂.rad)) *
        (distSq F c₁.center c₂.center - sqF F (subF F c₁.rad c₂.rad)) = 0 at htan
      rcases mul_eq_zero.mp htan with h1 | h1
      · have he : distSq F c₁.center c₂.center = sqF F (F.add c₁.rad c₂.rad) := sub_eq_zero.mp h1
        rcases hopen with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
          exact absurd ((lt_iff F _ _).mpr h) (by linarith)
      · have he : distSq F c₁.center c₂.center = sqF F (subF F c₁.rad c₂.rad) := sub_eq_zero.mp h1
        rcases hopen with h | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
          exact absurd ((lt_iff F _ _).mpr h) (by linarith)

/-! ### Pillar 2 -/

lemma pillar2 : Pillar2RadicalCenterAndTripleLocus := by
  intro F c₁ c₂ c₃
  let := fieldOf F
  let := orderOf F
  let := orderedOf F
  have htwo : twoF F = 1 + 1 := rfl
  have hrad : ∀ a b : Circle F, ∀ p : Pt2 F,
      subF F (circlePower a p) (circlePower b p) = radicalAxisFun a b p := by
    intro a b p
    change ((p.1 - a.cx) * (p.1 - a.cx) + (p.2 - a.cy) * (p.2 - a.cy) - a.rad * a.rad) -
      ((p.1 - b.cx) * (p.1 - b.cx) + (p.2 - b.cy) * (p.2 - b.cy) - b.rad * b.rad) =
      twoF F * ((b.cx - a.cx) * p.1 + (b.cy - a.cy) * p.2) -
      ((b.cx * b.cx + b.cy * b.cy - b.rad * b.rad) - (a.cx * a.cx + a.cy * a.cy - a.rad * a.rad))
    rw [htwo]
    ring
  refine ⟨hrad c₁ c₂, fun hdet => ?_⟩
  set a1 : F.carrier := F.mul (twoF F) (subF F c₂.cx c₁.cx)
  set b1 : F.carrier := F.mul (twoF F) (subF F c₂.cy c₁.cy)
  set k1 : F.carrier := radicalRHS c₁ c₂
  set a2 : F.carrier := F.mul (twoF F) (subF F c₃.cx c₁.cx)
  set b2 : F.carrier := F.mul (twoF F) (subF F c₃.cy c₁.cy)
  set k2 : F.carrier := radicalRHS c₁ c₃
  have hdet_eq : subF F (F.mul a1 b2) (F.mul a2 b1) = 4 * centerDet c₁ c₂ c₃ := by
    change a1 * b2 - a2 * b1 = 4 * ((c₂.cx - c₁.cx) * (c₃.cy - c₁.cy) - (c₃.cx - c₁.cx) * (c₂.cy - c₁.cy))
    dsimp [a1, b1, a2, b2]
    change (twoF F * (c₂.cx - c₁.cx)) * (twoF F * (c₃.cy - c₁.cy)) -
      (twoF F * (c₃.cx - c₁.cx)) * (twoF F * (c₂.cy - c₁.cy)) = _
    rw [htwo]
    ring
  have hDne : subF F (F.mul a1 b2) (F.mul a2 b1) ≠ F.zero := by
    rw [hdet_eq]
    exact mul_ne_zero (four_ne_zero F) hdet
  have hDne' : a1 * b2 - a2 * b1 ≠ 0 := hDne
  have hinv : F.inv (subF F (F.mul a1 b2) (F.mul a2 b1)) = (a1 * b2 - a2 * b1)⁻¹ := inv_eq F hDne
  set R := radicalCenter c₁ c₂ c₃
  have hax12 : ∀ p : Pt2 F, radicalAxisFun c₁ c₂ p = a1 * p.1 + b1 * p.2 - k1 := by
    intro p
    change twoF F * ((c₂.cx - c₁.cx) * p.1 + (c₂.cy - c₁.cy) * p.2) - k1 =
      (twoF F * (c₂.cx - c₁.cx)) * p.1 + (twoF F * (c₂.cy - c₁.cy)) * p.2 - k1
    ring
  have hax13 : ∀ p : Pt2 F, radicalAxisFun c₁ c₃ p = a2 * p.1 + b2 * p.2 - k2 := by
    intro p
    change twoF F * ((c₃.cx - c₁.cx) * p.1 + (c₃.cy - c₁.cy) * p.2) - k2 =
      (twoF F * (c₃.cx - c₁.cx)) * p.1 + (twoF F * (c₃.cy - c₁.cy)) * p.2 - k2
    ring
  have hR1 : radicalAxisFun c₁ c₂ R = 0 := by
    rw [hax12 R]
    change a1 * F.mul (F.inv (subF F (F.mul a1 b2) (F.mul a2 b1))) (subF F (F.mul k1 b2) (F.mul k2 b1)) +
      b1 * F.mul (F.inv (subF F (F.mul a1 b2) (F.mul a2 b1))) (subF F (F.mul a1 k2) (F.mul a2 k1)) - k1 = 0
    rw [hinv]
    change a1 * ((a1 * b2 - a2 * b1)⁻¹ * (k1 * b2 - k2 * b1)) +
      b1 * ((a1 * b2 - a2 * b1)⁻¹ * (a1 * k2 - a2 * k1)) - k1 = 0
    field_simp [hDne']
    ring
  have hR2 : radicalAxisFun c₁ c₃ R = 0 := by
    rw [hax13 R]
    change a2 * F.mul (F.inv (subF F (F.mul a1 b2) (F.mul a2 b1))) (subF F (F.mul k1 b2) (F.mul k2 b1)) +
      b2 * F.mul (F.inv (subF F (F.mul a1 b2) (F.mul a2 b1))) (subF F (F.mul a1 k2) (F.mul a2 k1)) - k2 = 0
    rw [hinv]
    change a2 * ((a1 * b2 - a2 * b1)⁻¹ * (k1 * b2 - k2 * b1)) +
      b2 * ((a1 * b2 - a2 * b1)⁻¹ * (a1 * k2 - a2 * k1)) - k2 = 0
    field_simp [hDne']
    ring
  have hpow12 : circlePower c₁ R = circlePower c₂ R := by
    have h := hrad c₁ c₂ R
    rw [hR1] at h
    change circlePower c₁ R - circlePower c₂ R = 0 at h
    exact sub_eq_zero.mp h
  have hpow13 : circlePower c₁ R = circlePower c₃ R := by
    have h := hrad c₁ c₃ R
    rw [hR2] at h
    change circlePower c₁ R - circlePower c₃ R = 0 at h
    exact sub_eq_zero.mp h
  have huniq : ∀ p : Pt2 F, OnCircle c₁ p → OnCircle c₂ p → OnCircle c₃ p → p = R := by
    intro p hp1 hp2 hp3
    have hc1 : circlePower c₁ p = 0 := by
      change distSq F p c₁.center - sqF F c₁.rad = 0
      exact sub_eq_zero.mpr hp1
    have hc2 : circlePower c₂ p = 0 := by
      change distSq F p c₂.center - sqF F c₂.rad = 0
      exact sub_eq_zero.mpr hp2
    have hc3 : circlePower c₃ p = 0 := by
      change distSq F p c₃.center - sqF F c₃.rad = 0
      exact sub_eq_zero.mpr hp3
    have he1 : a1 * p.1 + b1 * p.2 = k1 := by
      have h := hrad c₁ c₂ p
      rw [hax12 p] at h
      change circlePower c₁ p - circlePower c₂ p = a1 * p.1 + b1 * p.2 - k1 at h
      rw [hc1, hc2] at h
      exact sub_eq_zero.mp (by linarith)
    have he2 : a2 * p.1 + b2 * p.2 = k2 := by
      have h := hrad c₁ c₃ p
      rw [hax13 p] at h
      change circlePower c₁ p - circlePower c₃ p = a2 * p.1 + b2 * p.2 - k2 at h
      rw [hc1, hc3] at h
      exact sub_eq_zero.mp (by linarith)
    apply Prod.ext
    · change p.1 = F.mul (F.inv (subF F (F.mul a1 b2) (F.mul a2 b1))) (subF F (F.mul k1 b2) (F.mul k2 b1))
      rw [hinv]
      change p.1 = (a1 * b2 - a2 * b1)⁻¹ * (k1 * b2 - k2 * b1)
      field_simp [hDne']
      calc p.1 * (a1 * b2 - a2 * b1)
          = b2 * (a1 * p.1 + b1 * p.2) - b1 * (a2 * p.1 + b2 * p.2) := by ring
        _ = b2 * k1 - b1 * k2 := by rw [he1, he2]
    · change p.2 = F.mul (F.inv (subF F (F.mul a1 b2) (F.mul a2 b1))) (subF F (F.mul a1 k2) (F.mul a2 k1))
      rw [hinv]
      change p.2 = (a1 * b2 - a2 * b1)⁻¹ * (a1 * k2 - a2 * k1)
      field_simp [hDne']
      calc p.2 * (a1 * b2 - a2 * b1)
          = a1 * (a2 * p.1 + b2 * p.2) - a2 * (a1 * p.1 + b1 * p.2) := by ring
        _ = a1 * k2 - a2 * k1 := by rw [he1, he2]
  dsimp only
  refine ⟨hpow12, hpow13, ?_, huniq⟩
  constructor
  · rintro ⟨p, hp1, hp2, hp3⟩
    rw [← huniq p hp1 hp2 hp3]
    change distSq F p c₁.center - sqF F c₁.rad = 0
    exact sub_eq_zero.mpr hp1
  · intro h0
    refine ⟨R, ?_, ?_, ?_⟩
    · change distSq F R c₁.center - sqF F c₁.rad = 0 at h0
      exact sub_eq_zero.mp h0
    · have h2 : circlePower c₂ R = 0 := hpow12.symm.trans h0
      change distSq F R c₂.center - sqF F c₂.rad = 0 at h2
      exact sub_eq_zero.mp h2
    · have h3 : circlePower c₃ R = 0 := hpow13.symm.trans h0
      change distSq F R c₃.center - sqF F c₃.rad = 0 at h3
      exact sub_eq_zero.mp h3

/-! ### Pillar 3 -/

lemma similarity_distSq (F : OrderedField) (S : PlaneSimilarity F) (p q : Pt2 F) :
    let := fieldOf F
    distSq F (S.actPt p) (S.actPt q) = S.scale * S.scale * distSq F p q := by
  let := fieldOf F
  have hc0 : S.m00 * S.m00 + S.m10 * S.m10 = 1 := S.col0_norm
  have hc1 : S.m01 * S.m01 + S.m11 * S.m11 = 1 := S.col1_norm
  have horth : S.m00 * S.m01 + S.m10 * S.m11 = 0 := S.cols_orth
  change ((S.scale * (S.m00 * p.1 + S.m01 * p.2) + S.tx) -
      (S.scale * (S.m00 * q.1 + S.m01 * q.2) + S.tx)) *
    ((S.scale * (S.m00 * p.1 + S.m01 * p.2) + S.tx) -
      (S.scale * (S.m00 * q.1 + S.m01 * q.2) + S.tx)) +
    ((S.scale * (S.m10 * p.1 + S.m11 * p.2) + S.ty) -
      (S.scale * (S.m10 * q.1 + S.m11 * q.2) + S.ty)) *
    ((S.scale * (S.m10 * p.1 + S.m11 * p.2) + S.ty) -
      (S.scale * (S.m10 * q.1 + S.m11 * q.2) + S.ty)) =
    S.scale * S.scale * ((p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2))
  calc _ = S.scale * S.scale *
      ((S.m00 * S.m00 + S.m10 * S.m10) * ((p.1 - q.1) * (p.1 - q.1)) +
       2 * (S.m00 * S.m01 + S.m10 * S.m11) * (p.1 - q.1) * (p.2 - q.2) +
       (S.m01 * S.m01 + S.m11 * S.m11) * ((p.2 - q.2) * (p.2 - q.2))) := by ring
    _ = S.scale * S.scale * ((p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)) := by
        rw [hc0, hc1, horth]; ring

lemma pair_near_stable (F : OrderedField) (c₁ c₂ : Circle F) (htan : tanDisc c₁ c₂ ≠ F.zero) :
    ∃ eps : F.carrier, F.lt F.zero eps ∧
      ∀ c₁' c₂' : Circle F, CircleNear eps c₁ c₁' → CircleNear eps c₂ c₂' →
        ∀ r : Rel2, HasRel2 c₁ c₂ r → HasRel2 c₁' c₂' r := by
  let := fieldOf F
  let := orderOf F
  let := orderedOf F
  have hopen := (pillar1 F c₁ c₂).2.2.2.2.mp htan
  set dx := c₁.cx - c₂.cx
  set dy := c₁.cy - c₂.cy
  set rS := c₁.rad + c₂.rad
  set rD := c₁.rad - c₂.rad
  set C : F.carrier := 4 * (|dx| + |dy| + |rS| + |rD| + 4)
  have hCpos : 0 < C := by positivity
  have hgap : ∀ a b : F.carrier, a < b → ∃ e : F.carrier, 0 < e ∧ e ≤ 1 ∧ C * e ≤ b - a := by
    intro a b hab
    refine ⟨min 1 ((b - a) / C), lt_min zero_lt_one (div_pos (sub_pos.mpr hab) hCpos),
      min_le_left _ _, ?_⟩
    calc C * min 1 ((b - a) / C) ≤ C * ((b - a) / C) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hCpos.le
      _ = b - a := by field_simp [ne_of_gt hCpos]
  have hbound : ∀ (eps : F.carrier) (c₁' c₂' : Circle F),
      0 < eps → eps ≤ 1 → CircleNear eps c₁ c₁' → CircleNear eps c₂ c₂' →
      |distSq F c₁'.center c₂'.center - distSq F c₁.center c₂.center| <
        4 * (|dx| + |dy| + 2) * eps ∧
      |sqF F (F.add c₁'.rad c₂'.rad) - sqF F (F.add c₁.rad c₂.rad)| <
        4 * (|rS| + 1) * eps ∧
      |sqF F (subF F c₁'.rad c₂'.rad) - sqF F (subF F c₁.rad c₂.rad)| <
        4 * (|rD| + 1) * eps := by
    intro eps c₁' c₂' heps heps1 hn1 hn2
    rcases hn1 with ⟨hx1a, hx1b, hy1a, hy1b, hr1a, hr1b⟩
    rcases hn2 with ⟨hx2a, hx2b, hy2a, hy2b, hr2a, hr2b⟩
    rw [← lt_iff F] at hx1a hx1b hy1a hy1b hr1a hr1b hx2a hx2b hy2a hy2b hr2a hr2b
    change -eps < c₁'.cx - c₁.cx at hx1a
    change c₁'.cx - c₁.cx < eps at hx1b
    change -eps < c₁'.cy - c₁.cy at hy1a
    change c₁'.cy - c₁.cy < eps at hy1b
    change -eps < c₁'.rad - c₁.rad at hr1a
    change c₁'.rad - c₁.rad < eps at hr1b
    change -eps < c₂'.cx - c₂.cx at hx2a
    change c₂'.cx - c₂.cx < eps at hx2b
    change -eps < c₂'.cy - c₂.cy at hy2a
    change c₂'.cy - c₂.cy < eps at hy2b
    change -eps < c₂'.rad - c₂.rad at hr2a
    change c₂'.rad - c₂.rad < eps at hr2b
    have hsq_diff : ∀ u u' : F.carrier, |u' - u| < 2 * eps →
        |u' * u' - u * u| < 4 * (|u| + 1) * eps := by
      intro u u' hu
      have h1 : |u' + u| ≤ 2 * |u| + 2 := by
        have ha : |u' + u| = |2 * u + (u' - u)| := by congr 1; ring
        rw [ha]
        have hb : |2 * u + (u' - u)| ≤ |2 * u| + |u' - u| := abs_add_le _ _
        have hc : |2 * u| = 2 * |u| := by rw [abs_mul]; norm_num
        linarith
      have h2 : |u' * u' - u * u| = |u' - u| * |u' + u| := by
        rw [← abs_mul]; congr 1; ring
      rw [h2]
      calc |u' - u| * |u' + u| ≤ |u' - u| * (2 * |u| + 2) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ < (2 * eps) * (2 * |u| + 2) :=
            mul_lt_mul_of_pos_right hu (by positivity)
        _ = 4 * (|u| + 1) * eps := by ring
    have hdx' : |(c₁'.cx - c₂'.cx) - dx| < 2 * eps := by
      rw [abs_lt]; dsimp [dx]; constructor <;> linarith [show (c₁'.cx - c₁.cx) = c₁'.cx - c₁.cx from rfl]
    have hdy' : |(c₁'.cy - c₂'.cy) - dy| < 2 * eps := by
      rw [abs_lt]; dsimp [dy]; constructor <;> linarith
    have hrS' : |(c₁'.rad + c₂'.rad) - rS| < 2 * eps := by
      rw [abs_lt]; dsimp [rS]; constructor <;> linarith
    have hrD' : |(c₁'.rad - c₂'.rad) - rD| < 2 * eps := by
      rw [abs_lt]; dsimp [rD]; constructor <;> linarith
    have hd1 := hsq_diff dx (c₁'.cx - c₂'.cx) hdx'
    have hd2 := hsq_diff dy (c₁'.cy - c₂'.cy) hdy'
    have hS1 := hsq_diff rS (c₁'.rad + c₂'.rad) hrS'
    have hD1 := hsq_diff rD (c₁'.rad - c₂'.rad) hrD'
    refine ⟨?_, hS1, hD1⟩
    change |(c₁'.cx - c₂'.cx) * (c₁'.cx - c₂'.cx) + (c₁'.cy - c₂'.cy) * (c₁'.cy - c₂'.cy) -
      (dx * dx + dy * dy)| < 4 * (|dx| + |dy| + 2) * eps
    have htri : |(c₁'.cx - c₂'.cx) * (c₁'.cx - c₂'.cx) + (c₁'.cy - c₂'.cy) * (c₁'.cy - c₂'.cy) -
        (dx * dx + dy * dy)| ≤
        |(c₁'.cx - c₂'.cx) * (c₁'.cx - c₂'.cx) - dx * dx| +
        |(c₁'.cy - c₂'.cy) * (c₁'.cy - c₂'.cy) - dy * dy| := by
      have heq : (c₁'.cx - c₂'.cx) * (c₁'.cx - c₂'.cx) + (c₁'.cy - c₂'.cy) * (c₁'.cy - c₂'.cy) -
          (dx * dx + dy * dy) =
          ((c₁'.cx - c₂'.cx) * (c₁'.cx - c₂'.cx) - dx * dx) +
          ((c₁'.cy - c₂'.cy) * (c₁'.cy - c₂'.cy) - dy * dy) := by ring
      rw [heq]
      exact abs_add_le _ _
    linarith
  have huniq := (pillar1 F c₁ c₂).2.2.2.1
  rcases hopen with h | h | h | h
  · have h' : sqF F (F.add c₁.rad c₂.rad) < distSq F c₁.center c₂.center := (lt_iff F _ _).mpr h
    obtain ⟨eps, heps, heps1, hle⟩ := hgap _ _ h'
    refine ⟨eps, (lt_iff F _ _).mp heps, fun c₁' c₂' hn1 hn2 r hr => ?_⟩
    obtain ⟨r0, hr0, hu⟩ := huniq
    have hr_eq : r = .extDisj := (hu r hr).trans (hu .extDisj h).symm
    subst hr_eq
    obtain ⟨bd, bS, _⟩ := hbound eps c₁' c₂' heps heps1 hn1 hn2
    rw [abs_lt] at bd bS
    have hCbd : 4 * (|dx| + |dy| + 2) * eps + 4 * (|rS| + 1) * eps ≤ C * eps := by
      have : 0 ≤ (|rD| + 1) * eps := by positivity
      dsimp [C]; linarith
    exact (lt_iff F _ _).mp (by linarith)
  · rcases h with ⟨h1, h2⟩
    have h1' : sqF F (subF F c₁.rad c₂.rad) < distSq F c₁.center c₂.center := (lt_iff F _ _).mpr h1
    have h2' : distSq F c₁.center c₂.center < sqF F (F.add c₁.rad c₂.rad) := (lt_iff F _ _).mpr h2
    obtain ⟨e1, he1, he1_1, hle1⟩ := hgap _ _ h1'
    obtain ⟨e2, he2, he2_1, hle2⟩ := hgap _ _ h2'
    refine ⟨min e1 e2, (lt_iff F _ _).mp (lt_min he1 he2), fun c₁' c₂' hn1 hn2 r hr => ?_⟩
    obtain ⟨r0, hr0, hu⟩ := huniq
    have hr_eq : r = .transverse := (hu r hr).trans (hu .transverse ⟨h1, h2⟩).symm
    subst hr_eq
    obtain ⟨bd, bS, bD⟩ := hbound (min e1 e2) c₁' c₂' (lt_min he1 he2) (le_trans (min_le_left _ _) he1_1) hn1 hn2
    rw [abs_lt] at bd bS bD
    have hCbd1 : 4 * (|dx| + |dy| + 2) * min e1 e2 + 4 * (|rD| + 1) * min e1 e2 ≤ C * e1 := by
      have ha : min e1 e2 ≤ e1 := min_le_left _ _
      have hb : 4 * (|dx| + |dy| + 2) + 4 * (|rD| + 1) ≤ C := by
        have : 0 ≤ |rS| := abs_nonneg _
        dsimp [C]; linarith
      nlinarith [lt_min he1 he2]
    have hCbd2 : 4 * (|dx| + |dy| + 2) * min e1 e2 + 4 * (|rS| + 1) * min e1 e2 ≤ C * e2 := by
      have ha : min e1 e2 ≤ e2 := min_le_right _ _
      have hb : 4 * (|dx| + |dy| + 2) + 4 * (|rS| + 1) ≤ C := by
        have : 0 ≤ |rD| := abs_nonneg _
        dsimp [C]; linarith
      nlinarith [lt_min he1 he2]
    exact ⟨(lt_iff F _ _).mp (by linarith), (lt_iff F _ _).mp (by linarith)⟩
  · rcases h with ⟨h1, h2⟩
    have h1' : c₂.rad < c₁.rad := (lt_iff F _ _).mpr h1
    have h2' : distSq F c₁.center c₂.center < sqF F (subF F c₁.rad c₂.rad) := (lt_iff F _ _).mpr h2
    obtain ⟨e2, he2, he2_1, hle2⟩ := hgap _ _ h2'
    have hhalf : 0 < (c₁.rad - c₂.rad) / 2 := by linarith
    refine ⟨min ((c₁.rad - c₂.rad) / 2) e2, (lt_iff F _ _).mp (lt_min hhalf he2),
      fun c₁' c₂' hn1 hn2 r hr => ?_⟩
    obtain ⟨r0, hr0, hu⟩ := huniq
    have hr_eq : r = .nested12 := (hu r hr).trans (hu .nested12 ⟨h1, h2⟩).symm
    subst hr_eq
    have heps : 0 < min ((c₁.rad - c₂.rad) / 2) e2 := lt_min (by linarith) he2
    have heps1 : min ((c₁.rad - c₂.rad) / 2) e2 ≤ 1 := le_trans (min_le_right _ _) he2_1
    obtain ⟨bd, _, bD⟩ := hbound _ c₁' c₂' heps heps1 hn1 hn2
    rw [abs_lt] at bd bD
    have hr_lt : c₂'.rad < c₁'.rad := by
      have hle_rad : min ((c₁.rad - c₂.rad) / 2) e2 ≤ (c₁.rad - c₂.rad) / 2 := min_le_left _ _
      have ha : -(min ((c₁.rad - c₂.rad) / 2) e2) < c₁'.rad - c₁.rad := (lt_iff F _ _).mpr hn1.2.2.2.2.1
      have hb : c₂'.rad - c₂.rad < min ((c₁.rad - c₂.rad) / 2) e2 := (lt_iff F _ _).mpr hn2.2.2.2.2.2
      linarith
    have hCbd2 : 4 * (|dx| + |dy| + 2) * min ((c₁.rad - c₂.rad) / 2) e2 +
        4 * (|rD| + 1) * min ((c₁.rad - c₂.rad) / 2) e2 ≤ C * e2 := by
      have ha : min ((c₁.rad - c₂.rad) / 2) e2 ≤ e2 := min_le_right _ _
      have hb : 4 * (|dx| + |dy| + 2) + 4 * (|rD| + 1) ≤ C := by
        have : 0 ≤ |rS| := abs_nonneg _
        dsimp [C]; linarith
      nlinarith
    exact ⟨(lt_iff F _ _).mp hr_lt, (lt_iff F _ _).mp (by linarith)⟩
  · rcases h with ⟨h1, h2⟩
    have h1' : c₁.rad < c₂.rad := (lt_iff F _ _).mpr h1
    have h2' : distSq F c₁.center c₂.center < sqF F (subF F c₁.rad c₂.rad) := (lt_iff F _ _).mpr h2
    obtain ⟨e2, he2, he2_1, hle2⟩ := hgap _ _ h2'
    have hhalf : 0 < (c₂.rad - c₁.rad) / 2 := by linarith
    refine ⟨min ((c₂.rad - c₁.rad) / 2) e2, (lt_iff F _ _).mp (lt_min hhalf he2),
      fun c₁' c₂' hn1 hn2 r hr => ?_⟩
    obtain ⟨r0, hr0, hu⟩ := huniq
    have hr_eq : r = .nested21 := (hu r hr).trans (hu .nested21 ⟨h1, h2⟩).symm
    subst hr_eq
    have heps : 0 < min ((c₂.rad - c₁.rad) / 2) e2 := lt_min (by linarith) he2
    have heps1 : min ((c₂.rad - c₁.rad) / 2) e2 ≤ 1 := le_trans (min_le_right _ _) he2_1
    obtain ⟨bd, _, bD⟩ := hbound _ c₁' c₂' heps heps1 hn1 hn2
    rw [abs_lt] at bd bD
    have hr_lt : c₁'.rad < c₂'.rad := by
      have hle_rad : min ((c₂.rad - c₁.rad) / 2) e2 ≤ (c₂.rad - c₁.rad) / 2 := min_le_left _ _
      have ha : c₁'.rad - c₁.rad < min ((c₂.rad - c₁.rad) / 2) e2 := (lt_iff F _ _).mpr hn1.2.2.2.2.2
      have hb : -(min ((c₂.rad - c₁.rad) / 2) e2) < c₂'.rad - c₂.rad := (lt_iff F _ _).mpr hn2.2.2.2.2.1
      linarith
    have hCbd2 : 4 * (|dx| + |dy| + 2) * min ((c₂.rad - c₁.rad) / 2) e2 +
        4 * (|rD| + 1) * min ((c₂.rad - c₁.rad) / 2) e2 ≤ C * e2 := by
      have ha : min ((c₂.rad - c₁.rad) / 2) e2 ≤ e2 := min_le_right _ _
      have hb : 4 * (|dx| + |dy| + 2) + 4 * (|rD| + 1) ≤ C := by
        have : 0 ≤ |rS| := abs_nonneg _
        dsimp [C]; linarith
      nlinarith
    exact ⟨(lt_iff F _ _).mp hr_lt, (lt_iff F _ _).mp (by linarith)⟩

lemma pillar3 : Pillar3SymmetryCyclographicAndStability := by
  refine ⟨?_, ?_, ?_⟩
  · intro F S c₁ c₂ c₃
    let := fieldOf F
    let := orderOf F
    let := orderedOf F
    have hsc : (0 : F.carrier) < S.scale := (lt_iff F _ _).mpr S.scale_pos
    have hsc2 : (0 : F.carrier) < S.scale * S.scale := mul_pos hsc hsc
    have mul_lt_iffF : ∀ {k x y : F.carrier}, 0 < k → (F.lt (k * x) (k * y) ↔ F.lt x y) := by
      intro k x y hk
      rw [← lt_iff F, ← lt_iff F]
      exact ⟨fun h => by nlinarith, fun h => mul_lt_mul_of_pos_left h hk⟩
    have hdist := similarity_distSq F S c₁.center c₂.center
    have hrS : sqF F (F.add (S.actCircle c₁).rad (S.actCircle c₂).rad) =
        S.scale * S.scale * sqF F (F.add c₁.rad c₂.rad) := by
      change (S.scale * c₁.rad + S.scale * c₂.rad) * (S.scale * c₁.rad + S.scale * c₂.rad) =
        S.scale * S.scale * ((c₁.rad + c₂.rad) * (c₁.rad + c₂.rad))
      ring
    have hrD : sqF F (subF F (S.actCircle c₁).rad (S.actCircle c₂).rad) =
        S.scale * S.scale * sqF F (subF F c₁.rad c₂.rad) := by
      change (S.scale * c₁.rad - S.scale * c₂.rad) * (S.scale * c₁.rad - S.scale * c₂.rad) =
        S.scale * S.scale * ((c₁.rad - c₂.rad) * (c₁.rad - c₂.rad))
      ring
    have hcenter : (S.actCircle c₁).center = S.actPt c₁.center := rfl
    have hcenter2 : (S.actCircle c₂).center = S.actPt c₂.center := rfl
    have hrad1 : (S.actCircle c₁).rad = S.scale * c₁.rad := rfl
    have hrad2 : (S.actCircle c₂).rad = S.scale * c₂.rad := rfl
    constructor
    · intro r
      cases r <;> simp only [HasRel2]
      · rw [hcenter, hcenter2, hdist, hrS]
        exact mul_lt_iffF hsc2
      · rw [hcenter, hcenter2, hdist, hrS, hrD]
        exact and_congr (mul_lt_iffF hsc2) (mul_lt_iffF hsc2)
      · rw [hcenter, hcenter2, hdist, hrD, hrad1, hrad2]
        exact and_congr (mul_lt_iffF hsc) (mul_lt_iffF hsc2)
      · rw [hcenter, hcenter2, hdist, hrD, hrad1, hrad2]
        exact and_congr (mul_lt_iffF hsc) (mul_lt_iffF hsc2)
      · rw [hcenter, hcenter2, hdist, hrS]
        exact mul_right_inj' (ne_of_gt hsc2)
      · rw [hcenter, hcenter2, hdist, hrD, hrad1, hrad2]
        exact and_congr (mul_lt_iffF hsc) (mul_right_inj' (ne_of_gt hsc2))
      · rw [hcenter, hcenter2, hdist, hrD, hrad1, hrad2]
        exact and_congr (mul_lt_iffF hsc) (mul_right_inj' (ne_of_gt hsc2))
      · constructor
        · rintro ⟨hx, hy, hr⟩
          have hd0 : distSq F (S.actPt c₁.center) (S.actPt c₂.center) = 0 := by
            change ((S.actCircle c₁).cx - (S.actCircle c₂).cx) * ((S.actCircle c₁).cx - (S.actCircle c₂).cx) +
              ((S.actCircle c₁).cy - (S.actCircle c₂).cy) * ((S.actCircle c₁).cy - (S.actCircle c₂).cy) = 0
            rw [hx, hy]; ring
          rw [hdist] at hd0
          have h0 : distSq F c₁.center c₂.center = 0 := (mul_eq_zero.mp hd0).resolve_left (ne_of_gt hsc2)
          change (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx) + (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy) = 0 at h0
          obtain ⟨hx0, hy0⟩ := sq_add_sq_eq_zero.mp h0
          have hr0 : c₁.rad = c₂.rad := mul_left_cancel₀ (ne_of_gt hsc) hr
          exact ⟨sub_eq_zero.mp hx0, sub_eq_zero.mp hy0, hr0⟩
        · rintro ⟨hx, hy, hr⟩
          have hc : c₁ = c₂ := by cases c₁; cases c₂; simp_all
          rw [hc]; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨p, hp1, hp2, hp3⟩
      refine ⟨S.actPt p, ?_, ?_, ?_⟩
      · change distSq F (S.actPt p) (S.actPt c₁.center) = (S.scale * c₁.rad) * (S.scale * c₁.rad)
        rw [similarity_distSq, hp1]
        change S.scale * S.scale * (c₁.rad * c₁.rad) = (S.scale * c₁.rad) * (S.scale * c₁.rad)
        ring
      · change distSq F (S.actPt p) (S.actPt c₂.center) = (S.scale * c₂.rad) * (S.scale * c₂.rad)
        rw [similarity_distSq, hp2]
        change S.scale * S.scale * (c₂.rad * c₂.rad) = (S.scale * c₂.rad) * (S.scale * c₂.rad)
        ring
      · change distSq F (S.actPt p) (S.actPt c₃.center) = (S.scale * c₃.rad) * (S.scale * c₃.rad)
        rw [similarity_distSq, hp3]
        change S.scale * S.scale * (c₃.rad * c₃.rad) = (S.scale * c₃.rad) * (S.scale * c₃.rad)
        ring
  · intro F c₁ c₂
    let := fieldOf F
    let := orderOf F
    let := orderedOf F
    change distSq F c₁.center c₂.center - sqF F (subF F c₁.rad c₂.rad) = 0 ↔ _
    rw [sub_eq_zero]
    constructor
    · intro hd
      rcases lt_trichotomy c₂.rad c₁.rad with h | h | h
      · exact Or.inl ⟨(lt_iff F _ _).mp h, hd⟩
      · have h0 : distSq F c₁.center c₂.center = 0 := by
          rw [hd, h]; change (c₁.rad - c₁.rad) * (c₁.rad - c₁.rad) = 0; ring
        change (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx) + (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy) = 0 at h0
        obtain ⟨hx, hy⟩ := sq_add_sq_eq_zero.mp h0
        exact Or.inr (Or.inr ⟨sub_eq_zero.mp hx, sub_eq_zero.mp hy, h.symm⟩)
      · exact Or.inr (Or.inl ⟨(lt_iff F _ _).mp h, hd⟩)
    · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨hx, hy, hr⟩)
      · exact h
      · exact h
      · change (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx) + (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy) =
          (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad)
        rw [hx, hy, hr]
        ring
  · intro F n C hreg
    let := fieldOf F
    let := orderOf F
    let := orderedOf F
    have hnear_mono : ∀ (e e' : F.carrier), e' ≤ e → ∀ c c' : Circle F,
        CircleNear e' c c' → CircleNear e c c' := by
      intro e e' hee c c' ⟨a1, a2, a3, a4, a5, a6⟩
      have b1 : -e' < c'.cx - c.cx := (lt_iff F _ _).mpr a1
      have b2 : c'.cx - c.cx < e' := (lt_iff F _ _).mpr a2
      have b3 : -e' < c'.cy - c.cy := (lt_iff F _ _).mpr a3
      have b4 : c'.cy - c.cy < e' := (lt_iff F _ _).mpr a4
      have b5 : -e' < c'.rad - c.rad := (lt_iff F _ _).mpr a5
      have b6 : c'.rad - c.rad < e' := (lt_iff F _ _).mpr a6
      have g1 : -e < c'.cx - c.cx := by linarith
      have g2 : c'.cx - c.cx < e := by linarith
      have g3 : -e < c'.cy - c.cy := by linarith
      have g4 : c'.cy - c.cy < e := by linarith
      have g5 : -e < c'.rad - c.rad := by linarith
      have g6 : c'.rad - c.rad < e := by linarith
      exact ⟨(lt_iff F _ _).mp g1, (lt_iff F _ _).mp g2,
             (lt_iff F _ _).mp g3, (lt_iff F _ _).mp g4,
             (lt_iff F _ _).mp g5, (lt_iff F _ _).mp g6⟩
    have hrow : ∀ i : Fin n, ∃ e : F.carrier, 0 < e ∧
        ∀ j : Fin n, i ≠ j → ∀ C' : Fin n → Circle F,
          (∀ k, CircleNear e (C k) (C' k)) → ∀ r : Rel2, HasRel2 (C i) (C j) r → HasRel2 (C' i) (C' j) r := by
      intro i
      refine exists_min_pos (m := n)
        (fun j e => i ≠ j → ∀ C' : Fin n → Circle F,
          (∀ k, CircleNear e (C k) (C' k)) → ∀ r : Rel2, HasRel2 (C i) (C j) r → HasRel2 (C' i) (C' j) r)
        (fun j e e' _ hee hP hij C' hnear => hP hij C' fun k => hnear_mono e e' hee _ _ (hnear k))
        (fun j => ?_)
      by_cases hij : i = j
      · exact ⟨1, zero_lt_one, fun hne => False.elim (hne hij)⟩
      · obtain ⟨e, he, hst⟩ := pair_near_stable F (C i) (C j) (hreg.1 i j hij)
        exact ⟨e, (lt_iff F _ _).mpr he, fun _ C' hnear r hr => hst (C' i) (C' j) (hnear i) (hnear j) r hr⟩
    refine exists_min_pos (m := n)
      (fun i e => ∀ C' : Fin n → Circle F, (∀ k, CircleNear e (C k) (C' k)) →
        ∀ j : Fin n, ∀ r : Rel2, i ≠ j → HasRel2 (C i) (C j) r → HasRel2 (C' i) (C' j) r)
      (fun i e e' _ hee hP C' hnear => hP C' fun k => hnear_mono e e' hee _ _ (hnear k))
      (fun i => ?_) |> fun ⟨eps, heps, hall⟩ =>
        ⟨eps, (lt_iff F _ _).mp heps, fun C' hnear i j r hij hr => hall i C' hnear j r hij hr⟩
    obtain ⟨e, he, hP⟩ := hrow i
    exact ⟨e, he, fun C' hnear j r hij hr => hP j hij C' hnear r hr⟩

/-! ### ConnectedLabels -/

lemma connected_labels : ConnectedLabels := by
  intro F n T U C hconn hcont hreg t u i j r hij hrel
  let P : T → Prop := fun s => HasRel2 (C s i) (C s j) r
  have hopen : LocOpen T U P := by
    intro s hs
    obtain ⟨eps, heps, hstab⟩ := pillar3.2.2 F n (C s) (hreg s)
    obtain ⟨V, hUV, hVs, hnear⟩ := hcont s eps heps
    exact ⟨V, hUV, hVs, fun w hw => hstab (C w) (hnear w hw) i j r hij hs⟩
  have hclosed : LocOpen T U (fun s => ¬ P s) := by
    intro s hns
    obtain ⟨eps, heps, hstab⟩ := pillar3.2.2 F n (C s) (hreg s)
    obtain ⟨V, hUV, hVs, hnear⟩ := hcont s eps heps
    refine ⟨V, hUV, hVs, fun w hw hwP => hns ?_⟩
    obtain ⟨r0, hr0, huniq⟩ := (pillar1 F (C s i) (C s j)).2.2.2.1
    have hw0 := hstab (C w) (hnear w hw) i j r0 hij hr0
    have huniq_w := (pillar1 F (C w i) (C w j)).2.2.2.1
    obtain ⟨rw, hrw, huw⟩ := huniq_w
    have heq : r = r0 := (huw r hwP).trans (huw r0 hw0).symm
    dsimp only [P]
    rw [heq]
    exact hr0
  exact hconn P hopen hclosed t u hrel

/-! ### Pillar 4 -/

def F16List (a : Fin 16) : Fin 3 → Fin 3 → Bool :=
  match a.val with
  | 0  => fun _ _ => false
  | 1  => fun i j => i == 0 && j == 1
  | 2  => fun i j => i == 0 && j == 2
  | 3  => fun i j => i == 1 && j == 0
  | 4  => fun i j => i == 1 && j == 2
  | 5  => fun i j => i == 2 && j == 0
  | 6  => fun i j => i == 2 && j == 1
  | 7  => fun i j => i == 0 && (j == 1 || j == 2)
  | 8  => fun i j => i == 1 && (j == 0 || j == 2)
  | 9  => fun i j => i == 2 && (j == 0 || j == 1)
  | 10 => fun i j => (i == 0 && (j == 1 || j == 2)) || (i == 1 && j == 2)
  | 11 => fun i j => (i == 0 && (j == 1 || j == 2)) || (i == 2 && j == 1)
  | 12 => fun i j => (i == 1 && (j == 0 || j == 2)) || (i == 0 && j == 2)
  | 13 => fun i j => (i == 1 && (j == 0 || j == 2)) || (i == 2 && j == 0)
  | 14 => fun i j => (i == 2 && (j == 0 || j == 1)) || (i == 0 && j == 1)
  | _  => fun i j => (i == 2 && (j == 0 || j == 1)) || (i == 1 && j == 0)

abbrev ratCircle (x y r : Rat) (hr : 0 < r) : Circle ratOF :=
  ⟨x, y, r, hr⟩

def fin3 {α : Type} (a b c : α) : Fin 3 → α
  | 0 => a
  | 1 => b
  | _ => c

def C16 (a : Fin 16) : Fin 3 → Circle ratOF :=
  match a.val with
  | 0  => fin3 (ratCircle 0 0 1 (by decide)) (ratCircle 3 0 1 (by decide)) (ratCircle 6 0 1 (by decide))
  | 1  => fin3 (ratCircle 0 0 2 (by decide)) (ratCircle 0 0 1 (by decide)) (ratCircle 4 0 1 (by decide))
  | 2  => fin3 (ratCircle 0 0 2 (by decide)) (ratCircle 4 0 1 (by decide)) (ratCircle 0 0 1 (by decide))
  | 3  => fin3 (ratCircle 0 0 1 (by decide)) (ratCircle 0 0 2 (by decide)) (ratCircle 4 0 1 (by decide))
  | 4  => fin3 (ratCircle 4 0 1 (by decide)) (ratCircle 0 0 2 (by decide)) (ratCircle 0 0 1 (by decide))
  | 5  => fin3 (ratCircle 0 0 1 (by decide)) (ratCircle 4 0 1 (by decide)) (ratCircle 0 0 2 (by decide))
  | 6  => fin3 (ratCircle 4 0 1 (by decide)) (ratCircle 0 0 1 (by decide)) (ratCircle 0 0 2 (by decide))
  | 7  => fin3 (ratCircle 0 0 5 (by decide)) (ratCircle (-2) 0 1 (by decide)) (ratCircle 2 0 1 (by decide))
  | 8  => fin3 (ratCircle (-2) 0 1 (by decide)) (ratCircle 0 0 5 (by decide)) (ratCircle 2 0 1 (by decide))
  | 9  => fin3 (ratCircle (-2) 0 1 (by decide)) (ratCircle 2 0 1 (by decide)) (ratCircle 0 0 5 (by decide))
  | 10 => fin3 (ratCircle 0 0 3 (by decide)) (ratCircle 0 0 2 (by decide)) (ratCircle 0 0 1 (by decide))
  | 11 => fin3 (ratCircle 0 0 3 (by decide)) (ratCircle 0 0 1 (by decide)) (ratCircle 0 0 2 (by decide))
  | 12 => fin3 (ratCircle 0 0 2 (by decide)) (ratCircle 0 0 3 (by decide)) (ratCircle 0 0 1 (by decide))
  | 13 => fin3 (ratCircle 0 0 1 (by decide)) (ratCircle 0 0 3 (by decide)) (ratCircle 0 0 2 (by decide))
  | 14 => fin3 (ratCircle 0 0 2 (by decide)) (ratCircle 0 0 1 (by decide)) (ratCircle 0 0 3 (by decide))
  | _  => fin3 (ratCircle 0 0 1 (by decide)) (ratCircle 0 0 2 (by decide)) (ratCircle 0 0 3 (by decide))

def tupleToFun (t : Bool × Bool × Bool × Bool × Bool × Bool) : Fin 3 → Fin 3 → Bool
  | 0, 1 => t.1
  | 0, 2 => t.2.1
  | 1, 0 => t.2.2.1
  | 1, 2 => t.2.2.2.1
  | 2, 0 => t.2.2.2.2.1
  | 2, 1 => t.2.2.2.2.2
  | _, _ => false

def funToTuple (f : Fin 3 → Fin 3 → Bool) : Bool × Bool × Bool × Bool × Bool × Bool :=
  (f 0 1, f 0 2, f 1 0, f 1 2, f 2 0, f 2 1)

def boolLaminarCheck (t : Bool × Bool × Bool × Bool × Bool × Bool) : Bool :=
  let f := tupleToFun t
  (decide (∀ i j k : Fin 3, f i j = true → f j k = true → f i k = true)) &&
  (decide (∀ i j k : Fin 3, f i k = true → f j k = true → i ≠ j → f i j = true ∨ f j i = true))

def findIdx16 (t : Bool × Bool × Bool × Bool × Bool × Bool) : Fin 16 :=
  match t with
  | (false, false, false, false, false, false) => 0
  | (true, false, false, false, false, false) => 1
  | (false, true, false, false, false, false) => 2
  | (false, false, true, false, false, false) => 3
  | (false, false, false, true, false, false) => 4
  | (false, false, false, false, true, false) => 5
  | (false, false, false, false, false, true) => 6
  | (true, true, false, false, false, false) => 7
  | (false, false, true, true, false, false) => 8
  | (false, false, false, false, true, true) => 9
  | (true, true, false, true, false, false) => 10
  | (true, true, false, false, false, true) => 11
  | (false, true, true, true, false, false) => 12
  | (false, false, true, true, true, false) => 13
  | (true, false, false, false, true, true) => 14
  | (false, false, true, false, true, true) => 15
  | _ => 0

lemma findIdx16_spec :
    ∀ b01 b02 b10 b12 b20 b21 : Bool,
      boolLaminarCheck (b01, b02, b10, b12, b20, b21) = true →
      funToTuple (F16List (findIdx16 (b01, b02, b10, b12, b20, b21))) = (b01, b02, b10, b12, b20, b21) := by
  decide

lemma C16_disj_all : ∀ a : Fin 16, ∀ i j : Fin 3, i ≠ j →
    HasRel2 (C16 a i) (C16 a j) .extDisj ∨
    HasRel2 (C16 a i) (C16 a j) .nested12 ∨
    HasRel2 (C16 a i) (C16 a j) .nested21 := by
  dsimp only [HasRel2, distSq, sqF, subF, Circle.center, ratOF]
  decide +kernel

lemma C16_nest_all : ∀ a : Fin 16, ∀ i j : Fin 3,
    HasRel2 (C16 a i) (C16 a j) .nested12 ↔ F16List a i j = true := by
  dsimp only [HasRel2, distSq, sqF, subF, Circle.center, ratOF]
  decide +kernel

lemma F16_inj : ∀ a b : Fin 16, (∀ i j, F16List a i j = F16List b i j) → a = b := by
  decide

lemma F16_lam : ∀ a : Fin 16,
    (∀ i, F16List a i i = false) ∧
    (∀ i j k, F16List a i j = true → F16List a j k = true → F16List a i k = true) ∧
    (∀ i j k, F16List a i k = true → F16List a j k = true → i ≠ j →
      F16List a i j = true ∨ F16List a j i = true) := by
  decide

lemma pillar4 : Pillar4ExactEnumerationAndWallCrossing := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F n C hdisj
    let := fieldOf F
    let := orderOf F
    let := orderedOf F
    have hdot_bound : ∀ u1 u2 w1 w2 A B : F.carrier, 0 < A → 0 < B →
        u1 * u1 + u2 * u2 < A * A → w1 * w1 + w2 * w2 < B * B →
        -(A * B) < u1 * w1 + u2 * w2 ∧ u1 * w1 + u2 * w2 < A * B := by
      intro u1 u2 w1 w2 A B hA hB hu hw
      have hcs := cauchy_schwarz_2d u1 u2 w1 w2
      have hAB : (u1 * u1 + u2 * u2) * (w1 * w1 + w2 * w2) < (A * B) * (A * B) := by
        have h1 : 0 ≤ u1 * u1 + u2 * u2 := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
        have h2 : 0 ≤ w1 * w1 + w2 * w2 := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
        nlinarith
      exact abs_lt_of_sq_lt_sq (mul_pos hA hB) (lt_of_le_of_lt hcs hAB)
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      exact F.lt_irrefl (C i).rad hi.1
    · intro i j k ⟨hij_r0, hij_d0⟩ ⟨hjk_r0, hjk_d0⟩
      have hij_r : (C j).rad < (C i).rad := (lt_iff F _ _).mpr hij_r0
      have hjk_r : (C k).rad < (C j).rad := (lt_iff F _ _).mpr hjk_r0
      have hij_d : distSq F (C i).center (C j).center <
          ((C i).rad - (C j).rad) * ((C i).rad - (C j).rad) := (lt_iff F _ _).mpr hij_d0
      have hjk_d : distSq F (C j).center (C k).center <
          ((C j).rad - (C k).rad) * ((C j).rad - (C k).rad) := (lt_iff F _ _).mpr hjk_d0
      refine ⟨(lt_iff F _ _).mp (lt_trans hjk_r hij_r), (lt_iff F _ _).mp ?_⟩
      set u1 := (C i).cx - (C j).cx
      set u2 := (C i).cy - (C j).cy
      set w1 := (C j).cx - (C k).cx
      set w2 := (C j).cy - (C k).cy
      have hA : 0 < (C i).rad - (C j).rad := sub_pos.mpr hij_r
      have hB : 0 < (C j).rad - (C k).rad := sub_pos.mpr hjk_r
      have hu : u1 * u1 + u2 * u2 < ((C i).rad - (C j).rad) * ((C i).rad - (C j).rad) := hij_d
      have hw : w1 * w1 + w2 * w2 < ((C j).rad - (C k).rad) * ((C j).rad - (C k).rad) := hjk_d
      obtain ⟨_, hdot⟩ := hdot_bound u1 u2 w1 w2 _ _ hA hB hu hw
      change ((C i).cx - (C k).cx) * ((C i).cx - (C k).cx) +
        ((C i).cy - (C k).cy) * ((C i).cy - (C k).cy) <
        ((C i).rad - (C k).rad) * ((C i).rad - (C k).rad)
      have hx : (C i).cx - (C k).cx = u1 + w1 := by dsimp [u1, w1]; ring
      have hy : (C i).cy - (C k).cy = u2 + w2 := by dsimp [u2, w2]; ring
      rw [hx, hy]
      nlinarith [show (u1 + w1) * (u1 + w1) + (u2 + w2) * (u2 + w2) =
        (u1 * u1 + u2 * u2) + (w1 * w1 + w2 * w2) + 2 * (u1 * w1 + u2 * w2) by ring,
        show ((C i).rad - (C k).rad) * ((C i).rad - (C k).rad) =
          ((C i).rad - (C j).rad) * ((C i).rad - (C j).rad) +
          ((C j).rad - (C k).rad) * ((C j).rad - (C k).rad) +
          2 * (((C i).rad - (C j).rad) * ((C j).rad - (C k).rad)) by ring]
    · intro i j k ⟨hik_r0, hik_d0⟩ ⟨hjk_r0, hjk_d0⟩ hij
      have hik_r : (C k).rad < (C i).rad := (lt_iff F _ _).mpr hik_r0
      have hjk_r : (C k).rad < (C j).rad := (lt_iff F _ _).mpr hjk_r0
      have hik_d : distSq F (C i).center (C k).center <
          ((C i).rad - (C k).rad) * ((C i).rad - (C k).rad) := (lt_iff F _ _).mpr hik_d0
      have hjk_d : distSq F (C j).center (C k).center <
          ((C j).rad - (C k).rad) * ((C j).rad - (C k).rad) := (lt_iff F _ _).mpr hjk_d0
      rcases hdisj i j hij with hext0 | h12 | h21
      · exfalso
        have hext : ((C i).rad + (C j).rad) * ((C i).rad + (C j).rad) <
            ((C i).cx - (C j).cx) * ((C i).cx - (C j).cx) +
            ((C i).cy - (C j).cy) * ((C i).cy - (C j).cy) := (lt_iff F _ _).mpr hext0
        set u1 := (C i).cx - (C k).cx
        set u2 := (C i).cy - (C k).cy
        set w1 := (C j).cx - (C k).cx
        set w2 := (C j).cy - (C k).cy
        have hA : 0 < (C i).rad - (C k).rad := sub_pos.mpr hik_r
        have hB : 0 < (C j).rad - (C k).rad := sub_pos.mpr hjk_r
        have hu : u1 * u1 + u2 * u2 < ((C i).rad - (C k).rad) * ((C i).rad - (C k).rad) := hik_d
        have hw : w1 * w1 + w2 * w2 < ((C j).rad - (C k).rad) * ((C j).rad - (C k).rad) := hjk_d
        obtain ⟨hdot, _⟩ := hdot_bound u1 u2 w1 w2 _ _ hA hB hu hw
        have hx : (C i).cx - (C j).cx = u1 - w1 := by dsimp [u1, w1]; ring
        have hy : (C i).cy - (C j).cy = u2 - w2 := by dsimp [u2, w2]; ring
        rw [hx, hy] at hext
        have hlt1 : (u1 - w1) * (u1 - w1) + (u2 - w2) * (u2 - w2) <
            ((C i).rad + (C j).rad - 2 * (C k).rad) * ((C i).rad + (C j).rad - 2 * (C k).rad) := by
          nlinarith [show (u1 - w1) * (u1 - w1) + (u2 - w2) * (u2 - w2) =
            (u1 * u1 + u2 * u2) + (w1 * w1 + w2 * w2) - 2 * (u1 * w1 + u2 * w2) by ring,
            show ((C i).rad + (C j).rad - 2 * (C k).rad) * ((C i).rad + (C j).rad - 2 * (C k).rad) =
              ((C i).rad - (C k).rad) * ((C i).rad - (C k).rad) +
              ((C j).rad - (C k).rad) * ((C j).rad - (C k).rad) +
              2 * (((C i).rad - (C k).rad) * ((C j).rad - (C k).rad)) by ring]
        have hrk : (0 : F.carrier) < (C k).rad := (lt_iff F _ _).mpr (C k).rad_pos
        have hlt2 : ((C i).rad + (C j).rad - 2 * (C k).rad) * ((C i).rad + (C j).rad - 2 * (C k).rad) <
            ((C i).rad + (C j).rad) * ((C i).rad + (C j).rad) := by nlinarith
        linarith
      · exact Or.inl h12
      · refine Or.inr ⟨h21.1, (lt_iff F _ _).mp ?_⟩
        have h21d : distSq F (C i).center (C j).center <
            ((C i).rad - (C j).rad) * ((C i).rad - (C j).rad) := (lt_iff F _ _).mpr h21.2
        have h1 : distSq F (C j).center (C i).center = distSq F (C i).center (C j).center := by
          change ((C j).cx - (C i).cx) * ((C j).cx - (C i).cx) + ((C j).cy - (C i).cy) * ((C j).cy - (C i).cy) =
            ((C i).cx - (C j).cx) * ((C i).cx - (C j).cx) + ((C i).cy - (C j).cy) * ((C i).cy - (C j).cy)
          ring
        have h2 : ((C j).rad - (C i).rad) * ((C j).rad - (C i).rad) =
            ((C i).rad - (C j).rad) * ((C i).rad - (C j).rad) := by ring
        change distSq F (C j).center (C i).center < ((C j).rad - (C i).rad) * ((C j).rad - (C i).rad)
        rw [h1, h2]; exact h21d
  · intro r
    cases r
    · exact ⟨ratCircle 0 0 1 (by decide), ratCircle 3 0 1 (by decide),
        by dsimp only [HasRel2, distSq, sqF, subF, Circle.center, ratCircle, ratOF]; decide +kernel⟩
    · exact ⟨ratCircle 0 0 2 (by decide), ratCircle 2 0 2 (by decide),
        by dsimp only [HasRel2, distSq, sqF, subF, Circle.center, ratCircle, ratOF]; decide +kernel⟩
    · exact ⟨ratCircle 0 0 2 (by decide), ratCircle 0 0 1 (by decide),
        by dsimp only [HasRel2, distSq, sqF, subF, Circle.center, ratCircle, ratOF]; decide +kernel⟩
    · exact ⟨ratCircle 0 0 1 (by decide), ratCircle 0 0 2 (by decide),
        by dsimp only [HasRel2, distSq, sqF, subF, Circle.center, ratCircle, ratOF]; decide +kernel⟩
    · exact ⟨ratCircle 0 0 1 (by decide), ratCircle 2 0 1 (by decide),
        by dsimp only [HasRel2, distSq, sqF, subF, Circle.center, ratCircle, ratOF]; decide +kernel⟩
    · exact ⟨ratCircle 0 0 2 (by decide), ratCircle 1 0 1 (by decide),
        by dsimp only [HasRel2, distSq, sqF, subF, Circle.center, ratCircle, ratOF]; decide +kernel⟩
    · exact ⟨ratCircle 1 0 1 (by decide), ratCircle 0 0 2 (by decide),
        by dsimp only [HasRel2, distSq, sqF, subF, Circle.center, ratCircle, ratOF]; decide +kernel⟩
    · exact ⟨ratCircle 0 0 1 (by decide), ratCircle 0 0 1 (by decide),
        by dsimp only [HasRel2, distSq, sqF, subF, Circle.center, ratCircle, ratOF]; decide +kernel⟩
  · refine ⟨fun r => by cases r <;> decide, by decide, by decide, by decide, by decide⟩
  · refine ⟨F16List, F16_inj, F16_lam, ?_, ?_⟩
    · intro f hf
      have hchk : boolLaminarCheck (funToTuple f) = true := by
        dsimp [boolLaminarCheck]
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        have htf : ∀ i j : Fin 3, tupleToFun (funToTuple f) i j = f i j := by
          intro i j
          fin_cases i <;> fin_cases j <;> first | rfl | exact (hf.1 _).symm
        constructor
        · intro i j k h1 h2; simp only [htf] at h1 h2 ⊢; exact hf.2.1 i j k h1 h2
        · intro i j k h1 h2 hij; simp only [htf] at h1 h2 ⊢; exact hf.2.2 i j k h1 h2 hij
      have hspec := findIdx16_spec (f 0 1) (f 0 2) (f 1 0) (f 1 2) (f 2 0) (f 2 1) hchk
      refine ⟨findIdx16 (funToTuple f), fun i j => ?_⟩
      have h0 := congrArg (fun p => p.1) hspec
      have h1 := congrArg (fun p => p.2.1) hspec
      have h2 := congrArg (fun p => p.2.2.1) hspec
      have h3 := congrArg (fun p => p.2.2.2.1) hspec
      have h4 := congrArg (fun p => p.2.2.2.2.1) hspec
      have h5 := congrArg (fun p => p.2.2.2.2.2) hspec
      fin_cases i <;> fin_cases j
      · exact (hf.1 0).trans ((F16_lam _).1 0).symm
      · exact h0.symm
      · exact h1.symm
      · exact h2.symm
      · exact (hf.1 1).trans ((F16_lam _).1 1).symm
      · exact h3.symm
      · exact h4.symm
      · exact h5.symm
      · exact (hf.1 2).trans ((F16_lam _).1 2).symm
    · intro a
      exact ⟨C16 a, C16_disj_all a, C16_nest_all a⟩
  · let c₁ := ratCircle 0 0 5 (by decide)
    let c₂ := ratCircle 6 0 5 (by decide)
    let c₃ := ratCircle 3 1 3 (by decide)
    let c₃Neg := ratCircle 3 1 4 (by decide)
    let c₃Pos := ratCircle 3 1 2 (by decide)
    have hdetN : centerDet c₁ c₂ c₃Neg ≠ ratOF.zero := by
      dsimp only [centerDet, subF, ratCircle, ratOF]; decide +kernel
    have hdetP : centerDet c₁ c₂ c₃Pos ≠ ratOF.zero := by
      dsimp only [centerDet, subF, ratCircle, ratOF]; decide +kernel
    have hltN : ratOF.lt (circlePower c₁ (radicalCenter c₁ c₂ c₃Neg)) ratOF.zero := by
      dsimp only [circlePower, radicalCenter, radicalRHS, distSq, sqF, subF, twoF, Circle.center, ratCircle, ratOF]
      decide +kernel
    have hltP : ratOF.lt ratOF.zero (circlePower c₁ (radicalCenter c₁ c₂ c₃Pos)) := by
      dsimp only [circlePower, radicalCenter, radicalRHS, distSq, sqF, subF, twoF, Circle.center, ratCircle, ratOF]
      decide +kernel
    refine ⟨c₁, c₂, c₃, c₃Neg, c₃Pos,
      by dsimp only [centerDet, subF, ratCircle, ratOF]; decide +kernel,
      by dsimp only [HasRel2, distSq, sqF, subF, Circle.center, ratCircle, ratOF]; decide +kernel,
      by dsimp only [HasRel2, distSq, sqF, subF, Circle.center, ratCircle, ratOF]; decide +kernel,
      by dsimp only [HasRel2, distSq, sqF, subF, Circle.center, ratCircle, ratOF]; decide +kernel,
      ⟨((3 : Rat), (4 : Rat)),
        by dsimp only [OnCircle, distSq, sqF, subF, Circle.center, ratCircle, ratOF]; decide +kernel,
        by dsimp only [OnCircle, distSq, sqF, subF, Circle.center, ratCircle, ratOF]; decide +kernel,
        by dsimp only [OnCircle, distSq, sqF, subF, Circle.center, ratCircle, ratOF]; decide +kernel⟩,
      by dsimp only [HasRel2, distSq, sqF, subF, Circle.center, ratCircle, ratOF]; decide +kernel,
      by dsimp only [HasRel2, distSq, sqF, subF, Circle.center, ratCircle, ratOF]; decide +kernel,
      hltN, ?_,
      by dsimp only [HasRel2, distSq, sqF, subF, Circle.center, ratCircle, ratOF]; decide +kernel,
      by dsimp only [HasRel2, distSq, sqF, subF, Circle.center, ratCircle, ratOF]; decide +kernel,
      hltP, ?_⟩
    · intro htriple
      have heq := ((pillar2 ratOF c₁ c₂ c₃Neg).2 hdetN).2.2.1.mp htriple
      rw [heq] at hltN
      exact Rat.lt_irrefl hltN
    · intro htriple
      have heq := ((pillar2 ratOF c₁ c₂ c₃Pos).2 hdetP).2.2.1.mp htriple
      rw [heq] at hltP
      exact Rat.lt_irrefl hltP

end OMA.P_mo_292671

theorem OMA.solution : type_of% @OMA.S_mo_292671.main :=
  ⟨OMA.P_mo_292671.connected_labels,
   OMA.P_mo_292671.pillar1,
   OMA.P_mo_292671.pillar2,
   OMA.P_mo_292671.pillar3,
   OMA.P_mo_292671.pillar4⟩
