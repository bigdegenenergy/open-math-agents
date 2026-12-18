import OMAStatements.S_mo_97058
import Mathlib

open OMA.S_mo_97058

namespace OMA.P_mo_97058

noncomputable instance (K : KField) : Field K.α := by
  classical
  letI : Add K.α := ⟨K.add⟩
  letI : Mul K.α := ⟨K.mul⟩
  letI : Neg K.α := ⟨K.neg⟩
  letI : Zero K.α := ⟨K.zero⟩
  letI : One K.α := ⟨K.one⟩
  letI : Inv K.α := ⟨fun x => if x = K.zero then K.zero else K.inv x⟩
  exact Field.ofMinimalAxioms _ K.add_assoc K.zero_add K.add_left_neg K.mul_assoc
    K.mul_comm K.one_mul (fun a ha => by
      change K.mul a (if a = K.zero then K.zero else K.inv a) = K.one
      rw [if_neg (show a ≠ K.zero from ha), K.mul_inv_cancel a ha])
    (by change (if K.zero = K.zero then K.zero else K.inv K.zero) = K.zero; simp)
    K.left_distrib ⟨K.one, K.zero, K.one_ne_zero⟩

variable {K : KField}

@[simp] theorem kadd (a b : K.α) : K.add a b = a + b := rfl
@[simp] theorem kmul (a b : K.α) : K.mul a b = a * b := rfl
@[simp] theorem kzero : K.zero = (0 : K.α) := rfl
@[simp] theorem kone : K.one = (1 : K.α) := rfl
@[simp] theorem kneg (a : K.α) : K.neg a = -a := rfl

theorem samePt {p q : ConifoldPt K} (hx : p.x = q.x) (hy : p.y = q.y)
    (hz : p.z = q.z) (hw : p.w = q.w) : p = q := by
  cases p; cases q; simp_all

theorem fixedCoord {l x : K.α} (hl : l ≠ 1) (h : l * x = x) : x = 0 := by
  by_contra hx
  exact hl (mul_right_cancel₀ hx (h.trans (one_mul x).symm))

theorem scaleZero {c a b : K.α} (hc : c ≠ K.zero) (h : b = K.mul c a) :
    a = K.zero ↔ b = K.zero := by
  have hc' : c ≠ 0 := hc
  simpa [h, mul_eq_zero, hc']

theorem projRow {a b u v : K.α} (hab : a ≠ 0 ∨ b ≠ 0) (huv : u ≠ 0 ∨ v ≠ 0)
    (h : a * v = b * u) : ProjEq K a b u v := by
  have scale {a b u v : K.α} (ha : a ≠ 0) (hn : u ≠ 0 ∨ v ≠ 0)
      (he : a * v = b * u) : ∃ c : K.α, c ≠ 0 ∧ u = c * a ∧ v = c * b := by
    have hu : u ≠ 0 := by
      intro hu
      rw [hu, mul_zero] at he
      exact hn.elim (fun hh => hh hu) (fun hh => hh ((mul_eq_zero.mp he).resolve_left ha))
    refine ⟨u / a, div_ne_zero hu ha, (div_mul_cancel₀ u ha).symm, ?_⟩
    apply mul_left_cancel₀ ha
    rw [he, ← mul_assoc, mul_comm a (u / a), div_mul_cancel₀ u ha, mul_comm]
  rcases hab with ha | hb
  · exact scale ha huv h
  · obtain ⟨c, hc, hv, hu⟩ := scale hb huv.symm h.symm
    exact ⟨c, hc, hu, hv⟩

theorem choosePair (x y z w : K.α) (h : x * y = z * w)
    (hs : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) :
    ∃ u v, (u ≠ 0 ∨ v ≠ 0) ∧ x * v = z * u ∧ w * v = y * u ∧
      ∀ a b, (a ≠ 0 ∨ b ≠ 0) → x * b = z * a → w * b = y * a → ProjEq K u v a b := by
  classical
  by_cases hr : x ≠ 0 ∨ z ≠ 0
  · exact ⟨x, z, hr, mul_comm .., (mul_comm w z).trans (h.symm.trans (mul_comm x y)),
      fun _ _ hn he _ => projRow hr hn he⟩
  · have hs' : w ≠ 0 ∨ y ≠ 0 := by tauto
    exact ⟨w, y, hs', h, mul_comm .., fun _ _ hn _ he => projRow hs' hn he⟩

theorem evalCongr {p q : Poly} (h : polyEq p q) : polyEvalNegOne p = polyEvalNegOne q := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => rfl
    | cons b q ih =>
      have hb : b = 0 := (h 0).symm
      have ht : 0 = polyEvalNegOne q := ih (fun k => h (k + 1))
      simp [polyEvalNegOne, hb, ← ht]
  | cons a p ih =>
    cases q with
    | nil =>
      have ha : a = 0 := h 0
      have ht : polyEvalNegOne p = 0 := ih (q := []) (fun k => h (k + 1))
      simp [polyEvalNegOne, ha, ht]
    | cons b q =>
      have hab : a = b := h 0
      have ht : polyEvalNegOne p = polyEvalNegOne q := ih (fun k => h (k + 1))
      simp [polyEvalNegOne, hab, ht]

theorem evalAdd (p q : Poly) :
    polyEvalNegOne (polyAdd p q) = polyEvalNegOne p + polyEvalNegOne q := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEvalNegOne]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyEvalNegOne]
    | cons b q => simp only [polyAdd, polyEvalNegOne, ih]; omega

theorem evalShift (n : Nat) (p : Poly) :
    polyEvalNegOne (polyShift (2 * n) p) = polyEvalNegOne p := by
  induction n with
  | zero => rfl
  | succ n => simp [Nat.mul_succ, polyShift, polyEvalNegOne, *]

theorem evalBB (ds : List BBComponent) : polyEvalNegOne (bbPoincare ds) = fixedEuler ds := by
  induction ds with
  | nil => rfl
  | cons c ds ih =>
    simp only [fixedEuler] at ih ⊢
    simp only [bbPoincare, fixedBetti, evalAdd, evalShift, ih]

theorem isolatedBetti (ds : List BBComponent) (h : AllIsolated ds) :
    polyEq (fixedBetti ds) [(ds.length : Int)] := by
  induction ds with
  | nil => intro k; cases k <;> rfl
  | cons c ds ih =>
    have hc := h c List.mem_cons_self
    have ht := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    intro k
    change polyCoeff (polyAdd c.betti (fixedBetti ds)) k = _
    rw [hc]
    cases hh : fixedBetti ds with
    | nil =>
      have hz := ht 0
      rw [hh] at hz
      cases k <;> simp_all [polyAdd, polyCoeff] <;> omega
    | cons a p =>
      rw [hh] at ht
      cases k with
      | zero =>
        have ha := ht 0
        simp only [polyCoeff] at ha
        simp [polyAdd, polyCoeff, ha, add_comm]
      | succ k => exact ht (k + 1)

end OMA.P_mo_97058

open OMA.P_mo_97058

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_97058.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let K : KField := ⟨ℚ, 0, 1, (· + ·), Neg.neg, (· * ·), Inv.inv,
      add_assoc, add_comm, zero_add, neg_add_cancel, mul_assoc, mul_comm, one_mul,
      mul_add, fun _ ha => mul_inv_cancel₀ ha, one_ne_zero⟩
    exact ⟨K, 2, by change (2 : ℚ) ≠ 0 ∧ (2 : ℚ) ≠ 1; norm_num⟩
  · intro K ⟨l, hl₀, hl₁⟩
    have px {q : ConifoldPt K} (h : actX K l q = q) : q.x = K.zero ∧ q.z = K.zero :=
      ⟨fixedCoord hl₁ (congrArg ConifoldPt.x h), fixedCoord hl₁ (congrArg ConifoldPt.z h)⟩
    have fixPt (m : K.α) {p : ConifoldPt K} (hx : p.x = K.zero) (hz : p.z = K.zero) :
        actX K m p = p := samePt (by simp [actX, hx]) rfl (by simp [actX, hz]) rfl
    let linePt (u v : K.α) (hn : u ≠ K.zero ∨ v ≠ K.zero) : Y1Pt K :=
      ⟨conifoldOrigin K, u, v, hn, by simp [conifoldOrigin], by simp [conifoldOrigin]⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c hc
      have hi := K.mul_inv_cancel (K.mul c c) (mul_ne_zero hc hc)
      simp only [kmul, kone] at hi
      simp [flopTransitionJacDet, det3x3, ksub, ← mul_assoc, hi]
    · intro p hs
      obtain ⟨u,v,hn,he,hf,hu⟩ := choosePair p.x p.y p.z p.w p.eq_cone hs
      obtain ⟨s,t,hm,hg,hh,hv⟩ :=
        choosePair p.x p.y p.w p.z (p.eq_cone.trans (K.mul_comm p.z p.w))
          (by unfold isSmoothPt at hs; tauto)
      refine ⟨⟨⟨p,u,v,hn,he,hf⟩, rfl, ?_⟩, ⟨⟨p,s,t,hm,hg,hh⟩, rfl, ?_⟩⟩
      · rintro ⟨p',a,b,hne,h₁,h₂⟩ hp
        change p' = p at hp
        subst p'
        exact ⟨rfl, hu a b hne h₁ h₂⟩
      · rintro ⟨p',a,b,hne,h₁,h₂⟩ hp
        change p' = p at hp
        subst p'
        exact ⟨rfl, hv a b hne h₁ h₂⟩
    · intro q
      exact ⟨fun h => px (h l hl₀).1, fun ⟨hx,hz⟩ m _ =>
        ⟨fixPt m hx hz, K.one, K.one_ne_zero, (K.one_mul _).symm, (K.one_mul _).symm⟩⟩
    · intro χ ⟨_, hr, hu, hv⟩ q r hq hr'
      let hub := linePt K.one K.one (Or.inl K.one_ne_zero)
      have link (p : Y1Pt K) (hp : isFixedY1 K p) : χ p = χ hub := by
        let p₀ := linePt p.u p.v p.uv_ne
        refine (hr p hp p₀ rfl ⟨K.one,K.one_ne_zero,(K.one_mul p.u).symm,(K.one_mul p.v).symm⟩).trans ?_
        exact p.uv_ne.elim (fun h => hu p₀ hub rfl rfl h K.one_ne_zero)
          (fun h => hv p₀ hub rfl rfl h K.one_ne_zero)
      exact (link q hq).trans (link r hr').symm
    · intro q
      constructor
      · intro h
        obtain ⟨hp,c,hc,hs,ht⟩ := h l hl₀
        obtain ⟨hx,hz⟩ := px hp
        change q.s = c * (l * q.s) at hs
        change q.t = c * q.t at ht
        by_cases hn : q.t = K.zero
        · have hne : q.s ≠ 0 := q.st_ne.resolve_right (fun h => h hn)
          have hy : q.pt.y = K.zero := by
            have he := q.eq2
            simp [hn, mul_eq_zero, hne] at he
            exact he
          have hw : q.pt.w = K.zero := by
            have he := q.eq1
            simp [hn, mul_eq_zero, hne] at he
            exact he
          exact Or.inl ⟨samePt hx hy hz hw, hn⟩
        · have hc' : c = 1 := mul_right_cancel₀ hn (ht.symm.trans (one_mul _).symm)
          exact Or.inr ⟨hx, hz, fixedCoord hl₁ (by simpa [hc'] using hs.symm)⟩
      · rintro (⟨hp,ht⟩ | ⟨hx,hz,hs⟩) m hm
        · have hxi : q.pt.x = K.zero := congrArg ConifoldPt.x hp
          have hzi : q.pt.z = K.zero := congrArg ConifoldPt.z hp
          exact ⟨fixPt m hxi hzi, m⁻¹, inv_ne_zero hm,
            (inv_mul_cancel_left₀ hm _).symm, by simp [actY2, ht]⟩
        · exact ⟨fixPt m hx hz, K.one, K.one_ne_zero, by simp [actY2, hs], by simp [actY2]⟩
    · exact fun q ⟨⟨_,ht⟩,⟨_,_,hs⟩⟩ => q.st_ne.elim (fun h => h hs) (fun h => h ht)
    · let q : Y2Pt K := ⟨conifoldOrigin K, K.one, K.zero, Or.inl K.one_ne_zero,
        by simp [conifoldOrigin], by simp [conifoldOrigin]⟩
      exact ⟨q, ⟨rfl,rfl⟩, fun r ⟨hp,ht⟩ =>
        ⟨hp.symm, r.s, r.st_ne.resolve_right (fun h => h ht), by simp [q], by simp [q, ht]⟩⟩
    · intro y w
      exact ⟨⟨⟨K.zero,y,K.zero,w,by simp⟩,K.zero,K.one,Or.inr K.one_ne_zero,
        by simp, by simp⟩, ⟨rfl,rfl,rfl⟩, rfl,rfl⟩
    · rintro q r ⟨hp,c,hc,hs,ht⟩
      simp only [isF2Comp0, isF2Comp1, hp, scaleZero hc hs, scaleZero hc ht, and_self]
  · exact ⟨fun k => by change polyCoeff [1,0,1] k = polyCoeff [1,0,1] k; rfl,
      by decide, by decide, by decide⟩
  · intro D E h
    have he := (evalBB D).symm.trans ((evalCongr h).trans (evalBB E))
    refine ⟨he, fun hd hh => ?_⟩
    have hD := isolatedBetti D hd
    have hE := isolatedBetti E hh
    have hn : D.length = E.length := by
      have hh' := (evalCongr hD).symm.trans (he.trans (evalCongr hE))
      simp [polyEvalNegOne] at hh'
      exact_mod_cast hh'
    exact ⟨hn, fun k => (hD k).trans (by rw [hn]; exact (hE k).symm)⟩
