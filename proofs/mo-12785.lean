import OMAStatements.S_mo_12785
import Mathlib

open OMA.S_mo_12785
namespace OMA.P_mo_12785
open scoped Quaternion
open Quaternion

theorem quotientTo {A B : Type} {s : Setoid A} (f : A → B)
    (hf : Function.Surjective f) (h : ∀ x y, s.r x y ↔ f x = f y) :
    Nonempty (Quotient s ≃ B) := by
  let F : Quotient s → B := Quotient.lift f fun _ _ hxy => (h _ _).mp hxy
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩⟩
  · intro x y
    induction x, y using Quotient.inductionOn₂ with
    | _ a b => exact fun e => Quotient.sound ((h a b).mpr e)
  · intro y
    obtain ⟨a, rfl⟩ := hf y
    exact ⟨Quotient.mk s a, rfl⟩

theorem quotientEquiv {A B : Type} {s : Setoid A} {t : Setoid B} (f : A → B)
    (hf : Function.Surjective f) (h : ∀ x y, s.r x y ↔ t.r (f x) (f y)) :
    Nonempty (Quotient s ≃ Quotient t) :=
  quotientTo (Quotient.mk t ∘ f) (Quotient.mk_surjective.comp hf)
    fun x y => (h x y).trans ⟨Quotient.sound, Quotient.exact⟩

theorem groups (G : Type) [Group G] (n : ℕ) :
    Nonempty (Quotient (diagConjSetoid G n) ≃ Quotient (freeRepConjSetoid G n)) ∧
    Nonempty (Quotient (diagConjSetoid G n) ≃ Quotient (prodOneConjSetoid G n)) := by
  constructor
  · refine quotientEquiv FreeGroup.lift FreeGroup.lift.surjective fun x y => ?_
    constructor
    · rintro ⟨u, h⟩
      refine ⟨u, fun w => FreeGroup.lift_unique
        ((MulAut.conj u).toMonoidHom.comp (FreeGroup.lift x)) (fun i => by simpa using h i)⟩
    · rintro ⟨u, h⟩
      exact ⟨u, fun i => by simpa using h (FreeGroup.of i)⟩
  · let p (x : Fin n → G) := (List.ofFn x).prod
    let f (x : Fin n → G) : {g : Fin (n+1) → G // (List.ofFn g).prod = 1} :=
      ⟨Fin.cons (p x)⁻¹ x, by simp [List.ofFn_cons, p]⟩
    refine quotientEquiv f ?_ fun x y => ?_
    · intro ⟨g,hg⟩
      let x : Fin n → G := fun i => g i.succ
      have h₀ : g 0 = (p x)⁻¹ := by
        rw [List.ofFn_succ, List.prod_cons, ← eq_inv_iff_mul_eq_one] at hg
        exact hg
      refine ⟨x, Subtype.ext (funext fun i => Fin.cases ?_ (fun _ => by simp [f,x]) i)⟩
      simpa [f] using h₀.symm
    · constructor
      · rintro ⟨u,h⟩
        let c := (MulAut.conj u).toMonoidHom
        have e : c (p x) = p y := by
          dsimp only [p]
          rw [← List.prod_hom _ c,List.map_ofFn]
          exact congrArg (fun g : Fin n → G => (List.ofFn g).prod) (funext h)
        refine ⟨u, fun i => Fin.cases ?_ (fun j => by simpa [f] using h j) i⟩
        simpa [f, c] using (map_inv c (p x)).trans (congrArg Inv.inv e)
      · rintro ⟨u,h⟩
        exact ⟨u, fun i => by simpa [f] using h i.succ⟩

abbrev Q := Quaternion ℝ
def quat (r i j k : ℝ) : Q := ⟨r,i,j,k⟩
noncomputable def C (u a : Q) := u * a * u⁻¹
theorem nz {u : Q} (h : u.normSq = 1) : u ≠ 0 := normSq_ne_zero.mp (h ▸ one_ne_zero)
theorem cn (u a : Q) (h : u.normSq = 1) : (C u a).normSq = a.normSq := by simp [C, h]
theorem cr (u a : Q) (h : u ≠ 0) : (C u a).re = a.re := by
  have e (x y : Q) : (x*y).re = (y*x).re := by simp; ring
  rw [C, e (u*a), ← mul_assoc, inv_mul_cancel₀ h, one_mul]
theorem cm (u a b : Q) (h : u ≠ 0) : C u (a*b) = C u a * C u b := by
  symm
  calc
    _ = u * a * (u⁻¹*u) * b * u⁻¹ := by simp only [C,mul_assoc]
    _ = _ := by simp [C,h,mul_assoc]
theorem cc (u v a : Q) : C v (C u a) = C (v*u) a := by simp [C,mul_inv_rev,mul_assoc]
theorem unitize (t : Q) (ht : t ≠ 0) :
    ∃ u : Q, u.normSq = 1 ∧ ∀ a b : Q, t*a = b*t → C u a = b := by
  let r := Real.sqrt t.normSq
  have hr : r^2 = t.normSq := Real.sq_sqrt (normSq_nonneg)
  have hr₀ : r ≠ 0 := fun e => normSq_ne_zero.mpr ht (by rw [← hr,e]; norm_num)
  let u : Q := (↑r⁻¹ : Q)*t
  have hu : u.normSq = 1 := by simp [u,normSq_coe,inv_pow,← hr,hr₀]
  refine ⟨u,hu,fun a b h => ?_⟩
  have e : u*a = b*u := by
    dsimp only [u]
    rw [mul_assoc,h,← mul_assoc,coe_commutes,mul_assoc]
  simp [C,e,mul_assoc,nz hu]

theorem ns (a : Q) : a.normSq = a.re^2 + a.im.normSq := by
  simp [normSq_def',add_assoc]
theorem scalar {a : Q} (h : a.normSq = a.re^2) : a = (↑a.re : Q) := by
  have e : a.im = 0 := normSq_eq_zero.mp (by rw [ns] at h; linarith)
  simpa [e] using (re_add_im a).symm
theorem sqp (a : Q) (ha : a.re = 0) : a*a = (↑(-a.normSq) : Q) :=
  by simpa only [pow_two, Quaternion.coe_neg] using (sq_eq_neg_normSq.mpr ha)
theorem anti (a b : Q) (ha : a.re = 0) (hb : b.re = 0) :
    a*b + b*a = (↑(2*(a*b).re) : Q) := by
  ext <;> simp [ha,hb] <;> ring
theorem extendIm {u a b : Q} (h : u*a.im = b.im*u) (hr : a.re = b.re) :
    u*a = b*u := by
  conv_lhs => rw [← re_add_im a]
  conv_rhs => rw [← re_add_im b]
  rw [mul_add,add_mul,h,hr,coe_commutes]

theorem single (a b : Q) (hn : a.normSq = b.normSq) (hr : a.re = b.re) :
    ∃ u : Q, u.normSq = 1 ∧ C u a = b := by
  have hs : a.im*a.im = b.im*b.im := by
    rw [sqp _ (re_im _), sqp _ (re_im _)]
    rw [ns a, ns b, hr] at hn
    congr 2
    linarith
  suffices ∃ t : Q, t ≠ 0 ∧ t*a.im = b.im*t by
    obtain ⟨t,ht,e⟩ := this
    obtain ⟨u,hu,h⟩ := unitize t ht
    exact ⟨u,hu,h _ _ (extendIm e hr)⟩
  by_cases h : a.im + b.im = 0
  · have e : b.im = -a.im := eq_neg_of_add_eq_zero_right h
    let x := a.im
    change b.im = -x at e
    obtain ⟨t,ht,ht₁,ht₂⟩ : ∃ t : Q, t ≠ 0 ∧ t.re = 0 ∧ (t*x).re = 0 := by
      by_cases hx : x.imI = 0 ∧ x.imJ = 0
      · refine ⟨quat 0 1 0 0, ?_, rfl, by
          rw [Quaternion.re_mul]
          change 0*x.re-1*x.imI-0*x.imJ-0*x.imK = 0
          simp [hx.1]⟩
        intro z
        exact one_ne_zero (congrArg (fun q : Q => q.imI) z)
      · refine ⟨quat 0 (-x.imJ) x.imI 0, ?_, rfl, by
          rw [Quaternion.re_mul]
          change 0*x.re-(-x.imJ)*x.imI-x.imI*x.imJ-0*x.imK = 0
          ring⟩
        intro z
        exact hx ⟨congrArg (fun q : Q => q.imJ) z,
          neg_eq_zero.mp (congrArg (fun q : Q => q.imI) z)⟩
    exact ⟨t,ht,by rw [e,neg_mul]; exact eq_neg_of_add_eq_zero_right (by simpa [ht₂,add_comm] using anti t x ht₁ (re_im a))⟩
  · exact ⟨_, h, by rw [add_mul,mul_add,hs,add_comm]⟩

theorem pair (a b A B : Q) (ha : a.normSq = A.normSq) (hb : b.normSq = B.normSq)
    (ra : a.re = A.re) (rb : b.re = B.re) (rab : (a*b).re = (A*B).re) :
    ∃ u : Q, u.normSq = 1 ∧ C u a = A ∧ C u b = B := by
  obtain ⟨w,hw,ew⟩ := single a A ha ra
  have hmul : (A*C w b).re = (A*B).re := by
    calc
      _ = (C w (a*b)).re := by rw [cm _ _ _ (nz hw),ew]
      _ = _ := (cr _ _ (nz hw)).trans rab
  suffices ∃ v : Q, v.normSq = 1 ∧ C v A = A ∧ C v (C w b) = B by
    obtain ⟨v,hv,e₁,e₂⟩ := this
    exact ⟨v*w, by simp [hv,hw], by rw [← cc,ew,e₁], by rwa [← cc]⟩
  generalize hz : C w b = z at hmul ⊢
  have hzN : z.normSq = B.normSq := hz ▸ (cn w b hw).trans hb
  have hzR : z.re = B.re := hz ▸ (cr w b (nz hw)).trans rb
  let x := A.im
  let y := z.im
  let Y := B.im
  have hY : y.normSq = Y.normSq := by rw [ns z, ns B, hzR] at hzN; linarith
  have hxy : (x*y).re = (x*Y).re := by simp [x,y,Y]; simp [hzR] at hmul; linarith only [hmul]
  by_cases hx : x = 0
  · obtain ⟨v,hv,e⟩ := single z B hzN hzR
    refine ⟨v,hv,?_,e⟩
    have hA : A = (↑A.re : Q) := by
      have e := re_add_im A
      change (↑A.re : Q) + x = A at e
      rw [hx,add_zero] at e
      exact e.symm
    rw [hA, C, ← coe_commutes, mul_assoc, mul_inv_cancel₀ (nz hv), mul_one]
  by_cases hy : y = Y
  · have : z = B := by rw [← re_add_im z, ← re_add_im B, hzR]; exact congrArg _ hy
    exact ⟨1, by simp, by simp [C], by simp [C,this]⟩
  let d := y-Y
  let v := x*Y-Y*x
  have hd : d ≠ 0 := sub_ne_zero.mpr hy
  have hv : v ≠ 0 := by
    intro e
    have he : x*Y = Y*x := sub_eq_zero.mp e
    have hscalar : x*Y = (↑(x*Y).re : Q) := by
      apply star_eq_self.mp
      rw [star_mul, star_eq_neg.mpr (re_im A), star_eq_neg.mpr (re_im B), neg_mul_neg, he]
    have hscalar' : x*y = (↑(x*y).re : Q) := scalar (by
      rw [map_mul,hY,hxy,← map_mul,hscalar, normSq_coe]
      rfl)
    exact hy (mul_left_cancel₀ hx (hscalar'.trans (by rw [hxy,← hscalar])))
  have hd₁ : d*x = -(x*d) := eq_neg_of_add_eq_zero_right (by
    have h₁ := anti x y (re_im A) (re_im z)
    have h₂ := anti x Y (re_im A) (re_im B)
    rw [hxy] at h₁
    calc
      x*d + d*x = (x*y+y*x)-(x*Y+Y*x) := by dsimp [d]; noncomm_ring
      _ = 0 := by rw [h₁,h₂,sub_self])
  have hd₂ : d*y = -(Y*d) := by
    have eqs : y*y = Y*Y := by rw [sqp y (re_im z),sqp Y (re_im B),hY]
    dsimp [d]
    rw [sub_mul,mul_sub,eqs]
    abel
  have ant (s t : Q) (ht : t*t = (↑(-t.normSq) : Q)) :
      (s*t-t*s)*t = -(t*(s*t-t*s)) := by
    simp only [sub_mul,mul_sub,neg_sub,← mul_assoc]
    rw [mul_assoc s t t,ht,coe_commutes,← ht]
  have hv₁ : v*x = -(x*v) := by
    have h := ant Y x (sqp x (re_im A))
    rw [← neg_sub] at h
    simpa only [neg_mul,mul_neg,neg_neg] using congrArg Neg.neg h
  have hv₂ : v*Y = -(Y*v) := ant x Y (sqp Y (re_im B))
  have combine (a b : Q) (h₁ : d*a = -(b*d)) (h₂ : v*b = -(b*v)) :
      (v*d)*a = b*(v*d) := by rw [mul_assoc,h₁,mul_neg,← mul_assoc,h₂,neg_mul,neg_neg,mul_assoc]
  obtain ⟨u,hu,h⟩ := unitize (v*d) (mul_ne_zero hv hd)
  exact ⟨u,hu,h _ _ (extendIm (combine x x hd₁ hv₁) rfl),h _ _ (extendIm (combine y Y hd₂ hv₂) hzR)⟩

theorem bound (q : Q) (h : q.normSq = 1) : -1 ≤ q.re ∧ q.re ≤ 1 := by
  have hp := normSq_nonneg (a := q.im)
  rw [ns] at h
  constructor <;> nlinarith

theorem makeUnit (a : ℝ) (ha : -1 ≤ a ∧ a ≤ 1) : ∃ q : Q, q.normSq = 1 ∧ q.re = a := by
  have h := Real.sq_sqrt (show 0 ≤ 1-a^2 by nlinarith [mul_nonneg (by linarith : 0 ≤ 1+a) (by linarith : 0 ≤ 1-a)])
  refine ⟨quat a (Real.sqrt (1-a^2)) 0 0, ?_, rfl⟩
  rw [normSq_def']
  change a^2+(Real.sqrt (1-a^2))^2+0^2+0^2 = 1
  linarith

theorem invre (q : Q) (h : q.normSq = 1) : q⁻¹.re = q.re := by
  simp [Quaternion.inv_def,h]
theorem third (a b c : Q) (ha : a.normSq = 1) (hb : b.normSq = 1) (h : a*b*c = 1) :
    c = (a*b)⁻¹ := by
  have hn := nz (show (a*b).normSq = 1 by simp [ha,hb])
  exact mul_left_cancel₀ hn (h.trans (mul_inv_cancel₀ hn).symm)

theorem realizable (a b c : ℝ) : (∃ p q : Q, p.normSq = 1 ∧ q.normSq = 1 ∧
    p.re = a ∧ q.re = b ∧ (p*q).re = c) ↔ (a,b,c) ∈ su2TriplePolytope := by
  constructor
  · rintro ⟨p,q,hp,hq,rfl,rfl,rfl⟩
    obtain ⟨a₁,a₂⟩ := bound p hp
    obtain ⟨b₁,b₂⟩ := bound q hq
    obtain ⟨c₁,c₂⟩ := bound (p*q) (by simp [hp,hq])
    refine ⟨a₁,a₂,b₁,b₂,c₁,c₂,?_⟩
    have h₁ : p.im.normSq = 1-p.re^2 := by rw [ns] at hp; linarith
    have h₂ : q.im.normSq = 1-q.re^2 := by rw [ns] at hq; linarith
    have h := ns (p.im*q.im)
    rw [map_mul,h₁,h₂] at h
    have e : (p.im*q.im).re = (p*q).re-p.re*q.re := by simp; ring
    rw [e] at h
    nlinarith [normSq_nonneg (a := (p.im*q.im).im)]
  · rintro ⟨a₁,a₂,b₁,b₂,_,_,h⟩
    let s := Real.sqrt (1-a^2)
    have hs : s^2 = 1-a^2 := Real.sq_sqrt (by nlinarith [mul_nonneg (by linarith : 0 ≤ 1+a) (by linarith : 0 ≤ 1-a)])
    by_cases e : s = 0
    · have ha : a^2 = 1 := by rw [e] at hs; nlinarith
      have hac : a*b = c := by nlinarith [sq_nonneg (a*b-c), show a^2*b^2 = b^2 by rw [ha,one_mul]]
      obtain ⟨q,hq,rfl⟩ := makeUnit b ⟨b₁,b₂⟩
      exact ⟨(↑a : Q),q,by rw [normSq_coe,ha],hq,rfl,rfl,by simpa using hac⟩
    let t := (a*b-c)/s
    have et : s*t = a*b-c := by dsimp [t]; field_simp
    have hb : 0 ≤ 1-b^2-t^2 := by
      apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero e)
      have et₂ : s^2*t^2 = (a*b-c)^2 := by rw [← mul_pow,et]
      nlinarith [congrArg (fun k : ℝ => k * (1-b^2)) hs]
    refine ⟨quat a s 0 0, quat b t (Real.sqrt (1-b^2-t^2)) 0,?_,?_,rfl,rfl,?_⟩
    · rw [normSq_def']
      change a^2+s^2+0^2+0^2 = 1
      linarith
    · rw [normSq_def']
      change b^2+t^2+(Real.sqrt (1-b^2-t^2))^2+0^2 = 1
      linarith [Real.sq_sqrt hb]
    · rw [Quaternion.re_mul]
      change a*b-s*t-0*Real.sqrt (1-b^2-t^2)-0*0 = c
      rw [et]
      ring

theorem conjThird (u a b : Q) (hu : u ≠ 0) :
    C u ((a*b)⁻¹) = (C u a*C u b)⁻¹ := by rw [← cm _ _ _ hu]; simp [C,mul_inv_rev,mul_assoc]

end OMA.P_mo_12785

open OMA.P_mo_12785

theorem OMA.solution : type_of% @OMA.S_mo_12785.main := by
  refine ⟨groups,⟨?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro a b ha hb
    exact ⟨fun ⟨u,hu,e⟩ => (cr u a (nz hu)).symm.trans (congrArg (fun q : Q => q.re) e),
      fun h => single a b (ha.trans hb.symm) h⟩
  · refine quotientTo (fun q : {q : Q // q.normSq = 1} =>
      (⟨q.1.re,bound q.1 q.2⟩ : {c : ℝ // -1 ≤ c ∧ c ≤ 1})) ?_ ?_
    · rintro ⟨a,ha⟩
      obtain ⟨q,hq,e⟩ := makeUnit a ha
      exact ⟨⟨q,hq⟩,Subtype.ext e⟩
    · intro a b
      exact ⟨fun ⟨u,hu,e⟩ => Subtype.ext ((cr u a.1 (nz hu)).symm.trans (congrArg (fun q : Q => q.re) e)),
        fun h => single a.1 b.1 (a.2.trans b.2.symm) (congrArg Subtype.val h)⟩
  · intro a b c
    rw [← realizable]
    constructor
    · rintro ⟨p,q,r,hp,hq,_,hm,ha,hb,hc⟩
      have hn : (p*q).normSq = 1 := by simp [hp,hq]
      exact ⟨p,q,hp,hq,ha,hb,(invre _ hn).symm.trans ((congrArg (fun q : Q => q.re) (third p q r hp hq hm)).symm.trans hc)⟩
    · rintro ⟨p,q,hp,hq,ha,hb,hc⟩
      have hn : (p*q).normSq = 1 := by simp [hp,hq]
      exact ⟨p,q,(p*q)⁻¹,hp,hq,by simp [hp,hq],mul_inv_cancel₀ (nz hn),ha,hb,(invre _ hn).trans hc⟩
  · intro a b c A B D na nb _ nA nB _ h h'
    rw [third a b c na nb h,third A B D nA nB h']
    have n₁ : (a*b).normSq = 1 := by simp [na,nb]
    have n₂ : (A*B).normSq = 1 := by simp [nA,nB]
    rw [invre _ n₁,invre _ n₂]
    constructor
    · rintro ⟨u,hu,e₁,e₂,e₃⟩
      change C u a = A at e₁
      change C u b = B at e₂
      exact ⟨(cr u _ (nz hu)).symm.trans (congrArg (fun q : Q => q.re) e₁),
        (cr u _ (nz hu)).symm.trans (congrArg (fun q : Q => q.re) e₂),
        (cr u _ (nz hu)).symm.trans (congrArg (fun q : Q => q.re) (by rw [cm _ _ _ (nz hu),e₁,e₂]))⟩
    · rintro ⟨e₁,e₂,e₃⟩
      obtain ⟨u,hu,f₁,f₂⟩ := pair a b A B (na.trans nA.symm) (nb.trans nB.symm) e₁ e₂ e₃
      exact ⟨u,hu,f₁,f₂,by change C u _ = _; rw [conjThird _ _ _ (nz hu),f₁,f₂]⟩
  · let f (x : {q : Q // q.normSq = 1} × {q : Q // q.normSq = 1}) : su2TriplePolytope :=
      ⟨(x.1.1.re,x.2.1.re,(x.1.1*x.2.1).re), (realizable _ _ _).mp ⟨_,_,x.1.2,x.2.2,rfl,rfl,rfl⟩⟩
    refine quotientTo f ?_ ?_
    · rintro ⟨⟨a,b,c⟩,h⟩
      obtain ⟨p,q,hp,hq,ha,hb,hc⟩ := (realizable a b c).mpr h
      exact ⟨(⟨p,hp⟩,⟨q,hq⟩), Subtype.ext (by simp [f,ha,hb,hc])⟩
    · rintro ⟨⟨a,na⟩,⟨b,nb⟩⟩ ⟨⟨A,nA⟩,⟨B,nB⟩⟩
      constructor
      · rintro ⟨u,hu,e₁,e₂⟩
        apply Subtype.ext
        change (a.re,b.re,(a*b).re) = (A.re,B.re,(A*B).re)
        change C u a = A at e₁
        change C u b = B at e₂
        rw [← e₁,← e₂,← cm _ _ _ (nz hu),cr _ _ (nz hu),cr _ _ (nz hu),cr _ _ (nz hu)]
      · intro h
        have e : (a.re,b.re,(a*b).re) = (A.re,B.re,(A*B).re) := congrArg Subtype.val h
        simp only [Prod.mk.injEq] at e
        exact pair a b A B (na.trans nA.symm) (nb.trans nB.symm) e.1 e.2.1 e.2.2
